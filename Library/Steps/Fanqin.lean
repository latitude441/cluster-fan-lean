/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanthm2
public import Library.Steps.Fanatypea

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ## The statement -/

namespace FANQIN

section Statement
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U
open FANROWCERT (Below RayOf)
open FANATYPEA (IsPolytope0)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- `f` is linear on each cone of the fan and has the value `H_i` at all vectors `ζ^n g ω_i`: the function `f` of the numbers `H_i`. -/
def IsFun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) : Prop :=
  LinearOnCones cs χ ω k f ∧ ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)) (i : B), RayOf cs χ ω z i → f z = H i

/-- No fan occurs in this clause, and no relation between the numbers `H_i`.
There are finitely many vectors `ζ^n g ω_i`. The set `Q_H` of the real linear functions `L` with `L(ζ^n g ω_i) ≤ H_i` for all of them is the convex hull of a finite set, each linear function has a positive multiple in it,
and it contains all linear functions whose values at the vectors `(e_b, 0)` and `(0, e_b)` of the standard basis are at most some `ε > 0` in absolute value. -/
def QPOLY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω →
      {z | ∃ i, RayOf cs χ ω z i}.Finite ∧
      ∀ H : B → ℝ, (∀ i, 0 < H i) →
        IsPolytope0 {L | Below cs χ ω H L} ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ b, |L (Finsupp.single b 1, 0)| ≤ ε ∧ |L (0, Finsupp.single b 1)| ≤ ε) → Below cs χ ω H L

/-- L ≤ f}`**, for all numbers `H_i > 0` with `H_(i*) = H_i` (`i*` is the node with `ω_(i*)` in the orbit of `-ω_i`). There is exactly one function `f` that is linear on
each cone of the fan and has the value `H_i` at all vectors `ζ^n g ω_i`. It is invariant under `W`, under `z ↦ ζ z` and under the complex conjugation, and `f(-z) = f(z)`. A linear function is at most `f` at all vectors if
and only if it is in `Q_H`; the set `{L : L ≤ f}` is a convex polytope with `0` in its interior; and for each `L ≤ f`: `-f(z) ≤ L(z) ≤ f(z)` for all `z`,
and if `L` and `f` are equal at a sum of vectors of one cone, they are equal at each of these vectors. It is not assumed that `f` is convex or that the fan is a normal fan. -/
def QFUN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ H : B → ℝ, (∀ i, 0 < H i) → (∀ (i i' : B) (g : W), ω i' = -F16.CoxeterSystem.geometricRepresentation cs g (ω i) → H i' = H i) →
        (∃! f, IsFun cs χ ω k H f) ∧
        ∀ f, IsFun cs χ ω k H f →
          (∀ z, (∀ g : W, f (wmul cs g z) = f z) ∧ f (zmul χ z) = f z ∧ f (conj z) = f z ∧ f (-z) = f z) ∧
          {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ | ∀ z, L z ≤ f z} = {L | Below cs χ ω H L} ∧
          IsPolytope0 {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ | ∀ z, L z ≤ f z} ∧
          ∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ z, L z ≤ f z) →
            (∀ z, -f z ≤ L z ∧ L z ≤ f z) ∧
            ∀ K ∈ cones cs χ ω k, ∀ (s : Finset ℕ) (z : ℕ → (B →₀ ℝ) × (B →₀ ℝ)), (∀ j ∈ s, z j ∈ K) → L (∑ j ∈ s, z j) = f (∑ j ∈ s, z j) → ∀ j ∈ s, L (z j) = f (z j)

def UNIT_FANQIN : Prop := QPOLY ∧ QFUN

end Statement
end FANQIN

/-! ## Finitely many linear inequalities -/

namespace FANQIN

section LP
open FANTIGHT (Low Tt mem_Tt pivot exists_pos exists_vertex Tt_inj)
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- from a point of a polyhedron one reaches a vertex without a loss at `z` -/
theorem climb {ι : Type*} [LinearOrder ι] {ρ : ι → E} {R : Finset ι} {h : ι → ℝ} (hR : ∀ z : E, ∃ a : ι → ℝ, (∀ v ∈ R, 0 ≤ a v) ∧ z = ∑ v ∈ R, a v • ρ v) (z : E) :
    ∀ (n : ℕ) (l : E →ₗ[ℝ] ℝ), Low ρ R h l → R.card - (Tt ρ R h l).card = n →
      ∃ l', Low ρ R h l' ∧ Submodule.span ℝ (ρ '' (Tt ρ R h l' : Set ι)) = ⊤ ∧ l z ≤ l' z := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hn
    by_cases hs : Submodule.span ℝ (ρ '' (Tt ρ R h l : Set ι)) = ⊤
    · exact ⟨l, hl, hs, le_rfl⟩
    obtain ⟨μ, hμ, hz, h0⟩ : ∃ μ : E →ₗ[ℝ] ℝ, μ ≠ 0 ∧ 0 ≤ μ z ∧ ∀ v ∈ Tt ρ R h l, μ (ρ v) = 0 := by
      obtain ⟨μ, hμ, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
      have h0 : ∀ v ∈ Tt ρ R h l, μ (ρ v) = 0 := fun v hv => hk (Submodule.subset_span ⟨v, hv, rfl⟩)
      rcases le_total 0 (μ z) with hz | hz
      · exact ⟨μ, hμ, hz, h0⟩
      · exact ⟨-μ, neg_ne_zero.2 hμ, by rw [LinearMap.neg_apply]; linarith, fun v hv => by rw [LinearMap.neg_apply, h0 v hv, neg_zero]⟩
    obtain ⟨t, ht, h1, h2, v, h3, h4⟩ := pivot hl μ (fun v hv => (h0 v hv).le) (exists_pos hR hμ)
    have hss : Tt ρ R h l ⊂ Tt ρ R h (l + t • μ) := (Finset.ssubset_iff_of_subset fun v hv => h2 v hv (h0 v hv)).2 ⟨v, h3, fun h => h4.ne' (h0 v h)⟩
    have h5 := Finset.card_lt_card hss
    have h6 := Finset.card_le_card (show Tt ρ R h (l + t • μ) ⊆ R from fun v hv => (mem_Tt.1 hv).1)
    obtain ⟨l', k1, k2, k3⟩ := ih _ (by omega) (l + t • μ) h1 rfl
    refine ⟨l', k1, k2, le_trans ?_ k3⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have := mul_nonneg ht.le hz
    linarith

/-- **Finitely many inequalities**: if the vectors `x.1`, `x ∈ X`, span the space with nonnegative coefficients and the numbers `x.2` are not negative, the set of the linear functions `l` with
`l x.1 ≤ x.2` for `x ∈ X` is the convex hull of a finite set. -/
theorem hull_of_ineq [FiniteDimensional ℝ E] {Q : Set (E →ₗ[ℝ] ℝ)} (X : Finset (E × ℝ)) (hQ : ∀ l, l ∈ Q ↔ ∀ x ∈ X, l x.1 ≤ x.2) (h0 : ∀ x ∈ X, 0 ≤ x.2)
    (hX : ∀ z : E, ∃ a : E × ℝ → ℝ, (∀ x ∈ X, 0 ≤ a x) ∧ z = ∑ x ∈ X, a x • x.1) : ∃ S : Set (E →ₗ[ℝ] ℝ), S.Finite ∧ Q = convexHull ℝ S := by
  classical
  let _ : LinearOrder (E × ℝ) := linearOrderOfSTO WellOrderingRel
  let S : Set (E →ₗ[ℝ] ℝ) := {l | Low Prod.fst X Prod.snd l ∧ Submodule.span ℝ (Prod.fst '' (Tt Prod.fst X Prod.snd l : Set (E × ℝ))) = ⊤}
  have hfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun l => Tt Prod.fst X Prod.snd l) ((Finset.finite_toSet X.powerset).subset ?_) fun l hl l' _ e => Tt_inj hl.2 e
    rintro _ ⟨l, -, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun v hv => (mem_Tt.1 hv).1)
  have hne : S.Nonempty := by obtain ⟨l, h1, h2⟩ := exists_vertex (ρ := Prod.fst) (h := Prod.snd) hX h0; exact ⟨l, h1, h2⟩
  have hc : Convex ℝ Q := by
    intro l hl l' hl' s t hs ht hst
    rw [hQ] at hl hl' ⊢
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (hl x hx) hs
    have h2 := mul_le_mul_of_nonneg_left (hl' x hx) ht
    have h3 : s * x.2 + t * x.2 = x.2 := by rw [← add_mul, hst, one_mul]
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  refine ⟨S, hfin, Set.Subset.antisymm (fun q hq => ?_) (convexHull_min (fun l hl => (hQ l).2 hl.1) hc)⟩
  -- a point outside the hull is separated from it by a vector `z`
  by_contra hn
  have hm : ∃ z : E, ∀ p ∈ S, p z < q z := by
    let Φ := (Module.finBasis ℝ (E →ₗ[ℝ] ℝ)).equivFun
    have h1 : Φ q ∉ convexHull ℝ (Φ '' S) := by
      have e : convexHull ℝ (Φ '' S) = Φ '' convexHull ℝ S := (Φ.toLinearMap.image_convexHull S).symm
      rw [e]; rintro ⟨p, hp, h⟩; exact hn (Φ.injective h ▸ hp)
    obtain ⟨g, u, g1, g2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Φ '' S)) ((hfin.image Φ).isCompact_convexHull ℝ).isClosed h1
    obtain ⟨z, hz⟩ := (Module.evalEquiv ℝ E).surjective (g.toLinearMap ∘ₗ Φ.toLinearMap)
    refine ⟨z, fun p hp => ?_⟩
    have h2 := (g1 _ (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)).trans g2
    have e1 : p z = g (Φ p) := LinearMap.congr_fun hz p
    have e2 : q z = g (Φ q) := LinearMap.congr_fun hz q
    rw [e1, e2]; exact h2
  obtain ⟨z, hz⟩ := hm
  obtain ⟨l', h1, h2, h3⟩ := climb (ρ := Prod.fst) (h := Prod.snd) hX z _ q ((hQ q).1 hq) rfl
  exact absurd (hz l' ⟨h1, h2⟩) (not_lt.2 h3)
end LP
end FANQIN

namespace FANQIN

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U
open FANROWCERT (Below RayOf)
open FANATYPEA (IsPolytope0)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "VV" => (B →₀ ℝ) × (B →₀ ℝ)

/-! ## A neighbourhood of `0` -/

omit [DecidableEq B] in
/-- a linear function with small values on the standard basis has a small value at a given vector -/
theorem small (x : VV) {c : ℝ} (hc : 0 < c) : ∃ ε : ℝ, 0 < ε ∧ ∀ L : VV →ₗ[ℝ] ℝ, (∀ b, |L (Finsupp.single b 1, 0)| ≤ ε ∧ |L (0, Finsupp.single b 1)| ≤ ε) → L x ≤ c := by
  set N : ℝ := ∑ b, (|x.1 b| + |x.2 b|) with hN
  have N0 : 0 ≤ N := Finset.sum_nonneg fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨c / (N + 1), div_pos hc (by linarith), fun L hL => ?_⟩
  have e : x = ∑ b, (x.1 b • ((Finsupp.single b 1, 0) : VV) + x.2 b • ((0, Finsupp.single b 1) : VV)) := by
    have h : ∀ v : B →₀ ℝ, v = ∑ b, v b • Finsupp.single b (1 : ℝ) := fun v => by
      conv_lhs => rw [← Finsupp.univ_sum_single v]
      exact Finset.sum_congr rfl fun b _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; refine (h x.1).trans (Finset.sum_congr rfl fun b _ => ?_); simp
    · rw [Prod.snd_sum]; refine (h x.2).trans (Finset.sum_congr rfl fun b _ => ?_); simp
  have h1 : L x ≤ N * (c / (N + 1)) := by
    conv_lhs => rw [e]
    rw [map_sum, hN, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_mul]
    have k1 := mul_le_mul_of_nonneg_left (hL b).1 (abs_nonneg (x.1 b))
    have k2 := mul_le_mul_of_nonneg_left (hL b).2 (abs_nonneg (x.2 b))
    rw [← abs_mul] at k1 k2
    exact add_le_add ((le_abs_self _).trans k1) ((le_abs_self _).trans k2)
  refine h1.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

theorem small_all (X : Finset (VV × ℝ)) (hX : ∀ x ∈ X, 0 < x.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : VV →ₗ[ℝ] ℝ, (∀ b, |L (Finsupp.single b 1, 0)| ≤ ε ∧ |L (0, Finsupp.single b 1)| ≤ ε) → ∀ x ∈ X, L x.1 ≤ x.2 := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨e1, p1, h1⟩ := ih fun x hx => hX x (Finset.mem_insert_of_mem hx)
    obtain ⟨e2, p2, h2⟩ := small a.1 (hX a (Finset.mem_insert_self a s))
    refine ⟨min e1 e2, lt_min p1 p2, fun L hL x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact h2 L fun b => ⟨(hL b).1.trans (min_le_right _ _), (hL b).2.trans (min_le_right _ _)⟩
    · exact h1 L (fun b => ⟨(hL b).1.trans (min_le_left _ _), (hL b).2.trans (min_le_left _ _)⟩) x hx

/-! ## The set `Q_H` -/

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω hM in
/-- there are finitely many vectors `ζ^n g ω_i` -/
theorem vecs_finite : {z | ∃ i, RayOf cs χ ω z i}.Finite := by
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  refine ((FANTIGHT.rays cs χ ω k).finite_toSet.image fun v => (2 : ℝ) • xiRay χ k v).subset ?_
  rintro _ ⟨i, n, g, rfl⟩
  obtain ⟨v, hv, e⟩ := FANTIGHT.ray_bwd hω hM hk n g i
  exact ⟨v, Finset.mem_coe.2 ((FANTIGHT.mem_rays hω hM hk).2 hv), e⟩

include hω hM in
theorem q_main {H : B → ℝ} (hH : ∀ i, 0 < H i) :
    IsPolytope0 {L | Below cs χ ω H L} ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ L : VV →ₗ[ℝ] ℝ, (∀ b, |L (Finsupp.single b 1, 0)| ≤ ε ∧ |L (0, Finsupp.single b 1)| ≤ ε) → Below cs χ ω H L := by
  classical
  -- the finite system of the inequalities
  have hfin : {x : VV × ℝ | ∃ i, RayOf cs χ ω x.1 i ∧ x.2 = H i}.Finite := by
    refine (((vecs_finite (cs := cs) (χ := χ) hω hM).prod (Set.finite_range H))).subset ?_
    rintro ⟨x, r⟩ ⟨i, h1, h2⟩
    exact ⟨⟨i, h1⟩, ⟨i, h2.symm⟩⟩
  set X := hfin.toFinset with hXd
  have mX : ∀ x, x ∈ X ↔ ∃ i, RayOf cs χ ω x.1 i ∧ x.2 = H i := fun x => hfin.mem_toFinset
  have hpos : ∀ x ∈ X, 0 < x.2 := fun x hx => by obtain ⟨i, -, e⟩ := (mX x).1 hx; rw [e]; exact hH i
  have hQ : ∀ L : VV →ₗ[ℝ] ℝ, L ∈ {L | Below cs χ ω H L} ↔ ∀ x ∈ X, L x.1 ≤ x.2 := fun L => by
    constructor
    · intro hL x hx
      obtain ⟨i, ⟨n, g, e1⟩, e2⟩ := (mX x).1 hx
      rw [e1, e2]; exact hL n g i
    · intro h n g i
      exact h (zL χ n (ϱ g (ω i)), H i) ((mX _).2 ⟨i, ⟨n, g, rfl⟩, rfl⟩)
  obtain ⟨ε, ε0, hε⟩ := small_all X hpos
  refine ⟨⟨hull_of_ineq X hQ (fun x hx => (hpos x hx).le) fun z => ?_, fun L => ?_⟩, ε, ε0, fun L hL => (hQ L).2 (hε L hL)⟩
  · -- the vectors span with nonnegative coefficients
    obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
    obtain ⟨a, ha, hz⟩ := FANTIGHT.rays_span hω hM hk z
    have hidx : ∀ v ∈ FANTIGHT.rays cs χ ω k, ∃ x ∈ X, x.1 = (2 : ℝ) • xiRay χ k v := fun v hv => by
      obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk ((FANTIGHT.mem_rays hω hM hk).1 hv)
      exact ⟨(zL χ n (ϱ g (ω i)), H i), (mX _).2 ⟨i, ⟨n, g, rfl⟩, rfl⟩, e.symm⟩
    choose! p p1 p2 using hidx
    refine ⟨fun x => ∑ v ∈ FANTIGHT.rays cs χ ω k with p v = x, a v / 2, fun x _ => Finset.sum_nonneg fun v hv => div_nonneg (ha v (Finset.mem_filter.1 hv).1) zero_le_two, ?_⟩
    rw [hz, ← Finset.sum_fiberwise_of_maps_to (t := X) (g := p) p1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    rw [← h2, p2 v h1, smul_smul]; congr 1; ring
  · -- each linear function has a positive multiple in the set
    set C : ℝ := ∑ b, (|L (Finsupp.single b 1, 0)| + |L (0, Finsupp.single b 1)|) with hC
    have C0 : 0 ≤ C := Finset.sum_nonneg fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    have t0 : 0 < ε / (C + 1) := div_pos ε0 (by linarith)
    have hb : ∀ b, |L (Finsupp.single b 1, 0)| + |L (0, Finsupp.single b 1)| ≤ C := fun b =>
      Finset.single_le_sum (f := fun b => |L (Finsupp.single b 1, 0)| + |L (0, Finsupp.single b 1)|) (fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ b)
    have key : ∀ r : ℝ, |r| ≤ C → |ε / (C + 1) * r| ≤ ε := fun r hr => by
      rw [abs_mul, abs_of_pos t0, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) ε0.le
    refine ⟨ε / (C + 1), t0, (hQ _).2 (hε _ fun b => ⟨?_, ?_⟩)⟩
    · rw [LinearMap.smul_apply, smul_eq_mul]; exact key _ (by linarith [hb b, abs_nonneg (L (0, Finsupp.single b 1))])
    · rw [LinearMap.smul_apply, smul_eq_mul]; exact key _ (by linarith [hb b, abs_nonneg (L (Finsupp.single b 1, 0))])

/-! ## The function `f` -/

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
variable {H : B → ℝ}

include hω hM hk in
/-- a function that is linear on the cones is fixed by its values at the vectors `ζ^n g ω_i` -/
theorem fun_ext {f f' : VV → ℝ} (hf : LinearOnCones cs χ ω k f) (hf' : LinearOnCones cs χ ω k f') (h : ∀ z i, RayOf cs χ ω z i → f z = f' z) : f = f' := by
  have hF := FANTIGHT.fan hω hM hk
  have hcov : ∀ z, ∃ c ∈ Xi cs χ ω k, z ∈ coneOf (xiRay χ k) c := fun z => hF.2.2.2.2 z trivial
  funext z
  obtain ⟨c, hc, l, hl, rfl⟩ := hcov z
  obtain ⟨L, hL⟩ := hf _ ⟨c, hc, rfl⟩
  obtain ⟨L', hL'⟩ := hf' _ ⟨c, hc, rfl⟩
  have hm : ∑ v ∈ c, l v • xiRay χ k v ∈ coneOf (xiRay χ k) c := ⟨l, hl, rfl⟩
  rw [hL _ hm, hL' _ hm, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' : {v} ∈ Xi cs χ ω k := hF.1.2 c hc _ (Finset.singleton_subset_iff.2 hv)
  obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk hv'
  have h1 := h _ i ⟨n, g, e⟩
  have h2 : (2 : ℝ) • xiRay χ k v ∈ coneOf (xiRay χ k) c := cone_pt (ρ := xiRay χ k) hv zero_le_two
  rw [hL _ h2, hL' _ h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  rw [map_smul, map_smul, mul_left_cancel₀ two_ne_zero h1]

include hω in
theorem ht_ray (hs : ∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → H i' = H i) {v : XiVtx B} {n : ℤ} {g : W} {i : B} (e : (2 : ℝ) • xiRay χ k v = zL χ n (ϱ g (ω i))) : FANTHM2.hgt cs χ ω k H v = H i / 2 :=
  FANTHM2.hgt_eq (cs := cs) (χ := χ) (k := k) (v := v) (i := i) hω hs ⟨n, g, e⟩

include hω hM hk in
theorem fun_ray (hH : ∀ i, 0 < H i) (hs : ∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → H i' = H i) : ∃ f, LinearOnCones cs χ ω k f ∧ ∀ v, {v} ∈ Xi cs χ ω k → f (xiRay χ k v) = FANTHM2.hgt cs χ ω k H v := by
  have hp : ∀ v, {v} ∈ Xi cs χ ω k → 0 < FANTHM2.hgt cs χ ω k H v := fun v hv => by
    obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk hv
    rw [ht_ray hω hs e]; exact half_pos (hH i)
  have U := (FANTIGHT.unitProof_FANTIGHT B W M cs hM χ ω hω k hk).1 (FANTHM2.hgt cs χ ω k H) hp
  exact U.imp fun f h => ⟨h.1, h.2.1⟩

include hω hM hk in
/-- the function `f` of the numbers `H_i` exists -/
theorem fun_ex (hH : ∀ i, 0 < H i) (hs : ∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → H i' = H i) : ∃ f, IsFun cs χ ω k H f := by
  have hF := FANTIGHT.fan hω hM hk
  have hcov : ∀ z, ∃ c ∈ Xi cs χ ω k, z ∈ coneOf (xiRay χ k) c := fun z => hF.2.2.2.2 z trivial
  obtain ⟨f, f1, f2⟩ := fun_ray hω hM hk hH hs
  refine ⟨f, f1, fun z i h => ?_⟩
  obtain ⟨n, g, h⟩ := h
  obtain ⟨v, hv, e⟩ := FANTIGHT.ray_bwd hω hM hk n g i
  rw [h, ← e, FANTHM2.f_smul (cs := cs) (χ := χ) (ω := ω) f1 hcov zero_le_two, f2 v hv, ht_ray hω hs e]; ring

include hω hM hk in
/-- a linear map that carries cones to cones and vectors `ζ^n g ω_i` to such vectors, with the same number, keeps `f` -/
theorem fun_inv {f : VV → ℝ} (hf : IsFun cs χ ω k H f) (T : VV →ₗ[ℝ] VV) (h1 : ∀ K ∈ cones cs χ ω k, T '' K ∈ cones cs χ ω k) (h2 : ∀ z i, RayOf cs χ ω z i → RayOf cs χ ω (T z) i) (z : VV) :
    f (T z) = f z := by
  refine congrFun (fun_ext (f := fun z => f (T z)) hω hM hk (fun K hK => ?_) hf.1 fun z i h => ?_) z
  · obtain ⟨L, hL⟩ := hf.1 _ (h1 K hK)
    exact ⟨L ∘ₗ T, fun z hz => hL _ ⟨z, hz, rfl⟩⟩
  · show f (T z) = f z
    rw [hf.2 _ i h, hf.2 _ i (h2 z i h)]

/-- the complex conjugation as a linear map -/
noncomputable def cjL : VV →ₗ[ℝ] VV where
  toFun := conj
  map_add' z z' := by unfold conj; ext <;> simp [add_comm]
  map_smul' r z := by unfold conj; ext <;> simp

include hω hM hk in
theorem fun_sym {f : VV → ℝ} (hf : IsFun cs χ ω k H f) (z : VV) : (∀ g : W, f (wmul cs g z) = f z) ∧ f (zmul χ z) = f z ∧ f (conj z) = f z ∧ f (-z) = f z := by
  obtain ⟨c1, c2, c3⟩ := (unitProof_FANZETA B W M cs hM χ ω hω k hk).1
  have im : ∀ T : VV → VV, (fun K => T '' K) '' cones cs χ ω k = cones cs χ ω k → ∀ K ∈ cones cs χ ω k, T '' K ∈ cones cs χ ω k := fun T h K hK => by
    rw [← h]; exact ⟨K, hK, rfl⟩
  have w1 : ∀ (g : W) z, zwL cs χ 0 g z = wmul cs g z := fun g z => by show zpw χ 0 (wmul cs g z) = _; rw [zpw_zero]
  have w2 : ∀ z, zwL cs χ 1 1 z = zmul χ z := fun z => by
    show zpw χ 1 (wmul cs 1 z) = _
    rw [zpw_one]; congr 1; unfold wmul; simp
  have z1 : ∀ z, f (zmul χ z) = f z := fun z => by
    rw [← w2]
    refine fun_inv hω hM hk hf _ (fun K hK => ?_) ?_ z
    · rw [Set.image_congr fun z _ => w2 z]; exact im _ c2 K hK
    · rintro _ i ⟨n, g, rfl⟩; exact ⟨1 + n, 1 * g, by rw [FANTIGHT.Rm_zL, F16.Glue.geometricRepresentation_mul_apply]⟩
  refine ⟨fun g => ?_, z1 z, ?_, ?_⟩
  · rw [← w1]
    refine fun_inv hω hM hk hf _ (fun K hK => ?_) ?_ z
    · rw [Set.image_congr fun z _ => w1 g z]; exact im _ (c1 g) K hK
    · rintro _ i ⟨n, g', rfl⟩; exact ⟨0 + n, g * g', by rw [FANTIGHT.Rm_zL, F16.Glue.geometricRepresentation_mul_apply]⟩
  · refine fun_inv hω hM hk hf cjL (fun K hK => im _ c3 K hK) ?_ z
    rintro _ i ⟨n, g, rfl⟩
    refine ⟨-n, g, ?_⟩
    show conj _ = _
    rw [zL_apply, zL_apply]; unfold conj; push_cast
    rw [neg_mul, Real.cos_neg, Real.sin_neg, neg_smul]
  · have h : ∀ (n : ℕ) z, f (zpw χ n z) = f z := fun n => by
      induction n with
      | zero => intro z; rw [Nat.cast_zero, zpw_zero]
      | succ n ih => intro z; rw [show ((n + 1 : ℕ) : ℤ) = 1 + n by push_cast; ring, zpw_add, zpw_one, z1, ih]
    rw [← zpw_half cs χ z]; exact h _ z

include hω hM hk in
theorem below_iff {f : VV → ℝ} (hf : IsFun cs χ ω k H f) (L : VV →ₗ[ℝ] ℝ) : (∀ z, L z ≤ f z) ↔ Below cs χ ω H L := by
  have hF := FANTIGHT.fan hω hM hk
  have hcov : ∀ z, ∃ c ∈ Xi cs χ ω k, z ∈ coneOf (xiRay χ k) c := fun z => hF.2.2.2.2 z trivial
  constructor
  · intro h n g i; rw [← hf.2 _ i ⟨n, g, rfl⟩]; exact h _
  · intro h z
    refine FANTIGHT.below_le hω hM hk hf.1 (fun v hv => ?_) z
    obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk hv
    have h1 := h n g i
    rw [← hf.2 _ i ⟨n, g, rfl⟩, ← e, map_smul, smul_eq_mul, FANTHM2.f_smul (cs := cs) (χ := χ) (ω := ω) hf.1 hcov zero_le_two] at h1
    linarith

/-- equality at a sum of vectors of one cone gives equality at each of them -/
theorem tight_sum {f : VV → ℝ} (hf : LinearOnCones cs χ ω k f) {L : VV →ₗ[ℝ] ℝ} (hL : ∀ z, L z ≤ f z) {K : Set VV} (hK : K ∈ cones cs χ ω k) (s : Finset ℕ) (z : ℕ → VV)
    (hz : ∀ j ∈ s, z j ∈ K) (h : L (∑ j ∈ s, z j) = f (∑ j ∈ s, z j)) : ∀ j ∈ s, L (z j) = f (z j) := by
  obtain ⟨L', hL'⟩ := hf K hK
  obtain ⟨c, hc, rfl⟩ := hK
  have hm : ∑ j ∈ s, z j ∈ coneOf (xiRay χ k) c := by
    have h1 := FANTIGHT.cone_sum (χ := χ) (k := k) c s (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one) hz
    simpa only [one_smul] using h1
  rw [hL' _ hm, map_sum, map_sum] at h
  have h2 := (Finset.sum_eq_sum_iff_of_le fun j hj => by rw [← hL' _ (hz j hj)]; exact hL (z j)).1 h
  exact fun j hj => (h2 j hj).trans (hL' _ (hz j hj)).symm
end Main

theorem unitProof_FANQIN : UNIT_FANQIN := by
  refine ⟨fun B W _ _ M _ _ cs hM χ ω hω => ⟨vecs_finite hω hM, fun H hH => q_main hω hM hH⟩, fun B W _ _ M _ _ cs hM χ ω hω k hk H hH hs => ⟨?_, fun f hf => ?_⟩⟩
  · obtain ⟨f, hf⟩ := fun_ex hω hM hk hH hs
    exact ⟨f, hf, fun f' hf' => fun_ext hω hM hk hf'.1 hf.1 fun z i h => by rw [hf'.2 z i h, hf.2 z i h]⟩
  · have e : {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ | ∀ z, L z ≤ f z} = {L | Below cs χ ω H L} := Set.ext fun L => below_iff hω hM hk hf L
    refine ⟨fun z => fun_sym hω hM hk hf z, e, by rw [e]; exact (q_main hω hM hH).1, fun L hL => ⟨fun z => ⟨?_, hL z⟩, fun K hK s z hz h => tight_sum hf.1 hL hK s z hz h⟩⟩
    have h1 := hL (-z)
    rw [(fun_sym hω hM hk hf z).2.2.2, map_neg] at h1
    linarith

end FANQIN
