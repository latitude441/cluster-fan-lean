/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Lastletter
public import Library.Steps.Cpfflag

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FANFLAG

open F1 F16 F74
open FANCHAR (Lists lft time IsWindow)
open FANTWO (IsTrans)
open FANPAIRS (vset)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- `F₁` and `F₂` are sets of vertices of `CPF(W)`; any two elements of `F₁` lie in a common facet, any two elements of `F₂` lie in a common
facet, and `(v, v')` is linked (`mixedAdj`) for all `v ∈ F₁`, `v' ∈ F₂`. Then for each integer `s` there are clusters `C`, `D` (listed by `a`, `a'`, with the window
matrix `G` and the transition element `r = r_s(C, D)`) and ONE `g` in `W` such that `F₁` is in `[C, g]_s` and `F₂` is in `[D, g r]_s`. -/
def TWOFLAG : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ F₁ F₂ : Set (CPFVtx B),
      (∀ v ∈ F₁, v ∈ verts (cpf cs χ)) → (∀ v ∈ F₂, v ∈ verts (cpf cs χ)) →
      (∀ v ∈ F₁, ∀ w ∈ F₁, v ≠ w → ∃ A ∈ facets (cpf cs χ), v ∈ A ∧ w ∈ A) → (∀ v ∈ F₂, ∀ w ∈ F₂, v ≠ w → ∃ A ∈ facets (cpf cs χ), v ∈ A ∧ w ∈ A) →
      (∀ v ∈ F₁, ∀ v' ∈ F₂, mixedAdj cs χ ω k v v') →
        ∀ s : ℤ, ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (r g : W), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧ IsTrans χ a a' G s r ∧
          (∀ v ∈ F₁, v ∈ vset χ a g s) ∧ ∀ v ∈ F₂, v ∈ vset χ a' (g * r) s

/-- `Xi` is the set of the vertex sets of the cones of `Fan(W)`; its vertices are the rays, `(false, v)` is `ρ₁(v)` and `(true, v)` is
`ρ₂(v)`. A finite set `S` of rays, any two of which span a cone of `Fan(W)`, spans a cone of `Fan(W)`. -/
def FANISFLAG : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ S : Finset (XiVtx B),
      (∀ x ∈ S, {x} ∈ Xi cs χ ω k) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → {x, y} ∈ Xi cs χ ω k) → S ∈ Xi cs χ ω k

/-- The same with cones as sets of points: `coneOf (xiRay χ k) c` is the cone over the rays of `c`. If any two of the rays in `S` lie in a common cone of `Fan(W)`, then the cone over
`S` is a cone of `Fan(W)`. -/
def CONEFLAG : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ S : Finset (XiVtx B), (∀ x ∈ S, {x} ∈ Xi cs χ ω k) →
      (∀ x ∈ S, ∀ y ∈ S, ∃ c ∈ Xi cs χ ω k, xiRay χ k x ∈ coneOf (xiRay χ k) c ∧ xiRay χ k y ∈ coneOf (xiRay χ k) c) →
        S ∈ Xi cs χ ω k ∧ ∃ c ∈ Xi cs χ ω k, coneOf (xiRay χ k) S = coneOf (xiRay χ k) c

def UNIT_FANFLAG : Prop := TWOFLAG ∧ FANISFLAG ∧ CONEFLAG

end FANFLAG

namespace FANFLAG

open F1 F16 F74 FANPLACE FANCONE FANWEIGHT
open FANCHAR (Lists lft time IsWindow)
open FANTWO (IsTrans yG)
open FANPAIRS (vset cls)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Joint
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

include hM hω in
/-- If `t_b = s + h` and `g` fixes each vector of the finite set `S`, then `g l_b - l_b` is a combination with coefficients `≥ 0` of roots `d_p`, `s ≤ t_p ≤ s + h - 1`, that are
orthogonal to all vectors of `S`. -/
theorem cone_set {b : ℤ × B} (hb : Pl χ b) {s : ℤ} (hs : b.1 = s + χ.order) (S : Finset (B →₀ ℝ)) {g : W} (hg : ∀ u ∈ S, ρ g u = u) :
    ∃ (J : Finset B) (c : B → ℝ) (p : B → ℤ × B), (∀ j, 0 ≤ c j) ∧ (∀ j ∈ J, p j ∈ Win χ s) ∧ (∀ j ∈ J, ∀ u ∈ S, ip M (dd χ (p j)) u = 0) ∧
      ρ g (ll χ ω b) - ll χ ω b = ∑ j ∈ J, c j • dd χ (p j) := by
  have hf := (frame B W M cs hM χ ω hω s).2.2.1
  have pl : ∀ β ∈ roots cs, LASTLETTER.Ps cs (Fs χ s) β → ∃ z, Pl χ z ∧ s ≤ z.1 ∧ z.1 ≤ s + χ.order - 1 ∧ β = dd χ z := fun β hβ hp =>
    (hf β).1 ⟨ρ (Fs χ s)⁻¹ β, ⟨F16.Glue.geometricRepresentation_mem_roots cs _ hβ, hp⟩, (LASTLETTER.ap_inv cs _ _).symm⟩
  obtain ⟨c, β, c1, c2, c3⟩ := LASTLETTER.fix_cone_set cs (Fs χ s) S (lam := ll χ ω b) (g := g) (fun β hβ hp _ => by
    obtain ⟨z, z1, z2, z3, rfl⟩ := pl β hβ hp
    exact n2 cs χ hM hω z1 hb (by omega) (by omega)) hg
  have h3 : ∀ j, ∃ p, c j ≠ 0 → p ∈ Win χ s ∧ β j = dd χ p := by
    intro j
    by_cases h : c j = 0
    · exact ⟨b, fun h' => absurd h h'⟩
    · obtain ⟨z, z1, z2, z3, z4⟩ := pl (β j) (c2 j h).1 (c2 j h).2.1
      exact ⟨z, fun _ => ⟨(mem_Win cs χ).2 ⟨z1, z2, z3⟩, z4⟩⟩
  choose p hp using h3
  refine ⟨Finset.univ.filter fun j => c j ≠ 0, c, p, c1, fun j hj => (hp j (Finset.mem_filter.1 hj).2).1, fun j hj u hu => ?_, ?_⟩
  · have hj' := (Finset.mem_filter.1 hj).2
    rw [← (hp j hj').2]; exact (c2 j hj').2.2 u hu
  · rw [c3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : c j = 0
    · simp [h]
    · rw [ite_eq_left h, (hp j h).2]

include hM hω in
/-- `A` is a finite set of places, and `Y i`, `i ∈ ι`, are vectors such that, for the roots that are orthogonal to all `l_a`, `a ∈ A`, the
condition "orthogonal to `Y i`" is the condition "orthogonal to `l_x` for all `x ∈ S i`" for a set `S i` of places. If some `g₀` fixes all `l_a` and maps `l_b` to `v`, and for each
`i` some `g_i` fixes all `l_a` and `Y i` and maps `l_b` to `v`, then ONE `w` fixes all `l_a` and all `Y i` and maps `l_b` to `v`. -/
theorem joint_set {b : ℤ × B} (hb : Pl χ b) (A : Finset (ℤ × B)) (hA : ∀ a ∈ A, Pl χ a) {ι : Type} (Y : ι → B →₀ ℝ) (S : ι → Finset (ℤ × B)) (hS : ∀ i, ∀ x ∈ S i, Pl χ x)
    (hY : ∀ i, ∀ β ∈ roots cs, (∀ x ∈ A, ip M β (ll χ ω x) = 0) → (ip M β (Y i) = 0 ↔ ∀ x ∈ S i, ip M β (ll χ ω x) = 0)) {v : B →₀ ℝ}
    (h0 : ∃ g : W, (∀ a ∈ A, ρ g (ll χ ω a) = ll χ ω a) ∧ ρ g (ll χ ω b) = v)
    (h : ∀ i, ∃ g : W, (∀ a ∈ A, ρ g (ll χ ω a) = ll χ ω a) ∧ ρ g (Y i) = Y i ∧ ρ g (ll χ ω b) = v) :
    ∃ w : W, (∀ a ∈ A, ρ w (ll χ ω a) = ll χ ω a) ∧ (∀ i, ρ w (Y i) = Y i) ∧ ρ w (ll χ ω b) = v := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℤ, b.1 = s + χ.order := ⟨b.1 - χ.order, by ring⟩
  have hf := (frame B W M cs hM χ ω hω s).2.2.1
  have hdr : ∀ z : ℤ × B, dd χ z ∈ roots cs := fun z => ⟨Fs χ z.1, z.2, rfl⟩
  -- a vector that is positive on the roots of the window
  let ξ : B →₀ ℝ := ρ (Fs χ s) (∑ i, ω i)
  have hξ : ∀ z ∈ Win χ s, 0 < ip M (dd χ z) ξ := by
    intro z hz
    obtain ⟨z1, z2, z3⟩ := (mem_Win cs χ).1 hz
    obtain ⟨β, hβ, he⟩ := (hf (dd χ z)).2 ⟨z, z1, z2, z3, rfl⟩
    have e1 : gf β (∑ i, ω i) = ∑ j, β j := by
      rw [CPFFLAG.gf_exp]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : gf (simpleRoot j) (∑ i, ω i) = 1 := by
        rw [map_sum, Finset.sum_congr rfl fun i _ => hω i j]; simp
      rw [this, mul_one]
    have e2 : 0 < ∑ j, β j := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hβ.2 j) fun h0 => ?_
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hβ.2 j).1 h0.symm
      exact F16.Glue.root_ne_zero cs hβ.1 (Finsupp.ext fun j => h1 j (Finset.mem_univ j))
    show 0 < 2 * gf (dd χ z) (ρ (Fs χ s) (∑ i, ω i))
    rw [he, F16.Glue.geometricForm_geometricRepresentation, e1]; linarith
  -- the element k
  obtain ⟨k, ⟨hk1, hk2⟩, hmin⟩ := Set.exists_min_image {k : W | (∀ a ∈ A, ρ k (ll χ ω a) = ll χ ω a) ∧ ∀ i, ρ k (Y i) = Y i} (fun k => ip M (ρ k v) ξ) (Set.toFinite _)
    ⟨1, fun a _ => F16.Glue.geometricRepresentation_one_apply cs _, fun i => F16.Glue.geometricRepresentation_one_apply cs _⟩
  have anti : ∀ z ∈ Win χ s, (∀ a ∈ A, ip M (dd χ z) (ll χ ω a) = 0) → (∀ i, ip M (dd χ z) (Y i) = 0) → ip M (dd χ z) (ρ k v) ≤ 0 := by
    intro z hz h1 h2
    have hr : ∀ u, ρ (Fs χ z.1 * cs.simple z.2 * (Fs χ z.1)⁻¹) u = u - ip M (dd χ z) u • dd χ z := fun u =>
      F16.Glue.geometricRepresentation_conj_apply cs (Fs χ z.1) z.2 u
    have h3 := hmin (Fs χ z.1 * cs.simple z.2 * (Fs χ z.1)⁻¹ * k) ⟨fun a ha => by rw [mulA, hk1 a ha, hr, h1 a ha, zero_smul, sub_zero],
      fun i => by rw [mulA, hk2 i, hr, h2 i, zero_smul, sub_zero]⟩
    rw [mulA, hr, ip_sub, ip_smul] at h3
    by_contra h4
    have := mul_pos (not_le.1 h4) (hξ z hz)
    linarith
  -- the canonical decomposition of k v - l_b
  obtain ⟨g0, hg0, hg0'⟩ := h0
  obtain ⟨Z, e, hZ⟩ := canon_ex cs χ hM hω s (ρ k v - ll χ ω b)
  obtain ⟨J, c, p, c1, c2, c3, c4⟩ := cone_set cs χ hM hω hb hs (A.image (ll χ ω)) (g := k * g0) (fun u hu => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu; rw [mulA, hg0 a ha, hk1 a ha])
  rw [mulA, hg0'] at c4
  have hwin : ∀ z ∈ Z, z ∈ Win χ s := by
    have hn : Nonneg χ ω s (ρ k v - ll χ ω b) := by
      intro i
      rw [c4, ip_sum]
      exact Finset.sum_nonneg fun j hj => by rw [ip_smul]; exact mul_nonneg (c1 j) (nn_root cs χ hM hω (c2 j hj) i)
    intro z hz
    exact (mem_Win cs χ).2 ⟨(hZ.1.1 z hz).1, canon1 cs χ hM hω hZ.1 hZ.2.1 hZ.2.2 hn z hz⟩
  have hoA : ∀ z ∈ Z, ∀ a ∈ A, ip M (dd χ z) (ll χ ω a) = 0 := fun z hz a ha =>
    CPFFLAG.pieces_zero cs χ hM hω (fun j _ => c1 j) c2 c4 hZ (hA a ha) (fun j hj => c3 j hj _ (Finset.mem_image_of_mem _ ha)) z hz
  have hoY : ∀ z ∈ Z, ∀ i, ip M (dd χ z) (Y i) = 0 := by
    intro z hz i
    obtain ⟨g, g1, g2, g3⟩ := h i
    obtain ⟨J, c, p, c1, c2, c3, c4⟩ := cone_set cs χ hM hω hb hs (insert (Y i) (A.image (ll χ ω))) (g := k * g) (fun u hu => by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · rw [mulA, g2, hk2]
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu; rw [mulA, g1 a ha, hk1 a ha])
    rw [mulA, g3] at c4
    refine (hY i _ (hdr z) (hoA z hz)).2 fun x hx => ?_
    refine CPFFLAG.pieces_zero cs χ hM hω (fun j _ => c1 j) c2 c4 hZ (hS i x hx) (fun j hj => ?_) z hz
    exact (hY i _ (hdr _) fun a ha => c3 j hj _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))).1 (c3 j hj _ (Finset.mem_insert_self _ _)) x hx
  -- the norm
  have hsum : ∀ u, ip M (ρ k v - ll χ ω b) u = ∑ z ∈ Z, e z * ip M (dd χ z) u := fun u => by
    conv_lhs => rw [hZ.2.2]
    rw [ip_sum]; exact Finset.sum_congr rfl fun z _ => by rw [ip_smul]
  have a1 : ip M (ρ k v - ll χ ω b) (ρ k v) ≤ 0 := by
    rw [hsum]
    exact Finset.sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (hZ.2.1 z hz).le (anti z (hwin z hz) (hoA z hz) (hoY z hz))
  have a2 : ip M (ρ k v - ll χ ω b) (ll χ ω b) ≤ 0 := by
    rw [hsum]
    refine Finset.sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (hZ.2.1 z hz).le ?_
    obtain ⟨z1, z2, z3⟩ := (mem_Win cs χ).1 (hwin z hz)
    exact n2 cs χ hM hω z1 hb (by omega) (by omega)
  have a3 : ip M (ρ k v) (ρ k v) = ip M (ll χ ω b) (ll χ ω b) := by rw [ip_rep, ← hg0', ip_rep]
  have a5 : ρ k v = ll χ ω b := by
    refine sub_eq_zero.1 (LASTLETTER.ip_self cs ?_)
    rw [LASTLETTER.ip_sub']; rw [ip_sub] at a1 a2
    rw [ip_sub, ip_sub]
    have := ip_symm (M := M) (ρ k v) (ll χ ω b)
    linarith
  refine ⟨k⁻¹, fun a ha => ?_, fun i => ?_, ?_⟩
  · conv_lhs => rw [← hk1 a ha]
    exact LASTLETTER.inv_ap cs k _
  · conv_lhs => rw [← hk2 i]
    exact LASTLETTER.inv_ap cs k _
  · rw [← a5]; exact LASTLETTER.inv_ap cs k v

end Joint

section Two
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-! ### Lifts of labels -/

include hM in
/-- the label and the number of a lift are given by its time and its root -/
theorem lift_inj {v w : B →₀ ℝ} (hv : v ∈ aPos cs) (hw : w ∈ aPos cs) {m n : ℤ} (ht : time χ v m = time χ w n) (h : lft χ m v = lft χ n w) : v = w ∧ m = n := by
  have b1 : HXT41.levIdx χ v ≤ χ.order + 1 := (F79.Base.spec cs hM χ hv).1
  have b2 : HXT41.levIdx χ w ≤ χ.order + 1 := (F79.Base.spec cs hM χ hw).1
  have hmn : m = n := by
    unfold time at ht
    have b3 : (HXT41.levIdx χ v : ℤ) ≤ χ.order + 1 := by exact_mod_cast b1
    have b4 : (HXT41.levIdx χ w : ℤ) ≤ χ.order + 1 := by exact_mod_cast b2
    have b5 : (0 : ℤ) ≤ HXT41.levIdx χ v := by positivity
    have b6 : (0 : ℤ) ≤ HXT41.levIdx χ w := by positivity
    have hLp : (0 : ℤ) < χ.order + 2 := by positivity
    by_contra hn
    rcases lt_or_gt_of_ne hn with h' | h' <;> nlinarith
  subst hmn
  refine ⟨?_, rfl⟩
  have h1 := congrArg (lft χ (-m)) h
  rwa [← FANTWO.lft_add, ← FANTWO.lft_add, neg_add_cancel, FANFLIP.lft_zero, FANFLIP.lft_zero] at h1

include hM hω in
/-- two lifts of the labels of one cluster are compatible -/
theorem lif_compat {a : B → B →₀ ℝ} (ha : Lists χ a) {x y : ℤ × B} (hx : Lif χ a x) (hy : Lif χ a y) (hne : x ≠ y) (h0 : y.1 ≤ x.1) (h1 : x.1 ≤ y.1 + χ.order + 1) :
    ip M (dd χ y) (ll χ ω x) = 0 := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [n1e cs χ hM hω hy.1 hx.1 h, ite_eq_right hne.symm]
  · rw [ipdl cs χ hM hω hx.1]
    exact (FANCONE.clu cs χ hM ha).van _ _ _ _ ((mem_lif cs χ hM ha y).1 hy).2 ((mem_lif cs χ hM ha x).1 hx).2 h (by rw [SGINST.gal_h]; omega)

/-! ### Vertices of the sets `[C, g]_s` -/

variable {a a' : B → B →₀ ℝ} {G G' : Matrix B B ℝ} {s : ℤ}

theorem smul_neg1 (m : ℤ) (v : B →₀ ℝ) : ((-1 : ℝ) ^ m) • ((-1 : ℝ) ^ m) • v = v := by rw [smul_smul, ← mul_zpow]; norm_num

/-- the vector of a vertex of `[C, g]_s` -/
theorem vset_pt {g : W} {v : CPFVtx B} (hv : v ∈ vset χ a g s) {m : ℤ} (h1 : s ≤ time χ v.root m) (h2 : time χ v.root m ≤ s + χ.order + 1) :
    ((-1 : ℝ) ^ m) • v.pt = ρ g (lft χ m (xv χ v.root)) := by
  obtain ⟨i, n, t1, t2, rfl⟩ := hv
  obtain rfl : m = n := FANTWO.time_inj cs χ h1 h2 t1 t2
  exact smul_neg1 m _

/-- a vertex with a label of `C` and the right vector is in `[C, g]_s` -/
theorem vset_of {g : W} {v : CPFVtx B} {i : B} (hi : v.root = a i) {m : ℤ} (h1 : s ≤ time χ v.root m) (h2 : time χ v.root m ≤ s + χ.order + 1)
    (h : ((-1 : ℝ) ^ m) • v.pt = ρ g (lft χ m (xv χ v.root))) : v ∈ vset χ a g s := by
  refine ⟨i, m, hi ▸ h1, hi ▸ h2, ?_⟩
  obtain ⟨b, y⟩ := v
  simp only at hi h
  unfold cls
  rw [← hi, ← h, smul_neg1]

theorem vset_root {g : W} {v : CPFVtx B} (hv : v ∈ vset χ a g s) : ∃ i m, v.root = a i ∧ s ≤ time χ v.root m ∧ time χ v.root m ≤ s + χ.order + 1 := by
  obtain ⟨i, n, t1, t2, rfl⟩ := hv
  exact ⟨i, n, rfl, t1, t2⟩

include hM in
/-- the column of the window matrix, and `y^s_C(b)`, depend on the label of `b` only -/
theorem yG_label {a'' : B → B →₀ ℝ} {G'' : Matrix B B ℝ} (ha : Lists χ a) (ha' : Lists χ a') (hG : IsWindow χ a a' G) (hG'' : IsWindow χ a a'' G'') {j j' : B} (h : a' j = a'' j') (m : ℤ) :
    yG χ a a' G s j m = yG χ a a'' G'' s j' m := by
  have h1 : IsWindow χ a a' (fun i l => if l = j then G'' i j' else G i l) := by
    intro l
    by_cases hl : l = j
    · subst hl; simp only [if_true]; rw [h]; exact hG'' j'
    · simp only [hl, if_false]; exact hG l
  have h2 := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1.unique hG h1
  have h3 : ∀ i, G i j = G'' i j' := fun i => by
    have := congrFun (congrFun h2 i) j
    simpa using this
  unfold FANTWO.yG FANCUTF.yv
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  rw [h3 i, h]

/-! ### Two linked facets -/

/-- `F₁` is in `[C, g]_s` and `F₂` is in `[D, g r_s(C, D)]_s` for one `(C, D, g)` -/
def Cone2 (χ : Bicolouring cs) (F₁ F₂ : Set (CPFVtx B)) (s : ℤ) : Prop :=
  ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (r g : W), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧ IsTrans χ a a' G s r ∧
    (∀ v ∈ F₁, v ∈ vset χ a g s) ∧ ∀ v ∈ F₂, v ∈ vset χ a' (g * r) s

include hM in
theorem ex_window (ha : Lists χ a) (ha' : Lists χ a') : ∃ G : Matrix B B ℝ, IsWindow χ a a' G := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1.exists

include hM in
/-- each set `[C, g]_s` is a facet -/
theorem vset_facet (ha : Lists χ a) (g : W) (s : ℤ) : ∃ A ∈ facets (cpf cs χ), (A : Set (CPFVtx B)) = vset χ a g s := by
  classical
  have cl := FANPAIRS.unitProof_FANPAIRS.1 B W M cs hM χ
  have hsub : ∀ v, v ∈ vset χ a g s → v ∈ verts (cpf cs χ) := by
    rintro v ⟨i, m, -, -, rfl⟩
    exact (cl.2.1.1 _).2 ⟨a i, FANCHAR.mem_ap cs χ ha i, m, g, rfl⟩
  have e : (((verts (cpf cs χ)).filter (· ∈ vset χ a g s) : Finset (CPFVtx B)) : Set (CPFVtx B)) = vset χ a g s := by
    ext v
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub v h, h⟩⟩
  exact ⟨_, (FANPAIRS.facet_iff cs χ hM s _).2 ⟨a, g, ha, e⟩, e⟩

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hω hk in
theorem cone2_facets {F₁ F₂ : Set (CPFVtx B)} (h : Cone2 cs χ F₁ F₂ s) :
    ∃ A ∈ facets (cpf cs χ), ∃ A' ∈ facets (cpf cs χ), (∀ v ∈ A, ∀ v' ∈ A', mixedAdj cs χ ω k v v') ∧ (∀ v ∈ F₁, v ∈ A) ∧ ∀ v ∈ F₂, v ∈ A' := by
  obtain ⟨a, a', G, r, g, ha, ha', hG, hr, h1, h2⟩ := h
  obtain ⟨A, hA, eA⟩ := vset_facet cs χ hM ha g s
  obtain ⟨A', hA', eA'⟩ := vset_facet cs χ hM ha' (g * r) s
  refine ⟨A, hA, A', hA', fun v hv v' hv' => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · refine (FANPAIRS.pairs_iff cs χ hM ha ha' hG hω hk s r hr g (g * r)).2 rfl v ?_ v' ?_
    · rw [← eA]; exact hv
    · rw [← eA']; exact hv'
  · rw [← Finset.mem_coe, eA]; exact h1 v hv
  · rw [← Finset.mem_coe, eA']; exact h2 v hv

include hM hω hk in
theorem facets_cone2 {A A' : Finset (CPFVtx B)} (hA : A ∈ facets (cpf cs χ)) (hA' : A' ∈ facets (cpf cs χ)) (h : ∀ v ∈ A, ∀ v' ∈ A', mixedAdj cs χ ω k v v') (s : ℤ)
    {F₁ F₂ : Set (CPFVtx B)} (h1 : ∀ v ∈ F₁, v ∈ A) (h2 : ∀ v ∈ F₂, v ∈ A') : Cone2 cs χ F₁ F₂ s := by
  obtain ⟨a, g, ha, e⟩ := (FANPAIRS.facet_iff cs χ hM s A).1 hA
  obtain ⟨a', g', ha', e'⟩ := (FANPAIRS.facet_iff cs χ hM s A').1 hA'
  obtain ⟨G, hG⟩ := ex_window cs χ hM ha ha'
  obtain ⟨r, hr⟩ := FANTWO.trans_exists cs χ hM ha ha' hG s
  have h3 := (FANPAIRS.pairs_iff cs χ hM ha ha' hG hω hk s r hr g g').1 (by rw [← e, ← e']; exact h)
  exact ⟨a, a', G, r, g, ha, ha', hG, hr, fun v hv => by rw [← e]; exact h1 v hv, fun v hv => by rw [← h3, ← e']; exact h2 v hv⟩

include hM hω hk in
theorem cone2_time {F₁ F₂ : Set (CPFVtx B)} (h : Cone2 cs χ F₁ F₂ s) (s' : ℤ) : Cone2 cs χ F₁ F₂ s' := by
  obtain ⟨A, hA, A', hA', h1, h2, h3⟩ := cone2_facets cs χ hM hω hk h
  exact facets_cone2 cs χ hM hω hk hA hA' h1 s' h2 h3

end Two

section Step
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

theorem cj (g : W) (u : B →₀ ℝ) : ρ (χ.prod false * g * χ.prod false) (ρ (χ.prod false) u) = ρ (χ.prod false) (ρ g u) := by rw [mulA, mulA, c0c0]

include hM hω hk in
/-- a new vertex `v` of the first copy. -/
theorem step {F₂ : Set (CPFVtx B)} {F : Finset (CPFVtx B)} {v : CPFVtx B} (hvF : v ∉ F) (hV : ∀ w ∈ insert v F, w ∈ verts (cpf cs χ))
    (hP : ∀ w ∈ insert v F, ∀ w' ∈ insert v F, w ≠ w' → ∃ A ∈ facets (cpf cs χ), w ∈ A ∧ w' ∈ A) (hV₂ : ∀ v' ∈ F₂, v' ∈ verts (cpf cs χ))
    (hL : ∀ w ∈ insert v F, ∀ v' ∈ F₂, mixedAdj cs χ ω k w v') (ih : ∀ s, Cone2 cs χ (F : Set (CPFVtx B)) F₂ s) : ∃ s, Cone2 cs χ ((insert v F : Finset (CPFVtx B)) : Set (CPFVtx B)) F₂ s := by
  classical
  have hvI : v ∈ insert v F := Finset.mem_insert_self v F
  have hFI : ∀ w ∈ F, w ∈ insert v F := fun w hw => Finset.mem_insert_of_mem hw
  have hα : v.root ∈ aPos cs := ((F44.Vert.mem_verts_cpf cs χ v).1 (hV v hvI)).1
  have l0 : ∀ z : B →₀ ℝ, lft χ 0 z = z := FANPAIRS.lft_zero cs χ
  -- the time `s = t_v - h`
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = time χ v.root 0 - χ.order := ⟨_, rfl⟩
  have hv1 : s ≤ time χ v.root 0 := by have := χ.order.cast_nonneg (α := ℤ); omega
  have hv2 : time χ v.root 0 ≤ s + χ.order + 1 := by omega
  obtain ⟨b, b1, b2, b3, b4⟩ := LASTLETTER.ex_lift cs χ hM hω hα 0
  rw [l0] at b3 b4
  have bs : b.1 = s + χ.order := by omega
  -- one facet for `F + v`
  obtain ⟨A₁, hA₁, hF₁⟩ := CPFFLAG.flag_core cs χ hM ((insert v F : Finset (CPFVtx B)) : Set (CPFVtx B)) hV fun w hw w' hw' hne => by
    obtain ⟨A, hA, h1⟩ := hP w hw w' hw' hne
    exact ⟨A, CPFFLAG.facet_mem cs χ hA, h1⟩
  have hcpf : insert v F ∈ cpf cs χ := (F16.CpfApi.cpf_isComplex cs χ).2 A₁ (CPFFLAG.facet_mem cs χ hA₁) _ hF₁
  obtain ⟨a₁, g₁, ha₁, e₁⟩ := (FANPAIRS.facet_iff cs χ hM s A₁).1 hA₁
  have h₁ : ∀ w ∈ insert v F, w ∈ vset χ a₁ g₁ s := fun w hw => by rw [← e₁]; exact hF₁ w hw
  obtain ⟨a₀, a', G₀, r₀, g₀, ha₀, ha', hG₀, hr₀, hF, hF2⟩ := ih s
  -- the places of the labels
  have hp : ∀ w : CPFVtx B, ∃ q : (ℤ × B) × ℤ, w ∈ insert v F → q.1.1 = time χ w.root q.2 ∧ s ≤ q.1.1 ∧ q.1.1 ≤ s + χ.order + 1 ∧
      dd χ q.1 = ρ (χ.prod false) (lft χ q.2 w.root) ∧ ll χ ω q.1 = ρ (χ.prod false) (lft χ q.2 (xv χ w.root)) ∧ Lif χ a₁ q.1 := by
    intro w
    by_cases hw : w ∈ insert v F
    · obtain ⟨i, m, er, t1, t2⟩ := vset_root cs χ (h₁ w hw)
      obtain ⟨x, x1, x2, x3, x4⟩ := LASTLETTER.ex_lift cs χ hM hω (FANCHAR.mem_ap cs χ ha₁ i) m
      exact ⟨(x, m), fun _ => ⟨by rw [er]; exact x2, by rw [x2, ← er]; exact t1, by rw [x2, ← er]; exact t2, by rw [er]; exact x3, by rw [er]; exact x4, ⟨x1, i, m, x2, x3⟩⟩⟩
    · exact ⟨(b, 0), fun h => absurd h hw⟩
  choose q hq using hp
  have hrt : ∀ w ∈ insert v F, w.root ∈ aPos cs := fun w hw => ((F44.Vert.mem_verts_cpf cs χ w).1 (hV w hw)).1
  have hdi : ∀ u u' : B →₀ ℝ, ρ (χ.prod false) u = ρ (χ.prod false) u' → u = u' := fun u u' h => F16.Glue.geometricRepresentation_apply_injective cs _ h
  have qw : ∀ w ∈ insert v F, s ≤ time χ w.root (q w).2 ∧ time χ w.root (q w).2 ≤ s + χ.order + 1 := fun w hw => by
    obtain ⟨q1, q2, q3, -⟩ := hq w hw; rw [← q1]; exact ⟨q2, q3⟩
  have qinj : ∀ w ∈ insert v F, ∀ w' ∈ insert v F, (q w).1 = (q w').1 → w = w' := by
    intro w hw w' hw' e
    obtain ⟨q1, -, -, q4, -⟩ := hq w hw
    obtain ⟨p1, -, -, p4, -⟩ := hq w' hw'
    obtain ⟨e1, e2⟩ := lift_inj cs χ hM (hrt w hw) (hrt w' hw') (m := (q w).2) (n := (q w').2) (by rw [← q1, ← p1, e]) (hdi _ _ (by rw [← q4, ← p4, e]))
    have p5 := vset_pt cs χ (h₁ w hw) (qw w hw).1 (qw w hw).2
    have p6 := vset_pt cs χ (h₁ w' hw') (qw w' hw').1 (qw w' hw').2
    rw [e1, e2, ← p6] at p5
    have p7 := congrArg (fun u => ((-1 : ℝ) ^ (q w').2) • u) p5
    simp only [smul_neg1] at p7
    obtain ⟨c, y⟩ := w
    obtain ⟨c', y'⟩ := w'
    simp only at e1 p7
    rw [e1, p7]
  have qv2 : (q v).2 = 0 := FANTWO.time_inj cs χ (qw v hvI).1 (qw v hvI).2 hv1 hv2
  have qv : (q v).1 = b := by
    obtain ⟨q1, -, -, q4, -⟩ := hq v hvI
    rw [qv2] at q1 q4
    rw [l0] at q4
    refine place_eq cs χ (by rw [q1, b2]) ?_
    have h6 : dd χ (q v).1 = dd χ b := by rw [q4, b3]
    rw [dd_rt, dd_rt] at h6
    exact hdi _ _ h6
  -- the set `A₀`
  obtain ⟨A, hAd⟩ : ∃ A : Finset (ℤ × B), A = F.image fun w => (q w).1 := ⟨_, rfl⟩
  have mA : ∀ x, x ∈ A ↔ ∃ w ∈ F, (q w).1 = x := fun x => by rw [hAd, Finset.mem_image]
  have hA : Fam χ ω s A := by
    refine ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := (mA x).1 hx
      obtain ⟨-, q2, q3, -, -, q6⟩ := hq w (hFI w hw)
      exact ⟨q6.1, q2, q3⟩
    · obtain ⟨w, hw, rfl⟩ := (mA x).1 hx
      obtain ⟨w', hw', rfl⟩ := (mA y).1 hy
      obtain ⟨-, q2, q3, -, -, q6⟩ := hq w (hFI w hw)
      obtain ⟨-, p2, p3, -, -, p6⟩ := hq w' (hFI w' hw')
      exact lif_compat cs χ hM hω ha₁ q6 p6 hne hle (by omega)
  have hbLif : Lif χ a₁ b := by rw [← qv]; exact (hq v hvI).2.2.2.2.2
  have hbL : LASTLETTER.Letter χ ω s A b := by
    refine ⟨b1, by omega, by omega, fun h => ?_, fun x hx => ?_⟩
    · obtain ⟨w, hw, e⟩ := (mA b).1 h
      exact hvF (qinj w (hFI w hw) v hvI (e.trans qv.symm) ▸ hw)
    · have hne : x ≠ b := by
        rintro rfl
        obtain ⟨w, hw, e⟩ := (mA x).1 hx
        exact hvF (qinj w (hFI w hw) v hvI (e.trans qv.symm) ▸ hw)
      obtain ⟨w, hw, rfl⟩ := (mA x).1 hx
      obtain ⟨-, q2, q3, -, -, q6⟩ := hq w (hFI w hw)
      exact ⟨fun h => lif_compat cs χ hM hω ha₁ q6 hbLif hne h (by omega), fun h => lif_compat cs χ hM hω ha₁ hbLif q6 hne.symm h (by omega)⟩
  -- the cluster `C` of the last letters
  obtain ⟨-, a, haL⟩ := LASTLETTER.lone B W M cs hM χ ω hω s A hA
  have hbl := LASTLETTER.ltwo B W M cs hM χ ω hω s A hA b hbL bs
  have ha := haL.1
  have lbl : ∀ w ∈ insert v F, ∃ i, w.root = a i := by
    intro w hw
    have h1 : (q w).1 ∈ A ∨ LASTLETTER.IsLast χ ω s A (q w).1 := by
      rcases Finset.mem_insert.1 hw with h | h
      · right; rw [h, qv]; exact hbl
      · left; exact (mA _).2 ⟨w, h, rfl⟩
    obtain ⟨⟨-, i, m, m1, m2⟩, -, -⟩ := (haL.2 _).1 h1
    obtain ⟨q1, -, -, q4, -⟩ := hq w hw
    exact ⟨i, (lift_inj cs χ hM (hrt w hw) (FANCHAR.mem_ap cs χ ha i) (m := (q w).2) (n := m) (by rw [← q1, m1]) (hdi _ _ (by rw [← q4, m2]))).1⟩
  obtain ⟨G, hG⟩ := ex_window cs χ hM ha ha'
  obtain ⟨r, hr⟩ := FANTWO.trans_exists cs χ hM ha ha' hG s
  obtain ⟨g, hg⟩ : ∃ g, g = g₀ * r₀ * r⁻¹ := ⟨_, rfl⟩
  obtain ⟨k1, k2⟩ := CPFFLAG.keep B W M cs hM χ a₀ a a' G₀ G ha₀ ha ha' hG₀ hG s r₀ r g₀ g hr₀ hr hg (F : Set (CPFVtx B)) F₂ hF hF2 (fun w hw => lbl w (hFI w hw))
  -- an element that puts `F + v` in the right position
  have fixA : ∀ g' : W, (∀ w ∈ F, w ∈ vset χ a₁ g' s ∨ w ∈ vset χ a g' s) → ∀ x ∈ A, ρ (χ.prod false * (g⁻¹ * g') * χ.prod false) (ll χ ω x) = ll χ ω x := by
    intro g' h x hx
    obtain ⟨w, hw, rfl⟩ := (mA x).1 hx
    obtain ⟨-, -, -, -, q5, -⟩ := hq w (hFI w hw)
    have p1 := vset_pt cs χ (k1 hw) (qw w (hFI w hw)).1 (qw w (hFI w hw)).2
    have p2 : ((-1 : ℝ) ^ (q w).2) • w.pt = ρ g' (lft χ (q w).2 (xv χ w.root)) := by
      rcases h w hw with h | h
      · exact vset_pt cs χ h (qw w (hFI w hw)).1 (qw w (hFI w hw)).2
      · exact vset_pt cs χ h (qw w (hFI w hw)).1 (qw w (hFI w hw)).2
    rw [q5, cj, mulA, ← p2, p1, LASTLETTER.inv_ap]
  have movb : ∀ g' : W, (v ∈ vset χ a₁ g' s ∨ v ∈ vset χ a g' s) → ρ (χ.prod false * (g⁻¹ * g') * χ.prod false) (ll χ ω b) = ρ (χ.prod false) (ρ g⁻¹ v.pt) := by
    intro g' h
    have p2 : ((-1 : ℝ) ^ (0 : ℤ)) • v.pt = ρ g' (lft χ 0 (xv χ v.root)) := by
      rcases h with h | h
      · exact vset_pt cs χ h hv1 hv2
      · exact vset_pt cs χ h hv1 hv2
    rw [l0, zpow_zero, one_smul] at p2
    rw [b4, cj, mulA, ← p2]
  -- the twisted vectors
  let ι : Type := {p : B × ℤ // s ≤ time χ (a' p.1) p.2 ∧ time χ (a' p.1) p.2 ≤ s + χ.order + 1 ∧ cls (a' p.1) p.2 (ρ (g * r) (lft χ p.2 (xv χ (a' p.1)))) ∈ F₂}
  let Y : ι → B →₀ ℝ := fun p => ρ (χ.prod false) (yG χ a a' G s p.1.1 p.1.2)
  have hS : ∀ p : ι, ∃ S : Finset (ℤ × B), (∀ x ∈ S, LASTLETTER.Letter χ ω s A x) ∧ ∀ β ∈ roots cs, (∀ x ∈ A, ip M β (ll χ ω x) = 0) → (ip M β (Y p) = 0 ↔ ∀ x ∈ S, ip M β (ll χ ω x) = 0) :=
    fun p => LASTLETTER.rcut B W M cs hM χ ω hω s A hA a haL a' G ha' hG p.1.1 p.1.2 p.2.1 p.2.2.1
  choose S hS1 hS2 using hS
  obtain ⟨w₀, w1, w2, w3⟩ := joint_set cs χ hM hω b1 A (fun x hx => (hA.1 x hx).1) Y S (fun p x hx => (hS1 p x hx).1) hS2 (v := ρ (χ.prod false) (ρ g⁻¹ v.pt))
    ⟨_, fixA g₁ fun w hw => Or.inl (h₁ w (hFI w hw)), movb g₁ (Or.inl (h₁ v hvI))⟩ (by
      rintro ⟨⟨j, m⟩, t1, t2, hv'⟩
      simp only at t1 t2 hv'
      obtain ⟨a₂, a₂', G₂, r₂, g₂, ha₂, ha₂', hG₂, hr₂, h2F, h2v⟩ := (CPFFLAG.linkone B W M cs hM χ ω hω k hk _ hcpf _ (hV₂ _ hv') (fun w hw => hL w hw _ hv')).1 s
      obtain ⟨G₃, hG₃⟩ := ex_window cs χ hM ha ha₂'
      obtain ⟨r₃, hr₃⟩ := FANTWO.trans_exists cs χ hM ha ha₂' hG₃ s
      obtain ⟨g₃, hg₃⟩ : ∃ g₃, g₃ = g₂ * r₂ * r₃⁻¹ := ⟨_, rfl⟩
      obtain ⟨k3, k4⟩ := CPFFLAG.keep B W M cs hM χ a₂ a a₂' G₂ G₃ ha₂ ha ha₂' hG₂ hG₃ s r₂ r₃ g₂ g₃ hr₂ hr₃ hg₃ ((insert v F : Finset (CPFVtx B)) : Set (CPFVtx B)) {cls (a' j) m (ρ (g * r) (lft χ m (xv χ (a' j))))} h2F
        (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact h2v) lbl
      refine ⟨_, fixA g₃ fun w hw => Or.inr (k3 (hFI w hw)), ?_, movb g₃ (Or.inr (k3 hvI))⟩
      have h4 := k4 (Set.mem_singleton _)
      obtain ⟨j', m', er, t3, t4⟩ := vset_root cs χ h4
      have er' : a' j = a₂' j' := er
      have p1 := vset_pt cs χ h4 (m := m) t1 t2
      have p2 : ((-1 : ℝ) ^ m) • (cls (a' j) m (ρ (g * r) (lft χ m (xv χ (a' j))))).pt = ρ (g * r) (lft χ m (xv χ (a' j))) := smul_neg1 m _
      rw [p2] at p1
      have p3 : ρ g (yG χ a a' G s j m) = ρ g₃ (yG χ a a' G s j m) := by
        have e5 : ρ (g₃ * r₃) (lft χ m (xv χ (a₂' j'))) = ρ g₃ (yG χ a a₂' G₃ s j' m) := by rw [mulA, hr₃ j' m (er' ▸ t1) (er' ▸ t2)]
        rw [mulA, hr j m t1 t2] at p1
        rw [p1]
        show ρ (g₃ * r₃) (lft χ m (xv χ (a' j))) = _
        rw [er', e5, yG_label cs χ hM ha ha' hG hG₃ er' m]
      show ρ (χ.prod false * (g⁻¹ * g₃) * χ.prod false) (ρ (χ.prod false) (yG χ a a' G s j m)) = ρ (χ.prod false) (yG χ a a' G s j m)
      rw [cj, mulA, ← p3, LASTLETTER.inv_ap])
  -- the common cone
  have cj' : ∀ (g : W) (u : B →₀ ℝ), ρ (χ.prod false * g * χ.prod false) u = ρ (χ.prod false) (ρ g (ρ (χ.prod false) u)) := fun g u => by rw [mulA, mulA]
  refine ⟨s, a, a', G, r, g * (χ.prod false * w₀ * χ.prod false), ha, ha', hG, hr, fun w hw => ?_, fun v' hv' => ?_⟩
  · obtain ⟨i, hi⟩ := lbl w hw
    rcases Finset.mem_insert.1 hw with rfl | hwF
    · refine vset_of cs χ hi hv1 hv2 ?_
      rw [zpow_zero, one_smul, l0, mulA, cj', ← b4, w3, c0c0, LASTLETTER.ap_inv]
    · refine vset_of cs χ hi (qw w hw).1 (qw w hw).2 ?_
      obtain ⟨-, -, -, -, q5, -⟩ := hq w hw
      rw [vset_pt cs χ (k1 hwF) (qw w hw).1 (qw w hw).2, mulA cs g, cj', ← q5, w1 _ ((mA _).2 ⟨w, hwF, rfl⟩), q5, c0c0]
  · obtain ⟨j, m, t1, t2, e⟩ := k2 hv'
    refine ⟨j, m, t1, t2, ?_⟩
    have h5 := w2 ⟨(j, m), t1, t2, by rw [← e]; exact hv'⟩
    have h6 : ρ w₀ (ρ (χ.prod false) (yG χ a a' G s j m)) = ρ (χ.prod false) (yG χ a a' G s j m) := h5
    rw [e, mulA cs g r, mulA cs _ r, hr j m t1 t2, mulA cs g, cj', h6, c0c0]

include hM hω hk in
/-- the induction over the vertices of the first copy -/
theorem two_core {F₂ : Set (CPFVtx B)} (hV₂ : ∀ v ∈ F₂, v ∈ verts (cpf cs χ)) (hP₂ : ∀ v ∈ F₂, ∀ w ∈ F₂, v ≠ w → ∃ A ∈ facets (cpf cs χ), v ∈ A ∧ w ∈ A) (F : Finset (CPFVtx B)) :
    (∀ w ∈ F, w ∈ verts (cpf cs χ)) → (∀ w ∈ F, ∀ w' ∈ F, w ≠ w' → ∃ A ∈ facets (cpf cs χ), w ∈ A ∧ w' ∈ A) → (∀ w ∈ F, ∀ v' ∈ F₂, mixedAdj cs χ ω k w v') →
      ∀ s, Cone2 cs χ (F : Set (CPFVtx B)) F₂ s := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro _ _ _ s
    obtain ⟨A', hA', h1⟩ := CPFFLAG.flag_core cs χ hM F₂ hV₂ fun w hw w' hw' hne => by
      obtain ⟨A, hA, h1⟩ := hP₂ w hw w' hw' hne
      exact ⟨A, CPFFLAG.facet_mem cs χ hA, h1⟩
    obtain ⟨a', g', ha', e'⟩ := (FANPAIRS.facet_iff cs χ hM s A').1 hA'
    obtain ⟨D, hD⟩ := FANCHAR.exists_cluster cs χ
    obtain ⟨a, ha, -⟩ := FANCHAR.exists_list cs χ hD
    obtain ⟨G, hG⟩ := ex_window cs χ hM ha ha'
    obtain ⟨r, hr⟩ := FANTWO.trans_exists cs χ hM ha ha' hG s
    exact ⟨a, a', G, r, g' * r⁻¹, ha, ha', hG, hr, fun w hw => absurd hw (by simp), fun w hw => by rw [inv_mul_cancel_right, ← e']; exact h1 w hw⟩
  | insert v F hvF ih =>
    intro h1 h2 h3
    obtain ⟨s₁, h4⟩ := step cs χ hM hω hk hvF h1 h2 hV₂ h3 (ih (fun w hw => h1 w (Finset.mem_insert_of_mem hw))
      (fun w hw w' hw' => h2 w (Finset.mem_insert_of_mem hw) w' (Finset.mem_insert_of_mem hw')) fun w hw => h3 w (Finset.mem_insert_of_mem hw))
    exact cone2_time cs χ hM hω hk h4

end Step

theorem twoflag : TWOFLAG := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω k hk F₁ F₂ hV₁ hV₂ hP₁ hP₂ hL s
  let F : Finset (CPFVtx B) := (verts (cpf cs χ)).filter (· ∈ F₁)
  have mF : ∀ v, v ∈ F ↔ v ∈ F₁ := fun v => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hV₁ v h, h⟩⟩
  obtain ⟨a, a', G, r, g, ha, ha', hG, hr, h1, h2⟩ := two_core cs χ hM hω hk hV₂ hP₂ F (fun w hw => hV₁ w ((mF w).1 hw))
    (fun w hw w' hw' => hP₁ w ((mF w).1 hw) w' ((mF w').1 hw')) (fun w hw => hL w ((mF w).1 hw)) s
  exact ⟨a, a', G, r, g, ha, ha', hG, hr, fun v hv => h1 v ((mF v).2 hv), h2⟩

/-- the faces of the doubled complex -/
theorem mem_Xi {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (S : Finset (XiVtx B)) : S ∈ Xi cs χ ω k ↔ ∃ A ∈ facets (cpf cs χ), ∃ A' ∈ facets (cpf cs χ),
      (∀ v ∈ A, ∀ v' ∈ A', mixedAdj cs χ ω k v v') ∧ (∀ v, XiVtx.mk false v ∈ S → v ∈ A) ∧ ∀ v, XiVtx.mk true v ∈ S → v ∈ A' := by
  unfold Xi
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨T, hT, hS⟩
    unfold xiFacets at hT
    obtain ⟨⟨A, A'⟩, h1, rfl⟩ := Finset.mem_image.1 hT
    rw [F76.XiBase.mem_filter_inst, Finset.mem_product] at h1
    refine ⟨A, h1.1.1, A', h1.1.2, h1.2, fun v hv => ?_, fun v hv => ?_⟩
    · rcases Finset.mem_union.1 (Finset.mem_powerset.1 hS hv) with h | h
      · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
        injection e with _ e; exact e ▸ hw
      · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
        injection e with e _; exact absurd e (by simp)
    · rcases Finset.mem_union.1 (Finset.mem_powerset.1 hS hv) with h | h
      · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
        injection e with e _; exact absurd e (by simp)
      · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
        injection e with _ e; exact e ▸ hw
  · rintro ⟨A, hA, A', hA', h1, h2, h3⟩
    refine ⟨A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true), ?_, Finset.mem_powerset.2 fun x hx => ?_⟩
    · unfold xiFacets
      refine Finset.mem_image.2 ⟨(A, A'), ?_, rfl⟩
      rw [F76.XiBase.mem_filter_inst, Finset.mem_product]
      exact ⟨⟨hA, hA'⟩, h1⟩
    · obtain ⟨e, v⟩ := x
      cases e
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h2 v hx))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (h3 v hx))

theorem fanisflag : FANISFLAG := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk S h1 h2
  have hv : ∀ A ∈ facets (cpf cs χ), ∀ v ∈ A, v ∈ verts (cpf cs χ) := fun A hA v hv => CPFFLAG.face_verts cs χ (CPFFLAG.facet_mem cs χ hA) hv
  have h3 := twoflag B W M cs hM χ ω hω k hk {v | XiVtx.mk false v ∈ S} {v | XiVtx.mk true v ∈ S} (fun v hvS => by
      obtain ⟨A, hA, A', hA', -, h4, -⟩ := (mem_Xi cs χ ω k _).1 (h1 _ hvS)
      exact hv A hA v (h4 v (Finset.mem_singleton_self _))) (fun v hvS => by
      obtain ⟨A, hA, A', hA', -, -, h4⟩ := (mem_Xi cs χ ω k _).1 (h1 _ hvS)
      exact hv A' hA' v (h4 v (Finset.mem_singleton_self _))) (fun v hvS w hwS hne => by
      obtain ⟨A, hA, A', hA', -, h4, -⟩ := (mem_Xi cs χ ω k _).1 (h2 _ hvS _ hwS fun e => hne (by injection e))
      exact ⟨A, hA, h4 v (by simp), h4 w (by simp)⟩) (fun v hvS w hwS hne => by
      obtain ⟨A, hA, A', hA', -, -, h4⟩ := (mem_Xi cs χ ω k _).1 (h2 _ hvS _ hwS fun e => hne (by injection e))
      exact ⟨A', hA', h4 v (by simp), h4 w (by simp)⟩) (fun v hvS w hwS => by
      obtain ⟨A, hA, A', hA', h5, h4, h6⟩ := (mem_Xi cs χ ω k _).1 (h2 _ hvS _ hwS fun e => by injection e with e _; exact absurd e (by simp))
      exact h5 v (h4 v (by simp)) w (h6 w (by simp))) 0
  obtain ⟨A, hA, A', hA', h4, h5, h6⟩ := cone2_facets cs χ hM hω hk h3
  exact (mem_Xi cs χ ω k S).2 ⟨A, hA, A', hA', h4, h5, h6⟩

theorem coneflag : CONEFLAG := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk S h1 h2
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  obtain ⟨hK, -, hli, hint, -⟩ := hF
  have key : ∀ x, {x} ∈ Xi cs χ ω k → ∀ c ∈ Xi cs χ ω k, xiRay χ k x ∈ coneOf (xiRay χ k) c → x ∈ c := by
    intro x hx c hc h
    by_contra hxc
    have h3 : xiRay χ k x ∈ coneOf (xiRay χ k) {x} := ⟨fun _ => 1, fun _ _ => zero_le_one, ((Finset.sum_singleton (fun a => (1 : ℝ) • xiRay χ k a) x).trans (one_smul ℝ _)).symm⟩
    have h4 : xiRay χ k x ∈ coneOf (xiRay χ k) ({x} ∩ c) := by rw [← hint _ hx _ hc]; exact ⟨h3, h⟩
    have h5 : ({x} ∩ c : Finset (XiVtx B)) = ∅ := by
      ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact hxc
    rw [h5] at h4
    obtain ⟨l, -, h6⟩ := h4
    rw [Finset.sum_empty] at h6
    have h7 := (hli _ hx).ne_zero ⟨x, Finset.mem_singleton_self x⟩
    exact h7 h6
  have hS : S ∈ Xi cs χ ω k := fanisflag B W M cs hM χ ω hω k hk S h1 fun x hx y hy _ => by
    obtain ⟨c, hc, h3, h4⟩ := h2 x hx y hy
    refine hK.2 c hc _ fun z hz => ?_
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact key _ (h1 _ hx) c hc h3
    · rw [Finset.mem_singleton.1 hz]; exact key _ (h1 _ hy) c hc h4
  exact ⟨hS, S, hS, rfl⟩

theorem unitProof_FANFLAG : UNIT_FANFLAG := ⟨twoflag, fanisflag, coneflag⟩

end FANFLAG
