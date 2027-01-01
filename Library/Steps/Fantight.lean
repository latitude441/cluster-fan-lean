/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrho
public import Library.Steps.Fanperron
public import Library.Base075.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FANTIGHT
section Statement
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- two vectors lie in a common cone of the fan -/
def Common (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (z z' : (B →₀ ℝ) × (B →₀ ℝ)) : Prop :=
  ∃ K ∈ cones cs χ ω k, z ∈ K ∧ z' ∈ K

/-- each two elements of `Z` are rays of the fan in a common cone -/
def Flagged (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (Z : Finset (XiVtx B)) : Prop :=
  ∀ v ∈ Z, ∀ v' ∈ Z, ({v, v'} : Finset (XiVtx B)) ∈ Xi cs χ ω k

/-- for each linear function that is at most `h` on the rays, each two rays with equality are in a common cone -/
def PairCond (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (h : XiVtx B → ℝ) : Prop :=
  ∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ v, {v} ∈ Xi cs χ ω k → L (xiRay χ k v) ≤ h v) →
    ∀ v v', {v} ∈ Xi cs χ ω k → {v'} ∈ Xi cs χ ω k → L (xiRay χ k v) = h v → L (xiRay χ k v') = h v' → ({v, v'} : Finset (XiVtx B)) ∈ Xi cs χ ω k

/-- `U_n(Γ)`, with `U_n(2 cos x) = sin((n+1)x) / sin x`; `Γ_ij = 2 cos(π/m_ij)` for `i ≠ j`, and `0` on the diagonal -/
noncomputable def Ug (M : CoxeterMatrix B) (n : ℕ) : Matrix B B ℝ := Polynomial.aeval (FANPERRON.Gam M) (Polynomial.Chebyshev.S ℝ (n : ℤ))

/-- `S_p(Γ) = U_0(Γ) + … + U_(p-1)(Γ)` -/
noncomputable def Sg (M : CoxeterMatrix B) (p : ℕ) : Matrix B B ℝ := ∑ n ∈ Finset.range p, Ug M n

/-- the hypothesis (E): `Γ h < 2 cos(π/(h+2)) h` -/
def CondE {cs : CoxeterSystem M W} (χ : Bicolouring cs) (h : B → ℝ) : Prop := ∀ i, (FANPERRON.Gam M *ᵥ h) i < 2 * Real.cos (ang χ) * h i

/-- `L` is at most `h_i` on the vectors `ζ^n g ω_i` -/
def HBound (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (h : B → ℝ) (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (n : ℤ) (g : W) (i : B), L (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) ≤ h i

/-- `m` is the excess of the vector `v` for the nodes `i`, `j`: `ω_i + ω_j - ν = ∑ m_l α_l`, with `ν` the dominant vector of the orbit of `v` and `α_l = 2 simpleRoot l` -/
def IsExcess (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (v : B →₀ ℝ) (i j : B) (m : B → ℝ) : Prop :=
  ∃ w : W, F16.CoxeterSystem.geometricRepresentation cs w v ∈ F9.closedChamber M ∧
    ω i + ω j - F16.CoxeterSystem.geometricRepresentation cs w v = ∑ l, m l • ((2 : ℝ) • (simpleRoot l : B →₀ ℝ))

/-- `W` is any finite irreducible Coxeter system with any two-colouring of its diagram, `Xi cs χ ω k` with the rays `xiRay χ k` is the doubled cluster fan `Fan(W)`;
`{v} ∈ Xi` says that `v` is a ray of it; `χ.order` is the Coxeter number; `zL χ n y = ζ^n y`, `ζ = exp(iπ/(χ.order + 2))`. -/
def UNIT_FANTIGHT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      -- (1) for each height `h > 0` on the rays: the function `f_h`, and the criterion by pairs of rays
      (∀ h : XiVtx B → ℝ, (∀ v, {v} ∈ Xi cs χ ω k → 0 < h v) →
        ∃ f, LinearOnCones cs χ ω k f ∧ (∀ v, {v} ∈ Xi cs χ ω k → f (xiRay χ k v) = h v) ∧
          (∀ f', LinearOnCones cs χ ω k f' → (∀ v, {v} ∈ Xi cs χ ω k → f' (xiRay χ k v) = h v) → f' = f) ∧
          (StrictlyConvex cs χ ω k f ↔ PairCond cs χ ω k h) ∧
          (PairCond cs χ ω k h → IsNormalFanOf cs χ ω k {L | ∀ v : XiVtx B, {v} ∈ Xi cs χ ω k → L (xiRay χ k v) ≤ h v})) ∧
      -- (2) rigidity: `Φ` is the set of the maximal cones of a complete fan, each given by its rays, and the rays of a cone are rays of `Fan(W)`, two by two in common cones
      (∀ Φ : Finset (Finset (XiVtx B)), (∀ c ∈ Φ, Flagged cs χ ω k c) → (∀ c ∈ Φ, Submodule.span ℝ (xiRay χ k '' (c : Set (XiVtx B))) = ⊤) →
        (∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf (xiRay χ k) c ∩ coneOf (xiRay χ k) c' = coneOf (xiRay χ k) (c ∩ c')) → (∀ z, ∃ c ∈ Φ, z ∈ coneOf (xiRay χ k) c) →
        Φ = facets (Xi cs χ ω k)) ∧
      -- (3) if the fan is the normal fan or the face fan of a polytope, or has a strictly convex function, then the spectral radius of `N(W)` is less than 2
      (∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N →
        ((∃ P, IsNormalFanOf cs χ ω k P) ∨ (∃ P, IsFaceFanOf cs χ ω k P) ∨ ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) →
        spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
      -- (4) up to the factor 1/2 the rays are the vectors `ζ^n g ω_i`
      ((∀ v, {v} ∈ Xi cs χ ω k → ∃ (n : ℤ) (g : W) (i : B), (2 : ℝ) • xiRay χ k v = zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) ∧
        ∀ (n : ℤ) (g : W) (i : B), ∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) ∧
      -- (4') the hypothesis (E) has solutions with invariant heights for every `W`
      (∃ h : B → ℝ, (∀ i, 0 < h i) ∧ (∀ (i i' : B) (g : W), ω i' = -F16.CoxeterSystem.geometricRepresentation cs g (ω i) → h i' = h i) ∧ CondE χ h) ∧
      -- (5) invariant heights `h_i > 0`, and a linear function `L` that is at most `h_i` on each `ζ^n g ω_i`: which pairs of rays `ζ^a y`, `ζ^(a+d) y'` can be tight
      ∀ h : B → ℝ, (∀ i, 0 < h i) → (∀ (i i' : B) (g : W), ω i' = -F16.CoxeterSystem.geometricRepresentation cs g (ω i) → h i' = h i) →
        ∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, HBound cs χ ω h L → ∀ (i j : B) (g g' : W) (a : ℤ) (d : ℕ), d ≤ χ.order + 2 →
          L (zL χ a (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = h i → L (zL χ (a + d) (F16.CoxeterSystem.geometricRepresentation cs g' (ω j))) = h j →
          -- (5a) one plane
          (i = j → F16.CoxeterSystem.geometricRepresentation cs g (ω i) = F16.CoxeterSystem.geometricRepresentation cs g' (ω j) → d < 2) ∧
          -- (5b) far pairs: the excess is not at least `S_p(Γ) u_i + S_q(Γ) u_j`, `p + q = d`
          (CondE χ h → ∀ p q : ℕ, p + q = d → 2 * p ≤ χ.order + 2 → 2 * q ≤ χ.order + 2 →
            ∀ m, IsExcess cs ω (F16.CoxeterSystem.geometricRepresentation cs g (ω i) + F16.CoxeterSystem.geometricRepresentation cs g' (ω j)) i j m → m ≠ 0 → ¬ ∀ l, Sg M p i l + Sg M q j l ≤ m l) ∧
          -- (5c) the angles 0, 1, h+1, h+2, and with `N(W) h < 2h` also the angles 2 and h
          (CondE χ h → ((d ≤ 1 ∨ χ.order + 1 ≤ d) ∨ ((d = 2 ∨ d = χ.order) ∧ ∃ N, IsFanMatrix cs χ ω N ∧ ∀ i, (N *ᵥ h) i < 2 * h i)) →
            Common cs χ ω k (zL χ a (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) (zL χ (a + d) (F16.CoxeterSystem.geometricRepresentation cs g' (ω j))))
end Statement
end FANTIGHT

/-! ### part A -/
namespace FANTIGHT
section PartA
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
theorem fan : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk

include hω hM hk in
theorem strict_avg {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : StrictlyConvex cs χ ω k f) :
    Good cs χ ω k (avg cs χ f) ∧ ∀ z z', avg cs χ f (z + z') = avg cs χ f z + avg cs χ f z' → Common cs χ ω k z z' := by
  refine ⟨avg_good cs χ hM hω hk hf hs.1, fun z z' h => hs.2 z z' ?_⟩
  let _ : Fintype W := Fintype.ofFinite W
  have e : ∀ (n : ℕ) (g : W), 0 ≤ f (zpw χ (n : ℤ) (wmul cs g z)) + f (zpw χ (n : ℤ) (wmul cs g z')) - f (zpw χ (n : ℤ) (wmul cs g (z + z'))) := fun n g => by
    rw [wmul_lin, zpw_lin]; linarith [hs.1 (zpw χ (n : ℤ) (wmul cs g z)) (zpw χ (n : ℤ) (wmul cs g z'))]
  have h0 : ∑ n ∈ Finset.range (2 * (χ.order + 2)), ∑ g : W, (f (zpw χ (n : ℤ) (wmul cs g z)) + f (zpw χ (n : ℤ) (wmul cs g z')) - f (zpw χ (n : ℤ) (wmul cs g (z + z')))) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    unfold avg at h
    exact sub_eq_zero.2 h.symm
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ => Finset.sum_nonneg fun g _ => e n g).1 h0 0 (Finset.mem_range.2 (by omega))
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => e 0 g).1 h1 1 (Finset.mem_univ _)
  have hw : ∀ z, wmul cs (1 : W) z = z := fun z => by unfold wmul; rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  simp only [Nat.cast_zero, zpw_zero, hw] at h2
  linarith

include hω hM hk in
theorem ray_ne {v : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) : xiRay χ k v ≠ 0 := by
  have := (fan hω hM hk).2.2.1 _ hv
  exact this.ne_zero (⟨v, Finset.mem_singleton_self v⟩ : ({v} : Finset (XiVtx B)))

include hω hM hk in
/-- a ray of the fan that lies in a cone is one of the rays of this cone -/
theorem ray_mem {v : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) (h : xiRay χ k v ∈ coneOf (xiRay χ k) c) : v ∈ c := by
  classical
  by_contra hn
  have h1 : xiRay χ k v ∈ coneOf (xiRay χ k) {v} ∩ coneOf (xiRay χ k) c := ⟨by have := cone_pt (ρ := xiRay χ k) (Finset.mem_singleton_self v) zero_le_one; rwa [one_smul] at this, h⟩
  rw [(fan hω hM hk).2.2.2.1 _ hv _ hc, Finset.singleton_inter_of_notMem hn] at h1
  obtain ⟨l, -, h2⟩ := h1
  exact ray_ne hω hM hk hv (by rw [h2, Finset.sum_empty])

theorem cone_scale {c : Finset (XiVtx B)} {z : (B →₀ ℝ) × (B →₀ ℝ)} {t : ℝ} (ht : 0 ≤ t) (h : z ∈ coneOf (xiRay χ k) c) : t • z ∈ coneOf (xiRay χ k) c := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨fun a => t * l a, fun a ha => mul_nonneg ht (hl a ha), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _⟩

include hω hM hk in
/-- two rays are in a common cone if and only if they span a cone of the fan -/
theorem common_iff {v v' : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) (hv' : {v'} ∈ Xi cs χ ω k) : Common cs χ ω k (xiRay χ k v) (xiRay χ k v') ↔ ({v, v'} : Finset (XiVtx B)) ∈ Xi cs χ ω k := by
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h, h'⟩
    refine (fan hω hM hk).1.2 c hc _ fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ray_mem hω hM hk hv hc h
    · rw [Finset.mem_singleton.1 hx]; exact ray_mem hω hM hk hv' hc h'
  · intro h
    have h1 := cone_pt (ρ := xiRay χ k) (c := {v, v'}) (v := v) (by simp) zero_le_one
    have h2 := cone_pt (ρ := xiRay χ k) (c := {v, v'}) (v := v') (by simp) zero_le_one
    rw [one_smul] at h1 h2
    exact ⟨_, ⟨_, h, rfl⟩, h1, h2⟩

include hω hM hk in
/-- two labels of one copy in one cone are compatible -/
theorem compat_of_mem {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) {v v' : XiVtx B} (hv : v ∈ c) (hv' : v' ∈ c) (hh : v.half = true) (hh' : v'.half = true) (hne : v.vtx.root ≠ v'.vtx.root) :
    Compat χ v.vtx.root v'.vtx.root := by
  classical
  obtain ⟨f, hf, hcf⟩ := facet_cover cs χ (fan hω hM hk) c hc
  rw [F76.XiBase.facets_xi] at hf
  unfold xiFacets at hf
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨C, hC, u, hs⟩ := (F74.Act.mem_facets_cpf_iff cs χ _).1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
  have key : ∀ v : XiVtx B, v ∈ c → v.half = true → v.vtx.root ∈ C := fun v hv hh => by
    rcases Finset.mem_union.1 (hcf hv) with h | h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h; exact absurd hh (by simp)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      rw [hs] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact ha
  exact ((F44.Bridge.mem_gammaC_iff χ C).1 hC.1).2 _ (key v hv hh) _ (key v' hv' hh') hne

theorem zL_zpw (n : ℤ) (v : B →₀ ℝ) : zL χ n v = zpw χ n (v, 0) := by
  rw [zL_apply]; unfold zpw ang; ext <;> simp

include hω hM hk in
/-- a place of the window `[0, h + 1]` in the second copy -/
theorem place_ray {q : ℕ} {i : B} (hq : q ≤ χ.order + 1) (hi : bit χ i = q % 2) :
    ({(⟨true, ⟨lab cs χ (q / 2) i, xv χ (lab cs χ (q / 2) i)⟩⟩ : XiVtx B)} : Finset (XiVtx B)) ∈ Xi cs χ ω k ∧
      zL χ (q + 1 : ℕ) (lv cs χ ω (q, i)) = (2 : ℝ) • xiRay χ k ⟨true, ⟨lab cs χ (q / 2) i, xv χ (lab cs χ (q / 2) i)⟩⟩ := by
  classical
  have h2 : 2 * (q / 2) + bit χ i = q := by omega
  have hg : ({lab cs χ (q / 2) i} : Finset (B →₀ ℝ)) ∈ gammaC χ := FANPOLY.mem_gam cs χ (fun a ha => by rw [Finset.mem_singleton.1 ha]; exact lab_ap cs χ hM _ i (by omega))
    fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
  refine ⟨(fan hω hM hk).1.2 _ (joint_mem cs χ hM hω hk hg) _ ?_, ?_⟩
  · exact Finset.singleton_subset_iff.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_singleton_self _, rfl⟩))
  · rw [ray_lab cs χ hM hω hk true (q / 2) i (by omega), smul_smul, h2, zL_zpw]
    unfold lv
    rw [wt_xw cs χ (l := q) hi]
    norm_num

include hω hM hk in
theorem common_zw {z z' : (B →₀ ℝ) × (B →₀ ℝ)} (n : ℕ) (g : W) (h : Common cs χ ω k z z') : Common cs χ ω k (zpw χ (n : ℤ) (wmul cs g z)) (zpw χ (n : ℤ) (wmul cs g z')) := by
  obtain ⟨K, hK, h1, h2⟩ := h
  exact ⟨_, cones_zpw cs χ hM hω hk n _ (cones_wmul cs χ hM hω hk g K hK), ⟨_, ⟨z, h1, rfl⟩, rfl⟩, ⟨_, ⟨z', h2, rfl⟩, rfl⟩⟩

include hω hM hk in
/-- the two vectors on the left side of a row are in no common cone -/
theorem not_common {s : ℕ} {i : B} (hi : bit χ i = s % 2) : ¬ Common cs χ ω k (zL χ (s + 2 : ℕ) (lv cs χ ω (s, i))) (zL χ (s + 4 : ℕ) (lv cs χ ω (s + 2, i))) := by
  intro h
  have h2 := ord_two hω hM (cs := cs) (χ := χ)
  have hb := bit_le χ i
  set e := bit χ i with he
  obtain ⟨m, hm⟩ : ∃ m, s = 2 * m + e := ⟨s / 2, by omega⟩
  have hpar : bit χ i = e % 2 := by omega
  have hpar' : bit χ i = (e + 2) % 2 := by omega
  -- move the pair to the times `e`, `e + 2`
  let γ := χ.prod true * χ.prod false
  obtain ⟨L, hL⟩ : ∃ L, L = χ.order + 2 := ⟨_, rfl⟩
  have zfull : ∀ z, zpw χ ((2 * L : ℕ) : ℤ) z = z := by rw [hL]; exact zpw_full cs χ
  have hz : ∀ (q : ℕ) (hq : bit χ i = q % 2), zpw χ ((2 * L * m - 2 * m : ℕ) : ℤ) (wmul cs (γ ^ m)⁻¹ (zL χ (2 * m + q + 2 : ℕ) (lv cs χ ω (2 * m + q, i)))) = zL χ (q + 2 : ℕ) (lv cs χ ω (q, i)) := by
    intro q hq
    have e1 : lv cs χ ω (2 * m + q, i) = ϱ (γ ^ m) (lv cs χ ω (q, i)) := by
      unfold lv; rw [xw_pow, F16.Glue.geometricRepresentation_mul_apply]
    have hle : 2 * m ≤ 2 * L * m := by nlinarith [show 1 ≤ L by omega]
    rw [zL_zpw, zL_zpw, e1, wmul_zpw, ← zpw_add]
    have e2 : wmul cs (γ ^ m)⁻¹ (ϱ (γ ^ m) (lv cs χ ω (q, i)), 0) = (lv cs χ ω (q, i), 0) := by
      unfold wmul; simp only [map_zero]; rw [F16.Glue.geometricRepresentation_inv_apply_apply]
    rw [e2]
    have e3 : ((2 * L * m - 2 * m : ℕ) : ℤ) + ((2 * m + q + 2 : ℕ) : ℤ) = ((q + 2 : ℕ) : ℤ) + ((m * (2 * L) : ℕ) : ℤ) := by push_cast [Nat.cast_sub hle]; ring
    rw [e3, zpw_add]
    congr 1
    have : ∀ (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)), zpw χ ((m * (2 * L) : ℕ) : ℤ) z = z := by
      intro m; induction m with
      | zero => intro z; simp [zpw_zero]
      | succ m ih => intro z; rw [show (((m + 1) * (2 * L) : ℕ) : ℤ) = ((m * (2 * L) : ℕ) : ℤ) + ((2 * L : ℕ) : ℤ) by push_cast; ring, zpw_add, zfull, ih]
    exact this m _
  have h' := common_zw hω hM hk (2 * L * m - 2 * m) (γ ^ m)⁻¹ h
  rw [hm, show 2 * m + e + 4 = 2 * m + (e + 2) + 2 by ring, show 2 * m + e + 2 = 2 * m + e + 2 from rfl] at h'
  rw [hz e hpar, show ((2 * m + e + 2, i) : ℕ × B) = (2 * m + (e + 2), i) by rw [add_assoc], hz (e + 2) hpar'] at h'
  -- one step back to the second copy at the times `e`, `e + 2`
  have h'' := common_zw hω hM hk (2 * L - 1) (1 : W) h'
  have hw : ∀ z, wmul cs (1 : W) z = z := fun z => by unfold wmul; rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  have hback : ∀ q : ℕ, zpw χ ((2 * L - 1 : ℕ) : ℤ) (zL χ (q + 2 : ℕ) (lv cs χ ω (q, i))) = zL χ (q + 1 : ℕ) (lv cs χ ω (q, i)) := fun q => by
    rw [zL_zpw, zL_zpw, ← zpw_add]
    have : ((2 * L - 1 : ℕ) : ℤ) + ((q + 2 : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) + ((2 * L : ℕ) : ℤ) := by push_cast [Nat.cast_sub (show 1 ≤ 2 * L by omega)]; ring
    rw [this, zpw_add, zfull]
  rw [hw, hw, hback, hback] at h''
  obtain ⟨v1, r1⟩ := place_ray hω hM hk (q := e) (i := i) (by omega) hpar
  obtain ⟨v2, r2⟩ := place_ray hω hM hk (q := e + 2) (i := i) (by omega) hpar'
  rw [r1, r2] at h''
  obtain ⟨_, ⟨c, hc, rfl⟩, k1, k2⟩ := h''
  have k1' := ray_mem hω hM hk v1 hc (by have := cone_scale (t := 1 / 2) (by norm_num) k1; rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this)
  have k2' := ray_mem hω hM hk v2 hc (by have := cone_scale (t := 1 / 2) (by norm_num) k2; rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this)
  have l1 : lab cs χ (e / 2) i = rt cs χ (e, i) := rt_lab cs χ hω hpar
  have l2 : lab cs χ ((e + 2) / 2) i = rt cs χ (e + 2, i) := rt_lab cs χ hω hpar'
  have hne : rt cs χ (e, i) ≠ rt cs χ (e + 2, i) := fun h => by
    have := rt_inj hω hM (cs := cs) (χ := χ) (x := (e, i)) (y := (e + 2, i)) (by simp only; omega) (by simp only; omega) hpar hpar' h
    simp at this
  have hc' := compat_of_mem hω hM hk hc k1' k2' rfl rfl (by simp only [l1, l2]; exact hne)
  simp only [l1, l2] at hc'
  rw [compat_pl hω hM (cs := cs) (χ := χ) (x := (e, i)) (y := (e + 2, i)) (by simp only; omega) (by simp only; omega) hpar hpar'] at hc'
  have ha := antisym hω (cs := cs) (χ := χ) (p := e) (q := e) (i := i) (j := i) hpar hpar
  rw [hc', pr_same cs χ hω, if_pos rfl] at ha
  norm_num at ha
end PartA
end FANTIGHT

/-! ### part B -/
namespace FANTIGHT
section PartB
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
variable {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F)

theorem cone_sum {κ : Type} (c : Finset (XiVtx B)) (s : Finset κ) (a : κ → ℝ) (p : κ → (B →₀ ℝ) × (B →₀ ℝ)) (ha : ∀ i ∈ s, 0 ≤ a i) (hp : ∀ i ∈ s, p i ∈ coneOf (xiRay χ k) c) :
    ∑ i ∈ s, a i • p i ∈ coneOf (xiRay χ k) c := by
  choose! l hl hl' using hp
  refine ⟨fun x => ∑ i ∈ s, a i * l i x, fun x hx => Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hl i hi x hx), ?_⟩
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  conv_lhs => rw [hl' i hi, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _

include hω hM hk hF in
/-- the value of a symmetric function at a combination of points of one cone -/
theorem val_eq {D : Finset (B →₀ ℝ)} (hD : D ∈ gammaC χ) {κ : Type} (s : Finset κ) (a : κ → ℝ)
    (p : κ → (B →₀ ℝ) × (B →₀ ℝ)) (ha : ∀ i ∈ s, 0 ≤ a i) (hp : ∀ i ∈ s, p i ∈ coneOf (xiRay χ k) (joint cs χ D)) {u : (B →₀ ℝ) × (B →₀ ℝ)}
    (h : u = ∑ i ∈ s, a i • p i) : ∑ i ∈ s, a i * F (p i) = F u := by
  obtain ⟨L, hL⟩ := hF.pl _ ⟨_, joint_mem cs χ hM hω hk hD, rfl⟩
  rw [h, hL _ (cone_sum _ s a p ha hp), map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [map_smul, smul_eq_mul, hL _ (hp i hi)]

include hω hM hk hF in

theorem row_val {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) :
    ∑ j, ent cs χ ω (s + 1) X b i j * VIII93U.ht F ω j = F (zL χ (s + 2 : ℕ) (lv cs χ ω (s, i)) + zL χ (s + 4 : ℕ) (lv cs χ ω (s + 2, i))) := by
  classical
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have hT := C.times hω hM hi hs hs'
  have P := C.toPos hω hi hs
  have hD := P.gam hω hM
  have h2 := ord_two cs χ hω hM
  have ha := ang_pos χ
  have hL := ang_mul χ
  have s0 : 0 < Real.sin (ang χ) := Real.sin_pos_of_pos_of_lt_pi ha (by
    have : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
    nlinarith)
  set r : ℕ × B → ℝ := fun x => Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) with hr
  have r0 : ∀ x ∈ X, 0 ≤ r x := fun x hx => div_nonneg (mul_nonneg s0.le (C.pos x hx).le) (sin_ta (χ := χ) (hT x hx).1 (hT x hx).2).1.le
  have R := C.rel hω hT
  have e1 : ∑ j, pc χ ω s X b i j • zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j)) = ∑ j with bit χ j = (s + 1) % 2, pc χ ω s X b i j • zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j)) := by
    symm
    refine Finset.sum_filter_of_ne fun j _ h => ?_
    by_contra h'
    have := bit_le χ j
    exact h (by rw [(C.pc_eq hω hM hi hs hs' j).1 (by omega), zero_smul])
  rw [e1] at R
  have I := val_eq hω hM hk hF (u := zL χ (s + 2 : ℕ) (lv cs χ ω (s, i)) + zL χ (s + 4 : ℕ) (lv cs χ ω (s + 2, i))) hD ((Finset.univ.filter fun j => bit χ j = (s + 1) % 2).disjSum X)
    (Sum.elim (fun j => pc χ ω s X b i j) r) (Sum.elim (fun j => zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j))) fun x => zL χ (x.1 + 1 : ℕ) (lv cs χ ω x))
    (by
      intro y hy
      rcases Finset.mem_disjSum.1 hy with ⟨j, -, rfl⟩ | ⟨x, hx, rfl⟩
      · exact (C.pc_eq hω hM hi hs hs' j).2.1
      · exact r0 x hx)
    (by
      intro y hy
      rcases Finset.mem_disjSum.1 hy with ⟨j, hj, rfl⟩ | ⟨x, hx, rfl⟩
      · have hj' := (Finset.mem_filter.1 hj).2
        obtain ⟨e, he⟩ : ∃ e, s + 1 = e + χ.order := ⟨s + 1 - χ.order, by omega⟩
        have h3 := hs1 j
        have h4 := bit_le χ (st j)
        have h5 := hs2 j e (by rw [← he]; exact hj')
        have h6 : zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j)) = zL χ (e : ℕ) (lv cs χ ω (e, st j)) := by
          rw [he, h5, show s + 3 = e + (χ.order + 2) by omega, zL_half]
        show zL χ (s + 3 : ℕ) (lv cs χ ω (s + 1, j)) ∈ _
        rw [h6]
        exact mem_c cs χ hω hM hk _ (by omega) (show bit χ (st j) = e by omega)
      · show zL χ (x.1 + 1 : ℕ) (lv cs χ ω x) ∈ _
        refine mem_d cs χ hω hM hk (P.win x hx) (P.plc x hx) ?_
        rw [rt_lab cs χ hω (P.plc x hx)]
        exact Finset.mem_image_of_mem _ hx)
    (by rw [R, Finset.sum_disjSum]; rfl)
  rw [Finset.sum_disjSum] at I
  simp only [Sum.elim_inl, Sum.elim_inr] at I
  have hlv : ∀ (n : ℤ) (x : ℕ × B), F (zL χ n (lv cs χ ω x)) = VIII93U.ht F ω x.2 := fun n x => F_ht cs χ hF n _ _
  simp only [hlv] at I
  have e2 : ∑ j with bit χ j = (s + 1) % 2, pc χ ω s X b i j * VIII93U.ht F ω j = ∑ j, pc χ ω s X b i j * VIII93U.ht F ω j := by
    refine Finset.sum_filter_of_ne fun j _ h => ?_
    by_contra h'
    have := bit_le χ j
    exact h (by rw [(C.pc_eq hω hM hi hs hs' j).1 (by omega), zero_mul])
  rw [e2] at I
  have e3 : ∑ j, ent cs χ ω (s + 1) X b i j * VIII93U.ht F ω j = ∑ j, pc χ ω s X b i j * VIII93U.ht F ω j + ∑ x ∈ X, r x * VIII93U.ht F ω x.2 := by
    rw [← Finset.sum_fiberwise X (fun x : ℕ × B => x.2) fun x => r x * VIII93U.ht F ω x.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ent
    rw [← (C.pc_eq hω hM hi hs hs' j).2.2.2, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [e3]
  exact I

include hω hM hk in
theorem ht_pos (hF : Good cs χ ω k F) (hs : ∀ z z', F (z + z') = F z + F z' → Common cs χ ω k z z') (i : B) : 0 < VIII93U.ht F ω i := by
  have hfan := fan hω hM hk
  refine lt_of_le_of_ne (nonneg cs χ hM hω hk hF _) fun h => ?_
  have h0 : F (ω i, 0) = 0 := h.symm
  obtain ⟨_, ⟨c, hc, rfl⟩, h1, h2⟩ := hs (ω i, 0) (-(ω i, 0)) (by rw [add_neg_cancel, zero_val cs χ hfan hF.pl, hF.neg, h0]; norm_num)
  have h3 := congrArg Prod.fst (pointed cs χ hfan hc h1 h2)
  have h4 := hω i i
  simp only [Prod.fst_zero] at h3
  rw [h3, map_zero, if_pos rfl] at h4
  norm_num at h4

include hω hM hk in
/-- Theorem 2 for a strictly convex function -/
theorem rho_lt {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : StrictlyConvex cs χ ω k f) :
    spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 := by
  classical
  obtain ⟨hF, hF'⟩ := strict_avg hω hM hk hf hs
  set F := avg cs χ f
  have hp := ht_pos hω hM hk hF hF'
  have p0 : ∀ i j, 0 ≤ N i j := (((unitProof_FANRHO B W M cs hM χ ω hω).2.2 N hN).2).1
  have hlt : ∀ i, ∑ j, N i j * VIII93U.ht F ω j < 2 * VIII93U.ht F ω i := by
    intro i
    obtain ⟨s, s1, s2, s3⟩ := first cs χ hM i
    obtain ⟨X, b, C, he⟩ := hN i (s + 1) (by omega) (by omega)
    simp only [he]
    rw [row_val hω hM hk hF C s1 s2 s3]
    have h1 := hF.sub (zL χ (s + 2 : ℕ) (lv cs χ ω (s, i))) (zL χ (s + 4 : ℕ) (lv cs χ ω (s + 2, i)))
    have h2 : F (zL χ (s + 2 : ℕ) (lv cs χ ω (s, i))) + F (zL χ (s + 4 : ℕ) (lv cs χ ω (s + 2, i))) = 2 * VIII93U.ht F ω i := by
      have e1 : F (zL χ (s + 2 : ℕ) (lv cs χ ω (s, i))) = VIII93U.ht F ω i := F_ht cs χ hF _ _ _
      have e2 : F (zL χ (s + 4 : ℕ) (lv cs χ ω (s + 2, i))) = VIII93U.ht F ω i := F_ht cs χ hF _ _ _
      rw [e1, e2]; ring
    rw [← h2]
    exact lt_of_le_of_ne h1 fun h => not_common hω hM hk s1 (hF' _ _ h)
  have : Nonempty B := hM.1
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset B) (fun i => (∑ j, N i j * VIII93U.ht F ω j) / VIII93U.ht F ω i) Finset.univ_nonempty
  set c := (∑ j, N m j * VIII93U.ht F ω j) / VIII93U.ht F ω m with hc
  have c2 : c < 2 := by rw [hc, div_lt_iff₀ (hp m)]; exact hlt m
  have c0 : 0 ≤ c := div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (p0 m j) (hp j).le) (hp m).le
  refine lt_of_le_of_lt (rho_le p0 hp c0 fun i => (div_le_iff₀ (hp i)).1 (hm i (Finset.mem_univ i))) ?_
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 c2

include hω hM hk in
/-- a family of linear functions of the maximal cones whose maximum is reached exactly on the cones gives a strictly convex function -/
theorem strict_of_max (L : Finset (XiVtx B) → ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ)
    (hL : ∀ c ∈ facets (Xi cs χ ω k), ∀ z, z ∈ coneOf (xiRay χ k) c ↔ ∀ c' ∈ facets (Xi cs χ ω k), L c' z ≤ L c z) :
    ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f := by
  have hF := fan hω hM hk
  have hne : (facets (Xi cs χ ω k)).Nonempty := by
    obtain ⟨c, hc, -⟩ := hF.2.2.2.2 0 trivial
    obtain ⟨f, hf, -⟩ := facet_cover cs χ hF c hc
    exact ⟨f, hf⟩
  let g : (B →₀ ℝ) × (B →₀ ℝ) → ℝ := fun z => (facets (Xi cs χ ω k)).sup' hne fun c => L c z
  have hle : ∀ c ∈ facets (Xi cs χ ω k), ∀ z, L c z ≤ g z := fun c hc z => Finset.le_sup' (fun c => L c z) hc
  have hg : ∀ c ∈ facets (Xi cs χ ω k), ∀ z ∈ coneOf (xiRay χ k) c, g z = L c z := fun c hc z hz =>
    le_antisymm (Finset.sup'_le _ _ fun c' hc' => (hL c hc z).1 hz c' hc') (hle c hc z)
  refine ⟨g, ?_, fun z z' => Finset.sup'_le _ _ fun c hc => ?_, fun z z' h => ?_⟩
  · rintro K ⟨c, hc, rfl⟩
    obtain ⟨f, hf, hcf⟩ := facet_cover cs χ hF c hc
    exact ⟨L f, fun z hz => hg f hf z (cone_mono hcf hz)⟩
  · rw [map_add]; exact add_le_add (hle c hc z) (hle c hc z')
  · obtain ⟨c0, hc0, hz⟩ := hF.2.2.2.2 (z + z') trivial
    obtain ⟨c, hc, hcc⟩ := facet_cover cs χ hF c0 hc0
    have h1 := hg c hc _ (cone_mono hcc hz)
    rw [h, map_add] at h1
    have h2 := hle c hc z
    have h3 := hle c hc z'
    have e2 : L c z = g z := by linarith
    have e3 : L c z' = g z' := by linarith
    refine ⟨_, ⟨c, (Finset.mem_filter.1 hc).1, rfl⟩, (hL c hc z).2 fun c' hc' => ?_, (hL c hc z').2 fun c' hc' => ?_⟩
    · rw [e2]; exact hle c' hc' z
    · rw [e3]; exact hle c' hc' z'

include hω hM hk in
/-- a polytope with this normal fan gives a strictly convex function -/
theorem strict_of_normal {P : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ)} (hP : IsNormalFanOf cs χ ω k P) : ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f := by
  have hF := fan hω hM hk
  choose! p hp1 hp2 using hP
  refine strict_of_max hω hM hk p fun c hc z => ⟨fun hz c' hc' => ?_, fun h => ?_⟩
  · rw [hp2 c hc] at hz; exact hz _ (hp1 c' hc')
  · rw [hp2 c hc]
    intro q hq
    obtain ⟨c0, hc0, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨c', hc', hcc⟩ := facet_cover cs χ hF c0 hc0
    have h1 := cone_mono (ρ := xiRay χ k) hcc hz
    rw [hp2 c' hc'] at h1
    exact (h1 q hq).trans (h c' hc')

include hω hM hk in
/-- a polytope with this face fan gives a strictly convex function -/
theorem strict_of_face {P : Set ((B →₀ ℝ) × (B →₀ ℝ))} (hP : IsFaceFanOf cs χ ω k P) : ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f := by
  have hF := fan hω hM hk
  choose! p hp1 hp2 using hP
  have key : ∀ c ∈ facets (Xi cs χ ω k), ∀ z ∈ coneOf (xiRay χ k) c, ∀ c' ∈ facets (Xi cs χ ω k), p c' z ≤ p c z := by
    intro c hc z hz c' hc'
    rw [hp2 c hc] at hz
    obtain ⟨t, ht, q, hq, e, rfl⟩ := hz
    rw [map_smul, map_smul, e, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hp1 c' hc' q hq) ht
  refine strict_of_max hω hM hk p fun c hc z => ⟨key c hc z, fun h => ?_⟩
  obtain ⟨c0, hc0, hz⟩ := hF.2.2.2.2 z trivial
  obtain ⟨c', hc', hcc⟩ := facet_cover cs χ hF c0 hc0
  have h1 := cone_mono (ρ := xiRay χ k) hcc hz
  have h2 : p c z = p c' z := le_antisymm (key c' hc' z h1 c hc) (h c' hc')
  rw [hp2 c' hc'] at h1
  obtain ⟨t, ht, q, hq, e, rfl⟩ := h1
  rw [map_smul, map_smul, e, smul_eq_mul, smul_eq_mul, mul_one] at h2
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0, zero_smul]; exact ⟨0, fun _ _ => le_rfl, by simp⟩
  · rw [hp2 c hc]
    exact ⟨t, ht, q, hq, by have : t * p c q = t * 1 := by rw [h2, mul_one]
                            exact mul_left_cancel₀ h0.ne' this, rfl⟩

/-- `L` is at most `f` on each ray of the fan -/
def Below (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ)
    (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) : Prop := ∀ v : XiVtx B, {v} ∈ Xi cs χ ω k → L (xiRay χ k v) ≤ f (xiRay χ k v)

include hω hM hk in
theorem below_le {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω k f L) (z) : L z ≤ f z := by
  have hF := fan hω hM hk
  obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
  obtain ⟨L', hL'⟩ := hf _ ⟨c, hc, rfl⟩
  rw [hL' z hz]
  obtain ⟨l, hl, rfl⟩ := hz
  rw [map_sum, map_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [map_smul, map_smul]
  refine mul_le_mul_of_nonneg_left ?_ (hl a ha)
  have h1 := hL a (hF.1.2 c hc _ (Finset.singleton_subset_iff.2 ha))
  have h2 := cone_pt (ρ := xiRay χ k) ha zero_le_one
  rw [one_smul] at h2
  rwa [hL' _ h2] at h1

include hω hM hk in
/-- the easy half of the pair criterion -/
theorem pair_of_strict {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : StrictlyConvex cs χ ω k f) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω k f L)
    {v v' : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) (hv' : {v'} ∈ Xi cs χ ω k) (h : L (xiRay χ k v) = f (xiRay χ k v)) (h' : L (xiRay χ k v') = f (xiRay χ k v')) :
    ({v, v'} : Finset (XiVtx B)) ∈ Xi cs χ ω k := by
  refine (common_iff hω hM hk hv hv').1 (hs.2 _ _ (le_antisymm (hs.1 _ _) ?_))
  rw [← h, ← h', ← map_add]
  exact below_le hω hM hk hf hL _
end PartB
end FANTIGHT

/-! ### part C -/
namespace FANTIGHT
section LP
open F74

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [LinearOrder ι]

/-- `l` is at most `h` on the vectors of `R` -/
def Low (ρ : ι → E) (R : Finset ι) (h : ι → ℝ) (l : E →ₗ[ℝ] ℝ) : Prop := ∀ v ∈ R, l (ρ v) ≤ h v

open Classical in
/-- the indices with equality -/
noncomputable def Tt (ρ : ι → E) (R : Finset ι) (h : ι → ℝ) (l : E →ₗ[ℝ] ℝ) : Finset ι := R.filter fun v => l (ρ v) = h v

variable {ρ : ι → E} {R : Finset ι} {h : ι → ℝ}

theorem mem_Tt {l : E →ₗ[ℝ] ℝ} {v : ι} : v ∈ Tt ρ R h l ↔ v ∈ R ∧ l (ρ v) = h v := by
  classical
  unfold Tt; rw [Finset.mem_filter]

theorem pivot {l : E →ₗ[ℝ] ℝ} (hl : Low ρ R h l) (μ : E →ₗ[ℝ] ℝ) (h0 : ∀ v ∈ Tt ρ R h l, μ (ρ v) ≤ 0) (h1 : ∃ v ∈ R, 0 < μ (ρ v)) :
    ∃ t : ℝ, 0 < t ∧ Low ρ R h (l + t • μ) ∧ (∀ v ∈ Tt ρ R h l, μ (ρ v) = 0 → v ∈ Tt ρ R h (l + t • μ)) ∧ ∃ v ∈ Tt ρ R h (l + t • μ), 0 < μ (ρ v) := by
  classical
  have hne : (R.filter fun v => 0 < μ (ρ v)).Nonempty := by obtain ⟨v, hv, h⟩ := h1; exact ⟨v, Finset.mem_filter.2 ⟨hv, h⟩⟩
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image _ (fun v => (h v - l (ρ v)) / μ (ρ v)) hne
  obtain ⟨hR, hp⟩ := Finset.mem_filter.1 hv0
  have hlt : l (ρ v0) < h v0 := lt_of_le_of_ne (hl v0 hR) fun e => absurd (h0 v0 (mem_Tt.2 ⟨hR, e⟩)) (not_le.2 hp)
  set t := (h v0 - l (ρ v0)) / μ (ρ v0) with ht
  have tp : 0 < t := div_pos (sub_pos.2 hlt) hp
  refine ⟨t, tp, fun v hv => ?_, fun v hv h => ?_, v0, mem_Tt.2 ⟨hR, ?_⟩, hp⟩
  · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hv' : 0 < μ (ρ v)
    · have := (le_div_iff₀ hv').1 (hmin v (Finset.mem_filter.2 ⟨hv, hv'⟩)); linarith
    · have := mul_nonneg tp.le (neg_nonneg.2 (not_lt.1 hv')); linarith [hl v hv]
  · obtain ⟨a, b⟩ := mem_Tt.1 hv
    exact mem_Tt.2 ⟨a, by rw [LinearMap.add_apply, LinearMap.smul_apply, h, smul_zero, add_zero, b]⟩
  · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ht, div_mul_cancel₀ _ hp.ne']; ring

theorem exists_pos (hR : ∀ z : E, ∃ a : ι → ℝ, (∀ v ∈ R, 0 ≤ a v) ∧ z = ∑ v ∈ R, a v • ρ v) {μ : E →ₗ[ℝ] ℝ} (hμ : μ ≠ 0) : ∃ v ∈ R, 0 < μ (ρ v) := by
  by_contra hc
  push Not at hc
  have key : ∀ z, μ z ≤ 0 := fun z => by
    obtain ⟨a, ha, rfl⟩ := hR z
    rw [map_sum]
    exact Finset.sum_nonpos fun v hv => by rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (ha v hv) (hc v hv)
  exact hμ (LinearMap.ext fun z => le_antisymm (key z) (by have := key (-z); rw [map_neg] at this; simpa using this))

theorem exists_vertex (hR : ∀ z : E, ∃ a : ι → ℝ, (∀ v ∈ R, 0 ≤ a v) ∧ z = ∑ v ∈ R, a v • ρ v) (hh : ∀ v ∈ R, 0 ≤ h v) :
    ∃ l, Low ρ R h l ∧ Submodule.span ℝ (ρ '' (Tt ρ R h l : Set ι)) = ⊤ := by
  classical
  have hex : ∃ n, ∃ l, Low ρ R h l ∧ R.card - (Tt ρ R h l).card = n := ⟨_, 0, fun v hv => by simpa using hh v hv, rfl⟩
  obtain ⟨l, hl, hn⟩ := Nat.find_spec hex
  have hmax : ∀ l', Low ρ R h l' → R.card - (Tt ρ R h l).card ≤ R.card - (Tt ρ R h l').card := fun l' h' => by rw [hn]; exact Nat.find_min' hex ⟨l', h', rfl⟩
  refine ⟨l, hl, ?_⟩
  by_contra hs
  obtain ⟨μ, hμ, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
  have h0 : ∀ v ∈ Tt ρ R h l, μ (ρ v) = 0 := fun v hv => hk (Submodule.subset_span ⟨v, hv, rfl⟩)
  obtain ⟨t, -, h1, h2, v, h3, h4⟩ := pivot hl μ (fun v hv => (h0 v hv).le) (exists_pos hR hμ)
  have hss : Tt ρ R h l ⊂ Tt ρ R h (l + t • μ) := (Finset.ssubset_iff_of_subset fun v hv => h2 v hv (h0 v hv)).2 ⟨v, h3, fun h => h4.ne' (h0 v h)⟩
  have h5 := Finset.card_lt_card hss
  have h6 := Finset.card_le_card (show Tt ρ R h (l + t • μ) ⊆ R from fun v hv => (mem_Tt.1 hv).1)
  have := hmax _ h1
  omega

/-- the step from a vertex through the wall opposite to one tight vector -/
theorem step (hR : ∀ z : E, ∃ a : ι → ℝ, (∀ v ∈ R, 0 ≤ a v) ∧ z = ∑ v ∈ R, a v • ρ v) {l : E →ₗ[ℝ] ℝ} (hl : Low ρ R h l)
    (hs : Submodule.span ℝ (ρ '' (Tt ρ R h l : Set ι)) = ⊤) (hi : LinearIndependent ℝ fun v : Tt ρ R h l => ρ v) {v0 : ι} (hv0 : v0 ∈ Tt ρ R h l) :
    ∃ l', Low ρ R h l' ∧ Submodule.span ℝ (ρ '' (Tt ρ R h l' : Set ι)) = ⊤ ∧ (∀ v ∈ Tt ρ R h l, v ≠ v0 → v ∈ Tt ρ R h l') ∧ v0 ∉ Tt ρ R h l' ∧
      ∀ z (c : ι → ℝ), z = ∑ v ∈ Tt ρ R h l, c v • ρ v → c v0 < 0 → l z < l' z := by
  classical
  have hs' : ⊤ ≤ Submodule.span ℝ (Set.range fun v : Tt ρ R h l => ρ v) := by
    rw [← hs]; exact Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩)
  let b := Module.Basis.mk hi hs'
  let μ : E →ₗ[ℝ] ℝ := -b.coord ⟨v0, hv0⟩
  have hb : ∀ v : Tt ρ R h l, b v = ρ v := fun v => Module.Basis.mk_apply hi hs' v
  have m0 : μ (ρ v0) = -1 := by
    rw [← hb ⟨v0, hv0⟩]; simp [μ]
  have m1 : ∀ v ∈ Tt ρ R h l, v ≠ v0 → μ (ρ v) = 0 := fun v hv hne => by
    rw [← hb ⟨v, hv⟩]; simp [μ, Finsupp.single_apply, hne]
  have hμ : μ ≠ 0 := fun e => by rw [e] at m0; norm_num at m0
  obtain ⟨t, tp, h1, h2, v1, h3, h4⟩ := pivot hl μ (fun v hv => by
    by_cases e : v = v0
    · rw [e, m0]; norm_num
    · exact (m1 v hv e).le) (exists_pos hR hμ)
  refine ⟨l + t • μ, h1, ?_, fun v hv hne => h2 v hv (m1 v hv hne), fun hc => ?_, fun z c hz hc => ?_⟩
  · by_contra hc
    obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hc)
    have g0 : ∀ v ∈ Tt ρ R h (l + t • μ), g (ρ v) = 0 := fun v hv => hk (Submodule.subset_span ⟨v, hv, rfl⟩)
    have e : g = -(g (ρ v0)) • μ := b.ext fun v => by
      rw [hb v, LinearMap.smul_apply]
      by_cases hv : (v : ι) = v0
      · rw [hv, m0]; simp
      · rw [m1 v v.2 hv, g0 v (h2 v v.2 (m1 v v.2 hv))]; simp
    have e1 := g0 v1 h3
    rw [e, LinearMap.smul_apply, smul_eq_mul] at e1
    rcases mul_eq_zero.1 e1 with e2 | e2
    · exact hg (by rw [e, e2, zero_smul])
    · exact h4.ne' e2
  · have := (mem_Tt.1 hc).2
    rw [LinearMap.add_apply, LinearMap.smul_apply, m0, (mem_Tt.1 hv0).2, smul_eq_mul] at this
    linarith
  · have : μ z = -c v0 := by
      rw [hz, map_sum, Finset.sum_eq_single v0]
      · rw [map_smul, m0]; simp
      · intro v hv hne; rw [map_smul, m1 v hv hne, smul_zero]
      · intro h; exact absurd hv0 h
    rw [LinearMap.add_apply, LinearMap.smul_apply, this, smul_eq_mul]
    have := mul_pos tp (neg_pos.2 hc); linarith

theorem Tt_inj {l l' : E →ₗ[ℝ] ℝ} (hs : Submodule.span ℝ (ρ '' (Tt ρ R h l : Set ι)) = ⊤) (e : Tt ρ R h l = Tt ρ R h l') : l = l' := by
  refine LinearMap.ext_on hs ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv' : v ∈ Tt ρ R h l' := e ▸ hv
  rw [(mem_Tt.1 hv).2, (mem_Tt.1 hv').2]

/-- a set of vertices that is closed under the steps reaches each vector -/
theorem max_cone (hR : ∀ z : E, ∃ a : ι → ℝ, (∀ v ∈ R, 0 ≤ a v) ∧ z = ∑ v ∈ R, a v • ρ v) (S : Set (E →ₗ[ℝ] ℝ)) (hne : S.Nonempty)
    (hS : ∀ l ∈ S, Low ρ R h l ∧ Submodule.span ℝ (ρ '' (Tt ρ R h l : Set ι)) = ⊤ ∧ LinearIndependent ℝ fun v : Tt ρ R h l => ρ v)
    (hcl : ∀ l ∈ S, ∀ v0 ∈ Tt ρ R h l, ∀ l', Low ρ R h l' → Submodule.span ℝ (ρ '' (Tt ρ R h l' : Set ι)) = ⊤ → (∀ v ∈ Tt ρ R h l, v ≠ v0 → v ∈ Tt ρ R h l') → l' ∈ S)
    (z : E) : ∃ l ∈ S, z ∈ coneOf ρ (Tt ρ R h l) := by
  classical
  have hfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun l => Tt ρ R h l) ((Finset.finite_toSet R.powerset).subset ?_) fun l hl l' _ e => Tt_inj (hS l hl).2.1 e
    rintro _ ⟨l, -, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun v hv => (mem_Tt.1 hv).1)
  obtain ⟨l, hl, hmax⟩ := Set.exists_max_image S (fun l => l z) hfin hne
  obtain ⟨h1, h2, h3⟩ := hS l hl
  have hz : z ∈ Submodule.span ℝ (ρ '' (Tt ρ R h l : Set ι)) := by rw [h2]; trivial
  obtain ⟨c0, hc0⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 hz
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∑ v ∈ Tt ρ R h l, c v • ρ v = z :=
    ⟨fun v => if hv : v ∈ Tt ρ R h l then c0 ⟨v, hv⟩ else 0, by rw [← hc0, ← Finset.sum_coe_sort]; exact Finset.sum_congr rfl fun v _ => by simp⟩
  refine ⟨l, hl, c, fun v hv => ?_, hc.symm⟩
  by_contra hn
  obtain ⟨l', a1, a2, a3, -, a5⟩ := step hR h1 h2 h3 hv
  exact absurd (hmax l' (hcl l hl v hv l' a1 a2 a3)) (not_le.2 (a5 z c hc.symm (not_le.1 hn)))
end LP
end FANTIGHT

/-! ### part D -/
namespace FANTIGHT
section PartD
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
/-- the labels and the group elements of a face -/
theorem face_data {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : ∃ (C : Bool → Finset (B →₀ ℝ)) (g : Bool → W), (∀ b, IsCluster χ (C b)) ∧
    (∀ v ∈ c, v.vtx.root ∈ C v.half ∧ v.vtx.pt = ϱ (g v.half) (xv χ v.vtx.root)) ∧
    ∀ a ∈ C false, ∀ b ∈ C true, mixedAdj cs χ ω k ⟨a, ϱ (g false) (xv χ a)⟩ ⟨b, ϱ (g true) (xv χ b)⟩ := by
  classical
  obtain ⟨f, hf, hcf⟩ := facet_cover cs χ (fan hω hM hk) c hc
  obtain ⟨C, D, hC, hD, u, r, hr, rfl⟩ := (F79.Facets.mem_facets_xi_iff cs χ ω k f).1 hf
  refine ⟨fun b => if b then D else C, fun b => if b then u * r else u, fun b => by cases b <;> simpa, fun v hv => ?_, fun a ha b hb => ?_⟩
  · rcases Finset.mem_union.1 (hcf hv) with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h; exact ⟨by simpa using hx, by simp⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h; exact ⟨by simpa using hx, by simp⟩
  · simp only [Bool.false_eq_true, if_false, if_true] at ha hb ⊢
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact (F76.OneSheet.mixedAdj_act cs χ ω k u a b _ _).2 (hr a ha b hb)

/-- the labels of the points of one copy -/
noncomputable def lbl (Z : Finset (XiVtx B)) (b : Bool) : Finset (B →₀ ℝ) := (Z.filter fun v => v.half = b).image fun v => v.vtx.root

theorem mem_lbl {Z : Finset (XiVtx B)} {b : Bool} {a : B →₀ ℝ} : a ∈ lbl Z b ↔ ∃ v ∈ Z, v.half = b ∧ v.vtx.root = a := by
  unfold lbl; simp [and_assoc]

include hω hM hk in
theorem eq_of_root {v v' : XiVtx B} (h : ({v, v'} : Finset (XiVtx B)) ∈ Xi cs χ ω k) (h1 : v.half = v'.half) (h2 : v.vtx.root = v'.vtx.root) : v = v' := by
  obtain ⟨C, g, -, hg, -⟩ := face_data hω hM hk h
  have a1 := (hg v (by simp)).2
  have a2 := (hg v' (by simp)).2
  rw [h1, h2, ← a2] at a1
  obtain ⟨b, ⟨r, p⟩⟩ := v
  obtain ⟨b', ⟨r', p'⟩⟩ := v'
  simp only at h1 h2 a1
  rw [h1, h2, a1]

include hω hM hk in
theorem lbl_mem {Z : Finset (XiVtx B)} (hZ : Flagged cs χ ω k Z) (b : Bool) : lbl Z b ∈ gammaC χ := by
  classical
  refine (F44.Bridge.mem_gammaC_iff χ _).2 ⟨fun a ha => ?_, fun a ha a' ha' hne => ?_⟩
  · obtain ⟨v, hv, -, rfl⟩ := mem_lbl.1 ha
    obtain ⟨C, g, hC, hg, -⟩ := face_data hω hM hk (hZ v hv v hv)
    exact ((F44.Bridge.mem_gammaC_iff χ _).1 (hC v.half).1).1 (hg v (by simp)).1
  · obtain ⟨v, hv, hb, rfl⟩ := mem_lbl.1 ha
    obtain ⟨v', hv', hb', rfl⟩ := mem_lbl.1 ha'
    obtain ⟨C, g, hC, hg, -⟩ := face_data hω hM hk (hZ v hv v' hv')
    have h1 := (hg v (by simp)).1
    have h2 := (hg v' (by simp)).1
    rw [hb] at h1; rw [hb'] at h2
    exact ((F44.Bridge.mem_gammaC_iff χ _).1 (hC b).1).2 _ h1 _ h2 hne

include hω hM hk in
theorem card_lbl {Z : Finset (XiVtx B)} (hZ : Flagged cs χ ω k Z) (b : Bool) : (lbl Z b).card = (Z.filter fun v => v.half = b).card := by
  unfold lbl
  refine Finset.card_image_of_injOn fun v hv v' hv' h => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv')
  exact eq_of_root hω hM hk (hZ v h1 v' h3) (h2.trans h4.symm) h

include hω hM hk in
/-- a spanning set of this kind has `n` points in each copy and is a basis -/
theorem full {Z : Finset (XiVtx B)} (hZ : Flagged cs χ ω k Z) (hs : Submodule.span ℝ (xiRay χ k '' (Z : Set (XiVtx B))) = ⊤) :
    (∀ b, IsCluster χ (lbl Z b) ∧ (lbl Z b).card = Fintype.card B) ∧ Z.card = 2 * Fintype.card B ∧ LinearIndependent ℝ fun v : Z => xiRay χ k v := by
  classical
  have h1 : 2 * Fintype.card B ≤ Z.card := by
    have h := finrank_span_finset_le_card (R := ℝ) (Z.image (xiRay χ k))
    rw [Set.finrank, Finset.coe_image, hs, F76.XiBase.finrank_top_prod] at h
    exact h.trans Finset.card_image_le
  have h2 : (Z.filter fun v => v.half = true).card + (Z.filter fun v => ¬ v.half = true).card = Z.card := Finset.card_filter_add_card_filter_not _
  simp only [Bool.not_eq_true] at h2
  have h3 : ∀ b, (lbl Z b).card ≤ Fintype.card B := fun b => (F60.gamma_pure cs χ _ (lbl_mem hω hM hk hZ b)).1
  have ht := h3 true
  have hf := h3 false
  rw [card_lbl hω hM hk hZ] at ht hf
  have h4 : ∀ b, (lbl Z b).card = Fintype.card B := fun b => by rw [card_lbl hω hM hk hZ]; cases b <;> omega
  have h5 : Z.card = 2 * Fintype.card B := by omega
  refine ⟨fun b => ⟨(F76.OneSheet.isCluster_iff cs χ _).2 ⟨lbl_mem hω hM hk hZ b, h4 b⟩, h4 b⟩, h5, linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_⟩
  · rw [← hs]; exact Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩)
  · rw [Fintype.card_coe, h5, F76.XiBase.finrank_prod]

/-- a vector is given by its products with the points of one cluster -/
theorem eq_of_form {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) (g : W) {x y : B →₀ ℝ} (h : ∀ a ∈ C, ⟪ϱ g (xv χ a), x⟫ = ⟪ϱ g (xv χ a), y⟫) : x = y := by
  obtain ⟨h1, h2⟩ := (F76.OneSheet.isCluster_iff cs χ C).1 hC
  have h3 := F76.OneSheet.eq_zero_of_form cs χ C h1 h2 (ϱ g⁻¹ (x - y)) fun a ha => by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs g, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply,
      F16.Glue.geometricForm_comm, map_sub, h a ha, sub_self]
  have h4 := congrArg (ϱ g) h3
  rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply, map_zero] at h4
  exact sub_eq_zero.1 h4

include hω hM hk in
theorem pair_same {v v' : XiVtx B} (h : ({v, v'} : Finset (XiVtx B)) ∈ Xi cs χ ω k) (h1 : v.half = v'.half) : ⟪v.vtx.pt, v'.vtx.pt⟫ = ⟪xv χ v.vtx.root, xv χ v'.vtx.root⟫ := by
  obtain ⟨C, g, -, hg, -⟩ := face_data hω hM hk h
  rw [(hg v (by simp)).2, (hg v' (by simp)).2, h1, F16.Glue.geometricForm_geometricRepresentation]

include hω hM hk in
theorem pair_mixed {v v' : XiVtx B} (h : ({v, v'} : Finset (XiVtx B)) ∈ Xi cs χ ω k) (h1 : v.half = false) (h2 : v'.half = true) :
    mixedAdj cs χ ω k v.vtx v'.vtx ∧ (∃ g, v.vtx.pt = ϱ g (xv χ v.vtx.root)) ∧ ∃ g, v'.vtx.pt = ϱ g (xv χ v'.vtx.root) := by
  obtain ⟨C, g, -, hg, h3⟩ := face_data hω hM hk h
  obtain ⟨a1, a2⟩ := hg v (by simp)
  obtain ⟨b1, b2⟩ := hg v' (by simp)
  refine ⟨?_, ⟨_, a2⟩, ⟨_, b2⟩⟩
  rw [h1] at a1 a2
  rw [h2] at b1 b2
  have := h3 _ a1 _ b1
  rwa [← a2, ← b2] at this

include hω in
/-- the product of two points of the two copies in a common cone is given by the labels -/
theorem mixed_form {a b y z y' z' : B →₀ ℝ} (h : mixedAdj cs χ ω k ⟨a, y⟩ ⟨b, z⟩) (h' : mixedAdj cs χ ω k ⟨a, y'⟩ ⟨b, z'⟩)
    (hy : ∃ g, y = ϱ g (xv χ a)) (hz : ∃ g, z = ϱ g (xv χ b)) (hy' : ∃ g, y' = ϱ g (xv χ a)) (hz' : ∃ g, z' = ϱ g (xv χ b)) : ⟪y, z⟫ = ⟪y', z'⟫ := by
  obtain ⟨g1, h1⟩ := hy
  obtain ⟨g2, h2⟩ := hz
  obtain ⟨g3, h3⟩ := hy'
  obtain ⟨g4, h4⟩ := hz'
  refine F76.OneSheet.form_eq_of_adj cs χ ω hω k a b y z y' z' (g3 * g1⁻¹) (g4 * g2⁻¹) ?_ ?_ h h'
  · rw [h3, h1, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]
  · rw [h4, h2, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]

include hω hM hk in
/-- if the points of one copy come from one group element, the set is a maximal cone of the fan -/
theorem facet_of_half {Z : Finset (XiVtx B)} (hZ : Flagged cs χ ω k Z) (hs : Submodule.span ℝ (xiRay χ k '' (Z : Set (XiVtx B))) = ⊤)
    (b : Bool) (g : W) (hg : ∀ v ∈ Z, v.half = b → v.vtx.pt = ϱ g (xv χ v.vtx.root)) : Z ∈ facets (Xi cs χ ω k) := by
  classical
  obtain ⟨hC, hZc, -⟩ := full hω hM hk hZ hs
  obtain ⟨r, hr⟩ := ROTCM.u1e B W M cs hM χ ω hω k hk _ _ (hC false).1 (hC true).1
  have key : ∃ u, (∀ v ∈ Z, v.half = false → v.vtx.pt = ϱ u (xv χ v.vtx.root)) ∧ ∀ v ∈ Z, v.half = true → v.vtx.pt = ϱ (u * r) (xv χ v.vtx.root) := by
    cases b with
    | false =>
      refine ⟨g, hg, fun v hv hb => eq_of_form (hC false).1 g fun a ha => ?_⟩
      obtain ⟨w, hw, hwb, rfl⟩ := mem_lbl.1 ha
      obtain ⟨p1, p2, p3⟩ := pair_mixed hω hM hk (hZ w hw v hv) hwb hb
      have h1 := (F76.OneSheet.mixedAdj_act cs χ ω k g _ _ _ _).2 (hr _ ha _ (mem_lbl.2 ⟨v, hv, hb, rfl⟩))
      rw [← F16.Glue.geometricRepresentation_mul_apply] at h1
      rw [← hg w hw hwb]
      rw [← hg w hw hwb] at h1
      exact mixed_form hω p1 h1 p2 p3 p2 ⟨_, rfl⟩
    | true =>
      have hgr : g * r⁻¹ * r = g := inv_mul_cancel_right _ _
      refine ⟨g * r⁻¹, fun v hv hb => eq_of_form (hC true).1 g fun a ha => ?_, by rw [hgr]; exact hg⟩
      obtain ⟨w, hw, hwb, rfl⟩ := mem_lbl.1 ha
      obtain ⟨p1, p2, p3⟩ := pair_mixed hω hM hk (hZ v hv w hw) hb hwb
      have h1 := (F76.OneSheet.mixedAdj_act cs χ ω k (g * r⁻¹) _ _ _ _).2 (hr _ (mem_lbl.2 ⟨v, hv, hb, rfl⟩) _ ha)
      rw [← F16.Glue.geometricRepresentation_mul_apply cs (g * r⁻¹) r, hgr] at h1
      rw [← hg w hw hwb]
      rw [← hg w hw hwb] at h1
      rw [F16.Glue.geometricForm_comm, F16.Glue.geometricForm_comm _ (ϱ (g * r⁻¹) _)]
      exact mixed_form hω p1 h1 p2 p3 ⟨_, rfl⟩ p3
  obtain ⟨u, h1, h2⟩ := key
  have hF : (lbl Z false).image (fun a => (⟨false, ⟨a, ϱ u (xv χ a)⟩⟩ : XiVtx B)) ∪ (lbl Z true).image (fun b => (⟨true, ⟨b, ϱ (u * r) (xv χ b)⟩⟩ : XiVtx B)) ∈ facets (Xi cs χ ω k) :=
    (F79.Facets.mem_facets_xi_iff cs χ ω k _).2 ⟨_, _, (hC false).1, (hC true).1, u, r, hr, rfl⟩
  have hsub : Z ⊆ (lbl Z false).image (fun a => (⟨false, ⟨a, ϱ u (xv χ a)⟩⟩ : XiVtx B)) ∪ (lbl Z true).image (fun b => (⟨true, ⟨b, ϱ (u * r) (xv χ b)⟩⟩ : XiVtx B)) := by
    intro v hv
    rcases hb : v.half with _ | _
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨v.vtx.root, mem_lbl.2 ⟨v, hv, hb, rfl⟩, ?_⟩)
      rw [← h1 v hv hb, ← hb]
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨v.vtx.root, mem_lbl.2 ⟨v, hv, hb, rfl⟩, ?_⟩)
      rw [← h2 v hv hb, ← hb]
  rw [Finset.eq_of_subset_of_card_le hsub (by rw [F79.Kit.card_facet cs χ ω k hF, hZc])]
  exact hF

include hω hM hk in
/-- the points of one copy span the space `V` -/
theorem eq_of_pts {Z : Finset (XiVtx B)} (hZ : Flagged cs χ ω k Z) (hs : Submodule.span ℝ (xiRay χ k '' (Z : Set (XiVtx B))) = ⊤) (b : Bool) {x y : B →₀ ℝ}
    (h : ∀ w ∈ Z, w.half = b → ⟪w.vtx.pt, x⟫ = ⟪w.vtx.pt, y⟫) : x = y := by
  classical
  obtain ⟨hC, -, -⟩ := full hω hM hk hZ hs
  obtain ⟨h1, h2⟩ := (F76.OneSheet.isCluster_iff cs χ _).1 (hC b).1
  have sp := F76.OneSheet.span_xv_eq_top cs χ _ h1 h2
  have li : LinearIndependent ℝ fun a : lbl Z b => xv χ (a : B →₀ ℝ) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq sp.symm) (by rw [Fintype.card_coe, h2, Module.finrank_finsupp_self])
  let b0 := Module.Basis.mk li (le_of_eq sp.symm)
  have hb0 : ∀ a, b0 a = xv χ (a : B →₀ ℝ) := fun a => Module.Basis.mk_apply li _ a
  have hw : ∀ a : lbl Z b, ∃ v ∈ Z, v.half = b ∧ v.vtx.root = a := fun a => mem_lbl.1 a.2
  choose w w1 w2 w3 using hw
  let T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := b0.constr ℝ fun a => (w a).vtx.pt
  have hT : ∀ a, T (xv χ (a : lbl Z b)) = (w a).vtx.pt := fun a => by rw [← hb0]; exact b0.constr_basis ℝ _ a
  have iso : (F16.CoxeterMatrix.geometricForm M).compl₁₂ T T = F16.CoxeterMatrix.geometricForm M := by
    refine LinearMap.ext_basis b0 b0 fun i j => ?_
    rw [LinearMap.compl₁₂_apply, hb0, hb0, hT, hT, pair_same hω hM hk (hZ _ (w1 i) _ (w1 j)) ((w2 i).trans (w2 j).symm), w3, w3]
  have iso' : ∀ x y, ⟪T x, T y⟫ = ⟪x, y⟫ := fun x y => by rw [← LinearMap.compl₁₂_apply, iso]
  have inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have := F16.Glue.geometricForm_pos cs x hne
    rw [← iso', hx, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective.1 inj) (x - y)
  have h0 := F76.OneSheet.eq_zero_of_form cs χ _ h1 h2 d fun a ha => by
    rw [← iso', hd, hT ⟨a, ha⟩, F16.Glue.geometricForm_comm, map_sub, h _ (w1 _) (w2 _), sub_self]
  rw [h0, map_zero] at hd
  exact sub_eq_zero.1 hd.symm
end PartD
end FANTIGHT

/-! ### part E -/
namespace FANTIGHT
section PartE
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω in
theorem coeff_weight (β : B →₀ ℝ) (i : B) : ⟪β, ω i⟫ = β i := by
  conv_lhs => rw [← Finsupp.sum_single β]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  have : ∀ j ∈ β.support, ⟪Finsupp.single j (β j), ω i⟫ = if j = i then β j else 0 := fun j _ => by
    rw [show Finsupp.single j (β j) = β j • (simpleRoot j : B →₀ ℝ) by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply, hω i j]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' β.support i]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

include hω in
/-- vectors of the orbits of the weights, two by two in one chamber, are in one chamber -/
theorem one_chamber (y : B → B →₀ ℝ) (h : ∀ i j, ∃ u : W, y i = ϱ u (ω i) ∧ y j = ϱ u (ω j)) : ∃ g : W, ∀ i, y i = ϱ g (ω i) := by
  classical
  obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs (∑ i, y i)
  have hw' : ∀ l, 0 ≤ ∑ i, ⟪simpleRoot l, ϱ w (y i)⟫ := fun l => by
    have h1 : 0 ≤ ⟪simpleRoot l, ϱ w (∑ i, y i)⟫ := hw l
    rwa [map_sum, map_sum] at h1
  have hprod : ∀ l i j, 0 ≤ ⟪simpleRoot l, ϱ w (y i)⟫ * ⟪simpleRoot l, ϱ w (y j)⟫ := fun l i j => by
    obtain ⟨u, h1, h2⟩ := h i j
    have e : ∀ v, ⟪simpleRoot l, ϱ w (ϱ u v)⟫ = ⟪ϱ (w * u)⁻¹ (simpleRoot l), v⟫ := fun v => by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs (w * u) (ϱ (w * u)⁻¹ (simpleRoot l)), ← F16.Glue.geometricRepresentation_mul_apply cs (w * u) (w * u)⁻¹, mul_inv_cancel,
        F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_mul_apply]
    rw [h1, h2, e, e, coeff_weight hω, coeff_weight hω]
    have hr : ϱ (w * u)⁻¹ (simpleRoot l) ∈ F9.roots cs := ⟨(w * u)⁻¹, l, rfl⟩
    rcases (F9.Glue.root_nonneg_or_nonpos cs _ hr).1 with hp | hp
    · exact mul_nonneg (hp i) (hp j)
    · exact mul_nonneg_of_nonpos_of_nonpos (hp i) (hp j)
  have hpos : ∀ l i, 0 ≤ ⟪simpleRoot l, ϱ w (y i)⟫ := fun l i => by
    by_contra hn
    have hn' := not_le.1 hn
    have : ∑ j, ⟪simpleRoot l, ϱ w (y j)⟫ < 0 := Finset.sum_neg' (fun j _ => by
      by_contra hc
      have := mul_neg_of_neg_of_pos hn' (not_le.1 hc)
      exact absurd (hprod l i j) (not_le.2 this)) ⟨i, Finset.mem_univ i, hn'⟩
    exact absurd (hw' l) (not_le.2 this)
  refine ⟨w⁻¹, fun i => ?_⟩
  obtain ⟨u, h1, -⟩ := h i i
  have h2 : ϱ (w * u) (ω i) = ω i := F9.Glue.eq_of_mem_closedChamber cs (w := w * u) (x := ω i)
    (fun l => by show 0 ≤ ⟪simpleRoot l, ω i⟫; rw [hω i l]; split_ifs <;> norm_num)
    (fun l => by show 0 ≤ ⟪simpleRoot l, ϱ (w * u) (ω i)⟫; rw [F16.Glue.geometricRepresentation_mul_apply, ← h1]; exact hpos l i)
  rw [F16.Glue.geometricRepresentation_mul_apply, ← h1] at h2
  rw [← h2, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]

/-- the first labels -/
noncomputable def C0 (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Finset (B →₀ ℝ) := Finset.univ.image fun i => lab cs χ 0 i

include hω hM in
theorem xv0 (i : B) : xv χ (lab cs χ 0 i) = ϱ (χ.prod false) ((1 / 2 : ℝ) • ω i) := by
  have hb := bit_le χ i
  have h2 := ord_two hω hM (cs := cs) (χ := χ)
  rw [lab_xv cs χ hM hω 0 i (by omega), map_smul, wt_zero]
  split_ifs with hc
  · congr 1
    exact (HXT71.prod_omega cs χ hω false (by rw [hc]; decide)).symm
  · rfl

include hω hM hk in
theorem start {Z : Finset (XiVtx B)} (hZ : Flagged cs χ ω k Z) (h0 : lbl Z false = C0 cs χ) : ∃ g : W, ∀ v ∈ Z, v.half = false → v.vtx.pt = ϱ g (xv χ v.vtx.root) := by
  classical
  have hw : ∀ i, ∃ v ∈ Z, v.half = false ∧ v.vtx.root = lab cs χ 0 i := fun i => mem_lbl.1 (by rw [h0]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
  choose w w1 w2 w3 using hw
  obtain ⟨g, hg⟩ := one_chamber hω (cs := cs) (fun i => (2 : ℝ) • (w i).vtx.pt) fun i j => by
    obtain ⟨C, g, -, h, -⟩ := face_data hω hM hk (hZ _ (w1 i) _ (w1 j))
    have key : ∀ l, (w l).vtx.pt = ϱ (g (w l).half) (xv χ (w l).vtx.root) → (2 : ℝ) • (w l).vtx.pt = ϱ (g false * χ.prod false) (ω l) := fun l e => by
      rw [e, w2, w3, xv0 hω hM, F16.Glue.geometricRepresentation_mul_apply, ← map_smul, ← map_smul, smul_smul]; norm_num
    exact ⟨g false * χ.prod false, key i (h _ (by simp)).2, key j (h _ (by simp)).2⟩
  refine ⟨g * (χ.prod false)⁻¹, fun v hv hb => ?_⟩
  have h1 : v.vtx.root ∈ C0 cs χ := by rw [← h0]; exact mem_lbl.2 ⟨v, hv, hb, rfl⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
  have h2 : v = w i := eq_of_root hω hM hk (hZ _ hv _ (w1 i)) (hb.trans (w2 i).symm) (by rw [w3, hi])
  have h3 := hg i
  rw [h2, w3, xv0 hω hM, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply, map_smul, ← h3, smul_smul]
  norm_num

/-- the rays of the fan -/
noncomputable def rays (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Finset (XiVtx B) := (Xi cs χ ω k).biUnion id

include hω hM hk in
theorem mem_rays {v : XiVtx B} : v ∈ rays cs χ ω k ↔ {v} ∈ Xi cs χ ω k := by
  classical
  unfold rays
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨c, hc, hv⟩; exact (fan hω hM hk).1.2 c hc _ (Finset.singleton_subset_iff.2 hv)
  · intro h; exact ⟨_, h, Finset.mem_singleton_self v⟩

include hω hM hk in
theorem rays_span (z : (B →₀ ℝ) × (B →₀ ℝ)) : ∃ a : XiVtx B → ℝ, (∀ v ∈ rays cs χ ω k, 0 ≤ a v) ∧ z = ∑ v ∈ rays cs χ ω k, a v • xiRay χ k v := by
  classical
  obtain ⟨c, hc, hz⟩ := (fan hω hM hk).2.2.2.2 z trivial
  exact cone_mono (ρ := xiRay χ k) (show c ⊆ rays cs χ ω k from fun v hv => (mem_rays hω hM hk).2 ((fan hω hM hk).1.2 c hc _ (Finset.singleton_subset_iff.2 hv))) hz

variable {h : XiVtx B → ℝ} (hh : ∀ v, {v} ∈ Xi cs χ ω k → 0 < h v) (hP : PairCond cs χ ω k h)

include hω hM hk hP in
theorem flagged_Tt {l : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hl : Low (xiRay χ k) (rays cs χ ω k) h l) : Flagged cs χ ω k (Tt (xiRay χ k) (rays cs χ ω k) h l) := fun v hv v' hv' => by
  obtain ⟨a1, a2⟩ := mem_Tt.1 hv
  obtain ⟨b1, b2⟩ := mem_Tt.1 hv'
  exact hP l (fun v hv => hl v ((mem_rays hω hM hk).2 hv)) v v' ((mem_rays hω hM hk).1 a1) ((mem_rays hω hM hk).1 b1) a2 b2

/-- a vertex of the polytope of the linear functions that are at most `h` on the rays -/
def Vert (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (h : XiVtx B → ℝ) (l : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) : Prop :=
  Low (xiRay χ k) (rays cs χ ω k) h l ∧ Submodule.span ℝ (xiRay χ k '' (Tt (xiRay χ k) (rays cs χ ω k) h l : Set (XiVtx B))) = ⊤

include hω hM hk in
/-- a set of the kind of `full` that contains all points of another one except one has the same points in the other copy -/
theorem other_copy {Z Z' : Finset (XiVtx B)} (hZ : Flagged cs χ ω k Z) (hs : Submodule.span ℝ (xiRay χ k '' (Z : Set (XiVtx B))) = ⊤)
    (hZ' : Flagged cs χ ω k Z') (hs' : Submodule.span ℝ (xiRay χ k '' (Z' : Set (XiVtx B))) = ⊤) {v0 : XiVtx B} (h : ∀ v ∈ Z, v ≠ v0 → v ∈ Z') :
    ∀ v ∈ Z', v.half = (!v0.half) → v ∈ Z := by
  classical
  have h1 := ((full hω hM hk hZ hs).1 (!v0.half)).2
  have h2 := ((full hω hM hk hZ' hs').1 (!v0.half)).2
  rw [card_lbl hω hM hk hZ] at h1
  rw [card_lbl hω hM hk hZ'] at h2
  have h3 : (Z.filter fun v => v.half = !v0.half) ⊆ Z'.filter fun v => v.half = !v0.half := fun v hv => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨h v a (fun e => by rw [e] at b; cases h : v0.half <;> rw [h] at b <;> simp at b), b⟩
  have h4 := Finset.eq_of_subset_of_card_le h3 (by rw [h1, h2])
  intro v hv hb
  exact (Finset.mem_filter.1 (h4 ▸ Finset.mem_filter.2 ⟨hv, hb⟩ : v ∈ Z.filter fun v => v.half = !v0.half)).1

include hω hM hk in
/-- a family of spanning flagged sets with the wall property has a member with the first labels in the first copy -/
theorem exists_start (𝓕 : Set (Finset (XiVtx B))) (hne : 𝓕.Nonempty)
    (hfl : ∀ Z ∈ 𝓕, Flagged cs χ ω k Z ∧ Submodule.span ℝ (xiRay χ k '' (Z : Set (XiVtx B))) = ⊤)
    (hst : ∀ Z ∈ 𝓕, ∀ v0 ∈ Z, ∃ Z' ∈ 𝓕, (∀ v ∈ Z, v ≠ v0 → v ∈ Z') ∧ v0 ∉ Z') : ∃ Z ∈ 𝓕, lbl Z false = C0 cs χ := by
  classical
  obtain ⟨Z0, hZ0⟩ := hne
  have c1 := ((full hω hM hk (hfl _ hZ0).1 (hfl _ hZ0).2).1 false)
  have c0 : IsCluster χ (C0 cs χ) := by
    have hC0 : C0 cs χ = HXT45.starCluster χ χ.colour true := by
      unfold HXT45.starCluster C0
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine exists_congr fun i => ?_
      rw [lab_zero]; cases χ.colour i <;> simp
    rw [hC0]
    exact ⟨HXT45.starCluster_mem_gammaC cs hM χ χ.colour true, fun D hD h => (HXT45.starCluster_maximal cs hM χ χ.colour true hD h).symm⟩
  have c0' := (F76.OneSheet.isCluster_iff cs χ _).1 c0
  have c1' := (F76.OneSheet.isCluster_iff cs χ _).1 c1.1
  have hconn := F60.gamma_strongConn cs χ _ c1'.1 _ c0'.1 c1'.2 c0'.2
  suffices H : ∀ C, Relation.ReflTransGen (fun g g' : Finset (B →₀ ℝ) => g ∈ gammaC χ ∧ g' ∈ gammaC χ ∧
        g.card = Fintype.card B ∧ g'.card = Fintype.card B ∧ (g ∩ g').card + 1 = Fintype.card B) (lbl Z0 false) C →
      ∃ Z ∈ 𝓕, lbl Z false = C from H _ (by convert hconn)
  intro C hC
  induction hC with
  | refl => exact ⟨Z0, hZ0, rfl⟩
  | @tail C C' _ hstep ih =>
    obtain ⟨Z, hZ, rfl⟩ := ih
    obtain ⟨g1, g2, g3, g4, g5⟩ := hstep
    obtain ⟨hF, b2⟩ := hfl Z hZ
    have hne : C' ≠ lbl Z false := fun e => by rw [e, Finset.inter_self] at g5; omega
    have hd : (lbl Z false \ C').card = 1 := by have := Finset.card_sdiff_add_card_inter (lbl Z false) C'; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hd
    have ha' : a ∈ lbl Z false \ C' := by rw [ha]; exact Finset.mem_singleton_self a
    have hsub : ∀ b ∈ lbl Z false, b ≠ a → b ∈ C' := fun b hb hba => by
      by_contra hn
      exact hba (Finset.mem_singleton.1 (ha ▸ Finset.mem_sdiff.2 ⟨hb, hn⟩))
    obtain ⟨v0, v1, v2, v3⟩ := mem_lbl.1 (Finset.mem_sdiff.1 ha').1
    obtain ⟨Z', hZ', d3, d4⟩ := hst Z hZ v0 v1
    obtain ⟨hF', d2⟩ := hfl Z' hZ'
    refine ⟨Z', hZ', ?_⟩
    obtain ⟨f', -, -, -, -, hu⟩ := F76.OneSheet.flip_exists cs χ _ g1 g3 a (Finset.mem_sdiff.1 ha').1
    have k1 : lbl Z' false = lbl Z false ∨ lbl Z' false = f' := hu _ (lbl_mem hω hM hk hF' false) ((full hω hM hk hF' d2).1 false).2 fun b hb hba => by
      obtain ⟨w, w1, w2, w3⟩ := mem_lbl.1 hb
      exact mem_lbl.2 ⟨w, d3 w w1 (fun e => hba (by rw [← w3, e, v3])), w2, w3⟩
    have k2 : C' = lbl Z false ∨ C' = f' := hu _ g2 g4 hsub
    rcases k1 with k1 | k1
    · exfalso
      obtain ⟨w, w1, w2, w3⟩ := mem_lbl.1 (k1 ▸ (Finset.mem_sdiff.1 ha').1 : a ∈ lbl Z' false)
      have hoc := other_copy hω hM hk hF b2 hF' d2 (v0 := v0) d3
      have e : w.vtx.pt = v0.vtx.pt := eq_of_pts hω hM hk hF' d2 true fun u u1 u2 => by
        have u3 : u ∈ Z := hoc u u1 (by rw [u2, v2]; rfl)
        obtain ⟨p1, p2, p3⟩ := pair_mixed hω hM hk (hF' w w1 u u1) w2 u2
        obtain ⟨q1, q2, -⟩ := pair_mixed hω hM hk (hF v0 v1 u u3) v2 u2
        have hwv : w.vtx.root = v0.vtx.root := w3.trans v3.symm
        rw [F16.Glue.geometricForm_comm, F16.Glue.geometricForm_comm _ v0.vtx.pt]
        have p1' : mixedAdj cs χ ω k ⟨v0.vtx.root, w.vtx.pt⟩ ⟨u.vtx.root, u.vtx.pt⟩ := by rw [← hwv]; exact p1
        rw [hwv] at p2
        exact mixed_form hω p1' q1 p2 p3 q2 p3
      have : w = v0 := by
        obtain ⟨b, ⟨r, p⟩⟩ := w
        obtain ⟨b', ⟨r', p'⟩⟩ := v0
        simp only at w2 w3 v2 v3 e
        rw [w2, v2, w3, v3, e]
      exact d4 (this ▸ w1)
    · rcases k2 with k2 | k2
      · exact absurd k2 hne
      · rw [k1, k2]

include hω hM hk hh hP in
/-- there is a vertex with the first labels in the first copy -/
theorem vertex0 : ∃ l, Vert cs χ ω k h l ∧ lbl (Tt (xiRay χ k) (rays cs χ ω k) h l) false = C0 cs χ := by
  have hR := rays_span hω hM hk
  obtain ⟨l0, a1, a2⟩ := exists_vertex (E := (B →₀ ℝ) × (B →₀ ℝ)) (ρ := xiRay χ k) (R := rays cs χ ω k) (h := h) hR (fun v hv => (hh v ((mem_rays hω hM hk).1 hv)).le)
  obtain ⟨_, ⟨l, hl, rfl⟩, h0⟩ := exists_start hω hM hk ((fun l => Tt (xiRay χ k) (rays cs χ ω k) h l) '' {l | Vert cs χ ω k h l}) ⟨_, l0, ⟨a1, a2⟩, rfl⟩
    (by rintro _ ⟨l, hl, rfl⟩; exact ⟨flagged_Tt hω hM hk hP hl.1, hl.2⟩)
    (by
      rintro _ ⟨l, hl, rfl⟩ v0 hv0
      obtain ⟨l', d1, d2, d3, d4, -⟩ := step (E := (B →₀ ℝ) × (B →₀ ℝ)) (ρ := xiRay χ k) (R := rays cs χ ω k) (h := h) hR hl.1 hl.2 (full hω hM hk (flagged_Tt hω hM hk hP hl.1) hl.2).2.2 hv0
      exact ⟨_, ⟨l', ⟨d1, d2⟩, rfl⟩, d3, d4⟩)
  exact ⟨l, hl, h0⟩

include hω hM hk hh hP in
/-- each vector is in the cone of the tight rays of a vertex, and this cone is a cone of the fan -/
theorem reach (z : (B →₀ ℝ) × (B →₀ ℝ)) : ∃ l, Low (xiRay χ k) (rays cs χ ω k) h l ∧ Tt (xiRay χ k) (rays cs χ ω k) h l ∈ facets (Xi cs χ ω k) ∧
    z ∈ coneOf (xiRay χ k) (Tt (xiRay χ k) (rays cs χ ω k) h l) := by
  classical
  have hR := rays_span hω hM hk
  obtain ⟨l0, ⟨a1, a2⟩, a3⟩ := vertex0 hω hM hk hh hP
  have hF0 := flagged_Tt hω hM hk hP a1
  obtain ⟨g, hg⟩ := start hω hM hk hF0 a3
  have h0 := facet_of_half hω hM hk hF0 a2 false g hg
  obtain ⟨l, ⟨⟨b1, b2⟩, b3⟩, b4⟩ := max_cone (E := (B →₀ ℝ) × (B →₀ ℝ)) (ρ := xiRay χ k) (R := rays cs χ ω k) (h := h) hR {l | Vert cs χ ω k h l ∧ Tt (xiRay χ k) (rays cs χ ω k) h l ∈ facets (Xi cs χ ω k)} ⟨l0, ⟨a1, a2⟩, h0⟩
    (fun l hl => ⟨hl.1.1, hl.1.2, (full hω hM hk (flagged_Tt hω hM hk hP hl.1.1) hl.1.2).2.2⟩)
    (fun l hl v0 hv0 l' d1 d2 d3 => by
      obtain ⟨⟨e1, e2⟩, e3⟩ := hl
      have hF := flagged_Tt hω hM hk hP e1
      have hF' := flagged_Tt hω hM hk hP d1
      obtain ⟨C, g, -, hg, -⟩ := face_data hω hM hk (Finset.mem_filter.1 e3).1
      refine ⟨⟨d1, d2⟩, facet_of_half hω hM hk hF' d2 (!v0.half) (g (!v0.half)) fun v hv hb => ?_⟩
      have := (hg v (other_copy hω hM hk hF e2 hF' d2 d3 v hv hb)).2
      rwa [hb] at this) z
  exact ⟨l, b1, b3, b4⟩

include hω hM hk in
/-- Theorem 1: the pair condition gives strict convexity -/
theorem strict_of_pair {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hpos : ∀ v, {v} ∈ Xi cs χ ω k → 0 < f (xiRay χ k v))
    (hP : PairCond cs χ ω k fun v => f (xiRay χ k v)) : StrictlyConvex cs χ ω k f := by
  classical
  have hF := fan hω hM hk
  have key : ∀ z, ∃ L, Below cs χ ω k f L ∧ Tt (xiRay χ k) (rays cs χ ω k) (fun v => f (xiRay χ k v)) L ∈ Xi cs χ ω k ∧ f z = L z := fun z => by
    obtain ⟨L, h1, h2, h3⟩ := reach hω hM hk hpos hP z
    have h2' := (Finset.mem_filter.1 h2).1
    refine ⟨L, fun v hv => h1 v ((mem_rays hω hM hk).2 hv), h2', ?_⟩
    obtain ⟨L', hL'⟩ := hf _ ⟨_, h2', rfl⟩
    rw [hL' z h3]
    obtain ⟨a, ha, rfl⟩ := h3
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h4 := cone_pt (ρ := xiRay χ k) hv zero_le_one
    rw [one_smul] at h4
    rw [map_smul, map_smul, (mem_Tt.1 hv).2, hL' _ h4]
  have tight : ∀ L, Below cs χ ω k f L → ∀ z, L z = f z → z ∈ coneOf (xiRay χ k) (Tt (xiRay χ k) (rays cs χ ω k) (fun v => f (xiRay χ k v)) L) := fun L hL z hz => by
    obtain ⟨c, hc, hzc⟩ := hF.2.2.2.2 z trivial
    obtain ⟨L', hL'⟩ := hf _ ⟨c, hc, rfl⟩
    rw [hL' z hzc] at hz
    obtain ⟨a, ha, rfl⟩ := hzc
    have hr : ∀ v ∈ c, L (xiRay χ k v) ≤ L' (xiRay χ k v) := fun v hv => by
      have h4 := cone_pt (ρ := xiRay χ k) hv zero_le_one
      rw [one_smul] at h4
      rw [← hL' _ h4]
      exact hL v (hF.1.2 c hc _ (Finset.singleton_subset_iff.2 hv))
    have h5 : ∀ v ∈ c, a v * (L' (xiRay χ k v) - L (xiRay χ k v)) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (ha v hv) (sub_nonneg.2 (hr v hv))).1 ?_
      rw [map_sum, map_sum] at hz
      simp only [map_smul, smul_eq_mul] at hz
      simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_self]
    have h6 : ∀ v ∈ c, v ∉ Tt (xiRay χ k) (rays cs χ ω k) (fun v => f (xiRay χ k v)) L → a v = 0 := fun v hv hn => by
      rcases mul_eq_zero.1 (h5 v hv) with h7 | h7
      · exact h7
      · refine absurd (mem_Tt.2 ⟨(mem_rays hω hM hk).2 (hF.1.2 c hc _ (Finset.singleton_subset_iff.2 hv)), ?_⟩) hn
        have h4 := cone_pt (ρ := xiRay χ k) hv zero_le_one
        rw [one_smul] at h4
        rw [hL' _ h4]; linarith
    refine cone_mono (ρ := xiRay χ k) (Finset.inter_subset_right (s₁ := c)) ⟨a, fun v hv => ha v (Finset.mem_inter.1 hv).1, ?_⟩
    refine (Finset.sum_subset Finset.inter_subset_left fun v hv hn => ?_).symm
    rw [h6 v hv fun h => hn (Finset.mem_inter.2 ⟨hv, h⟩), zero_smul]
  refine ⟨fun z z' => ?_, fun z z' h => ?_⟩
  · obtain ⟨L, h1, -, h3⟩ := key (z + z')
    rw [h3, map_add]
    exact add_le_add (below_le hω hM hk hf h1 z) (below_le hω hM hk hf h1 z')
  · obtain ⟨L, h1, h2, h3⟩ := key (z + z')
    rw [h, map_add] at h3
    have h4 := below_le hω hM hk hf h1 z
    have h5 := below_le hω hM hk hf h1 z'
    exact ⟨_, ⟨_, h2, rfl⟩, tight L h1 z (by linarith), tight L h1 z' (by linarith)⟩
end PartE
end FANTIGHT

/-! ### part F -/
namespace FANTIGHT
section Wall
open F1 F74

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {ι : Type} [LinearOrder ι] {ρ : ι → E} {Φ : Finset (Finset ι)}

/-- in a complete fan each wall of a maximal cone has another maximal cone on its other side -/
theorem wall (hF : IsCompleteFan (⊤ : Submodule ℝ E) ρ Φ) {Z : Finset ι} (hZ : Z ∈ facets Φ) {v0 : ι} (hv0 : v0 ∈ Z) :
    ∃ Z' ∈ facets Φ, (∀ v ∈ Z, v ≠ v0 → v ∈ Z') ∧ v0 ∉ Z' := by
  classical
  have hZΦ := (Finset.mem_filter.1 hZ).1
  let s : E := ∑ v ∈ Z, (if v = v0 then (0 : ℝ) else 1) • ρ v
  let z : ℕ → E := fun n => ∑ v ∈ Z, (if v = v0 then -(1 / ((n : ℝ) + 1)) else 1) • ρ v
  have hz : ∀ n, z n = s - (1 / ((n : ℝ) + 1)) • ρ v0 := fun n => by
    have : (1 / ((n : ℝ) + 1)) • ρ v0 = ∑ v ∈ Z, (if v = v0 then (1 / ((n : ℝ) + 1)) else 0) • ρ v := by
      rw [Finset.sum_eq_single v0 (fun v _ hne => by rw [if_neg hne, zero_smul]) fun h => absurd hv0 h, if_pos rfl]
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [← sub_smul]; split_ifs <;> simp
  have hcov : ∀ n, ∃ c : facets Φ, z n ∈ coneOf ρ (c : Finset ι) := fun n => by
    obtain ⟨c, hc, h⟩ := hF.2.2.2.2 (z n) trivial
    obtain ⟨c', hc', hs⟩ := HXT8.exists_facet_superset hc
    exact ⟨⟨c', hc'⟩, HXT8.coneOf_mono hs h⟩
  choose c hc using hcov
  obtain ⟨⟨Z', hZ'⟩, hinf⟩ := Finite.exists_infinite_fiber c
  have hinf' : (c ⁻¹' {⟨Z', hZ'⟩}).Infinite := Set.infinite_coe_iff.1 hinf
  have hin : ∀ n ∈ c ⁻¹' {⟨Z', hZ'⟩}, z n ∈ coneOf ρ Z' := fun n hn => by have := hc n; rwa [show c n = ⟨Z', hZ'⟩ from hn] at this
  have hZ'Φ := (Finset.mem_filter.1 hZ').1
  have li := hF.2.2.1 Z' hZ'Φ
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range fun a : Z' => ρ (a : ι)) := by
    have := HXT8.span_facet (E := (⊤ : Submodule ℝ E)) hF Z' hZ'
    rw [← this]; exact Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩)
  let b := Module.Basis.mk li sp
  have hb : ∀ v : Z', b v = ρ v := fun v => Module.Basis.mk_apply li sp v
  have hnn : ∀ (v : Z') (x : E), x ∈ coneOf ρ Z' → 0 ≤ b.repr x v := by
    rintro v _ ⟨l, hl, rfl⟩
    rw [← Finset.sum_coe_sort Z' (fun a => l a • ρ a), map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v]
    · rw [← hb, map_smul, b.repr_self]; simpa using hl v v.2
    · intro w _ hw; rw [← hb, map_smul, b.repr_self]; simp [Finsupp.single_apply, hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs : s ∈ coneOf ρ Z' := by
    have hs' : ∀ v : Z', 0 ≤ b.repr s v := fun v => by
      by_contra hn
      have hn' := not_le.1 hn
      obtain ⟨n, hn1, hn2⟩ := hinf'.exists_gt ⌈(-(b.repr (ρ v0) v)) / (-(b.repr s v))⌉₊
      have h1 := hnn v _ (hin n hn1)
      rw [hz, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      have h2 : (-(b.repr (ρ v0) v)) / (-(b.repr s v)) < (n : ℝ) + 1 := by
        have h3 := Nat.le_ceil ((-(b.repr (ρ v0) v)) / (-(b.repr s v)))
        have h4 : ((⌈(-(b.repr (ρ v0) v)) / (-(b.repr s v))⌉₊ : ℕ) : ℝ) < n := by exact_mod_cast hn2
        linarith
      rw [div_lt_iff₀ (by linarith)] at h2
      have h5 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h6 : 1 / ((n : ℝ) + 1) * b.repr (ρ v0) v = b.repr (ρ v0) v / ((n : ℝ) + 1) := by ring
      rw [h6] at h1
      have h7 := sub_nonneg.1 h1
      rw [div_le_iff₀ h5] at h7
      nlinarith
    refine ⟨fun v => if hv : v ∈ Z' then b.repr s ⟨v, hv⟩ else 0, fun v hv => by simpa [hv] using hs' ⟨v, hv⟩, ?_⟩
    conv_lhs => rw [← b.sum_repr s]
    rw [← Finset.sum_coe_sort Z']
    exact Finset.sum_congr rfl fun v _ => by simp [hb]
  have hsZ : s ∈ coneOf ρ Z := ⟨_, fun v _ => by split_ifs <;> norm_num, rfl⟩
  have h1 : s ∈ coneOf ρ Z ∩ coneOf ρ Z' := ⟨hsZ, hs⟩
  rw [hF.2.2.2.1 Z hZΦ Z' hZ'Φ] at h1
  obtain ⟨l, -, hl⟩ := h1
  have hl' : s = ∑ v ∈ Z, (if v ∈ Z' then l v else 0) • ρ v := by
    rw [hl, ← Finset.sum_subset (Finset.inter_subset_left (s₁ := Z) (s₂ := Z')) fun v hv hn => by rw [if_neg fun h => hn (Finset.mem_inter.2 ⟨hv, h⟩), zero_smul]]
    exact Finset.sum_congr rfl fun v hv => by rw [if_pos (Finset.mem_inter.1 hv).2]
  have hsub : ∀ v ∈ Z, v ≠ v0 → v ∈ Z' := fun v hv hne => by
    have := HXT8.coeff_unique (hF.2.2.1 Z hZΦ) (x := s) rfl hl' hv
    by_contra hn
    simp only [hne, if_false, hn] at this
    norm_num at this
  refine ⟨Z', hZ', hsub, fun h0 => ?_⟩
  have e : Z = Z' := (Finset.mem_filter.1 hZ).2 Z' hZ'Φ fun v hv => by
    by_cases h : v = v0
    · rw [h]; exact h0
    · exact hsub v hv h
  obtain ⟨n, hn⟩ := hinf'.nonempty
  obtain ⟨l, hl, hzl⟩ := e ▸ hin n hn
  have := HXT8.coeff_unique (hF.2.2.1 Z hZΦ) (x := z n) rfl hzl hv0
  simp only [if_true] at this
  have h1 := hl v0 hv0
  rw [← this] at h1
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- a property that passes through the walls of a complete fan holds for all maximal cones -/
theorem fan_conn (hF : IsCompleteFan (⊤ : Submodule ℝ E) ρ Φ) (S : Finset ι → Prop) {Z0 : Finset ι} (hZ0 : Z0 ∈ facets Φ) (h0 : S Z0)
    (hS : ∀ Z ∈ facets Φ, ∀ Z' ∈ facets Φ, S Z → (Z ∩ Z').card + 1 = Z.card → S Z') : ∀ Z ∈ facets Φ, S Z := by
  have hsub := F11.Iso.subset_verts_of_isComplex Φ hF.1
  have hres := HXT8.fan_res (E := (⊤ : Submodule ℝ E)) hF
  have hsph := F75.fanSphere E (F11.verts Φ) (⊤ : Submodule ℝ E) _ _ hres
  have hcon := (F7.isHomologySphere_stronglyConnected _ _ hsph).2
  have hlift : ∀ Z ∈ facets Φ, ∃ w ∈ facets (F11.Iso.res Φ), w.map (HXT8.vertEmb (F11.verts Φ)) = Z := fun Z hZ => by
    have e : (Z.subtype (· ∈ F11.verts Φ)).map (HXT8.vertEmb (F11.verts Φ)) = Z := F11.Iso.map_subtype_of_subset (hsub Z (Finset.mem_filter.1 hZ).1)
    exact ⟨_, (HXT8.mem_facets_res hF.1).2 (by rw [e]; exact hZ), e⟩
  obtain ⟨w0, hw0, e0⟩ := hlift Z0 hZ0
  intro Z hZ
  obtain ⟨w, hw, rfl⟩ := hlift Z hZ
  have h := hcon w0 hw0 w hw
  clear hZ hw
  induction h with
  | refl => rw [e0]; exact h0
  | tail _ hstep ih =>
    obtain ⟨g1, g2, g3, -⟩ := hstep
    refine hS _ ((HXT8.mem_facets_res hF.1).1 g1) _ ((HXT8.mem_facets_res hF.1).1 g2) ih ?_
    rw [← Finset.map_inter, Finset.card_map, Finset.card_map]
    convert g3
end Wall

section PartF
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
/-- a spanning flagged set that contains all rays of a maximal cone of the fan except one is a maximal cone -/
theorem spread {Z Z' : Finset (XiVtx B)} (hZ : Z ∈ facets (Xi cs χ ω k)) (hF : Flagged cs χ ω k Z) (hs : Submodule.span ℝ (xiRay χ k '' (Z : Set (XiVtx B))) = ⊤)
    (hF' : Flagged cs χ ω k Z') (hs' : Submodule.span ℝ (xiRay χ k '' (Z' : Set (XiVtx B))) = ⊤) {v0 : XiVtx B} (h : ∀ v ∈ Z, v ≠ v0 → v ∈ Z') : Z' ∈ facets (Xi cs χ ω k) := by
  obtain ⟨C, g, -, hg, -⟩ := face_data hω hM hk (Finset.mem_filter.1 hZ).1
  refine facet_of_half hω hM hk hF' hs' (!v0.half) (g (!v0.half)) fun v hv hb => ?_
  have := (hg v (other_copy hω hM hk hF hs hF' hs' h v hv hb)).2
  rwa [hb] at this

include hω hM hk in
/-- Theorem 1': the fan is the only complete fan of this kind -/
theorem rigid {Φ : Finset (Finset (XiVtx B))} (hΦ : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) Φ) (hfl : ∀ c ∈ Φ, Flagged cs χ ω k c) :
    Φ = Xi cs χ ω k := by
  classical
  have hX := fan hω hM hk
  have hsp : ∀ Z ∈ facets Φ, Submodule.span ℝ (xiRay χ k '' (Z : Set (XiVtx B))) = ⊤ := fun Z hZ => HXT8.span_facet (E := (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)))) hΦ Z hZ
  have hin : ∀ {Z}, Z ∈ facets Φ → Z ∈ Φ := fun h => (Finset.mem_filter.1 h).1
  obtain ⟨c0, hc0, -⟩ := hΦ.2.2.2.2 0 trivial
  obtain ⟨c1, hc1, -⟩ := HXT8.exists_facet_superset hc0
  obtain ⟨Z0, hZ0, h0⟩ := exists_start hω hM hk {Z | Z ∈ facets Φ} ⟨c1, hc1⟩ (fun Z hZ => ⟨hfl Z (hin hZ), hsp Z hZ⟩) (fun Z hZ v0 hv0 => wall hΦ hZ hv0)
  obtain ⟨g, hg⟩ := start hω hM hk (hfl Z0 (hin hZ0)) h0
  have key : ∀ Z ∈ facets Φ, Z ∈ facets (Xi cs χ ω k) := fan_conn hΦ (fun Z => Z ∈ facets (Xi cs χ ω k)) hZ0
    (facet_of_half hω hM hk (hfl Z0 (hin hZ0)) (hsp Z0 hZ0) false g hg) fun Z hZ Z' hZ' hS hc => by
      have hd : (Z \ Z').card = 1 := by have := Finset.card_sdiff_add_card_inter Z Z'; omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hd
      refine spread hω hM hk hS (hfl Z (hin hZ)) (hsp Z hZ) (hfl Z' (hin hZ')) (hsp Z' hZ') (v0 := a) fun v hv hne => ?_
      by_contra hn
      exact hne (Finset.mem_singleton.1 (ha ▸ Finset.mem_sdiff.2 ⟨hv, hn⟩))
  have key' : ∀ c ∈ facets (Xi cs χ ω k), c ∈ facets Φ := fun c hc => by
    obtain ⟨c0, hc0, hz⟩ := hΦ.2.2.2.2 (∑ v ∈ c, (1 : ℝ) • xiRay χ k v) trivial
    obtain ⟨Z', hZ', hs⟩ := HXT8.exists_facet_superset hc0
    have h1 : (∑ v ∈ c, (1 : ℝ) • xiRay χ k v) ∈ coneOf (xiRay χ k) c ∩ coneOf (xiRay χ k) Z' := ⟨⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩, cone_mono (ρ := xiRay χ k) hs hz⟩
    have hcX := (Finset.mem_filter.1 hc).1
    have hZX := (Finset.mem_filter.1 (key Z' hZ')).1
    rw [hX.2.2.2.1 c hcX Z' hZX] at h1
    obtain ⟨l, -, hl⟩ := h1
    have hl' : (∑ v ∈ c, (1 : ℝ) • xiRay χ k v) = ∑ v ∈ c, (if v ∈ Z' then l v else 0) • xiRay χ k v := by
      rw [hl, ← Finset.sum_subset (Finset.inter_subset_left (s₁ := c) (s₂ := Z')) fun v hv hn => by rw [if_neg fun h => hn (Finset.mem_inter.2 ⟨hv, h⟩), zero_smul]]
      exact Finset.sum_congr rfl fun v hv => by rw [if_pos (Finset.mem_inter.1 hv).2]
    have hsub : c ⊆ Z' := fun v hv => by
      have := HXT8.coeff_unique (hX.2.2.1 c hcX) (l₁ := fun _ => 1) rfl hl' hv
      by_contra hn
      simp only [hn, if_false] at this
      norm_num at this
    rw [(Finset.mem_filter.1 hc).2 Z' hZX hsub]; exact hZ'
  ext c
  constructor
  · intro hc
    obtain ⟨Z, hZ, hs⟩ := HXT8.exists_facet_superset hc
    exact hX.1.2 Z (Finset.mem_filter.1 (key Z hZ)).1 c hs
  · intro hc
    obtain ⟨Z, hZ, hs⟩ := HXT8.exists_facet_superset hc
    exact hΦ.1.2 Z (hin (key' Z hZ)) c hs
end PartF
end FANTIGHT

/-! ### part G -/
namespace FANTIGHT
section PartG
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

theorem Gam_app (i j : B) : FANPERRON.Gam M i j = if i = j then 0 else -(2 * ⟪simpleRoot i, simpleRoot j⟫) := rfl

theorem Ug_zero : Ug M 0 = 1 := by unfold Ug; simp
theorem Ug_one : Ug M 1 = FANPERRON.Gam M := by unfold Ug; simp
theorem Ug_rec (n : ℕ) : Ug M (n + 2) = FANPERRON.Gam M * Ug M (n + 1) - Ug M n := by
  unfold Ug
  have : Polynomial.Chebyshev.S ℝ ((n + 2 : ℕ) : ℤ) = Polynomial.X * Polynomial.Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.S ℝ (n : ℤ) := by
    push_cast; exact Polynomial.Chebyshev.S_add_two ℝ n
  rw [this, map_sub, map_mul, Polynomial.aeval_X]
theorem Ug_comm (n : ℕ) : Ug M n * FANPERRON.Gam M = FANPERRON.Gam M * Ug M n := by
  unfold Ug
  have h : ∀ p : Polynomial ℝ, Polynomial.aeval (FANPERRON.Gam M) p * FANPERRON.Gam M = Polynomial.aeval (FANPERRON.Gam M) (p * Polynomial.X) := fun p => by rw [map_mul, Polynomial.aeval_X]
  rw [h, mul_comm, map_mul, Polynomial.aeval_X]

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

theorem Gm_same {i j : B} (h : bit χ i = bit χ j) : FANPERRON.Gam M i j = 0 := by
  rw [Gam_app]
  split_ifs with hij
  · rfl
  · have : M i j = 2 := by
      by_contra hn
      have := VIII93U.bit_adj (χ := χ) hij hn
      have := bit_le χ i
      omega
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, this]; simp

include hω in
/-- the sum of two vectors of one node at the times `s`, `s + 2` -/
theorem lv_sum {s : ℕ} {i : B} (hi : bit χ i = s % 2) : lv cs χ ω (s, i) + lv cs χ ω (s + 2, i) = ∑ j, FANPERRON.Gam M i j • lv cs χ ω (s + 1, j) := by
  conv_lhs => rw [frame (cs := cs) (χ := χ) hω (s + 1) (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i))]
  exact Finset.sum_congr rfl fun j _ => by rw [up_eq (cs := cs) hω hi]; rfl

include hω in
/-- the entries of `U_n(Γ)` are products of roots and vectors of places -/
theorem Ug_place (n : ℕ) : ∀ (T : ℕ) (i l : B), bit χ i = T % 2 → Ug M n l i = if bit χ l = (T + n) % 2 then ⟪rt cs χ (T + n, l), lv cs χ ω (T, i)⟫ else 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro T i l hi
    rw [Ug_zero, Matrix.one_apply, add_zero]
    split_ifs with h1 h2 h2
    · rw [h1, pr_same cs χ hω, if_pos rfl]
    · exact absurd (h1 ▸ hi) h2
    · rw [pr_same cs χ hω, if_neg h1]
    · rfl
  | one =>
    intro T i l hi
    rw [Ug_one]
    split_ifs with h
    · have h1 := up_eq (cs := cs) hω (j := l) hi
      have h2 : ⟪rt cs χ (T + 1, l), lv cs χ ω (T + 2, i)⟫ = 0 := by
        have : lv cs χ ω (T + 2, i) = lv cs χ ω (T + 1, i) := by
          unfold lv; rw [show T + 2 = (T + 1) + 1 from rfl, xw_succ, cl_ne cs χ hω (show bit χ i ≠ (T + 1) % 2 by omega)]
        rw [this, pr_same cs χ hω, if_neg]
        rintro rfl; omega
      rw [map_add, h2, add_zero] at h1
      rw [h1]; rw [Gam_app]
      by_cases e : l = i
      · rw [if_pos e, if_pos e.symm]
      · rw [if_neg e, if_neg (Ne.symm e), F16.Glue.geometricForm_comm]
    · exact Gm_same (χ := χ) (by have := bit_le χ l; have := bit_le χ i; omega)
  | more n ih1 ih2 =>
    intro T i l hi
    rw [Ug_rec, Matrix.sub_apply, Matrix.mul_apply, ih1 T i l hi]
    have e1 : ∀ j, FANPERRON.Gam M l j * Ug M (n + 1) j i = FANPERRON.Gam M l j * (if bit χ l = (T + n) % 2 then ⟪rt cs χ (T + (n + 1), j), lv cs χ ω (T, i)⟫ else 0) := fun j => by
      rw [ih2 T i j hi]
      by_cases hj : bit χ l = bit χ j
      · rw [Gm_same hj, zero_mul, zero_mul]
      · have hl := bit_le χ l
        have hj' := bit_le χ j
        congr 1
        by_cases h : bit χ l = (T + n) % 2
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    rw [Finset.sum_congr rfl fun j _ => e1 j]
    have hm : (T + (n + 2)) % 2 = (T + n) % 2 := by omega
    rw [hm]
    by_cases h : bit χ l = (T + n) % 2
    · simp only [if_pos h]
      have e2 : ∀ j, FANPERRON.Gam M l j * ⟪rt cs χ (T + (n + 1), j), lv cs χ ω (T, i)⟫ = -(FANPERRON.Gam M l j * ⟪rt cs χ (T, i), lv cs χ ω (T + n + 2 + 1, j)⟫) := fun j => by
        by_cases hj : bit χ l = bit χ j
        · rw [Gm_same hj]; simp
        · have hl := bit_le χ l
          have hj' := bit_le χ j
          rw [antisym cs χ hω (p := T + (n + 1)) (q := T) (by omega) hi]
          rw [show T + (n + 1) + 2 = T + n + 2 + 1 by ring]; ring
      rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_neg_distrib]
      have e3 := congrArg (fun v => ⟪rt cs χ (T, i), v⟫) (lv_sum (cs := cs) (χ := χ) hω (s := T + n + 2) (i := l) (by omega))
      simp only [map_add, map_sum, map_smul, smul_eq_mul] at e3
      rw [← e3, antisym cs χ hω (p := T + n) (q := T) h hi, antisym cs χ hω (p := T + (n + 2)) (q := T) (by omega) hi]
      rw [show T + (n + 2) + 2 = T + n + 2 + 2 by ring]; ring
    · simp only [if_neg h]; simp

include hω hM in
theorem Ug_nonneg (χ : Bicolouring cs) {n : ℕ} (hn : n + 1 ≤ χ.order) (l i : B) : 0 ≤ Ug M n l i := by
  rw [Ug_place (cs := cs) (χ := χ) hω n (bit χ i) i l (by have := bit_le χ i; omega)]
  split_ifs with h
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, add_zero, pr_same cs χ hω]; split_ifs <;> norm_num
    · exact sgn cs χ hω hM (x := (bit χ i + n, l)) (y := (bit χ i, i)) h (by have := bit_le χ i; show bit χ i = bit χ i % 2; omega) (by show bit χ i < bit χ i + n; omega)
        (by show bit χ i + n + 1 ≤ bit χ i + χ.order; omega)
  · exact le_rfl

/-- `V_n(Γ) h` -/
noncomputable def Vh (M : CoxeterMatrix B) (h : B → ℝ) : ℕ → B → ℝ
  | 0 => h
  | n + 1 => Ug M (n + 1) *ᵥ h - Ug M n *ᵥ h

/-- `V_n(2 cos θ)` -/
noncomputable def vs (θ : ℝ) (n : ℕ) : ℝ := (Real.sin ((n + 1 : ℝ) * θ) - Real.sin (n * θ)) / Real.sin θ

theorem Ug_vec (h : B → ℝ) (n : ℕ) : Ug M (n + 2) *ᵥ h = FANPERRON.Gam M *ᵥ (Ug M (n + 1) *ᵥ h) - Ug M n *ᵥ h := by
  rw [Ug_rec, Matrix.sub_mulVec, Matrix.mulVec_mulVec]

theorem Vh_rec (h : B → ℝ) (n : ℕ) : Vh M h (n + 2) = FANPERRON.Gam M *ᵥ Vh M h (n + 1) - Vh M h n := by
  cases n with
  | zero =>
    show Ug M 2 *ᵥ h - Ug M 1 *ᵥ h = FANPERRON.Gam M *ᵥ (Ug M 1 *ᵥ h - Ug M 0 *ᵥ h) - h
    rw [Ug_vec, Matrix.mulVec_sub, Ug_zero, Matrix.one_mulVec, Ug_one]; abel
  | succ n =>
    show Ug M (n + 1 + 2) *ᵥ h - Ug M (n + 2) *ᵥ h = FANPERRON.Gam M *ᵥ (Ug M (n + 2) *ᵥ h - Ug M (n + 1) *ᵥ h) - (Ug M (n + 1) *ᵥ h - Ug M n *ᵥ h)
    rw [Matrix.mulVec_sub, Ug_vec h (n + 1), Ug_vec h n]; abel

theorem kap (h : B → ℝ) (n : ℕ) : Ug M n *ᵥ ((2 : ℝ) • h - FANPERRON.Gam M *ᵥ h) = Vh M h n - Vh M h (n + 1) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Ug_comm, ← Matrix.mulVec_mulVec, two_smul]
  cases n with
  | zero => show _ = h - (Ug M 1 *ᵥ h - Ug M 0 *ᵥ h); rw [Ug_zero, Matrix.one_mulVec, Ug_one]; abel
  | succ n => show _ = (Ug M (n + 1) *ᵥ h - Ug M n *ᵥ h) - (Ug M (n + 2) *ᵥ h - Ug M (n + 1) *ᵥ h); rw [Ug_vec h n]; abel

theorem Sg_kap (h : B → ℝ) (p : ℕ) : Sg M p *ᵥ ((2 : ℝ) • h - FANPERRON.Gam M *ᵥ h) = h - Vh M h p := by
  unfold Sg
  rw [Matrix.sum_mulVec, Finset.sum_congr rfl fun n _ => kap h n, Finset.sum_range_sub']; rfl

theorem vs_rec {θ : ℝ} (n : ℕ) : vs θ (n + 2) = 2 * Real.cos θ * vs θ (n + 1) - vs θ n := by
  have e : ∀ x : ℝ, Real.sin ((x + 2) * θ) = 2 * Real.cos θ * Real.sin ((x + 1) * θ) - Real.sin (x * θ) := fun x => by
    have h1 := Real.sin_add ((x + 1) * θ) θ
    have h2 := Real.sin_sub ((x + 1) * θ) θ
    rw [show (x + 1) * θ + θ = (x + 2) * θ by ring] at h1
    rw [show (x + 1) * θ - θ = x * θ by ring] at h2
    rw [h1, h2]; ring
  unfold vs
  push_cast
  rw [show ((n : ℝ) + 2 + 1) * θ = ((n + 1 : ℝ) + 2) * θ by ring, e (n + 1), e n]
  ring

/-- the difference of the two values of `V_n` -/
theorem Vh_diff {θ : ℝ} (hθ : Real.sin θ ≠ 0) (h : B → ℝ) (n : ℕ) : vs θ n • h - Vh M h n = ∑ a ∈ Finset.range n, vs θ a • (Ug M (n - 1 - a) *ᵥ ((2 * Real.cos θ) • h - FANPERRON.Gam M *ᵥ h)) := by
  have v0 : vs θ 0 = 1 := by unfold vs; push_cast; rw [zero_add, one_mul, zero_mul, Real.sin_zero, sub_zero, div_self hθ]
  have v1 : vs θ 1 = 2 * Real.cos θ - 1 := by
    unfold vs; push_cast; rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, Real.sin_two_mul, one_mul]; field_simp
  induction n using Nat.twoStepInduction with
  | zero => rw [v0]; simp [Vh]
  | one =>
    rw [Finset.sum_range_one, v0, v1]
    show _ - (Ug M 1 *ᵥ h - Ug M 0 *ᵥ h) = _
    simp only [Nat.sub_self, Nat.sub_zero, Ug_zero, Ug_one, Matrix.one_mulVec, one_smul, sub_smul]
    abel
  | more n ih1 ih2 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [Finset.sum_range_succ] at ih2
    have e : ∀ a ∈ Finset.range n, vs θ a • (Ug M (n + 2 - 1 - a) *ᵥ ((2 * Real.cos θ) • h - FANPERRON.Gam M *ᵥ h)) =
        FANPERRON.Gam M *ᵥ (vs θ a • (Ug M (n + 1 - 1 - a) *ᵥ ((2 * Real.cos θ) • h - FANPERRON.Gam M *ᵥ h))) - vs θ a • (Ug M (n - 1 - a) *ᵥ ((2 * Real.cos θ) • h - FANPERRON.Gam M *ᵥ h)) := fun a ha => by
      have := Finset.mem_range.1 ha
      rw [show n + 2 - 1 - a = (n - 1 - a) + 2 by omega, show n + 1 - 1 - a = (n - 1 - a) + 1 by omega, Ug_vec, smul_sub, Matrix.mulVec_smul]
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Matrix.mulVec_sum, ← ih1, vs_rec, Vh_rec]
    have h1 : n + 2 - 1 - n = 1 := by omega
    have h2 : n + 2 - 1 - (n + 1) = 0 := by omega
    have h3 : n + 1 - 1 - n = 0 := by omega
    rw [h3, Ug_zero, Matrix.one_mulVec] at ih2
    rw [h1, h2, Ug_zero, Ug_one, Matrix.one_mulVec, ← sub_eq_iff_eq_add.2 ih2]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul]
    module

include hω hM in
theorem V_lt {h : B → ℝ} (hE : CondE χ h) {p : ℕ} (hp : 2 * p ≤ χ.order + 2) (h1 : 1 ≤ p) (i : B) : Vh M h p i < vs (ang χ) p * h i := by
  have h2 := ord_two hω hM (cs := cs) (χ := χ)
  have ha := ang_pos χ
  have hL := ang_mul χ
  have s0 : 0 < Real.sin (ang χ) := Real.sin_pos_of_pos_of_lt_pi ha (by nlinarith [show (2 : ℝ) ≤ χ.order by exact_mod_cast h2])
  have vp : ∀ a, a < p → 0 < vs (ang χ) a := fun a ha' => by
    refine div_pos (sub_pos.2 (Real.strictMonoOn_sin ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_)) s0
    · have : 0 ≤ (a : ℝ) * ang χ := by positivity
      linarith [Real.pi_pos]
    · have : (2 : ℝ) * a ≤ χ.order + 2 := by exact_mod_cast (by omega : 2 * a ≤ χ.order + 2)
      nlinarith
    · have : 0 ≤ ((a : ℝ) + 1) * ang χ := by positivity
      linarith [Real.pi_pos]
    · have : (2 : ℝ) * (a + 1) ≤ χ.order + 2 := by exact_mod_cast (by omega : 2 * (a + 1) ≤ χ.order + 2)
      nlinarith
    · nlinarith
  have hd := congrFun (Vh_diff (M := M) s0.ne' h p) i
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hd
  have : 0 < ∑ a ∈ Finset.range p, (vs (ang χ) a • (Ug M (p - 1 - a) *ᵥ ((2 * Real.cos (ang χ)) • h - FANPERRON.Gam M *ᵥ h))) i := by
    have ep : ∀ j, 0 < ((2 * Real.cos (ang χ)) • h - FANPERRON.Gam M *ᵥ h) j := fun j => sub_pos.2 (hE j)
    refine Finset.sum_pos' (fun a ha' => ?_) ⟨p - 1, Finset.mem_range.2 (by omega), ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul]
      refine mul_nonneg (vp a (Finset.mem_range.1 ha')).le (Finset.sum_nonneg fun j _ => mul_nonneg (Ug_nonneg hω hM χ ?_ i j) (ep j).le)
      have := Finset.mem_range.1 ha'; omega
    · rw [Nat.sub_self, Ug_zero, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (vp _ (by omega)) (ep i)
  linarith
end PartG
end FANTIGHT

/-! ### part H -/
namespace FANTIGHT
section PartH
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω hM in
theorem sin_ang : 0 < Real.sin (ang χ) := by
  have h2 := ord_two hω hM (cs := cs) (χ := χ)
  have hL := ang_mul χ
  exact Real.sin_pos_of_pos_of_lt_pi (ang_pos χ) (by nlinarith [ang_pos χ, show (2 : ℝ) ≤ χ.order by exact_mod_cast h2])

theorem sin_nn {p : ℕ} (hp : p ≤ χ.order + 2) : 0 ≤ Real.sin (p * ang χ) := by
  have hL := ang_mul χ
  refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg p) (ang_pos χ).le) ?_
  rw [← hL]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (ang_pos χ).le

include hω hM in
theorem clock_left (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) {a : ℤ} {y : B →₀ ℝ} {H : ℝ} (h1 : L (zL χ a y) = H) (h2 : L (zL χ (a - 1) y) ≤ H) {p : ℕ} (hp : p ≤ χ.order + 2) :
    vs (ang χ) p * H ≤ L (zL χ (a + p) y) := by
  have s0 := sin_ang (χ := χ) hω hM
  have e : Real.sin (ang χ) • zL χ (a + p) y = Real.sin ((p + 1 : ℝ) * ang χ) • zL χ a y - Real.sin (p * ang χ) • zL χ (a - 1) y := by
    rw [zL_apply, zL_apply, zL_apply]
    push_cast
    rw [show ((a : ℝ) + p) * ang χ = a * ang χ + p * ang χ by ring, show ((p : ℝ) + 1) * ang χ = p * ang χ + ang χ by ring, show ((a : ℝ) - 1) * ang χ = a * ang χ - ang χ by ring,
      Real.cos_add, Real.sin_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
    ext <;> simp <;> ring
  have e' := congrArg L e
  rw [map_smul, map_sub, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul, smul_eq_mul] at e'
  have h3 := mul_le_mul_of_nonneg_left h2 (sin_nn (χ := χ) hp)
  unfold vs
  rw [div_mul_eq_mul_div, div_le_iff₀ s0]
  linarith

include hω hM in
theorem clock_right (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) {a : ℤ} {y : B →₀ ℝ} {H : ℝ} (h1 : L (zL χ a y) = H) (h2 : L (zL χ (a + 1) y) ≤ H) {p : ℕ} (hp : p ≤ χ.order + 2) :
    vs (ang χ) p * H ≤ L (zL χ (a - p) y) := by
  have s0 := sin_ang (χ := χ) hω hM
  have e : Real.sin (ang χ) • zL χ (a - p) y = Real.sin ((p + 1 : ℝ) * ang χ) • zL χ a y - Real.sin (p * ang χ) • zL χ (a + 1) y := by
    rw [zL_apply, zL_apply, zL_apply]
    push_cast
    rw [show ((a : ℝ) - p) * ang χ = a * ang χ - p * ang χ by ring, show ((p : ℝ) + 1) * ang χ = p * ang χ + ang χ by ring, show ((a : ℝ) + 1) * ang χ = a * ang χ + ang χ by ring,
      Real.cos_sub, Real.sin_sub, Real.sin_add, Real.cos_add, Real.sin_add]
    ext <;> simp <;> ring
  have e' := congrArg L e
  rw [map_smul, map_sub, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul, smul_eq_mul] at e'
  have h3 := mul_le_mul_of_nonneg_left h2 (sin_nn (χ := χ) hp)
  unfold vs
  rw [div_mul_eq_mul_div, div_le_iff₀ s0]
  linarith

theorem expd (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ) : v = ∑ l, ⟪simpleRoot l, v⟫ • ω l := FANREAL.expand cs hω v

/-- `κ = 2h - Γh` -/
noncomputable def kp (M : CoxeterMatrix B) (h : B → ℝ) : B → ℝ := (2 : ℝ) • h - FANPERRON.Gam M *ᵥ h

include hω in
/-- the bound at a sum of two vectors with the excess `m` -/
theorem excess_le {h : B → ℝ} {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : HBound cs χ ω h L) {v : B →₀ ℝ} {i j : B} {m : B → ℝ} (hm : IsExcess cs ω v i j m) (n : ℤ) :
    L (zL χ n v) ≤ h i + h j - ∑ l, m l * kp M h l := by
  obtain ⟨w, hw, e⟩ := hm
  have h1 : v = ∑ l, ⟪simpleRoot l, ϱ w v⟫ • ϱ w⁻¹ (ω l) := by
    conv_lhs => rw [← F16.Glue.geometricRepresentation_inv_apply_apply cs w v, expd cs hω (ϱ w v), map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul]
  have h2 : L (zL χ n v) ≤ ∑ l, ⟪simpleRoot l, ϱ w v⟫ * h l := by
    conv_lhs => rw [h1]
    rw [map_sum, map_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hL n w⁻¹ l) (hw l)
  refine h2.trans (le_of_eq ?_)
  have h3 : ϱ w v = ω i + ω j - ∑ l, m l • ((2 : ℝ) • (simpleRoot l : B →₀ ℝ)) := by rw [← e]; abel
  have h4 : ∀ l, ⟪simpleRoot l, ϱ w v⟫ * h l = (if l = i then h l else 0) + (if l = j then h l else 0) - ∑ r, m r * ((2 * ⟪simpleRoot r, simpleRoot l⟫) * h l) := fun l => by
    rw [h3, map_sub, map_add, hω i l, hω j l, map_sum, sub_mul, add_mul, Finset.sum_mul]
    congr 1
    · split_ifs <;> simp
    · exact Finset.sum_congr rfl fun r _ => by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, F16.Glue.geometricForm_comm (simpleRoot l)]; ring
  rw [Finset.sum_congr rfl fun l _ => h4 l, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  show _ = 2 * h r - ∑ l, FANPERRON.Gam M r l * h l
  have h5 : ∀ l, 2 * ⟪simpleRoot r, simpleRoot l⟫ * h l = (if r = l then 2 * h l else 0) - FANPERRON.Gam M r l * h l := fun l => by
    rw [Gam_app]
    by_cases hrl : r = l
    · rw [if_pos hrl, if_pos hrl, hrl, F16.Glue.geometricForm_simpleRoot_self]; ring
    · rw [if_neg hrl, if_neg hrl]; ring
  rw [Finset.sum_congr rfl fun l _ => h5 l, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

include hω hM in
theorem kp_pos {h : B → ℝ} (hh : ∀ i, 0 < h i) (hE : CondE χ h) (l : B) : 0 < kp M h l := by
  have h1 := hE l
  have h2 := mul_le_mul_of_nonneg_right (Real.cos_le_one (ang χ)) (hh l).le
  show 0 < 2 * h l - (FANPERRON.Gam M *ᵥ h) l
  linarith

include hω hM in
/-- Theorem 4: far pairs are not both tight -/
theorem far {h : B → ℝ} (hh : ∀ i, 0 < h i) (hE : CondE χ h) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : HBound cs χ ω h L) {i j : B} {g g' : W} {p q : ℕ}
    (hp : 2 * p ≤ χ.order + 2) (hq : 2 * q ≤ χ.order + 2) {m : B → ℝ} (hm : IsExcess cs ω (ϱ g (ω i) + ϱ g' (ω j)) i j m) (hm0 : m ≠ 0)
    (hm1 : ∀ l, Sg M p i l + Sg M q j l ≤ m l) (a : ℤ) (t1 : L (zL χ a (ϱ g (ω i))) = h i) (t2 : L (zL χ (a + p + q) (ϱ g' (ω j))) = h j) : False := by
  have A := clock_left hω hM L t1 (hL _ g i) (p := p) (by omega)
  have B' := clock_right hω hM L t2 (hL _ g' j) (p := q) (by omega)
  rw [show a + (p : ℤ) + q - q = a + p by ring] at B'
  have C := excess_le hω hL hm (a + p)
  rw [map_add, map_add] at C
  have kpos := kp_pos hω hM hh hE
  have D1 : ∑ l, (Sg M p i l + Sg M q j l) * kp M h l = (h i - Vh M h p i) + (h j - Vh M h q j) := by
    simp only [add_mul, Finset.sum_add_distrib]
    have e1 := congrFun (Sg_kap (M := M) h p) i
    have e2 := congrFun (Sg_kap (M := M) h q) j
    exact congrArg₂ (· + ·) e1 e2
  have D2 : ∑ l, (Sg M p i l + Sg M q j l) * kp M h l ≤ ∑ l, m l * kp M h l := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hm1 l) (kpos l).le
  have v0 : vs (ang χ) 0 = 1 := by unfold vs; push_cast; rw [zero_add, one_mul, zero_mul, Real.sin_zero, sub_zero, div_self (sin_ang (χ := χ) hω hM).ne']
  have le : ∀ (r : ℕ) (l : B), 2 * r ≤ χ.order + 2 → Vh M h r l ≤ vs (ang χ) r * h l := fun r l hr => by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, v0, one_mul]; exact le_rfl
    · exact (V_lt hω hM hE hr h0 l).le
  have le1 := le p i hp
  have le2 := le q j hq
  rcases Nat.eq_zero_or_pos p with p0 | p0
  · rcases Nat.eq_zero_or_pos q with q0 | q0
    · subst p0 q0
      have m0 : ∀ l, 0 ≤ m l := fun l => by have := hm1 l; simpa [Sg] using this
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hm0
      have : 0 < ∑ l, m l * kp M h l := Finset.sum_pos' (fun l _ => mul_nonneg (m0 l) (kpos l).le) ⟨l, Finset.mem_univ l, mul_pos (lt_of_le_of_ne (m0 l) (Ne.symm hl)) (kpos l)⟩
      rw [v0, one_mul] at A B'
      linarith
    · have := V_lt hω hM hE hq q0 j; linarith
  · have := V_lt hω hM hE hp p0 i; linarith

theorem Gm_ge {i j : B} (h : FANPERRON.Gam M i j ≠ 0) (hf : M i j ≠ 0) : 1 ≤ FANPERRON.Gam M i j := by
  rw [Gam_app] at h ⊢
  by_cases hij : i = j
  · rw [if_pos hij] at h; exact absurd rfl h
  rw [if_neg hij, F16.Glue.geometricForm_simpleRoot_simpleRoot] at h ⊢
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  have h2 : M i j ≠ 2 := fun e => h (by rw [e]; simp)
  have h3 : (3 : ℝ) ≤ M i j := by exact_mod_cast (by omega : 3 ≤ M i j)
  have h4 : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / M i j) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3)
  rw [Real.cos_pi_div_three] at h4
  linarith

/-- Lemma 8 (a): a coefficient of a positive root is `0` or at least `1` -/
theorem root_coef {β : B →₀ ℝ} (hβ : β ∈ F9.roots cs) (hn : ∀ l, 0 ≤ β l) (l : B) : β l = 0 ∨ 1 ≤ β l := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set (B →₀ ℝ), ∀ γ, γ ∈ Bad ↔ γ ∈ F9.roots cs ∧ (∀ l, 0 ≤ γ l) ∧ ∃ l, γ l ≠ 0 ∧ γ l < 1 := ⟨{γ | γ ∈ F9.roots cs ∧ (∀ l, 0 ≤ γ l) ∧ ∃ l, γ l ≠ 0 ∧ γ l < 1}, fun _ => Iff.rfl⟩
  have hfin : Bad.Finite := by
    refine (Set.finite_range fun p : W × B => ϱ p.1 (simpleRoot p.2)).subset ?_
    intro γ hγ
    obtain ⟨⟨w, i, e⟩, -⟩ := (hBad γ).1 hγ
    exact ⟨(w, i), e⟩
  obtain ⟨γ, hγ, hmin⟩ := Set.exists_min_image Bad (fun β => ∑ l, β l) hfin ⟨β, (hBad β).2 ⟨hβ, hn, l, hc⟩⟩
  obtain ⟨⟨w, i, hw⟩, g1, r, g2, g3⟩ := (hBad γ).1 hγ
  have hself : ⟪γ, γ⟫ = 1 := by
    rw [← hw]; exact (F16.Glue.geometricForm_geometricRepresentation cs w _ _).trans (F16.Glue.geometricForm_simpleRoot_self i)
  have hexp : γ = ∑ l, γ l • (simpleRoot l : B →₀ ℝ) := by
    conv_lhs => rw [← Finsupp.univ_sum_single γ]
    exact Finset.sum_congr rfl fun l _ => by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hs : ∑ l, γ l * ⟪γ, simpleRoot l⟫ = 1 := by
    rw [← hself]; conv_rhs => rw [hexp, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, ← hexp]
  obtain ⟨t, ht⟩ : ∃ t, 0 < ⟪γ, simpleRoot t⟫ := by
    by_contra hcc
    push Not at hcc
    have : ∑ l, γ l * ⟪γ, simpleRoot l⟫ ≤ 0 := Finset.sum_nonpos fun l _ => mul_nonpos_of_nonneg_of_nonpos (g1 l) (hcc l)
    linarith
  obtain ⟨δ, hδ0⟩ : ∃ δ, δ = ϱ (cs.simple t) γ := ⟨_, rfl⟩
  have hδ : δ = γ - (2 * ⟪γ, simpleRoot t⟫) • simpleRoot t := by
    rw [hδ0, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_comm]
  have hδl : ∀ l, δ l = γ l - if l = t then 2 * ⟪γ, simpleRoot t⟫ else 0 := fun l => by
    rw [hδ]; unfold simpleRoot
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : l = t
    · rw [if_pos h, if_pos h.symm, mul_one]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  have hδr : δ ∈ F9.roots cs := ⟨cs.simple t * w, i, by
    show ϱ (cs.simple t * w) (simpleRoot i) = δ
    rw [hδ0, F16.Glue.geometricRepresentation_mul_apply]; exact congrArg _ hw⟩
  by_cases hone : ∀ l, l ≠ t → γ l = 0
  · -- a multiple of a simple root
    have h1 : γ = γ t • (simpleRoot t : B →₀ ℝ) := by
      conv_lhs => rw [hexp]
      rw [Finset.sum_eq_single t]
      · intro b _ hb; rw [hone b hb, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : γ t * γ t = 1 := by
      have := hself
      rw [h1, map_smul, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul, smul_eq_mul, mul_one] at this
      exact this
    have h3 : r = t := by by_contra h; exact g2 (hone r h)
    rw [h3] at g3
    nlinarith [g1 t]
  · push Not at hone
    obtain ⟨c, hc1, hc2⟩ := hone
    have dpos : ∀ l, 0 ≤ δ l := by
      rcases (F9.Glue.root_nonneg_or_nonpos cs δ hδr).1 with h | h
      · exact h
      · have h1 := h c
        rw [hδl c, if_neg hc1, sub_zero] at h1
        exact absurd (le_antisymm h1 (g1 c)) hc2
    have dsum : ∑ l, δ l < ∑ l, γ l := by
      rw [Finset.sum_congr rfl fun l _ => hδl l, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]; linarith
    have dgood : ∀ l, δ l = 0 ∨ 1 ≤ δ l := fun l => by
      by_contra hcc
      push Not at hcc
      exact absurd (hmin δ ((hBad δ).2 ⟨hδr, dpos, l, hcc⟩)) (not_le.2 dsum)
    by_cases hr : r = t
    · subst hr
      have h1 := hδl r
      rw [if_pos rfl] at h1
      rcases dgood r with h0 | h0
      · -- the coefficient is a sum of products
        have h2 : γ r = ∑ l, δ l * FANPERRON.Gam M l r := by
          have h3 : ⟪δ, simpleRoot r⟫ = -⟪γ, simpleRoot r⟫ := by
            rw [hδ, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul]; ring
          have h4 : ⟪δ, simpleRoot r⟫ = ∑ l, δ l * ⟪simpleRoot l, simpleRoot r⟫ := by
            conv_lhs => rw [← Finsupp.univ_sum_single δ, map_sum, LinearMap.sum_apply]
            exact Finset.sum_congr rfl fun l _ => by
              rw [show Finsupp.single l (δ l) = δ l • (simpleRoot l : B →₀ ℝ) by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply, smul_eq_mul]
          have h5 : ∑ l, δ l * FANPERRON.Gam M l r = -(2 * ∑ l, δ l * ⟪simpleRoot l, simpleRoot r⟫) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Gam_app]
            split_ifs with h
            · rw [h, h0]; ring
            · ring
          rw [h5, ← h4, h3]; linarith
        have nn : ∀ l ∈ Finset.univ, 0 ≤ δ l * FANPERRON.Gam M l r := fun l _ => by
          by_cases h : FANPERRON.Gam M l r = 0
          · rw [h, mul_zero]
          · exact mul_nonneg (dpos l) (zero_le_one.trans (Gm_ge h (F16.Glue.coxeterMatrix_ne_zero cs l r)))
        have h3 : ∃ l ∈ Finset.univ, δ l * FANPERRON.Gam M l r ≠ 0 := by
          by_contra hcc
          push Not at hcc
          exact g2 (h2.trans (Finset.sum_eq_zero hcc))
        obtain ⟨l, hl, hl'⟩ := h3
        have h4 := Finset.single_le_sum nn hl
        have h5 : 1 ≤ δ l := (dgood l).resolve_left fun h => hl' (by rw [h, zero_mul])
        have h6 : 1 ≤ FANPERRON.Gam M l r := Gm_ge (fun h => hl' (by rw [h, mul_zero])) (F16.Glue.coxeterMatrix_ne_zero cs l r)
        rw [← h2] at h4
        nlinarith
      · linarith
    · have h1 := hδl r
      rw [if_neg hr, sub_zero] at h1
      rcases dgood r with h | h
      · exact g2 (h1 ▸ h)
      · rw [h1] at h; linarith
end PartH
end FANTIGHT

/-! ### part I -/
namespace FANTIGHT
section PartI
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω in
/-- Lemma 8 (b) with the last case of (c) -/
theorem orbit_excess (i : B) : ∀ (n : ℕ) (u : W), cs.length u = n → ∃ a : B → ℝ, ω i - ϱ u (ω i) = ∑ l, a l • ((2 : ℝ) • (simpleRoot l : B →₀ ℝ)) ∧ (∀ l, a l = 0 ∨ 1 ≤ a l) ∧
    (ϱ u (ω i) = ω i ∨ (1 ≤ a i ∧ (2 ≤ a i ∨ ∃ v : W, ϱ v (ω i) = ω i ∧ ϱ u (ω i) = ϱ v (ϱ (cs.simple i) (ω i))))) := by
  classical
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [cs.length_eq_zero_iff.1 hu, F16.Glue.geometricRepresentation_one_apply]
    exact ⟨0, by simp, fun l => Or.inl rfl, Or.inl rfl⟩
  | succ n ih =>
    intro u hu
    have hu1 : u ≠ 1 := fun h => by rw [h, cs.length_one] at hu; omega
    obtain ⟨l, hl⟩ := cs.exists_leftDescent_of_ne_one hu1
    have hl' := (cs.isLeftDescent_iff).1 hl
    set u' := cs.simple l * u with hu'
    have hlen : cs.length u' = n := by omega
    have hu2 : u = cs.simple l * u' := by rw [hu', ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    obtain ⟨a, a1, a2, a3⟩ := ih u' hlen
    obtain ⟨t, ht⟩ : ∃ t, t = ⟪simpleRoot l, ϱ u' (ω i)⟫ := ⟨_, rfl⟩
    have ht' : t = (ϱ u'⁻¹ (simpleRoot l)) i := by
      rw [ht, ← coeff_weight hω, ← F16.Glue.geometricForm_geometricRepresentation cs u' (ϱ u'⁻¹ (simpleRoot l)), ← F16.Glue.geometricRepresentation_mul_apply cs u' u'⁻¹, mul_inv_cancel,
        F16.Glue.geometricRepresentation_one_apply]
    have hnn : ∀ r, 0 ≤ (ϱ u'⁻¹ (simpleRoot l)) r := F16.Glue.nonneg_of_length_lt cs u'⁻¹ l (by
      have : u'⁻¹ * cs.simple l = u⁻¹ := by rw [hu2, _root_.mul_inv_rev (cs.simple l) u', cs.inv_simple]
      rw [this, cs.length_inv, cs.length_inv]; omega)
    have t01 : t = 0 ∨ 1 ≤ t := by
      rw [ht']; exact root_coef (cs := cs) ⟨u'⁻¹, l, rfl⟩ hnn i
    have t0 : 0 ≤ t := by rcases t01 with h | h <;> linarith
    have a0 : ∀ r, 0 ≤ a r := fun r => by rcases a2 r with h | h <;> linarith
    have e : ϱ u (ω i) = ϱ u' (ω i) - t • ((2 : ℝ) • (simpleRoot l : B →₀ ℝ)) := by
      rw [hu2, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, ← ht, smul_smul, mul_comm]
    refine ⟨fun r => a r + if r = l then t else 0, ?_, fun r => ?_, ?_⟩
    · rw [e]
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← a1]; abel
    · show a r + (if r = l then t else 0) = 0 ∨ 1 ≤ a r + if r = l then t else 0
      split_ifs with h
      · rcases a2 r with h1 | h1 <;> rcases t01 with h2 | h2
        · left; rw [h1, h2, add_zero]
        · right; linarith
        · right; linarith
        · right; linarith
      · rw [add_zero]; exact a2 r
    · show _ ∨ 1 ≤ a i + (if i = l then t else 0) ∧ (2 ≤ a i + (if i = l then t else 0) ∨ _)
      by_cases hil : i = l
      · subst hil
        rw [if_pos rfl]
        rcases a3 with h1 | ⟨h1, h2⟩
        · -- the first letter `i`
          have h3 : t = 1 := by rw [ht, h1, hω i i, if_pos rfl]
          right
          exact ⟨by rw [h3]; linarith [a0 i], Or.inr ⟨1, F16.Glue.geometricRepresentation_one_apply cs _, by
            rw [F16.Glue.geometricRepresentation_one_apply, hu2, F16.Glue.geometricRepresentation_mul_apply, h1]⟩⟩
        · right
          rcases t01 with h3 | h3
          · rw [h3, add_zero]
            rw [h3, zero_smul, sub_zero] at e
            rw [e]; exact ⟨h1, h2⟩
          · exact ⟨by linarith, Or.inl (by linarith)⟩
      · rw [if_neg hil, add_zero]
        have hs : ϱ (cs.simple l) (ω i) = ω i := by
          rw [F16.Glue.geometricRepresentation_simple_apply, hω i l, if_neg (Ne.symm hil), mul_zero, zero_smul, sub_zero]
        rcases a3 with h1 | ⟨h1, h2 | ⟨v, h3, h4⟩⟩
        · left; rw [hu2, F16.Glue.geometricRepresentation_mul_apply, h1, hs]
        · right; exact ⟨h1, Or.inl h2⟩
        · right
          exact ⟨h1, Or.inr ⟨cs.simple l * v, by rw [F16.Glue.geometricRepresentation_mul_apply, h3, hs], by
            rw [hu2, F16.Glue.geometricRepresentation_mul_apply, h4, F16.Glue.geometricRepresentation_mul_apply]⟩⟩

include hω in
theorem dom_eq {u : W} {j : B} (h : ϱ u (ω j) ∈ F9.closedChamber M) : ϱ u (ω j) = ω j :=
  F9.Glue.eq_of_mem_closedChamber cs (w := u) (x := ω j) (fun l => by show 0 ≤ ⟪simpleRoot l, ω j⟫; rw [hω j l]; split_ifs <;> norm_num) h

theorem form_np (cs : CoxeterSystem M W) {i j : B} (h : i ≠ j) : ⟪simpleRoot i, simpleRoot j⟫ ≤ 0 := by
  by_cases h0 : FANPERRON.Gam M i j = 0
  · rw [Gam_app] at h0; rw [if_neg h] at h0; linarith
  · have h1 := Gm_ge h0 (F16.Glue.coxeterMatrix_ne_zero cs i j)
    rw [Gam_app] at h1; rw [if_neg h] at h1; linarith

/-- a dominant sum with one summand a weight and no coefficient at its node: the other summand is dominant -/
theorem dom_other (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {i j : B} {z : B →₀ ℝ} {b : B → ℝ} (hb : ω j - z = ∑ l, b l • ((2 : ℝ) • (simpleRoot l : B →₀ ℝ))) (b0 : ∀ l, 0 ≤ b l) (bi : b i = 0)
    (hd : ω i + z ∈ F9.closedChamber M) : z ∈ F9.closedChamber M := by
  intro l
  show 0 ≤ ⟪simpleRoot l, z⟫
  by_cases hl : l = i
  · subst hl
    have h1 : z = ω j - ∑ r, b r • ((2 : ℝ) • (simpleRoot r : B →₀ ℝ)) := by rw [← hb]; abel
    rw [h1, map_sub, hω j l, map_sum]
    have : ∑ r, ⟪simpleRoot l, b r • ((2 : ℝ) • (simpleRoot r : B →₀ ℝ))⟫ ≤ 0 := Finset.sum_nonpos fun r _ => by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      by_cases hr : r = l
      · rw [hr, bi, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (b0 r) (by have := form_np cs (Ne.symm hr); linarith)
    split_ifs <;> linarith
  · have h1 : 0 ≤ ⟪simpleRoot l, ω i + z⟫ := hd l
    rw [map_add, hω i l, if_neg hl, zero_add] at h1
    exact h1

include hω in
/-- Lemma 8 (c) -/
theorem excess_ge {i j : B} {g g' : W} (hn : ¬ ∃ u : W, ϱ g (ω i) = ϱ u (ω i) ∧ ϱ g' (ω j) = ϱ u (ω j)) :
    ∃ m, IsExcess cs ω (ϱ g (ω i) + ϱ g' (ω j)) i j m ∧ (∀ l, 0 ≤ m l) ∧ 1 ≤ m i ∧ 1 ≤ m j ∧
      (i = j → 2 ≤ m i ∨ ∃ u : W, (ϱ g (ω i) = ϱ u (ω i) ∧ ϱ g' (ω i) = ϱ u (ϱ (cs.simple i) (ω i))) ∨ (ϱ g' (ω i) = ϱ u (ω i) ∧ ϱ g (ω i) = ϱ u (ϱ (cs.simple i) (ω i)))) := by
  obtain ⟨w, hw0⟩ := F9.Glue.exists_mem_closedChamber cs (ϱ g (ω i) + ϱ g' (ω j))
  have hw : ϱ (w * g) (ω i) + ϱ (w * g') (ω j) ∈ F9.closedChamber M := by
    have : ϱ w (ϱ g (ω i) + ϱ g' (ω j)) ∈ F9.closedChamber M := hw0
    rwa [map_add, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply] at this
  obtain ⟨a, a1, a2, a3⟩ := orbit_excess hω i _ (w * g) rfl
  obtain ⟨b, b1, b2, b3⟩ := orbit_excess hω j _ (w * g') rfl
  have a0 : ∀ r, 0 ≤ a r := fun r => by rcases a2 r with h | h <;> linarith
  have b0 : ∀ r, 0 ≤ b r := fun r => by rcases b2 r with h | h <;> linarith
  have back : ∀ (g : W) (x y : B →₀ ℝ) , ϱ (w * g) x = y → ϱ g x = ϱ w⁻¹ y := fun g x y h => by
    rw [← h, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_left]
  have nn : ¬ (ϱ (w * g) (ω i) = ω i ∧ ϱ (w * g') (ω j) = ω j) := fun ⟨h1, h2⟩ => hn ⟨w⁻¹, back _ _ _ h1, back _ _ _ h2⟩
  have hex : IsExcess cs ω (ϱ g (ω i) + ϱ g' (ω j)) i j (fun l => a l + b l) := by
    refine ⟨w, hw0, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
    rw [← a1, ← b1, map_add, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]; abel
  refine ⟨fun l => a l + b l, hex, fun l => add_nonneg (a0 l) (b0 l), ?_⟩
  rcases a3 with h1 | ⟨h1, h1'⟩
  · rcases b3 with h2 | ⟨h2, h2'⟩
    · exact absurd ⟨h1, h2⟩ nn
    · have h3 : 1 ≤ b i := (b2 i).resolve_left fun h => nn ⟨h1, dom_eq hω (dom_other cs hω b1 b0 h (by rw [← h1]; rwa [h1] at hw ⊢))⟩
      refine ⟨by show 1 ≤ a i + b i; linarith [a0 i], by show 1 ≤ a j + b j; linarith [a0 j], fun hij => ?_⟩
      subst hij
      rcases h2' with h4 | ⟨v, h4, h5⟩
      · left; show 2 ≤ a i + b i; linarith [a0 i]
      · right
        refine ⟨w⁻¹ * v, Or.inl ⟨?_, ?_⟩⟩
        · rw [F16.Glue.geometricRepresentation_mul_apply, h4]; exact back _ _ _ h1
        · rw [F16.Glue.geometricRepresentation_mul_apply]; exact back _ _ _ h5
  · rcases b3 with h2 | ⟨h2, h2'⟩
    · have h3 : 1 ≤ a j := (a2 j).resolve_left fun h => nn ⟨dom_eq hω (dom_other cs hω a1 a0 h (by rw [add_comm]; rwa [h2] at hw)), h2⟩
      refine ⟨by show 1 ≤ a i + b i; linarith [b0 i], by show 1 ≤ a j + b j; linarith [b0 j], fun hij => ?_⟩
      subst hij
      rcases h1' with h4 | ⟨v, h4, h5⟩
      · left; show 2 ≤ a i + b i; linarith [b0 i]
      · right
        refine ⟨w⁻¹ * v, Or.inr ⟨?_, ?_⟩⟩
        · rw [F16.Glue.geometricRepresentation_mul_apply, h4]; exact back _ _ _ h2
        · rw [F16.Glue.geometricRepresentation_mul_apply]; exact back _ _ _ h5
    · refine ⟨by show 1 ≤ a i + b i; linarith [b0 i], by show 1 ≤ a j + b j; linarith [a0 j], fun hij => ?_⟩
      subst hij
      left; show 2 ≤ a i + b i; linarith

theorem Rm_zL (n m : ℤ) (g : W) (v : B →₀ ℝ) : zwL cs χ n g (zL χ m v) = zL χ (n + m) (ϱ g v) := by
  show zpw χ n (wmul cs g (zL χ m v)) = _
  rw [zL_zpw, zL_zpw, wmul_zpw, ← zpw_add]
  congr 1; unfold wmul; simp

theorem HBound.move {h : B → ℝ} {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : HBound cs χ ω h L) (n : ℤ) (g : W) : HBound cs χ ω h (L ∘ₗ zwL cs χ n g) := fun m g' i => by
  rw [LinearMap.comp_apply, Rm_zL, ← F16.Glue.geometricRepresentation_mul_apply]
  exact hL _ _ i

include hω hM in
/-- the row of `N(W)` bounds the value at the two vectors on the left side of the relation -/
theorem row_le {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {h : B → ℝ} {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : HBound cs χ ω h L) {i : B} {s : ℕ} (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) :
    L (zL χ (s + 2 : ℕ) (lv cs χ ω (s, i))) + L (zL χ (s + 4 : ℕ) (lv cs χ ω (s + 2, i))) ≤ (N *ᵥ h) i := by
  obtain ⟨X, b, C, he⟩ := hN i (s + 1) (by omega) (by omega)
  have hT := C.times hω hM hi hs hs'
  have s0 := sin_ang (χ := χ) hω hM
  rw [← map_add, C.rel hω hT, map_add, map_sum, map_sum]
  have r0 : ∀ x ∈ X, 0 ≤ Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) := fun x hx =>
    div_nonneg (mul_nonneg s0.le (C.pos x hx).le) (sin_ta (χ := χ) (hT x hx).1 (hT x hx).2).1.le
  have e3 : (N *ᵥ h) i = ∑ j, pc χ ω s X b i j * h j + ∑ x ∈ X, Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) * h x.2 := by
    show ∑ j, N i j * h j = _
    rw [← Finset.sum_fiberwise X (fun x : ℕ × B => x.2) fun x => Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) * h x.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he j]
    unfold ent
    rw [← (C.pc_eq hω hM hi hs hs' j).2.2.2, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [e3]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun x hx => ?_)
  · rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hL _ _ j) (C.pc_eq hω hM hi hs hs' j).2.1
  · rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hL _ _ x.2) (r0 x hx)

include hω hM in
/-- Lemma 5: the pairs of the rows are not both tight -/
theorem row_excl {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {h : B → ℝ} (hNh : ∀ i, (N *ᵥ h) i < 2 * h i) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : HBound cs χ ω h L)
    (i : B) (g : W) (a : ℤ) (t1 : L (zL χ a (ϱ g (ω i))) = h i) (t2 : L (zL χ (a + 2) (ϱ g (ϱ (cs.simple i) (ω i)))) = h i) : False := by
  obtain ⟨s, hi, hs, hs'⟩ := first cs χ hM i
  have hrow := row_le hω hM hN (hL.move (a - (s + 2 : ℕ)) (g * (xw cs χ s)⁻¹)) hi hs hs'
  have e1 : ϱ (g * (xw cs χ s)⁻¹) (lv cs χ ω (s, i)) = ϱ g (ω i) := by
    unfold lv; rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]
  have e2 : ϱ (g * (xw cs χ s)⁻¹) (lv cs χ ω (s + 2, i)) = ϱ g (ϱ (cs.simple i) (ω i)) := by
    have : lv cs χ ω (s + 2, i) = ϱ (xw cs χ s) (ϱ (cs.simple i) (ω i)) := by
      unfold lv
      rw [show s + 2 = (s + 1) + 1 from rfl, xw_succ, xw_succ, cl_ne cs χ hω (show bit χ i ≠ (s + 1) % 2 by omega), cl_eq cs χ hω hi, refl_wt cs hω, F16.Glue.geometricRepresentation_mul_apply]
    rw [this, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Rm_zL, Rm_zL, e1, e2, show a - ((s + 2 : ℕ) : ℤ) + ((s + 2 : ℕ) : ℤ) = a by ring,
    show a - ((s + 2 : ℕ) : ℤ) + ((s + 4 : ℕ) : ℤ) = a + 2 by push_cast; ring, t1, t2] at hrow
  have := hNh i
  linarith
end PartI
end FANTIGHT

/-! ### part J -/
namespace FANTIGHT
section PartJ
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

theorem Common.symm {z z' : (B →₀ ℝ) × (B →₀ ℝ)} (h : Common cs χ ω k z z') : Common cs χ ω k z' z := by
  obtain ⟨K, h1, h2, h3⟩ := h; exact ⟨K, h1, h3, h2⟩

theorem zpw_mfull (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : zpw χ ((m * (2 * (χ.order + 2)) : ℕ) : ℤ) z = z := by
  induction m generalizing z with
  | zero => simp [zpw_zero]
  | succ m ih => rw [show (((m + 1) * (2 * (χ.order + 2)) : ℕ) : ℤ) = ((m * (2 * (χ.order + 2)) : ℕ) : ℤ) + ((2 * (χ.order + 2) : ℕ) : ℤ) by push_cast; ring, zpw_add, zpw_full, ih]

include hω hM hk in
/-- common cones are moved to common cones -/
theorem common_move {a b : ℤ} {v v' : B →₀ ℝ} (h : Common cs χ ω k (zL χ a v) (zL χ b v')) (n : ℤ) (g : W) : Common cs χ ω k (zL χ (a + n) (ϱ g v)) (zL χ (b + n) (ϱ g v')) := by
  have hn : ((n + n.natAbs * (2 * (χ.order + 2) : ℕ)).toNat : ℤ) = n + ((n.natAbs * (2 * (χ.order + 2)) : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg]
    · push_cast; ring
    · have h1 : -(n.natAbs : ℤ) ≤ n := by omega
      have h2 : (n.natAbs : ℤ) ≤ n.natAbs * (2 * (χ.order + 2) : ℕ) := by
        have : n.natAbs * 1 ≤ n.natAbs * (2 * (χ.order + 2)) := Nat.mul_le_mul_left _ (by omega)
        exact_mod_cast (by omega : n.natAbs ≤ n.natAbs * (2 * (χ.order + 2)))
      linarith
  have h' := common_zw hω hM hk ((n + n.natAbs * (2 * (χ.order + 2) : ℕ)).toNat) g h
  rw [hn] at h'
  have e : ∀ (a : ℤ) (v : B →₀ ℝ), zpw χ (n + ((n.natAbs * (2 * (χ.order + 2)) : ℕ) : ℤ)) (wmul cs g (zL χ a v)) = zL χ (a + n) (ϱ g v) := fun a v => by
    rw [zpw_add, zpw_mfull]
    have := Rm_zL (cs := cs) (χ := χ) n a g v
    rw [add_comm a n, ← this]; rfl
  rwa [e, e] at h'

include hω hM hk in
theorem common_of {D : Finset (B →₀ ℝ)} (hD : D ∈ gammaC χ) {z z' : (B →₀ ℝ) × (B →₀ ℝ)} (h : z ∈ coneOf (xiRay χ k) (joint cs χ D)) (h' : z' ∈ coneOf (xiRay χ k) (joint cs χ D)) : Common cs χ ω k z z' :=
  ⟨_, ⟨_, joint_mem cs χ hM hω hk hD, rfl⟩, h, h'⟩

include hω in
theorem lv_next {q : ℕ} {j : B} (h : bit χ j ≠ q % 2) : lv cs χ ω (q + 1, j) = lv cs χ ω (q, j) := by
  unfold lv; rw [xw_succ, cl_ne cs χ hω h]

include hω in
theorem lv_next2 {q : ℕ} {j : B} (h : bit χ j = q % 2) : lv cs χ ω (q + 2, j) = ϱ (xw cs χ q) (ϱ (cs.simple j) (ω j)) := by
  unfold lv
  rw [show q + 2 = (q + 1) + 1 from rfl, xw_succ, xw_succ, cl_ne cs χ hω (show bit χ j ≠ (q + 1) % 2 by omega), cl_eq cs χ hω h, refl_wt cs hω, F16.Glue.geometricRepresentation_mul_apply]

include hω hM hk in
/-- two places of one copy with compatible labels -/
theorem same_copy {p q : ℕ} {i j : B} (hp : bit χ i = p % 2) (hq : bit χ j = q % 2) (hpq : p ≤ q) (hq' : q ≤ χ.order + 1) (h0 : ⟪rt cs χ (p, i), lv cs χ ω (q, j)⟫ = 0) :
    Common cs χ ω k (zL χ (p + 1 : ℕ) (lv cs χ ω (p, i))) (zL χ (q + 1 : ℕ) (lv cs χ ω (q, j))) := by
  classical
  have hD : ({rt cs χ (p, i), rt cs χ (q, j)} : Finset (B →₀ ℝ)) ∈ gammaC χ :=
    pair_gam cs χ hM (rt_aPos cs χ hω hM (hpq.trans hq') hp) (rt_aPos cs χ hω hM hq' hq) (Or.inl ((compat_pl cs χ hω hM (x := (p, i)) (y := (q, j)) hpq hq' hp hq).2 h0))
  exact common_of hω hM hk hD (mem_d cs χ hω hM hk (hpq.trans hq') hp (by rw [rt_lab cs χ hω hp]; simp)) (mem_d cs χ hω hM hk hq' hq (by rw [rt_lab cs χ hω hq]; simp))

include hω hM hk in
/-- a place of the first copy at a time `0`, `1` and any place of the second copy -/
theorem two_copies {e q : ℕ} {i j : B} (he : e ≤ 1) (hi : bit χ i = e) (hq : bit χ j = q % 2) (hq' : q ≤ χ.order + 1) :
    Common cs χ ω k (zL χ (e : ℕ) (lv cs χ ω (e, i))) (zL χ (q + 1 : ℕ) (lv cs χ ω (q, j))) := by
  classical
  have hD : ({rt cs χ (q, j)} : Finset (B →₀ ℝ)) ∈ gammaC χ := FANPOLY.mem_gam cs χ (fun a ha => by rw [Finset.mem_singleton.1 ha]; exact rt_aPos cs χ hω hM hq' hq)
    fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
  exact common_of hω hM hk hD (mem_c cs χ hω hM hk _ he hi) (mem_d cs χ hω hM hk hq' hq (by rw [rt_lab cs χ hω hq]; simp))

include hω hM hk in
/-- vectors in one chamber at the angles `0`, `1`, `2` are in a common cone -/
theorem chamber_common {i j : B} {d : ℕ} (hd : d ≤ 2) (hij : d = 2 → i ≠ j) (a : ℤ) (u : W) : Common cs χ ω k (zL χ a (ϱ u (ω i))) (zL χ (a + d) (ϱ u (ω j))) := by
  -- it is enough to find one time and one group element
  suffices H : ∃ (a' : ℤ) (u' : W), Common cs χ ω k (zL χ a' (ϱ u' (ω i))) (zL χ (a' + d) (ϱ u' (ω j))) by
    obtain ⟨a', u', h⟩ := H
    have h' := common_move hω hM hk h (a - a') (u * u'⁻¹)
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, show a' + (a - a') = a by ring, show a' + (d : ℤ) + (a - a') = a + d by ring] at h'
    exact h'
  have h2 := ord_two hω hM (cs := cs) (χ := χ)
  have hbi := bit_le χ i
  have hbj := bit_le χ j
  obtain ⟨e, he⟩ : ∃ e, e = bit χ i := ⟨_, rfl⟩
  have zero_diff : ∀ {i j : B}, bit χ i = 1 → bit χ j = 0 → Common cs χ ω k (zL χ (1 : ℕ) (ϱ (xw cs χ 0) (ω i))) (zL χ (1 : ℕ) (ϱ (xw cs χ 0) (ω j))) := fun {i j} hi hj => by
    have h := two_copies hω hM hk (e := 1) (q := 0) (i := i) (j := j) le_rfl hi (by omega) (by omega)
    rw [show ((1, i) : ℕ × B) = (0 + 1, i) from rfl, lv_next hω (by omega)] at h
    exact h
  interval_cases d
  · -- the angle 0
    by_cases hb : bit χ i = bit χ j
    · by_cases h : i = j
      · subst h
        obtain ⟨c, hc, hz⟩ := (fan hω hM hk).2.2.2.2 (zL χ (0 : ℤ) (ϱ (1 : W) (ω i))) trivial
        exact ⟨0, 1, ⟨_, ⟨c, hc, rfl⟩, hz, by simpa using hz⟩⟩
      · have h3 := same_copy hω hM hk (p := e) (q := e) (i := i) (j := j) (by omega) (by omega) le_rfl (by omega) (by rw [pr_same cs χ hω, if_neg h])
        exact ⟨((e + 1 : ℕ) : ℤ), xw cs χ e, by simpa [lv] using h3⟩
    · rcases Nat.eq_zero_or_pos (bit χ i) with h0 | h0
      · exact ⟨((1 : ℕ) : ℤ), xw cs χ 0, by simpa using (zero_diff (i := j) (j := i) (by omega) h0).symm⟩
      · exact ⟨((1 : ℕ) : ℤ), xw cs χ 0, by simpa using zero_diff (i := i) (j := j) (by omega) (by omega)⟩
  · -- the angle 1
    by_cases hb : bit χ i = bit χ j
    · have h3 := two_copies hω hM hk (e := e) (q := e) (i := i) (j := j) (by omega) he.symm (by omega) (by omega)
      exact ⟨(e : ℤ), xw cs χ e, by simpa [lv] using h3⟩
    · have h4 : lv cs χ ω (e + 1, j) = lv cs χ ω (e, j) := lv_next hω (by omega)
      have h3 := same_copy hω hM hk (p := e) (q := e + 1) (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by rw [h4, pr_same cs χ hω, if_neg (fun h => hb (by rw [h]))])
      rw [h4] at h3
      refine ⟨((e + 1 : ℕ) : ℤ), xw cs χ e, ?_⟩
      rw [show ((e + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = ((e + 1 + 1 : ℕ) : ℤ) by push_cast; ring]
      exact h3
  · -- the angle 2
    have hne := hij rfl
    by_cases hb : bit χ i = bit χ j
    · have h4 := lv_next2 (cs := cs) (χ := χ) hω (q := e) (j := j) (by omega)
      have h5 : ϱ (cs.simple j) (ω i) = ω i := by
        rw [F16.Glue.geometricRepresentation_simple_apply, hω i j, if_neg (Ne.symm hne), mul_zero, zero_smul, sub_zero]
      have h0 : ⟪rt cs χ (e, i), lv cs χ ω (e + 2, j)⟫ = 0 := by
        have h6 := antisym cs χ hω (p := e) (q := e) (i := j) (j := i) (by omega) (by omega)
        rw [pr_same cs χ hω, if_neg (Ne.symm hne)] at h6
        linarith
      have h3 := same_copy hω hM hk (p := e) (q := e + 2) (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) h0
      rw [h4] at h3
      refine ⟨((e + 1 : ℕ) : ℤ), xw cs χ e * cs.simple j, ?_⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h5, show ((e + 1 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) = ((e + 2 + 1 : ℕ) : ℤ) by push_cast; ring]
      exact h3
    · have h4 : lv cs χ ω (e + 1, j) = lv cs χ ω (e, j) := lv_next hω (by omega)
      have h3 := two_copies hω hM hk (e := e) (q := e + 1) (i := i) (j := j) (by omega) he.symm (by omega) (by omega)
      rw [h4] at h3
      refine ⟨(e : ℤ), xw cs χ e, ?_⟩
      rw [show (e : ℤ) + ((2 : ℕ) : ℤ) = ((e + 1 + 1 : ℕ) : ℤ) by push_cast; ring]
      exact h3

theorem Sg_zero : Sg M 0 = 0 := by unfold Sg; simp
theorem Sg_one : Sg M 1 = 1 := by unfold Sg; rw [Finset.sum_range_one, Ug_zero]

include hω hM hk in
/-- Theorem 5 at the angles `0`, `1`, `2` -/
theorem near {h : B → ℝ} (hh : ∀ i, 0 < h i) (hE : CondE χ h)
    {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : HBound cs χ ω h L) {i j : B} {g g' : W} {d : ℕ} (hd : d ≤ 2) (hNh : d = 2 → ∃ N, IsFanMatrix cs χ ω N ∧ ∀ i, (N *ᵥ h) i < 2 * h i) (a : ℤ)
    (t1 : L (zL χ a (ϱ g (ω i))) = h i) (t2 : L (zL χ (a + d) (ϱ g' (ω j))) = h j) : Common cs χ ω k (zL χ a (ϱ g (ω i))) (zL χ (a + d) (ϱ g' (ω j))) := by
  have h2 := ord_two hω hM (cs := cs) (χ := χ)
  by_cases hc : ∃ u : W, ϱ g (ω i) = ϱ u (ω i) ∧ ϱ g' (ω j) = ϱ u (ω j)
  · obtain ⟨u, h3, h4⟩ := hc
    rw [h3, h4]
    refine chamber_common hω hM hk hd (fun hd2 hij => ?_) a u
    -- one plane: `z + ζ^2 z = 2 cos θ ζ z`
    subst hd2 hij
    rw [h3] at t1
    rw [h4] at t2
    have e : zL χ a (ϱ u (ω i)) + zL χ (a + (2 : ℕ)) (ϱ u (ω i)) = (2 * Real.cos (ang χ)) • zL χ (a + 1) (ϱ u (ω i)) := by
      rw [zL_apply, zL_apply, zL_apply]
      push_cast
      rw [show (a : ℝ) * ang χ = (a + 1) * ang χ - ang χ by ring, show ((a : ℝ) + 2) * ang χ = (a + 1) * ang χ + ang χ by ring, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
      ext <;> simp <;> ring
    have e' := congrArg L e
    rw [map_add, map_smul, t1, t2, smul_eq_mul] at e'
    have h5 := hL (a + 1) u i
    have s0 := sin_ang (χ := χ) hω hM
    have c0 : 0 < Real.cos (ang χ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [ang_pos χ, Real.pi_pos], by
      have := ang_mul χ
      nlinarith [ang_pos χ, show (2 : ℝ) ≤ χ.order by exact_mod_cast h2]⟩
    have c1 : Real.cos (ang χ) < 1 := by nlinarith [Real.sin_sq_add_cos_sq (ang χ), Real.cos_le_one (ang χ)]
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 2 * Real.cos (ang χ))
    have h7 := mul_lt_mul_of_pos_right c1 (hh i)
    linarith
  · exfalso
    obtain ⟨m, m1, m2, m3, m4, m5⟩ := excess_ge hω hc
    have m0 : m ≠ 0 := fun e => by rw [e] at m3; simp at m3; linarith
    interval_cases d
    · exact far hω hM hh hE hL (p := 0) (q := 0) (by omega) (by omega) m1 m0 (fun l => by rw [Sg_zero]; simpa using m2 l) a t1 (by simpa using t2)
    · refine far hω hM hh hE hL (p := 1) (q := 0) (by omega) (by omega) m1 m0 (fun l => ?_) a t1 (by simpa using t2)
      rw [Sg_zero, Sg_one, Matrix.zero_apply, add_zero, Matrix.one_apply]
      split_ifs with hil
      · rw [← hil]; exact m3
      · exact m2 l
    · by_cases hr : i ≠ j ∨ 2 ≤ m i
      · refine far hω hM hh hE hL (p := 1) (q := 1) (by omega) (by omega) m1 m0 (fun l => ?_) a t1 (by rw [show a + ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = a + ((2 : ℕ) : ℤ) by push_cast; ring]; exact t2)
        rw [Sg_one, Matrix.one_apply, Matrix.one_apply]
        by_cases hil : i = l
        · rw [if_pos hil]
          by_cases hjl : j = l
          · rw [if_pos hjl]
            rcases hr with h3 | h3
            · exact absurd (hil.trans hjl.symm) h3
            · rw [← hil]; linarith
          · rw [if_neg hjl, ← hil]; linarith
        · rw [if_neg hil]
          by_cases hjl : j = l
          · rw [if_pos hjl, ← hjl]; linarith
          · rw [if_neg hjl]; linarith [m2 l]
      · push Not at hr
        obtain ⟨hij, h4⟩ := hr
        subst hij
        obtain ⟨N, hN, hNh⟩ := hNh rfl
        rcases (m5 rfl).resolve_left (not_le.2 h4) with ⟨u, ⟨h5, h6⟩ | ⟨h5, h6⟩⟩
        · rw [h5] at t1; rw [h6] at t2
          exact row_excl hω hM hN hNh hL i u a t1 (by exact_mod_cast t2)
        · -- the reversed pair: the reflection `s_i` moves it to the first form
          rw [h6] at t1; rw [h5] at t2
          refine row_excl hω hM hN hNh hL i (u * cs.simple i) a (by rw [F16.Glue.geometricRepresentation_mul_apply]; exact t1) ?_
          rw [F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply cs (cs.simple i), cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]
          exact_mod_cast t2

include hω hM hk in
/-- Theorem 5: the pair condition at the angles `0, 1, 2, L-2, L-1, L`, `L = h + 2` -/
theorem near' {h : B → ℝ} (hh : ∀ i, 0 < h i) (hst : ∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → h i' = h i)
    (hE : CondE χ h) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : HBound cs χ ω h L) {i j : B} {g g' : W} {d : ℕ}
    (hd : d ≤ 2 ∨ (χ.order ≤ d ∧ d ≤ χ.order + 2)) (hNh : d = 2 ∨ d = χ.order → ∃ N, IsFanMatrix cs χ ω N ∧ ∀ i, (N *ᵥ h) i < 2 * h i) (a : ℤ)
    (t1 : L (zL χ a (ϱ g (ω i))) = h i) (t2 : L (zL χ (a + d) (ϱ g' (ω j))) = h j) : Common cs χ ω k (zL χ a (ϱ g (ω i))) (zL χ (a + d) (ϱ g' (ω j))) := by
  rcases hd with hd | ⟨hd1, hd2⟩
  · exact near hω hM hk hh hE hL hd (fun e => hNh (Or.inl e)) a t1 t2
  · obtain ⟨d', hd'⟩ : ∃ d', d + d' = χ.order + 2 := ⟨χ.order + 2 - d, by omega⟩
    -- the opposite node
    obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs (-ω i)
    obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
    obtain ⟨i', g0, hi'⟩ : ∃ (i' : B) (g0 : W), ω i' = -ϱ g0 (ω i) := by
      obtain ⟨q, hq⟩ : ∃ q, bit χ i = (q + χ.order) % 2 := ⟨bit χ i + χ.order, by have := bit_le χ i; omega⟩
      have h3 := hs2 i q hq
      refine ⟨st i, (xw cs χ q)⁻¹ * xw cs χ (q + χ.order), ?_⟩
      unfold lv at h3
      rw [F16.Glue.geometricRepresentation_mul_apply, h3, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply, neg_neg]
    have e : zL χ (a + d + d') (ϱ (g * g0⁻¹) (ω i')) = zL χ a (ϱ g (ω i)) := by
      rw [hi', map_neg, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, map_neg, zL_zpw, zL_zpw, show a + (d : ℤ) + d' = ((χ.order + 2 : ℕ) : ℤ) + a by rw [← hd']; push_cast; ring,
        zpw_add, zpw_half, neg_neg]
    have h4 := near hω hM hk hh hE hL (i := j) (j := i') (g := g') (g' := g * g0⁻¹) (d := d') (by omega) (fun e => hNh (Or.inr (by omega))) (a + d) t2 (by rw [e, t1, hst i i' g0 hi'])
    rw [e] at h4
    exact h4.symm
include hω hM in
/-- Lemma 3: two rays of one plane at the angles `2` to `h + 2` are not both tight -/
theorem plane {h : B → ℝ} (hh : ∀ i, 0 < h i) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : HBound cs χ ω h L) {i : B} {g : W} {d : ℕ} (hd : 2 ≤ d) (hd' : d ≤ χ.order + 2) (a : ℤ)
    (t1 : L (zL χ a (ϱ g (ω i))) = h i) (t2 : L (zL χ (a + d) (ϱ g (ω i))) = h i) : False := by
  have s0 := sin_ang (χ := χ) hω hM
  have ha := ang_pos χ
  have hm := ang_mul χ
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (d : ℝ) ≤ χ.order + 2 := by exact_mod_cast hd'
  have s1 : 0 < Real.sin (((d : ℝ) - 1) * ang χ) := Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) ha) (by rw [← hm]; nlinarith)
  have c1 : Real.cos (ang χ) < 1 := by nlinarith [Real.sin_sq_add_cos_sq (ang χ), Real.cos_le_one (ang χ)]
  have c2 := Real.cos_le_one (((d : ℝ) - 1) * ang χ)
  have e : Real.sin (((d : ℝ) - 1) * ang χ) • zL χ a (ϱ g (ω i)) + Real.sin (ang χ) • zL χ (a + d) (ϱ g (ω i)) = Real.sin ((d : ℝ) * ang χ) • zL χ (a + 1) (ϱ g (ω i)) := by
    rw [zL_apply, zL_apply, zL_apply]
    push_cast
    generalize ϱ g (ω i) = y
    have key : ∀ u v : ℝ, Real.sin v * Real.cos u + Real.sin (ang χ) * Real.cos (u + v + ang χ) = Real.sin (v + ang χ) * Real.cos (u + ang χ) ∧
        Real.sin v * Real.sin u + Real.sin (ang χ) * Real.sin (u + v + ang χ) = Real.sin (v + ang χ) * Real.sin (u + ang χ) := fun u v => by
      have q := Real.sin_sq_add_cos_sq (ang χ)
      constructor
      · rw [Real.cos_add (u + v), Real.cos_add u v, Real.sin_add u v, Real.sin_add v, Real.cos_add u]
        linear_combination -(Real.sin v * Real.cos u) * q
      · rw [Real.sin_add (u + v), Real.cos_add u v, Real.sin_add u v, Real.sin_add v, Real.sin_add u]
        linear_combination -(Real.sin v * Real.sin u) * q
    obtain ⟨k1, k2⟩ := key (a * ang χ) (((d : ℝ) - 1) * ang χ)
    rw [show ((d : ℝ) - 1) * ang χ + ang χ = d * ang χ by ring, show (a : ℝ) * ang χ + ((d : ℝ) - 1) * ang χ + ang χ = (a + d) * ang χ by ring, show (a : ℝ) * ang χ + ang χ = (a + 1) * ang χ by ring] at k1 k2
    refine Prod.ext ?_ ?_
    · show Real.sin _ • Real.cos _ • y + Real.sin _ • Real.cos _ • y = Real.sin _ • Real.cos _ • y
      rw [smul_smul, smul_smul, smul_smul, ← add_smul, k1]
    · show Real.sin _ • Real.sin _ • y + Real.sin _ • Real.sin _ • y = Real.sin _ • Real.sin _ • y
      rw [smul_smul, smul_smul, smul_smul, ← add_smul, k2]
  have e' := congrArg L e
  rw [map_add, map_smul, map_smul, map_smul, t1, t2, smul_eq_mul, smul_eq_mul, smul_eq_mul] at e'
  have h4 := hL (a + 1) g i
  have sd : 0 ≤ Real.sin ((d : ℝ) * ang χ) := sin_nn (χ := χ) hd'
  have h5 := mul_le_mul_of_nonneg_left h4 sd
  have h6 : Real.sin ((d : ℝ) * ang χ) = Real.sin (((d : ℝ) - 1) * ang χ) * Real.cos (ang χ) + Real.cos (((d : ℝ) - 1) * ang χ) * Real.sin (ang χ) := by
    rw [← Real.sin_add]; congr 1; ring
  have h7 : Real.sin ((d : ℝ) * ang χ) < Real.sin (((d : ℝ) - 1) * ang χ) + Real.sin (ang χ) := by
    rw [h6]; have := mul_lt_mul_of_pos_left c1 s1; have := mul_le_mul_of_nonneg_right c2 s0.le; linarith
  have h8 := mul_lt_mul_of_pos_right h7 (hh i)
  linarith
end PartJ
end FANTIGHT

/-! ### part K -/
namespace FANTIGHT
section PartK
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

theorem zmul_smul (r : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : zmul χ (r • z) = r • zmul χ z := by rw [← zpw_one, zpw_smul]

include hω hM hk in
theorem ray_fwd {v : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) : ∃ (n : ℤ) (g : W) (i : B), (2 : ℝ) • xiRay χ k v = zL χ n (ϱ g (ω i)) := by
  obtain ⟨C, g, h1, h2, -⟩ := face_data hω hM hk hv
  obtain ⟨h3, h4⟩ := h2 v (Finset.mem_singleton_self v)
  have h5 : v.vtx.root ∈ aPos cs := ((F44.Bridge.mem_gammaC_iff χ _).1 (h1 v.half).1).1 h3
  obtain ⟨⟨t, i⟩, ht, hi, hr⟩ := rt_surj cs χ hω hM h5
  have hi' : bit χ i = t % 2 := hi
  have hl : lab cs χ (t / 2) i = v.vtx.root := by rw [← hr]; exact rt_lab cs χ hω hi'
  have h6 : 2 * (t / 2) + bit χ i ≤ χ.order + 1 := by have : t ≤ χ.order + 1 := ht; omega
  have h7 := ray_lab cs χ hM hω hk v.half (t / 2) i h6
  have h8 : xiRay χ k v = wmul cs (g v.half) (xiRay χ k ⟨v.half, ⟨lab cs χ (t / 2) i, xv χ (lab cs χ (t / 2) i)⟩⟩) := by
    have e : xiAngle χ k ⟨v.half, ⟨lab cs χ (t / 2) i, xv χ (lab cs χ (t / 2) i)⟩⟩ = xiAngle χ k v := by unfold xiAngle; simp only [hl]
    unfold xiRay wmul
    rw [e]
    simp only [hl, map_smul, ← h4]
  refine ⟨((2 * (t / 2) + bit χ i + (if v.half then 1 else 0) : ℕ) : ℤ), g v.half * xw cs χ t, i, ?_⟩
  rw [h8, h7, F16.Glue.geometricRepresentation_mul_apply, ← wt_xw cs χ hi']
  have h9 := Rm_zL (cs := cs) (χ := χ) 0 ((2 * (t / 2) + bit χ i + (if v.half then 1 else 0) : ℕ) : ℤ) (g v.half) (wt cs χ ω (t / 2) i)
  rw [zero_add] at h9
  rw [← h9]
  show _ = zpw χ 0 (wmul cs (g v.half) (zpw χ _ (_, 0)))
  rw [zpw_zero]
  unfold wmul
  ext <;> simp

include hω hM hk in
theorem ray_zeta {v : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) : ∃ v', {v'} ∈ Xi cs χ ω k ∧ xiRay χ k v' = zmul χ (xiRay χ k v) := by
  classical
  have h1 := Xi_zeta cs hM χ hω k hk hv
  rw [Finset.image_singleton] at h1
  refine ⟨_, h1, ?_⟩
  obtain ⟨b, x⟩ := v
  cases b with
  | false => exact ray_true χ k x
  | true =>
    refine ray_R0 cs χ k hk ?_
    obtain ⟨f, hf, hcf⟩ := facet_cover cs χ (fan hω hM hk) _ hv
    rw [F76.XiBase.facets_xi] at hf
    unfold xiFacets at hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    rcases Finset.mem_union.1 (hcf (Finset.mem_singleton_self _)) with h | h
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h; cases e
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h; cases e
      exact cpf_face_subset_verts cs χ _ (Finset.mem_filter.1 h4).1 hy

theorem ray_act (g : W) {v : XiVtx B} (hv : {v} ∈ Xi cs χ ω k) : ∃ v', {v'} ∈ Xi cs χ ω k ∧ xiRay χ k v' = wmul cs g (xiRay χ k v) := by
  classical
  have h1 := ROTCM.Xi_act cs χ ω k g hv
  rw [Finset.image_singleton] at h1
  refine ⟨_, h1, ?_⟩
  unfold xiRay wmul
  simp only [map_smul]
  rfl

include hω hM hk in
theorem ray_bwd (n : ℤ) (g : W) (i : B) : ∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = zL χ n (ϱ g (ω i)) := by
  have hbi := bit_le χ i
  have up : ∀ (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = z) → ∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = zpw χ (m : ℤ) z := by
    intro m
    induction m with
    | zero => intro z h; rw [Nat.cast_zero, zpw_zero]; exact h
    | succ m ih =>
      intro z h
      obtain ⟨v, h1, h2⟩ := ih z h
      obtain ⟨v', h3, h4⟩ := ray_zeta hω hM hk h1
      exact ⟨v', h3, by rw [h4, ← zmul_smul, h2, ← zpw_one, ← zpw_add]; congr 1; push_cast; ring⟩
  have act : ∀ (g : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), (∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = z) → ∃ v, {v} ∈ Xi cs χ ω k ∧ (2 : ℝ) • xiRay χ k v = wmul cs g z := by
    rintro g z ⟨v, h1, rfl⟩
    obtain ⟨v', h3, h4⟩ := ray_act g h1
    exact ⟨v', h3, by rw [h4]; unfold wmul; ext <;> simp⟩
  obtain ⟨h1, h2⟩ := place_ray hω hM hk (q := bit χ i) (i := i) (by omega) (by omega)
  have h3 : ((n - (bit χ i + 1 : ℕ) + (n - (bit χ i + 1 : ℕ)).natAbs * (2 * (χ.order + 2) : ℕ)).toNat : ℤ) = (n - (bit χ i + 1 : ℕ)) + (((n - (bit χ i + 1 : ℕ)).natAbs * (2 * (χ.order + 2)) : ℕ) : ℤ) := by
    generalize n - ((bit χ i + 1 : ℕ) : ℤ) = r
    rw [Int.toNat_of_nonneg]
    · push_cast; ring
    · have h1 : -(r.natAbs : ℤ) ≤ r := by omega
      have h2 : (r.natAbs : ℤ) ≤ r.natAbs * (2 * (χ.order + 2) : ℕ) := by
        have : r.natAbs * 1 ≤ r.natAbs * (2 * (χ.order + 2)) := Nat.mul_le_mul_left _ (by omega)
        exact_mod_cast (by omega : r.natAbs ≤ r.natAbs * (2 * (χ.order + 2)))
      linarith
  obtain ⟨v, h4, h5⟩ := up _ _ (act (g * (xw cs χ (bit χ i))⁻¹) _ ⟨_, h1, h2.symm⟩)
  refine ⟨v, h4, ?_⟩
  rw [h5, h3, zpw_add, zpw_mfull]
  have h6 := Rm_zL (cs := cs) (χ := χ) (n - (bit χ i + 1 : ℕ)) (bit χ i + 1 : ℕ) (g * (xw cs χ (bit χ i))⁻¹) (lv cs χ ω (bit χ i, i))
  rw [sub_add_cancel] at h6
  refine Eq.trans ?_ (h6.trans ?_)
  · rfl
  · unfold lv
    rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]

include hω hM hk in
/-- each height is the height of exactly one function that is linear on the cones -/
theorem heights (h : XiVtx B → ℝ) : ∃! f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f ∧ ∀ v, {v} ∈ Xi cs χ ω k → f (xiRay χ k v) = h v := by
  classical
  have hF := fan hω hM hk
  have hsub : ∀ {c}, c ∈ Xi cs χ ω k → ∀ v ∈ c, {v} ∈ Xi cs χ ω k := fun hc v hv => hF.1.2 _ hc _ (Finset.singleton_subset_iff.2 hv)
  -- a linear function on each cone
  have hlin : ∀ c, ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, c ∈ Xi cs χ ω k → ∀ v ∈ c, L (xiRay χ k v) = h v := fun c => by
    by_cases hc : c ∈ Xi cs χ ω k
    · have hI := hF.2.2.1 c hc
      let b := Module.Basis.extend hI.linearIndepOn_id
      refine ⟨b.constr ℝ fun x => if hx : ∃ v ∈ c, xiRay χ k v = (x : (B →₀ ℝ) × (B →₀ ℝ)) then h hx.choose else 0, fun _ v hv => ?_⟩
      have hm : xiRay χ k v ∈ hI.linearIndepOn_id.extend (Set.subset_univ _) := hI.linearIndepOn_id.subset_extend _ ⟨⟨v, hv⟩, rfl⟩
      have e : b ⟨xiRay χ k v, hm⟩ = xiRay χ k v := Module.Basis.extend_apply_self _ _
      conv_lhs => rw [← e]
      rw [Module.Basis.constr_basis]
      have hx : ∃ v' ∈ c, xiRay χ k v' = xiRay χ k v := ⟨v, hv, rfl⟩
      rw [dif_pos hx]
      have h1 := hx.choose_spec
      congr 1
      exact congrArg (Subtype.val : c → XiVtx B) (@LinearIndependent.injective _ _ _ _ _ _ _ _ hI (⟨hx.choose, h1.1⟩ : c) (⟨v, hv⟩ : c) h1.2)
    · exact ⟨0, fun h => absurd h hc⟩
  choose L hL using hlin
  choose c hc using fun z => hF.2.2.2.2 z trivial
  have key : ∀ (c1 c2 : Finset (XiVtx B)), c1 ∈ Xi cs χ ω k → c2 ∈ Xi cs χ ω k → ∀ z, z ∈ coneOf (xiRay χ k) c1 → z ∈ coneOf (xiRay χ k) c2 → L c1 z = L c2 z := by
    intro c1 c2 h1 h2 z z1 z2
    have h3 : z ∈ coneOf (xiRay χ k) c1 ∩ coneOf (xiRay χ k) c2 := ⟨z1, z2⟩
    rw [hF.2.2.2.1 c1 h1 c2 h2] at h3
    obtain ⟨l, -, rfl⟩ := h3
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨v1, v2⟩ := Finset.mem_inter.1 hv
    rw [map_smul, map_smul, hL c1 h1 v v1, hL c2 h2 v v2]
  refine ⟨fun z => L (c z) z, ⟨?_, fun v hv => ?_⟩, ?_⟩
  · rintro _ ⟨c1, h1, rfl⟩
    exact ⟨L c1, fun z hz => key _ _ (hc z).1 h1 z (hc z).2 hz⟩
  · have h1 := cone_pt (ρ := xiRay χ k) (Finset.mem_singleton_self v) zero_le_one
    rw [one_smul] at h1
    exact (key _ _ (hc _).1 hv _ (hc _).2 h1).trans (hL _ hv v (Finset.mem_singleton_self v))
  · rintro f ⟨f1, f2⟩
    funext z
    obtain ⟨L', hL'⟩ := f1 _ ⟨c z, (hc z).1, rfl⟩
    have h1 := (hc z).2
    show f z = L (c z) z
    rw [hL' z h1]
    obtain ⟨l, -, e⟩ := h1
    have e1 : ∀ T : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, T z = ∑ v ∈ c z, l v • T (xiRay χ k v) := fun T => by
      conv_lhs => rw [e]
      rw [map_sum]; exact Finset.sum_congr rfl fun v _ => map_smul _ _ _
    rw [e1 L', e1 (L (c z))]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h2 := cone_pt (ρ := xiRay χ k) hv zero_le_one
    rw [one_smul] at h2
    rw [hL _ (hc z).1 v hv, ← hL' _ h2, f2 v (hsub (hc z).1 v hv)]

include hω hM hk in
theorem facet_le {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hs : StrictlyConvex cs χ ω k f) {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k))
    {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : ∀ z ∈ coneOf (xiRay χ k) c, f z = L z) (z : (B →₀ ℝ) × (B →₀ ℝ)) : L z ≤ f z ∧ (L z = f z → z ∈ coneOf (xiRay χ k) c) := by
  classical
  have hF := fan hω hM hk
  have hcX := (Finset.mem_filter.1 hc).1
  have hsp : Submodule.span ℝ (xiRay χ k '' (c : Set (XiVtx B))) = ⊤ := HXT8.span_facet (E := (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)))) hF c hc
  obtain ⟨a, ha⟩ : ∃ a : XiVtx B → ℝ, ∑ v ∈ c, a v • xiRay χ k v = z := by
    obtain ⟨c0, hc0⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ (v := xiRay χ k) (s := c) (x := z)).1 (by rw [hsp]; trivial)
    refine ⟨fun v => if h : v ∈ c then c0 ⟨v, h⟩ else 0, ?_⟩
    rw [← hc0, ← Finset.sum_coe_sort c fun v => (if h : v ∈ c then c0 ⟨v, h⟩ else 0) • xiRay χ k v]
    exact Finset.sum_congr rfl fun v _ => by simp
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + ∑ v ∈ c, |a v| := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; have := Finset.sum_nonneg fun v (_ : v ∈ c) => abs_nonneg (a v); linarith
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = ∑ v ∈ c, t • xiRay χ k v := ⟨_, rfl⟩
  have m0 : z0 ∈ coneOf (xiRay χ k) c := ⟨fun _ => t, fun _ _ => t0.le, hz0⟩
  have m1 : z0 + z ∈ coneOf (xiRay χ k) c := by
    refine ⟨fun v => t + a v, fun v hv => ?_, ?_⟩
    · have h1 := Finset.single_le_sum (f := fun v => |a v|) (fun v _ => abs_nonneg (a v)) hv
      have h2 := neg_abs_le (a v)
      have h3 : |a v| ≤ ∑ v ∈ c, |a v| := h1
      show 0 ≤ t + a v
      rw [ht]; linarith
    · rw [hz0, ← ha, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => (add_smul _ _ _).symm
  have h1 := hs.1 z0 z
  have h2 := hL _ m0
  have h3 := hL _ m1
  rw [map_add] at h3
  refine ⟨by linarith, fun h => ?_⟩
  obtain ⟨_, ⟨c', hc', rfl⟩, k1, k2⟩ := hs.2 z0 z (by linarith)
  have h4 : z0 ∈ coneOf (xiRay χ k) c ∩ coneOf (xiRay χ k) c' := ⟨m0, k1⟩
  rw [hF.2.2.2.1 c hcX c' hc'] at h4
  obtain ⟨l, -, e⟩ := h4
  have hsub : c ⊆ c' := by
    intro v hv
    by_contra hn
    have e2 : ∑ v ∈ c, (t - if v ∈ c' then l v else 0) • xiRay χ k v = 0 := by
      have e3 : ∀ v ∈ c, (t - if v ∈ c' then l v else 0) • xiRay χ k v = t • xiRay χ k v - if v ∈ c' then l v • xiRay χ k v else 0 := fun v _ => by
        split_ifs <;> module
      rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, sub_eq_zero, ← hz0]
      exact e
    have := (linearIndependent_iff'.1 (hF.2.2.1 c hcX)) Finset.univ (fun v => t - if v.1 ∈ c' then l v.1 else 0)
      (by rw [← e2]; exact Finset.sum_coe_sort c fun v => (t - if v ∈ c' then l v else 0) • xiRay χ k v) ⟨v, hv⟩ (Finset.mem_univ _)
    simp only [hn, if_false, sub_zero] at this
    exact t0.ne' this
  obtain ⟨c'', hc'', h5⟩ := facet_cover cs χ hF c' hc'
  have h6 : c = c'' := (Finset.mem_filter.1 hc).2 c'' (Finset.mem_filter.1 hc'').1 (hsub.trans h5)
  exact cone_mono (ρ := xiRay χ k) (h6 ▸ h5) k2

include hω hM hk in
/-- a strictly convex function: the fan is the normal fan of the polytope of the linear functions below it -/
theorem normal_Q {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : StrictlyConvex cs χ ω k f) :
    IsNormalFanOf cs χ ω k {L | ∀ v : XiVtx B, {v} ∈ Xi cs χ ω k → L (xiRay χ k v) ≤ f (xiRay χ k v)} := by
  have hF := fan hω hM hk
  intro c hc
  obtain ⟨L, hL⟩ := hf _ ⟨c, (Finset.mem_filter.1 hc).1, rfl⟩
  refine ⟨L, fun v _ => (facet_le hω hM hk hs hc hL _).1, Set.ext fun z => ⟨fun hz q hq => ?_, fun h => ?_⟩⟩
  · rw [← hL z hz]; exact below_le hω hM hk hf hq z
  · obtain ⟨c0, hc0, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨c', hc', hcc⟩ := facet_cover cs χ hF c0 hc0
    obtain ⟨L', hL'⟩ := hf _ ⟨c', (Finset.mem_filter.1 hc').1, rfl⟩
    have h1 := h L' fun v _ => (facet_le hω hM hk hs hc' hL' _).1
    rw [← hL' z (cone_mono (ρ := xiRay χ k) hcc hz)] at h1
    have h2 := facet_le hω hM hk hs hc hL z
    exact h2.2 (le_antisymm h2.1 h1)
include hω hM in
/-- the hypothesis (E) has solutions with invariant heights for every `W` -/
theorem exists_E (χ : Bicolouring cs) : ∃ h : B → ℝ, (∀ i, 0 < h i) ∧ (∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → h i' = h i) ∧ CondE χ h := by
  obtain ⟨st, h1, h2, ⟨r, r0, r1⟩, h3⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  have h4 := ord_two hω hM (cs := cs) (χ := χ)
  have h4' : (2 : ℝ) ≤ χ.order := by exact_mod_cast h4
  have hst := (h3 r (Real.pi / χ.order) r0 (by positivity) (div_le_self Real.pi_pos.le (by linarith)) r1).2
  have hop : ∀ i, F9.opp cs Set.univ i = st i := fun i => by
    have a1 := F9.longest_simpleRoot cs i
    have a2 := h1 i
    have a3 : (-simpleRoot (F9.opp cs Set.univ i) : B →₀ ℝ) = -simpleRoot (st i) := a1.symm.trans a2
    exact root_inj (neg_injective a3)
  refine ⟨r, r0, fun i i' g e => ?_, fun i => ?_⟩
  · have a1 : ω i = -ϱ (longest cs Set.univ)⁻¹ (ω (st i)) := by
      have a2 : ϱ (longest cs Set.univ) (ω i) = -ω (st i) := (HXT71.longest_omega cs hω i).trans (congrArg (fun x => -ω x) (hop i))
      have a3 := congrArg (ϱ (longest cs Set.univ)⁻¹) a2
      rw [map_neg] at a3
      rw [← a3]; exact (F16.Glue.geometricRepresentation_inv_apply_apply cs _ _).symm
    have a4 : ϱ (g * (longest cs Set.univ)⁻¹) (ω (st i)) = ω i' := by
      rw [e, a1, map_neg, neg_neg, F16.Glue.geometricRepresentation_mul_apply]
    have a5 : ω (st i) = ω i' := by
      rw [← a4]
      refine (dom_eq hω ?_).symm
      rw [a4]
      intro l; show 0 ≤ ⟪simpleRoot l, ω i'⟫; rw [hω i' l]; split_ifs <;> norm_num
    have a6 : i' = st i := by
      by_contra hne
      have a7 := hω (st i) i'
      rw [a5, hω i' i', if_pos rfl, if_neg hne] at a7
      exact one_ne_zero a7
    rw [a6, hst]
  · have a1 := congrFun r1 i
    show (FANPERRON.Gam M).mulVec r i < _
    rw [a1, Pi.smul_apply, smul_eq_mul]
    refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (Real.cos_lt_cos_of_nonneg_of_le_pi (ang_pos χ).le (div_le_self Real.pi_pos.le (by linarith)) ?_) two_pos) (r0 i)
    unfold ang
    exact div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)
end PartK
end FANTIGHT

/-! ### part R -/
namespace FANTIGHT
section PartR
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem sum_ext0 {ι E : Type} [DecidableEq ι] [AddCommGroup E] [Module ℝ E] {ρ : ι → E} {s c : Finset ι} (h : s ⊆ c) (l : ι → ℝ) :
    ∑ v ∈ s, l v • ρ v = ∑ v ∈ c, (if v ∈ s then l v else 0) • ρ v := by
  rw [← Finset.sum_subset h (f := fun v => (if v ∈ s then l v else 0) • ρ v) (fun v _ hn => by rw [if_neg hn, zero_smul])]
  exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]

theorem coef_uniq {ι E : Type} [AddCommGroup E] [Module ℝ E] {ρ : ι → E} {c : Finset ι} (hI : LinearIndependent ℝ fun v : c => ρ v) {l l' : ι → ℝ}
    (e : ∑ v ∈ c, l v • ρ v = ∑ v ∈ c, l' v • ρ v) : ∀ v ∈ c, l v = l' v := by
  intro v hv
  have e2 : ∑ v ∈ c, (l v - l' v) • ρ v = 0 := by
    rw [Finset.sum_congr rfl fun v _ => sub_smul (l v) (l' v) (ρ v), Finset.sum_sub_distrib, e, sub_self]
  exact sub_eq_zero.1 ((linearIndependent_iff'.1 hI) Finset.univ (fun v => l v.1 - l' v.1) (by rw [← e2]; exact Finset.sum_coe_sort c fun v => (l v - l' v) • ρ v) ⟨v, hv⟩ (Finset.mem_univ _))

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
/-- Theorem 1' with no hypothesis on the number of the rays of a cone -/
theorem rigid_gen {Φ : Finset (Finset (XiVtx B))} (hfl : ∀ c ∈ Φ, Flagged cs χ ω k c) (hs : ∀ c ∈ Φ, Submodule.span ℝ (xiRay χ k '' (c : Set (XiVtx B))) = ⊤)
    (hint : ∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf (xiRay χ k) c ∩ coneOf (xiRay χ k) c' = coneOf (xiRay χ k) (c ∩ c')) (hcov : ∀ z, ∃ c ∈ Φ, z ∈ coneOf (xiRay χ k) c) :
    Φ = facets (Xi cs χ ω k) := by
  classical
  have hI : ∀ c ∈ Φ, LinearIndependent ℝ fun v : c => xiRay χ k v := fun c hc => (full hω hM hk (hfl c hc) (hs c hc)).2.2
  have hN : ∀ c ∈ Φ, c.card = 2 * Fintype.card B := fun c hc => (full hω hM hk (hfl c hc) (hs c hc)).2.1
  let Ψ : Finset (Finset (XiVtx B)) := Φ.biUnion Finset.powerset
  have mem : ∀ s, s ∈ Ψ ↔ ∃ c ∈ Φ, s ⊆ c := fun s => by simp [Ψ]
  have hΨ : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) Ψ := by
    refine ⟨⟨?_, fun s hs' t hts => ?_⟩, fun _ _ _ _ => trivial, fun s hs' => ?_, fun s h1 s' h2 => ?_, fun z _ => ?_⟩
    · obtain ⟨c, hc, -⟩ := hcov 0; exact (mem _).2 ⟨c, hc, Finset.empty_subset _⟩
    · obtain ⟨c, hc, h⟩ := (mem _).1 hs'; exact (mem _).2 ⟨c, hc, hts.trans h⟩
    · obtain ⟨c, hc, h⟩ := (mem _).1 hs'
      exact (hI c hc).comp (fun v : s => (⟨v.1, h v.2⟩ : c)) fun a b hab => Subtype.ext (congrArg (fun x : c => x.1) hab)
    · obtain ⟨c, hc, h3⟩ := (mem _).1 h1
      obtain ⟨c', hc', h4⟩ := (mem _).1 h2
      refine Set.Subset.antisymm ?_ fun z hz => ⟨cone_mono (ρ := xiRay χ k) Finset.inter_subset_left hz, cone_mono (ρ := xiRay χ k) Finset.inter_subset_right hz⟩
      rintro z ⟨z1, z2⟩
      have z3 : z ∈ coneOf (xiRay χ k) c ∩ coneOf (xiRay χ k) c' := ⟨cone_mono (ρ := xiRay χ k) h3 z1, cone_mono (ρ := xiRay χ k) h4 z2⟩
      rw [hint c hc c' hc'] at z3
      obtain ⟨l, l0, e1⟩ := z1
      obtain ⟨l', l0', e2⟩ := z2
      obtain ⟨m, m0, e3⟩ := z3
      have u1 := coef_uniq (hI c hc) (((sum_ext0 h3 l).symm.trans (e1.symm.trans e3)).trans (sum_ext0 Finset.inter_subset_left m))
      have u2 := coef_uniq (hI c' hc') (((sum_ext0 h4 l').symm.trans (e2.symm.trans e3)).trans (sum_ext0 Finset.inter_subset_right m))
      refine ⟨m, fun v hv => m0 v (Finset.inter_subset_inter h3 h4 hv), ?_⟩
      rw [e3]
      symm
      refine Finset.sum_subset (Finset.inter_subset_inter h3 h4) fun v hv hn => ?_
      obtain ⟨v1, v2⟩ := Finset.mem_inter.1 hv
      have w1 := u1 v v1
      have w2 := u2 v v2
      rw [if_pos hv] at w1 w2
      rw [Finset.mem_inter, not_and_or] at hn
      rcases hn with hn | hn
      · rw [if_neg hn] at w1; rw [← w1, zero_smul]
      · rw [if_neg hn] at w2; rw [← w2, zero_smul]
    · obtain ⟨c, hc, h⟩ := hcov z; exact ⟨c, (mem _).2 ⟨c, hc, subset_rfl⟩, h⟩
  have hX := rigid hω hM hk hΨ fun s hs' => by
    obtain ⟨c, hc, h⟩ := (mem _).1 hs'
    exact fun v hv v' hv' => hfl c hc v (h hv) v' (h hv')
  have hΦ : ∀ c ∈ Φ, c ∈ Xi cs χ ω k := fun c hc => by rw [← hX]; exact (mem _).2 ⟨c, hc, subset_rfl⟩
  have eqc : ∀ c ∈ Φ, ∀ c' ∈ Φ, c ⊆ c' → c = c' := fun c hc c' hc' h => Finset.eq_of_subset_of_card_le h (by rw [hN c hc, hN c' hc'])
  ext c
  constructor
  · intro hc
    refine Finset.mem_filter.2 ⟨hΦ c hc, fun t ht h => ?_⟩
    rw [← hX] at ht
    obtain ⟨c', hc', h'⟩ := (mem _).1 ht
    have := eqc c hc c' hc' (h.trans h')
    exact Finset.Subset.antisymm h (this ▸ h')
  · intro hc
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    rw [← hX] at h1
    obtain ⟨c', hc', h'⟩ := (mem _).1 h1
    rw [h2 c' (hΦ c' hc') h']; exact hc'
end PartR
end FANTIGHT

namespace FANTIGHT
section Unit
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- Source: a step towards Theorem 5.1 and Theorem 5.2 of the paper on the geometry (both are parts of
Main Theorem A) and a partial result for Question 6.1 there. The clauses on tight pairs are a
proposition of an earlier version that is not printed in the present papers.

Hand proof: (1) The fan is complete and simplicial, so values h_v > 0 on the rays give exactly one
function f_h that is linear on each cone. If f_h is strictly convex and a linear L <= h on the rays
is tight at v and v', then L agrees with f_h at v and v'; by strict convexity v and v' are in one
cone. Conversely, assume that two tight rays of each such L are in a common cone, and let Q_h be the
polytope of all L with L <= h on the rays. At a vertex of Q_h the tight rays span the space and are
two by two in common cones, so they are the rays of a maximal cone. Crossing the walls from one
vertex reaches all maximal cones. So Q_h has the fan as its normal fan and f_h is strictly convex.
(2) Let Phi be the set of the maximal cones of a complete fan on the same rays, each cone with rays
that are two by two in common cones. The two copies in a cone show that its rays are linearly
independent and that there are 2n of them. Walking through the walls of Phi one finds a maximal cone
of Phi whose rays of the first copy already form a cluster facet; this cone is a maximal cone of
Fan(W). The property passes from a maximal cone of Phi to its neighbours, and Phi is connected
through its walls, so each maximal cone of Phi is one of Fan(W). Conversely, the sum of the rays of
a maximal cone c of Fan(W) is in a maximal cone of Phi; two cones of Fan(W) meet in a common face,
so this cone is c. (3) A normal fan or a face fan gives a strictly convex function. Average it over
W and over the multiplication by zeta. Its values f_i > 0 satisfy sum_j N_ij f_j < 2 f_i, because
the two rays on the left side of the relation for N are in no common cone. So rho(N) < 2. (4) A ray
of Fan(W) is, up to the factor 1/2, zeta^n g omega_i, by the times of the places and the orbits of
the weight vectors. (5) Let L be tight at zeta^a y and at zeta^(a+d) y'. If y = y' and 2 <= d <=
h+1, put theta = pi/(h+2) and use sin((d-1) theta) z + sin(theta) zeta^d z = sin(d theta) zeta z for
z = zeta^a y: the value of L at zeta z would be above the height, a contradiction. If y = y' and d =
h+2, then zeta^(h+2) = -1, so L has the value h_i > 0 at z and at -z, and the sum of these values is
0, a contradiction. For far pairs with d = p + q one compares both vectors at the common angle a +
p: the value of L at zeta^(a+p) y is bounded below by a Chebyshev value V_p of Gamma applied to h,
the one at zeta^(a+p) y' by V_q, and the sum of the two is bounded above by h_i + h_j minus the
excess of y + y', weighted by the positive numbers that (E) gives. If the excess is at least the
stated sum, these bounds contradict each other. For the angles 0, 1, 2 either y and y' are images of
omega_i and omega_j under one element, or the excess is not zero. In the first case the two rays are
in a common cone if d <= 1, or if d = 2 and i is not j; for d = 2 and i = j the pair is not tight,
by z + zeta^2 z = 2 cos(theta) zeta z. In the second case the far case with p, q <= 1 or, for d = 2,
the condition N h < 2 h excludes that both are tight. The angles h, h+1, h+2 follow from these
because zeta^(h+2) = -1 and -omega_i is in the orbit of omega_i*.

Fidelity: Theorem 5.1 is covered only in these parts: normal fan, face fan or strictly convex
function each imply rho(N) < 2. The converse and the list of types are in other files. Theorem 5.2
(which types occur) is not decided here. In clause (2) the cones of Phi are not assumed to be
simplicial: the hypotheses are that the rays of a cone are two by two in common cones of Fan(W),
that each cone spans the space, that two cones meet in the cone of their common rays, and that the
cones cover the space. In clause (3) P is any set. Question 6.1 stays open; the statement gives a
criterion and the exclusion of some pairs only. m = 1. Clause (4'), the existence of heights for the
hypothesis (E), is a use of a positive eigenvector. -/
theorem unitProof_FANTIGHT : UNIT_FANTIGHT := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  refine ⟨fun h hh => ?_, fun Φ h1 h2 h3 h4 => rigid_gen hω hM hk h1 h2 h3 h4, fun N hN h => ?_, ⟨fun v hv => ray_fwd hω hM hk hv, fun n g i => ray_bwd hω hM hk n g i⟩, exists_E hω hM χ,
    fun h hh hst L hL i j g g' a d hd t1 t2 => ⟨fun hij e => ?_, fun hE p q hpq hp hq m hm hm0 hm1 => ?_, fun hE hd' => ?_⟩⟩
  · obtain ⟨f, ⟨f1, f2⟩, f3⟩ := heights hω hM hk h
    have key : StrictlyConvex cs χ ω k f ↔ PairCond cs χ ω k h := by
      constructor
      · intro hs L hL v v' hv hv' t t'
        exact pair_of_strict hω hM hk f1 hs (L := L) (fun w hw => by rw [f2 w hw]; exact hL w hw) hv hv' (by rw [f2 v hv, t]) (by rw [f2 v' hv', t'])
      · intro hP
        refine strict_of_pair hω hM hk f1 (fun v hv => by rw [f2 v hv]; exact hh v hv) fun L hL v v' hv hv' t t' => ?_
        exact hP L (fun w hw => by rw [← f2 w hw]; exact hL w hw) v v' hv hv' (by rw [← f2 v hv]; exact t) (by rw [← f2 v' hv']; exact t')
    refine ⟨f, f1, f2, fun f' h1 h2 => f3 f' ⟨h1, h2⟩, key, fun hP => ?_⟩
    have h5 := normal_Q hω hM hk f1 (key.2 hP)
    have e : {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ | ∀ v : XiVtx B, {v} ∈ Xi cs χ ω k → L (xiRay χ k v) ≤ h v} = {L | ∀ v : XiVtx B, {v} ∈ Xi cs χ ω k → L (xiRay χ k v) ≤ f (xiRay χ k v)} :=
      Set.ext fun L => ⟨fun hL v hv => by rw [f2 v hv]; exact hL v hv, fun hL v hv => by rw [← f2 v hv]; exact hL v hv⟩
    rw [e]; exact h5
  · obtain ⟨f, f1, f2⟩ : ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f := by
      rcases h with ⟨P, hP⟩ | ⟨P, hP⟩ | h
      · exact strict_of_normal hω hM hk hP
      · exact strict_of_face hω hM hk hP
      · exact h
    exact rho_lt hω hM hk hN f1 f2
  · subst hij
    by_contra hc
    rw [← e] at t2
    exact plane hω hM hh hL (by omega) hd a t1 t2
  · subst hpq
    exact far hω hM hh hE hL hp hq hm hm0 hm1 a t1 (by rw [add_assoc]; exact_mod_cast t2)
  · refine near' hω hM hk hh hst hE hL ?_ (fun hd2 => ?_) a t1 t2
    · have h2 := ord_two hω hM (cs := cs) (χ := χ)
      rcases hd' with (h | h) | ⟨h | h, -⟩ <;> omega
    · rcases hd' with h | ⟨-, h⟩
      · have h2 := ord_two hω hM (cs := cs) (χ := χ)
        exfalso; omega
      · exact h
end Unit
end FANTIGHT
