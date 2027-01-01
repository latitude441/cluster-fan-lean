/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanzeta
public import Library.Base078.StarGlue
public import Library.Base080.Opt96

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANREAL

open F1 F16 F74 FANZETA

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Multiplication by the power `ζ^m` of `ζ = exp(iπ/(h+2))` on `V ⊕ iV` (pairs of a real and an imaginary part), for an integer `m`. -/
noncomputable def zpw (χ : Bicolouring cs) (m : ℤ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (Real.cos (m * (Real.pi / ((χ.order : ℝ) + 2))) • z.1 - Real.sin (m * (Real.pi / ((χ.order : ℝ) + 2))) • z.2,
    Real.sin (m * (Real.pi / ((χ.order : ℝ) + 2))) • z.1 + Real.cos (m * (Real.pi / ((χ.order : ℝ) + 2))) • z.2)

/-- The real subspace `V` of `V ⊕ iV`. -/
def realPart (B : Type) : Set ((B →₀ ℝ) × (B →₀ ℝ)) := {z | z.2 = 0}

/-- The cone of the Coxeter fan in `V` that is spanned by the vectors `w ω_i`, `i ∈ J` (a face of the chamber of `w`). -/
def chamberFace (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (w : W) (J : Finset B) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ a : B → ℝ, (∀ i ∈ J, 0 ≤ a i) ∧ z = (∑ i ∈ J, a i • F16.CoxeterSystem.geometricRepresentation cs w (ω i), 0)}

/-- The cone that is spanned by the vectors `ω_i` and `ζ^(e_i) ω_i`, `i ∈ I`, where `e_i = 1` if `e i = true` and `e_i = -1` if `e i = false`. -/
def sectorCone (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (e : B → Bool) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ a b : B → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ z = ∑ i, (a i • ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) + b i • zpw χ (if e i then 1 else -1) (ω i, 0))}

end Defs

/-- For every finite irreducible Coxeter system, every colouring, the fundamental weights and every decoration:
(1) if `p = ∑ c_i ω_i` with all `c_i > 0`, the maximal cones of the doubled cluster fan that contain `p` are the cones spanned by the vectors `ω_i` and
`ζ^(e_i) ω_i` with `e_i = 1` or `e_i = -1`, and there are `2^n` of them;
(2) for each integer `m`, the cones of the doubled cluster fan that are contained in `ζ^m V` are the images under `ζ^m` of the cones of the Coxeter fan;
(3) each ray of the doubled cluster fan is in `ζ^m V` for some `m` with `0 ≤ m ≤ h + 1`, and these `h + 2` real subspaces meet pairwise only in `0`.

Source: the paper "Cluster parking functions and the doubled cluster fan", Corollary 5.13 and Corollary 5.16; the
first is also Corollary 2.15 of the geometry paper "Convex polytopes and cluster stability spaces from doubled cluster
fans".

Hand proof: (1) The vectors omega_i span a cone F of the fan. If a point of the open cone F is in a cone of the fan,
then F is a face of this cone. So the maximal cones that contain p are those that contain all omega_i. By the library
theorem on the cones around this face, these are the cones on omega_i and zeta^(e_i) omega_i with a choice of the
signs e_i. A cone of the fan determines its rays, so different choices give different cones, and there are 2^n of
them.

(2) Multiplication by zeta permutes the cones, so let m = 0. The faces of the chambers are cones of the fan, because
they are images of faces of F under W. Conversely let a cone be contained in V, and let x be the sum of its rays. The
point x is in a closed chamber, so it is a combination with positive coefficients of some vectors w omega_i, i in J.
So x is in the open cone of a face of a chamber. Two cones of the fan with a common point in their open cones are
equal.

(3) Each ray is spanned by a vector zeta^n y with y in V. As zeta^(h+2) = -1, we can take 0 <= n <= h+1. Let 0 <= m <
m' <= h+1. A common vector of zeta^m V and zeta^m' V gives z = zeta^(m'-m) z' with z and z' in V. The imaginary part
is sin((m'-m) pi/(h+2)) z' = 0, and the sine is not 0. So z' = 0.

Fidelity: The weights of the library are twice the printed ones, which does not change the cones. (2) is for every
integer m. (3) is the text after the printed corollary. The cones are compared as sets. -/
def UNIT_FANREAL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      (∀ c : B → ℝ, (∀ i, 0 < c i) →
        {K | (∃ f ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) f) ∧ ((∑ i, c i • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ K} = {K | ∃ e : B → Bool, K = sectorCone χ ω e} ∧
        {K | (∃ f ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) f) ∧ ((∑ i, c i • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ K}.ncard = 2 ^ Fintype.card B) ∧
      (∀ m : ℤ, {K | K ∈ cones cs χ ω k ∧ K ⊆ zpw χ m '' realPart B} = {K | ∃ (w : W) (J : Finset B), K = zpw χ m '' chamberFace cs ω w J}) ∧
      (∀ v, {v} ∈ Xi cs χ ω k → ∃ m : ℤ, 0 ≤ m ∧ m ≤ χ.order + 1 ∧ coneOf (xiRay χ k) {v} ⊆ zpw χ m '' realPart B) ∧
      ∀ m m' : ℤ, 0 ≤ m → m < m' → m' ≤ χ.order + 1 → zpw χ m '' realPart B ∩ zpw χ m' '' realPart B = {0}

end FANREAL

namespace FANREAL

open F1 F16 F74 F76 FANZETA

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Fan
variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U}

/-- a face with a point of its relative interior in the cone of a second face is a part of the second face -/
theorem carrier {E : Submodule ℝ U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) {l : ι → ℝ}
    (hl : ∀ a ∈ c, 0 < l a) (h : ∑ a ∈ c, l a • ρ a ∈ coneOf ρ c') : c ⊆ c' := by
  have h1 : ∑ a ∈ c, l a • ρ a ∈ coneOf ρ (c ∩ c') := by
    rw [← hF.2.2.2.1 _ hc _ hc']; exact ⟨⟨l, fun a ha => (hl a ha).le, rfl⟩, h⟩
  obtain ⟨m, -, hm⟩ := h1
  intro a ha
  by_contra hna
  have h2 : ∑ b ∈ c, l b • ρ b = ∑ b ∈ c, (if b ∈ c' then m b else 0) • ρ b := by
    rw [hm]
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  have h3 := ROTCM.eq_of (hF.2.2.1 _ hc) h2 ha
  rw [ite_eq_right hna] at h3
  exact (hl a ha).ne' h3

/-- the cone of a face that is listed by an injective map -/
theorem cone_image {κ : Type} [DecidableEq κ] (f : κ → ι) (hf : Function.Injective f) (J : Finset κ) (u : κ → U) (t : κ → ℝ) (ht : ∀ i, 0 < t i) (h : ∀ i, ρ (f i) = t i • u i) :
    coneOf ρ (J.image f) = {z | ∃ a : κ → ℝ, (∀ i ∈ J, 0 ≤ a i) ∧ z = ∑ i ∈ J, a i • u i} := by
  ext z
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun i => l (f i) * t i, fun i hi => mul_nonneg (hl _ (Finset.mem_image_of_mem _ hi)) (ht i).le, ?_⟩
    rw [Finset.sum_image hf.injOn]
    exact Finset.sum_congr rfl fun i _ => by rw [h, smul_smul]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Function.extend f (fun i => a i / t i) 0, fun x hx => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [hf.extend_apply]; exact div_nonneg (ha i hi) (ht i).le
    · rw [Finset.sum_image hf.injOn]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hf.extend_apply, h, smul_smul, div_mul_cancel₀ _ (ht i).ne']

theorem cone_mono {c c' : Finset ι} (h : c ⊆ c') : coneOf ρ c ⊆ coneOf ρ c' := by
  rintro z ⟨l, hl, rfl⟩
  refine ⟨fun a => if a ∈ c then l a else 0, fun a _ => ?_, ?_⟩
  · by_cases ha : a ∈ c
    · simp only [ha, ite_true]; exact hl a ha
    · simp only [ha, ite_false]; exact le_rfl
  · simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 h]

theorem cone_inj {E : Submodule ℝ U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ)
    (h : coneOf ρ c = coneOf ρ c') : c = c' := by
  have key : ∀ {c c' : Finset ι}, c ∈ Φ → c' ∈ Φ → coneOf ρ c = coneOf ρ c' → c ⊆ c' := fun {c c'} hc hc' h =>
    carrier hF hc hc' (l := fun _ => 1) (fun _ _ => one_pos) (h ▸ ⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩)
  exact Finset.Subset.antisymm (key hc hc' h) (key hc' hc h.symm)

end Fan

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem root_ne (i : B) : (simpleRoot i : B →₀ ℝ) ≠ -simpleRoot i := fun h => by
  have := DFunLike.congr_fun h i
  simp only [simpleRoot, Finsupp.single_eq_same, Finsupp.neg_apply] at this
  linarith

theorem root_inj {i j : B} (h : (simpleRoot i : B →₀ ℝ) = simpleRoot j) : i = j := Finsupp.single_left_injective one_ne_zero h

theorem root_ne' (i j : B) : (simpleRoot i : B →₀ ℝ) ≠ -simpleRoot j := fun h => by
  have h1 := DFunLike.congr_fun h i
  simp only [simpleRoot, Finsupp.single_eq_same, Finsupp.neg_apply, Finsupp.single_apply] at h1
  split_ifs at h1 <;> linarith

theorem base_inj (g : W) : Function.Injective (baseVtx cs χ g) := fun i j h => by
  have : -(simpleRoot i : B →₀ ℝ) = -simpleRoot j := congrArg (fun v : XiVtx B => v.vtx.root) h
  exact root_inj (neg_injective this)

theorem star_root (g : W) (e : B → Bool) (i : B) : (starVtx cs χ g e i).vtx.root = if e i then simpleRoot i else -simpleRoot i := rfl

theorem star_inj (g g' : W) (e e' : B → Bool) {i j : B} (h : starVtx cs χ g e i = starVtx cs χ g' e' j) : i = j ∧ e i = e' j := by
  have : (starVtx cs χ g e i).vtx.root = (starVtx cs χ g' e' j).vtx.root := by rw [h]
  rw [star_root, star_root] at this
  cases h1 : e i <;> cases h2 : e' j <;> rw [h1, h2] at this <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this
  · exact ⟨root_inj (neg_injective this), rfl⟩
  · exact absurd this.symm (root_ne' _ _)
  · exact absurd this (root_ne' _ _)
  · exact ⟨root_inj this, rfl⟩

theorem base_ne_star (g g' : W) (e : B → Bool) (i j : B) : baseVtx cs χ g i ≠ starVtx cs χ g' e j := fun h => by
  have h1 : -(simpleRoot i : B →₀ ℝ) = if e j then simpleRoot j else -simpleRoot j := congrArg (fun v : XiVtx B => v.vtx.root) h
  have h2 : χ.colour i = !χ.colour j := congrArg (fun v : XiVtx B => v.half) h
  by_cases h3 : e j = true
  · rw [ite_eq_left h3] at h1; exact root_ne' _ _ h1.symm
  · rw [ite_eq_right h3] at h1
    have := root_inj (neg_injective h1)
    subst this
    cases h4 : χ.colour i <;> rw [h4] at h2 <;> exact absurd h2 (by decide)

theorem starBase_eq (g : W) : starBase cs χ g = Finset.univ.image (baseVtx cs χ g) := by
  ext v
  simp only [starBase, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by simp [baseVtx, hi]⟩
    · exact ⟨i, by simp [baseVtx, hi]⟩
  · rintro ⟨i, rfl⟩
    cases h : χ.colour i
    · exact Or.inl ⟨i, h, by simp [baseVtx, h]⟩
    · exact Or.inr ⟨i, h, by simp [baseVtx, h]⟩

theorem starFacet_eq (g : W) (e : B → Bool) :
    starFacet cs χ g e = Finset.univ.image (Sum.elim (baseVtx cs χ g) (starVtx cs χ g e)) := by
  ext v
  simp only [starFacet, starCluster, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro (⟨a, ⟨i, rfl⟩, rfl⟩ | ⟨a, ⟨i, rfl⟩, rfl⟩)
    · cases h : χ.colour i
      · exact Or.inl ⟨i, by simp [baseVtx, h]⟩
      · exact Or.inr ⟨i, by simp [starVtx, h]⟩
    · cases h : χ.colour i
      · exact Or.inr ⟨i, by simp [starVtx, h]⟩
      · exact Or.inl ⟨i, by simp [baseVtx, h]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · cases h : χ.colour i
      · exact Or.inl ⟨_, ⟨i, rfl⟩, by simp [baseVtx, h]⟩
      · exact Or.inr ⟨_, ⟨i, rfl⟩, by simp [baseVtx, h]⟩
    · cases h : χ.colour i
      · exact Or.inr ⟨_, ⟨i, rfl⟩, by simp [starVtx, h]⟩
      · exact Or.inl ⟨_, ⟨i, rfl⟩, by simp [starVtx, h]⟩

theorem pairing {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (c : B → ℝ) (j : B) : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (∑ i, c i • ω i) = c j := by
  have hω' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  rw [map_sum]
  simp only [map_smul, hω', smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

include cs in
/-- a vector is the sum of the weights with its pairings as coefficients -/
theorem expand {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (x : B →₀ ℝ) : x = ∑ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) x • ω i := by
  rw [← sub_eq_zero]
  set y := x - ∑ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) x • ω i with hy
  have h1 : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) y = 0 := fun j => by rw [hy, map_sub, pairing hω, sub_self]
  have h2 : ∀ v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M v y = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
    | single j r =>
      have : (Finsupp.single j r : B →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
      rw [this, map_smul, LinearMap.smul_apply, h1, smul_zero]
  by_contra hne
  exact (F16.Glue.geometricForm_pos cs y hne).ne' (h2 y)

theorem zpw_eq (m : ℤ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : zpw χ m z = ROTCM.rotL B (m * (Real.pi / ((χ.order : ℝ) + 2))) z := rfl

theorem zpw_add (m n : ℤ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : zpw χ (m + n) z = zpw χ m (zpw χ n z) := by
  rw [zpw_eq, zpw_eq, zpw_eq, ← ROTCM.rotL_add]; congr 2; push_cast; ring

theorem zpw_zero (z : (B →₀ ℝ) × (B →₀ ℝ)) : zpw χ 0 z = z := by simp [zpw]

theorem zpw_one : zpw χ 1 = zmul χ := by funext z; simp [zpw, zmul]

theorem zpw_image (m n : ℤ) (K : Set ((B →₀ ℝ) × (B →₀ ℝ))) : zpw χ (m + n) '' K = zpw χ m '' (zpw χ n '' K) := by
  rw [Set.image_image]; exact Set.image_congr fun z _ => zpw_add cs χ m n z

theorem zpw_image_zero (K : Set ((B →₀ ℝ) × (B →₀ ℝ))) : zpw χ 0 '' K = K := by
  rw [Set.image_congr fun z _ => zpw_zero cs χ z]; simp

end

theorem unitProof_FANREAL : UNIT_FANREAL := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hS : XiStar cs χ ω k := F78.StarGlue.xiStar_glue cs hM χ ω hω k hk
  have hR : XiStarRays cs χ ω k := F80.Opt96.hx96 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ)
  have hfx : facets (Xi cs χ ω k) = xiFacets cs χ ω k := F76.XiBase.facets_xi cs χ ω k
  have hsf : ∀ g e, starFacet cs χ g e ∈ facets (Xi cs χ ω k) := fun g e => by rw [hfx]; exact ((hS g _).2 ⟨e, rfl⟩).1
  have hXi : ∀ {f}, f ∈ facets (Xi cs χ ω k) → f ∈ Xi cs χ ω k := fun h => (Finset.mem_filter.1 h).1
  have hbase : ∀ g e, starBase cs χ g ⊆ starFacet cs χ g e := fun g e => ((hS g _).2 ⟨e, rfl⟩).2
  have hbF : ∀ g (J : Finset B), J.image (baseVtx cs χ g) ∈ Xi cs χ ω k := fun g J =>
    hF.1.2 _ (hXi (hsf g fun _ => true)) _ ((Finset.image_subset_image (Finset.subset_univ J)).trans (starBase_eq cs χ g ▸ hbase g _))
  -- the rays of the base vertices
  have hbr : ∀ g i, ∃ t : ℝ, 0 < t ∧ xiRay χ k (baseVtx cs χ g i) = t • ((F16.CoxeterSystem.geometricRepresentation cs g (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) := fun g i => (hR g).1 i
  choose t ht hbr using hbr
  have hbc : ∀ g (J : Finset B), coneOf (xiRay χ k) (J.image (baseVtx cs χ g)) = chamberFace cs ω g J := fun g J => by
    rw [cone_image _ (base_inj cs χ g) J _ (t g) (ht g) (hbr g)]
    ext z
    refine exists_congr fun a => and_congr_right fun _ => ?_
    have : ∑ i ∈ J, a i • ((F16.CoxeterSystem.geometricRepresentation cs g (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) = (∑ i ∈ J, a i • F16.CoxeterSystem.geometricRepresentation cs g (ω i), 0) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; rfl
      · rw [Prod.snd_sum]; simp
    rw [this]
  -- a cone in the real space
  have hreal : ∀ f ∈ Xi cs χ ω k, coneOf (xiRay χ k) f ⊆ realPart B → ∃ (w : W) (J : Finset B), coneOf (xiRay χ k) f = chamberFace cs ω w J := by
    intro f hf hsub
    have hx : ∑ a ∈ f, (1 : ℝ) • xiRay χ k a ∈ coneOf (xiRay χ k) f := ⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩
    have hx2 := hsub hx
    set x := ∑ a ∈ f, (1 : ℝ) • xiRay χ k a with hxd
    obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs x.1
    set c : B → ℝ := fun i => F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs w x.1) with hc
    have hc0 : ∀ i, 0 ≤ c i := fun i => hw i
    have hx1 : x.1 = ∑ i, c i • F16.CoxeterSystem.geometricRepresentation cs w⁻¹ (ω i) := by
      have := congrArg (F16.CoxeterSystem.geometricRepresentation cs w⁻¹) (expand cs hω (F16.CoxeterSystem.geometricRepresentation cs w x.1))
      rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at this
      rw [this]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    let J := Finset.univ.filter fun i => 0 < c i
    have hx3 : x = ∑ i ∈ J, c i • ((F16.CoxeterSystem.geometricRepresentation cs w⁻¹ (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) := by
      refine Prod.ext ?_ ?_
      · rw [hx1, Prod.fst_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : 0 < c i
        · rw [ite_eq_left h]; rfl
        · rw [ite_eq_right h, le_antisymm (not_lt.1 h) (hc0 i), zero_smul]
      · refine Eq.trans (show x.2 = 0 from hx2) ?_
        rw [Prod.snd_sum]; simp
    have hx4 : x = ∑ v ∈ J.image (baseVtx cs χ w⁻¹), Function.extend (baseVtx cs χ w⁻¹) (fun i => c i / t w⁻¹ i) 0 v • xiRay χ k v := by
      rw [Finset.sum_image (base_inj cs χ _).injOn, hx3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(base_inj cs χ _).extend_apply, hbr, smul_smul, div_mul_cancel₀ _ (ht _ i).ne']
    have e1 : f ⊆ J.image (baseVtx cs χ w⁻¹) := by
      refine carrier hF hf (hbF _ J) (l := fun _ => 1) (fun _ _ => one_pos) ?_
      rw [hbc, ← hxd]
      refine ⟨c, fun i _ => hc0 i, ?_⟩
      rw [hx3]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; rfl
      · rw [Prod.snd_sum]; simp
    have e2 : J.image (baseVtx cs χ w⁻¹) ⊆ f := by
      refine carrier hF (hbF _ J) hf (l := Function.extend (baseVtx cs χ w⁻¹) (fun i => c i / t w⁻¹ i) 0) (fun v hv => ?_) (hx4 ▸ hx)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      rw [(base_inj cs χ _).extend_apply]
      exact div_pos (Finset.mem_filter.1 hi).2 (ht _ i)
    exact ⟨w⁻¹, J, by rw [Finset.Subset.antisymm e1 e2, hbc]⟩
  -- the powers of `ζ` permute the cones
  have hz1 : (fun K => zpw χ 1 '' K) '' cones cs χ ω k = cones cs χ ω k := by
    rw [zpw_one]; exact (unitProof_FANZETA B W M cs hM χ ω hω k hk).1.2.1
  have hz2 : ∀ K ∈ cones cs χ ω k, zpw χ (-1) '' K ∈ cones cs χ ω k := fun K hK => by
    rw [← hz1] at hK
    obtain ⟨K', hK', rfl⟩ := hK
    change zpw χ (-1) '' (zpw χ 1 '' K') ∈ _
    rw [← zpw_image, neg_add_cancel, zpw_image_zero]; exact hK'
  have hz : ∀ (m : ℤ), ∀ K ∈ cones cs χ ω k, zpw χ m '' K ∈ cones cs χ ω k := fun m => by
    induction m using Int.induction_on with
    | zero => intro K hK; rw [zpw_image_zero]; exact hK
    | succ n ih => intro K hK; rw [add_comm, zpw_image, ← hz1]; exact ⟨_, ih K hK, rfl⟩
    | pred n ih => intro K hK; rw [sub_eq_add_neg, add_comm, zpw_image]; exact hz2 _ (ih K hK)
  have hh : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  refine ⟨fun c hc => ?_, fun m => ?_, fun v hv => ?_, fun m m' h0 h1 h2 => ?_⟩
  · -- the star of a point of the open chamber
    have hsr := (hR 1).2.1
    have hp0 : (∑ i, c i • ω i, (0 : B →₀ ℝ)) = ∑ v ∈ Finset.univ.image (baseVtx cs χ 1), Function.extend (baseVtx cs χ 1) (fun i => c i / t 1 i) 0 v • xiRay χ k v := by
      rw [Finset.sum_image (base_inj cs χ _).injOn]
      have : ∀ i, Function.extend (baseVtx cs χ 1) (fun i => c i / t 1 i) 0 (baseVtx cs χ 1 i) • xiRay χ k (baseVtx cs χ 1 i) = ((c i • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) := fun i => by
        rw [(base_inj cs χ _).extend_apply, hbr, smul_smul, div_mul_cancel₀ _ (ht _ i).ne', F16.Glue.geometricRepresentation_one_apply, Prod.smul_mk, smul_zero]
      rw [Finset.sum_congr rfl fun i _ => this i]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
      · rw [Prod.snd_sum]; simp
    have hiff : ∀ f ∈ facets (Xi cs χ ω k), ((∑ i, c i • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (xiRay χ k) f ↔ ∃ e, f = starFacet cs χ 1 e := by
      intro f hf
      constructor
      · intro h
        refine (hS 1 f).1 ⟨hfx ▸ hf, ?_⟩
        rw [starBase_eq]
        refine carrier hF (hbF 1 Finset.univ) (hXi hf) (l := Function.extend (baseVtx cs χ 1) (fun i => c i / t 1 i) 0) (fun v hv => ?_) (hp0 ▸ h)
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
        rw [(base_inj cs χ _).extend_apply]
        exact div_pos (hc i) (ht _ i)
      · rintro ⟨e, rfl⟩
        refine cone_mono (starBase_eq cs χ 1 ▸ hbase 1 e) ?_
        rw [hbc]
        exact ⟨c, fun i _ => (hc i).le, by simp only [F16.Glue.geometricRepresentation_one_apply]⟩
    have hsec : ∀ e : B → Bool, coneOf (xiRay χ k) (starFacet cs χ 1 fun i => if e i then χ.colour i else !χ.colour i) = sectorCone χ ω e := by
      intro e
      have h1 := hsr fun i => if e i then χ.colour i else !χ.colour i
      choose s hs hsr' using h1
      rw [starFacet_eq, cone_image (κ := B ⊕ B) _ ?_ Finset.univ (Sum.elim (fun i => ((ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ))) (fun i => zpw χ (if e i then 1 else -1) (ω i, 0)))
        (Sum.elim (t 1) s) ?_ ?_]
      · ext z
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨fun i => a (Sum.inl i), fun i => a (Sum.inr i), fun i => ha _ (Finset.mem_univ _), fun i => ha _ (Finset.mem_univ _), ?_⟩
          rw [Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl
        · rintro ⟨a, b, ha, hb, rfl⟩
          refine ⟨Sum.elim a b, fun i _ => ?_, ?_⟩
          · rcases i with i | i
            · exact ha i
            · exact hb i
          · rw [Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl
      · intro x y h
        rcases x with i | i <;> rcases y with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
        · exact congrArg _ (base_inj cs χ 1 h)
        · exact absurd h (base_ne_star cs χ _ _ _ _ _)
        · exact absurd h.symm (base_ne_star cs χ _ _ _ _ _)
        · exact congrArg _ (star_inj cs χ _ _ _ _ h).1
      · rintro (i | i)
        · exact ht 1 i
        · exact hs i
      · rintro (i | i)
        · have := hbr 1 i
          rw [F16.Glue.geometricRepresentation_one_apply] at this
          exact this
        · refine (hsr' i).trans ?_
          simp only [Sum.elim_inr]
          congr 1
          rw [F16.Glue.geometricRepresentation_one_apply]
          cases h : e i <;> cases h' : χ.colour i <;> simp [zpw, Real.cos_neg, Real.sin_neg]
    have hsurj : ∀ e : B → Bool, ∃ e' : B → Bool, e = fun i => if e' i then χ.colour i else !χ.colour i := fun e =>
      ⟨fun i => decide (e i = χ.colour i), by funext i; cases h : e i <;> cases h' : χ.colour i <;> simp [h, h']⟩
    have hset : {K | (∃ f ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) f) ∧ ((∑ i, c i • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ K} = {K | ∃ e : B → Bool, K = sectorCone χ ω e} := by
      ext K
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, h⟩
        obtain ⟨e, rfl⟩ := (hiff f hf).1 h
        obtain ⟨e', he'⟩ := hsurj e
        exact ⟨e', by rw [he', hsec]⟩
      · rintro ⟨e, rfl⟩
        exact ⟨⟨_, hsf 1 _, (hsec e).symm⟩, by rw [← hsec]; exact (hiff _ (hsf 1 _)).2 ⟨_, rfl⟩⟩
    refine ⟨hset, ?_⟩
    rw [hset]
    have hinj : Function.Injective (sectorCone χ ω) := by
      intro e e' h
      rw [← hsec, ← hsec] at h
      have h1 := cone_inj hF (hXi (hsf 1 _)) (hXi (hsf 1 _)) h
      funext i
      have h2 : starVtx cs χ 1 (fun i => if e i then χ.colour i else !χ.colour i) i ∈ starFacet cs χ 1 fun i => if e' i then χ.colour i else !χ.colour i := by
        rw [← h1, starFacet_eq]; exact Finset.mem_image.2 ⟨Sum.inr i, Finset.mem_univ _, rfl⟩
      rw [starFacet_eq] at h2
      obtain ⟨j | j, -, h3⟩ := Finset.mem_image.1 h2
      · exact absurd h3 (base_ne_star cs χ _ _ _ _ _)
      · simp only [Sum.elim_inr] at h3
        obtain ⟨rfl, h4⟩ := star_inj cs χ _ _ _ _ h3
        revert h4
        cases e j <;> cases e' j <;> cases χ.colour j <;> simp
    have : {K | ∃ e : B → Bool, K = sectorCone χ ω e} = Set.range (sectorCone χ ω) := by
      ext K; exact ⟨fun ⟨e, h⟩ => ⟨e, h.symm⟩, fun ⟨e, h⟩ => ⟨e, h.symm⟩⟩
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
  · ext K
    constructor
    · rintro ⟨hK, hsub⟩
      obtain ⟨f, hf, hfK⟩ := hz (-m) K hK
      have h1 : coneOf (xiRay χ k) f ⊆ realPart B := by
        rw [← hfK]
        rintro _ ⟨z, hz', rfl⟩
        obtain ⟨y, hy, rfl⟩ := hsub hz'
        rw [← zpw_add, neg_add_cancel, zpw_zero]; exact hy
      obtain ⟨w, J, h2⟩ := hreal f hf h1
      refine ⟨w, J, ?_⟩
      rw [← h2, ← hfK, ← zpw_image, add_neg_cancel, zpw_image_zero]
    · rintro ⟨w, J, rfl⟩
      refine ⟨hz m _ ⟨_, hbF w J, (hbc w J).symm⟩, Set.image_mono ?_⟩
      rintro _ ⟨a, -, rfl⟩
      rfl
  · -- the ray of a vertex
    obtain ⟨n, hn⟩ : ∃ n : ℕ, xiAngle χ k v = n * (Real.pi / ((χ.order : ℝ) + 2)) := by
      refine ⟨(k v.vtx.root).val + (if v.half then 1 else 0), ?_⟩
      unfold xiAngle; push_cast; ring
    have hray : ∀ l : ℝ, l • xiRay χ k v = zpw χ n (l • v.vtx.pt, 0) := fun l => by
      unfold xiRay zpw
      rw [hn]
      simp [smul_smul, mul_comm]
    have hm := Nat.div_add_mod n (χ.order + 2)
    refine ⟨((n % (χ.order + 2) : ℕ) : ℤ), by positivity, by have := Nat.mod_lt n (show 0 < χ.order + 2 by omega); omega, ?_⟩
    rintro _ ⟨l, -, rfl⟩
    rw [Finset.sum_singleton, hray]
    have hsgn : ∀ q : ℕ, ∀ y : B →₀ ℝ, zpw χ ((q * (χ.order + 2) : ℕ) : ℤ) (y, 0) = ((-1 : ℝ) ^ q • y, 0) := fun q y => by
      have : (((q * (χ.order + 2) : ℕ) : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) = q * Real.pi := by push_cast; field_simp
      unfold zpw
      rw [this, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      simp
    refine ⟨((-1 : ℝ) ^ (n / (χ.order + 2)) • (l v • v.vtx.pt), 0), rfl, ?_⟩
    rw [← hsgn, ← zpw_add]
    congr 1
    have : n % (χ.order + 2) + n / (χ.order + 2) * (χ.order + 2) = n := by rw [mul_comm]; omega
    exact_mod_cast this
  · -- two of the real spaces
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
      have h3 : y = zpw χ (-(m' - m)) x := by
        have := congrArg (zpw χ (-m')) he
        rw [← zpw_add, ← zpw_add, neg_add_cancel, zpw_zero] at this
        rw [this]; congr 1; ring
      have hx' : x.2 = 0 := hx
      have hy' : y.2 = 0 := hy
      rw [h3] at hy'
      simp only [zpw, hx', smul_zero, add_zero] at hy'
      have hd : (0 : ℝ) < ((m' - m : ℤ) : ℝ) := by exact_mod_cast sub_pos.2 h1
      have hd2 : ((m' - m : ℤ) : ℝ) < (χ.order : ℝ) + 2 := by
        have : m' - m < (χ.order : ℤ) + 2 := by omega
        exact_mod_cast this
      have hs : 0 < Real.sin (((m' - m : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2))) := by
        refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hd (div_pos Real.pi_pos hh)) ?_
        rw [mul_div_assoc', div_lt_iff₀ hh, mul_comm]
        exact mul_lt_mul_of_pos_left hd2 Real.pi_pos
      have hx1 : x.1 = 0 := by
        rcases smul_eq_zero.1 hy' with h | h
        · rw [Int.cast_neg, neg_mul, Real.sin_neg, neg_eq_zero] at h; exact absurd h hs.ne'
        · exact h
      have : x = 0 := Prod.ext hx1 hx'
      rw [this, zpw_eq, map_zero]; rfl
    · rintro rfl
      exact ⟨⟨0, rfl, by rw [zpw_eq, map_zero]⟩, ⟨0, rfl, by rw [zpw_eq, map_zero]⟩⟩

end FANREAL
