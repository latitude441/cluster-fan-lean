/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanreal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

namespace FANCOMP

open F1 F16 F74 FANZETA FANREAL

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The vertex set `f` has `2n` vertices with different vectors, and these vectors are the `ω_i` and the `ζ^(e_i) ω_i`, where `e_i = 1` for `e i = true` and `e_i = -1` for
`e i = false`. The printed `ω_i` is `(1/2) • ω i`. -/
def Sg (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (f : Finset (XiVtx B)) (e : B → Bool) : Prop :=
  f.card = 2 * Fintype.card B ∧ Set.InjOn (xiRay χ k) f ∧
    xiRay χ k '' f = (Set.range fun i => (((1 / 2 : ℝ) • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ))) ∪ Set.range fun i => zpw χ (if e i then 1 else -1) ((1 / 2 : ℝ) • ω i, 0)

end Defs

/-- Proposition 11.23 at `m = 1`.

Statement. Let `f` be the set of the vertices of a cone of the doubled cluster fan, and `P = ∑_(v ∈ f) c_v ρ(v)` with all `c_v ≥ 0`. If `P` is in the real space `V`, then the vector `ρ(v)` is
in `V` for each `v ∈ f` with `c_v > 0`.

Hand proof. Let `g` be the set of the `v ∈ f` with `c_v > 0`. It is the vertex set of a face, and `P` is in the relative interior of its cone. The real part of `P` lies in a closed
chamber `w C`, so `P` is in the cone in `V` that is spanned by the `w ω_i`. By the theorem on the real points of the fan (`FANREAL.UNIT_FANREAL`, clause (2) for the power `0` of `ζ`) this cone is a cone `f'` of the fan. Two cones of a complete fan meet in the cone of
their common vertices, and the coefficients of a point in a simplicial cone are unique. So `g ⊆ f'`, and all vectors of `f'` are in `V`.

Fidelity. `Xi` is the complex of the doubled cluster fan, `xiRay` gives the vectors `ρ_1(v)` (first copy) and `ρ_2(v)` (second copy), and `V` is `{z | z.2 = 0}`. In the text `f` is the vertex set of
a maximal cone, given by a linked pair `(A, A')`: the coefficients on the first copy are the `λ_v` and those on the second copy are the `μ_v`. Here `f` is any cone, so the maximal cones are
included. The text at `m ≥ 2` does not use completeness in its proof; this proof at `m = 1` uses the completeness theorem. -/
def REALPTS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ f ∈ Xi cs χ ω k, ∀ c : XiVtx B → ℝ, (∀ v ∈ f, 0 ≤ c v) → (∑ v ∈ f, c v • xiRay χ k v).2 = 0 → ∀ v ∈ f, 0 < c v → (xiRay χ k v).2 = 0

/-- Lemma 11.25 at `m = 1`, with the converse.

Statement. (1) Let `p = ∑ c_i ω_i` with all `c_i > 0`, and let `p` be in a maximal cone. Then there are signs `e_i` such that the `2n` vectors of this cone are the `ω_i` and the `ζ^(e_i) ω_i`.
(2) For given signs there is at most one maximal cone, as a set of vertices, with these vectors. (3) For each family of signs there is such a maximal cone, and it contains `p`. So exactly `2^n`
maximal cones contain `p`.

Hand proof. By completeness and the star theorem of the fan, the maximal cones that contain `p` are those that contain the face of the `ω_i`, and these are the explicit sets with the vertices over `-α_i`
that give the `ω_i`, and for each `i` one more vertex over `α_i` or `-α_i`. Their vectors are positive multiples of `ω_i` and of `ζ^(± 1) ω_i`. The multiples are `1`: the vectors of the labels
`± α_i` at the frame of the identity are `± ω_i`, as `x_(-α_i) = c_0 ω_i` for a white node and `x_(-α_i) = -ω_i` for a black node, and `x_(-v) = -x_v`. For (2), if `f` and `f'` have the same vectors, then the vector of each
`v ∈ f` is in the cone of `f'`, and the face `{v}` is contained in `f'` because the fan is complete; so `f ⊆ f'`, and conversely.

Fidelity. This has the form of the clause `MSTAR` of the theorem for `m ≥ 2`. A maximal cone of the text is a linked pair of facets `(A, A')`; here it is the vertex set `f`, the union of the
vertices of `A` in the first copy and of `A'` in the second copy, so `f` determines `(A, A')`. The scalar `1/2` comes from the normalisation `⟨α, α⟩ = 1` of `ω`. Clause (3) is more than the text of 11.25 says. -/
def STAR1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      (∀ c : B → ℝ, (∀ i, 0 < c i) → ∀ f ∈ facets (Xi cs χ ω k), ((∑ i, c i • (1 / 2 : ℝ) • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (xiRay χ k) f → ∃ e, Sg χ ω k f e) ∧
      (∀ f ∈ facets (Xi cs χ ω k), ∀ f' ∈ facets (Xi cs χ ω k), ∀ e, Sg χ ω k f e → Sg χ ω k f' e → f = f') ∧
      ∀ e : B → Bool, ∃ f ∈ facets (Xi cs χ ω k), Sg χ ω k f e ∧
        ∀ c : B → ℝ, (∀ i, 0 < c i) → ((∑ i, c i • (1 / 2 : ℝ) • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (xiRay χ k) f

/-- Proposition 11.23 and Lemma 11.25 at `m = 1`, for every finite irreducible Coxeter system, both colourings, the fundamental weights and every decoration `k` (the exponents of the powers of `ζ` in the
vectors). The hand proof and the fidelity statement stand at each clause. -/
def UNIT_FANCOMP : Prop := REALPTS ∧ STAR1

end FANCOMP

namespace FANCOMP

open F1 F16 F74 F76 FANZETA FANREAL

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

theorem p_real : REALPTS := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk f hf c hc h0 v hv hcv
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hV := (FANREAL.unitProof_FANREAL B W M cs hM χ ω hω k hk).2.1 0
  set p := ∑ v ∈ f, c v • xiRay χ k v with hp
  obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs p.1
  have hch : p ∈ chamberFace cs ω w⁻¹ Finset.univ := by
    refine ⟨fun i => F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs w p.1), fun i _ => hw i, Prod.ext ?_ h0⟩
    have := congrArg (F16.CoxeterSystem.geometricRepresentation cs w⁻¹) (expand cs hω (F16.CoxeterSystem.geometricRepresentation cs w p.1))
    rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at this
    refine this.trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  have h1 : chamberFace cs ω w⁻¹ Finset.univ ∈ {K | K ∈ cones cs χ ω k ∧ K ⊆ zpw χ 0 '' realPart B} := by
    rw [hV]; exact ⟨w⁻¹, Finset.univ, (zpw_image_zero cs χ _).symm⟩
  obtain ⟨⟨f', hf', e⟩, h2⟩ := h1
  rw [zpw_image_zero cs χ] at h2
  let g := f.filter fun v => 0 < c v
  have hg : g ∈ Xi cs χ ω k := hF.1.2 _ hf _ (Finset.filter_subset _ _)
  have hpg : p = ∑ v ∈ g, c v • xiRay χ k v := by
    rw [hp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    by_cases h : 0 < c u
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, le_antisymm (not_lt.1 h) (hc u hu), zero_smul]
  have h3 : g ⊆ f' := carrier hF hg hf' (l := c) (fun a ha => (Finset.mem_filter.1 ha).2) (by rw [← hpg, ← e]; exact hch)
  have h4 : xiRay χ k v ∈ coneOf (xiRay χ k) f' := cone_mono (Finset.singleton_subset_iff.2 (h3 (Finset.mem_filter.2 ⟨hv, hcv⟩))) ⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩
  exact h2 (e ▸ h4)

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the weight vector of `-α_i` in the frame of the identity is `ω_i` or `-ω_i` -/
theorem pt_neg {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i : B) :
    F16.CoxeterSystem.geometricRepresentation cs (1 * χ.prod false) (xv χ (-simpleRoot i)) = (1 / 2 : ℝ) • ω i ∨
    F16.CoxeterSystem.geometricRepresentation cs (1 * χ.prod false) (xv χ (-simpleRoot i)) = -((1 / 2 : ℝ) • ω i) := by
  rw [one_mul]
  cases h : χ.colour i
  · left
    have h1 : xv χ (-simpleRoot i) = (1 / 2 : ℝ) • F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) := F20.VecApi.xv_negSimple_white' cs ⟨χ.colour, χ.comm⟩ ω hω i h
    have h2 := F20.VecApi.prod_prod_apply cs ⟨χ.colour, χ.comm⟩ false (ω i)
    rw [h1, map_smul]; exact congrArg _ h2
  · right
    have h1 : xv χ (-simpleRoot i) = -((1 / 2 : ℝ) • ω i) := F20.VecApi.xv_negSimple_black' cs ⟨χ.colour, χ.comm⟩ ω hω i h
    have h2 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) = ω i := F20.VecApi.prod_omega_other cs ⟨χ.colour, χ.comm⟩ ω hω i false (by change χ.colour i ≠ false; rw [h]; decide)
    rw [h1, map_neg, map_smul, h2]

theorem pt_any {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i : B) (b : Bool) :
    F16.CoxeterSystem.geometricRepresentation cs (1 * χ.prod false) (xv χ (if b then simpleRoot i else -simpleRoot i)) = (1 / 2 : ℝ) • ω i ∨
    F16.CoxeterSystem.geometricRepresentation cs (1 * χ.prod false) (xv χ (if b then simpleRoot i else -simpleRoot i)) = -((1 / 2 : ℝ) • ω i) := by
  cases b
  · exact pt_neg cs χ hω i
  · have h := pt_neg cs χ hω i
    rw [F47.OptApi.xv_neg, map_neg] at h
    change F16.CoxeterSystem.geometricRepresentation cs (1 * χ.prod false) (xv χ (simpleRoot i)) = _ ∨ F16.CoxeterSystem.geometricRepresentation cs (1 * χ.prod false) (xv χ (simpleRoot i)) = _
    rcases h with h | h
    · right; rw [← h, neg_neg]
    · left; exact neg_injective h

/-- a rotated vector `± u/2` that is a positive multiple of a rotated vector `u` is a half of it -/
theorem half_ray {u y : B →₀ ℝ} (hu : u ≠ 0) (hy : y = (1 / 2 : ℝ) • u ∨ y = -((1 / 2 : ℝ) • u)) {a b s : ℝ} (hs : 0 < s)
    (h : ((Real.cos a • y, Real.sin a • y) : (B →₀ ℝ) × (B →₀ ℝ)) = s • (Real.cos b • u, Real.sin b • u)) : s = 1 / 2 := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, r ^ 2 = 1 / 4 ∧ y = r • u := by
    rcases hy with rfl | rfl
    · exact ⟨1 / 2, by norm_num, rfl⟩
    · exact ⟨-(1 / 2), by norm_num, by rw [neg_smul]⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.smul_mk, smul_smul] at h1 h2
  have h1 := smul_left_injective ℝ hu h1
  have h2 := smul_left_injective ℝ hu h2
  have h3 : s ^ 2 = 1 / 4 := by
    have e1 := Real.sin_sq_add_cos_sq a
    have e2 := Real.sin_sq_add_cos_sq b
    calc s ^ 2 = (s * Real.cos b) ^ 2 + (s * Real.sin b) ^ 2 := by linear_combination (-s ^ 2) * e2
      _ = (Real.cos a * r) ^ 2 + (Real.sin a * r) ^ 2 := by rw [h1, h2]
      _ = 1 / 4 := by linear_combination r ^ 2 * e1 + hr
  nlinarith
end

theorem p_star : STAR1 := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hS : XiStar cs χ ω k := F78.StarGlue.xiStar_glue cs hM χ ω hω k hk
  have hR : XiStarRays cs χ ω k := F80.Opt96.hx96 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ)
  have hfx : facets (Xi cs χ ω k) = xiFacets cs χ ω k := F76.XiBase.facets_xi cs χ ω k
  have hsf : ∀ e, starFacet cs χ 1 e ∈ facets (Xi cs χ ω k) := fun e => by rw [hfx]; exact ((hS 1 _).2 ⟨e, rfl⟩).1
  have hXi : ∀ {f}, f ∈ facets (Xi cs χ ω k) → f ∈ Xi cs χ ω k := fun h => (Finset.mem_filter.1 h).1
  have hbase : ∀ e, starBase cs χ 1 ⊆ starFacet cs χ 1 e := fun e => ((hS 1 _).2 ⟨e, rfl⟩).2
  have hbF : Finset.univ.image (baseVtx cs χ 1) ∈ Xi cs χ ω k := hF.1.2 _ (hXi (hsf fun _ => true)) _ (starBase_eq cs χ 1 ▸ hbase _)
  have hω0 : ∀ i, ω i ≠ 0 := fun i h => by
    have := hω i i
    rw [h, map_zero, ite_eq_left rfl] at this; exact zero_ne_one this
  -- the exact vectors
  have hb : ∀ i, xiRay χ k (baseVtx cs χ 1 i) = ((1 / 2 : ℝ) • ω i, 0) := fun i => by
    obtain ⟨t, ht, h⟩ := (hR 1).1 i
    rw [F16.Glue.geometricRepresentation_one_apply] at h
    have h2 : t = 1 / 2 := by
      refine half_ray (hω0 i) (pt_neg cs χ hω i) (a := xiAngle χ k (baseVtx cs χ 1 i)) (b := 0) ht ?_
      rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul]; exact h
    rw [h, h2, Prod.smul_mk, smul_zero]
  have hs : ∀ (e : B → Bool) i, xiRay χ k (starVtx cs χ 1 (fun i => if e i then χ.colour i else !χ.colour i) i) = zpw χ (if e i then 1 else -1) ((1 / 2 : ℝ) • ω i, 0) := fun e i => by
    obtain ⟨t, ht, h⟩ := (hR 1).2.1 (fun i => if e i then χ.colour i else !χ.colour i) i
    rw [F16.Glue.geometricRepresentation_one_apply] at h
    have h3 : ((Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • ω i, (if (if e i then χ.colour i else !χ.colour i) = χ.colour i then Real.sin (Real.pi / ((χ.order : ℝ) + 2)) else
        -Real.sin (Real.pi / ((χ.order : ℝ) + 2))) • ω i) : (B →₀ ℝ) × (B →₀ ℝ)) =
        (Real.cos (((if e i then 1 else -1 : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2))) • ω i, Real.sin (((if e i then 1 else -1 : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2))) • ω i) := by
      cases h : e i <;> cases h' : χ.colour i <;> simp [Real.cos_neg, Real.sin_neg]
    have h := h.trans (congrArg (fun z => t • z) h3)
    have h2 : t = 1 / 2 := half_ray (hω0 i) (pt_any cs χ hω i _) ht h
    rw [h, h2]
    unfold zpw
    simp only [smul_zero, sub_zero, add_zero, Prod.smul_mk]
    rw [smul_comm (1 / 2 : ℝ), smul_comm (1 / 2 : ℝ)]
  have hSg : ∀ e, Sg χ ω k (starFacet cs χ 1 fun i => if e i then χ.colour i else !χ.colour i) e := fun e => by
    have hinj : Function.Injective (Sum.elim (baseVtx cs χ 1) (starVtx cs χ 1 fun i => if e i then χ.colour i else !χ.colour i)) := by
      intro x y h
      rcases x with i | i <;> rcases y with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg _ (base_inj cs χ 1 h)
      · exact absurd h (base_ne_star cs χ _ _ _ _ _)
      · exact absurd h.symm (base_ne_star cs χ _ _ _ _ _)
      · exact congrArg _ (star_inj cs χ _ _ _ _ h).1
    refine ⟨?_, ?_, ?_⟩
    · rw [starFacet_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum, two_mul]
    · intro u hu v hv h
      exact congrArg Subtype.val ((hF.2.2.1 _ (hXi (hsf _))).injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) h)
    · rw [starFacet_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
      ext z
      constructor
      · rintro ⟨i | i, rfl⟩
        · exact Or.inl ⟨i, (hb i).symm⟩
        · exact Or.inr ⟨i, (hs e i).symm⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨Sum.inl i, hb i⟩
        · exact ⟨Sum.inr i, hs e i⟩
  have hp0 : ∀ c : B → ℝ, (∑ i, c i • (1 / 2 : ℝ) • ω i, (0 : B →₀ ℝ)) = ∑ v ∈ Finset.univ.image (baseVtx cs χ 1), Function.extend (baseVtx cs χ 1) c 0 v • xiRay χ k v := fun c => by
    rw [Finset.sum_image (base_inj cs χ _).injOn]
    have : ∀ i, Function.extend (baseVtx cs χ 1) c 0 (baseVtx cs χ 1 i) • xiRay χ k (baseVtx cs χ 1 i) = ((c i • (1 / 2 : ℝ) • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) := fun i => by
      rw [(base_inj cs χ _).extend_apply, hb, Prod.smul_mk, smul_zero]
    rw [Finset.sum_congr rfl fun i _ => this i]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]; simp
  have hpos : ∀ c : B → ℝ, (∀ i, 0 < c i) → ∀ v ∈ Finset.univ.image (baseVtx cs χ 1), 0 < Function.extend (baseVtx cs χ 1) c 0 v := fun c hc v hv => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    rw [(base_inj cs χ _).extend_apply]; exact hc i
  refine ⟨fun c hc f hf h => ?_, fun f hf f' hf' e h h' => ?_, fun e => ⟨_, hsf _, hSg e, fun c hc => ?_⟩⟩
  · obtain ⟨e', rfl⟩ := (hS 1 f).1 ⟨hfx ▸ hf, by rw [starBase_eq]; exact carrier hF hbF (hXi hf) (hpos c hc) (hp0 c ▸ h)⟩
    refine ⟨fun i => decide (e' i = χ.colour i), ?_⟩
    have : e' = fun i => if decide (e' i = χ.colour i) then χ.colour i else !χ.colour i := by
      funext i; cases h : e' i <;> cases h' : χ.colour i <;> simp
    have h1 := hSg fun i => decide (e' i = χ.colour i)
    rw [← this] at h1; exact h1
  · have key : ∀ {f f'}, f ∈ facets (Xi cs χ ω k) → f' ∈ facets (Xi cs χ ω k) → Sg χ ω k f e → Sg χ ω k f' e → f ⊆ f' := fun {f f'} hf hf' h h' v hv => by
      have h1 : xiRay χ k v ∈ xiRay χ k '' (f' : Set (XiVtx B)) := by rw [h'.2.2, ← h.2.2]; exact ⟨v, hv, rfl⟩
      obtain ⟨u, hu, h2⟩ := h1
      have h3 : ({v} : Finset (XiVtx B)) ⊆ f' := by
        refine carrier hF (hF.1.2 _ (hXi hf) _ (Finset.singleton_subset_iff.2 hv)) (hXi hf') (l := fun _ => 1) (fun _ _ => one_pos) ?_
        rw [Finset.sum_singleton, one_smul, ← h2]
        exact cone_mono (Finset.singleton_subset_iff.2 hu) ⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩
      exact Finset.singleton_subset_iff.1 h3
    exact Finset.Subset.antisymm (key hf hf' h h') (key hf' hf h' h)
  · refine cone_mono (starBase_eq cs χ 1 ▸ hbase _) ?_
    rw [hp0 c]
    exact ⟨_, fun v hv => (hpos c hc v hv).le, rfl⟩

theorem unitProof_FANCOMP : UNIT_FANCOMP := ⟨p_real, p_star⟩

end FANCOMP
