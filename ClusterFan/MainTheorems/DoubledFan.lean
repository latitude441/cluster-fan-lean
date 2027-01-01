/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.MainTheorems.Maps
public import ClusterFan.MainTheorems.SignLaw
public import Library.Steps.Fanjoin
public import Library.Steps.Fancount
public import Library.Steps.Fanlink
public import Library.Steps.Fanzeta
public import Library.Steps.Fanplace
public import Library.Steps.Fusslink
public import Library.Steps.P4r61
public import Library.Steps.Viii11j

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem B of the fan paper

=== HAND PROOF
The proof uses `FANCOUNT.unitProof_FANCOUNT` (`ClusterFan.Theorem_B_a`), `FANLINK.unitProof_FANLINK` (`ClusterFan.Theorem_B_c`) and `FANZETA.unitProof_FANZETA` (`ClusterFan.Theorem_B_d`).
`linked_iff`: the printed definition of a linked pair (places `x`, `x'` with `-1 ≤ t_{x'} - t_x ≤ h + 1` and one element `g` of `W`) agrees with the relation of the library. The library writes the points with
`c_0 λ_b`, so `g` changes to `g c_0`; `FANLINK` says that the relation does not depend on the choice of the lifts in the window. `cone_pair` and `fan_eq`: so the cone of a linked pair of facets is the cone of
a facet of the library fan, and the set of all faces of such cones is the set of all cones of the library fan; here a face of a simplicial cone is the cone of a subset of its rays. `isFan_cones`: the cones of a complete
fan with an index set of rays satisfy the printed axioms. `max_cones`: different index sets give different cones, so the maximal cones are the cones of the facets, and their number is `|W| Cat(W)²`. The clauses on the
rays, the clause (2) and the clause (3) are the clauses of the library theorems for the same set of cones.

=== FIDELITY
`sol_B` proves the whole of `Challenge.Theorem_B`: the printed parts (1), (2) and (3), for the fan of the printed Definitions 1.1 and 1.2.
-/

namespace ClusterFan.MainTheorems

open F1 F16 F74 F18 ClusterFan.Challenge

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section
variable {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)}

theorem hull_cone (c : Finset ι) : hull (r '' (c : Set ι)) = F74.coneOf r c := (VIII11J.coneOf_cone (r := r) c).symm

theorem face_cone (h : F74.IsCompleteFan ⊤ r Φ) {c : Finset ι} (hc : c ∈ Φ) (σ : Set U) : VIII11M.IsFaceOf σ (F74.coneOf r c) ↔ ∃ c' ⊆ c, σ = F74.coneOf r c' :=
  VIII1STEP.faces_cone (h.2.2.1 c hc) σ

/-- the set of the cones of a complete simplicial fan with an index set of rays -/
theorem isFan_cones (h : F74.IsCompleteFan ⊤ r Φ) : IsCompleteSimplicialFan {K | ∃ c ∈ Φ, K = F74.coneOf r c} := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (Φ.finite_toSet.image fun c => F74.coneOf r c).subset ?_
    rintro K ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  · rintro K ⟨c, hc, rfl⟩
    have hli := h.2.2.1 c hc
    refine ⟨c.image r, ?_, by rw [Finset.coe_image, hull_cone]⟩
    have h1 : LinearIndependent ℝ (fun x : Set.range (fun a : c => r a) => (x : U)) := hli.linearIndepOn_id
    have h2 : ((c.image r : Finset U) : Set U) = Set.range fun a : c => r a := by ext x; simp
    have h3 : LinearIndepOn ℝ (id : U → U) ((c.image r : Finset U) : Set U) := by rw [h2]; exact h1
    exact h3
  · rintro K ⟨c, hc, rfl⟩ F hF
    obtain ⟨c', hc', rfl⟩ := (face_cone h hc F).1 hF
    exact ⟨c', h.1.2 c hc c' hc', rfl⟩
  · rintro K ⟨c, hc, rfl⟩ K' ⟨c', hc', rfl⟩
    rw [h.2.2.2.1 c hc c' hc']
    exact ⟨(face_cone h hc _).2 ⟨_, Finset.inter_subset_left, rfl⟩, (face_cone h hc' _).2 ⟨_, Finset.inter_subset_right, rfl⟩⟩
  · intro z
    obtain ⟨c, hc, hz⟩ := h.2.2.2.2 z Submodule.mem_top
    exact ⟨_, ⟨c, hc, rfl⟩, hz⟩

theorem max_cones (h : F74.IsCompleteFan ⊤ r Φ) (hi : ∀ c ∈ Φ, ∀ c' ∈ Φ, F74.coneOf r c = F74.coneOf r c' → c = c') :
    maxCones {K | ∃ c ∈ Φ, K = F74.coneOf r c} = {K | ∃ c ∈ facets Φ, K = F74.coneOf r c} := by
  have hs : ∀ c ∈ Φ, ∀ c' ∈ Φ, F74.coneOf r c ⊆ F74.coneOf r c' → c ⊆ c' := fun c hc c' hc' hcc => by
    have e := h.2.2.2.1 c hc c' hc'
    rw [Set.inter_eq_left.2 hcc] at e
    have := hi c hc _ (h.1.2 c hc _ Finset.inter_subset_left) e
    exact this ▸ Finset.inter_subset_right
  have hm : ∀ c c' : Finset ι, c ⊆ c' → c' ∈ Φ → F74.coneOf r c ⊆ F74.coneOf r c' := fun c c' hcc hc' => by
    obtain ⟨l, -, hl⟩ := (face_cone h hc' _).2 ⟨c, hcc, rfl⟩
    rw [hl]; exact fun z hz => hz.1
  ext K
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hmax⟩
    refine ⟨c, Finset.mem_filter.2 ⟨hc, fun t ht hct => ?_⟩, rfl⟩
    exact hct.antisymm (hs t ht c hc (hmax ⟨t, ht, rfl⟩ (hm c t hct ht)))
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hc, hc'⟩ := Finset.mem_filter.1 hc
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ hle
    rw [← hc' t ht (hs c hc t ht hle)]
end

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem lam_lamb {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (x : B →₀ ℝ) : TWU.lamV χ x = FANJOIN.lamb χ ω x := by
  refine HXP4R61Aux.form_ext cs fun i => ?_
  rw [FUSSLINK.lam_at χ x i]
  have hl : FANJOIN.lamb χ ω x = ∑ j, x j • FANJOIN.lamb χ ω (simpleRoot j) := by
    have hx : x = ∑ j, x j • simpleRoot j := by
      ext a; simp [simpleRoot, Finsupp.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [hl, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, FANJOIN.lamb_simple]
    have h1 := hω i i
    rw [if_pos rfl] at h1
    unfold TWU.epsCol
    cases h : χ.colour i <;> simp [h1] <;> ring
  · intro j _ hj
    have h1 := hω j i
    rw [if_neg (Ne.symm hj)] at h1
    rw [map_smul, FANJOIN.lamb_simple]
    split_ifs <;> simp [h1]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem cc (b : Bool) : χ.prod b * χ.prod b = 1 := F49.BaseApi.prod_mul_self16 cs χ b

theorem conj_pow (m : ℤ) : (χ.prod false * χ.prod true) ^ m * χ.prod false = χ.prod false * (χ.prod true * χ.prod false) ^ m := by
  have h : χ.prod false * χ.prod true = χ.prod false * (χ.prod true * χ.prod false) * (χ.prod false)⁻¹ := by group
  rw [h, conj_zpow]; group

variable (hM : IsIrreducible M)
include hM

theorem lam_xv {a : B →₀ ℝ} (ha : a ∈ aPos cs) : TWU.lamV χ a = CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  rw [FANJOIN.xv_lam cs χ hM hω hst ha, lam_lamb cs χ hω, ← Module.End.mul_apply, ← map_mul, cc, map_one]; rfl

theorem llift_lft {a : B →₀ ℝ} (ha : a ∈ aPos cs) (m : ℤ) :
    llift cs χ a m = CoxeterSystem.geometricRepresentation cs (χ.prod false) (FANLINK.lft χ m (xv χ a)) := by
  unfold llift FANLINK.lft
  rw [lam_xv cs χ hM ha, map_smul, ← Module.End.mul_apply, ← map_mul, conj_pow, map_mul, Module.End.mul_apply]

theorem linked_iff {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {v v' : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hv' : v' ∈ verts (cpf cs χ)) : Linked cs χ v v' ↔ mixedAdj cs χ ω k v v' := by
  obtain ⟨ha, g₁, e₁⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
  obtain ⟨hb, g₂, e₂⟩ := (F44.Vert.mem_verts_cpf cs χ v').1 hv'
  obtain ⟨h1, h2⟩ := FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk v.root ha v'.root hb
  have h3 := h2 v.pt v'.pt ⟨g₁, e₁⟩ ⟨g₂, e₂⟩
  have ht : ∀ {b}, b ∈ aPos cs → ∀ m, Challenge.time χ b m = FANLINK.time χ b m := fun hb m => time_eq χ hM hb m
  constructor
  · rintro ⟨m, m', g, t1, t2, e1, e2⟩
    rw [ht ha, ht hb] at t1 t2
    refine (h3 m m' t1 t2).2 ⟨g * χ.prod false, ?_, ?_⟩
    · rw [e1, llift_lft cs χ hM ha, map_mul]; rfl
    · rw [e2, llift_lft cs χ hM hb, map_mul]; rfl
  · intro h
    obtain ⟨n, t1, t2⟩ := h1 0
    obtain ⟨g, e1, e2⟩ := (h3 0 n t1 t2).1 h
    refine ⟨0, n, g * χ.prod false, by rw [ht ha, ht hb]; exact t1, by rw [ht ha, ht hb]; exact t2, ?_, ?_⟩
    · rw [← e1, llift_lft cs χ hM ha, ← Module.End.mul_apply, ← map_mul, mul_assoc, cc, mul_one]
    · rw [← e2, llift_lft cs χ hM hb, ← Module.End.mul_apply, ← map_mul, mul_assoc, cc, mul_one]

theorem cone_image {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) (ν : Bool) {A : Finset (CPFVtx B)} (hA : A ⊆ verts (cpf cs χ)) :
    hull (rho cs χ ν '' (A : Set (CPFVtx B))) = F74.coneOf (xiRay χ k) (A.image (XiVtx.mk ν)) := by
  rw [← hull_cone, Finset.coe_image, Set.image_image]
  congr 1
  exact Set.image_congr fun v hv => rho_ray cs χ hM hk ν (hA hv)

theorem cone_pair {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {A A' : Finset (CPFVtx B)} (hA : A ⊆ verts (cpf cs χ)) (hA' : A' ⊆ verts (cpf cs χ)) :
    Challenge.coneOf cs χ A A' = F74.coneOf (xiRay χ k) (A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true)) := by
  unfold Challenge.coneOf
  rw [← hull_cone, Finset.coe_union, Finset.coe_image, Finset.coe_image, Set.image_union, Set.image_image, Set.image_image]
  congr 2
  · exact Set.image_congr fun v hv => rho_ray cs χ hM hk false (hA hv)
  · exact Set.image_congr fun v hv => rho_ray cs χ hM hk true (hA' hv)

/-- the fan of the statement is the fan of the library -/
theorem fan_eq {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    (hF : F74.IsCompleteFan ⊤ (xiRay χ k) (Xi cs χ ω k)) : Fan cs χ = {K | ∃ c ∈ Xi cs χ ω k, K = F74.coneOf (xiRay χ k) c} := by
  have hs : ∀ A ∈ facets (cpf cs χ), A ⊆ verts (cpf cs χ) := fun A hA => cpf_face_subset_verts cs χ A (Finset.mem_filter.1 hA).1
  have hX : ∀ A A', LinkedFacets cs χ A A' ↔ A ∈ facets (cpf cs χ) ∧ A' ∈ facets (cpf cs χ) ∧ ∀ v ∈ A, ∀ v' ∈ A', mixedAdj cs χ ω k v v' := fun A A' =>
    and_congr_right fun hA => and_congr_right fun hA' => forall₂_congr fun v hv => forall₂_congr fun v' hv' =>
      linked_iff cs χ hM hω hk (hs A hA hv) (hs A' hA' hv')
  have hmem : ∀ c, c ∈ Xi cs χ ω k ↔ ∃ A A', LinkedFacets cs χ A A' ∧ c ⊆ A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true) := by
    intro c
    unfold Xi xiFacets
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Prod.exists]
    constructor
    · rintro ⟨_, ⟨A, A', ⟨⟨hA, hA'⟩, h⟩, rfl⟩, hc⟩; exact ⟨A, A', (hX A A').2 ⟨hA, hA', h⟩, hc⟩
    · rintro ⟨A, A', h, hc⟩; obtain ⟨hA, hA', h⟩ := (hX A A').1 h; exact ⟨_, ⟨A, A', ⟨⟨hA, hA'⟩, h⟩, rfl⟩, hc⟩
  ext K
  constructor
  · rintro ⟨A, A', h, hK⟩
    have hc : A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true) ∈ Xi cs χ ω k := (hmem _).2 ⟨A, A', h, Finset.Subset.refl _⟩
    rw [cone_pair cs χ hM hk (hs A h.1) (hs A' h.2.1)] at hK
    obtain ⟨c', hc', rfl⟩ := (face_cone hF hc K).1 hK
    exact ⟨c', hF.1.2 _ hc c' hc', rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨A, A', h, hcA⟩ := (hmem c).1 hc
    refine ⟨A, A', h, ?_⟩
    rw [cone_pair cs χ hM hk (hs A h.1) (hs A' h.2.1)]
    exact (face_cone hF ((hmem _).2 ⟨A, A', h, Finset.Subset.refl _⟩) _).2 ⟨c, hcA, rfl⟩
end

theorem sol_B : Challenge.Theorem_B := by
  intro B W _ _ _ _ M cs χ hM
  obtain ⟨⟨ω, k, hω, hk⟩, hall⟩ := FANCOUNT.unitProof_FANCOUNT B W M cs hM χ
  obtain ⟨hF, -, ⟨hinj, hcard⟩, ⟨hsing, -⟩, hsub⟩ := hall ω hω k hk
  obtain ⟨⟨z1, z2, z3⟩, -⟩ := FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk
  have hE : Fan cs χ = FANZETA.cones cs χ ω k := fan_eq cs χ hM hω hk hF
  have hone : ∀ (ν : Bool) (v : Vt cs χ), hull {rho cs χ ν v.1} = F74.coneOf (xiRay χ k) {(⟨ν, v.1⟩ : XiVtx B)} := fun ν v => by
    rw [rho_ray cs χ hM hk ν v.2, ← hull_cone]; simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hE]; exact isFan_cones hF
  · rw [hE]; exact (congrArg Set.ncard (max_cones hF hinj)).trans hcard
  · intro ν ν' v v' h
    rw [hone, hone] at h
    have h1 := Finset.singleton_injective (hinj _ (hsing ν v.1 v.2) _ (hsing ν' v'.1 v'.2) h)
    exact ⟨congrArg XiVtx.half h1, Subtype.ext (congrArg XiVtx.vtx h1)⟩
  · intro ν v
    refine ⟨?_, by rw [hE, hone]; exact ⟨_, hsing ν v.1 v.2, rfl⟩⟩
    rw [rho_ray cs χ hM hk ν v.2]
    have hli := hF.2.2.1 _ (hsing ν v.1 v.2)
    have h0 := hli.ne_zero (⟨⟨ν, v.1⟩, Finset.mem_singleton_self _⟩ : ({(⟨ν, v.1⟩ : XiVtx B)} : Finset (XiVtx B)))
    exact h0
  · intro ν A hA
    have h := hsub ν A hA
    rw [hE, cone_image cs χ hM hk ν hA, ← h]
    constructor
    · rintro ⟨c, hc, e⟩
      refine ⟨c, hc, Eq.trans ?_ e⟩
      congr!
    · rintro ⟨c, hc, e⟩
      refine ⟨c, hc, Eq.trans ?_ e⟩
      congr!
  · intro w; rw [hE]
    have h2 : (fun σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) => FUSSRAY.wL cs w '' σ) = fun σ => FANZETA.wmul cs w '' σ := funext fun σ => Set.image_congr fun z _ => rfl
    rw [h2]; exact z1 w
  · rw [hE]
    have h1 : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) z = FANZETA.zmul χ z := fun z => by
      unfold ROTCM.rotL FANZETA.zmul; simp
    have h2 : (fun σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) => ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) '' σ) = fun σ => FANZETA.zmul χ '' σ :=
      funext fun σ => Set.image_congr fun z _ => h1 z
    rw [h2]; exact z2
  · rw [hE]
    have h2 : (fun σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) => FUSSRAY.cj '' σ) = fun σ => FANZETA.conj '' σ := funext fun σ => Set.image_congr fun z _ => rfl
    rw [h2]; exact z3

end ClusterFan.MainTheorems
