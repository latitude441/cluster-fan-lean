/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.MainTheorems.DoubledFan
public import Library.Steps.Join68
public import Library.Steps.Clfoldopp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem B of the geometry paper

=== HAND PROOF
The proof uses `JOIN68.viii_10_5` (`ClusterFan.Theorem_10_5`), `CLCHART.unitProof_CLCHART` and `CLFOLDOPP.PP_homeo`. `linked_form`: a linked pair of facets is a pair of clusters `C`, `D` with one element `g` of `W` and the transition element `r`; its cone has the rays of `C`
at `g` and those of `D` at `g r`. So a point of the cone is `g` applied to the standard point with the same coordinates, and the library map `P`, which forgets `g`, has the printed coordinates. Each point is in such a cone, because the fan is complete
(Theorem B of the fan paper). `SW_eq`: the cluster stability space of the statement is the one of the library, because the coordinates of a cluster are unique. `CLFOLDOPP.PP_homeo` is the homeomorphism of the orbit space onto this space. For an exchange graph with the
first matrix of `W` at a vertex, the library gives the homeomorphism `T` of the tropical spaces and a quotient map whose fibres are the orbits of `W`; it induces the homeomorphism of the orbit space.

=== FIDELITY
`sol_GeoB` proves the whole of `Challenge.Theorem_GeoB`: the printed theorem for the space of the colouring, and the same for the space of each exchange graph that has the matrix of `W`. The second part says more than the printed sentence.
-/

namespace ClusterFan.MainTheorems

open F1 F16 F74 F18 ClusterFan.Challenge CLSTAB CLCHART VIII10A CLJUMP
open FANCHAR (Lists)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M)
include hM

/-- the space of the statement is the space of the library -/
theorem SW_eq : SW cs χ = CLHALF.CS χ := by
  ext z; constructor
  · rintro ⟨c, G, hc, hG, h⟩
    obtain rfl := (isG_GG cs χ hM hc).1 hG
    exact ⟨c, hc, h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, _, hc, (isG_GG cs χ hM hc).2 rfl, h⟩

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
include hω hk

/-- a linked pair of facets is a pair of clusters with one element of `W` and the transition element -/
theorem linked_form {A A' : Finset (CPFVtx B)} (h : LinkedFacets cs χ A A') : ∃ (a b : B → B →₀ ℝ) (r g : W), Lists χ a ∧ Lists χ b ∧ IsTrans χ a b r ∧
    A = Finset.univ.image (fun i => (⟨a i, CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩ : CPFVtx B)) ∧
    A' = Finset.univ.image (fun i => (⟨b i, CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (b i))⟩ : CPFVtx B)) := by
  classical
  have hs : ∀ A ∈ facets (cpf cs χ), A ⊆ verts (cpf cs χ) := fun A hA => cpf_face_subset_verts cs χ A (Finset.mem_filter.1 hA).1
  have hc : A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true) ∈ facets (Xi cs χ ω k) := by
    rw [F76.XiBase.facets_xi]
    refine Finset.mem_image.2 ⟨(A, A'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h.1, h.2.1⟩, fun v hv w hw => ?_⟩, rfl⟩
    exact (linked_iff cs χ hM hω hk (hs A h.1 hv) (hs A' h.2.1 hw)).1 (h.2.2 v hv w hw)
  obtain ⟨a, b, r, g, ha, hb, hr, e⟩ := facet_Fac cs χ hM hω hk hc
  have m1 : ∀ v, (⟨false, v⟩ : XiVtx B) ∈ A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true) ↔ v ∈ A := fun v => by simp
  have m2 : ∀ v, (⟨true, v⟩ : XiVtx B) ∈ A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true) ↔ v ∈ A' := fun v => by simp
  refine ⟨a, b, r, g, ha, hb, hr, ?_, ?_⟩
  · ext v; rw [← m1, e]; unfold Fac FANCOUNT.fac; simp [eq_comm]
  · ext v; rw [← m2, e]; unfold Fac FANCOUNT.fac; simp [eq_comm]
end

theorem ray_act {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (g : W) (ν : Bool) (a y : B →₀ ℝ) :
    xiRay χ k ⟨ν, ⟨a, CoxeterSystem.geometricRepresentation cs g y⟩⟩ = CLSTAB.act cs g (xiRay χ k ⟨ν, ⟨a, y⟩⟩) := by
  have h : xiAngle χ k ⟨ν, ⟨a, CoxeterSystem.geometricRepresentation cs g y⟩⟩ = xiAngle χ k ⟨ν, ⟨a, y⟩⟩ := rfl
  unfold xiRay CLSTAB.act
  rw [h, LinearMap.prodMap_apply, map_smul, map_smul]

theorem sol_GeoB : Challenge.Theorem_GeoB := by
  classical
  intro B W _ _ _ _ M cs χ hM
  obtain ⟨⟨ω, k, hω, hk⟩, -⟩ := FANCOUNT.unitProof_FANCOUNT B W M cs hM χ
  obtain ⟨⟨P, hP, -⟩, hall⟩ := (JOIN68.viii_10_5 cs hM χ).2 k hk
  obtain ⟨⟨p, hp, -⟩, -⟩ := CLCHART.unitProof_CLCHART.2 B W M cs hM χ ω hω k hk
  have hO : Lists χ (CLCHART.O (B := B)) := lists_O cs χ
  have hpP : ∀ e, p e = (CLHALF.q χ CLCHART.O (P e).1.1, CLHALF.q χ CLCHART.O (P e).2.1) := by
    intro e
    obtain ⟨g, a, b, r, y, x, ha, hb, hr, hy, hx, rfl⟩ := cover cs χ hM hω hk e
    obtain ⟨h1, h2⟩ := hP g a b r y x ha hb hr hy hx
    rw [forget_eq cs χ hM hp ha hb hr hy hx, h1, h2, ← JOIN68.ofF_labFun cs hb, ← JOIN68.ofF_labFun cs ha, Q_ofF, Q_ofF]; rfl
  have hPP : ∀ e, P e = CLHALF.PP cs χ hM p e := fun e => CLHALF.PP_uniq cs χ hM hpP e
  refine ⟨P, ⟨fun z => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨σ, ⟨A, A', h, l, -, e⟩, hz⟩ := (sol_B B W M cs χ hM).1.1.2.2.2.2 ((CLCHART.toVC cs).symm z)
    rw [e] at hz
    exact ⟨A, A', h, hz.1⟩
  · intro A A' h lam mu hlam hmu b0
    have hs : ∀ A ∈ facets (cpf cs χ), A ⊆ verts (cpf cs χ) := fun A hA => cpf_face_subset_verts cs χ A (Finset.mem_filter.1 hA).1
    have hv := hs A h.1
    have hv' := hs A' h.2.1
    obtain ⟨a, b, r, g, ha, hb, hr, rfl, rfl⟩ := linked_form cs χ hM hω hk h
    have ia : Function.Injective (fun i => (⟨a i, CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩ : CPFVtx B)) := fun i j e => ha.1 (congrArg CPFVtx.root e)
    have ib : Function.Injective (fun i => (⟨b i, CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (b i))⟩ : CPFVtx B)) := fun i j e => hb.1 (congrArg CPFVtx.root e)
    have key : ∑ v ∈ Finset.univ.image (fun i => (⟨a i, CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩ : CPFVtx B)), lam v • rho cs χ false v +
        ∑ v ∈ Finset.univ.image (fun i => (⟨b i, CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (b i))⟩ : CPFVtx B)), mu v • rho cs χ true v =
        CLSTAB.act cs g (pt cs χ k a b r (fun i => lam ⟨a i, CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩)
          (fun i => mu ⟨b i, CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (b i))⟩)) := by
      rw [Finset.sum_congr rfl fun v hx => by rw [rho_ray cs χ hM hk false (hv hx)], Finset.sum_congr (rfl : Finset.univ.image (fun i => (⟨b i, CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (b i))⟩ : CPFVtx B)) = _) fun v hx => by rw [rho_ray cs χ hM hk true (hv' hx)],
        Finset.sum_image fun i _ j _ e => ia e, Finset.sum_image fun i _ j _ e => ib e]
      unfold pt
      rw [map_add, map_sum, map_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ray_act]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ← ray_act]
        congr 3
        rw [map_mul]; rfl
    rw [key]
    obtain ⟨h1, h2⟩ := hP g a b r _ _ ha hb hr (fun i => hlam ⟨a i, CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩)
      (fun i => hmu ⟨b i, CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (b i))⟩)
    rw [h1, h2]
    constructor
    · unfold JOIN68.labFun
      rw [Finset.sum_filter, Finset.sum_image fun i _ j _ e => ib e]
    · unfold JOIN68.labFun
      rw [Finset.sum_filter, Finset.sum_image fun i _ j _ e => ia e]
  · obtain ⟨Ψ, hΨ⟩ := CLFOLDOPP.PP_homeo cs χ hM hω hk hp
    exact ⟨Ψ.trans (Homeomorph.setCongr (SW_eq cs χ hM).symm), fun e => (hΨ e).trans (hPP e.1).symm⟩
  · intro A s₀ e₀ he
    obtain ⟨⟨T, hT, -⟩, h2⟩ := (hall P hP).2 A s₀ e₀ he
    obtain ⟨-, -, -, -, -, hm, hqc, -⟩ := h2 T hT
    obtain ⟨Θ, hΘ⟩ := CLCHART.orbH hqc.toIsQuotientMap fun u v => hqc.apply_eq_iff_mem_orbit
    exact ⟨T, hT, Θ, fun e => congrArg Subtype.val (hΘ e)⟩

end ClusterFan.MainTheorems
