/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base044.Vert

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F44

namespace CpfAut

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- no reflection, no level and no colour is named. -/
theorem jv_of_rule [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (T : CPFVtx B → CPFVtx B) (φ : (B →₀ ℝ) → B →₀ ℝ) (ε : (B →₀ ℝ) → ℝ)
    (hφ : ∀ a ∈ aPos cs, φ a ∈ aPos cs) (hφφ : ∀ a ∈ aPos cs, φ (φ a) = a)
    (hε : ∀ a ∈ aPos cs, ε a = 1 ∨ ε a = -1) (hεφ : ∀ a ∈ aPos cs, ε (φ a) = ε a)
    (hT : ∀ v ∈ verts (cpf cs χ), T v = ⟨φ v.root, ε v.root • v.pt⟩)
    (hΓ : ∀ f ∈ gammaC χ, f.image φ ∈ gammaC χ)
    (hwit : ∀ f ∈ gammaC χ, ∃ g : W, ∀ a ∈ f,
      F16.CoxeterSystem.geometricRepresentation cs g (xv χ (φ a)) = ε a • xv χ a) :
    IsSimpAut (cpf cs χ) T ∧
      (∀ u : W, ∀ v ∈ verts (cpf cs χ), T (act cs u v) = act cs u (T v)) ∧
      ∀ v ∈ verts (cpf cs χ), T (T v) = v := by
  -- (0) the vertex rule at `(a, σ(u) x_a)` through a witness `g` of `a`: `T(a, σ(u) x_a) = (φ a, σ(u g) x_{φ a})`
  have hstep : ∀ (a : B →₀ ℝ) (u g : W), a ∈ aPos cs →
      F16.CoxeterSystem.geometricRepresentation cs g (xv χ (φ a)) = ε a • xv χ a →
      T ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ =
        ⟨φ a, F16.CoxeterSystem.geometricRepresentation cs (u * g) (xv χ (φ a))⟩ := by
    intro a u g ha hg
    rw [hT _ (Vert.mk_mem_verts cs χ ha u)]
    show (⟨φ a, ε a • F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B) =
      ⟨φ a, F16.CoxeterSystem.geometricRepresentation cs (u * g) (xv χ (φ a))⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, hg, map_smul]
  -- (1) `T` maps vertices to vertices (the witness of the singleton face `{a}`)
  have hvert : ∀ v ∈ verts (cpf cs χ), T v ∈ verts (cpf cs χ) := by
    rintro ⟨a, y⟩ hv
    have hv' := (Vert.mem_verts_cpf cs χ _).1 hv
    have ha : a ∈ aPos cs := hv'.1
    obtain ⟨u, hu⟩ := hv'.2
    have hu' : y = F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) := hu
    subst hu'
    obtain ⟨g, hg⟩ := hwit {a} (Vert.singleton_mem_gammaC cs χ ha)
    rw [hstep a u g ha (hg a (Finset.mem_singleton_self _))]
    exact Vert.mk_mem_verts cs χ (hφ _ ha) (u * g)
  -- (2) `T` is an involution on the vertices (`φ φ = id`, `ε ∘ φ = ε`, `ε² = 1`)
  have hinv : ∀ v ∈ verts (cpf cs χ), T (T v) = v := by
    rintro ⟨a, y⟩ hv
    have ha : a ∈ aPos cs := ((Vert.mem_verts_cpf cs χ _).1 hv).1
    have h1 : ε a * ε a = 1 := by
      rcases hε _ ha with h | h <;> rw [h] <;> norm_num
    have hTv : T ⟨a, y⟩ = ⟨φ a, ε a • y⟩ := hT _ hv
    have hv2 : (⟨φ a, ε a • y⟩ : CPFVtx B) ∈ verts (cpf cs χ) := by
      rw [← hTv]
      exact hvert _ hv
    have hTTv : T ⟨φ a, ε a • y⟩ = ⟨φ (φ a), ε (φ a) • ε a • y⟩ := hT _ hv2
    rw [hTv, hTTv, hφφ _ ha, hεφ _ ha, smul_smul, h1, one_smul]
  -- (3) the image of a face is a face: `{(a, σ(u) x_a) : a ∈ f}` goes to `{(b, σ(u g) x_b) : b ∈ φ(f)}`
  have himg : ∀ (inst : DecidableEq (CPFVtx B)) (s : Finset (CPFVtx B)), s ∈ cpf cs χ →
      @Finset.image _ _ inst T s ∈ cpf cs χ := by
    intro inst s hs
    obtain ⟨f, hf, u, hsf⟩ := (Bridge.mem_cpf_iff cs χ s).1 hs
    obtain ⟨g, hg⟩ := hwit f hf
    have hfa : f ⊆ aPos cs := ((Bridge.mem_gammaC_iff χ f).1 hf).1
    refine (Bridge.mem_cpf_iff cs χ _).2 ⟨_, hΓ f hf, u * g, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨a, ha, rfl⟩ := (hsf v).1 hv
      exact ⟨φ a, Finset.mem_image.2 ⟨a, ha, rfl⟩, (hstep a u g (hfa ha) (hg a ha)).symm⟩
    · obtain ⟨b, hb, rfl⟩ := hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact Finset.mem_image.2 ⟨⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩,
        (hsf _).2 ⟨a, ha, rfl⟩, hstep a u g (hfa ha) (hg a ha)⟩
  -- (4) the face iff on sets of vertices; the converse direction is the involution
  have hface : ∀ (inst : DecidableEq (CPFVtx B)) (s : Finset (CPFVtx B)), s ⊆ verts (cpf cs χ) →
      (s ∈ cpf cs χ ↔ @Finset.image _ _ inst T s ∈ cpf cs χ) := by
    intro inst s hs
    refine ⟨himg inst s, fun hs' => ?_⟩
    have heq : @Finset.image _ _ inst T (@Finset.image _ _ inst T s) = s := by
      ext v
      constructor
      · intro hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hw
        rw [hinv v' (hs hv')]
        exact hv'
      · intro hv
        exact Finset.mem_image.2 ⟨T v, Finset.mem_image.2 ⟨v, hv, rfl⟩, hinv v (hs hv)⟩
    rw [← heq]
    exact himg inst _ hs'
  refine ⟨?_, ?_, hinv⟩
  · -- (5) IsSimpAut: a bijection of the vertices (its own inverse) with the face iff
    unfold IsSimpAut
    refine ⟨?_, hface _⟩
    have hmaps : Set.MapsTo T (↑(verts (cpf cs χ)) : Set (CPFVtx B)) ↑(verts (cpf cs χ)) :=
      fun v hv => Finset.mem_coe.2 (hvert v (Finset.mem_coe.1 hv))
    exact Set.InvOn.bijOn ⟨fun v hv => hinv v (Finset.mem_coe.1 hv),
      fun v hv => hinv v (Finset.mem_coe.1 hv)⟩ hmaps hmaps
  · -- (6) W-commutation: `σ(u)` acts on the point only and is linear
    intro u v hv
    rw [hT _ (Vert.act_mem_verts cs χ u hv), hT v hv]
    show (⟨φ v.root, ε v.root • F16.CoxeterSystem.geometricRepresentation cs u v.pt⟩ : CPFVtx B) =
      ⟨φ v.root, F16.CoxeterSystem.geometricRepresentation cs u (ε v.root • v.pt)⟩
    rw [map_smul]

end CpfAut

end F44
