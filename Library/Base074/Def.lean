/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base074.Basic
public import Library.Base071.Basic
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F74.Def

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `1` acts trivially on the vertices of `CPF(W)`. -/
theorem act_one (cs : CoxeterSystem M W) (v : CPFVtx B) : act cs 1 v = v := by
  cases v
  simp only [act, map_one, Module.End.one_apply]

/-- the action is an action. -/
theorem act_mul (cs : CoxeterSystem M W) (u u' : W) (v : CPFVtx B) :
    act cs u (act cs u' v) = act cs (u * u') v := by
  simp only [act, map_mul, Module.End.mul_apply]

/--  `xiT` keeps the copy (`X+` stays `X+`, `X-` stays `X-`). -/
theorem xiT_half (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (v : XiVtx B) :
    (xiT χ w v).half = v.half := by
  rfl

/--  `T_{F,w} = F ∘ w` on `Ξ`'s vertices: -/
theorem xiT_eq_conj_act (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (v : XiVtx B) :
    xiT χ w v = xiT χ 1 ⟨v.half, act cs w v.vtx⟩ := by
  simp only [xiT, Tmap, F74.Def.act_one]

/--  `σ_w = σ_1 ∘ (w ⊗ 1)`: -/
theorem sigmaW_eq_conj_comp (cs : CoxeterSystem M W) (w : W) :
    sigmaW cs w = (sigmaW cs 1).comp (LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs w)
      (CoxeterSystem.geometricRepresentation cs w)) := by
  apply LinearMap.ext
  rintro ⟨p, q⟩
  simp [sigmaW]

/--  `V_σ = E₊ × E₋` as submodules of `V × V`: `(p, q)` is fixed by `σ_w = (σ(w), -σ(w))`
iff `σ(w) p = p` and `σ(w) q = -q`. -/
theorem fixSigma_eq_prod (cs : CoxeterSystem M W) (w : W) :
    fixSigma cs w =
      (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1)).prod
        (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + 1)) := by
  ext ⟨p, q⟩
  simp only [fixSigma, fixIn, sigmaW, Submodule.mem_inf, Submodule.mem_top, true_and, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.neg_apply,
    Module.End.one_apply, Submodule.mem_prod, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
    Prod.snd_zero]
  have e : -(CoxeterSystem.geometricRepresentation cs w q) - q =
      -(CoxeterSystem.geometricRepresentation cs w q + q) := by abel
  rw [e, neg_eq_zero]

/-- `V_σ = E₊ ⊕ i E₋`; -/
theorem finrank_fixSigma (cs : CoxeterSystem M W) (w : W) :
    Module.finrank ℝ (fixSigma cs w) = F71.eDim cs w := by
  -- `Module.Free` of the two eigenspaces, written out (instance search does not find
  -- `Module.Free.of_divisionRing` through `Submodule.addCommGroup` here)
  have : Module.Free ℝ ↥(LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1)) :=
    @Module.Free.of_divisionRing ℝ _ _ (Submodule.addCommGroup _) _
  have : Module.Free ℝ ↥(LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + 1)) :=
    @Module.Free.of_divisionRing ℝ _ _ (Submodule.addCommGroup _) _
  rw [(LinearEquiv.ofEq _ _ (fixSigma_eq_prod cs w)).finrank_eq, (Submodule.prodEquiv _ _).finrank_eq,
    Module.finrank_prod]
  rfl

/-- every vertex of a face of `Ξ(W)` is (in either copy) a vertex of `X = CPF(W)`; -/
theorem mem_verts_of_mem_Xi (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k)
    {v : XiVtx B} (hv : v ∈ c) : v.vtx ∈ verts (cpf cs χ) := by
  classical
  unfold Xi at hc
  obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
  have hvf : v ∈ f := Finset.mem_powerset.1 hcf hv
  unfold xiFacets at hf
  obtain ⟨p, hp, hpf⟩ := Finset.mem_image.1 hf
  subst hpf
  have hp' := (Finset.mem_filter.1 hp).1
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp'
  have h1 : p.1 ∈ cpf cs χ := by
    unfold F1.facets at hp1
    exact (Finset.mem_filter.1 hp1).1
  have h2 : p.2 ∈ cpf cs χ := by
    unfold F1.facets at hp2
    exact (Finset.mem_filter.1 hp2).1
  rcases Finset.mem_union.1 hvf with h | h
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    exact cpf_face_subset_verts cs χ p.1 h1 hu
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    exact cpf_face_subset_verts cs χ p.2 h2 hu

end Def

end F74.Def
