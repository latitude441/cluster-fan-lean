/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base058.Basic
public import Library.Base058.BaseApi
public import Library.Base058.XjApi
public import Library.Base058.ProjApi
public import Library.Base058.LinkDescApi
public import Library.Base016.Main
public import Library.Base049.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F58

namespace EqvApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- with Psi(q v) = phi(q) Psi(v)"; u in W_J fixes omega_b, so u x_b
= u x^J_b + omega_b; white: u = s_J0 u' s_J0, u x_b = s_J0 u' x_b = s_J0(u' x^J_b + omega_b) ... Equivariance and covering are
read off"; for a presentation as in `psi_iso` and
the inclusion `ι : W' → W` of `W_J` (`ι(s'_k) = s_{e k}`), every element of the stabiliser is `z ι(q') z⁻¹` with
`φ(z ι(q') z⁻¹) = ι(q')`, and (a) the library's form: `Ψ(e b', z ι(q') z⁻¹ x_{e b'}) = (b', q' x'_{b'})` for every almost positive
root `b'` of `W_J` and every `q'`; (b) `Ψ(q v) = φ(q) Ψ(v)`: `Ψ(z ι(q') z⁻¹ v) = q' Ψ(v)` on the link's vertices.  No named
hypothesis. -/
theorem psi_equiv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (ι : W' →* W) (hι : ∀ k, ι (cs'.simple k) = cs.simple (e k)) :
    let σ : Finset (CPFVtx B) := J0.image fun i => ⟨-simpleRoot i, xv χ (-simpleRoot i)⟩
    let z : W := if b then 1 else (J0.toList.map cs.simple).prod
    (∀ q' : W', ∀ b' ∈ aPos cs',
      psiJ0 cs e J0 b ⟨Finsupp.mapDomain e b',
          F16.CoxeterSystem.geometricRepresentation cs (z * ι q' * z⁻¹) (xv χ (Finsupp.mapDomain e b'))⟩ =
        ⟨b', F16.CoxeterSystem.geometricRepresentation cs' q' (xv χ' b')⟩) ∧
      ∀ q' : W', ∀ v ∈ verts (link (cpf cs χ) σ),
        psiJ0 cs e J0 b (act cs (z * ι q' * z⁻¹) v) = act cs' q' (psiJ0 cs e J0 b v) := by
  intro σ z
  refine ⟨fun q' b' _ => ProjApi.psi_record cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι q' b', ?_⟩
  intro q' v hv
  obtain ⟨b', hb', q0, rfl⟩ := (LinkDescApi.link_verts cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι v).1 hv
  have hg : z * ι q' * z⁻¹ * (z * ι q0 * z⁻¹) = z * ι (q' * q0) * z⁻¹ := by
    rw [map_mul]
    group
  have h1 : act cs (z * ι q' * z⁻¹) (⟨Finsupp.mapDomain e b', F16.CoxeterSystem.geometricRepresentation cs
      (z * ι q0 * z⁻¹) (xv χ (Finsupp.mapDomain e b'))⟩ : CPFVtx B) =
      ⟨Finsupp.mapDomain e b', F16.CoxeterSystem.geometricRepresentation cs (z * ι (q' * q0) * z⁻¹)
        (xv χ (Finsupp.mapDomain e b'))⟩ := by
    unfold act
    rw [← F16.Glue.geometricRepresentation_mul_apply, hg]
  rw [h1, ProjApi.psi_record cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι,
    ProjApi.psi_record cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι]
  unfold act
  rw [F16.Glue.geometricRepresentation_mul_apply]

end Exports

end EqvApi

end F58
