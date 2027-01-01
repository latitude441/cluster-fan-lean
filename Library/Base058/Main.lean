/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base058.Basic
public import Library.Base058.BaseApi
public import Library.Base058.SpanApi
public import Library.Base058.XjApi
public import Library.Base058.DeltaApi
public import Library.Base058.LinkJ0Api
public import Library.Base058.ProjApi
public import Library.Base058.LinkDescApi
public import Library.Base058.PsiApi
public import Library.Base058.EqvApi
public import Library.Base058.DpsiApi
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F58

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- every x_i lies in V_J^perp and spans
with the others V_J^perp ... x_i = s_J0(omega_i) with omega_i spanning V_J^perp"; `(1 - c) ω_i = -α_i` (black), `(1 - c) s_J0 ω_i = -α_i` (white), i.e. `B(α_k, ω_i) = ∓ δ_ki / 2`:  No named hypothesis. -/
theorem span_perp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) :
    (∀ i ∈ J0,
      F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
          (F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
            (xv χ (-simpleRoot i))) = xv χ (-simpleRoot i) ∧
        (∀ j ∉ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot j)
          (F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
            (xv χ (-simpleRoot i))) = 0) ∧
        ∀ k ∈ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot k)
          (F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
            (xv χ (-simpleRoot i))) = if k = i then (if b then -(1 / 2 : ℝ) else 1 / 2) else 0) ∧
      LinearIndependent ℝ (fun i : J0 =>
        F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
          (xv χ (-simpleRoot (i : B)))) ∧
      ∀ x : B →₀ ℝ, (∀ j ∉ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) ↔
        x ∈ Submodule.span ℝ (Set.range fun i : J0 =>
          F16.CoxeterSystem.geometricRepresentation cs (if b then (1 : W) else (J0.toList.map cs.simple).prod)
            (xv χ (-simpleRoot (i : B)))) := by
  exact SpanApi.span_perp cs χ J0 b hJ0

/-- x_b = x^J_b +
omega_b with x^J_b := (1 - c_J)^-1 b in V_J (JV's vector for W_J, inherited colouring) and omega_b in V_J^perp; `ω_b := x_{e b'} - e(x'_{b'})` lies in `V_J^⊥`; white:  No named hypothesis. -/
theorem xv_parabolic [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) :
    ∀ b' ∈ aPos cs',
      (∀ j ∉ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot j)
          (xv χ (Finsupp.mapDomain e b') - Finsupp.mapDomain e (xv χ' b')) = 0) ∧
        (b = false → (∀ i ∈ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (Finsupp.mapDomain e b')) = 0) ∧
          F16.CoxeterSystem.geometricRepresentation cs (J0.toList.map cs.simple).prod (xv χ (Finsupp.mapDomain e b')) =
            xv χ (Finsupp.mapDomain e b')) := by
  exact XjApi.xv_parabolic cs χ J0 b hJ0 cs' χ' e he hrange hM hc

open Classical in
/--  (b) holds
for every finite `W`. -/
theorem delta_sigma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) :
    (IsIrreducible M → ∀ i ∈ J0,
      Fx χ (if b then Refl.SR else Refl.S) (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B) =
        ⟨-simpleRoot i, xv χ (-simpleRoot i)⟩) ∧
      ∀ δ : Equiv.Perm B, (∀ i i', M (δ i) (δ i') = M i i') → (∀ i, χ.colour (δ i) = χ.colour i) → J0.image δ = J0 →
        (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)).image (dact δ) =
            J0.image (fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) ∧
          ((∀ i ∈ J0, δ i = i) → ∀ i ∈ J0,
            dact δ (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B) = ⟨-simpleRoot i, xv χ (-simpleRoot i)⟩) := by
  exact DeltaApi.delta_sigma cs χ J0 b hJ0

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- b in e}, e in lk_Gamma(-Pi_J0) = Gamma(Phi_J), u in
Stab_W(sigma_J0), and Psi_J0 ... is a simplicial isomorphism lk_X(sigma_J0) -> CPF(W_J), covering the identity of
Gamma(Phi_J)";  No named hypothesis. -/
theorem psi_iso [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) :
    let σ : Finset (CPFVtx B) := J0.image fun i => ⟨-simpleRoot i, xv χ (-simpleRoot i)⟩
    Set.BijOn (psiJ0 cs e J0 b) ↑(verts (link (cpf cs χ) σ)) ↑(verts (cpf cs' χ')) ∧
      (∀ t ⊆ verts (link (cpf cs χ) σ), t ∈ link (cpf cs χ) σ ↔ t.image (psiJ0 cs e J0 b) ∈ cpf cs' χ') ∧
      (∀ v ∈ verts (link (cpf cs χ) σ), Finsupp.mapDomain e (psiJ0 cs e J0 b v).root = v.root) ∧
      σ.card = J0.card ∧ Fintype.card B' + J0.card = Fintype.card B := by
  exact PsiApi.psi_iso cs χ J0 b hJ0 cs' χ' e he hrange hM hc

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
  exact EqvApi.psi_equiv cs χ J0 b hJ0 cs' χ' e he hrange hM hc ι hι

open Classical in
/--  No named hypothesis. -/
theorem psi_delta [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (δ : Equiv.Perm B) (hδM : ∀ i i', M (δ i) (δ i') = M i i')
    (hδc : ∀ i, χ.colour (δ i) = χ.colour i) (hδJ : J0.image δ = J0) (δ' : Equiv.Perm B')
    (hδ' : ∀ k, e (δ' k) = δ (e k)) :
    ∀ v ∈ verts (link (cpf cs χ) (J0.image fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B))),
      psiJ0 cs e J0 b (dact δ v) = dact δ' (psiJ0 cs e J0 b v) := by
  exact DpsiApi.psi_delta cs χ J0 b hJ0 cs' χ' e he hrange hM hc δ hδM hδc hδJ δ' hδ'

end CORE2

end F58
