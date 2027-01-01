/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base052.Main
public import Library.Base052.Fub1Api
public import Library.Base052.Rk1sApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F52

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section OPT

open Classical in

theorem fu_b1
    (hISO : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (χ' : Bicolouring cs') (F' : (B' →₀ ℝ) → (B' →₀ ℝ))
      (hF' : Set.BijOn F' (aPos cs' : Set (B' →₀ ℝ)) (aPos cs' : Set (B' →₀ ℝ)))
      (hface' : ∀ f : Finset (B' →₀ ℝ), f ⊆ aPos cs' → (f ∈ gammaC χ' ↔ f.image F' ∈ gammaC χ')),
      ∃ δ : B' ≃ B', (∀ i j, M' (δ i) (δ j) = M' i j) ∧ ∃ (k : ℕ) (s : Bool),
        ∀ a ∈ aPos cs', F' a = (if s then Sphi χ' else id) ((Rphi χ')^[k] (Finsupp.mapDomain δ a)))
    (hE1a : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (χ' : Bicolouring cs')
      (δ' : Equiv.Perm B') (hδM' : ∀ i i', M' (δ' i) (δ' i') = M' i i') (k : ℕ) (s : Bool)
      (hg : ∀ a ∈ aPos cs', (if s then Sphi χ' else id) ((Rphi χ')^[k] a) = Finsupp.mapDomain δ' a),
      (∀ a ∈ aPos cs', Finsupp.mapDomain δ' a = a) ∨
        ∀ a ∈ aPos cs', Finsupp.mapDomain δ' a =
          -(F16.CoxeterSystem.geometricRepresentation cs' (F16.longest cs' Set.univ) a))
    (hNJ : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (Q' : CoxFactor) (e' : Q'.B → B')
      (he' : Function.Injective e') (hM' : ∀ i i', Q'.M i i' = M' (e' i) (e' i')) (hrank' : 2 ≤ Fintype.card Q'.B)
      (heven' : Even Q'.chi.order) (ν : W') (D' : Equiv.Perm Q'.B)
      (hν : ∀ i, F16.CoxeterSystem.geometricRepresentation cs' ν (simpleRoot (e' i)) = simpleRoot (e' (D' i))),
      ∀ i, Q'.chi.colour (D' i) = Q'.chi.colour i)
    (hMAX : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (k j : B'),
      (∃ q : W', (F16.parabolic cs' {k}ᶜ).map (MulAut.conj q).toMonoidHom = F16.parabolic cs' {j}ᶜ) ↔
        (j = k ∨ j = F16.opp cs' Set.univ k))
    (hXW : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (hrank' : 2 ≤ Fintype.card B') (χ' : Bicolouring cs'),
      (∀ a, xv χ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true) a) =
          -(F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (xv χ' a))) ∧
        (∀ a, xv χ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) a) =
          -(F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false * χ'.prod true * χ'.prod false) (xv χ' a))) ∧
        (∀ i j, χ'.colour i = true →
          F16.CoxeterMatrix.geometricForm M' (simpleRoot j) (xv χ' (-simpleRoot i)) = if j = i then -1 / 2 else 0) ∧
        (∀ i j, χ'.colour i = false →
          F16.CoxeterMatrix.geometricForm M' (simpleRoot j)
              (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (xv χ' (-simpleRoot i))) =
            if j = i then 1 / 2 else 0) ∧
        (∀ (i : B') (w : W'),
          F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (-simpleRoot i)) = xv χ' (-simpleRoot i) ↔
            (if χ'.colour i then w else χ'.prod false * w * χ'.prod false) ∈ F16.parabolic cs' {i}ᶜ) ∧
        ∀ a ∈ aPos cs',
          (∃ q : W', ∀ w : W',
            F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (Sphi χ' a)) = xv χ' (Sphi χ' a) ↔
              F16.CoxeterSystem.geometricRepresentation cs' (q⁻¹ * w * q) (xv χ' a) = xv χ' a) ∧
          ∃ q : W', ∀ w : W',
            F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (Rphi χ' a)) = xv χ' (Rphi χ' a) ↔
              F16.CoxeterSystem.geometricRepresentation cs' (q⁻¹ * w * q) (xv χ' a) = xv χ' a)
    (hFA : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (u' : W'),
      (∀ v ∈ verts (cpf cs' χ'), act cs' u' v = v) → u' = 1)
    (hSchur : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
      (χ' : Bicolouring cs') (σ' : Finset (CPFVtx B')) (pres' : ParaPres B' W') (hP' : IsParaPres cs' χ' σ' pres')
      (j' : Fin pres'.r) (z : Module.End ℝ (B' →₀ ℝ))
      (hz : ∀ i, z * F16.CoxeterSystem.geometricRepresentation cs' (pres'.iota j' ((pres'.Q j').cs.simple i)) =
        F16.CoxeterSystem.geometricRepresentation cs' (pres'.iota j' ((pres'.Q j').cs.simple i)) * z)
      (horth : ∀ i, F16.CoxeterMatrix.geometricForm M'
          (z (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i))))
          (z (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i)))) =
        F16.CoxeterMatrix.geometricForm M'
          (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i)))
          (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i)))),
      (∀ i, z (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i))) =
          F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i))) ∨
        ∀ i, z (F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i))) =
          -F16.CoxeterSystem.geometricRepresentation cs' pres'.y (F16.simpleRoot (pres'.e j' i)))
    (hJV72 : ∀ (Q' : CoxFactor), 2 ≤ Fintype.card Q'.B → ∀ L' : CPFVtx Q'.B → CPFVtx Q'.B,
      IsSimpAut (cpf Q'.cs Q'.chi) L' → (∀ v ∈ verts (cpf Q'.cs Q'.chi), (L' v).root = v.root) →
        ∃ q : Q'.G, ∀ v ∈ verts (cpf Q'.cs Q'.chi), L' v = act Q'.cs q v)
    {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    (hbij : Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)))
    (hface : ∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi))
    (hb2 : ∀ a ∈ aPos (pres.Q j).cs, b (b a) = a)
    (q2 : (pres.Q j).G) (hq2 : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (L v) = act (pres.Q j).cs q2 v)
    (hSQ : ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j q2)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    ∃ (F : Option F16.Refl) (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B) (k : ℕ),
      IsColDiag (pres.Q j) δ ∧ δ * δ = 1 ∧ (F = none → k = 0) ∧
      (∀ i, ((pres.iota j u)⁻¹ * n) * pres.iota j ((pres.Q j).cs.simple i) * ((pres.iota j u)⁻¹ * n)⁻¹ =
        pres.iota j ((pres.Q j).cs.simple (δ i))) ∧
      (∀ q : (pres.Q j).G, ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
            (Rx (pres.Q j).chi)^[k] (act (pres.Q j).cs q v) = act (pres.Q j).cs q ((Rx (pres.Q j).chi)^[k] v)) ∧
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        (Rx (pres.Q j).chi)^[k] (L v) = pieceT (pres.Q j) F u δ ((Rx (pres.Q j).chi)^[k] v) := by
  exact Fub1Api.fu_b1 hISO hE1a hNJ hMAX hXW hFA hSchur hJV72 cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface hb2 q2 hq2 hSQ

/-- semilinearity.  (SQ): n' beta = +- beta, so (n'|_{V_Q})^2 = 1 and q2 = 1: L^2 = I.  ... So L in
{1, s, S, SR, Ss, SRs} = {F u : count 1): for a
rank-one factor `j` (generator `s_i`) of `Stab_W(σ)` and an `n`-semilinear simplicial automorphism `L` of `CPF(Q)` with
`L² = q2` and (SQ): `L = F ∘ u` on the vertices with `F ∈ {id, S, SR}`, `u ∈ {1, s}`.  No named hypothesis. -/
theorem rk1_setting {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : Fintype.card (pres.Q j).B = 1) (i : (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (q2 : (pres.Q j).G) (hq2 : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (L v) = act (pres.Q j).cs q2 v)
    (hSQ : ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j q2)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    ∃ (F : Option F16.Refl) (u : (pres.Q j).G), (u = 1 ∨ u = (pres.Q j).cs.simple i) ∧
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L v = pieceT (pres.Q j) F u 1 v := by
  exact Rk1sApi.rk1_setting cs χ σ hσ hσne pres hP j hrank i L hL n hn hsemi q2 hq2 hSQ

end OPT

end F52
