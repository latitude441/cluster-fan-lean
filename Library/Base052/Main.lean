/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base052.Basic
public import Library.Base052.Shared
public import Library.Base052.Rk1Api
public import Library.Base052.IndApi
public import Library.Base052.InvApi
public import Library.Base052.LpApi
public import Library.Base052.FuApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F52

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

/--  No named hypothesis. -/
theorem rk1_aut (Q : CoxFactor) (hB : Fintype.card Q.B = 1) (i : Q.B) (L : CPFVtx Q.B → CPFVtx Q.B) :
    (IsSimpAut (cpf Q.cs Q.chi) L ∧
        (∀ v ∈ verts (cpf Q.cs Q.chi), L (act Q.cs (Q.cs.simple i) v) = act Q.cs (Q.cs.simple i) (L v)) ∧
        ∀ v ∈ verts (cpf Q.cs Q.chi), L (L v) = v) ↔
      ∃ (F : Option F16.Refl) (u : Q.G), (u = 1 ∨ u = Q.cs.simple i) ∧
        ∀ v ∈ verts (cpf Q.cs Q.chi), L v = pieceT Q F u 1 v := by
  exact Rk1Api.rk1_aut Q hB i L

/-- `m := ι_j(u)⁻¹ n`
normalises `P = Stab_W(σ)` and induces `δ` on `P_j`. -/
theorem lemma_ind
    (hFA : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (u' : W'),
      (∀ v ∈ verts (cpf cs' χ'), act cs' u' v = v) → u' = 1)
    {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T) (n : W)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (j : Fin pres.r) (F : Option F16.Refl) (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B)
    (hδ : IsColDiag (pres.Q j) δ)
    (hTj : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (pres.Q j) F u δ v⟩) :
    (pres.iota j u)⁻¹ * n ∈ Subgroup.normalizer (stabF cs σ : Set W) ∧
      ∀ i, ((pres.iota j u)⁻¹ * n) * pres.iota j ((pres.Q j).cs.simple i) * ((pres.iota j u)⁻¹ * n)⁻¹ =
        pres.iota j ((pres.Q j).cs.simple (δ i)) := by
  exact IndApi.lemma_ind hFA cs χ σ pres hP T hT n hn hA1 j F u δ hδ hTj

theorem lemma_inv
    (hE1a : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (χ' : Bicolouring cs')
      (δ' : Equiv.Perm B') (hδM' : ∀ i i', M' (δ' i) (δ' i') = M' i i') (k : ℕ) (s : Bool)
      (hg : ∀ a ∈ aPos cs', (if s then Sphi χ' else id) ((Rphi χ')^[k] a) = Finsupp.mapDomain δ' a),
      (∀ a ∈ aPos cs', Finsupp.mapDomain δ' a = a) ∨
        ∀ a ∈ aPos cs', Finsupp.mapDomain δ' a =
          -(F16.CoxeterSystem.geometricRepresentation cs' (F16.longest cs' Set.univ) a))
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
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
    (m : ℕ) (D : Equiv.Perm (pres.Q j).B) (hD : IsColDiag (pres.Q j) D) (u' : (pres.Q j).G)
    (hform : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      L v = (Rx (pres.Q j).chi)^[m] (dact D (act (pres.Q j).cs u' v))) :
    D * D = 1 := by
  exact InvApi.lemma_inv hE1a hFA hSchur cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface hb2 q2 hq2 hSQ m D hD u' hform

end CORE1

section CORE2

open Classical in
/-- L an n-semilinear automorphism of CPF(Q), n in N_W(Q), covering b in Aut
Gamma(Q) ...: b lies in Dih(Q) . Diag_even(Q);
`Dih(Q) = {R^k, S R^k}` on `Φ_{≥-1}(Q)`; `D` acts on root labels by `Finsupp.mapDomain`. count 1. -/
theorem thm_lp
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
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi)) :
    (∃ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q j).B), IsColDiag (pres.Q j) D ∧
        ∀ a ∈ aPos (pres.Q j).cs,
          b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain D a))) ∧
      (Even (pres.Q j).chi.order → ∀ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q j).B),
        (∀ i i', (pres.Q j).M (D i) (D i') = (pres.Q j).M i i') →
        (∀ a ∈ aPos (pres.Q j).cs,
          b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain D a))) →
        ∀ i, (pres.Q j).chi.colour (D i) = (pres.Q j).chi.colour i) := by
  exact LpApi.thm_lp hISO hE1a hNJ hMAX hXW cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface

open Classical in
/-- "b = g D, g in Dih(Q) = {S^e R^m}, D in Diag_even(Q) ... e = 1: D commutes with R and S on
Gamma (s3p 4.1, D colour-preserving), so 1 = b^2 = S R^m S R^m D^2 = D^2 ... e = 0: count 1; `b = S^e R^m D` with `D` a
colour-preserving diagram automorphism, and `D² = 1` when `e = 1`. -/
theorem fu_step1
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
    (hb2 : ∀ a ∈ aPos (pres.Q j).cs, b (b a) = a) :
    ∃ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q j).B), IsColDiag (pres.Q j) D ∧
      (∀ a ∈ aPos (pres.Q j).cs,
        b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain D a))) ∧
      (s = true → D * D = 1) := by
  exact LpApi.fu_step1 hISO hE1a hNJ hMAX hXW cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface hb2

open Classical in
/-- for the reflection type
R^k L R^-k = S R^e D u' with e in {0, 1};  The reflection type is stated in its conjugated form `R^k ∘ L = S R^e D u' ∘
R^k` on the vertices (`e ≤ 1`); `δ_ε D` is the permutation `i ↦ ι(D i)` (`ι = opp`, `δ_ε = Ad(w₀)` on `Q`); `D u'` means `u'`
first. in NO Lean run). R_k commutes with Q, so
Ad(y^-1)-equivariance of Psi_tau is kept"; re-choosing `Ψ_τ` by `R^k` on the factor keeps it `Ad(y⁻¹)`-equivariant. -/
theorem thm_fu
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
    ∃ (D : Equiv.Perm (pres.Q j).B) (u' : (pres.Q j).G), IsColDiag (pres.Q j) D ∧ D * D = 1 ∧
      (∀ i, (n * (pres.iota j u')⁻¹) * pres.iota j ((pres.Q j).cs.simple i) * (n * (pres.iota j u')⁻¹)⁻¹ =
        pres.iota j ((pres.Q j).cs.simple (D i))) ∧
      ((∃ e k : ℕ, e ≤ 1 ∧ (∀ q : (pres.Q j).G, ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
            (Rx (pres.Q j).chi)^[k] (act (pres.Q j).cs q v) = act (pres.Q j).cs q ((Rx (pres.Q j).chi)^[k] v)) ∧
          ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
          (Rx (pres.Q j).chi)^[k] (L v) =
            Sx (pres.Q j).chi ((Rx (pres.Q j).chi)^[e] (dact D (act (pres.Q j).cs u' ((Rx (pres.Q j).chi)^[k] v))))) ∨
        (∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L v = dact D (act (pres.Q j).cs u' v)) ∨
        (Even (pres.Q j).chi.order ∧ ∃ δ'' : Equiv.Perm (pres.Q j).B,
          (∀ i, δ'' i = F16.opp (pres.Q j).cs Set.univ (D i)) ∧ IsColDiag (pres.Q j) δ'' ∧ δ'' * δ'' = 1 ∧
          ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
            L v = act (pres.Q j).cs (F16.longest (pres.Q j).cs Set.univ) (dact δ'' (act (pres.Q j).cs u' v)))) := by
  exact FuApi.thm_fu hISO hE1a hNJ hMAX hXW hFA hSchur hJV72 cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface hb2 q2 hq2 hSQ

end CORE2

end F52
