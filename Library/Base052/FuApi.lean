/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base052.Basic
public import Library.Base052.Shared
public import Library.Base052.InvApi
public import Library.Base052.LpApi
public import Library.Base052.FuApiAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F52

namespace FuApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

end Internal

section Exports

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
  classical
  obtain ⟨m, s, D, hD, hbD, hsDD⟩ := LpApi.fu_step1 hISO hE1a hNJ hMAX hXW cs χ σ hσ hσne pres hP j hrank
    L hL n hn hsemi b hb hbij hface hb2
  obtain ⟨u', hform⟩ := FuApiAux.step2 (pres.Q j) hJV72 hrank L hL b hb m s D hD hbD
  have hDD : D * D = 1 := by
    cases s with
    | true => exact hsDD rfl
    | false =>
      exact InvApi.lemma_inv hE1a hFA hSchur cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface
        hb2 q2 hq2 hSQ m D hD u' (fun v hv => hform v hv)
  have hGr : ∀ q : (pres.Q j).G, ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      FuApiAux.sF (pres.Q j) s ((Rx (pres.Q j).chi)^[m] (act (pres.Q j).cs q v)) =
        act (pres.Q j).cs q (FuApiAux.sF (pres.Q j) s ((Rx (pres.Q j).chi)^[m] v)) := by
    intro q v hv
    rw [Shared.rx_iter_act (pres.Q j) m q v hv,
      FuApiAux.sF_act (pres.Q j) s q (Shared.rx_iter_mem_verts (pres.Q j) m hv)]
  have hind := Shared.induced_simple_of_form hFA (pres.Q j) (pres.iota j) L hL n hn hsemi id
    (fun v => FuApiAux.sF (pres.Q j) s ((Rx (pres.Q j).chi)^[m] v)) (fun q v hv => rfl) (fun v hv => hv)
    (Set.injOn_id _) hGr D hD u' (fun v hv => hform v hv)
  have hindfull := Shared.induced_of_form hFA (pres.Q j) (pres.iota j) L hL n hn hsemi id
    (fun v => FuApiAux.sF (pres.Q j) s ((Rx (pres.Q j).chi)^[m] v)) (fun q v hv => rfl) (fun v hv => hv)
    (Set.injOn_id _) hGr D hD u' (fun v hv => hform v hv)
  refine ⟨D, u', hD, hDD, hind, ?_⟩
  cases s with
  | true =>
    left
    exact ⟨m % 2, m / 2, by omega, Shared.rx_iter_act _ _,
      FuApiAux.refl_form _ m (m / 2) (m % 2) (by omega) D hD u' L (fun v hv => hform v hv)⟩
  | false =>
    right
    have hform0 : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L v = (Rx (pres.Q j).chi)^[m] (dact D (act (pres.Q j).cs u' v)) := fun v hv => hform v hv
    have hq : q2 = Shared.phiD (pres.Q j) D hD.1 u' * u' := FuApiAux.q2_eq cs χ σ pres hP j n D hD hDD u' q2 hindfull hind hSQ
    have hRR : ∀ w ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (Rx (pres.Q j).chi)^[2 * m] w = w := by
      intro w hw
      have hw' : act (pres.Q j).cs (Shared.phiD (pres.Q j) D hD.1 u' * u')⁻¹ w ∈
          verts (cpf (pres.Q j).cs (pres.Q j).chi) := Shared.act_mem_verts _ _ hw
      have h1 := FuApiAux.LL_form (pres.Q j) m D hD hDD u' L hform0 hw'
      rw [hq2 _ hw', hq] at h1
      rw [← Shared.act_mul, mul_inv_cancel, Shared.act_one] at h1
      rw [two_mul]
      exact h1.symm
    have hdvd := Shared.rx_dvd (pres.Q j) (2 * m) hRR
    rcases FuApiAux.arith _ m hdvd with hd | ⟨hev, hmod⟩
    · left
      intro v hv
      rw [hform0 v hv, Shared.rx_iter_mod _ m (Shared.dact_mem_verts _ hD (Shared.act_mem_verts _ u' hv)),
        Nat.mod_eq_zero_of_dvd hd]
      rfl
    · right
      refine ⟨hev, Shared.oppPerm (pres.Q j) * D, fun i => rfl, ?_, ?_, ?_⟩
      · refine ⟨fun i i' => ?_, fun i => ?_⟩
        · show (pres.Q j).M (Shared.oppPerm (pres.Q j) (D i)) (Shared.oppPerm (pres.Q j) (D i')) = _
          rw [Shared.oppPerm_matrix, hD.1]
        · show (pres.Q j).chi.colour (Shared.oppPerm (pres.Q j) (D i)) = _
          rw [(Shared.oppPerm_isColDiag (pres.Q j) hev).2, hD.2]
      · have hcomm := Shared.oppPerm_comm (pres.Q j) hD.1
        calc (Shared.oppPerm (pres.Q j) * D) * (Shared.oppPerm (pres.Q j) * D)
            = Shared.oppPerm (pres.Q j) * (D * Shared.oppPerm (pres.Q j)) * D := by group
          _ = Shared.oppPerm (pres.Q j) * (Shared.oppPerm (pres.Q j) * D) * D := by rw [← hcomm]
          _ = (Shared.oppPerm (pres.Q j) * Shared.oppPerm (pres.Q j)) * (D * D) := by group
          _ = 1 := by rw [Shared.oppPerm_mul_self, hDD, mul_one]
      · intro v hv
        have hy : dact D (act (pres.Q j).cs u' v) ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi) :=
          Shared.dact_mem_verts _ hD (Shared.act_mem_verts _ u' hv)
        rw [hform0 v hv, Shared.rx_iter_mod _ m hy, hmod, Shared.half_vert _ hev hy, Shared.dact_mul]

end Exports

end FuApi

end F52
