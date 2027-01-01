/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base067.A3Set
public import Library.Base052.MainOpt
public import Library.Base052.Shared
public import Library.Base053.Main
public import Library.Base053.Shared
public import Library.Base060.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F67.A3

open F1 F16 F18 F65

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/--  The rank split is a case split on the
number `Fintype.card (pres.Q j).B` (no type split): `= 0` is impossible (`(pres.Q j).irr.1`).
A swapped factor (`π j ≠ j`) takes `k = 0` (nothing to show). -/
theorem factor_form {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T)
    (π : Equiv.Perm (Fin pres.r)) (n : W) (g2 : ∀ j, (pres.Q j).G)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (hSQ : ∀ j, π j = j → ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j (g2 j))
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
    (j : Fin pres.r) :
    ∃ k : ℕ, π j = j → ∃ (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (F : Option F16.Refl)
        (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B),
      (∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), T (toLex ⟨j, v⟩) = toLex ⟨j, L v⟩) ∧
      IsColDiag (pres.Q j) δ ∧ δ * δ = 1 ∧
      (∀ i, ((pres.iota j u)⁻¹ * n) * pres.iota j ((pres.Q j).cs.simple i) * ((pres.iota j u)⁻¹ * n)⁻¹ =
        pres.iota j ((pres.Q j).cs.simple (δ i))) ∧
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        (Rx (pres.Q j).chi)^[k] (L v) = pieceT (pres.Q j) F u δ ((Rx (pres.Q j).chi)^[k] v) := by
  by_cases hj : π j = j
  · obtain ⟨L, hres, hL, hn', hsemi, hq2, b, hb, hbij, hface, hb2⟩ :=
      F67.A3Set.setting cs χ σ pres hP T hT π n g2 hA0 hn hA1 hA2 j hj
    rcases Nat.lt_or_ge (Fintype.card (pres.Q j).B) 2 with hlt | hge
    ·
      have hpos : 0 < Fintype.card (pres.Q j).B := Fintype.card_pos_iff.2 (pres.Q j).irr.1
      have h1 : Fintype.card (pres.Q j).B = 1 := by omega
      obtain ⟨i, -⟩ := Fintype.card_eq_one_iff.1 h1
      obtain ⟨F, u, -, hLF⟩ :=
        F52.rk1_setting cs χ σ hσ hσne pres hP j h1 i L hL n hn' hsemi (g2 j) hq2 (hSQ j hj)
      have hδ : IsColDiag (pres.Q j) 1 := ⟨fun _ _ => rfl, fun _ => rfl⟩
      have hTj : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
          T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (pres.Q j) F u 1 v⟩ := by
        intro v hv
        rw [hres v hv, hLF v hv]
      refine ⟨0, fun _ => ⟨L, F, u, 1, hres, hδ, mul_one 1, ?_, ?_⟩⟩
      · exact (F60.lemma_ind cs χ σ pres hP T hT n hn hA1 j F u 1 hδ hTj).2
      · intro v hv
        simpa only [Function.iterate_zero_apply] using hLF v hv
    ·
      obtain ⟨F, u, δ, k, hδ, hδ2, -, hconj, -, hform⟩ :=
        F60.fu_b1 cs χ σ hσ hσne pres hP j hge L hL n hn' hsemi b hb hbij hface hb2 (g2 j) hq2 (hSQ j hj)
      exact ⟨k, fun _ => ⟨L, F, u, δ, hres, hδ, hδ2, hconj, hform⟩⟩
  · exact ⟨0, fun h => absurd h hj⟩

theorem reframe_adm {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T)
    (π : Equiv.Perm (Fin pres.r)) (n : W) (g2 : ∀ j, (pres.Q j).G)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (hSQ : ∀ j, π j = j → ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j (g2 j))
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    ∃ (ρ : ∀ j, CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (T'' : PVtx pres → PVtx pres),
      (∀ j, IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) (ρ j)) ∧
      (∀ j (q : (pres.Q j).G), ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        ρ j (act (pres.Q j).cs q v) = act (pres.Q j).cs q (ρ j v)) ∧
      (∀ x ∈ verts (cpfP pres),
        T'' (toLex (⟨(ofLex x).1, ρ (ofLex x).1 (ofLex x).2⟩ : Σ j, CPFVtx (pres.Q j).B)) =
          toLex (⟨(ofLex (T x)).1, ρ (ofLex (T x)).1 (ofLex (T x)).2⟩ : Σ j, CPFVtx (pres.Q j).B)) ∧
      IsV0Adm cs χ σ pres T'' := by
  classical

  choose k hk using factor_form cs χ σ hσ hσne pres hP T hT π n g2 hA0 hn hA1 hA2 hSQ
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ∀ j, CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B,
      ∀ j, ρ j = (Rx (pres.Q j).chi)^[k j] := ⟨fun j => (Rx (pres.Q j).chi)^[k j], fun _ => rfl⟩
  have hρ : ∀ j, IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) (ρ j) := by
    intro j
    rw [hρdef]
    exact F52.Shared.rx_iter_isSimpAut (pres.Q j) (k j)
  have hρc : ∀ j (q : (pres.Q j).G), ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      ρ j (act (pres.Q j).cs q v) = act (pres.Q j).cs q (ρ j v) := by
    intro j q v hv
    rw [hρdef]
    exact F52.Shared.rx_iter_act (pres.Q j) (k j) q v hv
  have hform : ∀ j, π j = j → ∃ (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (F : Option F16.Refl)
      (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B),
      (∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), T (toLex ⟨j, v⟩) = toLex ⟨j, L v⟩) ∧
      IsColDiag (pres.Q j) δ ∧ δ * δ = 1 ∧
      (∀ i, ((pres.iota j u)⁻¹ * n) * pres.iota j ((pres.Q j).cs.simple i) * ((pres.iota j u)⁻¹ * n)⁻¹ =
        pres.iota j ((pres.Q j).cs.simple (δ i))) ∧
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), ρ j (L v) = pieceT (pres.Q j) F u δ (ρ j v) := by
    intro j hj
    obtain ⟨L, F, u, δ, h1, h2, h3, h4, h5⟩ := hk j hj
    refine ⟨L, F, u, δ, h1, h2, h3, h4, ?_⟩
    rw [hρdef]
    exact h5

  obtain ⟨T'', hT''⟩ : ∃ T'' : PVtx pres → PVtx pres, ∀ x ∈ verts (cpfP pres),
      T'' (toLex (⟨(ofLex x).1, ρ (ofLex x).1 (ofLex x).2⟩ : Σ j, CPFVtx (pres.Q j).B)) =
        toLex (⟨(ofLex (T x)).1, ρ (ofLex (T x)).1 (ofLex (T x)).2⟩ : Σ j, CPFVtx (pres.Q j).B) := by
    refine ⟨fun z => if h : ∃ x ∈ verts (cpfP pres), F53.Shared.rhoHat ρ x = z then
      F53.Shared.rhoHat ρ (T h.choose) else z, ?_⟩
    intro x hx
    have h : ∃ x' ∈ verts (cpfP pres), F53.Shared.rhoHat ρ x' = F53.Shared.rhoHat ρ x := ⟨x, hx, rfl⟩
    have hspec := h.choose_spec
    have e : h.choose = x := (F53.Shared.rhoHat_bijOn hρ).injOn hspec.1 hx hspec.2
    show (if h : ∃ x' ∈ verts (cpfP pres), F53.Shared.rhoHat ρ x' = F53.Shared.rhoHat ρ x then
      F53.Shared.rhoHat ρ (T h.choose) else F53.Shared.rhoHat ρ x) = F53.Shared.rhoHat ρ (T x)
    rw [dite_eq_left h, e]

  exact ⟨ρ, T'', hρ, hρc, hT'',
    F53.a3_rechoose cs χ σ pres hP T T'' hT π n g2 hA0 hn hA1 hA2 hSQ ρ hρ hρc hT'' hform⟩

end F67.A3
