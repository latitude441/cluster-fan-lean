/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base052.Basic
public import Library.Base052.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F52

namespace IndApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-- The vertices of the fibre `k` of `CPF(P) = *_j CPF(P_j)`: -/
theorem mem_vertsP {B W : Type} [Group W] (pres : ParaPres B W) (k : Fin pres.r) (v : CPFVtx (pres.Q k).B) :
    (toLex ⟨k, v⟩ : PVtx pres) ∈ verts (cpfP pres) ↔ v ∈ verts (cpf (pres.Q k).cs (pres.Q k).chi) :=
  F18.mem_verts_joinF (fun k => cpf (pres.Q k).cs (pres.Q k).chi) (fun _ => F16.cpf_isComplex _ _) k v

/-- A list product of `1`s (any monoid; induction on the length). -/
theorem prod_ofFn_one {G : Type*} [Monoid G] : ∀ {n : ℕ} (f : Fin n → G), (∀ k, f k = 1) → (List.ofFn f).prod = 1
  | 0, _, _ => by rw [List.ofFn_zero, List.prod_nil]
  | n + 1, f, h => by
    rw [List.ofFn_succ, List.prod_cons, h 0, one_mul]
    exact prod_ofFn_one (fun i => f i.succ) (fun k => h k.succ)

/-- A list product with one factor different from `1` (any monoid, no commutativity; induction on the length). -/
theorem prod_ofFn_single {G : Type*} [Monoid G] : ∀ {n : ℕ} (f : Fin n → G) (j : Fin n),
    (∀ k, k ≠ j → f k = 1) → (List.ofFn f).prod = f j
  | 0, _, j, _ => j.elim0
  | n + 1, f, j, h => by
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rw [prod_ofFn_one (fun i => f i.succ) (fun k => h k.succ (Fin.succ_ne_zero k)), mul_one]
    · rw [h 0 (Fin.succ_ne_zero j').symm, one_mul]
      exact prod_ofFn_single (fun i => f i.succ) j' (fun k hk => h k.succ (fun e => hk (Fin.succ_inj.mp e)))

theorem pelt_single {B W : Type} [Group W] (pres : ParaPres B W) (j : Fin pres.r) (q : (pres.Q j).G) :
    pelt pres (Pi.mulSingle j q) = pres.iota j q := by
  have hf : ∀ k, k ≠ j → pres.iota k ((Pi.mulSingle j q : ∀ k, (pres.Q k).G) k) = 1 := by
    intro k hk
    rw [Pi.mulSingle_eq_of_ne hk, map_one]
  have h := prod_ofFn_single (fun k => pres.iota k ((Pi.mulSingle j q : ∀ k, (pres.Q k).G) k)) j hf
  simp only [Pi.mulSingle_eq_same] at h
  exact h

theorem pact_mk {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ k, (pres.Q k).G) (k : Fin pres.r)
    (v : CPFVtx (pres.Q k).B) :
    pact pres g (toLex ⟨k, v⟩) = toLex ⟨k, act (pres.Q k).cs (g k) v⟩ := rfl

/-- Two vertices of the same fibre are equal iff their factor vertices are. -/
theorem toLex_mk_inj {B W : Type} [Group W] (pres : ParaPres B W) (k : Fin pres.r) {v v' : CPFVtx (pres.Q k).B}
    (h : (toLex ⟨k, v⟩ : PVtx pres) = toLex ⟨k, v'⟩) : v = v' := by
  have h' : (⟨k, v⟩ : Σ k, CPFVtx (pres.Q k).B) = ⟨k, v'⟩ := toLex_inj.mp h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h').2

/-- if `T` is a simplicial automorphism of `CPF(P)`
with `T = pieceT F u δ` on the fibre `j` (`δ` colour-preserving) and `T ∘ pact g = pact g' ∘ T` on the vertices for the
one-factor tuple `g = Pi.mulSingle j q`, then `g' = Pi.mulSingle j (u φ_δ(q) u⁻¹)`.  Fibre `j`:  Fibres `k ≠ j`: `T` maps fibre `j` into fibre `j` and is onto the
vertices, so every vertex of fibre `k` is `T x` with `x` outside fibre `j`, fixed by `pact g`; so `g' k` fixes every
vertex of `CPF(P_k)` and is `1` by (FA). -/
theorem conj_tuple
    (hFA : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (u' : W'),
      (∀ v ∈ verts (cpf cs' χ'), act cs' u' v = v) → u' = 1)
    {B W : Type} [Group W] (pres : ParaPres B W)
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T)
    (j : Fin pres.r) (F : Option F16.Refl) (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B)
    (hδ : IsColDiag (pres.Q j) δ)
    (hTj : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (pres.Q j) F u δ v⟩)
    (q : (pres.Q j).G) (g' : ∀ k, (pres.Q k).G)
    (hA : ∀ v ∈ verts (cpfP pres), T (pact pres (Pi.mulSingle j q) v) = pact pres g' (T v)) :
    g' = Pi.mulSingle j (u * Shared.phiD (pres.Q j) δ hδ.1 q * u⁻¹) := by
  -- the fibre `j`
  have hj : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      act (pres.Q j).cs (u * Shared.phiD (pres.Q j) δ hδ.1 q) (dact δ v) =
        act (pres.Q j).cs (g' j * u) (dact δ v) := by
    intro v hv
    have hw : act (pres.Q j).cs u (dact δ v) ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi) :=
      Shared.act_mem_verts (pres.Q j) u (Shared.dact_mem_verts (pres.Q j) hδ hv)
    have h1 := hA (toLex ⟨j, v⟩) ((mem_vertsP pres j v).2 hv)
    rw [pact_mk, Pi.mulSingle_eq_same, hTj _ (Shared.act_mem_verts (pres.Q j) q hv), hTj v hv, pact_mk] at h1
    have h2 := toLex_mk_inj pres j h1
    have e1 : pieceT (pres.Q j) F u δ (act (pres.Q j).cs q v) =
        FxO (pres.Q j) F (act (pres.Q j).cs (u * Shared.phiD (pres.Q j) δ hδ.1 q) (dact δ v)) := by
      show FxO (pres.Q j) F (act (pres.Q j).cs u (dact δ (act (pres.Q j).cs q v))) = _
      rw [Shared.dact_act (pres.Q j) hδ, Shared.act_mul]
    have e2 : act (pres.Q j).cs (g' j) (pieceT (pres.Q j) F u δ v) =
        FxO (pres.Q j) F (act (pres.Q j).cs (g' j * u) (dact δ v)) := by
      show act (pres.Q j).cs (g' j) (FxO (pres.Q j) F (act (pres.Q j).cs u (dact δ v))) = _
      rw [← Shared.fxo_act (pres.Q j) F (g' j) hw, Shared.act_mul]
    have h3 : FxO (pres.Q j) F (act (pres.Q j).cs (u * Shared.phiD (pres.Q j) δ hδ.1 q) (dact δ v)) =
        FxO (pres.Q j) F (act (pres.Q j).cs (g' j * u) (dact δ v)) :=
      e1.symm.trans (h2.trans e2)
    exact (Shared.fxo_isSimpAut (pres.Q j) F).1.injOn
      (Shared.act_mem_verts (pres.Q j) (u * Shared.phiD (pres.Q j) δ hδ.1 q)
        (Shared.dact_mem_verts (pres.Q j) hδ hv))
      (Shared.act_mem_verts (pres.Q j) (g' j * u) (Shared.dact_mem_verts (pres.Q j) hδ hv)) h3
  have hgj : g' j = u * Shared.phiD (pres.Q j) δ hδ.1 q * u⁻¹ := by
    have h : u * Shared.phiD (pres.Q j) δ hδ.1 q = g' j * u := by
      apply Shared.act_inj hFA (pres.Q j)
      intro w hw
      obtain ⟨v, hv, rfl⟩ := (Shared.dact_isSimpAut (pres.Q j) hδ).1.surjOn hw
      exact hj v hv
    exact eq_mul_inv_of_mul_eq h.symm
  -- the other fibres
  have hk : ∀ k, k ≠ j → g' k = 1 := by
    intro k hkj
    apply hFA (pres.Q k).cs (pres.Q k).chi (g' k)
    intro w hw
    obtain ⟨x, hx, hTx⟩ := hT.1.surjOn ((mem_vertsP pres k w).2 hw)
    obtain ⟨⟨k', v'⟩, rfl⟩ : ∃ p : Σ k, CPFVtx (pres.Q k).B, toLex p = x := ⟨ofLex x, toLex_ofLex x⟩
    have hv' : v' ∈ verts (cpf (pres.Q k').cs (pres.Q k').chi) := (mem_vertsP pres k' v').1 hx
    have hk' : k' ≠ j := by
      rintro rfl
      rw [hTj v' hv'] at hTx
      exact hkj (congrArg (fun z : PVtx pres => (ofLex z).1) hTx).symm
    have hfix : pact pres (Pi.mulSingle j q) (toLex ⟨k', v'⟩) = toLex ⟨k', v'⟩ := by
      rw [pact_mk, Pi.mulSingle_eq_of_ne hk', Shared.act_one]
    have h2 := hA (toLex ⟨k', v'⟩) hx
    rw [hfix, hTx, pact_mk] at h2
    exact (toLex_mk_inj pres k h2).symm
  funext k
  by_cases hkj : k = j
  · subst hkj
    rw [Pi.mulSingle_eq_same, hgj]
  · rw [Pi.mulSingle_eq_of_ne hkj, hk k hkj]

end Internal

section Exports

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

  have hrange : Set.range (pelt pres) = (stabF cs σ : Set W) := (F18.pelt_injective_range cs χ σ pres hP).2
  have hmemP : ∀ q : (pres.Q j).G, pres.iota j q ∈ stabF cs σ := by
    intro q
    have h : pres.iota j q ∈ Set.range (pelt pres) := ⟨Pi.mulSingle j q, pelt_single pres j q⟩
    rw [hrange] at h
    exact h
  refine ⟨mul_mem (inv_mem (Subgroup.le_normalizer (hmemP u))) hn, fun i => ?_⟩

  have hconj : n * pres.iota j ((pres.Q j).cs.simple i) * n⁻¹ ∈ Set.range (pelt pres) := by
    rw [hrange]
    exact (Subgroup.mem_normalizer_iff.mp hn _).mp (hmemP _)
  obtain ⟨g', hg'⟩ := hconj
  have hA := hA1 (Pi.mulSingle j ((pres.Q j).cs.simple i)) g' (by rw [pelt_single]; exact hg')
  have hg'eq := conj_tuple hFA pres T hT j F u δ hδ hTj _ g' hA
  rw [Shared.phiD_simple] at hg'eq
  have hpelt : n * pres.iota j ((pres.Q j).cs.simple i) * n⁻¹ =
      pres.iota j u * pres.iota j ((pres.Q j).cs.simple (δ i)) * (pres.iota j u)⁻¹ := by
    rw [← hg', hg'eq, pelt_single, map_mul, map_mul, map_inv]
  -- group algebra, with `m = ι_j(u)⁻¹ n` (in this order)
  calc ((pres.iota j u)⁻¹ * n) * pres.iota j ((pres.Q j).cs.simple i) * ((pres.iota j u)⁻¹ * n)⁻¹
      = (pres.iota j u)⁻¹ * (n * pres.iota j ((pres.Q j).cs.simple i) * n⁻¹) * pres.iota j u := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
    _ = pres.iota j ((pres.Q j).cs.simple (δ i)) := by
        rw [hpelt]
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

end Exports

end IndApi

end F52
