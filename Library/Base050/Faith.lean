/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base050.Basic
public import Library.Base050.Common
public import Library.Base018.Main
public import Library.Base018.OptApi
public import Library.Base016.Main
public import Library.Base016.Opt
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F50

namespace Faith

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-! ## Internal lemmas -/

/-- the `x_{-α_i}` form a basis of `V`. -/
theorem faithful_aux {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W)
    (hu : ∀ v ∈ verts (cpf cs χ), act cs u v = v) : u = 1 := by
  obtain ⟨hbij, hxv⟩ := F16.Opt.one_sub_cox_bijective cs χ
  set c : W := χ.prod true * χ.prod false with hc
  set L : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) := LinearEquiv.ofBijective
    ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - CoxeterSystem.geometricRepresentation cs c) hbij with hL
  have hLapp : ∀ x, L x = x - CoxeterSystem.geometricRepresentation cs c x := fun x => rfl
  -- σ(u) fixes every x_{-α_i}
  have hfix : ∀ i : B, CoxeterSystem.geometricRepresentation cs u (F16.xv χ (-F16.simpleRoot i)) =
      F16.xv χ (-F16.simpleRoot i) := by
    intro i
    have h := hu _ (F50.Common.neg_simple_mem_verts cs χ i)
    exact congrArg CPFVtx.pt h
  -- L.symm α_i = -x_{-α_i}
  have hsymm : ∀ i : B, L.symm (F16.simpleRoot i) = -F16.xv χ (-F16.simpleRoot i) := by
    intro i
    rw [LinearEquiv.symm_apply_eq, map_neg, hLapp, hxv, neg_neg]
  have hcomp : (CoxeterSystem.geometricRepresentation cs u).comp (L.symm : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) =
      (L.symm : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) := by
    apply Finsupp.lhom_ext
    intro i b
    have hsb : (Finsupp.single i b : B →₀ ℝ) = b • F16.simpleRoot i := by
      rw [F16.simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hsb, map_smul, hsymm, map_smul, map_neg, hfix]
  have hrep : CoxeterSystem.geometricRepresentation cs u = CoxeterSystem.geometricRepresentation cs 1 := by
    rw [map_one]
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun hcomp (L x)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    rw [Module.End.one_apply]
    exact h
  exact F16.Glue.geometricRepresentation_injective cs hrep

/-- a tuple fixing every vertex of `CPF(P)` over the factor `k` is `1` at `k`. -/
theorem fibre_faithful {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ k, (pres.Q k).G) (k : Fin pres.r)
    (h : ∀ x ∈ verts (cpfP pres), (ofLex x).1 = k → pact pres g x = x) : g k = 1 := by
  apply faithful_aux (pres.Q k).cs (pres.Q k).chi (g k)
  intro v hv
  have hx := (F50.Common.mem_verts_cpfP pres k v).mpr hv
  have h1 := h _ hx rfl
  rw [F50.Common.pact_mk] at h1
  obtain ⟨_, hvw⟩ := Sigma.mk.inj_iff.mp (toLex.injective h1)
  exact eq_of_heq hvw

section Exports

/-- `W` acts faithfully
on `CPF(W)` (the `x_{-α_i}` form a basis of `V`). -/
theorem faithful_cpf {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W)
    (hu : ∀ v ∈ verts (cpf cs χ), act cs u v = v) : u = 1 := by
  exact faithful_aux cs χ u hu

/-- in tuple form (an `n`-conjugate of a tuple supported on `j` is supported on `π j`, and conversely) and in
`W` (`n ι_j(P_j) n⁻¹ ⊆ ι_{π j}(P_{π j})` and `⊇`).  For `π j = j`: `n` normalises the `T`-fixed factor. -/
theorem factor_sub {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T) (π : Equiv.Perm (Fin pres.r)) (n : W)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (j : Fin pres.r) :
    (∀ g g' : ∀ k, (pres.Q k).G, (∀ k, k ≠ j → g k = 1) → pelt pres g' = n * pelt pres g * n⁻¹ →
        ∀ k, k ≠ π j → g' k = 1) ∧
      (∀ q : (pres.Q j).G, ∃ q' : (pres.Q (π j)).G, n * pres.iota j q * n⁻¹ = pres.iota (π j) q') ∧
      (∀ g g' : ∀ k, (pres.Q k).G, (∀ k, k ≠ π j → g' k = 1) → pelt pres g' = n * pelt pres g * n⁻¹ →
        ∀ k, k ≠ j → g k = 1) ∧
      ∀ q' : (pres.Q (π j)).G, ∃ q : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota (π j) q' := by
  -- (1) support moves j -> π j
  have step1 : ∀ g g' : ∀ k, (pres.Q k).G, (∀ k, k ≠ j → g k = 1) → pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ k, k ≠ π j → g' k = 1 := by
    intro g g' hg heq k hk
    apply fibre_faithful pres g' k
    intro x hx hxk
    obtain ⟨v, hv, rfl⟩ := hT.1.surjOn hx
    have hvj : (ofLex v).1 ≠ j := by
      intro hvj
      apply hk
      rw [← hxk, hA0 v hv, hvj]
    have h1 := hA1 g g' heq v hv
    rw [F50.Common.pact_eq_self_of_ne pres g j hg v hvj] at h1
    exact h1.symm
  -- (3) support moves back π j -> j
  have step3 : ∀ g g' : ∀ k, (pres.Q k).G, (∀ k, k ≠ π j → g' k = 1) → pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ k, k ≠ j → g k = 1 := by
    intro g g' hg' heq k hk
    apply fibre_faithful pres g k
    intro x hx hxk
    have hTx : T x ∈ verts (cpfP pres) := hT.1.mapsTo hx
    have hTxk : (ofLex (T x)).1 ≠ π j := by
      rw [hA0 x hx, hxk]
      exact fun h => hk (π.injective h)
    have h1 := hA1 g g' heq x hx
    rw [F50.Common.pact_eq_self_of_ne pres g' (π j) hg' (T x) hTxk] at h1
    exact hT.1.injOn (F50.Common.pact_mem_verts pres g x hx) hx h1
  refine ⟨step1, ?_, step3, ?_⟩
  · -- (2)
    intro q
    have hmem : pres.iota j q ∈ stabF cs σ := by
      rw [← F50.Common.pelt_mulSingle cs χ σ pres hP j q]
      exact F50.Common.mem_stabF_pelt cs χ σ pres hP _
    have hmem' : n * pres.iota j q * n⁻¹ ∈ stabF cs σ := by
      have := (Subgroup.mem_set_normalizer_iff.mp hn (pres.iota j q)).mp hmem
      exact this
    obtain ⟨g', hg'⟩ := F50.Common.exists_pelt cs χ σ pres hP _ hmem'
    have hsupp : ∀ k, k ≠ π j → g' k = 1 := by
      apply step1 (Pi.mulSingle j q) g'
      · intro k hk
        rw [Pi.mulSingle_eq_of_ne hk]
      · rw [hg', F50.Common.pelt_mulSingle cs χ σ pres hP j q]
    refine ⟨g' (π j), ?_⟩
    rw [← hg', F50.Common.eq_mulSingle_of_ne pres g' (π j) hsupp, Pi.mulSingle_eq_same,
      F50.Common.pelt_mulSingle cs χ σ pres hP]
  · -- (4)
    intro q'
    have hmem : pres.iota (π j) q' ∈ stabF cs σ := by
      rw [← F50.Common.pelt_mulSingle cs χ σ pres hP (π j) q']
      exact F50.Common.mem_stabF_pelt cs χ σ pres hP _
    have hmem' : n⁻¹ * pres.iota (π j) q' * n ∈ stabF cs σ := by
      have := (Subgroup.mem_set_normalizer_iff''.mp hn (pres.iota (π j) q')).mp hmem
      exact this
    obtain ⟨g, hg⟩ := F50.Common.exists_pelt cs χ σ pres hP _ hmem'
    have heq : pelt pres (Pi.mulSingle (π j) q') = n * pelt pres g * n⁻¹ := by
      rw [hg, F50.Common.pelt_mulSingle cs χ σ pres hP]
      group
    have hsupp : ∀ k, k ≠ j → g k = 1 := by
      apply step3 g (Pi.mulSingle (π j) q') _ heq
      intro k hk
      rw [Pi.mulSingle_eq_of_ne hk]
    refine ⟨g j, ?_⟩
    rw [← F50.Common.pelt_mulSingle cs χ σ pres hP j (g j), ← F50.Common.eq_mulSingle_of_ne pres g j hsupp,
      ← heq, F50.Common.pelt_mulSingle cs χ σ pres hP]

end Exports

end Faith

end F50
