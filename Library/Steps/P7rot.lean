/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Cap52
public import Library.Steps.Cap52l
public import Library.Steps.Cap52b
public import Library.Steps.P7p52d

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7ROT

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Proposition 5.3 of the earlier paper on parabolic geometry and homology (The rotation)**, whole: for every finite irreducible Coxeter system of rank at least 2,
with `h` the Coxeter number and `R` the rotation of the vertices of `CPF`:
(a) `R` has order exactly `h + 2`;
(b) the lines spanned by the vertex vectors are exactly the one-dimensional flats, and the vertices on the line of a vertex are `h + 2` in number and form its `R`-orbit;
(c) for `0 < k < h + 2`, `R^k` fixes no vertex and maps no non-empty face onto itself;
(d) for `0 < k < h + 2` the chain map of `R^k` keeps the rational top cycles and has trace `(-1)^n` on them. -/
def UNIT_P7ROT : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B →
    -- (a)
    ((∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[Q.chi.order + 2] v = v) ∧
      ∀ k : ℕ, 0 < k → k < Q.chi.order + 2 → ∃ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[k] v ≠ v) ∧
    -- (b)
    ((∀ L : Submodule ℝ (Q.B →₀ ℝ), (Module.finrank ℝ L = 1 ∧ P2T1.IsFlat Q.cs L) ↔ ∃ v ∈ verts (cpf Q.cs Q.chi), L = Submodule.span ℝ {v.pt}) ∧
      ∀ v ∈ verts (cpf Q.cs Q.chi),
        (∀ u ∈ verts (cpf Q.cs Q.chi), u.pt ∈ Submodule.span ℝ {v.pt} ↔ ∃ k : ℕ, k < Q.chi.order + 2 ∧ (Rx Q.chi)^[k] v = u) ∧
        {u | u ∈ verts (cpf Q.cs Q.chi) ∧ u.pt ∈ Submodule.span ℝ {v.pt}}.ncard = Q.chi.order + 2) ∧
    ∀ k : ℕ, 0 < k → k < Q.chi.order + 2 →
      -- (c)
      ((∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[k] v ≠ v) ∧ ∀ s ∈ cpf Q.cs Q.chi, s.Nonempty → s.image ((Rx Q.chi)^[k]) ≠ s) ∧
      -- (d)
      ∃ hT : ∀ z ∈ P7SMOD.topQ Q, P7SMOD.pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) ((Rx Q.chi)^[k]) z ∈ P7SMOD.topQ Q,
        LinearMap.trace ℚ (P7SMOD.topQ Q) ((P7SMOD.pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) ((Rx Q.chi)^[k])).restrict hT) = (-1 : ℚ) ^ Fintype.card Q.B

end P7ROT

open F16 F18 in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite in
theorem P7ROT.unitProof_P7ROT : P7ROT.UNIT_P7ROT := by
  classical
  intro Q hn
  obtain ⟨ha, hc⟩ := CAP52.unitProof_CAP52 Q
  refine ⟨ha, ⟨fun L => CAP52L.unitProof_CAP52L Q L, fun v hv => ?_⟩, fun k hk hk' => ⟨hc k hk hk', ?_⟩⟩
  · obtain ⟨h1, h2⟩ := CAP52B.unitProof_CAP52B Q v hv
    have hm : ∀ u : CPFVtx Q.B, u.pt ∈ Submodule.span ℝ {v.pt} ↔ ∃ c : ℝ, u.pt = c • v.pt := fun u =>
      Submodule.mem_span_singleton.trans ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩
    refine ⟨fun u hu => (hm u).trans (h1 u hu), ?_⟩
    rw [← h2, ← Set.ncard_coe_finset]
    congr 1
    ext u
    simp only [Set.mem_setOf_eq, Finset.coe_filter, hm]
  · obtain ⟨h1, h2⟩ := P7P52D.unitProof_P7P52D Q hn k hk hk'
    exact ⟨h1, h2 _ fun z => rfl⟩
