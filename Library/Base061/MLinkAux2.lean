/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base061.FrameApi
public import Library.Base061.LinkTr
public import Library.Base061.MLinkAux1
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base045.Main
public import Library.Base053.Shared
public import Library.Base053.WtApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace MLinkAux2

/-! ## 1. Generic lemmas -/

/-- A right inverse of `U` on `S`, as a total function, exists when the source of `U` is nonempty or the domain is empty. -/
theorem exists_section {α β γ : Type*} (U : α → β) (S : Set α) (D : Set γ) (Φ : γ → β)
    (hne : Nonempty α ∨ IsEmpty γ) (h : ∀ x ∈ D, ∃ a ∈ S, U a = Φ x) :
    ∃ Ψ : γ → α, ∀ x ∈ D, Ψ x ∈ S ∧ U (Ψ x) = Φ x := by
  classical
  rcases hne with hα | hγ
  · refine ⟨fun x => if hx : x ∈ D then (h x hx).choose else Classical.choice hα, fun x hx => ?_⟩
    simp only [hx, ↓reduceDIte]
    exact ⟨(h x hx).choose_spec.1, (h x hx).choose_spec.2⟩
  · exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- The setwise stabiliser of a face `t` of `CPF(W)` acts on the vertices of the link of `t`. -/
theorem act_mem_verts_link {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : Finset (CPFVtx B)) (a : W) (ha : a ∈ stabF cs t)
    (v : CPFVtx B) (hv : v ∈ verts (link (cpf cs χ) t)) : act cs a v ∈ verts (link (cpf cs χ) t) := by
  have hat : t.image (act cs a) = t := ha
  have hinj : Function.Injective (act cs a) := by
    intro x y h
    have := congrArg (act cs a⁻¹) h
    rwa [F18.OptApi.act_inv_act, F18.OptApi.act_inv_act] at this
  rw [F18.OptApi.mem_verts_iff_singleton] at hv ⊢
  simp only [link, Finset.mem_filter] at hv ⊢
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · have := F16.act_mem_cpf cs χ {v} h1 a
    rwa [Finset.image_singleton] at this
  · have := (Finset.disjoint_image hinj (s := {v}) (t := t)).2 h2
    rwa [hat, Finset.image_singleton] at this
  · have := F16.act_mem_cpf cs χ ({v} ∪ t) h3 a
    rwa [Finset.image_union, Finset.image_singleton, hat] at this

/-! ## 2. The vertex map `Ψ := U⁻¹ ∘ Φ` -/

section Vertex

variable {B W : Type} [Group W]

/-- The link, in the `j`-th factor `CPF(Q_j)`, of the `j`-th fibre of `τ` (a face of `CPF(P)`). -/
noncomputable abbrev fibLink (pres : ParaPres B W) (τ : Finset (PVtx pres)) (j : Fin pres.r) :
    Finset (Finset (CPFVtx (pres.Q j).B)) :=
  link (cpf (pres.Q j).cs (pres.Q j).chi) (F45.Fibre.fib j τ)

/-- The fibres of a face of `CPF(P)` are faces of the factors. -/
theorem fib_mem (pres : ParaPres B W) (τ : Finset (PVtx pres)) (hτ : τ ∈ cpfP pres) (j : Fin pres.r) :
    F45.Fibre.fib j τ ∈ cpf (pres.Q j).cs (pres.Q j).chi :=
  (F45.Fibre.mem_joinF_iff_fib (fun k => cpf (pres.Q k).cs (pres.Q k).chi) τ).1 hτ j

/-- The fibre links are complexes. -/
theorem fibLink_isComplex (pres : ParaPres B W) (τ : Finset (PVtx pres)) (hτ : τ ∈ cpfP pres)
    (j : Fin pres.r) : IsComplex (fibLink pres τ j) :=
  LinkTr.isComplex_link _ (F16.cpf_isComplex (pres.Q j).cs (pres.Q j).chi) _ (fib_mem pres τ hτ j)

theorem link_eq_joinF (pres : ParaPres B W) (τ : Finset (PVtx pres)) :
    link (cpfP pres) τ = joinF fun j => fibLink pres τ j := by
  have h := F45.link_joinF (fun j => cpf (pres.Q j).cs (pres.Q j).chi) (fun j => F45.Fibre.fib j τ)
  rw [F45.Fibre.enc_fib τ] at h
  exact h

/-- The factorwise vertex map `(j, v) ↦ (j, Ψj j v)` from `CPF(P)` to the join of the `CPF(pj j)`. -/
noncomputable def phiMap (pres : ParaPres B W) (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G)
    (Ψj : ∀ j, CPFVtx (pres.Q j).B → PVtx (pj j)) (x : PVtx pres) : Σₗ j, PVtx (pj j) :=
  toLex (⟨(ofLex x).1, Ψj (ofLex x).1 (ofLex x).2⟩ : Σ j, PVtx (pj j))

variable (pres : ParaPres B W) (τ : Finset (PVtx pres)) (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G)
  (Ψj : ∀ j, CPFVtx (pres.Q j).B → PVtx (pj j))

/-- The vertex map `Ψ := U⁻¹ ∘ Φ` from the link of `τ` onto `CPF` of the merged presentation exists and is a
simplicial isomorphism, equivariant for the factor actions. -/
theorem vertex_side (hτ : τ ∈ cpfP pres)
    (hbij : ∀ j, Set.BijOn (Ψj j) ↑(verts (fibLink pres τ j)) ↑(verts (cpfP (pj j))))
    (hface : ∀ j, ∀ s ⊆ verts (fibLink pres τ j), s ∈ fibLink pres τ j ↔ s.image (Ψj j) ∈ cpfP (pj j))
    (heq : ∀ j (g : ∀ k, ((pj j).Q k).G), ∀ x ∈ verts (fibLink pres τ j),
      Ψj j (act (pres.Q j).cs (pelt (pj j) g) x) = pact (pj j) g (Ψj j x))
    {r' : ℕ} (ε : Fin r' ≃ Σ j, Fin (pj j).r)
    (U : PVtx (MLinkAux1.mergePres pres pj ε) → Σₗ j, PVtx (pj j))
    (hU1 : ∀ (m : Fin r') (x : CPFVtx ((MLinkAux1.mergePres pres pj ε).Q m).B),
      U (toLex (⟨m, x⟩ : Σ m, CPFVtx ((MLinkAux1.mergePres pres pj ε).Q m).B)) =
        toLex (⟨(ε m).1, toLex (⟨(ε m).2, x⟩ : Σ k, CPFVtx ((pj (ε m).1).Q k).B)⟩ : Σ j, PVtx (pj j)))
    (hU2 : Set.BijOn U ↑(verts (cpfP (MLinkAux1.mergePres pres pj ε))) ↑(verts (joinF fun j => cpfP (pj j))))
    (hU3 : ∀ t ⊆ verts (cpfP (MLinkAux1.mergePres pres pj ε)),
      t ∈ cpfP (MLinkAux1.mergePres pres pj ε) ↔ t.image U ∈ joinF fun j => cpfP (pj j))
    (hne : Nonempty (PVtx (MLinkAux1.mergePres pres pj ε)) ∨ IsEmpty (PVtx pres)) :
    ∃ Ψ : PVtx pres → PVtx (MLinkAux1.mergePres pres pj ε),
      Set.BijOn Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP (MLinkAux1.mergePres pres pj ε))) ∧
      (∀ t ⊆ verts (link (cpfP pres) τ),
        t ∈ link (cpfP pres) τ ↔ t.image Ψ ∈ cpfP (MLinkAux1.mergePres pres pj ε)) ∧
      ∀ (h : ∀ j k, ((pj j).Q k).G) (g : ∀ j, (pres.Q j).G), g = (fun j => pelt (pj j) (h j)) →
        τ.image (pact pres g) = τ → ∀ x ∈ verts (link (cpfP pres) τ),
          Ψ (pact pres g x) = pact (MLinkAux1.mergePres pres pj ε) (fun m => h (ε m).1 (ε m).2) (Ψ x) := by
  classical
  have hXc := fibLink_isComplex pres τ hτ
  have hmv := F45.Fibre.mem_verts_joinF_iff (fun j => fibLink pres τ j) hXc
  have hYc : ∀ j, IsComplex (cpfP (pj j)) := fun j => F18.OptApi.cpfP_isComplex (pj j)
  obtain ⟨hΦbij, hΦface, -⟩ := F45.joinF_map (fun j => fibLink pres τ j) (fun j => cpfP (pj j)) hXc hYc Ψj
    hbij hface
  rw [link_eq_joinF pres τ]
  have hsec : ∀ x ∈ (↑(verts (joinF fun j => fibLink pres τ j)) : Set (PVtx pres)),
      ∃ a ∈ (↑(verts (cpfP (MLinkAux1.mergePres pres pj ε))) : Set (PVtx (MLinkAux1.mergePres pres pj ε))),
        U a = phiMap pres pj Ψj x := by
    intro x hx
    obtain ⟨a, ha, hUa⟩ := hU2.surjOn (hΦbij.mapsTo hx)
    exact ⟨a, ha, hUa⟩
  obtain ⟨Ψ, hΨ⟩ := exists_section U _ _ (phiMap pres pj Ψj) hne hsec
  refine ⟨Ψ, ⟨fun x hx => (hΨ x hx).1, ?_, ?_⟩, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ h12
    apply hΦbij.injOn hx₁ hx₂
    show phiMap pres pj Ψj x₁ = phiMap pres pj Ψj x₂
    rw [← (hΨ x₁ hx₁).2, ← (hΨ x₂ hx₂).2, h12]
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hΦbij.surjOn (hU2.mapsTo hy)
    refine ⟨x, hx, ?_⟩
    apply hU2.injOn (hΨ x hx).1 hy
    rw [(hΨ x hx).2]
    exact hxy
  · intro t ht
    have h1 : t ∈ joinF (fun j => fibLink pres τ j) ↔ t.image (phiMap pres pj Ψj) ∈ joinF fun j => cpfP (pj j) :=
      hΦface t ht
    have h2 : t.image Ψ ⊆ verts (cpfP (MLinkAux1.mergePres pres pj ε)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (hΨ x (ht hx)).1
    have h3 : (t.image Ψ).image U = t.image (phiMap pres pj Ψj) := by
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (hΨ x (ht hx)).2.symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Ψ x, ⟨x, hx, rfl⟩, (hΨ x (ht hx)).2⟩
    rw [h1, ← h3]
    exact (hU3 _ h2).symm
  · intro h g hg hgτ x hx
    subst hg
    let D : (Σₗ j, PVtx (pj j)) → Σₗ j, PVtx (pj j) := fun z =>
      toLex (⟨(ofLex z).1, pact (pj (ofLex z).1) (h (ofLex z).1) (ofLex z).2⟩ : Σ j, PVtx (pj j))
    have E1 : ∀ y, U (pact (MLinkAux1.mergePres pres pj ε) (fun m => h (ε m).1 (ε m).2) y) = D (U y) := by
      intro y
      obtain ⟨m, x, rfl⟩ := F45.Fibre.exists_eq_toLex y
      rw [F53.Shared.pact_toLex, hU1, hU1]
      rfl
    have E2 : ∀ x ∈ verts (joinF fun j => fibLink pres τ j),
        phiMap pres pj Ψj (pact pres (fun j => pelt (pj j) (h j)) x) = D (phiMap pres pj Ψj x) := by
      intro x hx
      obtain ⟨j, v, rfl⟩ := F45.Fibre.exists_eq_toLex x
      have hv : v ∈ verts (fibLink pres τ j) := (hmv (toLex (⟨j, v⟩ : Σ j, CPFVtx (pres.Q j).B))).1 hx
      show toLex (⟨j, Ψj j (act (pres.Q j).cs (pelt (pj j) (h j)) v)⟩ : Σ j, PVtx (pj j)) =
        toLex (⟨j, pact (pj j) (h j) (Ψj j v)⟩ : Σ j, PVtx (pj j))
      rw [heq j (h j) v hv]
    have E3 : ∀ x ∈ verts (joinF fun j => fibLink pres τ j),
        pact pres (fun j => pelt (pj j) (h j)) x ∈ verts (joinF fun j => fibLink pres τ j) := by
      intro x hx
      obtain ⟨j, v, rfl⟩ := F45.Fibre.exists_eq_toLex x
      have hv : v ∈ verts (fibLink pres τ j) := (hmv (toLex (⟨j, v⟩ : Σ j, CPFVtx (pres.Q j).B))).1 hx
      have h4 := act_mem_verts_link (pres.Q j).cs (pres.Q j).chi (F45.Fibre.fib j τ) (pelt (pj j) (h j))
        ((FrameApi.image_pact_eq_iff pres τ (fun j => pelt (pj j) (h j))).1 hgτ j) v hv
      exact (hmv (toLex (⟨j, act (pres.Q j).cs (pelt (pj j) (h j)) v⟩ : Σ j, CPFVtx (pres.Q j).B))).2 h4
    have hΨx := hΨ x hx
    have hΨgx := hΨ _ (E3 x hx)
    have hmem : pact (MLinkAux1.mergePres pres pj ε) (fun m => h (ε m).1 (ε m).2) (Ψ x) ∈
        verts (cpfP (MLinkAux1.mergePres pres pj ε)) :=
      F53.Shared.pact_mem_verts _ _ hΨx.1
    apply hU2.injOn hΨgx.1 hmem
    rw [hΨgx.2, E2 x hx, ← hΨx.2, E1]

end Vertex

end MLinkAux2

end F61
