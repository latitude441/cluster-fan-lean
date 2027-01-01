/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Tools486.Main
public import Library.StepsRd.T487main.Help
public import Library.Base047.Main
public import Library.Base018.MainOpt
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT487

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 1. Fixed spaces and the normal form -/

/-- `Fix(u δ) ⊆ V`: the vectors `y` with `σ(u) (δ y) = y` (`δ` applied first, as in `pieceT Q none u δ`). -/
noncomputable def fixTw (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  LinearMap.ker ((F16.CoxeterSystem.geometricRepresentation Q.cs u).comp (Finsupp.lmapDomain ℝ ℝ δ) -
    LinearMap.id)

/-- `d = dim Fix(u δ) - 1` (the degree of Theorem 2.5). -/
noncomputable def dTw (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) : ℤ :=
  (Module.finrank ℝ (fixTw Q u δ) : ℤ) - 1

/-- **Normal form** (Lemma 2.1's conclusion) for `u δ` with the subset `J` of simple reflections: `δ(J) = J`,
`u ∈ Q_J`, and `Fix(u δ) = Fix(Q_J)^δ` = the vectors orthogonal to every `α_i`, `i ∈ J`, and fixed by `δ`. -/
def IsNF (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (J : Finset Q.B) : Prop :=
  J.image δ = J ∧ u ∈ F16.parabolic Q.cs (↑J : Set Q.B) ∧
    ∀ y : Q.B →₀ ℝ, y ∈ fixTw Q u δ ↔
      ((∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) y = 0) ∧ Finsupp.mapDomain δ y = y)

/-- `K(E) ⊆ CPF(Q)` for `E = Fix(Q_J)`: the faces all of whose points are orthogonal to every `α_i`, `i ∈ J`. -/
noncomputable def KE (Q : CoxFactor) (J : Finset Q.B) : Finset (Finset (CPFVtx Q.B)) :=
  (cpf Q.cs Q.chi).filter fun s =>
    ∀ v ∈ s, ∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) v.pt = 0

/-! ## 2. The three named Props (one step of the hand proof each) -/

/-- **TwNF (Lemma 2.1, normal form)**: for every factor `Q`, `u ∈ Q` and colour-preserving diagram involution
`δ ≠ 1`, there are `q ∈ Q` and `J ⊆ B` such that for `q'` = `δ(q)` (any `q'` with `δ ∘ σ(q) = σ(q') ∘ δ`), the
element `q u q'⁻¹` is in normal form with `J`. -/
def TwNF : Prop :=
  ∀ (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → δ ≠ 1 →
    ∃ (q : Q.G) (J : Finset Q.B), ∀ q' : Q.G,
      (∀ y : Q.B →₀ ℝ, Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs q y) =
        F16.CoxeterSystem.geometricRepresentation Q.cs q' (Finsupp.mapDomain δ y)) →
      IsNF Q (q * u * q'⁻¹) δ J

/-- **TwSC (Lemma 2.2, same chamber)**: for every factor `Q`, colour-preserving diagram involution `δ ≠ 1`,
almost positive root `a` and root `β`: if `(β, x_a + x_{δ a}) = 0` then `(β, x_a) = 0` and `(β, x_{δ a}) = 0`
(`x_a`, `x_{δ a}` lie in one closed Coxeter chamber; trivial when `δ a = a`). -/
def TwSC : Prop :=
  ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → δ ≠ 1 →
    ∀ a ∈ aPos Q.cs, ∀ β ∈ roots Q.cs,
      F16.CoxeterMatrix.geometricForm Q.M β (xv Q.chi a + xv Q.chi (Finsupp.mapDomain δ a)) = 0 →
        F16.CoxeterMatrix.geometricForm Q.M β (xv Q.chi a) = 0 ∧
          F16.CoxeterMatrix.geometricForm Q.M β (xv Q.chi (Finsupp.mapDomain δ a)) = 0

/-- **Tw25 (Theorem 2.5 (d) with the dimension count of its proof, step 4)**: in normal form `(u, J)`, the complex
`O_δ(K(E))`, `E = Fix(Q_J)`, has `H~_i = 0` for every `i ≠ d = dim Fix(u δ) - 1`, and dimension at most `d`. -/
def Tw25 : Prop :=
  ∀ (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (J : Finset Q.B), IsColDiag Q δ → δ * δ = 1 → δ ≠ 1 →
    IsNF Q u δ J →
      (∀ i : ℤ, i ≠ dTw Q u δ → Subsingleton (homology (orbitC (KE Q J) (dact δ)) i)) ∧
        dim (orbitC (KE Q J) (dact δ)) ≤ dTw Q u δ

/-! ## 3. Proved steps -/

/-- **δ(q) exists**: a colour-preserving diagram automorphism `δ` intertwines `σ(q)` with `σ(q')` for some `q'`. -/
theorem exists_dconj (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (q : Q.G) :
    ∃ q' : Q.G, ∀ y : Q.B →₀ ℝ, Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs q y) =
      F16.CoxeterSystem.geometricRepresentation Q.cs q' (Finsupp.mapDomain δ y) := by
  obtain ⟨φ, -, hφ⟩ := HXT487Aux.exists_dhom Q δ hδ
  exact ⟨φ q, hφ q⟩

/-- **Conjugation isomorphism** (2.1, "conjugating `v D` by `q`"): if `δ ∘ σ(q) = σ(q') ∘ δ`, then
`O_{u δ}(CPF(Q)) ≅ O_{(q u q'⁻¹) δ}(CPF(Q))`. -/
theorem piece_conj (Q : CoxFactor) (u q q' : Q.G) (δ : Equiv.Perm Q.B)
    (hq : ∀ y : Q.B →₀ ℝ, Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs q y) =
      F16.CoxeterSystem.geometricRepresentation Q.cs q' (Finsupp.mapDomain δ y)) :
    SimpIso (piece Q none u δ) (piece Q none (q * u * q'⁻¹) δ) := by
  have hY := F16.cpf_isComplex Q.cs Q.chi
  have hT : ∀ v ∈ verts (cpf Q.cs Q.chi),
      pieceT Q none (q * u * q'⁻¹) δ (act Q.cs q v) = act Q.cs q (pieceT Q none u δ v) := by
    intro v _
    have hd : dact δ (act Q.cs q v) = act Q.cs q' (dact δ v) := by
      show CPFVtx.mk (Finsupp.mapDomain δ v.root)
          (Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs q v.pt)) =
        CPFVtx.mk (Finsupp.mapDomain δ v.root)
          (F16.CoxeterSystem.geometricRepresentation Q.cs q' (Finsupp.mapDomain δ v.pt))
      rw [hq]
    show act Q.cs (q * u * q'⁻¹) (dact δ (act Q.cs q v)) = act Q.cs q (act Q.cs u (dact δ v))
    rw [hd, F18.OptApi.act_act, F18.OptApi.act_act, inv_mul_cancel_right]
  show SimpIso (orbitC (cpf Q.cs Q.chi) (pieceT Q none u δ))
    (orbitC (cpf Q.cs Q.chi) (pieceT Q none (q * u * q'⁻¹) δ))
  refine F18.JoinApi.orbitC_transport_full (cpf Q.cs Q.chi) (pieceT Q none u δ) (cpf Q.cs Q.chi)
    (pieceT Q none (q * u * q'⁻¹) δ) hY hY ⟨act Q.cs q, F18.PieceSwap.act_injective Q.cs q⟩ ?_ ?_ hT
  · intro s
    simp only [Finset.map_eq_image, Function.Embedding.coeFn_mk]
    constructor
    · intro hs
      exact F16.act_mem_cpf Q.cs Q.chi s hs q
    · intro hs
      have h := F16.act_mem_cpf Q.cs Q.chi _ hs q⁻¹
      rwa [Finset.image_image,
        show act Q.cs q⁻¹ ∘ act Q.cs q = id from funext (F18.OptApi.act_inv_act Q.cs q),
        Finset.image_id] at h
  · intro v' hv'
    exact ⟨act Q.cs q⁻¹ v', F18.OptApi.act_mem_verts Q.cs Q.chi q⁻¹ v' hv',
      F18.OptApi.act_act_inv Q.cs q v'⟩

/-- **Lemma 2.3 (twisted pure equality)**: in normal form `(u, J)`, `O_{u δ}(CPF(Q)) = O_δ(K(E))`, given TwSC. -/
theorem piece_eq_KE (hS : TwSC) (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (J : Finset Q.B)
    (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hJ : IsNF Q u δ J) :
    piece Q none u δ = orbitC (KE Q J) (dact δ) := by
  obtain ⟨hJδ, huJ, hfix⟩ := hJ
  obtain ⟨φ, hφs, hφ⟩ := HXT487Aux.exists_dhom Q δ hδ
  have hδδi : ∀ j : Q.B, δ (δ j) = j := fun j => by
    show (δ * δ) j = j
    rw [hδ2]
    rfl
  have hδδ : ∀ x : Q.B →₀ ℝ, Finsupp.mapDomain δ (Finsupp.mapDomain δ x) = x := by
    intro x
    rw [← Finsupp.mapDomain_comp]
    have h1 : (⇑δ ∘ ⇑δ) = id := funext hδδi
    rw [h1, Finsupp.mapDomain_id]
  have hδE : ∀ y : Q.B →₀ ℝ, (∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) y = 0) →
      ∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Finsupp.mapDomain δ y) = 0 := by
    intro y hy j hj
    have hδj : δ j ∈ J := by
      rw [← hJδ]
      exact Finset.mem_image_of_mem δ hj
    rw [HXT487Aux.form_simple_eq_zero_iff Q.cs]
    have h := hφ (Q.cs.simple (δ j)) y
    rw [hφs, hδδi, (HXT487Aux.form_simple_eq_zero_iff Q.cs (δ j) y).1 (hy (δ j) hδj)] at h
    exact h.symm
  have hTD : ∀ v : CPFVtx Q.B, (∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) v.pt = 0) →
      pieceT Q none u δ v = dact δ v := by
    intro v hv
    show CPFVtx.mk (Finsupp.mapDomain δ v.root)
        (F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ v.pt)) =
      CPFVtx.mk (Finsupp.mapDomain δ v.root) (Finsupp.mapDomain δ v.pt)
    rw [HXT487Aux.parabolic_fix Q.cs J u huJ _ (hδE v.pt hv)]
  have hinv : ∀ s ∈ cpf Q.cs Q.chi, s.image (pieceT Q none u δ) = s →
      ∀ v ∈ s, ∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) v.pt = 0 := by
    intro s hs hsT v hv i hi
    obtain ⟨f, hf, w, rfl⟩ := (HXT487Aux.mem_cpf_iff Q.cs Q.chi s).1 hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    have hT : ∀ x ∈ f.image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi a)⟩ :
        CPFVtx Q.B)), pieceT Q none u δ x ∈ f.image (fun a =>
          (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi a)⟩ : CPFVtx Q.B)) := by
      intro x hx
      rw [← hsT]
      exact Finset.mem_image_of_mem _ hx
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 (hT _ hv)
    have hbr : b = Finsupp.mapDomain δ a := congrArg CPFVtx.root hbe
    subst hbr
    have hpt1 : F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi (Finsupp.mapDomain δ a)) =
        F16.CoxeterSystem.geometricRepresentation Q.cs u
          (Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi a))) :=
      congrArg CPFVtx.pt hbe
    obtain ⟨c, -, hce⟩ := Finset.mem_image.1 (hT _ (Finset.mem_image_of_mem _ hb))
    have hcr : c = Finsupp.mapDomain δ (Finsupp.mapDomain δ a) := congrArg CPFVtx.root hce
    rw [hδδ] at hcr
    subst hcr
    have hpt2 : F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi c) =
        F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ
          (F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi (Finsupp.mapDomain δ c)))) :=
      congrArg CPFVtx.pt hce
    have hsum : F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi c) +
        F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi (Finsupp.mapDomain δ c)) ∈ fixTw Q u δ := by
      unfold fixTw
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_add, map_add, ← hpt1, ← hpt2, LinearMap.id_apply, add_comm, sub_self]
    have hE := ((hfix _).1 hsum).1 i hi
    have hβ : F16.CoxeterSystem.geometricRepresentation Q.cs w⁻¹ (F16.simpleRoot i) ∈ roots Q.cs :=
      F16.Glue.geometricRepresentation_mem_roots Q.cs w⁻¹ (F16.Glue.simpleRoot_mem_roots Q.cs i)
    have key : ∀ z : Q.B →₀ ℝ, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation Q.cs w z) = F16.CoxeterMatrix.geometricForm Q.M
          (F16.CoxeterSystem.geometricRepresentation Q.cs w⁻¹ (F16.simpleRoot i)) z := by
      intro z
      rw [← F16.Glue.geometricForm_geometricRepresentation Q.cs w
        (F16.CoxeterSystem.geometricRepresentation Q.cs w⁻¹ (F16.simpleRoot i)) z,
        F16.Glue.geometricRepresentation_apply_inv_apply]
    have hc' : c ∈ aPos Q.cs := by
      simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hf
      exact hf.1 ha
    have h2 := hS Q δ hδ hδ2 hδ1 c hc' _ hβ (by rw [← key, map_add]; exact hE)
    show F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi c)) = 0
    rw [key]
    exact h2.1
  exact HXT487Aux.orbitC_eq_filter (cpf Q.cs Q.chi) (pieceT Q none u δ) (dact δ)
    (fun v => ∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) v.pt = 0) _ (fun _ => Iff.rfl)
    hinv hTD

/-- **Normal-form pieces have lower vanishing**: TwSC (through 2.3) and Tw25 give lower vanishing in normal form. -/
theorem lowerVanishing_of_nf (hS : TwSC) (h25 : Tw25) (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B)
    (J : Finset Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hJ : IsNF Q u δ J) :
    LowerVanishing (piece Q none u δ) := by
  intro i hi
  rw [piece_eq_KE hS Q u δ J hδ hδ2 hδ1 hJ] at hi ⊢
  obtain ⟨hG, hD⟩ := h25 Q u δ J hδ hδ2 hδ1 hJ
  exact hG i (ne_of_lt (lt_of_lt_of_le hi hD))

/-! ## 4. The target -/

/--  Named hypotheses: `hN`, `hS`, `h25`. -/
theorem pieceLV_twist_of (hN : TwNF) (hS : TwSC) (h25 : Tw25) : PieceLV_twist := by
  intro Q u δ hδ hδ2 hδ1 _ _
  obtain ⟨q, J, hq⟩ := hN Q u δ hδ hδ2 hδ1
  obtain ⟨q', hq'⟩ := exists_dconj Q δ hδ q
  exact (F16.Glue.simpIso_lowerVanishing _ _ (piece_conj Q u q q' δ hq')).2
    (lowerVanishing_of_nf hS h25 Q (q * u * q'⁻¹) δ J hδ hδ2 hδ1 (hq q' hq'))

end HXT487
