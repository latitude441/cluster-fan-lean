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

namespace LemmaD

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-! ## Internal: root maps on `±α_k` -/

section Internal

open Classical

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : Bicolouring cs)

omit [Fintype B] in
theorem sr_self (j : B) : (simpleRoot j : B →₀ ℝ) j = 1 := Glue.simpleRoot_apply_self j

omit [Fintype B] in
theorem sr_ne {j k : B} (h : j ≠ k) : (simpleRoot j : B →₀ ℝ) k = 0 := by
  unfold simpleRoot
  rw [Finsupp.single_apply, if_neg h]

omit [Fintype B] in
theorem neg_ne_pos (i j : B) : -(simpleRoot i : B →₀ ℝ) ≠ simpleRoot j := by
  intro h
  have h0 := congrArg (fun f : B →₀ ℝ => f i) h
  simp only [Finsupp.neg_apply, sr_self] at h0
  by_cases hji : j = i
  · subst hji
    rw [sr_self] at h0
    norm_num at h0
  · rw [sr_ne hji] at h0
    norm_num at h0

omit [Fintype B] in
theorem neg_inj_root (i j : B) (h : -(simpleRoot i : B →₀ ℝ) = -simpleRoot j) : i = j := by
  have h1 := neg_injective h
  have h0 := congrArg (fun f : B →₀ ℝ => f i) h1
  by_contra hij
  rw [sr_self, sr_ne (Ne.symm hij)] at h0
  norm_num at h0

theorem sphi_black_neg' {k : B} (hc : χ.colour k = true) : Sphi χ (-simpleRoot k) = simpleRoot k := by
  have h2 : ∃ j, χ.colour j = true ∧ (-simpleRoot k = simpleRoot j ∨ -simpleRoot k = -simpleRoot j) :=
    ⟨k, hc, Or.inr rfl⟩
  have h1 : ¬ ∃ j, χ.colour j = false ∧ -simpleRoot k = -simpleRoot j := by
    rintro ⟨j, hj, hjk⟩
    have := neg_inj_root k j hjk
    subst this
    rw [hc] at hj
    exact absurd hj (by decide)
  unfold Sphi
  rw [if_neg h1, if_pos h2, neg_neg]

theorem sphi_black_pos' {k : B} (hc : χ.colour k = true) : Sphi χ (simpleRoot k) = -simpleRoot k := by
  have h2 : ∃ j, χ.colour j = true ∧ (simpleRoot k = simpleRoot j ∨ simpleRoot k = -simpleRoot j) :=
    ⟨k, hc, Or.inl rfl⟩
  have h1 : ¬ ∃ j, χ.colour j = false ∧ (simpleRoot k : B →₀ ℝ) = -simpleRoot j := by
    rintro ⟨j, -, hjk⟩
    exact neg_ne_pos j k hjk.symm
  unfold Sphi
  rw [if_neg h1, if_pos h2]

theorem sphi_white_neg' {k : B} (hc : χ.colour k = false) : Sphi χ (-simpleRoot k) = -simpleRoot k := by
  have h1 : ∃ j, χ.colour j = false ∧ -simpleRoot k = -simpleRoot j := ⟨k, hc, rfl⟩
  unfold Sphi
  rw [if_pos h1]

theorem rphi_white_pos' {k : B} (hc : χ.colour k = false) : Rphi χ (simpleRoot k) = -simpleRoot k := by
  have h1 : ∃ j, χ.colour j = false ∧ simpleRoot k = simpleRoot j := ⟨k, hc, rfl⟩
  unfold Rphi
  rw [if_pos h1]

theorem rphi_black_neg' {k : B} (hc : χ.colour k = true) : Rphi χ (-simpleRoot k) = simpleRoot k := by
  have h1 : ¬ ∃ j, χ.colour j = false ∧ -simpleRoot k = simpleRoot j := by
    rintro ⟨j, -, hjk⟩
    exact neg_ne_pos k j hjk
  have h2 : ∃ j, χ.colour j = true ∧ -simpleRoot k = -simpleRoot j := ⟨k, hc, rfl⟩
  unfold Rphi
  rw [if_neg h1, if_pos h2, neg_neg]

theorem prod_apply_eq (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' _ (F16.Glue.toF9 χ) b v

theorem prod_mul_self_eq (b : Bool) : χ.prod b * χ.prod b = 1 :=
  F9.Bic.prod_mul_self' _ (F16.Glue.toF9 χ) b

theorem prod_white_simple {k : B} (hc : χ.colour k = false) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot k) = -simpleRoot k := by
  rw [prod_apply_eq χ false (simpleRoot k)]
  rw [Finset.sum_eq_single k]
  · rw [Glue.geometricForm_simpleRoot_self]
    module
  · intro i hi hik
    have hci : χ.colour i = false := (Finset.mem_filter.mp hi).2
    rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hik (by rw [hci, hc])]
    simp
  · intro hk
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hc⟩) hk

theorem prod_black_simple_coeff {k : B} (hc : χ.colour k = false) :
    (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot k)) k = 1 := by
  rw [prod_apply_eq χ true (simpleRoot k), Finsupp.sub_apply, Finset.sum_apply', sr_self]
  rw [Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hci : χ.colour i = true := (Finset.mem_filter.mp hi).2
  have hik : i ≠ k := by
    rintro rfl
    rw [hc] at hci
    exact absurd hci (by decide)
  rw [Finsupp.smul_apply, sr_ne hik, smul_zero]

theorem rphi_white_neg' {k : B} (hc : χ.colour k = false) :
    Rphi χ (-simpleRoot k) = CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot k) := by
  have h1 : ¬ ∃ j, χ.colour j = false ∧ -simpleRoot k = simpleRoot j := by
    rintro ⟨j, -, hjk⟩
    exact neg_ne_pos k j hjk
  have h2 : ¬ ∃ j, χ.colour j = true ∧ -simpleRoot k = -simpleRoot j := by
    rintro ⟨j, hj, hjk⟩
    have := neg_inj_root k j hjk
    subst this
    rw [hc] at hj
    exact absurd hj (by decide)
  unfold Rphi
  rw [if_neg h1, if_neg h2, Glue.geometricRepresentation_mul_apply, map_neg, prod_white_simple χ hc, neg_neg]

theorem sphi_prod_black {k : B} (hc : χ.colour k = false) :
    Sphi χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot k)) = simpleRoot k := by
  have hco := prod_black_simple_coeff χ hc
  have h1 : ¬ ∃ j, χ.colour j = false ∧
      CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot k) = -simpleRoot j := by
    rintro ⟨j, -, hj⟩
    by_cases hjk : j = k
    · subst hjk
      rw [hj, Finsupp.neg_apply, sr_self] at hco
      norm_num at hco
    · rw [hj, Finsupp.neg_apply, sr_ne hjk] at hco
      norm_num at hco
  have h2 : ¬ ∃ j, χ.colour j = true ∧
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot k) = simpleRoot j ∨
       CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot k) = -simpleRoot j) := by
    rintro ⟨j, hj, hj'⟩
    have hjk : j ≠ k := by
      rintro rfl
      rw [hc] at hj
      exact absurd hj (by decide)
    rcases hj' with hj' | hj'
    · rw [hj', sr_ne hjk] at hco
      norm_num at hco
    · rw [hj', Finsupp.neg_apply, sr_ne hjk] at hco
      norm_num at hco
  unfold Sphi
  rw [if_neg h1, if_neg h2, ← Glue.geometricRepresentation_mul_apply, prod_mul_self_eq χ true,
    Glue.geometricRepresentation_one_apply]

/-- the root map of `F ∈ {id, S, SR}` -/
noncomputable def phiF : Option F16.Refl → (B →₀ ℝ) → (B →₀ ℝ)
  | none => id
  | some F16.Refl.S => Sphi χ
  | some F16.Refl.SR => fun a => Sphi χ (Rphi χ a)

/-- which colours `F` flips on `-α` -/
def flipB : Option F16.Refl → Bool → Bool
  | none, _ => false
  | some F16.Refl.S, c => c
  | some F16.Refl.SR, c => !c

theorem phiF_neg (F : Option F16.Refl) {k : B} :
    phiF χ F (-simpleRoot k) = if flipB F (χ.colour k) = true then simpleRoot k else -simpleRoot k := by
  cases F with
  | none => simp [phiF, flipB]
  | some F =>
    cases F with
    | S =>
      cases hc : χ.colour k
      · simp only [phiF, flipB, hc]
        rw [sphi_white_neg' χ hc]; simp
      · simp only [phiF, flipB, hc]
        rw [sphi_black_neg' χ hc]; simp
    | SR =>
      cases hc : χ.colour k
      · simp only [phiF, flipB, hc]
        rw [rphi_white_neg' χ hc, sphi_prod_black χ hc]; simp
      · simp only [phiF, flipB, hc]
        rw [rphi_black_neg' χ hc, sphi_black_pos' χ hc]; simp

theorem phiF_pos (F : Option F16.Refl) {k : B} (h : flipB F (χ.colour k) = true) :
    phiF χ F (simpleRoot k) = -simpleRoot k := by
  cases F with
  | none => simp [flipB] at h
  | some F =>
    cases F with
    | S =>
      have hc : χ.colour k = true := by simpa [flipB] using h
      simp only [phiF]
      rw [sphi_black_pos' χ hc]
    | SR =>
      have hc : χ.colour k = false := by simpa [flipB] using h
      simp only [phiF]
      rw [rphi_white_pos' χ hc, sphi_white_neg' χ hc]

theorem md_neg (δ : Equiv.Perm B) (k : B) :
    Finsupp.mapDomain δ (-(simpleRoot k : B →₀ ℝ)) = -simpleRoot (δ k) := by
  have h := map_neg (Finsupp.lmapDomain ℝ ℝ δ) (simpleRoot k)
  rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply] at h
  rw [h]
  unfold simpleRoot
  rw [Finsupp.mapDomain_single]

theorem md_pos (δ : Equiv.Perm B) (k : B) :
    Finsupp.mapDomain δ (simpleRoot k : B →₀ ℝ) = simpleRoot (δ k) := by
  unfold simpleRoot
  rw [Finsupp.mapDomain_single]

theorem root_pieceT (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (v : CPFVtx Q.B) :
    (pieceT Q F u δ v).root = phiF Q.chi F (Finsupp.mapDomain δ v.root) := by
  cases F with
  | none => rfl
  | some F =>
    cases F with
    | S => exact (F16.root_Rx_Sx Q.chi _).2.1
    | SR => exact (F16.root_Rx_Sx Q.chi _).2.2

end Internal

section Exports

/-- on a factor `Q` with a colour-preserving diagram automorphism
`δ`, if `T| = F ∘ u ∘ δ` (`F ∈ {id, S, SR}`) squares to an element of `Q` on the vertices of `CPF(Q)`, then `δ² = 1`
(elements act trivially on labels; `δ²` fixes every `-α`). -/
theorem lemmaD (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ)
    (p : Q.G) (hsq : ∀ v ∈ verts (cpf Q.cs Q.chi), pieceT Q F u δ (pieceT Q F u δ v) = act Q.cs p v) :
    δ * δ = 1 := by
  ext i
  have hv := F50.Common.neg_simple_mem_verts Q.cs Q.chi i
  have h := congrArg CPFVtx.root (hsq _ hv)
  rw [root_pieceT, root_pieceT] at h
  have hr : (⟨-simpleRoot i, xv Q.chi (-simpleRoot i)⟩ : CPFVtx Q.B).root = -simpleRoot i := rfl
  rw [hr, md_neg] at h
  have hcol : Q.chi.colour (δ (δ i)) = Q.chi.colour (δ i) := hδ.2 (δ i)
  have h' : phiF Q.chi F (Finsupp.mapDomain δ (phiF Q.chi F (-simpleRoot (δ i)))) =
      -simpleRoot (δ (δ i)) := by
    rw [phiF_neg]
    by_cases hb : flipB F (Q.chi.colour (δ i)) = true
    · rw [if_pos hb, md_pos]
      exact phiF_pos Q.chi F (by rw [hcol]; exact hb)
    · rw [if_neg hb, md_neg, phiF_neg, if_neg (by rw [hcol]; exact hb)]
  rw [h'] at h
  have h2 : (act Q.cs p ⟨-simpleRoot i, xv Q.chi (-simpleRoot i)⟩).root = -simpleRoot i := rfl
  rw [h2] at h
  have := neg_inj_root _ _ h
  simpa using this

theorem lemmaD_pres {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) (j : Fin pres.r) (F : Option F16.Refl)
    (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B) (hδ : IsColDiag (pres.Q j) δ)
    (hTj : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (pres.Q j) F u δ v⟩) :
    δ * δ = 1 := by
  refine lemmaD (pres.Q j) F u δ hδ (g2 j) ?_
  intro v hv
  have hx : (toLex ⟨j, v⟩ : PVtx pres) ∈ verts (cpfP pres) :=
    (F50.Common.mem_verts_cpfP pres j v).mpr hv
  have hv1 : pieceT (pres.Q j) F u δ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi) := by
    have h0 := hT.1.mapsTo hx
    rw [hTj v hv] at h0
    exact (F50.Common.mem_verts_cpfP pres j _).mp h0
  have h1 := hA2 _ hx
  rw [hTj v hv, hTj _ hv1, F50.Common.pact_mk] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.mp (toLex.injective h1)).2

end Exports

end LemmaD

end F50
