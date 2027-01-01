/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

namespace Rot

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## Generic simplicial-automorphism and kind-selection lemmas -/

theorem isSimpAut_congr {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T₁ T₂ : V → V)
    (h : ∀ v ∈ verts X, T₁ v = T₂ v) (hT : IsSimpAut X T₁) : IsSimpAut X T₂ := by
  refine ⟨hT.1.congr (fun v hv => h v (Finset.mem_coe.1 hv)), fun s hs => ?_⟩
  rw [hT.2 s hs, Finset.image_congr (fun v hv => h v (hs (Finset.mem_coe.1 hv)))]

theorem isSimpAut_comp {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T₁ T₂ : V → V)
    (h₁ : IsSimpAut X T₁) (h₂ : IsSimpAut X T₂) : IsSimpAut X (T₁ ∘ T₂) := by
  refine ⟨h₁.1.comp h₂.1, fun s hs => ?_⟩
  have hs' : s.image T₂ ⊆ verts X := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_coe.1 (h₂.1.mapsTo (Finset.mem_coe.2 (hs hv)))
  rw [h₂.2 s hs, h₁.2 _ hs', Finset.image_image]

theorem isSimpAut_iterate {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T : V → V)
    (hT : IsSimpAut X T) (n : ℕ) : IsSimpAut X (T^[n]) := by
  induction n with
  | zero =>
    refine ⟨Set.bijOn_id _, fun s _ => ?_⟩
    show s ∈ X ↔ s.image id ∈ X
    rw [Finset.image_id]
  | succ n ih =>
    rw [Function.iterate_succ]
    exact isSimpAut_comp X _ _ ih hT

theorem kindSel_congr {V : Type*} [LinearOrder V] (K : Finset (Finset (AtomOf V))) (T₁ T₂ : V → V)
    (E₁ E₂ : V → ℝ → Prop) (h : ∀ a ∈ verts K, ∀ k : Kind, HasKind T₁ E₁ a.val k ↔ HasKind T₂ E₂ a.val k)
    (X : Set Kind) : kindSel K T₁ E₁ X = kindSel K T₂ E₂ X := by
  unfold kindSel
  congr 1
  ext a
  simp only [Finset.mem_filter]
  exact and_congr_right fun ha => exists_congr fun k => and_congr_right fun _ => h a ha k

theorem kindSel_swap {V : Type*} [LinearOrder V] (K : Finset (Finset (AtomOf V))) (T₁ T₂ : V → V)
    (E₁ E₂ : V → ℝ → Prop)
    (h : ∀ a ∈ verts K, ∀ k : Kind, HasKind T₁ E₁ a.val k ↔ HasKind T₂ E₂ a.val (swapAB k))
    (X : Set Kind) : kindSel K T₁ E₁ (swapAB '' X) = kindSel K T₂ E₂ X := by
  unfold kindSel
  congr 1
  ext a
  simp only [Finset.mem_filter]
  refine and_congr_right fun ha => ?_
  constructor
  · rintro ⟨k, ⟨k', hk', rfl⟩, hk⟩
    refine ⟨k', hk', ?_⟩
    have := (h a ha (swapAB k')).1 hk
    rwa [Base.swapAB_swapAB] at this
  · rintro ⟨k, hk, hk2⟩
    refine ⟨swapAB k, ⟨k, hk, rfl⟩, ?_⟩
    rw [h a ha (swapAB k), Base.swapAB_swapAB]
    exact hk2

/-! ## The rotation `R` on CPF vertices -/

theorem rx_isSimpAut (Q : CoxFactor) : IsSimpAut (cpf Q.cs Q.chi) (Rx Q.chi) := by
  refine isSimpAut_congr _ (Sx Q.chi ∘ SRx Q.chi) _ (fun v hv => ?_)
    (isSimpAut_comp _ _ _ (Base.fx_isSimpAut Q Refl.S) (Base.fx_isSimpAut Q Refl.SR))
  exact Base.fx_fx Q Refl.S (Base.rx_mem_verts Q hv)

theorem iterate_rx_isSimpAut (Q : CoxFactor) (n : ℕ) : IsSimpAut (cpf Q.cs Q.chi) ((Rx Q.chi)^[n]) :=
  isSimpAut_iterate _ _ (rx_isSimpAut Q) n

theorem rx_pt (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi v).pt = v.pt ∨ (Rx Q.chi v).pt = -v.pt := by
  classical
  rw [(F44.rx_eq Q.cs Q.chi (Base.levelsL1_44 Q) v hv).1]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem iterate_rx_pt (Q : CoxFactor) (n : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    ((Rx Q.chi)^[n] v).pt = v.pt ∨ ((Rx Q.chi)^[n] v).pt = -v.pt := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases rx_pt Q (Base.iterate_rx_mem_verts Q n hv) with h | h <;> rw [h] <;>
      rcases ih with h' | h' <;> rw [h'] <;> simp

/-- the sign depends on the root only. -/
theorem rx_act (Q : CoxFactor) (u : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi (act Q.cs u v) = act Q.cs u (Rx Q.chi v) := by
  classical
  rw [(F44.rx_eq Q.cs Q.chi (Base.levelsL1_44 Q) _ (Base.act_mem_verts Q u hv)).1,
    (F44.rx_eq Q.cs Q.chi (Base.levelsL1_44 Q) v hv).1]
  have hr : (act Q.cs u v).root = v.root := rfl
  have hp : (act Q.cs u v).pt = F16.CoxeterSystem.geometricRepresentation Q.cs u v.pt := rfl
  rw [hr, hp]
  split_ifs
  · show (⟨_, _⟩ : CPFVtx Q.B) = ⟨_, _⟩
    rw [map_neg]
  · rfl

theorem iterate_rx_act (Q : CoxFactor) (u : Q.G) (n : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[n] (act Q.cs u v) = act Q.cs u ((Rx Q.chi)^[n] v) := by
  induction n generalizing v with
  | zero => simp only [Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rx_act Q u hv]
    exact ih (Base.rx_mem_verts Q hv)

theorem rx_dact (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hδ : IsColDiag Q δ) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : Rx Q.chi (dact δ v) = dact δ (Rx Q.chi v) :=
  ((F47.diag_rx_sx Q.cs Q.chi δ hδ.1 hδ.2).2 (Base.levelsL1_47 Q) v hv).symm

theorem iterate_rx_dact (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hδ : IsColDiag Q δ) (n : ℕ) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : (Rx Q.chi)^[n] (dact δ v) = dact δ ((Rx Q.chi)^[n] v) := by
  induction n generalizing v with
  | zero => simp only [Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rx_dact Q hδ hv]
    exact ih (Base.rx_mem_verts Q hv)

/-- the root of a vertex is nonzero. -/
theorem pt_ne_zero (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : v.pt ≠ 0 := by
  intro h0
  obtain ⟨hroot, w, hw⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv
  have hx : xv Q.chi v.root = 0 := by
    apply F16.Glue.geometricRepresentation_apply_injective Q.cs w
    rw [← hw, h0, map_zero]
  have hroot0 : v.root ≠ 0 := by
    rcases (F16.mem_aPos Q.cs v.root).mp hroot with h1 | ⟨i, hi⟩
    · have h' : v.root ∈ roots Q.cs ∧ IsNonneg v.root := h1
      exact F16.Glue.root_ne_zero Q.cs h'.1
    · rw [hi, neg_ne_zero]
      exact F16.Glue.simpleRoot_ne_zero i
  apply hroot0
  ext i
  have hf := F44.form_xv Q.cs Q.chi v.root
  rw [hx] at hf
  cases hc : Q.chi.colour i
  · have := hf.1 i hc
    rw [map_zero] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    linarith
  · have := hf.2 i hc
    rw [map_zero] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    linarith

/-- `eigH` is invariant under a nonzero rescaling of the point. -/
theorem eigH_smul (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (v v' : CPFVtx Q.B) (c : ℝ) (hc : c ≠ 0)
    (h : v'.pt = c • v.pt) (ε : ℝ) : eigH Q u δ v' ε ↔ eigH Q u δ v ε := by
  unfold eigH
  rw [h, Finsupp.mapDomain_smul, map_smul, smul_comm ε c]
  exact smul_right_inj hc

end Rot

end F56
