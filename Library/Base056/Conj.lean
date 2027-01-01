/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Base
public import Library.Base056.Rot
public import Library.Base056.Dih
public import Library.Base056.Ocj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

namespace Conj

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `linP` is homogeneous (`σ(u) ∘ δ` is linear). -/
theorem linP_smul (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (c : ℝ) (y : Q.B →₀ ℝ) :
    linP Q u δ (c • y) = c • linP Q u δ y := by
  unfold linP
  rw [Finsupp.mapDomain_smul, map_smul]

/-- A point sign of `R^m` at a vertex is `±1`: `s * s = 1` (the point is nonzero, `Rot.pt_ne_zero`). -/
theorem sign_sq_of_pt (Q : CoxFactor) (m : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) (s : ℝ)
    (hs : ((Rx Q.chi)^[m] v).pt = s • v.pt) : s * s = 1 := by
  have hne : v.pt ≠ 0 := Rot.pt_ne_zero Q hv
  rcases Rot.iterate_rx_pt Q m hv with h | h
  · have h' : s • v.pt = (1 : ℝ) • v.pt := by rw [← hs, h, one_smul]
    have h'' : s = 1 := smul_left_injective ℝ hne h'
    rw [h'']
    norm_num
  · have h' : s • v.pt = (-1 : ℝ) • v.pt := by rw [← hs, h, neg_one_smul]
    have h'' : s = -1 := smul_left_injective ℝ hne h'
    rw [h'']
    norm_num

/-- `R^m ∘ TD F u δ = pieceT F'' u δ ∘ R^m` on vertices (`Dih.dihedral`, `Rot.iterate_rx_act`,
`Rot.iterate_rx_dact`). -/
theorem conj_TD (Q : CoxFactor) (F : Refl) (u : Q.G) {δ : Equiv.Perm Q.B} (hδ : IsColDiag Q δ) :
    ∀ v ∈ verts (cpf Q.cs Q.chi),
      (Rx Q.chi)^[mIdx Q F] (TD Q F u δ v) = pieceT Q (some (Fpp Q F)) u δ ((Rx Q.chi)^[mIdx Q F] v) := by
  intro v hv
  have hd : dact δ v ∈ verts (cpf Q.cs Q.chi) := Base.dact_mem_verts Q hδ hv
  have h1 : act Q.cs u (dact δ v) ∈ verts (cpf Q.cs Q.chi) := Base.act_mem_verts Q u hd
  show (Rx Q.chi)^[mIdx Q F] (Fx Q.chi F (Dx Q (act Q.cs u (dact δ v)))) =
    Fx Q.chi (Fpp Q F) (act Q.cs u (dact δ ((Rx Q.chi)^[mIdx Q F] v)))
  rw [Dih.dihedral Q F h1, Rot.iterate_rx_act Q u _ hd, Rot.iterate_rx_dact Q hδ _ hv]

/--
Route: clause 1 `Dih.dihedral`; 2 `Rot.iterate_rx_isSimpAut`; 3 `Rot.iterate_rx_pt`; 4 `Ocj.orbit_conj_kindSel`
with `ρ = R^m`, `T₁ = TD F u δ`, `T₂ = pieceT F'' u δ`, `E₁ = E₂ = eigH Q u δ` (`conj_TD`, `Base.TD_mem_verts`,
`Rot.eigH_smul` at `c = ±1`). -/
theorem mirror_conj (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) (F : Refl) :
    (∀ v ∈ verts (cpf Q.cs Q.chi),
        (Rx Q.chi)^[mIdx Q F] (Fx Q.chi F (Dx Q v)) = Fx Q.chi (Fpp Q F) ((Rx Q.chi)^[mIdx Q F] v)) ∧
      IsSimpAut (cpf Q.cs Q.chi) ((Rx Q.chi)^[mIdx Q F]) ∧
      (∀ v ∈ verts (cpf Q.cs Q.chi),
        ((Rx Q.chi)^[mIdx Q F] v).pt = v.pt ∨ ((Rx Q.chi)^[mIdx Q F] v).pt = -v.pt) ∧
      ∀ (u : Q.G) (δ : Equiv.Perm Q.B), IsColDiag Q δ → ∀ X : Set Kind,
        SimpIso (kindSel (orbitC (cpf Q.cs Q.chi) (TD Q F u δ)) (TD Q F u δ) (eigH Q u δ) X)
          (kindSel (piece Q (some (Fpp Q F)) u δ) (pieceT Q (some (Fpp Q F)) u δ) (eigH Q u δ) X) := by
  refine ⟨fun v hv => Dih.dihedral Q F hv, Rot.iterate_rx_isSimpAut Q _,
    fun v hv => Rot.iterate_rx_pt Q _ hv, ?_⟩
  intro u δ hδ X
  have hE : ∀ v ∈ verts (cpf Q.cs Q.chi), ∀ ε : ℝ,
      eigH Q u δ ((Rx Q.chi)^[mIdx Q F] v) ε ↔ eigH Q u δ v ε := by
    intro v hv ε
    rcases Rot.iterate_rx_pt Q (mIdx Q F) hv with h | h
    · exact Rot.eigH_smul Q u δ v _ 1 one_ne_zero (by rw [h, one_smul]) ε
    · exact Rot.eigH_smul Q u δ v _ (-1) (by norm_num) (by rw [h, neg_one_smul]) ε
  exact (Ocj.orbit_conj_kindSel (cpf Q.cs Q.chi) (Base.cpf_isComplex' Q) ((Rx Q.chi)^[mIdx Q F])
    (TD Q F u δ) (pieceT Q (some (Fpp Q F)) u δ) (Rot.iterate_rx_isSimpAut Q _)
    (fun v hv => Base.TD_mem_verts Q F u hδ hv) (conj_TD Q F u hδ) (eigH Q u δ) (eigH Q u δ) hE).2 X

/--
Route: `conj_TD`; `R^m` injective on vertices (`Rot.iterate_rx_isSimpAut`); `linP` is linear; `s ^ 2 = 1` from
`hs`, `Rot.iterate_rx_pt` and `Rot.pt_ne_zero`. -/
theorem cap_sign_rule (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) (ε s t : ℝ)
    (hs : ((Rx Q.chi)^[mIdx Q F] v).pt = s • v.pt)
    (ht : ((Rx Q.chi)^[mIdx Q F] (TD Q F u δ v)).pt = t • (TD Q F u δ v).pt) :
    CapSign (TD Q F u δ) (linP Q u δ) v ε →
      CapSign (pieceT Q (some (Fpp Q F)) u δ) (linP Q u δ) ((Rx Q.chi)^[mIdx Q F] v) (s * t * ε) := by
  rintro ⟨h1, h2, h3⟩
  have hs2 : s * s = 1 := sign_sq_of_pt Q (mIdx Q F) hv s hs
  have hT1v : TD Q F u δ v ∈ verts (cpf Q.cs Q.chi) := Base.TD_mem_verts Q F u hδ hv
  have hc1 := conj_TD Q F u hδ v hv
  have hc2 := conj_TD Q F u hδ _ hT1v
  have hinj := (Rot.iterate_rx_isSimpAut Q (mIdx Q F)).1.injOn
  unfold CapSign
  refine ⟨?_, ?_, ?_⟩
  · rw [← hc1]
    intro h
    exact h1 (hinj (Finset.mem_coe.2 hT1v) (Finset.mem_coe.2 hv) h)
  · rw [← hc1, ← hc2, h2]
  · rw [← hc1, ht, h3, hs, linP_smul]
    simp only [smul_smul]
    congr 1
    linear_combination (-(t * ε)) * hs2

end Conj

end F56
