/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base062.Basic
public import Library.Base062.Shared
public import Library.Base062.Iso
public import Library.Base016.Main
public import Library.Base018.JoinApi
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base044.Main
public import Library.Base044.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F62

namespace Exch

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private theorem negPt_mem_verts_exch {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) :
    negPt v ∈ verts (cpf cs (swapChi χ)) := by
  rw [F18.JoinApi.mem_verts_iff, F16.singleton_mem_cpf] at hv ⊢
  obtain ⟨ha, u, hu⟩ := hv
  refine ⟨ha, u * (χ.prod true * χ.prod false)⁻¹, ?_⟩
  rw [Shared.negPt_root, Shared.negPt_pt, Shared.act_xv_swapChi, hu]

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every
finite `W` and every bicolouring, `S^χ (R^χ a) = S^{χ'} a` on `Φ_{≥-1}` (`S R = τ_w = τ'_b = S'`).  Route: `Shared.swapChi_prod`, `Shared.swapChi_colour`. -/
theorem sphi_rphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = Sphi (swapChi χ) a := by
  intro a ha
  have h1 : Sphi χ (Rphi χ a) = F20.tauC (F20.Glue.ofF16 χ) false a :=
    (F20.tau_eq cs (F20.Glue.ofF16 χ)).2.2.1 a ha
  have h2 : Sphi (swapChi χ) a = F20.tauC (F20.Glue.ofF16 (swapChi χ)) true a :=
    (F20.tau_eq cs (F20.Glue.ofF16 (swapChi χ))).1 a
  rw [h1, h2]
  have hp : (F20.Glue.ofF16 (swapChi χ)).prod true = (F20.Glue.ofF16 χ).prod false := by
    rw [F20.Glue.prod_eq_F16, F20.Glue.prod_eq_F16]
    exact Shared.swapChi_prod χ true
  have hc : (∃ i, (F20.Glue.ofF16 (swapChi χ)).colour i ≠ true ∧ a = -F20.simpleRoot i) ↔
      (∃ i, (F20.Glue.ofF16 χ).colour i ≠ false ∧ a = -F20.simpleRoot i) := by
    refine exists_congr fun i => and_congr_left fun _ => ?_
    show (!χ.colour i) ≠ true ↔ χ.colour i ≠ false
    cases χ.colour i <;> simp
  unfold F20.tauC
  by_cases h : ∃ i, (F20.Glue.ofF16 χ).colour i ≠ false ∧ a = -F20.simpleRoot i
  · rw [ite_eq_left h, ite_eq_left (hc.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.1 h')), hp]

/-- on every vertex `v` of `CPF(χ)`
(a factor `Q`): `Φ (S^χ v) = (SR)^{χ'} (Φ v)` and `Φ ((SR)^χ v) = S^{χ'} (Φ v)`.  Route: the roots by `sphi_rphi` (at `χ`, and at `χ'`
with `Shared.swapChi_swapChi`), the signs by the colour exchange (`-Π_w(χ) = -Π_b(χ')`: `Shared.swapChi_colour`). -/
theorem cswap_exch (Q : CoxFactor) :
    ∀ v ∈ verts (cpf Q.cs Q.chi),
      negPt (Sx Q.chi v) = SRx (swapChi Q.chi) (negPt v) ∧
        negPt (SRx Q.chi v) = Sx (swapChi Q.chi) (negPt v) := by
  intro v hv
  have hv' : negPt v ∈ verts (cpf Q.cs (swapChi Q.chi)) := negPt_mem_verts_exch Q.cs Q.chi v hv
  have ha : v.root ∈ aPos Q.cs :=
    ((F16.singleton_mem_cpf Q.cs Q.chi v).1 ((F18.JoinApi.mem_verts_iff _ v).1 hv)).1
  have hr1 := sphi_rphi Q.cs Q.chi v.root ha
  have hr2 := sphi_rphi Q.cs (swapChi Q.chi) v.root ha
  rw [Shared.swapChi_swapChi] at hr2
  have hL : F44.LevelsL1 (swapChi Q.chi) := F44.levels_L1 (qSwap Q)
  rw [F44.sx_eq Q.cs Q.chi v hv, (F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) v hv).2,
    F44.sx_eq Q.cs (swapChi Q.chi) (negPt v) hv',
    (F44.rx_eq Q.cs (swapChi Q.chi) hL (negPt v) hv').2]
  simp only [negPt, hr1, hr2, Shared.swapChi_colour, Bool.not_eq_true', Bool.not_eq_false', F16.CPFVtx.mk.injEq,
    true_and, neg_neg]
  constructor <;> split_ifs <;> simp only [neg_neg]

end Exports

end Exch

end F62
