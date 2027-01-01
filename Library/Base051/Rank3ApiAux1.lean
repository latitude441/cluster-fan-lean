/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux4
public import Library.Base051.Base
public import Library.Base051.DihApi
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace Rank3ApiAux1

open F1 F16 F18 IsoApiAux1 IsoApiAux2 IsoApiAux3 IsoApiAux4

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Tau

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

/-- `τ_b = S`; `e = false`: `τ_w = S R`. -/
noncomputable def tauE (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ) : B →₀ ℝ :=
  if e then Sphi χ a else Sphi χ (Rphi χ a)

theorem tauE_eq_dihFn (χ : Bicolouring cs) (e : Bool) :
    tauE χ e = dihFn χ (if e then 0 else 1) true := by
  funext a
  cases e <;> simp [tauE, dihFn]

theorem tauE_giso (hirr : IsIrreducible M) {χ : Bicolouring cs} (hC1 : CompatC1 χ) (e : Bool) :
    GIso χ χ (tauE χ e) := by
  rw [tauE_eq_dihFn]
  exact dihFn_giso hirr hC1 _ true

theorem tauE_mem_aPos (χ : Bicolouring cs) (e : Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    tauE χ e a ∈ aPos cs := by
  rw [tauE_eq_dihFn]
  exact (dihFn_bijOn cs χ _ true).mapsTo ha

/-- `τ_e` is the linear `σ(c_e)` on a nonnegative vector of `Φ_{≥-1}`. -/
theorem tauE_of_nonneg (χ : Bicolouring cs) (e : Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hnn : IsNonneg a) :
    tauE χ e a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) a := by
  have hT := F20.tau_eq cs (F20.Glue.ofF16 χ)
  have hc := F20.TauApi.tauC_of_nonneg cs (F20.Glue.ofF16 χ) e a hnn
  cases e
  · have h1 : Sphi χ (Rphi χ a) = F20.tauC (F20.Glue.ofF16 χ) false a := hT.2.2.1 a ha
    simp only [tauE, Bool.false_eq_true, ite_false]
    rw [h1]
    exact hc
  · have h1 : Sphi χ a = F20.tauC (F20.Glue.ofF16 χ) true a := hT.1 a
    simp only [tauE, ite_true]
    rw [h1]
    exact hc

/-- `τ_e (-α_i) = α_i` for `i` of colour `e`. -/
theorem tauE_negSimple_self (χ : Bicolouring cs) {e : Bool} {i : B} (hi : χ.colour i = e) :
    tauE χ e (-simpleRoot i) = simpleRoot i := by
  have hT := F20.tau_eq cs (F20.Glue.ofF16 χ)
  have hc : F20.tauC (F20.Glue.ofF16 χ) e (-simpleRoot i) = simpleRoot i :=
    F20.TauApi.TauInt.tauC_neg_simpleRoot_self (F20.Glue.ofF16 χ) hi
  have hA : -simpleRoot i ∈ aPos cs := negSimple_mem_aPos cs i
  cases e
  · have h1 : Sphi χ (Rphi χ (-simpleRoot i)) = F20.tauC (F20.Glue.ofF16 χ) false (-simpleRoot i) :=
      hT.2.2.1 _ hA
    simp only [tauE, Bool.false_eq_true, ite_false]
    rw [h1]; exact hc
  · have h1 : Sphi χ (-simpleRoot i) = F20.tauC (F20.Glue.ofF16 χ) true (-simpleRoot i) := hT.1 _
    simp only [tauE, ite_true]
    rw [h1]; exact hc

/-- `τ_e (-α_i) = -α_i` for `i` of the other colour. -/
theorem tauE_negSimple_ne (χ : Bicolouring cs) {e : Bool} {i : B} (hi : χ.colour i ≠ e) :
    tauE χ e (-simpleRoot i) = -simpleRoot i := by
  have hT := F20.tau_eq cs (F20.Glue.ofF16 χ)
  have hc : F20.tauC (F20.Glue.ofF16 χ) e (-simpleRoot i) = -simpleRoot i :=
    F20.TauApi.TauInt.tauC_neg_simpleRoot_of_ne (F20.Glue.ofF16 χ) hi
  have hA : -simpleRoot i ∈ aPos cs := negSimple_mem_aPos cs i
  cases e
  · have h1 : Sphi χ (Rphi χ (-simpleRoot i)) = F20.tauC (F20.Glue.ofF16 χ) false (-simpleRoot i) :=
      hT.2.2.1 _ hA
    simp only [tauE, Bool.false_eq_true, ite_false]
    rw [h1]; exact hc
  · have h1 : Sphi χ (-simpleRoot i) = F20.tauC (F20.Glue.ofF16 χ) true (-simpleRoot i) := hT.1 _
    simp only [tauE, ite_true]
    rw [h1]; exact hc

/-- `τ_e α_i = -α_i` for `i` of colour `e`. -/
theorem tauE_simple_self (χ : Bicolouring cs) {e : Bool} {i : B} (hi : χ.colour i = e) :
    tauE χ e (simpleRoot i) = -simpleRoot i := by
  rw [tauE_of_nonneg χ e (F47.Shared.simpleRoot_mem_aPos' cs i) (F20.TauApi.TauInt.simpleRoot_nonneg i)]
  exact F20.TauApi.TauInt.prod_simpleRoot_self cs (F20.Glue.ofF16 χ) hi

end Tau

section Nbr

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂}

open Classical in
/-- The neighbourhood `N(v)` of a vertex in the compatibility graph on `Φ_{≥-1}`. -/
noncomputable def nbr (χ : Bicolouring cs) (v : B →₀ ℝ) : Finset (B →₀ ℝ) :=
  (aPos cs).filter (fun u => u ≠ v ∧ Compat χ v u)

theorem mem_nbr {χ : Bicolouring cs} {v u : B →₀ ℝ} : u ∈ nbr χ v ↔ u ∈ aPos cs ∧ u ≠ v ∧ Compat χ v u := by
  classical
  unfold nbr
  rw [Finset.mem_filter]

/-- `N(-α_i)` = the vertices with `i`-th coordinate `0`. -/
theorem mem_nbr_negSimple {χ : Bicolouring cs} (hC1 : CompatC1 χ) (i : B) {u : B →₀ ℝ} :
    u ∈ nbr χ (-simpleRoot i) ↔ u ∈ aPos cs ∧ u i = 0 := by
  rw [mem_nbr]
  constructor
  · rintro ⟨hu, -, hc⟩
    exact ⟨hu, (compat_negSimple_iff hC1 i hu).1 hc⟩
  · rintro ⟨hu, hui⟩
    refine ⟨hu, ?_, (compat_negSimple_iff hC1 i hu).2 hui⟩
    intro h
    rw [h, negSimple_apply_self] at hui
    norm_num at hui

variable {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂} {F : (B →₀ ℝ) → (B₂ →₀ ℝ)}

open Classical in
/-- An isomorphism of cluster complexes maps `N(v)` onto `N(F v)`. -/
theorem giso_image_nbr (hC1 : CompatC1 χ) (hC1₂ : CompatC1 χ₂) (h : GIso χ χ₂ F) {v : B →₀ ℝ}
    (hv : v ∈ aPos cs) : (nbr χ v).image F = nbr χ₂ (F v) := by
  ext w
  rw [Finset.mem_image, mem_nbr]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nbr] at hu
    obtain ⟨huA, hne, hc⟩ := hu
    refine ⟨h.1.mapsTo huA, fun e => hne (h.1.injOn huA hv e), ?_⟩
    exact ((GIso.compat_iff hC1 hC1₂ h) hv huA (Ne.symm hne)).1 hc
  · rintro ⟨hwA, hne, hc⟩
    obtain ⟨u, hu, rfl⟩ := h.1.surjOn hwA
    have hne' : u ≠ v := fun e => hne (by rw [e])
    refine ⟨u, ?_, rfl⟩
    rw [mem_nbr]
    exact ⟨hu, hne', ((GIso.compat_iff hC1 hC1₂ h) hv hu (Ne.symm hne')).2 hc⟩

/-- `|N(F v)| = |N(v)|`. -/
theorem giso_nbr_card (hC1 : CompatC1 χ) (hC1₂ : CompatC1 χ₂) (h : GIso χ χ₂ F) {v : B →₀ ℝ}
    (hv : v ∈ aPos cs) : (nbr χ₂ (F v)).card = (nbr χ v).card := by
  classical
  rw [← giso_image_nbr hC1 hC1₂ h hv]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  rw [Finset.mem_coe, mem_nbr] at ha hb
  exact h.1.injOn ha.1 hb.1 hab

end Nbr

end Rank3ApiAux1

end F51
