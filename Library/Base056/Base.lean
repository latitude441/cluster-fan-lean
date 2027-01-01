/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Basic
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.Main
public import Library.Base039.Main
public import Library.Base044.Main
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base020.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

namespace Base

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `δ = 1` acts trivially. -/
theorem dact_one {B : Type} (v : CPFVtx B) : dact (1 : Equiv.Perm B) v = v := by
  obtain ⟨r, y⟩ := v
  simp [dact, Finsupp.mapDomain_id]

theorem pieceT_one (Q : CoxFactor) (F : Refl) (w : Q.G) : pieceT Q (some F) w 1 = Tmap Q.chi F w := by
  funext v
  show Fx Q.chi F (act Q.cs w (dact 1 v)) = Fx Q.chi F (act Q.cs w v)
  rw [dact_one]

theorem eigH_one (Q : CoxFactor) (w : Q.G) : eigH Q w 1 = eigW Q.cs w := by
  funext v ε
  show (F16.CoxeterSystem.geometricRepresentation Q.cs w (Finsupp.mapDomain (1 : Equiv.Perm Q.B) v.pt) = ε • v.pt) =
    (F16.CoxeterSystem.geometricRepresentation Q.cs w v.pt = ε • v.pt)
  rw [Equiv.Perm.coe_one, Finsupp.mapDomain_id]

theorem piece_one (Q : CoxFactor) (F : Refl) (w : Q.G) : piece Q (some F) w 1 = Kfw Q.cs Q.chi F w := by
  unfold piece Kfw
  rw [pieceT_one]

theorem isColDiag_one (Q : CoxFactor) : IsColDiag Q 1 :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem swapAB_swapAB (k : Kind) : swapAB (swapAB k) = k := by
  cases k <;> rfl

theorem swapAB_AC : swapAB '' {Kind.A, Kind.C} = {Kind.B, Kind.C} := by
  rw [Set.image_insert_eq, Set.image_singleton]
  rfl

theorem posPart_eq {V : Type*} [LinearOrder V] (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) :
    posPart K T E = kindSel K T E {Kind.B, Kind.C} := rfl

/-- The `R`-exponent `f` of `F = S R^f` (`S`: `0`, `SR`: `1`). -/
def fIdx : Refl → ℕ
  | Refl.S => 0
  | Refl.SR => 1

theorem f_k_eq (Q : CoxFactor) (F : Refl) : fIdx F + kH Q = fIdx (Fpp Q F) + 2 * mIdx Q F := by
  cases F <;> unfold Fpp <;> split_ifs with h <;> simp only [fIdx, other, mIdx] <;> omega

theorem Fpp_invol (Q : CoxFactor) (F : Refl) : Fpp Q (Fpp Q F) = F := by
  cases F <;> unfold Fpp <;> split_ifs <;> rfl

theorem heven_iff (Q : CoxFactor) : Q.chi.order % 2 = 0 ↔ Even Q.chi.order := Nat.even_iff.symm

theorem cpf_isComplex' (Q : CoxFactor) : IsComplex (cpf Q.cs Q.chi) :=
  F16.cpf_isComplex Q.cs Q.chi

theorem cpf_face_verts (Q : CoxFactor) : ∀ s ∈ cpf Q.cs Q.chi, s ⊆ verts (cpf Q.cs Q.chi) :=
  F16.cpf_face_subset_verts Q.cs Q.chi

/-- never a hypothesis. -/
theorem levelsL1_47 (Q : CoxFactor) : F47.LevelsL1 Q.chi :=
  F44.levels_L1 Q

theorem levelsL1_44 (Q : CoxFactor) : F44.LevelsL1 Q.chi :=
  F44.levels_L1 Q

theorem w0_mul_self (Q : CoxFactor) : longest Q.cs Set.univ * longest Q.cs Set.univ = 1 :=
  F20.Glue.longest_mul_self Q.cs

/-- `F` is a simplicial automorphism of CPF commuting with `W` and
an involution on vertices. -/
theorem jvtgt_at (Q : CoxFactor) (F : Refl) :
    IsSimpAut (cpf Q.cs Q.chi) (Fx Q.chi F) ∧
      (∀ u : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F (act Q.cs u v) = act Q.cs u (Fx Q.chi F v)) ∧
      ∀ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F (Fx Q.chi F v) = v :=
  F44.jvtgt Q F

theorem fx_isSimpAut (Q : CoxFactor) (F : Refl) : IsSimpAut (cpf Q.cs Q.chi) (Fx Q.chi F) :=
  (jvtgt_at Q F).1

theorem fx_act (Q : CoxFactor) (F : Refl) (u : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Fx Q.chi F (act Q.cs u v) = act Q.cs u (Fx Q.chi F v) :=
  (jvtgt_at Q F).2.1 u v hv

theorem fx_fx (Q : CoxFactor) (F : Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Fx Q.chi F (Fx Q.chi F v) = v :=
  (jvtgt_at Q F).2.2 v hv

theorem fx_mem_verts (Q : CoxFactor) (F : Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Fx Q.chi F v ∈ verts (cpf Q.cs Q.chi) :=
  Finset.mem_coe.1 ((fx_isSimpAut Q F).1.mapsTo (Finset.mem_coe.2 hv))

theorem act_mem_verts (Q : CoxFactor) (u : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    act Q.cs u v ∈ verts (cpf Q.cs Q.chi) :=
  F44.Vert.act_mem_verts Q.cs Q.chi u hv

theorem dact_mem_verts (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hδ : IsColDiag Q δ) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact δ v ∈ verts (cpf Q.cs Q.chi) :=
  F47.CpfDiagApi.dc_dact_mem_verts Q.cs Q.chi δ hδ.1 hδ.2 hv

theorem rx_mem_verts (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi v ∈ verts (cpf Q.cs Q.chi) :=
  F47.OptApi.rx_mem_verts Q.cs Q.chi hv

/-- `σ(w₀) a = -δ_θ a` under `IsOpp Q θ`. -/
theorem sig_w0_eq (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ) (a : Q.B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) a = -Finsupp.mapDomain θ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, Finsupp.mapDomain_add, neg_add]
  | single i c =>
    have e1 : Finsupp.single i c = c • simpleRoot i := by simp [simpleRoot]
    rw [e1, map_smul, hθ i, Finsupp.mapDomain_smul, smul_neg]
    simp [simpleRoot]

theorem act_w0_dact (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ) (hinv : ∀ i, θ (θ i) = i)
    (v : CPFVtx Q.B) :
    act Q.cs (longest Q.cs Set.univ) (dact θ v) =
      ⟨-(F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) v.root), -v.pt⟩ := by
  show (⟨Finsupp.mapDomain θ v.root, F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ)
    (Finsupp.mapDomain θ v.pt)⟩ : CPFVtx Q.B) = _
  rw [sig_w0_eq Q θ hθ, sig_w0_eq Q θ hθ, neg_neg, ← Finsupp.mapDomain_comp]
  have hc : (⇑θ ∘ ⇑θ) = id := funext hinv
  rw [hc, Finsupp.mapDomain_id]

theorem lemmaHalf_iff_half (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ) (hinv : ∀ i, θ (θ i) = i) :
    LemmaHalf Q θ ↔ ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[(Q.chi.order + 2) / 2] v =
      ⟨-(F16.CoxeterSystem.geometricRepresentation Q.cs (F16.longest Q.cs Set.univ) v.root), -v.pt⟩ := by
  unfold LemmaHalf Dx kH
  simp only [act_w0_dact Q θ hθ hinv]

theorem mapDomain_mul {B : Type} (θ δ : Equiv.Perm B) (y : B →₀ ℝ) :
    Finsupp.mapDomain (θ * δ) y = Finsupp.mapDomain θ (Finsupp.mapDomain δ y) := by
  rw [Equiv.Perm.coe_mul, Finsupp.mapDomain_comp]

/-- `atoms` sees `T` on the vertices only. -/
theorem atoms_congr {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (hY : IsComplex Y) (T₁ T₂ : V → V)
    (h : ∀ v ∈ verts Y, T₁ v = T₂ v) : atoms Y T₁ = atoms Y T₂ := by
  have himg : ∀ s ∈ Y, s.image T₁ = s.image T₂ := fun s hs =>
    Finset.image_congr (fun v hv => h v (F18.JoinApi.face_subset_verts Y hY s hs hv))
  unfold atoms
  apply Finset.filter_congr
  intro s hs
  rw [himg s hs]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht hts htn hT => h3 t ht hts htn (by rw [himg t ht]; exact hT)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht hts htn hT => h3 t ht hts htn (by rw [← himg t ht]; exact hT)⟩

/-- `orbitC` sees `T` on the vertices only. -/
theorem orbitC_congr {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (hY : IsComplex Y) (T₁ T₂ : V → V)
    (h : ∀ v ∈ verts Y, T₁ v = T₂ v) : orbitC Y T₁ = orbitC Y T₂ := by
  unfold orbitC
  rw [atoms_congr Y hY T₁ T₂ h]

/-- `HasKind` of a set of vertices sees `T` and `E` on the vertices only. -/
theorem hasKind_congr {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T₁ T₂ : V → V)
    (E₁ E₂ : V → ℝ → Prop) (hT : ∀ v ∈ verts Y, T₁ v = T₂ v) (hE : ∀ v ∈ verts Y, ∀ ε : ℝ, E₁ v ε ↔ E₂ v ε)
    (α : Finset V) (hα : α ⊆ verts Y) (k : Kind) : HasKind T₁ E₁ α k ↔ HasKind T₂ E₂ α k := by
  cases k with
  | A =>
    show (∃ v, α = {v} ∧ E₁ v 1) ↔ (∃ v, α = {v} ∧ E₂ v 1)
    constructor
    · rintro ⟨v, rfl, hv⟩
      exact ⟨v, rfl, (hE v (hα (Finset.mem_singleton_self v)) 1).1 hv⟩
    · rintro ⟨v, rfl, hv⟩
      exact ⟨v, rfl, (hE v (hα (Finset.mem_singleton_self v)) 1).2 hv⟩
  | B =>
    show (∃ v, α = {v} ∧ E₁ v (-1)) ↔ (∃ v, α = {v} ∧ E₂ v (-1))
    constructor
    · rintro ⟨v, rfl, hv⟩
      exact ⟨v, rfl, (hE v (hα (Finset.mem_singleton_self v)) (-1)).1 hv⟩
    · rintro ⟨v, rfl, hv⟩
      exact ⟨v, rfl, (hE v (hα (Finset.mem_singleton_self v)) (-1)).2 hv⟩
  | C =>
    show (∃ v, T₁ v ≠ v ∧ T₁ (T₁ v) = v ∧ α = {v, T₁ v}) ↔ (∃ v, T₂ v ≠ v ∧ T₂ (T₂ v) = v ∧ α = {v, T₂ v})
    constructor
    · rintro ⟨v, h1, h2, rfl⟩
      have hv : v ∈ verts Y := hα (Finset.mem_insert_self v _)
      have hv' : T₁ v ∈ verts Y := hα (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have e1 := hT v hv
      have e2 := hT (T₁ v) hv'
      refine ⟨v, ?_, ?_, ?_⟩
      · rw [← e1]; exact h1
      · rw [← e1, ← e2]; exact h2
      · rw [e1]
    · rintro ⟨v, h1, h2, rfl⟩
      have hv : v ∈ verts Y := hα (Finset.mem_insert_self v _)
      have hv' : T₂ v ∈ verts Y := hα (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have e1 := hT v hv
      have e2 := hT (T₂ v) hv'
      refine ⟨v, ?_, ?_, ?_⟩
      · rw [e1]; exact h1
      · rw [e1, e2]; exact h2
      · rw [e1]

/-- `θ` with `IsOpp Q θ` is an involution (`w₀² = 1`). -/
theorem isOpp_invol (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ) (i : Q.B) : θ (θ i) = i := by
  have h1 := F16.Glue.geometricRepresentation_mul_apply Q.cs (longest Q.cs Set.univ)
    (longest Q.cs Set.univ) (simpleRoot i)
  rw [w0_mul_self, F16.Glue.geometricRepresentation_one_apply, hθ i, map_neg, hθ (θ i), neg_neg] at h1
  exact (Finsupp.single_left_injective one_ne_zero h1).symm

theorem dact_mul {B : Type} (θ δ : Equiv.Perm B) (v : CPFVtx B) : dact (θ * δ) v = dact θ (dact δ v) := by
  show (⟨Finsupp.mapDomain (θ * δ) v.root, Finsupp.mapDomain (θ * δ) v.pt⟩ : CPFVtx B) =
    ⟨Finsupp.mapDomain θ (Finsupp.mapDomain δ v.root), Finsupp.mapDomain θ (Finsupp.mapDomain δ v.pt)⟩
  rw [mapDomain_mul, mapDomain_mul]

theorem act_mul (Q : CoxFactor) (u w : Q.G) (v : CPFVtx Q.B) :
    act Q.cs (u * w) v = act Q.cs u (act Q.cs w v) := by
  show (⟨v.root, F16.CoxeterSystem.geometricRepresentation Q.cs (u * w) v.pt⟩ : CPFVtx Q.B) =
    ⟨v.root, F16.CoxeterSystem.geometricRepresentation Q.cs u (F16.CoxeterSystem.geometricRepresentation Q.cs w v.pt)⟩
  rw [F16.Glue.geometricRepresentation_mul_apply]

theorem iterate_rx_mem_verts (Q : CoxFactor) (n : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[n] v ∈ verts (cpf Q.cs Q.chi) := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (rx_mem_verts Q hv)

theorem dx_mem_verts (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Dx Q v ∈ verts (cpf Q.cs Q.chi) :=
  iterate_rx_mem_verts Q (kH Q) hv

theorem pieceT_mem_verts (Q : CoxFactor) (F : Refl) (u : Q.G) {δ : Equiv.Perm Q.B} (hδ : IsColDiag Q δ)
    {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : pieceT Q (some F) u δ v ∈ verts (cpf Q.cs Q.chi) :=
  fx_mem_verts Q F (act_mem_verts Q u (dact_mem_verts Q hδ hv))

theorem TD_mem_verts (Q : CoxFactor) (F : Refl) (u : Q.G) {δ : Equiv.Perm Q.B} (hδ : IsColDiag Q δ)
    {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : TD Q F u δ v ∈ verts (cpf Q.cs Q.chi) :=
  fx_mem_verts Q F (dx_mem_verts Q (act_mem_verts Q u (dact_mem_verts Q hδ hv)))

end Base

end F56
