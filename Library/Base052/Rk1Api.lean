/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base052.Basic
public import Library.Base052.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F52

namespace Rk1Api

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

open Shared

/-- the finite case analysis over the 4 points: the involutions commuting with `s = (a b)(c d)`. -/
theorem core {V : Type*} (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (sf L : V → V)
    (hsa : sf a = b) (hsb : sf b = a) (hsc : sf c = d) (hsd : sf d = c)
    (hmem : ∀ v, (v = a ∨ v = b ∨ v = c ∨ v = d) → (L v = a ∨ L v = b ∨ L v = c ∨ L v = d))
    (hcomm : ∀ v, (v = a ∨ v = b ∨ v = c ∨ v = d) → L (sf v) = sf (L v))
    (hinv : ∀ v, (v = a ∨ v = b ∨ v = c ∨ v = d) → L (L v) = v) :
    (L a = a ∧ L b = b ∧ L c = c ∧ L d = d) ∨
    (L a = b ∧ L b = a ∧ L c = d ∧ L d = c) ∨
    (L a = b ∧ L b = a ∧ L c = c ∧ L d = d) ∨
    (L a = a ∧ L b = b ∧ L c = d ∧ L d = c) ∨
    (L a = d ∧ L b = c ∧ L c = b ∧ L d = a) ∨
    (L a = c ∧ L b = d ∧ L c = a ∧ L d = b) := by
  have h1 : L b = sf (L a) := by simpa [hsa] using hcomm a (Or.inl rfl)
  have h3 : L d = sf (L c) := by simpa [hsc] using hcomm c (Or.inr (Or.inr (Or.inl rfl)))
  have ia := hinv a (Or.inl rfl)
  have ib := hinv b (Or.inr (Or.inl rfl))
  have ic := hinv c (Or.inr (Or.inr (Or.inl rfl)))
  have id' := hinv d (Or.inr (Or.inr (Or.inr rfl)))
  have ha0 := hmem a (Or.inl rfl)
  have hc0 := hmem c (Or.inr (Or.inr (Or.inl rfl)))
  clear hmem hcomm hinv
  rcases ha0 with ha | ha | ha | ha <;> rcases hc0 with hc | hc | hc | hc <;>
  · rw [ha] at h1
    rw [hc] at h3
    simp only [hsa, hsb, hsc, hsd] at h1 h3
    all_goals (try (simp only [h1, h3, ha, hc, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm,
      had.symm, hbc.symm, hbd.symm, hcd.symm] at ia))
    all_goals (try (simp only [h1, h3, ha, hc, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm,
      had.symm, hbc.symm, hbd.symm, hcd.symm] at ib))
    all_goals (try (simp only [h1, h3, ha, hc, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm,
      had.symm, hbc.symm, hbd.symm, hcd.symm] at ic))
    all_goals (try (simp only [h1, h3, ha, hc, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm,
      had.symm, hbc.symm, hbd.symm, hcd.symm] at id'))
    all_goals (simp only [h1, h3, ha, hc, true_and, and_true, true_or, or_true, and_self])

theorem fxo_fxo (Q : CoxFactor) (F : Option F16.Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    FxO Q F (FxO Q F v) = v := by
  cases F with
  | none => rfl
  | some F => exact fx_fx Q F hv

theorem pieceT_one (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) (v : CPFVtx Q.B) :
    pieceT Q F u 1 v = FxO Q F (act Q.cs u v) := by
  show FxO Q F (act Q.cs u (dact 1 v)) = _
  rw [dact_one]

/-- the backward direction (no vertex table needed). -/
theorem backward (Q : CoxFactor) (i : Q.B) (L : CPFVtx Q.B → CPFVtx Q.B)
    (h : ∃ (F : Option F16.Refl) (u : Q.G), (u = 1 ∨ u = Q.cs.simple i) ∧
        ∀ v ∈ verts (cpf Q.cs Q.chi), L v = pieceT Q F u 1 v) :
    IsSimpAut (cpf Q.cs Q.chi) L ∧
        (∀ v ∈ verts (cpf Q.cs Q.chi), L (act Q.cs (Q.cs.simple i) v) = act Q.cs (Q.cs.simple i) (L v)) ∧
        ∀ v ∈ verts (cpf Q.cs Q.chi), L (L v) = v := by
  obtain ⟨F, u, hu, hL⟩ := h
  have hcol : IsColDiag Q (1 : Equiv.Perm Q.B) := ⟨fun _ _ => rfl, fun _ => rfl⟩
  have hpiece : ∀ v, pieceT Q F u 1 v = FxO Q F (act Q.cs u v) := pieceT_one Q F u
  have hus : u * Q.cs.simple i = Q.cs.simple i * u := by
    rcases hu with rfl | rfl <;> simp
  have huu : u * u = 1 := by
    rcases hu with rfl | rfl
    · simp
    · exact Q.cs.simple_mul_simple_self i
  refine ⟨isSimpAut_congr _ (pieceT_isSimpAut Q F u hcol) (fun v hv => hL v hv), ?_, ?_⟩
  · intro v hv
    have hsv := act_mem_verts Q (Q.cs.simple i) hv
    have h1 : act Q.cs u (act Q.cs (Q.cs.simple i) v) = act Q.cs (Q.cs.simple i) (act Q.cs u v) := by
      rw [← act_mul, ← act_mul, hus]
    rw [hL _ hsv, hL _ hv, hpiece, hpiece, h1, fxo_act Q F _ (act_mem_verts Q u hv)]
  · intro v hv
    have huv := act_mem_verts Q u hv
    have huuv := act_mem_verts Q u huv
    rw [hL v hv, hL _ (pieceT_mem_verts Q F u hcol hv), hpiece, hpiece, ← fxo_act Q F u huv,
      fxo_fxo Q F huuv, ← act_mul, huu, act_one]

/-- the forward direction, over four abstract named vertices with the vertex tables. -/
theorem forward (Q : CoxFactor) (i : Q.B) (L : CPFVtx Q.B → CPFVtx Q.B) (a b c d : CPFVtx Q.B)
    (hV : verts (cpf Q.cs Q.chi) = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hsa : act Q.cs (Q.cs.simple i) a = b) (hsb : act Q.cs (Q.cs.simple i) b = a)
    (hsc : act Q.cs (Q.cs.simple i) c = d) (hsd : act Q.cs (Q.cs.simple i) d = c)
    (FX FY : Option F16.Refl)
    (hXa : FxO Q FX a = b) (hXb : FxO Q FX b = a) (hXc : FxO Q FX c = c) (hXd : FxO Q FX d = d)
    (hYa : FxO Q FY a = d) (hYb : FxO Q FY b = c) (hYc : FxO Q FY c = b) (hYd : FxO Q FY d = a)
    (hL : IsSimpAut (cpf Q.cs Q.chi) L)
    (hcomm : ∀ v ∈ verts (cpf Q.cs Q.chi), L (act Q.cs (Q.cs.simple i) v) = act Q.cs (Q.cs.simple i) (L v))
    (hinv : ∀ v ∈ verts (cpf Q.cs Q.chi), L (L v) = v) :
    ∃ (F : Option F16.Refl) (u : Q.G), (u = 1 ∨ u = Q.cs.simple i) ∧
        ∀ v ∈ verts (cpf Q.cs Q.chi), L v = pieceT Q F u 1 v := by
  have mem4 : ∀ v, v ∈ verts (cpf Q.cs Q.chi) ↔ (v = a ∨ v = b ∨ v = c ∨ v = d) := fun v => by
    rw [hV]; simp
  obtain h | h | h | h | h | h := core a b c d hab hac had hbc hbd hcd (act Q.cs (Q.cs.simple i)) L
    hsa hsb hsc hsd
    (fun v hv => (mem4 _).1 (hL.1.mapsTo ((mem4 v).2 hv)))
    (fun v hv => hcomm v ((mem4 v).2 hv))
    (fun v hv => hinv v ((mem4 v).2 hv))
  all_goals obtain ⟨h1, h2, h3, h4⟩ := h
  · refine ⟨none, 1, Or.inl rfl, fun v hv => ?_⟩
    rcases (mem4 v).1 hv with rfl | rfl | rfl | rfl <;> simp [pieceT_one, act_one, FxO, h1, h2, h3, h4]
  · refine ⟨none, Q.cs.simple i, Or.inr rfl, fun v hv => ?_⟩
    rcases (mem4 v).1 hv with rfl | rfl | rfl | rfl <;>
      simp [pieceT_one, FxO, hsa, hsb, hsc, hsd, h1, h2, h3, h4]
  · refine ⟨FX, 1, Or.inl rfl, fun v hv => ?_⟩
    rcases (mem4 v).1 hv with rfl | rfl | rfl | rfl <;>
      simp [pieceT_one, act_one, hXa, hXb, hXc, hXd, h1, h2, h3, h4]
  · refine ⟨FX, Q.cs.simple i, Or.inr rfl, fun v hv => ?_⟩
    rcases (mem4 v).1 hv with rfl | rfl | rfl | rfl <;>
      simp [pieceT_one, hsa, hsb, hsc, hsd, hXa, hXb, hXc, hXd, h1, h2, h3, h4]
  · refine ⟨FY, 1, Or.inl rfl, fun v hv => ?_⟩
    rcases (mem4 v).1 hv with rfl | rfl | rfl | rfl <;>
      simp [pieceT_one, act_one, hYa, hYb, hYc, hYd, h1, h2, h3, h4]
  · refine ⟨FY, Q.cs.simple i, Or.inr rfl, fun v hv => ?_⟩
    rcases (mem4 v).1 hv with rfl | rfl | rfl | rfl <;>
      simp [pieceT_one, hsa, hsb, hsc, hsd, hYa, hYb, hYc, hYd, h1, h2, h3, h4]

end Internal

section Exports

/--  No named hypothesis. -/
theorem rk1_aut (Q : CoxFactor) (hB : Fintype.card Q.B = 1) (i : Q.B) (L : CPFVtx Q.B → CPFVtx Q.B) :
    (IsSimpAut (cpf Q.cs Q.chi) L ∧
        (∀ v ∈ verts (cpf Q.cs Q.chi), L (act Q.cs (Q.cs.simple i) v) = act Q.cs (Q.cs.simple i) (L v)) ∧
        ∀ v ∈ verts (cpf Q.cs Q.chi), L (L v) = v) ↔
      ∃ (F : Option F16.Refl) (u : Q.G), (u = 1 ∨ u = Q.cs.simple i) ∧
        ∀ v ∈ verts (cpf Q.cs Q.chi), L v = pieceT Q F u 1 v := by
  have hb := F16.RkModel.rkBase Q.cs Q.chi hB i
  have hm := F16.RkVertex.rkMaps Q.cs Q.chi i hb
  constructor
  · rintro ⟨hL, hcomm, hinv⟩
    obtain ⟨hV, -, -⟩ := F16.rankOne_cpf Q.cs Q.chi hB i
    have hact : ∀ v : CPFVtx Q.B, act Q.cs (Q.cs.simple i) v = CPFVtx.mk v.root (-v.pt) := fun v => by
      show CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) v.pt) = _
      rw [hb.rep_simple]
    have key : ∃ FX FY : Option F16.Refl,
        FxO Q FX (CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i)) =
          CPFVtx.mk (simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i)) ∧
        FxO Q FX (CPFVtx.mk (simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))) =
          CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i) ∧
        FxO Q FX (CPFVtx.mk (-simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i)) =
          CPFVtx.mk (-simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i) ∧
        FxO Q FX (CPFVtx.mk (-simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))) =
          CPFVtx.mk (-simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i)) ∧
        FxO Q FY (CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i)) =
          CPFVtx.mk (-simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i)) ∧
        FxO Q FY (CPFVtx.mk (simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))) =
          CPFVtx.mk (-simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i) ∧
        FxO Q FY (CPFVtx.mk (-simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i)) =
          CPFVtx.mk (simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i)) ∧
        FxO Q FY (CPFVtx.mk (-simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))) =
          CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i) := by
      cases hc : Q.chi.colour i with
      | true =>
        obtain ⟨r1, r2, s1, s2⟩ := hm.black hc ((1 / 2 : ℝ) • simpleRoot i) (Or.inl rfl)
        obtain ⟨r3, r4, s3, s4⟩ := hm.black hc (-((1 / 2 : ℝ) • simpleRoot i)) (Or.inr rfl)
        refine ⟨some F16.Refl.SR, some F16.Refl.S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show Sx Q.chi (Rx Q.chi _) = _
          simp only [r1, s2]
        · show Sx Q.chi (Rx Q.chi _) = _
          simp only [r3, s4, neg_neg]
        · show Sx Q.chi (Rx Q.chi _) = _
          simp only [r2, s3, neg_neg]
        · show Sx Q.chi (Rx Q.chi _) = _
          simp only [r4, neg_neg, s1]
        · show Sx Q.chi _ = _
          simp only [s1]
        · show Sx Q.chi _ = _
          simp only [s3, neg_neg]
        · show Sx Q.chi _ = _
          simp only [s2]
        · show Sx Q.chi _ = _
          simp only [s4, neg_neg]
      | false =>
        obtain ⟨r1, r2, s1, s2⟩ := hm.white hc ((1 / 2 : ℝ) • simpleRoot i) (Or.inl rfl)
        obtain ⟨r3, r4, s3, s4⟩ := hm.white hc (-((1 / 2 : ℝ) • simpleRoot i)) (Or.inr rfl)
        refine ⟨some F16.Refl.S, some F16.Refl.SR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show Sx Q.chi _ = _
          simp only [s1]
        · show Sx Q.chi _ = _
          simp only [s3, neg_neg]
        · show Sx Q.chi _ = _
          simp only [s2]
        · show Sx Q.chi _ = _
          simp only [s4]
        · show Sx Q.chi (Rx Q.chi _) = _
          simp only [r1, s4]
        · show Sx Q.chi (Rx Q.chi _) = _
          simp only [r3, neg_neg, s2]
        · show Sx Q.chi (Rx Q.chi _) = _
          simp only [r2, s1]
        · show Sx Q.chi (Rx Q.chi _) = _
          simp only [r4, s3, neg_neg]
    obtain ⟨FX, FY, hXa, hXb, hXc, hXd, hYa, hYb, hYc, hYd⟩ := key
    exact forward Q i L _ _ _ _ hV
      (fun h => hb.half_ne (congrArg CPFVtx.pt h)) (fun h => hb.root_ne (congrArg CPFVtx.root h))
      (fun h => hb.root_ne (congrArg CPFVtx.root h))
      (fun h => hb.root_ne (congrArg CPFVtx.root h)) (fun h => hb.root_ne (congrArg CPFVtx.root h))
      (fun h => hb.half_ne (congrArg CPFVtx.pt h))
      (by rw [hact]) (by rw [hact]; simp only [neg_neg]) (by rw [hact]) (by rw [hact]; simp only [neg_neg])
      FX FY hXa hXb hXc hXd hYa hYb hYc hYd hL hcomm hinv
  · exact backward Q i L

end Exports

end Rk1Api

end F52
