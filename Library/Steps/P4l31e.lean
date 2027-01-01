/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Ltj
public import Library.Steps.D9
public import Library.Base013.Para

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L31E

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The edges of the diagram `D_n` on `{0, ..., n-1}`. -/
def DAdj (n : ℕ) (a b : Fin n) : Prop :=
  (a.val + 1 = b.val ∧ b.val + 2 ≤ n) ∨ (b.val + 1 = a.val ∧ a.val + 2 ≤ n) ∨
    (a.val + 3 = n ∧ b.val + 1 = n) ∨ (b.val + 3 = n ∧ a.val + 1 = n)

open Classical in
/-- `1`, `-1/2` on an edge, `0` otherwise. -/
noncomputable def DGram (n : ℕ) (a b : Fin n) : ℝ := if a = b then 1 else if DAdj n a b then -1 / 2 else 0

/-- **Lemma 3.1 (e) of the fourth paper, first half:** every odd branch component is of type `D_(2k)`, `k ≥ 2`. -/
def UNIT_P4L31E : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (C : Set (Q.B →₀ ℝ)), C ∈ RHOP.oddComps Q w →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ e : Fin (2 * k) ≃ C, ∀ a b : Fin (2 * k), bf Q (e a) (e b) = DGram (2 * k) a b

end P4L31E

namespace HXP4L31EAux

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP P4L31E

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private theorem armCount {B : Type} [Fintype B] (M : CoxeterMatrix B) (t : B)
    (ht : (F26.coxeterGraph M).IsTree) :
    Nat.card (D1.Arm M t) = ((F26.coxeterGraph M).neighborSet t).ncard := by
  classical
  let G := F26.coxeterGraph M
  let cutVertex (x : G.neighborSet t) : ↥({t}ᶜ : Set B) :=
    ⟨x.val, (show G.Adj t x.val from x.property).ne'⟩
  let arm (x : G.neighborSet t) : D1.Arm M t :=
    (D1Aux.Hb M t).connectedComponentMk (cutVertex x)
  have hinj : Function.Injective arm := by
    intro x y he
    have h := HXDGRMAux.uniqueAttachment (G := G) ht.isAcyclic t (arm x)
      ⟨cutVertex x, rfl⟩ ⟨cutVertex y, he.symm⟩ x.property y.property
    exact Subtype.ext (congrArg (fun v : (arm x).supp => v.val.val) h)
  have hsurj : Function.Surjective arm := by
    intro A
    obtain ⟨x, hx, hxcut, hA⟩ := HXD9G.arm_nbr ht.connected A A.nonempty_supp
    exact ⟨⟨x, hx⟩, hA⟩
  exact (Nat.card_congr (Equiv.ofBijective arm ⟨hinj, hsurj⟩)).symm.trans
    (Nat.card_coe_set_eq _)

private theorem dGramComm (n : ℕ) (a b : Fin n) : DGram n a b = DGram n b a := by
  classical
  have hadj : DAdj n b a ↔ DAdj n a b := by
    unfold DAdj
    tauto
  simp only [DGram, hadj, eq_comm (a := b) (b := a)]

/-- Reverse the long path, then append the two leaves at the fork. -/
private theorem numberDiagram {B : Type} [Fintype B] {M : CoxeterMatrix B}
    {p : ℕ} {y : ℕ → B} {u v : B} (hd : HXD9C.PathData M p y u v)
    (hcard : Fintype.card B = p + 3) :
    ∃ e : Fin (p + 3) ≃ B, ∀ a b,
      F26.CoxeterMatrix.geometricForm M (F26.simpleRoot (e a)) (F26.simpleRoot (e b)) =
        DGram (p + 3) a b := by
  classical
  let f (i : Fin (p + 3)) : B :=
    if i.val ≤ p then y (p - i.val) else if i.val = p + 1 then u else v
  have ordered (a b : Fin (p + 3)) (hab : a.val ≤ b.val) :
      F26.CoxeterMatrix.geometricForm M (F26.simpleRoot (f a)) (F26.simpleRoot (f b)) =
        DGram (p + 3) a b := by
    have ha' := a.isLt
    have hb' := b.isLt
    by_cases ha : a.val ≤ p
    · by_cases hb : b.val ≤ p
      · have hEq : p - a.val = p - b.val ↔ a = b := by
          constructor
          · intro h
            exact Fin.ext (by omega)
          · rintro rfl
            rfl
        have hAdj : DAdj (p + 3) a b ↔
            (p - a.val) + 1 = p - b.val ∨ (p - b.val) + 1 = p - a.val := by
          unfold DAdj
          omega
        simp only [f, ite_eq_left ha, ite_eq_left hb, hd.hg _ _ (Nat.sub_le p a.val) (Nat.sub_le p b.val),
          hEq, DGram, hAdj]
      · have hNe : a ≠ b := fun e => hb (e ▸ ha)
        have hAdj : DAdj (p + 3) a b ↔ p - a.val = 0 := by
          unfold DAdj
          omega
        by_cases h : b.val = p + 1
        · simp only [f, ite_eq_left ha, ite_eq_right hb, ite_eq_left h, hd.hc _ (Nat.sub_le p a.val),
            DGram, ite_eq_right hNe, hAdj]
        · simp only [f, ite_eq_left ha, ite_eq_right hb, ite_eq_right h, hd.hc' _ (Nat.sub_le p a.val),
            DGram, ite_eq_right hNe, hAdj]
    · by_cases hEq : a = b
      · subst b
        simp [DGram, F26.Glue.geometricForm_simpleRoot_self]
      · have hlt : a.val < b.val := lt_of_le_of_ne hab (fun h => hEq (Fin.ext h))
        have hb : ¬ b.val ≤ p := by omega
        have h1 : a.val = p + 1 := by omega
        have h2 : b.val ≠ p + 1 := by omega
        have hAdj : ¬ DAdj (p + 3) a b := by
          unfold DAdj
          omega
        simpa only [f, ite_eq_right ha, ite_eq_right hb, ite_eq_left h1, ite_eq_right h2,
          DGram, ite_eq_right hEq, ite_eq_right hAdj] using hd.hcc
  have hGram (a b : Fin (p + 3)) :
      F26.CoxeterMatrix.geometricForm M (F26.simpleRoot (f a)) (F26.simpleRoot (f b)) =
        DGram (p + 3) a b := by
    rcases le_total a.val b.val with h | h
    · exact ordered a b h
    · rw [F26.Glue.geometricForm_comm, dGramComm _ a b]
      exact ordered b a h
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have h := hGram a b
    rw [← hab, F26.Glue.geometricForm_simpleRoot_self] at h
    simp only [DGram, ite_eq_right hne] at h
    split at h <;> norm_num at h
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  exact ⟨Equiv.ofBijective f hbij, hGram⟩

private theorem oddComponentGram : P4L31E.UNIT_P4L31E := by
  classical
  intro Q w C hC
  obtain ⟨b, hOdd, -⟩ := hC
  obtain ⟨g, S, t, hRange, hBranch⟩ := HXDGRMAux.oddComponentChart HXDSYSAux.simple_system Q
    {x | grp Q w x = x ∨ grp Q w x = -x} 1 C b hOdd
  let K : Set Q.B := ↑S
  let _ : Fintype K := inferInstanceAs (Fintype S)
  let N := F13.restrictMatrix Q.M K
  let G := F26.coxeterGraph N
  let f (i : K) := grp Q g (F16.simpleRoot i.val)
  change C = Set.range f at hRange
  change b = f t at hBranch
  have hinj : Function.Injective f := (HXDKITAux.f_inj Q g).comp Subtype.val_injective
  have hform (i j : K) : bf Q (f i) (f j) = bf Q (F16.simpleRoot i.val) (F16.simpleRoot j.val) :=
    F16.Glue.geometricForm_geometricRepresentation Q.cs g _ _
  have hadj (i j : K) : G.Adj i j ↔ Jn Q (f i) (f j) := by
    rw [show G.Adj i j ↔ i ≠ j ∧ N i j ≠ 2 from D1Aux.adj_iff N i j, Jn, hinj.ne_iff, hform]
    change (i ≠ j ∧ Q.M i.val j.val ≠ 2) ↔
      (i ≠ j ∧ bf Q (F16.simpleRoot i.val) (F16.simpleRoot j.val) ≠ 0)
    refine and_congr_right fun hne => ⟨?_, ?_⟩
    · intro h hz
      have hlt := F19.Glue.geometricForm_simpleRoot_le_neg_half (M := Q.M)
        (fun e => hne (Subtype.ext e)) h
      change bf Q (F16.simpleRoot i.val) (F16.simpleRoot j.val) ≤ -1 / 2 at hlt
      linarith
    · intro h h2
      exact h (F19.Glue.geometricForm_simpleRoot_of_eq_two h2)
  have shape : OddShape Q (Zs Q w) (Set.range f) (f t) := by
    rw [← hRange, ← hBranch]
    exact hOdd
  have hconn := HXDGRMAux.chartConnected Q G f hinj hadj (Zs Q w) shape.1 t
  have hirr : F26.IsIrreducible N := ⟨⟨t⟩, hconn⟩
  have : Finite N.Group := Finite.of_injective _ (F13.Para.psi_injective Q.cs K)
  have hdeg : (G.neighborSet t).ncard = 3 := by
    have hi : f '' G.neighborSet t = {z | z ∈ Set.range f ∧ Jn Q (f t) z} := by
      ext z
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, (hadj t i).mp hi⟩
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, (hadj t i).mpr hi, rfl⟩
    rw [← Set.ncard_image_of_injective _ hinj, hi]
    exact shape.2.2.1
  have hbr : D1.IsBranch N t := hdeg.ge
  have ht := (D1.unitProof_D1 K N.Group N N.toCoxeterSystem hirr).1.1
  have har : Nat.card (D1.Arm N t) = 3 := (armCount N t ht).trans hdeg
  have hodd (A : D1.Arm N t) : Odd A.supp.ncard := by
    rw [A.ncard_supp]
    exact HXDGRMAux.chartOdd Q G f hinj hadj t (Zs Q w) shape A
  obtain ⟨k, y, u, v, hd, hcard⟩ := HXD9G.graph_data N.toCoxeterSystem hirr t hbr har hodd
  obtain ⟨e, he⟩ := numberDiagram hd hcard
  let into (i : K) : C := ⟨f i, hRange.ge (Set.mem_range_self i)⟩
  have hbInto : Function.Bijective into := by
    refine ⟨fun _ _ h => hinj (congrArg Subtype.val h), ?_⟩
    intro z
    obtain ⟨i, hi⟩ := hRange.le z.property
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨k + 2, by omega, ?_⟩
  rw [show 2 * (k + 2) = (2 * k + 1) + 3 by omega]
  refine ⟨e.trans (Equiv.ofBijective into hbInto), fun a b => ?_⟩
  change bf Q (f (e a)) (f (e b)) = _
  rw [hform, ← he a b]
  change F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot (e a).val) (F16.simpleRoot (e b).val) = _
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, F26.Glue.geometricForm_simpleRoot_simpleRoot]
  rfl

end HXP4L31EAux

theorem P4L31E.unitProof_P4L31E : P4L31E.UNIT_P4L31E := by
  exact HXP4L31EAux.oddComponentGram
