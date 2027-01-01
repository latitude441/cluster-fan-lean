/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4c53
public import Library.Steps.P4l31e

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4C45D

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `W` is of type `D_n`: a numbering of the simple roots by `Fin n` carries `bf` to the Gram matrix of `D_n`. -/
def IsTypeD (Q : CoxFactor) : Prop :=
  ∃ e : Fin (Fintype.card Q.B) ≃ Q.B, ∀ a b : Fin (Fintype.card Q.B),
    bf Q (simpleRoot (e a)) (simpleRoot (e b)) = P4L31E.DGram (Fintype.card Q.B) a b

open Classical in
/-- The rewording (RW) and the "so" sentence (SO) of Corollary 4.5. -/
def C45D : Prop :=
  (∀ (Q : CoxFactor), Even (Fintype.card Q.B) →
    ((∃ b : Q.B, OddShape Q (Set.range simpleRoot) (Set.range simpleRoot) (simpleRoot b)) ↔ IsTypeD Q)) ∧
  (∀ (Q : CoxFactor) (w : Q.G), (∀ (μ : ℝ) (x : Q.B →₀ ℝ), grp Q w x = μ • x → x = 0) →
    ∀ (F : Refl) (g : Equiv.Perm (LTJ.Vt Q)), (∀ y, (g y : CPFVtx Q.B) = Tmap Q.chi F w y) →
      ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
          if IsTypeD Q then LTJ.sg (((Fintype.card Q.B / 2 : ℕ) : ℤ) + 1)
          else LTJ.sg ((Fintype.card Q.B / 2 : ℕ) : ℤ))

def UNIT_P4C45D : Prop := C45D

end P4C45D

namespace HXP4C45DAux

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP P4L31E

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open private armCount numberDiagram from Library.Steps.P4l31e

private theorem root_injective (Q : CoxFactor) :
    Function.Injective (F16.simpleRoot : Q.B → Q.B →₀ ℝ) :=
  fun _ _ => U01Aux.simpleRoot_inj Q

private theorem diagram_adj (Q : CoxFactor) (i j : Q.B) :
    (F26.coxeterGraph Q.M).Adj i j ↔ Jn Q (simpleRoot i) (simpleRoot j) := by
  constructor
  · exact P4L41CAux.adj_jn Q
  · intro h
    refine (D1Aux.adj_iff Q.M i j).2 ⟨fun hij => h.1 (congrArg simpleRoot hij), ?_⟩
    intro h2
    exact h.2 (F19.Glue.geometricForm_simpleRoot_of_eq_two h2)

private theorem gram_congr {m n : ℕ} (h : m = n) (i j : Fin m) :
    DGram n (finCongr h i) (finCongr h j) = DGram m i j := by
  subst n
  rfl

private theorem typeD_of_oddShape (Q : CoxFactor) (b : Q.B)
    (h : OddShape Q (Set.range simpleRoot) (Set.range simpleRoot) (simpleRoot b)) :
    P4C45D.IsTypeD Q := by
  classical
  let G := F26.coxeterGraph Q.M
  have hirr := (F26.Glue.isIrreducible_iff_F16 Q.M).2 Q.irr
  have htree := (D1.unitProof_D1 Q.B Q.G Q.M Q.cs hirr).1.1
  have hdeg : (G.neighborSet b).ncard = 3 := by
    have himage : simpleRoot '' G.neighborSet b =
        {y | y ∈ Set.range simpleRoot ∧ Jn Q (simpleRoot b) y} := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, (diagram_adj Q b i).1 hi⟩
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, (diagram_adj Q b i).2 hi, rfl⟩
    rw [← Set.ncard_image_of_injective _ (root_injective Q), himage]
    exact h.2.2.1
  have hcount : Nat.card (D1.Arm Q.M b) = 3 :=
    (armCount Q.M b htree).trans hdeg
  have harms (A : D1.Arm Q.M b) : Odd A.supp.ncard := by
    rw [A.ncard_supp]
    exact HXDGRMAux.chartOdd Q G simpleRoot (root_injective Q) (diagram_adj Q)
      b (Set.range simpleRoot) h A
  obtain ⟨k, y, u, v, hd, hcard⟩ :=
    HXD9G.graph_data Q.cs hirr b hdeg.ge hcount harms
  have hn : Fintype.card Q.B = (2 * k + 1) + 3 := by omega
  obtain ⟨e, he⟩ := numberDiagram hd hn
  refine ⟨(finCongr hn).trans e, fun i j => ?_⟩
  have hg := he (finCongr hn i) (finCongr hn j)
  rw [F26.Glue.geometricForm_simpleRoot_simpleRoot, gram_congr hn i j] at hg
  change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (e (finCongr hn i)))
    (simpleRoot (e (finCongr hn j))) = _
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  exact hg

private theorem rank_ge_four (Q : CoxFactor) {n : ℕ} (hn : n = Fintype.card Q.B)
    (heven : Even n) (e : Fin n ≃ Q.B)
    (hAdj : ∀ i j, Jn Q (simpleRoot (e i)) (simpleRoot (e j)) ↔ DAdj n i j) :
    4 ≤ n := by
  by_contra h
  have hpos : 0 < n := hn.symm ▸ Fintype.card_pos_iff.mpr Q.irr.1
  have hpar := Nat.even_iff.mp heven
  have ht : n = 2 := by omega
  have hno (u v : Q.B) (huv : (F16.coxeterGraph Q.M).Adj u v) : False := by
    have hj := P4L41CAux.adj_jn Q huv
    have hd : DAdj n (e.symm u) (e.symm v) :=
      (hAdj _ _).mp (by simpa only [Equiv.apply_symm_apply] using hj)
    have hi := (e.symm u).isLt
    have hj' := (e.symm v).isLt
    unfold DAdj at hd
    omega
  have walk_eq {u v : Q.B} (p : (F16.coxeterGraph Q.M).Walk u v) : u = v := by
    cases p with
    | nil => rfl
    | cons huv _ => exact (hno _ _ huv).elim
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hEq := e.injective (walk_eq (Q.irr.2.preconnected (e i) (e j)).some)
  have hVal : (0 : ℕ) = 1 := congrArg Fin.val hEq
  omega

set_option maxHeartbeats 1600000 in
private theorem oddShape_of_typeD (Q : CoxFactor) (heven : Even (Fintype.card Q.B))
    (h : P4C45D.IsTypeD Q) :
    ∃ b : Q.B, OddShape Q (Set.range simpleRoot) (Set.range simpleRoot) (simpleRoot b) := by
  classical
  obtain ⟨e, he⟩ := h
  let n := Fintype.card Q.B
  change Even n at heven
  let f (i : Fin n) := F16.simpleRoot (e i)
  have hf : Function.Injective f := (root_injective Q).comp e.injective
  have hrange : Set.range f = Set.range (F16.simpleRoot : Q.B → Q.B →₀ ℝ) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨e.symm b, congrArg F16.simpleRoot (e.apply_symm_apply b)⟩
  have hadj (i j : Fin n) : Jn Q (f i) (f j) ↔ DAdj n i j := by
    have hg : bf Q (f i) (f j) = DGram n i j := he i j
    rw [Jn, hf.ne_iff, hg, DGram]
    by_cases hij : i = j
    · subst j
      have hd : ¬ DAdj n i i := by unfold DAdj; omega
      simp [hd]
    · by_cases hd : DAdj n i j <;> norm_num [hij, hd]
  have hn : 4 ≤ n := rank_ge_four Q rfl heven e hadj
  let b : Fin n := ⟨n - 3, by omega⟩
  let p : Fin n := ⟨n - 4, by omega⟩
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have hb : b.val + 3 = n := by dsimp [b]; omega
  refine ⟨e b, ?_⟩
  change OddShape Q (Set.range simpleRoot) (Set.range simpleRoot) (f b)
  rw [← hrange]
  refine ⟨?_, ⟨b, rfl⟩, ?_, ?_⟩
  · rw [hrange]
    exact P4L41CAux.simple_comp Q
  · have hNbr (j : Fin n) : DAdj n b j ↔ j = p ∨ j = u ∨ j = v := by
      have hj := j.isLt
      simp only [DAdj, Fin.ext_iff, p, u, v]
      omega
    apply Set.ncard_eq_three.mpr
    refine ⟨f p, f u, f v, hf.ne (by intro h; have := congrArg Fin.val h; dsimp [p, u] at this; omega),
      hf.ne (by intro h; have := congrArg Fin.val h; dsimp [p, v] at this; omega),
      hf.ne (by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega), ?_⟩
    ext x
    change (x ∈ Set.range f ∧ Jn Q (f b) x) ↔ x ∈ ({f p, f u, f v} : Set _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      rcases (hNbr j).1 ((hadj b j).1 hj) with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨p, rfl⟩, (hadj b p).2 ((hNbr p).2 (Or.inl rfl))⟩
      · exact ⟨⟨u, rfl⟩, (hadj b u).2 ((hNbr u).2 (Or.inr (Or.inl rfl)))⟩
      · exact ⟨⟨v, rfl⟩, (hadj b v).2 ((hNbr v).2 (Or.inr (Or.inr rfl)))⟩
  · intro D hD
    have hcut (i : Fin n) : f i ∈ Set.range f \ {f b} ↔ i.val + 3 ≠ n := by
      simp only [Set.mem_sdiff, Set.mem_range_self, Set.mem_singleton_iff, true_and, hf.eq_iff,
        Fin.ext_iff]
      omega
    by_cases hLeaf : ∃ i : Fin n, n ≤ i.val + 2 ∧ f i ∈ D
    · obtain ⟨i, hi, hiD⟩ := hLeaf
      -- Each of the last two vertices is isolated in the cut diagram.
      have hs : ({f i} : Set _) = D := hD.2.2.2 _ (Set.singleton_subset_iff.mpr hiD)
        ⟨f i, Set.mem_singleton _⟩ (by
          rintro x hx y hy hj
          rw [Set.mem_singleton_iff.mp hx] at hj
          obtain ⟨⟨j, rfl⟩, hjb⟩ := hD.1 hy
          have hjcut := (hcut j).1 ⟨⟨j, rfl⟩, hjb⟩
          have hd := (hadj i j).1 hj
          have hiLt := i.isLt
          have hjLt := j.isLt
          unfold DAdj at hd
          omega)
      rw [← hs, Set.ncard_singleton]
      exact ⟨0, rfl⟩
    · let ι (i : Fin (n - 3)) : Fin n := ⟨i.val, by have := i.isLt; omega⟩
      let arm (i : Fin (n - 3)) := f (ι i)
      let z : Fin (n - 3) := ⟨0, by omega⟩
      -- Membership in D propagates in both directions between consecutive indices.
      have arm_cut (i : Fin (n - 3)) : arm i ∈ Set.range f \ {f b} := by
        apply (hcut (ι i)).2
        have := i.isLt
        change i.val + 3 ≠ n
        omega
      have mem_iff_zero : ∀ k (hk : k < n - 3), arm ⟨k, hk⟩ ∈ D ↔ arm z ∈ D := by
        intro k
        induction k with
        | zero => intro hk; rfl
        | succ k ih =>
          intro hk
          let a : Fin (n - 3) := ⟨k, by omega⟩
          let a' : Fin (n - 3) := ⟨k + 1, hk⟩
          have hab : DAdj n (ι a) (ι a') := by
            left
            change k + 1 = k + 1 ∧ k + 1 + 2 ≤ n
            omega
          have hj : Jn Q (arm a) (arm a') := (hadj _ _).2 hab
          have hj' : Jn Q (arm a') (arm a) := HXDZSMAux.jn_symm hj
          have hm : arm a' ∈ D ↔ arm a ∈ D :=
            ⟨fun h => hD.2.2.1 _ h _ (arm_cut a) hj',
              fun h => hD.2.2.1 _ h _ (arm_cut a') hj⟩
          exact hm.trans (ih a.isLt)
      have hsub : D ⊆ Set.range arm := by
        intro x hx
        obtain ⟨⟨i, rfl⟩, hib⟩ := hD.1 hx
        have hic := (hcut i).1 ⟨⟨i, rfl⟩, hib⟩
        have hin : ¬ n ≤ i.val + 2 := fun hi => hLeaf ⟨i, hi, hx⟩
        exact ⟨⟨i.val, by omega⟩, congrArg f (Fin.ext rfl)⟩
      obtain ⟨x, hx⟩ := hD.2.1
      obtain ⟨i, rfl⟩ := hsub hx
      have hz := (mem_iff_zero i.val i.isLt).1 hx
      have hs : Set.range arm = D := Set.Subset.antisymm (by
        rintro _ ⟨j, rfl⟩
        exact (mem_iff_zero j.val j.isLt).2 hz) hsub
      have harm : Function.Injective arm := fun i j hij =>
        Fin.ext (congrArg (fun a : Fin n => a.val) (hf hij))
      rw [← hs, Set.ncard_range_of_injective harm, Nat.card_fin, Nat.odd_iff]
      have hpar := Nat.even_iff.mp heven
      omega

theorem rewording (Q : CoxFactor) (heven : Even (Fintype.card Q.B)) :
    (∃ b : Q.B, OddShape Q (Set.range simpleRoot) (Set.range simpleRoot) (simpleRoot b)) ↔
      P4C45D.IsTypeD Q :=
  ⟨fun ⟨b, h⟩ => typeD_of_oddShape Q b h, oddShape_of_typeD Q heven⟩

end HXP4C45DAux

theorem P4C45D.unitProof_P4C45D : P4C45D.UNIT_P4C45D := by
  classical
  refine ⟨HXP4C45DAux.rewording, ?_⟩
  intro Q w hw F g hg φ hφ
  obtain ⟨heven, -, -, -, -, htrace, hb⟩ := P4C53.unitProof_P4C53 Q w hw
  have htype := hb.trans (HXP4C45DAux.rewording Q heven)
  have ht := htrace F g hg φ hφ
  by_cases hD : P4C45D.IsTypeD Q
  · simpa [hD, htype.mpr hD] using ht
  · have hzero : RHOP.bw Q w = 0 := by
      rcases HXRHOPAux.bw_cases Q w with ⟨hzero, -⟩ | ⟨hone, -⟩
      · exact hzero
      · exact (hD (htype.mp hone)).elim
    simpa [hD, hzero] using ht
