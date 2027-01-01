/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base052.LpApi
public import Library.Steps.D9
public import Library.Steps.P4l31e
public import Library.Steps.P4p34
public import Library.Steps.P4main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4EBIT

open PaperIV F16

variable {B : Type}

/-- The labels of the diagram `E_n`, nodes counted from 0: the edges are `1 - 3`, `3 - 4`, `4 - 5`, ..., `(n - 1) - n` and `2 - 4` in
the numbering of the text. -/
def eLabel {r : ℕ} (i j : Fin r) : ℕ :=
  let x := min i.val j.val
  let y := max i.val j.val
  if i = j then 1 else if (x + 2 = y ∧ x ≤ 1) ∨ (x + 1 = y ∧ 2 ≤ x) then 3 else 2

/-- The set `C` of nodes is of type `A_r`, `r ≥ 1`. -/
def IsTypeAOn (M : CoxeterMatrix B) (C : Set B) (r : ℕ) : Prop :=
  1 ≤ r ∧ ∃ e : C ≃ Fin r, ∀ i j : C, M i.val j.val = aLabel (e i) (e j)

/-- `W` is of type `D_n`, `n ≥ 4`. -/
def IsTypeD (M : CoxeterMatrix B) (n : ℕ) : Prop := 4 ≤ n ∧ ∃ e : B ≃ Fin n, ∀ i j, M i j = dLabel (e i) (e j)

/-- `W` is of type `E_n`, `n = 6, 7, 8`. -/
def IsTypeE (M : CoxeterMatrix B) (n : ℕ) : Prop := 6 ≤ n ∧ n ≤ 8 ∧ ∃ e : B ≃ Fin n, ∀ i j, M i j = eLabel (e i) (e j)

/-- The diagram on `I` has a component of type `D_j`, `j ≥ 4`. -/
def HasD (M : CoxeterMatrix B) (I : Set B) : Prop := ∃ (C : Set B) (j : ℕ), IsDiagramComponent M I C ∧ IsTypeDOn M C j

/-- The sum of `v_2(r_i + 1)` over the components of type `A_(r_i)` of the diagram on `I` (`r_i` is the number of nodes). -/
noncomputable def typeAsum (M : CoxeterMatrix B) (I : Set B) : ℕ :=
  ∑ᶠ C ∈ {C : Set B | IsDiagramComponent M I C ∧ ∃ r, IsTypeAOn M C r}, padicValNat 2 (Nat.card C + 1)

/-- **Proposition 3.4 of the earlier paper on fixed complexes and reflection traces** (the bit `b(w)` in every type), whole. -/
def UNIT_P4EBIT : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M →
    (∀ w : W,
      -- Pc(w^2) = x W_I x⁻¹ for some x and I
      (∃ (x : W) (I : Set B), ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) ∧
      ∀ (x : W) (I : Set B), ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I →
        -- Z(w) = x Φ_I, so the type of Z(w) is the type of the diagram on I
        residualRoots cs w = rho cs x '' {a | a ∈ roots cs ∧ a ∈ Submodule.span ℝ (simpleRoot '' I)} ∧
        -- a component of type D_j, j ≥ 4, occurs only in the types D_n, E_6, E_7, E_8, and then D(w) is a positive integer
        (HasD M I → ((∃ n, IsTypeD M n) ∨ ∃ n, IsTypeE M n) ∧ ∃ d : ℕ, 0 < d ∧ (d : ℝ) = movingDet cs w) ∧
        -- (a)
        (¬ HasD M I → obstruction cs w = 0) ∧
        -- (b) the half-sum in η(w) is an integer, and b(w) = 1 exactly when κ(w) = η(w)
        (HasD M I → Even (typeAsum M I) ∧ ∀ d : ℕ, (d : ℝ) = movingDet cs w →
          (obstruction cs w = 1 ↔ padicValNat 2 d % 2 = typeAsum M I / 2 % 2)) ∧
        -- (c) type E_n
        ∀ n, IsTypeE M n →
          (∀ C j, IsDiagramComponent M I C → IsTypeDOn M C j → j = 4 ∨ j = 6) ∧
          (HasD M I →
            (IsTypeDOn M I 4 ∨ IsTypeDOn M I 6 ∨
              (n = 8 ∧ ∃ C C' : Set B, IsDiagramComponent M I C ∧ IsDiagramComponent M I C' ∧ I = C ∪ C' ∧
                IsTypeDOn M C 4 ∧ IsTypeAOn M C' 2)) ∧
            typeAsum M I / 2 % 2 = 0) ∧
          ∀ d : ℕ, (d : ℝ) = movingDet cs w →
            (obstruction cs w = 1 ↔
              (∃ C, IsDiagramComponent M I C ∧ (IsTypeDOn M C 4 ∨ IsTypeDOn M C 6)) ∧ Even (padicValNat 2 d))) ∧
    -- b(w) and both dimensions are functions of the characteristic polynomial of w and the type of Pc(w^2)
    ∀ u v : W, LinearMap.charpoly (rho cs u) = LinearMap.charpoly (rho cs v) → SameClosureType cs u v →
      obstruction cs u = obstruction cs v ∧
      (2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (F : Refl), F1.dim (Kfw cs χ F u) = F1.dim (Kfw cs χ F v))

end P4EBIT

/-! Diagram lemmas for Proposition 3.4 of the earlier paper on fixed complexes and reflection traces: numbering of a path; the diagrams with a branch node; symmetries of `D_r`. -/

namespace HXP4EGA

open PaperIV P4EBIT

/-- A connected graph without cycle and with at most two neighbours at each vertex is a path. -/
theorem path_numbering {V : Type} [Finite V] (G : SimpleGraph V) (hc : G.Connected) (ha : G.IsAcyclic)
    (hd : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ a = c ∨ b = c) :
    ∃ e : V ≃ Fin (Nat.card V), ∀ i j, G.Adj i j ↔ ((e i).val + 1 = (e j).val ∨ (e j).val + 1 = (e i).val) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v0⟩ := hc.nonempty
  rcases subsingleton_or_nontrivial V with hs | hn
  · refine ⟨Finite.equivFin V, fun i j => ⟨fun h => absurd (Subsingleton.elim i j) h.ne, fun h => ?_⟩⟩
    rw [Subsingleton.elim i j] at h
    omega
  · obtain ⟨l, hl⟩ := (⟨hc, ha⟩ : G.IsTree).exists_vert_degree_one_of_nontrivial
    have hleaf : ∀ a b, G.Adj l a → G.Adj l b → a = b := by
      intro a b h1 h2
      obtain ⟨c, hc'⟩ := Finset.card_eq_one.1 hl
      have e1 : a ∈ G.neighborFinset l := by simpa using h1
      have e2 : b ∈ G.neighborFinset l := by simpa using h2
      rw [hc', Finset.mem_singleton] at e1 e2
      rw [e1, e2]
    have key : ∀ L, L + 1 ≤ Nat.card V → ∃ y : ℕ → V, y 0 = l ∧ (∀ s t, s ≤ L → t ≤ L → y s = y t → s = t) ∧
        ∀ t, t < L → G.Adj (y t) (y (t + 1)) := by
      intro L
      induction L with
      | zero => intro _; exact ⟨fun _ => l, rfl, fun s t hs ht _ => by omega, fun t ht => by omega⟩
      | succ L ih =>
        intro hL
        obtain ⟨y, h0, hinj, hadj⟩ := ih (by omega)
        let S : Set V := y '' Set.Iic L
        have hSne : ∃ t, t ∉ S := by
          by_contra hcon
          push Not at hcon
          have h1 : S = Set.univ := Set.eq_univ_of_forall hcon
          have h2 : S.ncard ≤ L + 1 := by
            have h3 : S.ncard ≤ (Set.Iic L).ncard := Set.ncard_image_le (Set.finite_Iic L)
            have h4 : (Set.Iic L).ncard = L + 1 := by
              rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
            omega
          rw [h1, Set.ncard_univ] at h2
          omega
        obtain ⟨t0, ht0⟩ := hSne
        obtain ⟨s, ⟨k, hk, rfl⟩, t, ht, hst⟩ := D1Aux.boundary G (S := S) (x := l) ⟨0, Nat.zero_le _, h0⟩ ht0 (hc.preconnected l t0)
        have hk' : k ≤ L := hk
        have htne : ∀ n, n ≤ L → t ≠ y n := fun n hn e => ht ⟨n, hn, e.symm⟩
        have hkL : k = L := by
          by_contra hne
          have hlt : k < L := by omega
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · exact htne 1 (by omega) (hleaf _ _ (h0 ▸ hst) (h0 ▸ hadj 0 hlt))
          · have a1 : G.Adj (y k) (y (k - 1)) := by
              have := hadj (k - 1) (by omega)
              rw [show k - 1 + 1 = k by omega] at this
              exact this.symm
            rcases hd _ _ _ _ a1 (hadj k hlt) hst with h | h | h
            · have := hinj _ _ (by omega) (by omega) h; omega
            · exact htne _ (by omega) h.symm
            · exact htne _ (by omega) h.symm
        subst hkL
        refine ⟨fun n => if n ≤ k then y n else t, by simp [h0], ?_, ?_⟩
        · intro s' t' hs' ht' h
          by_cases h1 : s' ≤ k <;> by_cases h2 : t' ≤ k <;> simp only [h1, h2, ite_true, ite_false] at h
          · exact hinj s' t' h1 h2 h
          · exact absurd h.symm (htne s' h1)
          · exact absurd h (htne t' h2)
          · omega
        · intro t' ht'
          by_cases h1 : t' < k
          · simp only [show t' ≤ k by omega, show t' + 1 ≤ k by omega, ite_true]
            exact hadj t' h1
          · have : t' = k := by omega
            subst this
            simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
            exact hst
    have hpos : 0 < Nat.card V := Nat.card_pos
    obtain ⟨y, h0, hinj, hadj⟩ := key (Nat.card V - 1) (by omega)
    let f : Fin (Nat.card V) → V := fun k => y k.val
    have hf : Function.Injective f := fun i j h => Fin.ext (hinj _ _ (by omega) (by omega) h)
    have hfb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by rw [Fintype.card_fin, Nat.card_eq_fintype_card]⟩
    let e := Equiv.ofBijective f hfb
    have far : ∀ i j, i < j → j < Nat.card V → G.Adj (y i) (y j) → i + 1 = j := by
      intro i j hij hj h
      by_contra hne
      have a2 := hadj i (by omega)
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have := hinj _ _ (by omega) (by omega) (hleaf _ _ (h0 ▸ h) (h0 ▸ a2)); omega
      · have a1 : G.Adj (y i) (y (i - 1)) := by
          have := hadj (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at this
          exact this.symm
        rcases hd _ _ _ _ a1 a2 h with h | h | h <;> have := hinj _ _ (by omega) (by omega) h <;> omega
    refine ⟨e.symm, fun i j => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change G.Adj (y i.val) (y j.val) ↔ _
    constructor
    · intro h
      rcases lt_trichotomy i.val j.val with hij | hij | hij
      · exact Or.inl (far _ _ hij j.isLt h)
      · exact absurd (by rw [hij]) h.ne
      · exact Or.inr (far _ _ hij i.isLt h.symm)
    · rintro (h | h)
      · rw [← h]; exact hadj _ (by omega)
      · rw [← h]; exact (hadj _ (by omega)).symm

/-! The diagram with arms of 1, 2 and 5 nodes (not positive definite). -/
def kk : Fin 9 → Fin 3 := ![2, 0, 1, 1, 2, 2, 2, 2, 2]
def tt : Fin 9 → ℕ := ![0, 1, 1, 2, 1, 2, 3, 4, 5]
def ww : Fin 9 → ℤ := ![6, 3, 4, 2, 5, 4, 3, 2, 1]
def EE (i j : Fin 9) : Bool :=
  decide ((i, j) ∈ ([(0, 1), (0, 2), (0, 4), (2, 3), (4, 5), (5, 6), (6, 7), (7, 8)] : List (Fin 9 × Fin 9)))
theorem e1 : ∀ i j, EE i j = true → i < j := by decide +kernel
theorem e2 : ∀ i j, EE i j = true → (kk i = kk j ∧ (tt i + 1 = tt j ∨ tt j + 1 = tt i)) ∨
    (kk i ≠ kk j ∧ ((tt i = 0 ∧ tt j = 1) ∨ (tt i = 1 ∧ tt j = 0))) := by decide +kernel
theorem e3 : ∀ i j : Fin 9, (tt i = 0 ∧ tt j = 0) ∨ (kk i = kk j ∧ tt i = tt j) → i = j := by decide +kernel
theorem e4 : ∀ k, 0 ≤ ww k := by decide +kernel
theorem e5 : ∑ k, ww k ^ 2 - ∑ k, ∑ l, (if EE k l = true then 1 else 0) * ww k * ww l = 0 := by decide +kernel

section Tripod
open private armCount from Library.Steps.P4l31e
variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

open F26 in
/-- The three arms of a branch node, each numbered from the branch node. -/
theorem arms {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : F26.IsIrreducible M) (b : B) (hb : D1.IsBranch M b) :
    ∃ (len : Fin 3 → ℕ) (p : Fin 3 → ℕ → B), len 0 = 1 ∧ 1 ≤ len 1 ∧ len 1 ≤ 2 ∧ len 1 ≤ len 2 ∧
      (∀ k, p k 0 = b) ∧ (∀ v, v ≠ b → ∃ k t, 1 ≤ t ∧ t ≤ len k ∧ v = p k t) ∧
      (∀ k s t, s ≤ len k → t ≤ len k → p k s = p k t → s = t) ∧
      (∀ k k' s t, 1 ≤ s → s ≤ len k → 1 ≤ t → t ≤ len k' → p k s = p k' t → k = k') ∧
      (∀ k s t, s ≤ len k → t ≤ len k → ((coxeterGraph M).Adj (p k s) (p k t) ↔ (s + 1 = t ∨ t + 1 = s))) ∧
      (∀ k k' s t, k ≠ k' → 1 ≤ s → s ≤ len k → 1 ≤ t → t ≤ len k' → ¬(coxeterGraph M).Adj (p k s) (p k' t)) ∧
      Fintype.card B = 1 + len 0 + len 1 + len 2 := by
  classical
  obtain ⟨⟨htree, huniq, hdeg, hlab⟩, hone, hthree⟩ := D1.unitProof_D1 B W M cs hirr
  have hconn : (coxeterGraph M).Connected := hirr.2
  have hbr : ∀ c, 3 ≤ ((coxeterGraph M).neighborSet c).ncard → c = b := fun c hc => huniq c b hc hb
  haveI : Fintype (D1.Arm M b) := Fintype.ofFinite _
  have hc3 : (Finset.univ : Finset (D1.Arm M b)).card = 3 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, armCount M b htree, hdeg b hb]
  obtain ⟨A0, hA0⟩ := hone b hb
  have hc2 : ((Finset.univ : Finset (D1.Arm M b)).erase A0).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), hc3]
  obtain ⟨A1, A2, h12, hset, hle⟩ : ∃ A1 A2 : D1.Arm M b, A1 ≠ A2 ∧ (Finset.univ : Finset (D1.Arm M b)).erase A0 = {A1, A2} ∧
      A1.supp.ncard ≤ A2.supp.ncard := by
    obtain ⟨x, y, hxy, h⟩ := Finset.card_eq_two.1 hc2
    rcases le_total x.supp.ncard y.supp.ncard with hl | hl
    · exact ⟨x, y, hxy, h, hl⟩
    · exact ⟨y, x, hxy.symm, by rw [h, Finset.pair_comm], hl⟩
  have h10 : A1 ≠ A0 := (Finset.mem_erase.1 (hset ▸ Finset.mem_insert_self A1 {A2})).1
  have h20 : A2 ≠ A0 := (Finset.mem_erase.1 (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self A2))).1
  have hall : ∀ C, C = A0 ∨ C = A1 ∨ C = A2 := by
    intro C
    by_cases h : C = A0
    · exact Or.inl h
    · have : C ∈ (Finset.univ : Finset (D1.Arm M b)).erase A0 := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
      rw [hset] at this
      simpa [h] using this
  have hsize : ∀ C : D1.Arm M b, 1 ≤ C.supp.ncard := by
    intro C
    exact Nat.one_le_iff_ne_zero.2 (Set.ncard_ne_zero_of_mem C.nonempty_supp.some_mem)
  let A : Fin 3 → D1.Arm M b := ![A0, A1, A2]
  have hAinj : Function.Injective A := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [A] at h ⊢
    · exact h10 h.symm
    · exact h20 h.symm
    · exact h10 h
    · exact h12 h
    · exact h20 h
    · exact h12 h.symm
  have hAsurj : ∀ C, ∃ k, A k = C := by
    intro C
    rcases hall C with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hp : ∀ k, ∃ y : ℕ → B, HXD9G.IsPath M b (A k) (A k).supp.ncard y := fun k =>
    HXD9G.path_exists hconn hbr (A k) (hsize _) _ (hsize _) le_rfl
  choose p hp using hp
  have harm : ∀ {C C' : D1.Arm M b} {w : B}, D1Aux.InArm C w → D1Aux.InArm C' w → C = C' := by
    rintro C C' w ⟨hw, hmk⟩ ⟨hw', hmk'⟩
    exact hmk.symm.trans hmk'
  have hcross : ∀ k k' s t, 1 ≤ s → s ≤ (A k).supp.ncard → 1 ≤ t → t ≤ (A k').supp.ncard → p k s = p k' t → k = k' := by
    intro k k' s t hs hs' ht ht' h
    exact hAinj (harm ((hp k).inA s hs hs') (h ▸ (hp k').inA t ht ht'))
  have far : ∀ k s t, s < t → t ≤ (A k).supp.ncard → (coxeterGraph M).Adj (p k s) (p k t) → s + 1 = t := by
    intro k s t hst ht h
    by_contra hne
    have a2 := (hp k).adj s (by omega)
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have e1 := (hp k).inA 1 le_rfl (by omega)
      have e2 := (hp k).inA t (by omega) ht
      obtain ⟨m1, e1⟩ := e1
      obtain ⟨m2, e2⟩ := e2
      rw [(hp k).y0] at h a2
      have := HXDGRMAux.uniqueAttachment (G := coxeterGraph M) htree.isAcyclic b (A k) ⟨⟨_, m1⟩, e1⟩ ⟨⟨_, m2⟩, e2⟩ a2 h
      have h3 : p k 1 = p k t := congrArg (fun v : (A k).supp => v.val.val) this
      have := (hp k).inj _ _ (by omega) ht h3
      omega
    · have a1 : (coxeterGraph M).Adj (p k s) (p k (s - 1)) := by
        have := (hp k).adj (s - 1) (by omega)
        rw [show s - 1 + 1 = s by omega] at this
        exact this.symm
      have := HXD9G.three_nbrs hbr a1 a2 h
        (fun e => by have := (hp k).inj _ _ (by omega) (by omega) e; omega)
        (fun e => by have := (hp k).inj _ _ (by omega) (by omega) e; omega)
        (fun e => by have := (hp k).inj _ _ (by omega) (by omega) e; omega)
      exact ((hp k).inA s hs (by omega)).ne this
  refine ⟨fun k => (A k).supp.ncard, p, hA0, hsize _, ?_, hle, fun k => (hp k).y0, ?_, fun k => (hp k).inj, hcross, ?_, ?_, ?_⟩
  · change A1.supp.ncard ≤ 2
    by_contra h
    push Not at h
    have h' : 3 ≤ A1.supp.ncard := h
    exact h12 (hthree b hb A1 A2 h' (h'.trans hle))
  · intro v hv
    obtain ⟨k, hk⟩ := hAsurj ((D1Aux.Hb M b).connectedComponentMk ⟨v, hv⟩)
    have hv' : D1Aux.InArm (A k) v := ⟨hv, hk.symm⟩
    let S : Set B := {x | D1Aux.InArm (A k) x}
    have hS : S.ncard = (A k).supp.ncard := by
      have : S = Subtype.val '' (A k).supp := by
        ext x
        constructor
        · rintro ⟨hx, hmk⟩; exact ⟨⟨x, hx⟩, hmk, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
      rw [this, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hsub : p k '' Set.Icc 1 (A k).supp.ncard ⊆ S := by
      rintro _ ⟨t, ht, rfl⟩; exact (hp k).inA t ht.1 ht.2
    have hcard : (p k '' Set.Icc 1 (A k).supp.ncard).ncard = (A k).supp.ncard := by
      have hio : Set.InjOn (p k) (Set.Icc 1 (A k).supp.ncard) := fun s hs t ht h => (hp k).inj s t hs.2 ht.2 h
      rw [hio.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset]
      simp
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, hS]) (Set.toFinite _)
    have : v ∈ p k '' Set.Icc 1 (A k).supp.ncard := heq ▸ hv'
    obtain ⟨t, ht, rfl⟩ := this
    exact ⟨k, t, ht.1, ht.2, rfl⟩
  · intro k s t hs ht
    change s ≤ (A k).supp.ncard at hs
    change t ≤ (A k).supp.ncard at ht
    constructor
    · intro h
      rcases lt_trichotomy s t with hst | hst | hst
      · exact Or.inl (far k s t hst ht h)
      · exact absurd (by rw [hst]) h.ne
      · exact Or.inr (far k t s hst hs h.symm)
    · rintro (h | h)
      · rw [← h]; exact (hp k).adj s (by omega)
      · rw [← h]; exact ((hp k).adj t (by omega)).symm
  · intro k k' s t hk hs hs' ht ht' h
    have h1 := (hp k).inA s hs hs'
    have h2 := (hp k').inA t ht ht'
    exact hk (hAinj (harm (D1Aux.inArm_of_adj h1 h h2.ne) h2))
  · exact HXD9G.card_arms A0 A1 A2 h10.symm h20.symm h12 hall

open F26 in
/-- A finite irreducible diagram with a branch node is of type `D_n`, `E_6`, `E_7` or `E_8`. -/
theorem branch_type {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : F26.IsIrreducible M) (b : B) (hb : D1.IsBranch M b) :
    (4 ≤ Fintype.card B ∧ ∃ e : B ≃ Fin (Fintype.card B), ∀ i j, M i j = dLabel (e i) (e j)) ∨
      ∃ n, 6 ≤ n ∧ n ≤ 8 ∧ ∃ e : B ≃ Fin n, ∀ i j, M i j = eLabel (e i) (e j) := by
  classical
  obtain ⟨⟨-, -, -, hlab⟩, -, -⟩ := D1.unitProof_D1 B W M cs hirr
  have hlab := hlab b hb
  obtain ⟨len, p, l0, l1, l1', l12, h0, hcov, hinj, hcross, hadj, hnadj, hcard⟩ := arms cs hirr b hb
  have hM : ∀ i j, M i j = if i = j then 1 else if (coxeterGraph M).Adj i j then 3 else 2 := by
    intro i j
    split_ifs with h1 h2
    · rw [h1, M.diagonal]
    · exact hlab i j h2
    · by_contra h3
      exact h2 ((D1Aux.adj_iff M i j).2 ⟨h1, h3⟩)
  have adjP : ∀ k k' s t, s ≤ len k → t ≤ len k' → ((coxeterGraph M).Adj (p k s) (p k' t) ↔
      if k = k' then (s + 1 = t ∨ t + 1 = s) else (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) := by
    intro k k' s t hs ht
    split_ifs with h
    · subst h; exact hadj k s t hs ht
    · rcases Nat.eq_zero_or_pos s with rfl | hs'
      · rw [h0 k, ← h0 k', hadj k' 0 t (Nat.zero_le _) ht]; omega
      · rcases Nat.eq_zero_or_pos t with rfl | ht'
        · rw [h0 k', ← h0 k, hadj k s 0 hs (Nat.zero_le _)]; omega
        · constructor
          · intro h2; exact absurd h2 (hnadj k k' s t h hs' hs ht' ht)
          · intro h2; omega
  -- a numbering by arm and distance gives the labels
  have build : ∀ (n : ℕ) (L : Fin n → Fin n → ℕ) (k : Fin n → Fin 3) (t : Fin n → ℕ), n = Fintype.card B →
      (∀ i, t i ≤ len (k i)) → (∃ i, t i = 0) → (∀ k' t', 1 ≤ t' → t' ≤ len k' → ∃ i, k i = k' ∧ t i = t') →
      (∀ i j, i ≠ j → L i j = if (if k i = k j then (t i + 1 = t j ∨ t j + 1 = t i) else
        (t i = 0 ∧ t j = 1) ∨ (t i = 1 ∧ t j = 0)) then 3 else 2) → (∀ i, L i i = 1) →
      ∃ e : B ≃ Fin n, ∀ i j, M i j = L (e i) (e j) := by
    intro n L k t hn ht hz hc hL hLd
    let f : Fin n → B := fun i => p (k i) (t i)
    have hs : Function.Surjective f := by
      intro v
      by_cases hv : v = b
      · obtain ⟨i, hi⟩ := hz
        exact ⟨i, by simp only [f, hi, h0, hv]⟩
      · obtain ⟨k', t', h1, h2, rfl⟩ := hcov v hv
        obtain ⟨i, hi, hi'⟩ := hc k' t' h1 h2
        exact ⟨i, by simp only [f, hi, hi']⟩
    have hf : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).2 ⟨hs, by rw [Fintype.card_fin, hn]⟩
    let e := Equiv.ofBijective f hf
    refine ⟨e.symm, fun i j => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hM]
    by_cases hij : i = j
    · subst hij; simp [hLd]
    · rw [ite_eq_right (fun h => hij (e.injective h)), hL i j hij]
      have := adjP (k i) (k j) (t i) (t j) (ht i) (ht j)
      change (if (coxeterGraph M).Adj (p (k i) (t i)) (p (k j) (t j)) then 3 else 2) = _
      simp only [this]
  have hk3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases (show len 1 = 1 ∨ len 1 = 2 by omega) with h1 | h1
  · left
    have hn : Fintype.card B = len 2 + 3 := by omega
    refine ⟨by omega, ?_⟩
    rw [hn]
    refine build (len 2 + 3) dLabel (fun i => if i.val ≤ len 2 then 2 else if i.val = len 2 + 1 then 0 else 1)
      (fun i => if i.val ≤ len 2 then len 2 - i.val else 1) hn.symm ?_ ⟨⟨len 2, by omega⟩, by simp⟩ ?_ ?_ ?_
    · intro i
      split_ifs <;> omega
    · intro k' t' ht1 ht2
      rcases hk3 k' with rfl | rfl | rfl
      · exact ⟨⟨len 2 + 1, by omega⟩, by simp, by simp; omega⟩
      · exact ⟨⟨len 2 + 2, by omega⟩, by simp, by simp; omega⟩
      · exact ⟨⟨len 2 - t', by omega⟩, by simp, by simp; omega⟩
    · intro i j hij
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hi := i.isLt
      have hj := j.isLt
      unfold dLabel
      rw [ite_eq_right hij]
      congr 1
      rw [eq_iff_iff]
      by_cases a1 : i.val ≤ len 2 <;> by_cases a2 : i.val = len 2 + 1 <;> by_cases a3 : j.val ≤ len 2 <;>
        by_cases a4 : j.val = len 2 + 1 <;> simp [a1, a2, a3, a4] <;> omega
    · intro i; simp [dLabel]
  · right
    have hn : Fintype.card B = len 2 + 4 := by omega
    have h5 : len 2 ≤ 4 := by
      by_contra hcon
      push Not at hcon
      have htt : ∀ i, tt i ≤ len (kk i) := by
        intro i; fin_cases i <;> simp [tt, kk] <;> omega
      let v : Fin 9 → B := fun i => p (kk i) (tt i)
      have hv : Function.Injective v := by
        intro i j hij
        have h : (tt i = 0 ∧ tt j = 0) ∨ (kk i = kk j ∧ tt i = tt j) := by
          change p (kk i) (tt i) = p (kk j) (tt j) at hij
          rcases Nat.eq_zero_or_pos (tt i) with hi | hi
          · rw [hi, h0 (kk i), ← h0 (kk j)] at hij
            exact Or.inl ⟨hi, (hinj _ _ _ (Nat.zero_le _) (htt j) hij).symm⟩
          · rcases Nat.eq_zero_or_pos (tt j) with hj | hj
            · rw [hj, h0 (kk j), ← h0 (kk i)] at hij
              exact Or.inl ⟨hinj _ _ _ (htt i) (Nat.zero_le _) hij, hj⟩
            · have hk := hcross _ _ _ _ hi (htt i) hj (htt j) hij
              have h3 := htt j
              rw [← hk] at hij h3
              exact Or.inr ⟨hk, hinj _ _ _ (htt i) h3 hij⟩
        exact e3 i j h
      have hpos := D1Aux.test_E cs v hv (fun k => (ww k : ℝ)) (fun k => by exact_mod_cast e4 k) ⟨0, by simp [ww]⟩
        (fun k l => EE k l = true) (fun _ _ => 1)
        (fun k h => lt_irrefl _ (e1 _ _ h)) (fun k l h h' => lt_asymm (e1 _ _ h) (e1 _ _ h')) (by
          intro k l h
          have h3 := hlab _ _ ((adjP _ _ _ _ (htt k) (htt l)).2 (by
            rcases e2 k l h with ⟨e, h'⟩ | ⟨e, h'⟩
            · rw [ite_eq_left e]; exact h'
            · rw [ite_eq_right e]; exact h'))
          change (1 : ℝ) ≤ 2 * Real.cos (Real.pi / ((M (p (kk k) (tt k)) (p (kk l) (tt l)) : ℕ) : ℝ))
          rw [h3]
          push_cast
          rw [Real.cos_pi_div_three]
          norm_num)
      have hz' : ∑ k, (ww k : ℝ) ^ 2 - ∑ k, ∑ l, (if EE k l = true then (1 : ℝ) else 0) * (ww k : ℝ) * (ww l : ℝ) = 0 := by
        exact_mod_cast e5
      exact absurd hpos (by rw [hz']; exact lt_irrefl _)
    refine ⟨len 2 + 4, by omega, by omega, ?_⟩
    refine build (len 2 + 4) eLabel (fun i => if 3 ≤ i.val then 2 else if i.val = 1 then 0 else 1)
      (fun i => if 3 ≤ i.val then i.val - 3 else if i.val = 0 then 2 else 1) hn.symm ?_ ⟨⟨3, by omega⟩, by simp⟩ ?_ ?_ ?_
    · intro i
      split_ifs <;> omega
    · intro k' t' ht1 ht2
      rcases hk3 k' with rfl | rfl | rfl
      · exact ⟨⟨1, by omega⟩, by simp, by simp; omega⟩
      · rcases (show t' = 1 ∨ t' = 2 by omega) with rfl | rfl
        · exact ⟨⟨2, by omega⟩, by simp, by simp⟩
        · exact ⟨⟨0, by omega⟩, by simp, by simp⟩
      · exact ⟨⟨t' + 3, by omega⟩, by simp, by simp⟩
    · intro i j hij
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hi := i.isLt
      have hj := j.isLt
      unfold eLabel
      rw [ite_eq_right hij]
      congr 1
      rw [eq_iff_iff]
      by_cases a1 : 3 ≤ i.val <;> by_cases a2 : i.val = 1 <;> by_cases a3 : 3 ≤ j.val <;>
        by_cases a4 : j.val = 1 <;> by_cases a5 : i.val = 0 <;> by_cases a6 : j.val = 0 <;> simp [a1, a2, a3, a4, a5, a6] <;> omega
    · intro i; simp [eLabel]

end Tripod

end HXP4EGA

/-! Determinants of `1 - S` for signed permutations `S`; symmetries of the diagram `D_r`. -/

namespace HXP4EGB

open Finset Polynomial LCDNE HXDNEAux PaperIV

open private charpoly_cycles from Library.Steps.P4p34

variable {n : ℕ}

theorem prod_eps (v : SPerm n) : ∏ O ∈ cycles v, ∏ j ∈ O, v.ε j = ∏ j, v.ε j := by
  classical
  unfold LCDNE.cycles
  refine Finset.prod_image' (g := fun i => univ.filter (fun j => v.σ.SameCycle i j)) (f := fun O : Finset (Fin n) => ∏ j ∈ O, v.ε j) v.ε ?_
  intro i _
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩
  · intro h
    have : j ∈ univ.filter (fun k => v.σ.SameCycle j k) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
    rw [h] at this
    simpa using this

theorem det_one_sub (v : SPerm n) : (1 - P4P34.matV v).det = ∏ O ∈ cycles v, (1 - ∏ j ∈ O, v.ε j) := by
  have h := congrArg (Polynomial.eval 1) (charpoly_cycles v)
  rw [Matrix.eval_charpoly, Polynomial.eval_prod, map_one] at h
  simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_C] using h

theorem eps_prod (v : SPerm n) (O : Finset (Fin n)) : ∏ j ∈ O, v.ε j = 1 ∨ ∏ j ∈ O, v.ε j = -1 := by
  classical
  induction O using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases v.hε a with h | h <;> rcases ih with h' | h' <;> simp [h, h']

/-- A signed permutation without the eigenvalue 1: `det (1 - S) = 2^m`, `m` the number of cycles, and the product of the signs is
`(-1)^m`. -/
theorem det_signed (v : SPerm n) (h : (1 - P4P34.matV v).det ≠ 0) :
    ∃ m : ℕ, (1 - P4P34.matV v).det = 2 ^ m ∧ ∏ j, v.ε j = (-1) ^ m := by
  rw [det_one_sub] at h ⊢
  have hO : ∀ O ∈ cycles v, ∏ j ∈ O, v.ε j = -1 := by
    intro O hO
    rcases eps_prod v O with h1 | h1
    · exact absurd (Finset.prod_eq_zero hO (by rw [h1, sub_self])) h
    · exact h1
  refine ⟨(cycles v).card, ?_, ?_⟩
  · rw [Finset.prod_congr rfl (fun O h' => by rw [hO O h']), Finset.prod_const]; norm_num
  · rw [← prod_eps, Finset.prod_congr rfl hO, Finset.prod_const]

/-- A permutation: if `charpoly P = (X - 1) q` and `q(1) ≠ 0`, then `q(1) = n`. -/
theorem eval_perm (v : SPerm n) (hv : ∀ i, v.ε i = 1) (q : ℤ[X]) (hq : (P4P34.matV v).charpoly = (X - C 1) * q) (h : q.eval 1 ≠ 0) :
    q.eval 1 = n := by
  classical
  have h1 := charpoly_cycles v
  have hprod : ∀ O ∈ cycles v, ∏ j ∈ O, v.ε j = 1 := fun O _ => Finset.prod_eq_one fun j _ => hv j
  have h2 : (P4P34.matV v).charpoly = ∏ O ∈ cycles v, ((X - C 1) * ∑ i ∈ range O.card, (X : ℤ[X]) ^ i) := by
    rw [h1]
    refine Finset.prod_congr rfl fun O hO => ?_
    rw [hprod O hO, mul_comm, C_1, geom_sum_mul]
  rw [h2, Finset.prod_mul_distrib, Finset.prod_const] at hq
  have hne : (X - C 1 : ℤ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hcard : (cycles v).card = 1 := by
    rcases Nat.lt_trichotomy (cycles v).card 1 with hc | hc | hc
    · have h0 : (cycles v).card = 0 := by omega
      have h3 := congrArg (Polynomial.eval 1) hq
      rw [h0, Finset.card_eq_zero.1 h0] at h3
      simp at h3
    · exact hc
    · obtain ⟨k, hk⟩ : ∃ k, (cycles v).card = k + 2 := ⟨(cycles v).card - 2, by omega⟩
      rw [hk, pow_succ', mul_assoc] at hq
      have h3 := mul_left_cancel₀ hne hq
      have h4 := congrArg (Polynomial.eval 1) h3
      rw [pow_succ', Polynomial.eval_mul, Polynomial.eval_mul] at h4
      simp at h4
      exact absurd h4.symm h
  obtain ⟨O, hO⟩ := Finset.card_eq_one.1 hcard
  rw [hcard, hO, pow_one, Finset.prod_singleton] at hq
  have h3 := mul_left_cancel₀ hne hq
  rw [← h3, Polynomial.eval_finsetSum]
  have hOn : O.card = n := by
    have hu : O = univ := by
      ext i
      have := orbit_mem_cycles v i
      rw [hO, Finset.mem_singleton] at this
      have h5 := mem_orbit_self v i
      rw [this] at h5
      simp [h5]
    rw [hu, Finset.card_univ, Fintype.card_fin]
  simp [hOn]

/-! Adjacency in `D_r`. -/

theorem dLabel_iff {r : ℕ} (i j : Fin r) : dLabel i j = 3 ↔
    (i.val + 1 = j.val ∧ j.val + 1 < r) ∨ (j.val + 1 = i.val ∧ i.val + 1 < r) ∨ (i.val + 3 = r ∧ j.val + 1 = r) ∨
      (j.val + 3 = r ∧ i.val + 1 = r) := by
  have hi := i.isLt
  have hj := j.isLt
  unfold dLabel
  by_cases h : i = j
  · subst h; simp; omega
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    rw [ite_eq_right h]
    split_ifs with h2
    · simp only [true_iff]; omega
    · exact ⟨fun h => absurd h (by norm_num), fun h => absurd h (by omega)⟩

theorem dLabel_eq {r : ℕ} (i j : Fin r) : dLabel i j = if i = j then 1 else if dLabel i j = 3 then 3 else 2 := by
  unfold dLabel
  split_ifs <;> simp_all

/-- The exchange of the two end nodes of the fork of `D_r`. -/
def fork {r : ℕ} (hr : 4 ≤ r) : Equiv.Perm (Fin r) := Equiv.swap ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩

theorem fork_four : ∀ π : Equiv.Perm (Fin 4), (∀ i j, dLabel (π i) (π j) = dLabel i j) → (∀ i, π (π i) = i) →
    ∃ τ : Equiv.Perm (Fin 4), (∀ i j, dLabel (τ i) (τ j) = dLabel i j) ∧
      ((∀ i, π i = i) ∨ ∀ i, τ (π i) = Equiv.swap (2 : Fin 4) 3 (τ i)) := by decide +kernel

/-- A symmetry of `D_r` of order at most 2 is, after a renumbering, the identity or the exchange of the two end nodes of the fork. -/
theorem symm_d {r : ℕ} (hr : 4 ≤ r) (π : Equiv.Perm (Fin r)) (hπ : ∀ i j, dLabel (π i) (π j) = dLabel i j) (h2 : ∀ i, π (π i) = i) :
    ∃ τ : Equiv.Perm (Fin r), (∀ i j, dLabel (τ i) (τ j) = dLabel i j) ∧
      ((∀ i, π i = i) ∨ ∀ i, τ (π i) = fork hr (τ i)) := by
  rcases Nat.eq_or_lt_of_le hr with rfl | h5
  · exact fork_four π hπ h2
  · refine ⟨1, fun _ _ => rfl, ?_⟩
    have adj : ∀ i j : Fin r, dLabel i j = 3 ↔ dLabel (π i) (π j) = 3 := fun i j => by rw [hπ]
    have hne : ∀ i j : Fin r, i.val ≠ j.val → (π i).val ≠ (π j).val := fun i j h h' => h (congrArg Fin.val (π.injective (Fin.ext h')))
    let nd : ∀ k, k < r → Fin r := fun k hk => ⟨k, hk⟩
    -- the branch node is fixed
    have b1 := (adj (nd (r - 3) (by omega)) (nd (r - 4) (by omega))).1 ((dLabel_iff _ _).2 (by simp [nd]; omega))
    have b2 := (adj (nd (r - 3) (by omega)) (nd (r - 2) (by omega))).1 ((dLabel_iff _ _).2 (by simp [nd]; omega))
    have b3 := (adj (nd (r - 3) (by omega)) (nd (r - 1) (by omega))).1 ((dLabel_iff _ _).2 (by simp [nd]; omega))
    have n1 := hne (nd (r - 4) (by omega)) (nd (r - 2) (by omega)) (by simp [nd]; omega)
    have n2 := hne (nd (r - 4) (by omega)) (nd (r - 1) (by omega)) (by simp [nd]; omega)
    have n3 := hne (nd (r - 2) (by omega)) (nd (r - 1) (by omega)) (by simp [nd]; omega)
    rw [dLabel_iff] at b1 b2 b3
    have hb : (π (nd (r - 3) (by omega))).val = r - 3 := by omega
    have c1 := (adj (nd (r - 4) (by omega)) (nd (r - 5) (by omega))).1 ((dLabel_iff _ _).2 (by simp [nd]; omega))
    have n4 := hne (nd (r - 5) (by omega)) (nd (r - 3) (by omega)) (by simp [nd]; omega)
    rw [dLabel_iff] at c1
    have hb4 : (π (nd (r - 4) (by omega))).val = r - 4 := by omega
    have down : ∀ k (hk : k + 4 ≤ r), (π (nd (r - 4 - k) (by omega))).val = r - 4 - k ∧
        (π (nd (r - 3 - k) (by omega))).val = r - 3 - k := by
      intro k
      induction k with
      | zero => intro _; exact ⟨hb4, hb⟩
      | succ k ih =>
        intro hk
        obtain ⟨i1, i2⟩ := ih (by omega)
        have d1 := (adj (nd (r - 4 - k) (by omega)) (nd (r - 4 - (k + 1)) (by omega))).1 ((dLabel_iff _ _).2 (by simp [nd]; omega))
        have d2 := hne (nd (r - 4 - (k + 1)) (by omega)) (nd (r - 3 - k) (by omega)) (by simp [nd]; omega)
        rw [dLabel_iff] at d1
        have e : nd (r - 3 - (k + 1)) (by omega) = nd (r - 4 - k) (by omega) := Fin.ext (by simp [nd]; omega)
        rw [e]
        constructor
        · omega
        · rw [i1]; omega
    have low : ∀ i : Fin r, i.val + 3 ≤ r → π i = i := by
      intro i hi
      by_cases h : i.val = r - 3
      · have : i = nd (r - 3) (by omega) := Fin.ext h
        exact Fin.ext (by rw [this, hb])
      · have h3 := (down (r - 4 - i.val) (by omega)).1
        have : i = nd (r - 4 - (r - 4 - i.val)) (by omega) := Fin.ext (by simp [nd]; omega)
        rw [← this] at h3
        exact Fin.ext (by rw [h3]; omega)
    have hval : ∀ i : Fin r, i = nd (r - 2) (by omega) ∨ i = nd (r - 1) (by omega) ∨ i.val + 3 ≤ r := by
      intro i
      have := i.isLt
      rcases (show i.val = r - 2 ∨ i.val = r - 1 ∨ i.val + 3 ≤ r by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    by_cases hf : (π (nd (r - 2) (by omega))).val = r - 2
    · left
      intro i
      rcases hval i with rfl | rfl | h
      · exact Fin.ext hf
      · exact Fin.ext (by simp only [nd] at *; omega)
      · exact low i h
    · right
      intro i
      simp only [Equiv.Perm.one_apply]
      unfold fork
      rcases hval i with rfl | rfl | h
      · rw [Equiv.swap_apply_left]; exact Fin.ext (by simp only [nd] at *; omega)
      · rw [Equiv.swap_apply_right]; exact Fin.ext (by simp only [nd] at *; omega)
      · rw [low i h, Equiv.swap_apply_of_ne_of_ne] <;> intro e <;> have := congrArg Fin.val e <;> simp at this <;> omega

end HXP4EGB

/-! Determinants of principal blocks of a matrix. -/

namespace HXP4EGC

open Classical Matrix

variable {B : Type} [Fintype B] {R : Type} [CommRing R]

/-- The determinant of the principal block of `A` on the set `K`. -/
noncomputable def dt (A : Matrix B B R) (K : Set B) : R := (A.submatrix (Subtype.val : K → B) Subtype.val).det

theorem dt_eq (A : Matrix B B R) (K : Set B) [i1 : Fintype K] [i2 : DecidableEq K] :
    dt A K = (A.submatrix (Subtype.val : K → B) Subtype.val).det := by
  unfold dt
  congr! 1

theorem dt_empty (A : Matrix B B R) : dt A ∅ = 1 := by
  rw [dt_eq]
  exact Matrix.det_isEmpty

theorem dt_union (A : Matrix B B R) {K L : Set B} (hd : Disjoint K L) (h : ∀ i ∈ K, ∀ j ∈ L, A i j = 0) :
    dt A (K ∪ L) = dt A K * dt A L := by
  let e : K ⊕ L ≃ ↥(K ∪ L) := (Equiv.Set.union hd).symm
  rw [dt_eq A (K ∪ L), dt_eq A K, dt_eq A L, ← Matrix.det_submatrix_equiv_self e]
  have : (A.submatrix (Subtype.val : ↥(K ∪ L) → B) Subtype.val).submatrix e e =
      Matrix.fromBlocks (A.submatrix (Subtype.val : K → B) Subtype.val) 0
        (A.submatrix (Subtype.val : L → B) (Subtype.val : K → B)) (A.submatrix (Subtype.val : L → B) Subtype.val) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [e, h]
  rw [this, Matrix.det_fromBlocks_zero₁₂]

theorem dt_map {S : Type} [CommRing S] (f : R →+* S) (A : Matrix B B R) (K : Set B) : dt (A.map f) K = f (dt A K) := by
  unfold dt
  rw [RingHom.map_det]
  rfl

theorem dt_mul (A A' : Matrix B B R) {K : Set B} (h : ∀ j ∈ K, ∀ i, i ∉ K → A' i j = 0) :
    dt (A * A') K = dt A K * dt A' K := by
  unfold dt
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ K) (fun k => A i.val k * A' k j.val)]
  have h0 : ∑ k : {k // k ∉ K}, A i.val k.val * A' k.val j.val = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [h j.val j.2 k.val k.2, mul_zero]
  rw [h0, add_zero]

theorem dt_biUnion (A : Matrix B B R) (S : Finset (Set B)) (hd : ∀ C ∈ S, ∀ D ∈ S, C ≠ D → Disjoint C D)
    (h : ∀ C ∈ S, ∀ j ∈ C, ∀ i, i ∉ C → A i j = 0) : dt A (⋃ C ∈ S, C) = ∏ C ∈ S, dt A C := by
  induction S using Finset.induction_on with
  | empty => simp [dt_empty]
  | insert C S hC ih =>
    rw [Finset.prod_insert hC, Finset.set_biUnion_insert, dt_union, ih]
    · exact fun D hD D' hD' => hd D (Finset.mem_insert_of_mem hD) D' (Finset.mem_insert_of_mem hD')
    · exact fun D hD => h D (Finset.mem_insert_of_mem hD)
    · rw [Set.disjoint_iUnion₂_right]
      exact fun D hD => hd C (Finset.mem_insert_self _ _) D (Finset.mem_insert_of_mem hD) (fun e => hC (e ▸ hD))
    · intro i hi j hj
      obtain ⟨D, hD, hj⟩ := Set.mem_iUnion₂.1 hj
      refine h D (Finset.mem_insert_of_mem hD) j hj i fun hi' => ?_
      exact Set.disjoint_left.1 (hd C (Finset.mem_insert_self _ _) D (Finset.mem_insert_of_mem hD) (fun e => hC (e ▸ hD))) hi hi'

theorem dt_congr {A A' : Matrix B B R} {K : Set B} (h : ∀ i ∈ K, ∀ j ∈ K, A i j = A' i j) : dt A K = dt A' K := by
  unfold dt
  congr 1
  ext i j
  exact h i i.2 j j.2

/-- If a sign function anticommutes with `N` on `K`, then `1 - N` and `1 + N` have the same determinant on `K`. -/
theorem dt_sign (N : Matrix B B R) (K : Set B) (s : B → R) (hs : ∀ i, s i * s i = 1) (h : ∀ i ∈ K, ∀ j ∈ K, N i j ≠ 0 → s i = -s j) :
    dt (1 - N) K = dt (1 + N) K := by
  have h1 : dt (Matrix.diagonal s * (1 - N) * Matrix.diagonal s) K = dt (1 + N) K := by
    apply dt_congr
    intro i hi j hj
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.add_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : N i i = 0
      · rw [h0]; simp only [Matrix.one_apply_eq, sub_zero, add_zero, mul_one, hs]
      · have h2 := h i hi i hi h0
        have h3 := hs i
        rw [mul_sub, sub_mul]
        simp only [Matrix.one_apply_eq, mul_one, h3]
        have : s i * N i i * s i = N i i * (s i * s i) := by ring
        rw [this, h3, mul_one]
        have h4 : N i i * (s i * s i) = -(N i i * (s i * s i)) := by
          conv_lhs => rw [show s i * s i = -s i * s i from by rw [← h2]]
          ring
        rw [h3, mul_one] at h4
        rw [sub_eq_add_neg, ← h4]
    · rw [Matrix.one_apply_ne hij]
      by_cases h0 : N i j = 0
      · rw [h0]; simp
      · rw [h i hi j hj h0]
        have : -s j * (0 - N i j) * s j = N i j * (s j * s j) := by ring
        rw [this, hs, mul_one, zero_add]
  have hdiag : ∀ j ∈ K, ∀ i, i ∉ K → Matrix.diagonal s i j = 0 := by
    intro j hj i hi
    exact Matrix.diagonal_apply_ne _ (fun e => hi (e ▸ hj))
  have h2 : dt (Matrix.diagonal s) K * dt (Matrix.diagonal s) K = 1 := by
    rw [← dt_mul _ _ hdiag, Matrix.diagonal_mul_diagonal]
    unfold dt
    rw [show (fun i => s i * s i) = fun _ => (1 : R) from funext hs, Matrix.diagonal_one, Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one]
  rw [← h1, dt_mul _ _ hdiag]
  have h3 : dt (Matrix.diagonal s * (1 - N)) K = dt (Matrix.diagonal s) K * dt (1 - N) K := by
    unfold dt
    rw [← Matrix.det_mul]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_mul]
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp only [Matrix.submatrix_apply]
      rw [Matrix.diagonal_apply_ne _ (fun e => hk (Subtype.ext e.symm)), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  rw [h3]
  calc dt (1 - N) K = (dt (Matrix.diagonal s) K * dt (Matrix.diagonal s) K) * dt (1 - N) K := by rw [h2, one_mul]
    _ = _ := by ring

end HXP4EGC

/-! Isometries without the eigenvalues 1 and -1; determinants from the coordinate models of `A_r` and `D_r`. -/

namespace HXP4EGD

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem even_card (N G : Matrix κ κ ℝ) (hG : G.det ≠ 0) (h : Nᵀ * G * N = G) (h1 : (1 - N).det ≠ 0) (h2 : (1 + N).det ≠ 0) :
    Even (Fintype.card κ) := by
  have key : ∀ N : Matrix κ κ ℝ, Nᵀ * G * N = G → (1 - N).det ≠ 0 → N.det * (-1) ^ Fintype.card κ = 1 := by
    intro N h h1
    have e : Nᵀ * G * (N - 1) = (1 - N)ᵀ * G := by
      rw [Matrix.mul_sub, h, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul]
      simp
    have e2 := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
      show N - 1 = -(1 - N) by abel, Matrix.det_neg] at e2
    have e3 : (N.det * (-1) ^ Fintype.card κ) * (G.det * (1 - N).det) = 1 * (G.det * (1 - N).det) := by linarith
    exact mul_right_cancel₀ (mul_ne_zero hG h1) e3
  have k1 := key N h h1
  have k2 := key (-N) (by simpa using h) (by simpa using h2)
  rw [Matrix.det_neg] at k2
  rcases Nat.even_or_odd (Fintype.card κ) with he | ho
  · exact he
  · rw [ho.neg_one_pow] at k1 k2
    linarith

theorem det_pos (N G : Matrix κ κ ℝ) (hG : ∀ y : κ → ℝ, y ≠ 0 → 0 < y ⬝ᵥ G *ᵥ y) (h : Nᵀ * G * N = G) (h1 : (1 - N).det ≠ 0) :
    0 < (1 - N).det := by
  let f : ℝ → ℝ := fun t => (1 - t • N).det
  have hf : Continuous f := by
    apply Continuous.matrix_det
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht h0
    by_cases ht1 : t = 1
    · subst ht1; exact h1 (by simpa [f] using h0)
    · obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hy0
      have e1 : (N *ᵥ y) ⬝ᵥ G *ᵥ (N *ᵥ y) = y ⬝ᵥ G *ᵥ y := by
        conv_rhs => rw [← h]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y, Matrix.vecMul_transpose]
      have e2 : y ⬝ᵥ G *ᵥ y = t ^ 2 * (y ⬝ᵥ G *ᵥ y) := by
        conv_lhs => rw [hy0]
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, e1]
        simp only [smul_eq_mul]; ring
      have hp := hG y hy
      have h3 : t < 1 := lt_of_le_of_ne ht.2 ht1
      have h4 : t ^ 2 < 1 := by nlinarith [ht.1]
      nlinarith
  by_contra hcon
  push Not at hcon
  have h0 : f 0 = 1 := by simp [f]
  have h1' : f 1 ≤ 0 := by simpa [f] using hcon
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf.continuousOn ⟨h1', by rw [h0]; norm_num⟩
  exact hne t ht hz

/-- An invertible coordinate change: `det (1 - N) = det (1 - S)`. -/
theorem det_model {m : ℕ} (e : κ ≃ Fin m) (N : Matrix κ κ ℝ) (Φ : Matrix (Fin m) κ ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (hΦ : ∀ y, Φ *ᵥ y = 0 → y = 0) (h : Φ * N = S * Φ) (t : ℝ) : (t • 1 - N).det = (t • 1 - S).det := by
  let Ψ : Matrix (Fin m) (Fin m) ℝ := Φ.submatrix id e.symm
  let N' : Matrix (Fin m) (Fin m) ℝ := N.submatrix e.symm e.symm
  have hdet : Ψ.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have : Φ *ᵥ (y ∘ e) = 0 := by
      rw [← hy0]
      ext i
      simp only [Matrix.mulVec, dotProduct, Ψ, Matrix.submatrix_apply, id, Function.comp_apply]
      exact Fintype.sum_equiv e _ _ (by simp)
    have h2 := hΦ _ this
    apply hy
    funext i
    have := congrFun h2 (e.symm i)
    simpa using this
  have hN : (t • 1 - N).det = (t • 1 - N').det := by
    rw [← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext i j
    simp [N', Matrix.one_apply]
  have h3 : Ψ * (t • 1 - N') = (t • 1 - S) * Ψ := by
    have h4 : Ψ * N' = S * Ψ := by
      have h5 := congrArg (fun A : Matrix (Fin m) κ ℝ => A.submatrix id e.symm) h
      simp only [Ψ, N']
      rw [← Matrix.submatrix_mul_equiv Φ N id e.symm e.symm] at h5
      rw [show (S * Φ).submatrix id e.symm = S * Φ.submatrix id e.symm from rfl] at h5
      exact h5
    rw [Matrix.mul_sub, Matrix.sub_mul, h4]
    simp
  have h6 := congrArg Matrix.det h3
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at h6
  rw [hN]
  exact mul_right_cancel₀ hdet h6

/-- The model of `A_r`: `N` acts as a permutation of `r + 1` letters on the vectors of sum zero. -/
theorem det_modelA {r : ℕ} (e : κ ≃ Fin r) (N : Matrix κ κ ℝ) (Φ : Matrix (Fin (r + 1)) κ ℝ) (v : LCDNE.SPerm (r + 1))
    (hv : ∀ i, v.ε i = 1) (hs : ∀ j, ∑ i, Φ i j = 0) (hΦ : ∀ y, Φ *ᵥ y = 0 → y = 0)
    (h : Φ * N = (P4P34.matV v).map (Int.cast : ℤ → ℝ) * Φ) (h1 : (1 - N).det ≠ 0) : (1 - N).det = (r : ℝ) + 1 := by
  let S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := (P4P34.matV v).map (Int.cast : ℤ → ℝ)
  let J : Matrix (Fin (r + 1)) Unit ℝ := Matrix.of fun _ _ => 1
  let Φ' : Matrix (Fin (r + 1)) (κ ⊕ Unit) ℝ := Matrix.fromCols Φ J
  let N' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ := Matrix.fromBlocks N 0 0 1
  let e' : κ ⊕ Unit ≃ Fin (r + 1) := (Equiv.sumCongr e (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  have hone : S * J = J := by
    ext i j
    simp only [Matrix.mul_apply, S, J, Matrix.of_apply, Matrix.map_apply, P4P34.matV, mul_one]
    rw [Finset.sum_eq_single (v.σ.symm i)]
    · simp [hv]
    · intro k _ hk
      rw [ite_eq_right (fun e => hk (by rw [← e]; simp))]; simp
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have h' : Φ' * N' = S * Φ' := by
    simp only [Φ', N']
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, h, hone]
    simp [S]
  have hinj : ∀ y, Φ' *ᵥ y = 0 → y = 0 := by
    intro y hy
    have h2 : ∀ i, (Φ *ᵥ (y ∘ Sum.inl)) i + y (Sum.inr ()) = 0 := by
      intro i
      have := congrFun hy i
      simp only [Φ', Matrix.fromCols_mulVec, Pi.add_apply, Pi.zero_apply] at this
      simpa [Matrix.mulVec, dotProduct, J] using this
    have h3 : ∑ i, (Φ *ᵥ (y ∘ Sum.inl)) i = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, hs, zero_mul]
    have h4 : y (Sum.inr ()) = 0 := by
      have h5 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i (_ : i ∈ Finset.univ) => h2 i)
      rw [Finset.sum_add_distrib, h3] at h5
      simp at h5
      rcases h5 with h5 | h5
      · exfalso; have : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        linarith
      · exact h5
    have h6 : Φ *ᵥ (y ∘ Sum.inl) = 0 := by
      funext i
      have := h2 i
      rw [h4, add_zero] at this
      exact this
    have h7 := hΦ _ h6
    funext i
    rcases i with i | i
    · exact congrFun h7 i
    · exact h4
  have hchar : ∀ t : ℝ, (t • 1 - S).det = (t - 1) * (t • 1 - N).det := by
    intro t
    rw [← det_model e' N' Φ' S hinj h' t]
    have : (t • 1 - N' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ) = Matrix.fromBlocks (t • 1 - N) 0 0 (t • 1 - 1) := by
      ext (i | i) (j | j) <;> simp [N', Matrix.one_apply]
    rw [this, Matrix.det_fromBlocks_zero₁₂, mul_comm]
    congr 1
    simp
  have hpoly : S.charpoly = (Polynomial.X - Polynomial.C 1) * N.charpoly := by
    apply Polynomial.funext
    intro t
    have a1 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ), A.charpoly.eval t = (t • 1 - A).det := by
      intro ι _ _ A
      rw [Matrix.eval_charpoly]
      congr 2
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Polynomial.eval_mul, a1, a1, hchar]
    simp
  have hSp : S.charpoly = (P4P34.matV v).charpoly.map (Int.castRingHom ℝ) := by
    rw [← Matrix.charpoly_map]; rfl
  have hroot : (P4P34.matV v).charpoly.IsRoot 1 := by
    have h8 : S.charpoly.eval 1 = 0 := by rw [hpoly]; simp
    rw [hSp, Polynomial.eval_one_map] at h8
    have h8' : (((P4P34.matV v).charpoly.eval 1 : ℤ) : ℝ) = 0 := h8
    change (P4P34.matV v).charpoly.eval 1 = 0
    exact_mod_cast h8'
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  have hqN : q.map (Int.castRingHom ℝ) = N.charpoly := by
    have h9 : (Polynomial.X - Polynomial.C (1 : ℝ)) * N.charpoly = (Polynomial.X - Polynomial.C 1) * q.map (Int.castRingHom ℝ) := by
      rw [← hpoly, hSp, hq, Polynomial.map_mul]
      simp
    exact (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) h9).symm
  have hdet : ((q.eval 1 : ℤ) : ℝ) = (1 - N).det := by
    have := congrArg (Polynomial.eval 1) hqN
    rw [Polynomial.eval_one_map, Matrix.eval_charpoly, map_one] at this
    exact this
  have hne : q.eval 1 ≠ 0 := by
    intro h0
    rw [h0] at hdet
    exact h1 (by rw [← hdet]; simp)
  have := HXP4EGB.eval_perm v hv q hq hne
  rw [← hdet, this]
  push_cast
  rfl

end HXP4EGD

/-! The element `v = x⁻¹ w x` on the span of `α_i`, `i ∈ I`, for a presentation `Pc(w²) = x W_I x⁻¹`. -/

namespace HXP4EGE

open PaperIV F16 HXP4EGC Matrix
open scoped Classical

noncomputable section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

abbrev E (I : Set B) : Submodule ℝ (V B) := Finsupp.supported ℝ ℝ I

omit [Fintype B] in
theorem mem_E {I : Set B} {y : V B} : y ∈ E I ↔ ∀ i, i ∉ I → y i = 0 := Finsupp.mem_supported' ℝ y

omit [Fintype B] in
theorem simple_mem_E {I : Set B} {i : B} (hi : i ∈ I) : simpleRoot i ∈ E I := Finsupp.single_mem_supported ℝ 1 hi

omit [Fintype B] in
theorem E_span (I : Set B) : E I = Submodule.span ℝ (simpleRoot '' I) := Finsupp.supported_eq_span_single ℝ I

omit [Finite W] [Fintype B] in
theorem rm (u w : W) (y : V B) : rho cs (u * w) y = rho cs u (rho cs w y) := F16.Glue.geometricRepresentation_mul_apply cs u w y

omit [Finite W] [Fintype B] in
theorem r1 (y : V B) : rho cs 1 y = y := F16.Glue.geometricRepresentation_one_apply cs y

omit [Finite W] [Fintype B] in
theorem rinv (u : W) (y : V B) : rho cs u⁻¹ (rho cs u y) = y := F16.Glue.geometricRepresentation_inv_apply_apply cs u y

omit [Finite W] [Fintype B] in
theorem rinv' (u : W) (y : V B) : rho cs u (rho cs u⁻¹ y) = y := F16.Glue.geometricRepresentation_apply_inv_apply cs u y

omit [Finite W] [Fintype B] in
theorem rform (u : W) (y z : V B) : F16.CoxeterMatrix.geometricForm M (rho cs u y) (rho cs u z) = F16.CoxeterMatrix.geometricForm M y z :=
  F16.Glue.geometricForm_geometricRepresentation cs u y z

/-- The matrix of `u` in the basis of the simple roots. -/
def Nm (u : W) : Matrix B B ℝ := fun i j => (rho cs u (simpleRoot j)) i

omit [Finite W] in
theorem rho_apply (u : W) (y : V B) (i : B) : (rho cs u y) i = ∑ k, Nm cs u i k * y k := by
  have h : y = ∑ k, y k • simpleRoot k := by
    conv_lhs => rw [← Finsupp.univ_sum_single y]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Finsupp.smul_single_one k (y k)).symm
  conv_lhs => rw [h]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

omit [Finite W] in
theorem Nm_mul (u w : W) : Nm cs (u * w) = Nm cs u * Nm cs w := by
  ext i j
  change (rho cs (u * w) (simpleRoot j)) i = _
  rw [rm, rho_apply, Matrix.mul_apply]
  rfl

/-! ### The presentation -/

theorem span_eq {P : Subgroup W} {x : W} {I : Set B} (hP : ParabolicPresentation cs P x I) :
    Submodule.span ℝ (F73.rootsIn cs P) = (E I).map (rho cs x) := by
  have hconj : P = (F16.parabolic cs I).map (MulAut.conj x).toMonoidHom := by
    ext u
    rw [hP u, F73.RootApi.mem_map_conj]
  have hset : F73.rootsIn cs P = rho cs x '' F73.rootsIn cs (F16.parabolic cs I) := by
    ext a
    rw [hconj, F73.RootApi.mem_rootsIn_map_conj]
    constructor
    · intro ha
      exact ⟨rho cs x⁻¹ a, ha, F16.Glue.geometricRepresentation_apply_inv_apply cs x a⟩
    · rintro ⟨b, hb, rfl⟩
      simpa only [rho, F16.Glue.geometricRepresentation_inv_apply_apply] using hb
  have hspan : Submodule.span ℝ (F73.rootsIn cs (F16.parabolic cs I)) = Submodule.span ℝ (F16.simpleRoot '' I) := by
    apply le_antisymm <;> rw [Submodule.span_le]
    · intro a ha
      exact (F73.RootApi.mem_span_simpleRoot_iff I a).mpr ((F73.root_support_iff cs I a ha.1).mpr ha)
    · rintro _ ⟨i, hi, rfl⟩
      apply Submodule.subset_span
      refine ⟨⟨1, i, F16.Glue.geometricRepresentation_one_apply cs _⟩, ?_⟩
      rw [F73.RootApi.rootRefl_simpleRoot]
      exact Subgroup.subset_closure ⟨i, hi, rfl⟩
  rw [hset, ← Submodule.map_span, hspan, E_span]

theorem roots_eq {P : Subgroup W} {x : W} {I : Set B} (hP : ParabolicPresentation cs P x I) :
    F73.rootsIn cs P = rho cs x '' {a | a ∈ roots cs ∧ a ∈ Submodule.span ℝ (simpleRoot '' I)} := by
  have hconj : P = (F16.parabolic cs I).map (MulAut.conj x).toMonoidHom := by
    ext u
    rw [hP u, F73.RootApi.mem_map_conj]
  have h1 : F73.rootsIn cs (F16.parabolic cs I) = {a | a ∈ roots cs ∧ a ∈ Submodule.span ℝ (simpleRoot '' I)} := by
    ext a
    constructor
    · intro ha
      exact ⟨ha.1, (F73.RootApi.mem_span_simpleRoot_iff I a).mpr ((F73.root_support_iff cs I a ha.1).mpr ha)⟩
    · rintro ⟨ha, h⟩
      exact (F73.root_support_iff cs I a ha).mp ((F73.RootApi.mem_span_simpleRoot_iff I a).mp h)
  ext a
  rw [hconj, F73.RootApi.mem_rootsIn_map_conj, ← h1]
  constructor
  · intro ha
    exact ⟨rho cs x⁻¹ a, ha, F16.Glue.geometricRepresentation_apply_inv_apply cs x a⟩
  · rintro ⟨b, hb, rfl⟩
    simpa only [rho, F16.Glue.geometricRepresentation_inv_apply_apply] using hb

/-- The facts on `v = x⁻¹ w x`. -/
structure Good (I : Set B) (v : W) : Prop where
  sq : v * v ∈ F16.parabolic cs I
  stab : ∀ y ∈ E I, rho cs v y ∈ E I
  free : ∀ y ∈ E I, rho cs (v * v) y = y → y = 0
  norm : ∀ i ∈ I, v * cs.simple i * v⁻¹ ∈ F16.parabolic cs I

theorem U_eq {w x : W} {I : Set B} (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) :
    (E I).map (rho cs x) = (F16.CoxeterMatrix.geometricForm M).orthogonal (fixed cs (w ^ 2)) := by
  rw [← span_eq cs hP]
  exact parabolicRootSpan cs w

theorem w_fixed {w : W} {z : V B} (hz : z ∈ fixed cs (w ^ 2)) : rho cs w⁻¹ z ∈ fixed cs (w ^ 2) := by
  rw [mem_fixed_iff] at hz ⊢
  rw [← rm, show w ^ 2 * w⁻¹ = w⁻¹ * w ^ 2 by group, rm, hz]

theorem good_of_pres {w x : W} {I : Set B} (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) :
    Good cs I (x⁻¹ * w * x) := by
  have hU := U_eq cs hP
  have hstab : ∀ y ∈ E I, rho cs (x⁻¹ * w * x) y ∈ E I := by
    intro y hy
    have h1 : rho cs x y ∈ (F16.CoxeterMatrix.geometricForm M).orthogonal (fixed cs (w ^ 2)) := by
      rw [← hU]; exact Submodule.mem_map_of_mem hy
    have h2 : rho cs w (rho cs x y) ∈ (F16.CoxeterMatrix.geometricForm M).orthogonal (fixed cs (w ^ 2)) := by
      intro z hz
      have h3 := h1 _ (w_fixed cs hz)
      change F16.CoxeterMatrix.geometricForm M (rho cs w⁻¹ z) (rho cs x y) = 0 at h3
      change F16.CoxeterMatrix.geometricForm M z (rho cs w (rho cs x y)) = 0
      rw [← rform cs w, rinv'] at h3
      exact h3
    rw [← hU] at h2
    obtain ⟨y', hy', he⟩ := h2
    rw [rm, rm, ← he, rinv]
    exact hy'
  refine ⟨?_, hstab, ?_, ?_⟩
  · have hw : w ^ 2 ∈ parabolicClosure cs (w ^ 2) := by
      rw [parabolicClosure_eq_fixer, F73.RootApi.mem_fixer_iff]
      intro z hz
      exact (mem_fixed_iff cs _ z).1 hz
    have := (hP _).1 hw
    convert this using 1
    rw [pow_two]; group
  · intro y hy h
    have h1 : rho cs x y ∈ fixed cs (w ^ 2) := by
      rw [mem_fixed_iff, ← rm, show w ^ 2 * x = x * (x⁻¹ * w * x * (x⁻¹ * w * x)) by rw [pow_two]; group, rm, h]
    have h2 : rho cs x y ∈ (F16.CoxeterMatrix.geometricForm M).orthogonal (fixed cs (w ^ 2)) := by
      rw [← hU]; exact Submodule.mem_map_of_mem hy
    have h3 := h2 _ h1
    change F16.CoxeterMatrix.geometricForm M (rho cs x y) (rho cs x y) = 0 at h3
    rw [rform] at h3
    by_contra hne
    exact absurd h3 (ne_of_gt (F16.Glue.geometricForm_pos cs y hne))
  · intro i hi
    set v := x⁻¹ * w * x
    have hr : rho cs v (simpleRoot i) ∈ roots cs := ⟨v, i, rfl⟩
    have h1 := (F73.root_support_iff cs I _ hr).1 (mem_E.1 (hstab _ (simple_mem_E hi)))
    have h2 := h1.2
    rw [← F73.RootApi.rootRefl_conj cs (F16.Glue.simpleRoot_mem_roots cs i), F73.RootApi.rootRefl_simpleRoot] at h2
    exact h2

theorem moved_eq {w x : W} {I : Set B} (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) :
    moved cs (w ^ 2) = (E I).map (rho cs x) := by
  rw [U_eq cs hP]
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨u, rfl⟩ z hz
    change F16.CoxeterMatrix.geometricForm M z (rho cs (w ^ 2) u - u) = 0
    have hz' := (mem_fixed_iff cs (w ^ 2) z).mp hz
    have hh := rform cs (w ^ 2) z u
    rw [hz'] at hh
    rw [map_sub, hh, sub_self]
  · rw [LinearMap.BilinForm.finrank_orthogonal (F73.RootApi.geometricForm_nondegenerate cs)]
    have h := LinearMap.finrank_range_add_finrank_ker (rho cs (w ^ 2) - 1)
    change Module.finrank ℝ (moved cs (w ^ 2)) + Module.finrank ℝ (fixed cs (w ^ 2)) = _ at h
    exact Nat.eq_sub_of_add_eq h

theorem movingDet_eq {w x : W} {I : Set B} (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) :
    movingDet cs w = dt (1 - Nm cs (x⁻¹ * w * x)) I := by
  have hg := good_of_pres cs hP
  let e1 : (I →₀ ℝ) ≃ₗ[ℝ] E I := (Finsupp.supportedEquivFinsupp (R := ℝ) (M := ℝ) I).symm
  let e2 : E I ≃ₗ[ℝ] (E I).map (rho cs x) :=
    Submodule.equivMapOfInjective (rho cs x) (F16.Glue.geometricRepresentation_apply_injective cs x) (E I)
  let e3 : (E I).map (rho cs x) ≃ₗ[ℝ] moved cs (w ^ 2) := LinearEquiv.ofEq _ _ (moved_eq cs hP).symm
  let b : Module.Basis I ℝ (moved cs (w ^ 2)) := Module.Basis.ofRepr (e1.trans (e2.trans e3)).symm
  have hb : ∀ j : I, (b j : V B) = rho cs x (simpleRoot j.val) := by
    intro j
    simp only [b, Module.Basis.coe_ofRepr, LinearEquiv.symm_symm]
    simp only [LinearEquiv.trans_apply, e3, e2, e1, LinearEquiv.coe_ofEq_apply, Submodule.coe_equivMapOfInjective_apply]
    congr 1
    exact Finsupp.supportedEquivFinsupp_symm_single (R := ℝ) I j 1
  have hrepr : ∀ (y : E I) (h : rho cs x y ∈ moved cs (w ^ 2)) (i : I), b.repr ⟨rho cs x y, h⟩ i = (y : V B) i := by
    intro y h i
    have : (⟨rho cs x y, h⟩ : moved cs (w ^ 2)) = e3 (e2 y) := Subtype.ext (by simp [e3, e2])
    rw [this]
    simp only [b, LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, e1, LinearEquiv.symm_symm]
    simp
  unfold movingDet
  rw [← LinearMap.det_toMatrix b, dt_eq]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hy : simpleRoot j.val - rho cs (x⁻¹ * w * x) (simpleRoot j.val) ∈ E I :=
    Submodule.sub_mem _ (simple_mem_E j.2) (hg.stab _ (simple_mem_E j.2))
  have hval : (1 - rho cs w) (b j : V B) = rho cs x (simpleRoot j.val - rho cs (x⁻¹ * w * x) (simpleRoot j.val)) := by
    rw [hb, map_sub, ← rm cs x, show x * (x⁻¹ * w * x) = w * x by group, rm]
    rfl
  have h2 := hrepr ⟨_, hy⟩ (by
    rw [moved_eq cs hP]; exact Submodule.mem_map_of_mem hy) i
  rw [show (((1 - rho cs w).restrict _) (b j)) = ⟨rho cs x (simpleRoot j.val - rho cs (x⁻¹ * w * x) (simpleRoot j.val)), by
    rw [moved_eq cs hP]; exact Submodule.mem_map_of_mem hy⟩ from Subtype.ext hval, h2]
  simp only [Finsupp.sub_apply, Matrix.submatrix_apply, Matrix.sub_apply, Nm]
  congr 1
  simp [simpleRoot, Finsupp.single_apply, Matrix.one_apply, Subtype.ext_iff, eq_comm]

end

end HXP4EGE

/-! `v = q0 ν`, the components of `I`, and the coordinate models. -/

namespace HXP4EGF

open PaperIV F16 HXP4EGC HXP4EGE Matrix
open scoped Classical

noncomputable section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

omit [Fintype B] [Finite W] in
theorem para_ind {I : Set B} {p : W → Prop} (h1 : p 1) (hs : ∀ i ∈ I, ∀ q, p q → p (cs.simple i * q)) :
    ∀ q ∈ F16.parabolic cs I, p q := by
  intro q hq
  obtain ⟨ω, hω, rfl⟩ := (F16.Glue.mem_parabolic_iff_exists_wordProd_eq cs).1 hq
  clear hq
  induction ω with
  | nil => rw [cs.wordProd_nil]; exact h1
  | cons i ω ih =>
    rw [cs.wordProd_cons]
    exact hs i (hω i (List.mem_cons_self ..)) _ (ih fun k hk => hω k (List.mem_cons_of_mem _ hk))

omit [Fintype B] [Finite W] in
theorem simple_mem {I : Set B} {i : B} (hi : i ∈ I) : cs.simple i ∈ F16.parabolic cs I := Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem two_sided (I J : Set B) (n : W)
    (hn : ∀ i ∈ I, n * cs.simple i * n⁻¹ ∈ F16.parabolic cs J) :
    ∃ q0 ν : W, q0 ∈ F16.parabolic cs J ∧ n = q0 * ν ∧
      ∀ i ∈ I, ∃ i' ∈ J, F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot i) = simpleRoot i' := by
  classical
  let S : Set W := {w | ∃ q ∈ F16.parabolic cs J, w = q * n}
  have hSne : S.Nonempty := ⟨n, 1, Subgroup.one_mem _, (one_mul n).symm⟩
  obtain ⟨ν, ⟨q1, hq1, hν⟩, hmin⟩ := Set.exists_min_image S cs.length (Set.toFinite S) hSne
  refine ⟨q1⁻¹, ν, (F16.parabolic cs J).inv_mem hq1, by rw [hν]; group, ?_⟩
  -- lengths: `ℓ ν < ℓ (ν s_k)` and `ℓ ν < ℓ (s_k ν)` for `k ∈ J`
  have hlen1 : ∀ k ∈ I, cs.length ν < cs.length (ν * cs.simple k) := by
    intro k hk
    have h1 : ν * cs.simple k ∈ S := by
      refine ⟨q1 * (n * cs.simple k * n⁻¹), Subgroup.mul_mem _ hq1 (hn k hk), ?_⟩
      rw [hν]
      group
    have h2 := hmin _ h1
    have hne := cs.length_mul_simple_ne ν k
    omega
  have hlen2 : ∀ k ∈ J, cs.length ν < cs.length (cs.simple k * ν) := by
    intro k hk
    have h1 : cs.simple k * ν ∈ S := by
      refine ⟨cs.simple k * q1, Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic cs hk) hq1, ?_⟩
      rw [hν]
      group
    have h2 := hmin _ h1
    have hne := cs.length_simple_mul_ne ν k
    omega
  have hnn1 : ∀ k ∈ I, IsNonneg (F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot k)) :=
    fun k hk => F16.Glue.nonneg_of_length_lt cs ν k (hlen1 k hk)
  have hnn2 : ∀ k ∈ J,
      IsNonneg (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) := by
    intro k hk
    refine F16.Glue.nonneg_of_length_lt cs ν⁻¹ k ?_
    have e1 : cs.length ν⁻¹ = cs.length ν := cs.length_inv ν
    have e2 : cs.length (ν⁻¹ * cs.simple k) = cs.length (cs.simple k * ν) := by
      calc cs.length (ν⁻¹ * cs.simple k) = cs.length ((ν⁻¹ * cs.simple k)⁻¹) := (cs.length_inv _).symm
        _ = cs.length (cs.simple k * ν) := by rw [_root_.mul_inv_rev, inv_inv, cs.inv_simple]
    rw [e1, e2]
    exact hlen2 k hk
  intro i hi
  have hnorm : ν * cs.simple i * ν⁻¹ ∈ F16.parabolic cs J := by
    rw [hν]
    have : q1 * n * cs.simple i * (q1 * n)⁻¹ = q1 * (n * cs.simple i * n⁻¹) * q1⁻¹ := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hq1 (hn i hi)) (Subgroup.inv_mem _ hq1)
  have hsupp := F52.LpApi.root_mem_supported cs J ν i hnorm
  set γ := F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot i) with hγdef
  have hγnn : ∀ k, 0 ≤ γ k := hnn1 i hi
  have hsuppJ : ∀ k ∈ γ.support, k ∈ J := fun k hk => (Finsupp.mem_supported ℝ γ).1 hsupp hk
  -- `α_i = σ ν⁻¹ γ = ∑ k, γ k • σ ν⁻¹ α_k`
  have hαi : simpleRoot i = ∑ k ∈ γ.support, γ k • F16.CoxeterSystem.geometricRepresentation cs ν⁻¹
      (simpleRoot k) := by
    have h1 : simpleRoot i = F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ γ :=
      (F16.Glue.geometricRepresentation_inv_apply_apply cs ν (simpleRoot i)).symm
    have h2 : γ = ∑ k ∈ γ.support, γ k • simpleRoot k := by
      conv_lhs => rw [← Finsupp.sum_single γ]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact (Finsupp.smul_single_one k (γ k)).symm
    rw [h1]
    conv_lhs => rw [h2]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [map_smul])
  have hcoord : ∀ m, (simpleRoot i) m = ∑ k ∈ γ.support,
      γ k * (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) m := by
    intro m
    conv_lhs => rw [hαi]
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl (fun k _ => by rw [Finsupp.smul_apply, smul_eq_mul])
  have hterm_nn : ∀ k ∈ γ.support, ∀ m,
      0 ≤ γ k * (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) m :=
    fun k hk m => mul_nonneg (hγnn k) (hnn2 k (hsuppJ k hk) m)
  -- some `k` in the support has `γ k > 0` and `(σ ν⁻¹ α_k) i > 0`
  have hex : ∃ k ∈ γ.support, 0 < γ k * (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) i := by
    by_contra hcon
    push Not at hcon
    have hle : ∑ k ∈ γ.support, γ k *
        (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) i ≤ 0 :=
      Finset.sum_nonpos hcon
    have h1 := hcoord i
    rw [F16.Glue.simpleRoot_apply_self] at h1
    linarith
  obtain ⟨k, hk, hkpos⟩ := hex
  have hγk : 0 < γ k := by
    rcases (hγnn k).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hkpos
      exact absurd hkpos (lt_irrefl _)
  have hΦi : 0 < (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) i := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos (hγnn k) hcon
    linarith
  -- the other coordinates of `σ ν⁻¹ α_k` vanish
  have hzero : ∀ m, m ≠ i → (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) m = 0 := by
    intro m hm
    have h1 := hcoord m
    have h2 : (simpleRoot i) m = 0 := by
      unfold simpleRoot
      rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
    rw [h2] at h1
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k' hk' => hterm_nn k' hk' m)).1 h1.symm k hk
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hγk.ne'
    · exact h
  set c := (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) i with hcdef
  have hΦeq : F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k) = c • simpleRoot i := by
    ext m
    by_cases hm : m = i
    · subst hm
      rw [Finsupp.smul_apply, F16.Glue.simpleRoot_apply_self, smul_eq_mul, mul_one]
    · rw [hzero m hm, Finsupp.smul_apply]
      have : (simpleRoot i) m = 0 := by
        unfold simpleRoot
        rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
      rw [this, smul_zero]
  have hc1 : c = 1 := by
    have hnorm1 := F16.Glue.geometricForm_root_self cs ν⁻¹ k
    rw [hΦeq] at hnorm1
    have : F16.CoxeterMatrix.geometricForm M (c • simpleRoot i) (c • simpleRoot i) = c * c := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self,
        mul_one]
    rw [this] at hnorm1
    nlinarith [hΦi]
  rw [hc1, one_smul] at hΦeq
  refine ⟨k, hsuppJ k hk, ?_⟩
  have := F16.Glue.geometricRepresentation_apply_inv_apply cs ν (simpleRoot k)
  rw [hΦeq] at this
  exact this

omit [Fintype B] [Finite W] in
theorem label_perm {ν : W} {i j i' j' : B} (hi : rho cs ν (simpleRoot i) = simpleRoot i') (hj : rho cs ν (simpleRoot j) = simpleRoot j') :
    M i' j' = M i j := by
  have hc : ∀ {i i' : B}, rho cs ν (simpleRoot i) = simpleRoot i' → ν * cs.simple i * ν⁻¹ = cs.simple i' := by
    intro i i' h
    have h1 := F16.Glue.conj_eq_of_root_eq cs (w := ν) (w' := 1) (i := i) (j := i')
      (by rw [F16.Glue.geometricRepresentation_one_apply]; exact h)
    simpa using h1
  rw [← F16.Glue.orderOf_simple_mul_simple cs, ← F16.Glue.orderOf_simple_mul_simple cs, ← hc hi, ← hc hj]
  have : ν * cs.simple i * ν⁻¹ * (ν * cs.simple j * ν⁻¹) = ν * (cs.simple i * cs.simple j) * ν⁻¹ := by group
  rw [this]
  exact orderOf_injective (MulAut.conj ν).toMonoidHom (MulAut.conj ν).injective _

/-- Two presentations of one parabolic subgroup have isomorphic diagrams. -/
theorem diag_iso {P : Subgroup W} {x x' : W} {I J : Set B} (h : ParabolicPresentation cs P x I) (h' : ParabolicPresentation cs P x' J) :
    ∃ e : I ≃ J, ∀ i j : I, M i.val j.val = M (e i).val (e j).val := by
  have hn : ∀ i ∈ I, (x'⁻¹ * x) * cs.simple i * (x'⁻¹ * x)⁻¹ ∈ F16.parabolic cs J := by
    intro i hi
    have h1 : x * cs.simple i * x⁻¹ ∈ P := (h _).2 (by
      rw [show x⁻¹ * (x * cs.simple i * x⁻¹) * x = cs.simple i by group]; exact simple_mem cs hi)
    have h2 := (h' _).1 h1
    convert h2 using 1
    group
  obtain ⟨q0, ν, -, -, hν⟩ := two_sided cs I J _ hn
  choose f hf hf' using hν
  let g : I → J := fun i => ⟨f i.val i.2, hf i.val i.2⟩
  have hg : Function.Injective g := by
    intro i j hij
    have h1 : f i.val i.2 = f j.val j.2 := congrArg Subtype.val hij
    have h2 : rho cs ν (simpleRoot i.val) = rho cs ν (simpleRoot j.val) := by
      rw [show rho cs ν (simpleRoot i.val) = _ from hf' _ i.2, show rho cs ν (simpleRoot j.val) = _ from hf' _ j.2, h1]
    exact Subtype.ext (F44.Vert.simpleRoot_injective (F16.Glue.geometricRepresentation_apply_injective cs ν h2))
  have hcard : Fintype.card I = Fintype.card J := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← parabolicRank_eq_card_presentation cs h,
      ← parabolicRank_eq_card_presentation cs h']
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hcard⟩),
    fun i j => (label_perm cs (hf' _ i.2) (hf' _ j.2)).symm⟩

/-- An element of `W_I` that permutes the simple roots of `I` is trivial. -/
theorem perm_trivial {I : Set B} {q : W} (hq : q ∈ F16.parabolic cs I)
    (h : ∀ i ∈ I, ∃ i' ∈ I, rho cs q (simpleRoot i) = simpleRoot i') : q = 1 := by
  obtain ⟨ω, hω⟩ := F73.Bridge.exists_fundamentalWeights cs
  let y : V B := ∑ i, ω i
  have hy : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) y = 1 := by
    intro j
    simp only [y, map_sum, hω]
    simp
  have h1 : rho cs q y - y ∈ E I := by
    obtain ⟨l, hl, hl'⟩ := (F16.Glue.mem_parabolic_iff_exists_wordProd_eq cs).1 hq
    rw [← hl']
    exact F52.LpApi.wordProd_sub_mem cs I l hl y
  have hinv : ∀ i ∈ I, ∃ i' ∈ I, rho cs q⁻¹ (simpleRoot i) = simpleRoot i' := by
    choose f hf hf' using h
    let g : I → I := fun i => ⟨f i.val i.2, hf i.val i.2⟩
    have hg : Function.Injective g := by
      intro i j hij
      have h1 : f i.val i.2 = f j.val j.2 := congrArg Subtype.val hij
      have h2 : rho cs q (simpleRoot i.val) = rho cs q (simpleRoot j.val) := by rw [hf' _ i.2, hf' _ j.2, h1]
      exact Subtype.ext (F44.Vert.simpleRoot_injective (F16.Glue.geometricRepresentation_apply_injective cs q h2))
    intro i hi
    obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.1 hg ⟨i, hi⟩
    refine ⟨j.val, j.2, ?_⟩
    have h3 : f j.val j.2 = i := congrArg Subtype.val hj
    rw [← h3, ← hf' _ j.2, rinv]
  have h2 : ∀ i ∈ I, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (rho cs q y - y) = 0 := by
    intro i hi
    obtain ⟨i', -, hi'⟩ := hinv i hi
    rw [map_sub, hy, ← rform cs q⁻¹, rinv, hi', hy, sub_self]
  have h3 : rho cs q y - y = 0 := by
    by_contra hne
    have hp := F16.Glue.geometricForm_pos cs _ hne
    have h4 : ∀ z ∈ E I, F16.CoxeterMatrix.geometricForm M z (rho cs q y - y) = 0 := by
      intro z hz
      rw [E_span] at hz
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨i, hi, rfl⟩ := hz; exact h2 i hi
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
    rw [h4 _ h1] at hp
    exact lt_irrefl _ hp
  apply F73.Bridge.eq_one_of_mem_openChamber cs (x := y)
  · intro i; rw [hy]; norm_num
  · intro i
    have : rho cs q y = y := sub_eq_zero.1 h3
    change 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) (rho cs q y)
    rw [this, hy]; norm_num

/-- The decomposition `v = q0 ν`; `ν` acts on the simple roots of `I` through an involution `δ` of the diagram of `I`. -/
structure Dec (I : Set B) (v q0 ν : W) (δ : B → B) : Prop where
  mem : q0 ∈ F16.parabolic cs I
  eq : v = q0 * ν
  maps : ∀ i ∈ I, δ i ∈ I
  act : ∀ i ∈ I, rho cs ν (simpleRoot i) = simpleRoot (δ i)
  inv : ∀ i ∈ I, δ (δ i) = i
  lab : ∀ i ∈ I, ∀ j ∈ I, M (δ i) (δ j) = M i j

theorem exists_dec {I : Set B} {v : W} (hg : Good cs I v) : ∃ q0 ν δ, Dec cs I v q0 ν δ := by
  obtain ⟨q0, ν, hq, he, hν⟩ := two_sided cs I I v hg.norm
  let δ : B → B := fun i => if h : i ∈ I then Classical.choose (hν i h) else i
  have hδ : ∀ i ∈ I, δ i ∈ I ∧ rho cs ν (simpleRoot i) = simpleRoot (δ i) := by
    intro i hi
    simp only [δ, hi, dite_true]
    exact Classical.choose_spec (hν i hi)
  have hconj : ∀ q ∈ F16.parabolic cs I, ν * q * ν⁻¹ ∈ F16.parabolic cs I := by
    refine para_ind cs (p := fun q => ν * q * ν⁻¹ ∈ F16.parabolic cs I) ?_ ?_
    · simp only [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
    · intro i hi q ih
      have h1 := F16.Glue.conj_eq_of_root_eq cs (w := ν) (w' := 1) (i := i) (j := δ i)
        (by rw [F16.Glue.geometricRepresentation_one_apply]; exact (hδ i hi).2)
      have h2 : ν * cs.simple i * ν⁻¹ = cs.simple (δ i) := by simpa using h1
      have h3 : ν * (cs.simple i * q) * ν⁻¹ = (ν * cs.simple i * ν⁻¹) * (ν * q * ν⁻¹) := by group
      rw [h3, h2]
      exact Subgroup.mul_mem _ (simple_mem cs (hδ i hi).1) ih
  have hνν : ν * ν ∈ F16.parabolic cs I := by
    have h1 : ν * ν = (q0 * (ν * q0 * ν⁻¹))⁻¹ * (v * v) := by rw [he]; group
    rw [h1]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _ hq (hconj q0 hq))) hg.sq
  have h1 : ν * ν = 1 := by
    refine perm_trivial cs hνν fun i hi => ⟨δ (δ i), (hδ _ (hδ i hi).1).1, ?_⟩
    rw [rm, (hδ i hi).2, (hδ _ (hδ i hi).1).2]
  refine ⟨q0, ν, δ, hq, he, fun i hi => (hδ i hi).1, fun i hi => (hδ i hi).2, fun i hi => ?_, fun i hi j hj =>
    label_perm cs (hδ i hi).2 (hδ j hj).2⟩
  apply F44.Vert.simpleRoot_injective (B := B)
  rw [← (hδ _ (hδ i hi).1).2, ← (hδ i hi).2, ← rm, h1, r1]

/-! ### Components -/

/-- `C` is a union of components of `I`. -/
def Cl (M : CoxeterMatrix B) (I C : Set B) : Prop := C ⊆ I ∧ ∀ i ∈ C, ∀ j ∈ I, (F16.coxeterGraph M).Adj i j → j ∈ C

omit [Fintype B] in
theorem adj_iff (i j : B) : (F16.coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  simp [F16.coxeterGraph, SimpleGraph.fromRel_adj, M.symmetric j i]

theorem form_zero {I C : Set B} (hC : Cl M I C) {i j : B} (hi : i ∈ I) (hi' : i ∉ C) (hj : j ∈ C) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  have hne : i ≠ j := fun e => hi' (e ▸ hj)
  rw [F73.RootApi.form_simpleRoot_eq_zero_iff i j hne]
  by_contra h
  exact hi' (hC.2 j hj i hi ((adj_iff j i).2 ⟨hne.symm, by rwa [M.symmetric]⟩))

theorem stabC {I C : Set B} (hC : Cl M I C) : ∀ q ∈ F16.parabolic cs I, ∀ y ∈ E C, rho cs q y ∈ E C := by
  refine para_ind cs (p := fun q => ∀ y ∈ E C, rho cs q y ∈ E C) ?_ ?_
  · intro y hy; rw [r1]; exact hy
  · intro i hi q ih y hy
    rw [rm]
    have h1 := ih y hy
    have h2 : rho cs (cs.simple i) (rho cs q y) = rho cs q y -
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (rho cs q y)) • simpleRoot i :=
      F16.Glue.geometricRepresentation_simple_apply cs i _
    rw [h2]
    by_cases hiC : i ∈ C
    · exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ (simple_mem_E hiC))
    · have h3 : ∀ z ∈ E C, F16.CoxeterMatrix.geometricForm M (simpleRoot i) z = 0 := by
        intro z hz
        rw [E_span] at hz
        induction hz using Submodule.span_induction with
        | mem z hz => obtain ⟨j, hj, rfl⟩ := hz; exact form_zero hC hi hiC hj
        | zero => simp
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul c a _ ha => rw [map_smul, ha, smul_zero]
      rw [h3 _ h1]
      simpa using h1

omit [Fintype B] [Finite W] in
theorem Nm_zero {C : Set B} {u : W} (h : ∀ y ∈ E C, rho cs u y ∈ E C) : ∀ j ∈ C, ∀ i, i ∉ C → Nm cs u i j = 0 :=
  fun _ hj i hi => mem_E.1 (h _ (simple_mem_E hj)) i hi

end

end HXP4EGF

/-! Components of `I`; coordinate models of the components of type `A_r` and `D_r`. -/

namespace HXP4EGG

open PaperIV F16 HXP4EGC HXP4EGE HXP4EGF Matrix
open scoped Classical

noncomputable section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

omit [Fintype B] in
theorem comp_cl {I C : Set B} (h : IsDiagramComponent M I C) : Cl M I C := ⟨h.1, h.2.2⟩

omit [Fintype B] in
theorem comp_sub {I C D : Set B} (hC : IsDiagramComponent M I C) (hD : Cl M I D) {i : B} (hi : i ∈ C) (hi' : i ∈ D) : C ⊆ D := by
  intro j hj
  by_contra hn
  obtain ⟨s, hs, t, ht, h⟩ := D1Aux.boundary ((F16.coxeterGraph M).induce C) (S := {x | x.val ∈ D}) (x := ⟨i, hi⟩) (y := ⟨j, hj⟩)
    hi' hn (hC.2.1.preconnected _ _)
  exact ht (hD.2 s.val hs t.val (hC.1 t.2) h)

omit [Fintype B] in
theorem comp_eq {I C D : Set B} (hC : IsDiagramComponent M I C) (hD : IsDiagramComponent M I D) {i : B} (hi : i ∈ C) (hi' : i ∈ D) : C = D :=
  Set.Subset.antisymm (comp_sub hC (comp_cl hD) hi hi') (comp_sub hD (comp_cl hC) hi' hi)

omit [Fintype B] in
theorem comp_exists {I : Set B} {i : B} (hi : i ∈ I) : ∃ C, IsDiagramComponent M I C ∧ i ∈ C := by
  let H := (F16.coxeterGraph M).induce I
  let c := H.connectedComponentMk ⟨i, hi⟩
  refine ⟨Subtype.val '' c.supp, ⟨?_, ?_, ?_⟩, ⟨⟨i, hi⟩, rfl, rfl⟩⟩
  · rintro _ ⟨x, -, rfl⟩; exact x.2
  · have hc : (H.induce c.supp).Connected := c.connected_toSimpleGraph
    let f : H.induce c.supp →g (F16.coxeterGraph M).induce (Subtype.val '' c.supp) :=
      { toFun := fun x => ⟨x.val.val, x.val, x.2, rfl⟩, map_rel' := fun h => h }
    exact hc.map f (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩ j hj hadj
    refine ⟨⟨j, hj⟩, ?_, rfl⟩
    have h1 : H.connectedComponentMk x = c := hx
    have h2 : H.Adj x ⟨j, hj⟩ := hadj
    change H.connectedComponentMk ⟨j, hj⟩ = c
    rw [← h1]
    exact (SimpleGraph.ConnectedComponent.eq.2 h2.reachable).symm

/-! ### Signed permutations -/

abbrev mR {m : ℕ} (v : LCDNE.SPerm m) : Matrix (Fin m) (Fin m) ℝ := (P4P34.matV v).map (Int.cast : ℤ → ℝ)

def comp {m : ℕ} (τ σ : LCDNE.SPerm m) : LCDNE.SPerm m where
  σ := σ.σ.trans τ.σ
  ε j := σ.ε j * τ.ε (σ.σ j)
  hε j := by rcases σ.hε j with h | h <;> rcases τ.hε (σ.σ j) with h' | h' <;> simp [h, h']

def one (m : ℕ) : LCDNE.SPerm m := ⟨1, fun _ => 1, fun _ => Or.inl rfl⟩

theorem mR_one (m : ℕ) : mR (one m) = 1 := by
  ext i j
  simp [P4P34.matV, one, Matrix.one_apply, eq_comm]

theorem mR_comp {m : ℕ} (τ σ : LCDNE.SPerm m) : mR (comp τ σ) = mR τ * mR σ := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.σ j)]
  · simp only [Matrix.map_apply, P4P34.matV, comp, Equiv.trans_apply, ite_true]
    by_cases h : τ.σ (σ.σ j) = i <;> simp [h, mul_comm]
  · intro k _ hk
    have h : ¬σ.σ j = k := fun e => hk e.symm
    simp [P4P34.matV, h]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mR_mulVec {m : ℕ} (v : LCDNE.SPerm m) (z : Fin m → ℝ) (i : Fin m) :
    (mR v *ᵥ z) i = (v.ε (v.σ.symm i) : ℝ) * z (v.σ.symm i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (v.σ.symm i)]
  · simp [P4P34.matV]
  · intro k _ hk
    simp only [Matrix.map_apply, P4P34.matV]
    rw [ite_eq_right (fun e => hk (by rw [← e]; simp))]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem prod_comp {m : ℕ} (τ σ : LCDNE.SPerm m) : ∏ j, (comp τ σ).ε j = (∏ j, τ.ε j) * ∏ j, σ.ε j := by
  simp only [comp]
  rw [Finset.prod_mul_distrib, mul_comm, Equiv.prod_comp σ.σ τ.ε]

/-! ### The model map -/

/-- The linear map with `α_i ↦ a_i` for `i ∈ C` and `α_i ↦ 0` for the other nodes. -/
def phi {m : ℕ} (C : Set B) (a : B → Fin m → ℝ) : V B →ₗ[ℝ] (Fin m → ℝ) :=
  Finsupp.linearCombination ℝ (fun i => if i ∈ C then a i else 0)

omit [Fintype B] in
theorem phi_simple {m : ℕ} (C : Set B) (a : B → Fin m → ℝ) (i : B) : phi C a (simpleRoot i) = if i ∈ C then a i else 0 := by
  simp [phi, simpleRoot]

theorem phi_dot {m : ℕ} {I C : Set B} (hC : Cl M I C) (a : B → Fin m → ℝ)
    (ha : ∀ i ∈ C, ∀ j ∈ C, a i ⬝ᵥ a j = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) :
    ∀ i ∈ C, ∀ y ∈ E I, a i ⬝ᵥ phi C a y = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) y := by
  intro i hi y hy
  rw [E_span] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, hj, rfl⟩ := hz
    rw [phi_simple]
    by_cases h : j ∈ C
    · rw [ite_eq_left h, ha i hi j h]
    · rw [ite_eq_right h, F16.Glue.geometricForm_comm, form_zero hC hj h hi]; simp
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, dotProduct_add, h1, h2, map_add]; ring
  | smul c x _ h1 => rw [map_smul, dotProduct_smul, h1, map_smul]; simp only [smul_eq_mul]; ring

theorem act_model {m : ℕ} {I C : Set B} (hC : Cl M I C) (a : B → Fin m → ℝ)
    (ha : ∀ i ∈ C, ∀ j ∈ C, a i ⬝ᵥ a j = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))
    (P : LCDNE.SPerm m → Prop) (h1 : P (one m)) (h2 : ∀ τ σ, P τ → P σ → P (comp τ σ))
    (hr : ∀ i ∈ C, ∃ τ, P τ ∧ ∀ z : Fin m → ℝ, z - (a i ⬝ᵥ z) • a i = mR τ *ᵥ z) :
    ∀ q ∈ F16.parabolic cs I, ∃ σ, P σ ∧ ∀ y ∈ E I, phi C a (rho cs q y) = mR σ *ᵥ phi C a y := by
  have hI : Cl M I I := ⟨le_rfl, fun _ _ _ hj _ => hj⟩
  have key : ∀ q ∈ F16.parabolic cs I, (q ∈ F16.parabolic cs I) ∧ ∃ σ, P σ ∧ ∀ y ∈ E I, phi C a (rho cs q y) = mR σ *ᵥ phi C a y := by
    refine para_ind cs (p := fun q => (q ∈ F16.parabolic cs I) ∧ ∃ σ, P σ ∧ ∀ y ∈ E I, phi C a (rho cs q y) = mR σ *ᵥ phi C a y) ?_ ?_
    · exact ⟨Subgroup.one_mem _, one m, h1, fun y _ => by rw [r1, mR_one, Matrix.one_mulVec]⟩
    · rintro i hi q ⟨hq, σ, hσ, h⟩
      refine ⟨Subgroup.mul_mem _ (simple_mem cs hi) hq, ?_⟩
      have h3 : ∀ y, rho cs (cs.simple i) y = y - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) y) • simpleRoot i :=
        fun y => F16.Glue.geometricRepresentation_simple_apply cs i y
      by_cases hiC : i ∈ C
      · obtain ⟨τ, hτ, h4⟩ := hr i hiC
        refine ⟨comp τ σ, h2 _ _ hτ hσ, fun y hy => ?_⟩
        have h5 := stabC cs hI q hq y hy
        rw [rm, h3, map_sub, map_smul, phi_simple, ite_eq_left hiC, ← phi_dot hC a ha i hiC _ h5, h4, h y hy, mR_comp, Matrix.mulVec_mulVec]
      · refine ⟨σ, hσ, fun y hy => ?_⟩
        rw [rm, h3, map_sub, map_smul, phi_simple, ite_eq_right hiC, smul_zero, sub_zero, h y hy]
  exact fun q hq => (key q hq).2

/-- The matrix with the columns `a_j`, `j ∈ C`. -/
def Ph {m : ℕ} (C : Set B) (a : B → Fin m → ℝ) : Matrix (Fin m) C ℝ := fun k j => a j.val k

theorem Ph_mul {m : ℕ} {C : Set B} (a : B → Fin m → ℝ) (u : W) (S : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ j ∈ C, phi C a (rho cs u (simpleRoot j)) = S *ᵥ a j) :
    Ph C a * (Nm cs u).submatrix (Subtype.val : C → B) Subtype.val = S * Ph C a := by
  ext k j
  have h1 := congrFun (h j.val j.2) k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change _ = ∑ l, S k l * a j.val l at h1
  change _ = ∑ l, S k l * a j.val l
  rw [← h1]
  have h2 : phi C a (rho cs u (simpleRoot j.val)) = ∑ i, (rho cs u (simpleRoot j.val)) i • (if i ∈ C then a i else 0) := by
    unfold phi
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    simp
  rw [h2, Finset.sum_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ C)]
  have h3 : ∑ i : {i // i ∉ C}, ((rho cs u (simpleRoot j.val)) i.val • (if i.val ∈ C then a i.val else 0) : Fin m → ℝ) k = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [ite_eq_right i.2]; simp
  rw [h3, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_left i.2, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

include cs in
theorem Ph_inj {m : ℕ} {C : Set B} (a : B → Fin m → ℝ)
    (ha : ∀ i ∈ C, ∀ j ∈ C, a i ⬝ᵥ a j = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) :
    ∀ y : C → ℝ, Ph C a *ᵥ y = 0 → y = 0 := by
  intro y hy
  let Y : V B := ∑ j : C, y j • simpleRoot j.val
  have hCC : Cl M C C := ⟨le_rfl, fun _ _ _ hj _ => hj⟩
  have hYE : Y ∈ E C := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (simple_mem_E j.2)
  have hY : phi C a Y = 0 := by
    rw [← hy]
    simp only [Y, map_sum, map_smul, phi_simple]
    ext k
    rw [Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Ph]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left j.2, Pi.smul_apply, smul_eq_mul, mul_comm]
  have h1 : ∀ i ∈ C, F16.CoxeterMatrix.geometricForm M (simpleRoot i) Y = 0 := by
    intro i hi
    have := phi_dot hCC a ha i hi Y hYE
    rw [hY, dotProduct_zero] at this
    linarith
  have h2' : ∀ z ∈ E C, F16.CoxeterMatrix.geometricForm M z Y = 0 := by
    intro z hz
    rw [E_span] at hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨j, hj, rfl⟩ := hz; exact h1 j hj
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  have h2 : F16.CoxeterMatrix.geometricForm M Y Y = 0 := h2' Y hYE
  have h3 : Y = 0 := by
    by_contra hne
    exact absurd h2 (ne_of_gt (F16.Glue.geometricForm_pos cs Y hne))
  funext j
  have h4 := DFunLike.congr_fun h3 j.val
  simp only [Y, Finsupp.finsetSum_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, Finsupp.zero_apply] at h4
  rw [Finset.sum_eq_single j] at h4
  · simpa using h4
  · intro k _ hk
    rw [ite_eq_right (fun e => hk (Subtype.ext e)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype B] [Finite W] in
theorem form_label (i j : B) (h : M i j = 1 ∨ M i j = 2 ∨ M i j = 3) :
    2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = if M i j = 1 then 2 else if M i j = 3 then -1 else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  rcases h with h | h | h <;> rw [h]
  · simp
  · simp
  · simp [Real.cos_pi_div_three]

end

end HXP4EGG

/-! The determinant of `1 - q` on a component of type `A_r` and of type `D_r`. -/

namespace HXP4EGH

open PaperIV F16 HXP4EGC HXP4EGE HXP4EGF HXP4EGG Matrix
open scoped Classical

noncomputable section

/-! ### Vectors of the models -/

def aA {r : ℕ} (k : Fin r) : Fin (r + 1) → ℝ := Pi.single k.castSucc 1 - Pi.single k.succ 1

theorem aA_dot {r : ℕ} (k l : Fin r) : aA k ⬝ᵥ aA l = if aLabel k l = 1 then 2 else if aLabel k l = 3 then -1 else 0 := by
  unfold aA aLabel
  have h1 : (k.castSucc = l.castSucc) ↔ k = l := Fin.castSucc_inj
  have h2 : (k.succ = l.succ) ↔ k = l := Fin.succ_inj
  have h3 : (k.castSucc = l.succ) ↔ k.val = l.val + 1 := by rw [Fin.ext_iff]; rfl
  have h4 : (k.succ = l.castSucc) ↔ k.val + 1 = l.val := by rw [Fin.ext_iff]; rfl
  simp only [dotProduct_sub, sub_dotProduct, single_one_dotProduct, Pi.single_apply, h1, h2, h3, h4]
  have e : k = l ↔ k.val = l.val := Fin.ext_iff
  simp only [e]
  split_ifs <;> first | omega | norm_num

theorem aA_sum {r : ℕ} (k : Fin r) : ∑ i, aA k i = 0 := by simp [aA]

theorem aA_refl {r : ℕ} (k : Fin r) : ∃ τ : LCDNE.SPerm (r + 1), (∀ i, τ.ε i = 1) ∧
    ∀ z : Fin (r + 1) → ℝ, z - (aA k ⬝ᵥ z) • aA k = mR τ *ᵥ z := by
  refine ⟨⟨Equiv.swap k.castSucc k.succ, fun _ => 1, fun _ => Or.inl rfl⟩, fun _ => rfl, fun z => ?_⟩
  have hne : k.castSucc ≠ k.succ := by rw [Ne, Fin.ext_iff]; simp
  funext i
  rw [mR_mulVec]
  simp only [aA, sub_dotProduct, single_one_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_swap, Int.cast_one, one_mul,
    Pi.single_apply]
  by_cases h1 : i = k.castSucc
  · subst h1; rw [Equiv.swap_apply_left]; simp [hne]
  · by_cases h2 : i = k.succ
    · subst h2; rw [Equiv.swap_apply_right]; simp [hne.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]

theorem dS_last {r : ℕ} (hr : 4 ≤ r) (k : Fin r) (hk : k.val + 1 = r) :
    dSimpleRoot k = Pi.single (⟨r - 2, by omega⟩ : Fin r) 1 + Pi.single (⟨r - 1, by omega⟩ : Fin r) 1 := by
  funext i
  simp only [dSimpleRoot, hk, ite_true, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  have := i.isLt
  split_ifs <;> first | omega | norm_num

theorem dS_other {r : ℕ} (k : Fin r) (hk : k.val + 1 < r) :
    dSimpleRoot k = Pi.single k 1 - Pi.single (⟨k.val + 1, hk⟩ : Fin r) 1 := by
  funext i
  simp only [dSimpleRoot, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
  have := i.isLt
  split_ifs <;> first | omega | norm_num

theorem dS_dot {r : ℕ} (hr : 4 ≤ r) (k l : Fin r) :
    dSimpleRoot k ⬝ᵥ dSimpleRoot l = if dLabel k l = 1 then 2 else if dLabel k l = 3 then -1 else 0 := by
  have hk := k.isLt
  have hl := l.isLt
  have e1 : dLabel k l = 1 ↔ k.val = l.val := by
    unfold dLabel
    by_cases h : k = l
    · simp [h]
    · have : k.val ≠ l.val := fun e => h (Fin.ext e)
      rw [ite_eq_right h]
      split_ifs <;> simp [this]
  rw [if_congr e1 rfl (if_congr (HXP4EGB.dLabel_iff k l) rfl rfl)]
  by_cases h1 : k.val + 1 = r <;> by_cases h2 : l.val + 1 = r
  · rw [dS_last hr k h1, dS_last hr l h2]
    simp only [dotProduct_add, add_dotProduct, single_one_dotProduct, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num
  · rw [dS_last hr k h1, dS_other l (by omega)]
    simp only [dotProduct_sub, add_dotProduct, single_one_dotProduct, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num
  · rw [dS_other k (by omega), dS_last hr l h2]
    simp only [dotProduct_add, sub_dotProduct, single_one_dotProduct, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num
  · rw [dS_other k (by omega), dS_other l (by omega)]
    simp only [dotProduct_sub, sub_dotProduct, single_one_dotProduct, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num

theorem dS_refl {r : ℕ} (hr : 4 ≤ r) (k : Fin r) : ∃ τ : LCDNE.SPerm r, ∏ i, τ.ε i = 1 ∧
    ∀ z : Fin r → ℝ, z - (dSimpleRoot k ⬝ᵥ z) • dSimpleRoot k = mR τ *ᵥ z := by
  by_cases hk : k.val + 1 = r
  · let a : Fin r := ⟨r - 2, by omega⟩
    let b : Fin r := ⟨r - 1, by omega⟩
    have hab : a ≠ b := by simp only [a, b, Ne, Fin.ext_iff]; omega
    refine ⟨⟨Equiv.swap a b, fun i => if i = a ∨ i = b then -1 else 1, fun i => by split_ifs <;> simp⟩, ?_, fun z => ?_⟩
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
        show Finset.univ.filter (fun i => i = a ∨ i = b) = {a, b} by ext i; simp, Finset.card_pair hab]
      norm_num
    · rw [dS_last hr k hk]
      funext i
      rw [mR_mulVec]
      simp only [add_dotProduct, single_one_dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_swap, Pi.single_apply]
      change z i - (z a + z b) * ((if i = a then 1 else 0) + if i = b then 1 else 0) = _
      by_cases h1 : i = a
      · have hs := Equiv.swap_apply_left a b
        rw [h1]; simp [hs, hab]
      · by_cases h2 : i = b
        · have hs := Equiv.swap_apply_right a b
          rw [h2]; simp [hs, hab.symm]
        · have hs := Equiv.swap_apply_of_ne_of_ne h1 h2
          simp [hs, h1, h2]
  · have hk' : k.val + 1 < r := by have := k.isLt; omega
    let b : Fin r := ⟨k.val + 1, hk'⟩
    have hab : k ≠ b := by simp only [b, Ne, Fin.ext_iff]; omega
    refine ⟨⟨Equiv.swap k b, fun _ => 1, fun _ => Or.inl rfl⟩, by simp, fun z => ?_⟩
    rw [dS_other k hk']
    funext i
    rw [mR_mulVec]
    simp only [sub_dotProduct, single_one_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_swap, Int.cast_one, one_mul,
      Pi.single_apply]
    change z i - (z k - z b) * ((if i = k then 1 else 0) - if i = b then 1 else 0) = _
    by_cases h1 : i = k
    · subst h1; rw [Equiv.swap_apply_left]; simp [hab]
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right]; simp [hab.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]

/-- The change of the sign of the last coordinate. -/
def flip {r : ℕ} (hr : 4 ≤ r) : LCDNE.SPerm r :=
  ⟨1, fun i => if i = ⟨r - 1, by omega⟩ then -1 else 1, fun i => by split_ifs <;> simp⟩

theorem flip_prod {r : ℕ} (hr : 4 ≤ r) : ∏ i, (flip hr).ε i = -1 := by
  simp only [flip]
  rw [Finset.prod_ite_eq' Finset.univ _ (fun _ => (-1 : ℤ))]
  simp

theorem flip_dS {r : ℕ} (hr : 4 ≤ r) (k : Fin r) : mR (flip hr) *ᵥ dSimpleRoot k = dSimpleRoot (HXP4EGB.fork hr k) := by
  have hk := k.isLt
  funext i
  have hi := i.isLt
  rw [mR_mulVec]
  have hs : (flip hr).σ.symm i = i := rfl
  rw [hs]
  simp only [flip]
  by_cases h1 : k.val = r - 2
  · have : k = ⟨r - 2, by omega⟩ := Fin.ext h1
    have hf : HXP4EGB.fork hr k = ⟨r - 1, by omega⟩ := (congrArg _ this).trans (Equiv.swap_apply_left _ _)
    rw [hf]
    simp only [dSimpleRoot, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num
  · by_cases h2 : k.val = r - 1
    · have : k = ⟨r - 1, by omega⟩ := Fin.ext h2
      have hf : HXP4EGB.fork hr k = ⟨r - 2, by omega⟩ := (congrArg _ this).trans (Equiv.swap_apply_right _ _)
      rw [hf]
      simp only [dSimpleRoot, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · rw [HXP4EGB.fork, Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Fin.val e)) (fun e => h2 (congrArg Fin.val e))]
      simp only [dSimpleRoot, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num

/-! ### The determinants -/

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

omit [Group W] [Finite W] in
theorem dt_one_sub (A : Matrix B B ℝ) (C : Set B) : dt (1 - A) C = (1 - A.submatrix (Subtype.val : C → B) Subtype.val).det := by
  rw [dt_eq]
  congr 1
  ext i j
  simp [Matrix.one_apply, Subtype.ext_iff]

theorem detA {I C : Set B} (hC : Cl M I C) {r : ℕ} (e : C ≃ Fin r) (he : ∀ i j : C, M i.val j.val = aLabel (e i) (e j))
    {q : W} (hq : q ∈ F16.parabolic cs I) (h : dt (1 - Nm cs q) C ≠ 0) : dt (1 - Nm cs q) C = (r : ℝ) + 1 := by
  let a : B → Fin (r + 1) → ℝ := fun i => if h : i ∈ C then aA (e ⟨i, h⟩) else 0
  have hav : ∀ i : C, a i.val = aA (e i) := fun i => by simp only [a, i.2, dite_true]
  have ha : ∀ i ∈ C, ∀ j ∈ C, a i ⬝ᵥ a j = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) := by
    intro i hi j hj
    have h1 := he ⟨i, hi⟩ ⟨j, hj⟩
    change M i j = _ at h1
    rw [hav ⟨i, hi⟩, hav ⟨j, hj⟩, aA_dot, form_label, h1]
    rw [h1]; unfold aLabel; split_ifs <;> simp
  obtain ⟨σ, hσ, h2⟩ := act_model cs hC a ha (fun σ => ∀ i, σ.ε i = 1) (fun _ => rfl)
    (fun τ σ h1 h2 i => by simp [HXP4EGG.comp, h1, h2]) (fun i hi => by rw [hav ⟨i, hi⟩]; exact aA_refl _) q hq
  have h3 := Ph_mul cs a q (mR σ) (C := C) (fun j hj => by
    rw [h2 _ (simple_mem_E (hC.1 hj)), phi_simple, ite_eq_left hj])
  rw [dt_one_sub] at h ⊢
  exact HXP4EGD.det_modelA e _ (Ph C a) σ hσ (fun j => by
    change ∑ i, a j.val i = 0
    rw [hav]; exact aA_sum _) (Ph_inj cs a ha) h3 h

theorem det_int {m : ℕ} (σ : LCDNE.SPerm m) : (1 - mR σ).det = (((1 - P4P34.matV σ).det : ℤ) : ℝ) := by
  have : (1 - mR σ : Matrix (Fin m) (Fin m) ℝ) = (1 - P4P34.matV σ).map (Int.castRingHom ℝ) := by
    ext i j; simp [Matrix.one_apply]
  rw [this]
  exact (RingHom.map_det (Int.castRingHom ℝ) _).symm

/-- `u` acts on the component `C` of type `D_r` as `q ∈ W_I`, or as `q` after the exchange of the two end nodes of the fork. -/
theorem detD {I C : Set B} (hC : Cl M I C) {r : ℕ} (hr : 4 ≤ r) (e : C ≃ Fin r) (he : ∀ i j : C, M i.val j.val = dLabel (e i) (e j))
    {q u : W} (hq : q ∈ F16.parabolic cs I) (s : Bool)
    (hu : ∀ j : C, rho cs u (simpleRoot j.val) = rho cs q (simpleRoot (e.symm (if s then HXP4EGB.fork hr (e j) else e j)).val))
    (h : dt (1 - Nm cs u) C ≠ 0) : ∃ m : ℕ, dt (1 - Nm cs u) C = 2 ^ m ∧ (Even m ↔ s = false) := by
  let a : B → Fin r → ℝ := fun i => if h : i ∈ C then dSimpleRoot (e ⟨i, h⟩) else 0
  have hav : ∀ i : C, a i.val = dSimpleRoot (e i) := fun i => by simp only [a, i.2, dite_true]
  have ha : ∀ i ∈ C, ∀ j ∈ C, a i ⬝ᵥ a j = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) := by
    intro i hi j hj
    have h1 := he ⟨i, hi⟩ ⟨j, hj⟩
    change M i j = _ at h1
    rw [hav ⟨i, hi⟩, hav ⟨j, hj⟩, dS_dot hr, form_label, h1]
    rw [h1]
    have h2 := HXP4EGB.dLabel_eq (e ⟨i, hi⟩) (e ⟨j, hj⟩)
    split_ifs at h2 with c1 c2
    · exact Or.inl h2
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h2)
  obtain ⟨σ, hσ, h2⟩ := act_model cs hC a ha (fun σ => ∏ i, σ.ε i = 1) (by simp [HXP4EGG.one])
    (fun τ σ h1 h2 => by rw [prod_comp, h1, h2, one_mul]) (fun i hi => by rw [hav ⟨i, hi⟩]; exact dS_refl hr _) q hq
  let σ' : LCDNE.SPerm r := if s then HXP4EGG.comp σ (flip hr) else σ
  have hσ' : ∏ i, σ'.ε i = if s then -1 else 1 := by
    cases s
    · simpa [σ'] using hσ
    · simp only [σ', ite_true, prod_comp, hσ, flip_prod, one_mul]
  have h3 := Ph_mul cs a u (mR σ') (C := C) (fun j hj => by
    have h4 := hu ⟨j, hj⟩
    change rho cs u (simpleRoot j) = _ at h4
    rw [h4, h2 _ (simple_mem_E (hC.1 (e.symm _).2)), phi_simple, ite_eq_left (e.symm _).2, hav, hav ⟨j, hj⟩, Equiv.apply_symm_apply]
    cases s
    · simp [σ']
    · simp only [σ', ite_true, mR_comp, ← Matrix.mulVec_mulVec, flip_dS])
  rw [dt_one_sub] at h ⊢
  have h5 := HXP4EGD.det_model e _ (Ph C a) (mR σ') (Ph_inj cs a ha) h3 1
  rw [one_smul, one_smul, det_int] at h5
  rw [h5] at h ⊢
  obtain ⟨m, h6, h7⟩ := HXP4EGB.det_signed σ' (by intro h0; exact h (by rw [h0]; simp))
  refine ⟨m, by rw [h6]; push_cast; rfl, ?_⟩
  rw [hσ'] at h7
  cases s
  · simp only [Bool.false_eq_true, ite_false] at h7
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    by_contra ho
    rw [(Nat.not_even_iff_odd.1 ho).neg_one_pow] at h7
    norm_num at h7
  · simp only [ite_true] at h7
    refine ⟨fun hm => ?_, fun h' => by simp at h'⟩
    rw [hm.neg_one_pow] at h7
    norm_num at h7

end

end HXP4EGH

/-! `D(w)` as a product over the components of `I`. -/

namespace HXP4EGI

open PaperIV F16 HXP4EGC HXP4EGE HXP4EGF HXP4EGG HXP4EGH Matrix
open scoped Classical

noncomputable section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Blocks of products, and the Gram matrix -/

abbrev Bl {R : Type} (A : Matrix B B R) (K : Set B) : Matrix K K R := A.submatrix Subtype.val Subtype.val

omit [Group W] [Finite W] in
theorem sub_mul_right {R : Type} [CommRing R] (A A' : Matrix B B R) {K : Set B} (h : ∀ j ∈ K, ∀ i, i ∉ K → A' i j = 0) :
    Bl (A * A') K = Bl A K * Bl A' K := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ K) (fun k => A i.val k * A' k j.val)]
  have h0 : ∑ k : {k // k ∉ K}, A i.val k.val * A' k.val j.val = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [h j.val j.2 k.val k.2, mul_zero]
  rw [h0, add_zero]

omit [Group W] [Finite W] in
theorem sub_mul_left {R : Type} [CommRing R] (A A' : Matrix B B R) {K : Set B} (h : ∀ i ∈ K, ∀ j, j ∉ K → A i j = 0) :
    Bl (A * A') K = Bl A K * Bl A' K := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ K) (fun k => A i.val k * A' k j.val)]
  have h0 : ∑ k : {k // k ∉ K}, A i.val k.val * A' k.val j.val = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [h i.val i.2 k.val k.2, zero_mul]
  rw [h0, add_zero]

/-- The Gram matrix of the simple roots. -/
def Gr (M : CoxeterMatrix B) : Matrix B B ℝ := fun i j => F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)

theorem expand (y : V B) : y = ∑ k, y k • simpleRoot k := by
  conv_lhs => rw [← Finsupp.univ_sum_single y]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (Finsupp.smul_single_one k (y k)).symm

theorem form_expand (y z : V B) : F16.CoxeterMatrix.geometricForm M y z = ∑ k, ∑ l, y k * Gr M k l * z l := by
  conv_lhs => rw [expand y, expand z]
  rw [map_sum (F16.CoxeterMatrix.geometricForm M), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul, Gr]
  ring

theorem gram_inv (u : W) : (Nm cs u)ᵀ * Gr M * Nm cs u = Gr M := by
  ext i j
  have h := rform cs u (simpleRoot i) (simpleRoot j)
  rw [form_expand] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [show Gr M i j = _ from h.symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  rfl

theorem gram_block {u : W} {K : Set B} (h : ∀ y ∈ E K, rho cs u y ∈ E K) : (Bl (Nm cs u) K)ᵀ * Bl (Gr M) K * Bl (Nm cs u) K = Bl (Gr M) K := by
  have h1 := Nm_zero cs h
  have h2 : Bl ((Nm cs u)ᵀ * Gr M * Nm cs u) K = Bl (Gr M) K := congrArg (fun A : Matrix B B ℝ => Bl A K) (gram_inv cs u)
  rw [sub_mul_right _ _ h1, sub_mul_left ((Nm cs u)ᵀ) (Gr M) (fun i hi j hj => h1 i hi j hj)] at h2
  exact h2

include cs in
theorem gram_pos (K : Set B) : ∀ y : K → ℝ, y ≠ 0 → 0 < y ⬝ᵥ Bl (Gr M) K *ᵥ y := by
  intro y hy
  let Y : V B := ∑ j : K, y j • simpleRoot j.val
  have hY : ∀ j : K, Y j.val = y j := by
    intro j
    simp only [Y, Finsupp.finsetSum_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [ite_eq_right (fun e => hk (Subtype.ext e)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hne : Y ≠ 0 := by
    intro h0
    apply hy
    funext j
    rw [← hY j, h0]; rfl
  have h1 := F16.Glue.geometricForm_pos cs Y hne
  convert h1 using 1
  conv_rhs => rw [show Y = ∑ j : K, y j • simpleRoot j.val from rfl]
  rw [map_sum (F16.CoxeterMatrix.geometricForm M), LinearMap.sum_apply]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

include cs in
theorem gram_det (K : Set B) : (Bl (Gr M) K).det ≠ 0 := by
  intro h0
  obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have := gram_pos cs K y hy
  rw [hy0, dotProduct_zero] at this
  exact lt_irrefl _ this

theorem dt_ne {u : W} {K : Set B} (h : ∀ y ∈ E K, rho cs u y ∈ E K) (hf : ∀ y ∈ E K, rho cs u y = y → y = 0) :
    dt (1 - Nm cs u) K ≠ 0 := by
  rw [dt_one_sub]
  intro h0
  obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let Y : V B := ∑ j : K, y j • simpleRoot j.val
  have hYE : Y ∈ E K := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (simple_mem_E j.2)
  have hY : ∀ j : K, Y j.val = y j := by
    intro j
    simp only [Y, Finsupp.finsetSum_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [ite_eq_right (fun e => hk (Subtype.ext e)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : rho cs u Y = Y := by
    ext i
    by_cases hi : i ∈ K
    · have h2 := congrFun hy0 ⟨i, hi⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h2
      rw [rho_apply, hY ⟨i, hi⟩, h2, ← Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ K)]
      have h3 : ∑ k : {k // k ∉ K}, Nm cs u i k.val * Y k.val = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [mem_E.1 hYE k.val k.2, mul_zero]
      rw [h3, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show Y k.val = y k from hY k]
      rfl
    · rw [mem_E.1 (h _ hYE) i hi, mem_E.1 hYE i hi]
  apply hy
  funext j
  rw [← hY j, hf _ hYE h1]; rfl

/-! ### Integrality -/

def IntV (y : V B) : Prop := ∀ i, ∃ z : ℤ, y i = z

omit [Finite W] in
theorem int_step (hM : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3) (u : W) : ∀ y : V B, IntV y → IntV (rho cs u y) := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective u
  induction ω with
  | nil => intro y hy; rw [cs.wordProd_nil, r1]; exact hy
  | cons k ω ih =>
    intro y hy i
    rw [cs.wordProd_cons, rm]
    have h1 := ih y hy
    set x := rho cs (cs.wordProd ω) y
    have h2 : rho cs (cs.simple k) x = x - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) x) • simpleRoot k :=
      F16.Glue.geometricRepresentation_simple_apply cs k x
    have h3 : ∃ z : ℤ, 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) x = z := by
      choose f hf using h1
      refine ⟨∑ l, f l * (if M k l = 1 then 2 else if M k l = 3 then -1 else 0), ?_⟩
      conv_lhs => rw [expand x]
      rw [map_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_eq_mul, ← hf l, ← form_label k l (hM k l)]
      ring
    obtain ⟨z, hz⟩ := h3
    obtain ⟨z', hz'⟩ := h1 i
    rw [h2, hz, Finsupp.sub_apply, Finsupp.smul_apply, hz', simpleRoot, Finsupp.single_apply, smul_eq_mul]
    refine ⟨z' - z * (if k = i then 1 else 0), ?_⟩
    push_cast
    split_ifs <;> simp

omit [Finite W] in
theorem exists_int (hM : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3) (u : W) : ∃ Z : Matrix B B ℤ, Nm cs u = Z.map (Int.castRingHom ℝ) := by
  have h : ∀ i j, ∃ z : ℤ, Nm cs u i j = z := by
    intro i j
    refine int_step cs hM u (simpleRoot j) (fun k => ?_) i
    exact ⟨if j = k then 1 else 0, by simp [simpleRoot, Finsupp.single_apply]⟩
  choose Z hZ using h
  exact ⟨Z, by ext i j; exact hZ i j⟩

/-! ### The components other than the one with the branch node -/

omit [Fintype B] in
theorem branch_of {i a b c : B} (h1 : (F16.coxeterGraph M).Adj i a) (h2 : (F16.coxeterGraph M).Adj i b) (h3 : (F16.coxeterGraph M).Adj i c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) [Finite B] : D1.IsBranch M i := by
  unfold D1.IsBranch
  have h : ({a, b, c} : Set B) ⊆ (F26.coxeterGraph M).neighborSet i := by
    rintro x (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3
  have h4 : ({a, b, c} : Set B).ncard = 3 := by
    rw [Set.ncard_eq_three]; exact ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [← h4]
  exact Set.ncard_le_ncard h (Set.toFinite _)

theorem typeA_comp (hirr : F16.IsIrreducible M) {I C0 c : Set B} (hC0 : IsDiagramComponent M I C0) {b : B} (hb : D1.IsBranch M b) (hbC : b ∈ C0)
    (hc : IsDiagramComponent M I c) (hne : c ≠ C0) (cs : CoxeterSystem M W) :
    ∃ e : c ≃ Fin (Nat.card c), ∀ i j : c, M i.val j.val = aLabel (e i) (e j) := by
  obtain ⟨⟨htree, huniq, -, hlab⟩, -, -⟩ := D1.unitProof_D1 B W M cs hirr
  have hlab := hlab b hb
  let G := (F16.coxeterGraph M).induce c
  have hac : G.IsAcyclic := htree.isAcyclic.induce c
  obtain ⟨e, he⟩ := HXP4EGA.path_numbering G hc.2.1 hac (by
    intro v x y z h1 h2 h3
    by_contra hcon
    push Not at hcon
    have h4 := branch_of (M := M) (i := v.val) (a := x.val) (b := y.val) (c := z.val) h1 h2 h3
      (fun e => hcon.1 (Subtype.ext e)) (fun e => hcon.2.1 (Subtype.ext e)) (fun e => hcon.2.2 (Subtype.ext e))
    have h5 : v.val = b := huniq _ _ h4 hb
    exact hne (comp_eq hc hC0 v.2 (h5 ▸ hbC)))
  refine ⟨e, fun i j => ?_⟩
  unfold aLabel
  by_cases hij : i = j
  · rw [ite_eq_left (congrArg e hij), hij, M.diagonal]
  · rw [ite_eq_right (fun h => hij (e.injective h))]
    have h6 := he i j
    by_cases hadj : G.Adj i j
    · rw [ite_eq_left (h6.1 hadj)]
      exact hlab _ _ hadj
    · rw [ite_eq_right (fun h => hadj (h6.2 h))]
      by_contra h7
      exact hadj ((adj_iff i.val j.val).2 ⟨fun e => hij (Subtype.ext e), h7⟩)

end

end HXP4EGI

/-! The 2-adic valuation of `D(w)`. -/

namespace HXP4EGJ

open PaperIV F16 HXP4EGC HXP4EGE HXP4EGF HXP4EGG HXP4EGH HXP4EGI Matrix
open scoped Classical

noncomputable section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

section D
variable {cs} {I : Set B} {v q0 ν : W} {δ : B → B} (hd : Dec cs I v q0 ν δ)
include hd

theorem v_simple {j : B} (hj : j ∈ I) : rho cs v (simpleRoot j) = rho cs q0 (simpleRoot (δ j)) := by
  rw [hd.eq, rm, hd.act j hj]

theorem adj_δ {i j : B} (hi : i ∈ I) (hj : j ∈ I) (h : (F16.coxeterGraph M).Adj i j) : (F16.coxeterGraph M).Adj (δ i) (δ j) := by
  rw [adj_iff] at h ⊢
  refine ⟨fun e => h.1 ?_, by rw [hd.lab i hi j hj]; exact h.2⟩
  rw [← hd.inv i hi, ← hd.inv j hj, e]

/-- `δ` maps a component into a component. -/
theorem δ_comp {C D : Set B} (hC : IsDiagramComponent M I C) (hD : Cl M I D) {i : B} (hi : i ∈ C) (hi' : δ i ∈ D) : ∀ j ∈ C, δ j ∈ D := by
  intro j hj
  by_contra hn
  obtain ⟨s, hs, t, ht, h⟩ := D1Aux.boundary ((F16.coxeterGraph M).induce C) (S := {x | δ x.val ∈ D}) (x := ⟨i, hi⟩) (y := ⟨j, hj⟩)
    hi' hn (hC.2.1.preconnected _ _)
  exact ht (hD.2 (δ s.val) hs (δ t.val) (hd.maps _ (hC.1 t.2)) (adj_δ hd (hC.1 s.2) (hC.1 t.2) h))

/-- `v` maps the span of a `δ`-stable union of components into itself. -/
theorem v_stab {K : Set B} (hK : Cl M I K) (h : ∀ i ∈ K, δ i ∈ K) : ∀ y ∈ E K, rho cs v y ∈ E K := by
  intro y hy
  rw [E_span] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, hj, rfl⟩ := hz
    rw [v_simple hd (hK.1 hj)]
    exact stabC cs hK q0 hd.mem _ (simple_mem_E (h j hj))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

end D

/-- The components of `I`. -/
def comps (M : CoxeterMatrix B) (I : Set B) : Finset (Set B) := Finset.univ.filter fun C => IsDiagramComponent M I C

theorem mem_comps {I C : Set B} : C ∈ comps M I ↔ IsDiagramComponent M I C := by simp [comps]

theorem comp_nonempty {I C : Set B} (hC : IsDiagramComponent M I C) : C.Nonempty := by
  obtain ⟨x⟩ := hC.2.1.nonempty
  exact ⟨x.val, x.2⟩

theorem disj {I C D : Set B} (hC : IsDiagramComponent M I C) (hD : IsDiagramComponent M I D) (h : C ≠ D) : Disjoint C D :=
  Set.disjoint_left.2 fun _ h1 h2 => h (comp_eq hC hD h1 h2)

theorem cl_union {I : Set B} (S : Finset (Set B)) (hS : ∀ C ∈ S, IsDiagramComponent M I C) : Cl M I (⋃ C ∈ S, C) := by
  constructor
  · exact Set.iUnion₂_subset fun C hC => (hS C hC).1
  · intro i hi j hj h
    obtain ⟨C, hC, hi⟩ := Set.mem_iUnion₂.1 hi
    exact Set.mem_iUnion₂.2 ⟨C, hC, (hS C hC).2.2 i hi j hj h⟩

theorem cl_sub {I J K : Set B} (hK : Cl M I K) (hJ : J ⊆ I) (h : K ⊆ J) : Cl M J K := ⟨h, fun i hi j hj hadj => hK.2 i hi j (hJ hj) hadj⟩

theorem int_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : padicValInt 2 (a * b) = padicValInt 2 a + padicValInt 2 b := padicValInt.mul ha hb

theorem val_odd {a : ℤ} (h : Odd a) : padicValInt 2 a = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro h2
  exact (Int.not_even_iff_odd.2 h) (even_iff_two_dvd.2 (by exact_mod_cast h2))

theorem val_prod (S : Finset (Set B)) (f : Set B → ℕ) (hf : ∀ C ∈ S, f C ≠ 0) :
    padicValInt 2 (∏ C ∈ S, (f C : ℤ)) = ∑ C ∈ S, padicValNat 2 (f C) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert C S hC ih =>
    have h1 := ih fun D hD => hf D (Finset.mem_insert_of_mem hD)
    rw [Finset.prod_insert hC, Finset.sum_insert hC, int_mul, h1, padicValInt.of_nat]
    · exact_mod_cast hf C (Finset.mem_insert_self _ _)
    · exact Finset.prod_ne_zero_iff.2 fun D hD => by exact_mod_cast hf D (Finset.mem_insert_of_mem hD)

/-- the other components are of type `A`. -/
theorem main_val (hirr : F16.IsIrreducible M) {I C0 : Set B} {v q0 ν : W} {δ : B → B} (hg : Good cs I v) (hd : Dec cs I v q0 ν δ)
    (hC0 : IsDiagramComponent M I C0) {b : B} (hb : D1.IsBranch M b) (hbC : b ∈ C0) (hδb : δ b ∈ C0) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) = dt (1 - Nm cs v) I ∧ Even (∑ C ∈ (comps M I).erase C0, padicValNat 2 (Nat.card C + 1)) ∧
      dt (1 - Nm cs v) C0 ≠ 0 ∧ Even (Nat.card C0) ∧
      ∀ m : ℕ, dt (1 - Nm cs v) C0 = 2 ^ m →
        padicValNat 2 d = m + (∑ C ∈ (comps M I).erase C0, padicValNat 2 (Nat.card C + 1)) / 2 := by
  have hlab : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3 := by
    obtain ⟨⟨-, -, -, hlab⟩, -, -⟩ := D1.unitProof_D1 B W M cs hirr
    intro i j
    by_cases h : i = j
    · subst h; exact Or.inl (M.diagonal i)
    · by_cases h2 : M i j = 2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hlab b hb i j ((adj_iff i j).2 ⟨h, h2⟩)))
  have hII : Cl M I I := ⟨le_rfl, fun _ _ _ hj _ => hj⟩
  -- no eigenvalue 1 or -1 on a stable part
  have free : ∀ K : Set B, K ⊆ I → ∀ y ∈ E K, rho cs (v * v) y = y → y = 0 := by
    intro K hK y hy
    exact hg.free y (mem_E.2 fun i hi => mem_E.1 hy i fun h => hi (hK h))
  have ne1 : ∀ K : Set B, Cl M I K → (∀ i ∈ K, δ i ∈ K) → dt (1 - Nm cs v) K ≠ 0 := by
    intro K hK h
    refine dt_ne cs (v_stab hd hK h) fun y hy he => free K hK.1 y hy ?_
    rw [rm, he, he]
  have ne2 : ∀ K : Set B, Cl M I K → dt (1 - Nm cs (v * v)) K ≠ 0 := by
    intro K hK
    exact dt_ne cs (stabC cs hK _ hg.sq) (free K hK.1)
  have sq : ∀ K : Set B, Cl M I K → (∀ i ∈ K, δ i ∈ K) →
      dt (1 - Nm cs v) K * dt (1 + Nm cs v) K = dt (1 - Nm cs (v * v)) K := by
    intro K hK h
    rw [← dt_mul, Nm_mul]
    · congr 1; noncomm_ring
    · intro j hj i hi
      rw [Matrix.add_apply, Matrix.one_apply_ne (fun e => hi (by rw [e]; exact hj)), Nm_zero cs (v_stab hd hK h) j hj i hi, add_zero]
  have even : ∀ K : Set B, Cl M I K → (∀ i ∈ K, δ i ∈ K) → Even (Nat.card K) := by
    intro K hK h
    rw [Nat.card_eq_fintype_card]
    refine HXP4EGD.even_card (Bl (Nm cs v) K) (Bl (Gr M) K) (gram_det cs K) (gram_block cs (v_stab hd hK h)) ?_ ?_
    · rw [← dt_one_sub]; exact ne1 K hK h
    · have h1 := sq K hK h
      have h2 : dt (1 + Nm cs v) K ≠ 0 := fun h0 => ne2 K hK (by rw [← h1, h0, mul_zero])
      have h3 : dt (1 + Nm cs v) K = (1 + Bl (Nm cs v) K).det := by
        have := dt_one_sub (-Nm cs v) K
        rw [sub_neg_eq_add] at this
        rw [this]
        congr 1
        ext i j; simp
      rwa [← h3]
  -- the three parts
  let S := (comps M I).erase C0
  let F := S.filter fun C => ∀ i ∈ C, δ i ∈ C
  let N := S.filter fun C => ¬∀ i ∈ C, δ i ∈ C
  have hScomp : ∀ C ∈ S, IsDiagramComponent M I C := fun C hC => mem_comps.1 (Finset.mem_of_mem_erase hC)
  have hSne : ∀ C ∈ S, C ≠ C0 := fun C hC => Finset.ne_of_mem_erase hC
  have hFS : ∀ C ∈ F, C ∈ S := fun C hC => (Finset.mem_filter.1 hC).1
  have hNS : ∀ C ∈ N, C ∈ S := fun C hC => (Finset.mem_filter.1 hC).1
  let KF : Set B := ⋃ C ∈ F, C
  let KN : Set B := ⋃ C ∈ N, C
  have clF : Cl M I KF := cl_union F fun C hC => hScomp C (hFS C hC)
  have clN : Cl M I KN := cl_union N fun C hC => hScomp C (hNS C hC)
  have dF : ∀ i ∈ KF, δ i ∈ KF := by
    intro i hi
    obtain ⟨C, hC, hi⟩ := Set.mem_iUnion₂.1 hi
    exact Set.mem_iUnion₂.2 ⟨C, hC, (Finset.mem_filter.1 hC).2 i hi⟩
  have dC0 : ∀ i ∈ C0, δ i ∈ C0 := δ_comp hd hC0 (comp_cl hC0) hbC hδb
  -- in a moved component every node moves out
  have moved : ∀ C ∈ N, ∀ i ∈ C, δ i ∉ C := by
    intro C hC i hi h
    exact (Finset.mem_filter.1 hC).2 (δ_comp hd (hScomp C (hNS C hC)) (comp_cl (hScomp C (hNS C hC))) hi h)
  have dN : ∀ i ∈ KN, δ i ∈ KN := by
    intro i hiN
    obtain ⟨C, hC, hiC⟩ := Set.mem_iUnion₂.1 hiN
    have hCc := hScomp C (hNS C hC)
    have hiI := hCc.1 hiC
    obtain ⟨D, hD, hiD⟩ := comp_exists (M := M) (hd.maps i hiI)
    have hDC0 : D ≠ C0 := by
      intro hDe
      have := dC0 _ (hDe ▸ hiD)
      rw [hd.inv i hiI] at this
      exact hSne C (hNS C hC) (comp_eq hCc hC0 hiC this)
    refine Set.mem_iUnion₂.2 ⟨D, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hDC0, mem_comps.2 hD⟩, fun h => ?_⟩, hiD⟩
    have h1 := h _ hiD
    rw [hd.inv i hiI] at h1
    have h2 := comp_eq hCc hD hiC h1
    exact moved C hC i hiC (h2 ▸ hiD)
  have hI : I = C0 ∪ (KF ∪ KN) := by
    ext i
    constructor
    · intro hi
      obtain ⟨C, hC, hiC⟩ := comp_exists (M := M) hi
      by_cases h0 : C = C0
      · exact Or.inl (h0 ▸ hiC)
      · have hCS : C ∈ S := Finset.mem_erase.2 ⟨h0, mem_comps.2 hC⟩
        by_cases h1 : ∀ i ∈ C, δ i ∈ C
        · exact Or.inr (Or.inl (Set.mem_iUnion₂.2 ⟨C, Finset.mem_filter.2 ⟨hCS, h1⟩, hiC⟩))
        · exact Or.inr (Or.inr (Set.mem_iUnion₂.2 ⟨C, Finset.mem_filter.2 ⟨hCS, h1⟩, hiC⟩))
    · rintro (h | h | h)
      · exact hC0.1 h
      · exact clF.1 h
      · exact clN.1 h
  have d1 : Disjoint C0 (KF ∪ KN) := by
    rw [Set.disjoint_union_right]
    constructor <;> rw [Set.disjoint_iUnion₂_right] <;> intro C hC
    · exact disj hC0 (hScomp C (hFS C hC)) (hSne C (hFS C hC)).symm
    · exact disj hC0 (hScomp C (hNS C hC)) (hSne C (hNS C hC)).symm
  have d2 : Disjoint KF KN := by
    rw [Set.disjoint_iUnion₂_left]
    intro C hC
    rw [Set.disjoint_iUnion₂_right]
    intro D hD
    refine disj (hScomp C (hFS C hC)) (hScomp D (hNS D hD)) ?_
    rintro rfl
    exact (Finset.mem_filter.1 hD).2 (Finset.mem_filter.1 hC).2
  have zero : ∀ {R : Type} [CommRing R] (Z : Matrix B B R) (K : Set B), (∀ j ∈ K, ∀ i, i ∉ K → Z i j = 0) → ∀ j ∈ K, ∀ i, i ∉ K → (1 - Z) i j = 0 := by
    intro R _ Z K h j hj i hi
    rw [Matrix.sub_apply, Matrix.one_apply_ne (fun e => hi (by rw [e]; exact hj)), h j hj i hi, sub_zero]
  have clFN : Cl M I (KF ∪ KN) := by
    refine ⟨Set.union_subset clF.1 clN.1, ?_⟩
    rintro i (hi | hi) j hj h
    · exact Or.inl (clF.2 i hi j hj h)
    · exact Or.inr (clN.2 i hi j hj h)
  have dFN : ∀ i ∈ KF ∪ KN, δ i ∈ KF ∪ KN := by
    rintro i (hi | hi)
    · exact Or.inl (dF i hi)
    · exact Or.inr (dN i hi)
  have split : dt (1 - Nm cs v) I = dt (1 - Nm cs v) C0 * (dt (1 - Nm cs v) KF * dt (1 - Nm cs v) KN) := by
    conv_lhs => rw [hI]
    rw [dt_union _ d1, dt_union _ d2]
    · intro i hi j hj
      exact zero _ KN (Nm_zero cs (v_stab hd clN dN)) j hj i (Set.disjoint_left.1 d2 hi)
    · intro i hi j hj
      exact zero _ (KF ∪ KN) (Nm_zero cs (v_stab hd clFN dFN)) j hj i (Set.disjoint_left.1 d1 hi)
  -- the value of each component of type A for v^2
  have hA : ∀ C ∈ S, dt (1 - Nm cs (v * v)) C = (Nat.card C : ℝ) + 1 := by
    intro C hC
    obtain ⟨e, he⟩ := typeA_comp hirr hC0 hb hbC (hScomp C hC) (hSne C hC) cs
    exact detA cs (comp_cl (hScomp C hC)) e he hg.sq (ne2 C (comp_cl (hScomp C hC)))
  have prodA : ∀ T : Finset (Set B), T ⊆ S → dt (1 - Nm cs (v * v)) (⋃ C ∈ T, C) = ∏ C ∈ T, ((Nat.card C : ℝ) + 1) := by
    intro T hT
    rw [dt_biUnion]
    · exact Finset.prod_congr rfl fun C hC => hA C (hT hC)
    · exact fun C hC D hD h => disj (hScomp C (hT hC)) (hScomp D (hT hD)) h
    · intro C hC
      exact zero _ C (Nm_zero cs (stabC cs (comp_cl (hScomp C (hT hC))) _ hg.sq))
  -- integers
  obtain ⟨Z, hZ⟩ := exists_int cs hlab v
  let z : Set B → ℤ := fun K => dt (1 - Z) K
  let z' : Set B → ℤ := fun K => dt (1 + Z) K
  have hz : ∀ K, dt (1 - Nm cs v) K = (z K : ℝ) := by
    intro K
    have : (1 - Nm cs v : Matrix B B ℝ) = (1 - Z : Matrix B B ℤ).map (Int.castRingHom ℝ) := by rw [hZ]; ext i j; simp [Matrix.one_apply]
    rw [this, dt_map]; rfl
  have hz' : ∀ K, dt (1 + Nm cs v) K = (z' K : ℝ) := by
    intro K
    have : (1 + Nm cs v : Matrix B B ℝ) = (1 + Z : Matrix B B ℤ).map (Int.castRingHom ℝ) := by rw [hZ]; ext i j; simp [Matrix.one_apply]
    rw [this, dt_map]; rfl
  -- the fixed components
  have oddF : Odd (z KF) := by
    have h1 : z KF * z' KF = ∏ C ∈ F, ((Nat.card C : ℤ) + 1) := by
      have h2 := sq KF clF dF
      rw [hz, hz', prodA F (Finset.filter_subset _ _)] at h2
      exact_mod_cast h2
    have h3 : Odd (z KF * z' KF) := by
      rw [h1]
      refine Finset.prod_induction _ (fun a : ℤ => Odd a) (fun _ _ => Odd.mul) odd_one fun C hC => ?_
      have h4 := even C (comp_cl (hScomp C (hFS C hC))) (Finset.mem_filter.1 hC).2
      have h5 : Even (Nat.card C : ℤ) := by exact_mod_cast h4
      exact h5.add_one
    exact (Int.odd_mul.1 h3).1
  -- the moved components
  let K : B → Set B := fun i => if h : i ∈ I then Classical.choose (comp_exists (M := M) h) else ∅
  have hK : ∀ i ∈ I, IsDiagramComponent M I (K i) ∧ i ∈ K i := by
    intro i hi
    simp only [K, hi, dite_true]
    exact Classical.choose_spec (comp_exists (M := M) hi)
  let g : Set B → ℕ := fun C => (Fintype.equivFin (Set B) C).val
  have hgi : ∀ C D, g C = g D → C = D := fun C D h => (Fintype.equivFin (Set B)).injective (Fin.ext h)
  let s : B → ℝ := fun i => if g (K i) < g (K (δ i)) then 1 else -1
  have signN : dt (1 - Nm cs v) KN = dt (1 + Nm cs v) KN := by
    refine dt_sign _ KN s (fun i => by simp only [s]; split_ifs <;> norm_num) ?_
    intro i hi j hj hij
    have hiI := clN.1 hi
    have hjI := clN.1 hj
    have h1 : i ∈ K (δ j) := by
      by_contra h
      apply hij
      change (rho cs v (simpleRoot j)) i = 0
      rw [v_simple hd hjI]
      have h2 := hK (δ j) (hd.maps j hjI)
      exact mem_E.1 (stabC cs (comp_cl h2.1) q0 hd.mem _ (simple_mem_E h2.2)) i h
    have h2 : K i = K (δ j) := comp_eq (hK i hiI).1 (hK _ (hd.maps j hjI)).1 (hK i hiI).2 h1
    have h3 : K (δ i) = K j := by
      have h4 := hK _ (hd.maps i hiI)
      have h5 := hK j hjI
      have h6 : δ i ∈ K j := by
        refine δ_comp hd (hK _ (hd.maps j hjI)).1 (comp_cl h5.1) (hK _ (hd.maps j hjI)).2 ?_ i h1
        rw [hd.inv j hjI]; exact h5.2
      exact comp_eq h4.1 h5.1 h4.2 h6
    have h7 : g (K j) ≠ g (K (δ j)) := by
      intro h
      have h8 := hgi _ _ h
      obtain ⟨C, hC, hjC⟩ := Set.mem_iUnion₂.1 hj
      have h9 : C = K j := comp_eq (hScomp C (hNS C hC)) (hK j hjI).1 hjC (hK j hjI).2
      exact moved C hC j hjC (by rw [h9, h8]; exact (hK _ (hd.maps j hjI)).2)
    simp only [s, h2, h3]
    rcases lt_or_gt_of_ne h7 with h | h
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; norm_num
  have sqN : z KN * z KN = ∏ C ∈ N, ((Nat.card C + 1 : ℕ) : ℤ) := by
    have h2 := sq KN clN dN
    rw [← signN, hz, prodA N (Finset.filter_subset _ _)] at h2
    push_cast
    exact_mod_cast h2
  have hNne : z KN ≠ 0 := by
    intro h0
    apply ne1 KN clN dN
    rw [hz, h0]; simp
  have valN : 2 * padicValInt 2 (z KN) = ∑ C ∈ N, padicValNat 2 (Nat.card C + 1) := by
    rw [← val_prod N (fun C => Nat.card C + 1) (fun _ _ => Nat.succ_ne_zero _), ← sqN, int_mul hNne hNne]
    ring
  have valF : ∑ C ∈ F, padicValNat 2 (Nat.card C + 1) = 0 := by
    refine Finset.sum_eq_zero fun C hC => ?_
    have h4 := even C (comp_cl (hScomp C (hFS C hC))) (Finset.mem_filter.1 hC).2
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    exact (Nat.not_even_iff_odd.2 h4.add_one) (even_iff_two_dvd.2 h)
  have hsum : ∑ C ∈ S, padicValNat 2 (Nat.card C + 1) = 2 * padicValInt 2 (z KN) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun C => ∀ i ∈ C, δ i ∈ C)]
    change ∑ C ∈ F, _ + ∑ C ∈ N, _ = _
    rw [valF, zero_add, valN]
  -- positivity
  have hpos : 0 < dt (1 - Nm cs v) I := by
    have h1 := ne1 I hII hd.maps
    rw [dt_one_sub] at h1 ⊢
    exact HXP4EGD.det_pos _ (Bl (Gr M) I) (gram_pos cs I) (gram_block cs (v_stab hd hII hd.maps)) h1
  have hzI : 0 < z I := by rw [hz] at hpos; exact_mod_cast hpos
  have hC0ne := ne1 C0 (comp_cl hC0) dC0
  refine ⟨(z I).toNat, by omega, ?_, ⟨padicValInt 2 (z KN), by rw [hsum]; ring⟩, hC0ne, even C0 (comp_cl hC0) dC0, fun m hm => ?_⟩
  · rw [hz]
    have : ((z I).toNat : ℤ) = z I := Int.toNat_of_nonneg hzI.le
    exact_mod_cast this
  · have h1 : z I = 2 ^ m * (z KF * z KN) := by
      have h2 := split
      rw [hm, hz, hz, hz] at h2
      exact_mod_cast h2
    have h3 : padicValNat 2 (z I).toNat = padicValInt 2 (z I) := by
      rw [← padicValInt.of_nat, Int.toNat_of_nonneg hzI.le]
    have hFne : z KF ≠ 0 := by
      intro h0; rw [h0] at oddF; simp at oddF
    rw [h3, h1, int_mul (by positivity) (mul_ne_zero hFne hNne), int_mul hFne hNne, val_odd oddF, zero_add]
    change _ = m + (∑ C ∈ S, padicValNat 2 (Nat.card C + 1)) / 2
    rw [hsum]
    have h4 : padicValInt 2 ((2 : ℤ) ^ m) = m := by
      have := padicValInt.of_nat (p := 2) (n := 2 ^ m)
      push_cast at this
      rw [this, padicValNat.prime_pow]
    omega

end

end HXP4EGJ

/-! Transport between presentations; the rule `b(w) = 1` exactly when `κ(w) = η(w)`. -/

namespace HXP4EGK

open PaperIV P4EBIT F16 HXP4EGC HXP4EGE HXP4EGF HXP4EGG HXP4EGH HXP4EGI HXP4EGJ Matrix
open scoped Classical

noncomputable section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Isomorphic diagrams -/

section Iso
variable {I J : Set B} (e : I ≃ J)

/-- The image of a set of nodes of `I`. -/
def im (C : Set B) : Set B := (fun i : I => (e i).val) '' {i | i.val ∈ C}

omit [Fintype B] in
theorem mem_im {C : Set B} {i : B} (hi : i ∈ I) (hC : i ∈ C) : (e ⟨i, hi⟩).val ∈ im e C := ⟨⟨i, hi⟩, hC, rfl⟩

omit [Fintype B] in
theorem im_im {C : Set B} (hC : C ⊆ I) : im e.symm (im e C) = C := by
  ext i
  constructor
  · rintro ⟨j, ⟨k, hk, hk'⟩, rfl⟩
    have : j = e k := Subtype.ext hk'.symm
    rw [this]
    change (e.symm (e k)).val ∈ C
    rw [Equiv.symm_apply_apply]
    exact hk
  · intro hi
    exact ⟨e ⟨i, hC hi⟩, mem_im e (hC hi) hi, by simp⟩

def imEquiv {C : Set B} (hC : C ⊆ I) : C ≃ im e C :=
  Equiv.ofBijective (fun i => ⟨(e ⟨i.val, hC i.2⟩).val, mem_im e (hC i.2) i.2⟩) ⟨by
    intro i j h
    have h1 := congrArg Subtype.val h
    have h2 := e.injective (Subtype.ext h1)
    exact Subtype.ext (congrArg (fun x : I => x.val) h2), by
    rintro ⟨_, k, hk, rfl⟩
    exact ⟨⟨k.val, hk⟩, rfl⟩⟩

variable (he : ∀ i j : I, M i.val j.val = M (e i).val (e j).val)
include he

omit [Fintype B] in
theorem he_symm : ∀ i j : J, M i.val j.val = M (e.symm i).val (e.symm j).val := by
  intro i j
  rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem adj_im {i j : I} : (F16.coxeterGraph M).Adj (e i).val (e j).val ↔ (F16.coxeterGraph M).Adj i.val j.val := by
  rw [adj_iff, adj_iff, he i j]
  refine and_congr_left fun _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · exact congrArg (fun x => (e x).val) (Subtype.ext h : i = j)

theorem im_comp {C : Set B} (hC : IsDiagramComponent M I C) : IsDiagramComponent M J (im e C) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, -, rfl⟩; exact (e k).2
  · let f : (F16.coxeterGraph M).induce C →g (F16.coxeterGraph M).induce (im e C) :=
      { toFun := imEquiv e hC.1, map_rel' := fun {i j} h => (adj_im e he (i := ⟨i.val, hC.1 i.2⟩) (j := ⟨j.val, hC.1 j.2⟩)).2 h }
    exact hC.2.1.map f (imEquiv e hC.1).surjective
  · rintro _ ⟨k, hk, rfl⟩ j hj h
    have h1 := (adj_im e he (i := k) (j := e.symm ⟨j, hj⟩)).1 (by simpa using h)
    have h2 := hC.2.2 k.val hk _ (e.symm ⟨j, hj⟩).2 h1
    exact ⟨e.symm ⟨j, hj⟩, h2, by simp⟩

omit [Fintype B] in
theorem im_label {C : Set B} (hC : C ⊆ I) {r : ℕ} (L : Fin r → Fin r → ℕ) (h : ∃ f : C ≃ Fin r, ∀ i j : C, M i.val j.val = L (f i) (f j)) :
    ∃ f : im e C ≃ Fin r, ∀ i j : im e C, M i.val j.val = L (f i) (f j) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(imEquiv e hC).symm.trans f, fun i j => ?_⟩
  obtain ⟨i, rfl⟩ := (imEquiv e hC).surjective i
  obtain ⟨j, rfl⟩ := (imEquiv e hC).surjective j
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [← hf]
  exact (he ⟨i.val, hC i.2⟩ ⟨j.val, hC j.2⟩).symm

theorem hasD_iso (h : HasD M I) : HasD M J := by
  obtain ⟨C, r, hC, hr, hf⟩ := h
  exact ⟨im e C, r, im_comp e he hC, hr, im_label e he hC.1 dLabel hf⟩

theorem asum_iso : typeAsum M I = typeAsum M J := by
  unfold typeAsum
  refine finsum_mem_eq_of_bijOn (im e) ⟨?_, ?_, ?_⟩ ?_
  · rintro C ⟨hC, r, hr, hf⟩
    exact ⟨im_comp e he hC, r, hr, im_label e he hC.1 aLabel hf⟩
  · rintro C ⟨hC, -⟩ D ⟨hD, -⟩ h
    rw [← im_im e hC.1, ← im_im e hD.1, h]
  · rintro C ⟨hC, r, hr, hf⟩
    refine ⟨im e.symm C, ⟨im_comp e.symm (he_symm e he) hC, r, hr, im_label e.symm (he_symm e he) hC.1 aLabel hf⟩, ?_⟩
    have := im_im e.symm hC.1
    rwa [Equiv.symm_symm] at this
  · rintro C ⟨hC, -⟩
    rw [Nat.card_congr (imEquiv e hC.1)]

end Iso

/-! ### The component of type `D_r` -/

theorem d_branch {C : Set B} {r : ℕ} (h : IsTypeDOn M C r) : ∃ b ∈ C, ∃ a1 ∈ C, ∃ a2 ∈ C, ∃ a3 ∈ C, a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
    (F16.coxeterGraph M).Adj b a1 ∧ (F16.coxeterGraph M).Adj b a2 ∧ (F16.coxeterGraph M).Adj b a3 := by
  obtain ⟨hr, e, he⟩ := h
  have hadj : ∀ i j : Fin r, dLabel i j = 3 → (F16.coxeterGraph M).Adj (e.symm i).val (e.symm j).val := by
    intro i j h
    have h1 : M (e.symm i).val (e.symm j).val = 3 := by rw [he]; simpa using h
    exact coxeterGraph_adj_of_label_three h1
  have hne : ∀ i j : Fin r, i.val ≠ j.val → (e.symm i).val ≠ (e.symm j).val := fun i j h h' =>
    h (congrArg Fin.val (e.symm.injective (Subtype.ext h')))
  refine ⟨_, (e.symm ⟨r - 3, by omega⟩).2, _, (e.symm ⟨r - 4, by omega⟩).2, _, (e.symm ⟨r - 2, by omega⟩).2, _, (e.symm ⟨r - 1, by omega⟩).2,
    hne _ _ (by simp; omega), hne _ _ (by simp; omega), hne _ _ (by simp; omega),
    hadj _ _ ((HXP4EGB.dLabel_iff _ _).2 (by simp; omega)), hadj _ _ ((HXP4EGB.dLabel_iff _ _).2 (by simp; omega)),
    hadj _ _ ((HXP4EGB.dLabel_iff _ _).2 (by simp; omega))⟩

theorem d_isBranch {C : Set B} {r : ℕ} (h : IsTypeDOn M C r) : ∃ b ∈ C, D1.IsBranch M b := by
  obtain ⟨b, hb, a1, -, a2, -, a3, -, h1, h2, h3, h4, h5, h6⟩ := d_branch h
  exact ⟨b, hb, branch_of h4 h5 h6 h1 h2 h3⟩

theorem not_A_D {C : Set B} {r s : ℕ} (h : IsTypeDOn M C r) (h' : IsTypeAOn M C s) : False := by
  obtain ⟨b, hb, a1, h1, a2, h2, a3, h3, h12, h13, h23, e1, e2, e3⟩ := d_branch h
  obtain ⟨-, e, he⟩ := h'
  have key : ∀ a (ha : a ∈ C), (F16.coxeterGraph M).Adj b a → (e ⟨b, hb⟩).val + 1 = (e ⟨a, ha⟩).val ∨ (e ⟨a, ha⟩).val + 1 = (e ⟨b, hb⟩).val := by
    intro a ha h
    have h4 := ((adj_iff b a).1 h)
    have h5 := he ⟨b, hb⟩ ⟨a, ha⟩
    change M b a = _ at h5
    rw [h5] at h4
    unfold aLabel at h4
    have h6 : e ⟨b, hb⟩ ≠ e ⟨a, ha⟩ := fun h7 => h4.1 (congrArg Subtype.val (e.injective h7))
    rw [ite_eq_right h6] at h4
    by_contra hcon
    rw [ite_eq_right hcon] at h4
    exact h4.2 rfl
  have hne : ∀ a a' (ha : a ∈ C) (ha' : a' ∈ C), a ≠ a' → (e ⟨a, ha⟩).val ≠ (e ⟨a', ha'⟩).val := fun a a' ha ha' h h' =>
    h (congrArg Subtype.val (e.injective (Fin.ext h')))
  have k1 := key a1 h1 e1
  have k2 := key a2 h2 e2
  have k3 := key a3 h3 e3
  have n1 := hne _ _ h1 h2 h12
  have n2 := hne _ _ h1 h3 h13
  have n3 := hne _ _ h2 h3 h23
  omega

/-- The sum over the type `A` components is the sum over all components other than the one of type `D_r`. -/
theorem asum_eq (hirr : F16.IsIrreducible M) {I C0 : Set B} {r : ℕ} (hC0 : IsDiagramComponent M I C0) (hD : IsTypeDOn M C0 r) (cs : CoxeterSystem M W) :
    typeAsum M I = ∑ C ∈ (comps M I).erase C0, padicValNat 2 (Nat.card C + 1) := by
  obtain ⟨b, hbC, hb⟩ := d_isBranch hD
  unfold typeAsum
  rw [← finsum_mem_coe_finset]
  refine finsum_mem_congr ?_ (fun _ _ => rfl)
  ext C
  rw [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_erase, mem_comps]
  constructor
  · rintro ⟨hC, s, hs⟩
    exact ⟨fun h => not_A_D (h ▸ hD) hs, hC⟩
  · rintro ⟨hne, hC⟩
    obtain ⟨e, he⟩ := typeA_comp hirr hC0 hb hbC hC hne cs
    obtain ⟨x, hx⟩ := comp_nonempty hC
    have : Nonempty C := ⟨⟨x, hx⟩⟩
    exact ⟨hC, Nat.card C, Nat.card_pos, e, he⟩

omit [Fintype B] in
/-- An element of `W_I` acts on the span of a component `C` as an element of `W_C`. -/
theorem proj [Fintype B] {I C : Set B} (hC : Cl M I C) : ∀ q ∈ F16.parabolic cs I, ∃ u ∈ F16.parabolic cs C, ∀ y ∈ E C, rho cs q y = rho cs u y := by
  refine para_ind cs (p := fun q => ∃ u ∈ F16.parabolic cs C, ∀ y ∈ E C, rho cs q y = rho cs u y) ?_ ?_
  · exact ⟨1, Subgroup.one_mem _, fun _ _ => rfl⟩
  · rintro i hi q ⟨u, hu, h⟩
    have hCC : Cl M C C := ⟨le_rfl, fun _ _ _ hj _ => hj⟩
    by_cases hiC : i ∈ C
    · refine ⟨cs.simple i * u, Subgroup.mul_mem _ (simple_mem cs hiC) hu, fun y hy => ?_⟩
      rw [rm, rm, h y hy]
    · refine ⟨u, hu, fun y hy => ?_⟩
      rw [rm, h y hy]
      have h1 := stabC cs hCC u hu y hy
      have h2 : rho cs (cs.simple i) (rho cs u y) = rho cs u y -
          (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (rho cs u y)) • simpleRoot i :=
        F16.Glue.geometricRepresentation_simple_apply cs i _
      have h3 : ∀ z ∈ E C, F16.CoxeterMatrix.geometricForm M (simpleRoot i) z = 0 := by
        intro z hz
        rw [E_span] at hz
        induction hz using Submodule.span_induction with
        | mem z hz => obtain ⟨j, hj, rfl⟩ := hz; exact form_zero hC hi hiC hj
        | zero => simp
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul c a _ ha => rw [map_smul, ha, smul_zero]
      rw [h2, h3 _ h1]
      simp

theorem para_mono {C I : Set B} (h : C ⊆ I) : ∀ q ∈ F16.parabolic cs C, q ∈ F16.parabolic cs I := fun q hq =>
  Subgroup.closure_mono (Set.image_mono h) hq

/-- `δ` fixes the branch node. -/
theorem δ_branch (hirr : F16.IsIrreducible M) {I C0 : Set B} {r : ℕ} (hC0 : IsDiagramComponent M I C0) (hD : IsTypeDOn M C0 r)
    {v q0 ν : W} {δ : B → B} (hd : Dec cs I v q0 ν δ) : ∃ b, D1.IsBranch M b ∧ b ∈ C0 ∧ δ b ∈ C0 := by
  obtain ⟨b, hb, a1, h1, a2, h2, a3, h3, h12, h13, h23, e1, e2, e3⟩ := d_branch hD
  have hI := hC0.1
  have inj : ∀ {i j : B}, i ∈ I → j ∈ I → i ≠ j → δ i ≠ δ j := by
    intro i j hi hj h h'
    exact h (by rw [← hd.inv i hi, ← hd.inv j hj, h'])
  have k1 : D1.IsBranch M b := branch_of e1 e2 e3 h12 h13 h23
  have k2 : D1.IsBranch M (δ b) := branch_of (adj_δ hd (hI hb) (hI h1) e1) (adj_δ hd (hI hb) (hI h2) e2) (adj_δ hd (hI hb) (hI h3) e3)
    (inj (hI h1) (hI h2) h12) (inj (hI h1) (hI h3) h13) (inj (hI h2) (hI h3) h23)
  obtain ⟨⟨-, huniq, -, -⟩, -, -⟩ := D1.unitProof_D1 B W M cs hirr
  exact ⟨b, k1, hb, (huniq _ _ k2 k1).symm ▸ hb⟩

theorem val_inner (hirr : F16.IsIrreducible M) {w x : W} {I C0 : Set B} {r : ℕ}
    (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) (hC0 : IsDiagramComponent M I C0) (hD : IsTypeDOn M C0 r)
    {u : W} (hu : u ∈ F16.parabolic cs C0) (huw : ∀ i ∈ C0, rho cs (x⁻¹ * w * x) (simpleRoot i) = rho cs u (simpleRoot i)) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) = movingDet cs w ∧ Even (typeAsum M I) ∧ padicValNat 2 d % 2 = typeAsum M I / 2 % 2 := by
  have hg := good_of_pres cs hP
  obtain ⟨q0, ν, δ, hd⟩ := exists_dec cs hg
  obtain ⟨b, hb, hbC, hδb⟩ := δ_branch cs hirr hC0 hD hd
  obtain ⟨d, h0, h1, h2, h3, -, h5⟩ := main_val cs hirr hg hd hC0 hb hbC hδb
  rw [← asum_eq hirr hC0 hD cs] at h2 h5
  obtain ⟨hr, e, he⟩ := hD
  obtain ⟨m, hm, hm'⟩ := detD cs (comp_cl hC0) hr e he (para_mono cs hC0.1 u hu) false (u := x⁻¹ * w * x)
    (fun j => by simpa using huw j.val j.2) h3
  refine ⟨d, h0, by rw [h1, movingDet_eq cs hP], h2, ?_⟩
  rw [h5 m hm]
  obtain ⟨k, hk⟩ := hm'.2 rfl
  omega

/-- The alternative: -/
theorem val_alt (hirr : F16.IsIrreducible M) {w x : W} {I C0 : Set B} {r : ℕ}
    (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) (hC0 : IsDiagramComponent M I C0) (hD : IsTypeDOn M C0 r) :
    obstruction cs w = 1 ∨ ∃ d : ℕ, 0 < d ∧ (d : ℝ) = movingDet cs w ∧ Even (typeAsum M I) ∧ padicValNat 2 d % 2 ≠ typeAsum M I / 2 % 2 := by
  have hg := good_of_pres cs hP
  obtain ⟨q0, ν, δ, hd⟩ := exists_dec cs hg
  obtain ⟨b, hb, hbC, hδb⟩ := δ_branch cs hirr hC0 hD hd
  obtain ⟨d, h0, h1, h2, h3, h4, h5⟩ := main_val cs hirr hg hd hC0 hb hbC hδb
  rw [← asum_eq hirr hC0 hD cs] at h2 h5
  have hDD := hD
  obtain ⟨hr, e, he⟩ := hD
  have hδC : ∀ i ∈ C0, δ i ∈ C0 := δ_comp hd hC0 (comp_cl hC0) hbC hδb
  let f : C0 → C0 := fun i => ⟨δ i.val, hδC i.val i.2⟩
  have hf : ∀ i, f (f i) = i := fun i => Subtype.ext (hd.inv i.val (hC0.1 i.2))
  let F : Equiv.Perm C0 := ⟨f, f, hf, hf⟩
  let π : Equiv.Perm (Fin r) := (e.symm.trans F).trans e
  have hπ : ∀ k, π k = e (f (e.symm k)) := fun _ => rfl
  have hπL : ∀ i j, dLabel (π i) (π j) = dLabel i j := by
    intro i j
    rw [hπ, hπ, ← he]
    change M (δ (e.symm i).val) (δ (e.symm j).val) = _
    rw [hd.lab _ (hC0.1 (e.symm i).2) _ (hC0.1 (e.symm j).2), he]
    simp
  have hπ2 : ∀ i, π (π i) = i := fun i => by rw [hπ, hπ, Equiv.symm_apply_apply, hf, Equiv.apply_symm_apply]
  obtain ⟨τ, hτ, hcase⟩ := HXP4EGB.symm_d hr π hπL hπ2
  rcases hcase with hid | hfork
  ·
    left
    have hδ : ∀ i ∈ C0, δ i = i := by
      intro i hi
      have h6 := hid (e ⟨i, hi⟩)
      rw [hπ, Equiv.symm_apply_apply] at h6
      exact congrArg Subtype.val (e.injective h6)
    obtain ⟨u, hu, hqu⟩ := proj cs (comp_cl hC0) q0 hd.mem
    rw [obstruction_eq_one_iff]
    obtain ⟨k, hk⟩ := h4
    have hrk : r = 2 * k := by
      have := Nat.card_congr e
      rw [Nat.card_fin] at this
      omega
    refine ⟨x, I, C0, k, hP, hC0, by omega, hrk ▸ hDD, u, hu, fun i hi => ?_⟩
    have h6 : rho cs (x⁻¹ * w * x) (simpleRoot i) = rho cs u (simpleRoot i) := by
      rw [v_simple hd (hC0.1 hi), hδ i hi, hqu _ (simple_mem_E hi)]
    rw [rm cs x u, ← h6, ← rm cs x, show x * (x⁻¹ * w * x) = w * x by group, rm]
  · right
    let e' : C0 ≃ Fin r := e.trans τ
    have he' : ∀ i j : C0, M i.val j.val = dLabel (e' i) (e' j) := fun i j => by
      change _ = dLabel (τ (e i)) (τ (e j))
      rw [hτ, he]
    obtain ⟨m, hm, hm'⟩ := detD cs (comp_cl hC0) hr e' he' hd.mem true (u := x⁻¹ * w * x) (fun j => by
      rw [v_simple hd (hC0.1 j.2)]
      have h6 := hfork (e j)
      rw [hπ, Equiv.symm_apply_apply] at h6
      have h7 : f j = e'.symm (HXP4EGB.fork hr (e' j)) := by
        rw [Equiv.eq_symm_apply]; exact h6
      simp only [ite_true]
      rw [← h7]) h3
    refine ⟨d, h0, by rw [h1, movingDet_eq cs hP], h2, ?_⟩
    rw [h5 m hm]
    have hodd : ¬Even m := fun h => by simpa using hm'.1 h
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega

theorem hasD_of_obstruction {w x : W} {I : Set B} (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) (h : obstruction cs w = 1) :
    HasD M I := by
  obtain ⟨x', I', C', k, hP', hC', -, hD', -⟩ := (obstruction_eq_one_iff cs w).1 h
  obtain ⟨e, he⟩ := diag_iso cs hP' hP
  exact hasD_iso e he ⟨C', 2 * k, hC', hD'⟩

theorem rule (hirr : F16.IsIrreducible M) {w x : W} {I : Set B} (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I)
    (h : HasD M I) : Even (typeAsum M I) ∧ (∃ d : ℕ, 0 < d ∧ (d : ℝ) = movingDet cs w) ∧
      ∀ d : ℕ, (d : ℝ) = movingDet cs w → (obstruction cs w = 1 ↔ padicValNat 2 d % 2 = typeAsum M I / 2 % 2) := by
  obtain ⟨C0, r, hC0, hD⟩ := h
  have hone : obstruction cs w = 1 → ∃ d : ℕ, 0 < d ∧ (d : ℝ) = movingDet cs w ∧ Even (typeAsum M I) ∧ padicValNat 2 d % 2 = typeAsum M I / 2 % 2 := by
    intro h1
    obtain ⟨x', I', C', k, hP', hC', -, hD', u, hu, huw⟩ := (obstruction_eq_one_iff cs w).1 h1
    obtain ⟨e, he⟩ := diag_iso cs hP' hP
    rw [← asum_iso e he]
    refine val_inner cs hirr hP' hC' hD' hu fun i hi => ?_
    have h2 := huw i hi
    rw [rm cs x' u] at h2
    rw [mul_assoc, rm cs x'⁻¹, rm cs w, h2, rinv]
  have uniq : ∀ d d' : ℕ, (d : ℝ) = movingDet cs w → (d' : ℝ) = movingDet cs w → d = d' := fun d d' h1 h2 => by
    exact_mod_cast h1.trans h2.symm
  rcases val_alt cs hirr hP hC0 hD with h1 | ⟨d, h0, h1, h2, h3⟩
  · obtain ⟨d, h0, h2, h3, h4⟩ := hone h1
    refine ⟨h3, ⟨d, h0, h2⟩, fun d' hd' => ?_⟩
    rw [uniq d' d hd' h2]
    exact ⟨fun _ => h4, fun _ => h1⟩
  · refine ⟨h2, ⟨d, h0, h1⟩, fun d' hd' => ?_⟩
    rw [uniq d' d hd' h1]
    refine ⟨fun h4 => ?_, fun h4 => absurd h4 h3⟩
    obtain ⟨d2, -, h5, -, h6⟩ := hone h4
    rw [uniq d d2 h1 h5]
    exact h6

theorem rule_a {w x : W} {I : Set B} (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) (h : ¬HasD M I) : obstruction cs w = 0 := by
  have h1 := obstruction_binary cs w
  rcases h1 with h1 | h1
  · exact h1
  · exact absurd (hasD_of_obstruction cs hP h1) h

theorem branch_types (hirr : F16.IsIrreducible M) {I : Set B} (h : HasD M I) (cs : CoxeterSystem M W) :
    (∃ n, IsTypeD M n) ∨ ∃ n, IsTypeE M n := by
  obtain ⟨C0, r, hC0, hD⟩ := h
  obtain ⟨b, -, hb⟩ := d_isBranch hD
  rcases HXP4EGA.branch_type cs hirr b hb with ⟨h1, h2⟩ | ⟨n, h1, h2, h3⟩
  · exact Or.inl ⟨_, h1, h2⟩
  · exact Or.inr ⟨n, h1, h2, h3⟩

theorem pres_exists (w : W) : ∃ (x : W) (I : Set B), ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I := by
  obtain ⟨x, I, h⟩ := (F73.Fix.fixer_conj_parabolic cs (fixed cs (w ^ 2))).1
  refine ⟨x, I, fun v => ?_⟩
  rw [parabolicClosure_eq_fixer, h, F73.RootApi.mem_map_conj]

theorem residual_eq {w x : W} {I : Set B} (hP : ParabolicPresentation cs (parabolicClosure cs (w ^ 2)) x I) :
    residualRoots cs w = rho cs x '' {a | a ∈ roots cs ∧ a ∈ Submodule.span ℝ (simpleRoot '' I)} := by
  rw [residualRoots_eq_parabolicRoots]
  exact roots_eq cs hP

end

end HXP4EGK

namespace HXP4EGL

open PaperIV P4EBIT F16 HXP4EGE HXP4EGF HXP4EGG HXP4EGI HXP4EGJ HXP4EGK
open scoped Classical

noncomputable section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem cp_split (w : W) : ∃ g : Polynomial ℝ, (rho cs w).charpoly =
    (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (rho cs w).charpoly.rootMultiplicity 1 *
      (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (rho cs w).charpoly.rootMultiplicity (-1) * g ∧ g.eval 1 = movingDet cs w := by
  let f := rho cs w
  let U := moved cs (w ^ 2)
  let K := fixed cs (w ^ 2)
  let P := f.eigenspace 1
  let N := f.eigenspace (-1)
  letI : AddCommGroup ↥U := Submodule.addCommGroup (p := U)
  letI : AddCommGroup ↥P := Submodule.addCommGroup (p := P)
  letI : AddCommGroup ↥N := Submodule.addCommGroup (p := N)
  letI : FiniteDimensional ℝ ↥U := FiniteDimensional.finiteDimensional_submodule U
  letI : FiniteDimensional ℝ ↥P := FiniteDimensional.finiteDimensional_submodule P
  letI : FiniteDimensional ℝ ↥N := FiniteDimensional.finiteDimensional_submodule N
  have hsq : rho cs (w ^ 2) = f ^ 2 := map_pow (F16.CoxeterSystem.geometricRepresentation cs) w 2
  have hK : K = P ⊔ N := by unfold K fixed; rw [hsq, ker_sq_sub_one]
  have horth : ∀ z ∈ K, ∀ y ∈ U, CoxeterMatrix.geometricForm M z y = 0 := by
    intro z hz y hy
    obtain ⟨u, rfl⟩ := hy
    have hz' := (mem_fixed_iff cs (w ^ 2) z).mp hz
    change CoxeterMatrix.geometricForm M z (rho cs (w ^ 2) u - u) = 0
    have hh := F16.Glue.geometricForm_geometricRepresentation cs (w ^ 2) z u
    rw [show F16.CoxeterSystem.geometricRepresentation cs (w ^ 2) z = z from hz'] at hh
    rw [map_sub, hh, sub_self]
  have hdisj : Disjoint K U := by
    rw [Submodule.disjoint_def]
    intro z hz hu
    by_contra hnz
    exact (ne_of_gt (F16.Glue.geometricForm_pos cs z hnz)) (horth z hz z hu)
  have hcomp : IsCompl K U := (Submodule.isCompl_iff_disjoint K U (by
    have h := LinearMap.finrank_range_add_finrank_ker (rho cs (w ^ 2) - 1)
    exact le_of_eq (h.symm.trans (add_comm _ _)))).mpr hdisj
  have hPN : Disjoint P N := by
    rw [disjoint_iff_inf_le]
    exact (eigenspace_one_inf_neg_one f).le
  have hfU : ∀ y ∈ U, f y ∈ U := by
    rintro _ ⟨u, rfl⟩
    refine ⟨f u, ?_⟩
    have he : rho cs (w ^ 2) (f u) = f (rho cs (w ^ 2) u) := by
      rw [hsq]
      change (f ^ 2) (f u) = f ((f ^ 2) u)
      exact DFunLike.congr_fun ((Commute.refl f).pow_left 2).eq u
    change (rho cs (w ^ 2) - 1) (f u) = f ((rho cs (w ^ 2) - 1) u)
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, he]
  let A : Module.End ℝ U := f.restrict hfU
  let join : ((P × N) × U) →ₗ[ℝ] V B := (P.subtype.coprod N.subtype).coprod U.subtype
  have hJoin : Function.Bijective join := by
    constructor
    · apply (LinearMap.ker_eq_bot (f := join)).mp
      apply eq_bot_iff.mpr
      rintro ⟨⟨p, n⟩, u⟩ h
      change (p.val + n.val) + u.val = 0 at h
      have hsum : p.val + n.val = 0 := by
        apply Submodule.disjoint_def.mp hdisj
        · rw [hK]
          exact Submodule.mem_sup.mpr ⟨_, p.property, _, n.property, rfl⟩
        · rw [eq_neg_iff_add_eq_zero.mpr h]
          exact U.neg_mem u.property
      have hp : p.val = 0 := Submodule.disjoint_def.mp hPN _ p.property (by
        rw [eq_neg_iff_add_eq_zero.mpr hsum]; exact N.neg_mem n.property)
      simp only [hsum, zero_add] at h
      have hn : n.val = 0 := by simpa [hp] using hsum
      exact (Submodule.mem_bot ℝ).mpr (Prod.ext (Prod.ext (Subtype.ext hp) (Subtype.ext hn)) (Subtype.ext h))
    · intro z
      have hz : z ∈ K ⊔ U := by rw [hcomp.sup_eq_top]; trivial
      obtain ⟨k, hk, u, hu, rfl⟩ := Submodule.mem_sup.mp hz
      rw [hK] at hk
      obtain ⟨p, hp, n, hn, rfl⟩ := Submodule.mem_sup.mp hk
      exact ⟨((⟨p, hp⟩, ⟨n, hn⟩), ⟨u, hu⟩), rfl⟩
  let E := LinearEquiv.ofBijective join hJoin
  let D := ((1 : Module.End ℝ P).prodMap (-1 : Module.End ℝ N)).prodMap A
  have hfD : E.conj D = f := by
    apply LinearMap.ext
    intro z
    obtain ⟨⟨⟨p, n⟩, u⟩, rfl⟩ := E.surjective z
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
    change p.val + -n.val + f u.val = f (p.val + n.val + u.val)
    rw [map_add, map_add, Module.End.mem_eigenspace_iff.mp p.property,
      Module.End.mem_eigenspace_iff.mp n.property, one_smul, neg_one_smul]
  let i := Module.finrank ℝ P
  let j := Module.finrank ℝ N
  have hminus : (-1 : Module.End ℝ N).charpoly = (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ j := by
    simpa [j, Polynomial.pow_comp, sub_neg_eq_add] using
      LinearMap.charpoly_sub_smul (0 : Module.End ℝ N) (1 : ℝ)
  have hfactor : f.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) ^ i *
      (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ j * A.charpoly := by
    rw [← hfD, E.charpoly_conj]
    change (((1 : Module.End ℝ P).prodMap (-1 : Module.End ℝ N)).prodMap A).charpoly = _
    rw [LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap,
      LinearMap.charpoly_one, hminus, Polynomial.C_1]
  have hEval : A.charpoly.eval 1 = movingDet cs w := by
    rw [LinearMap.eval_charpoly, map_one]
    unfold movingDet
    congr 1
  refine ⟨A.charpoly, ?_, hEval⟩
  rw [← finrank_eigenspace_eq_rootMultiplicity cs w 1, ← finrank_eigenspace_eq_rootMultiplicity cs w (-1)]
  exact hfactor

theorem movingDet_charpoly {u v : W} (h : LinearMap.charpoly (rho cs u) = LinearMap.charpoly (rho cs v)) : movingDet cs u = movingDet cs v := by
  obtain ⟨g, h1, h2⟩ := cp_split cs u
  obtain ⟨g', h3, h4⟩ := cp_split cs v
  rw [h] at h1
  have hne : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (rho cs v).charpoly.rootMultiplicity 1 *
      (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (rho cs v).charpoly.rootMultiplicity (-1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  have h5 : g = g' := mul_left_cancel₀ hne (h1.symm.trans h3)
  rw [← h2, ← h4, h5]

/-- The table of `E_n`. -/
theorem e_table {n : ℕ} (hE : IsTypeE M n) {I C0 : Set B} {r : ℕ} (hC0 : IsDiagramComponent M I C0) (hD : IsTypeDOn M C0 r)
    (evI : Even (Nat.card I)) (evC : Even (Nat.card C0)) :
    (r = 4 ∨ r = 6) ∧ (C0 = I ∨ (n = 8 ∧ r = 4 ∧ ∃ C', IsDiagramComponent M I C' ∧ I = C0 ∪ C' ∧ IsTypeAOn M C' 2)) := by
  obtain ⟨hn6, hn8, e, he⟩ := hE
  have hadj : ∀ i j : B, (F16.coxeterGraph M).Adj i j ↔ (((e i).val + 2 = (e j).val ∧ (e i).val ≤ 1) ∨ ((e j).val + 2 = (e i).val ∧ (e j).val ≤ 1) ∨
      ((e i).val + 1 = (e j).val ∧ 2 ≤ (e i).val) ∨ ((e j).val + 1 = (e i).val ∧ 2 ≤ (e j).val)) := by
    intro i j
    rw [adj_iff, he]
    unfold eLabel
    by_cases h : i = j
    · subst h; simp
    · have h' : e i ≠ e j := fun h' => h (e.injective h')
      have h'' : (e i).val ≠ (e j).val := fun h3 => h' (Fin.ext h3)
      rw [ite_eq_right h']
      split_ifs with h2
      · refine ⟨fun _ => by omega, fun _ => ⟨h, by norm_num⟩⟩
      · refine ⟨fun h3 => absurd rfl h3.2, fun h3 => by omega⟩
  let q : ℕ → Prop := fun k => ∃ i ∈ C0, (e i).val = k
  let p : ℕ → Prop := fun k => ∃ i ∈ I, (e i).val = k
  have inj : ∀ {i j : B}, (e i).val = (e j).val → i = j := fun h => e.injective (Fin.ext h)
  have qm : ∀ i, i ∈ C0 ↔ q (e i).val := fun i => ⟨fun h => ⟨i, h, rfl⟩, fun ⟨j, hj, h⟩ => inj h ▸ hj⟩
  have pm : ∀ i, i ∈ I ↔ p (e i).val := fun i => ⟨fun h => ⟨i, h, rfl⟩, fun ⟨j, hj, h⟩ => inj h ▸ hj⟩
  have qp : ∀ k, q k → p k := fun k ⟨i, hi, h⟩ => ⟨i, hC0.1 hi, h⟩
  have plt : ∀ k, p k → k < n := fun k ⟨i, _, h⟩ => h ▸ (e i).isLt
  have cl : ∀ k l, q k → p l → ((k + 2 = l ∧ k ≤ 1) ∨ (l + 2 = k ∧ l ≤ 1) ∨ (k + 1 = l ∧ 2 ≤ k) ∨ (l + 1 = k ∧ 2 ≤ l)) → q l := by
    rintro k l ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ h
    exact ⟨j, hC0.2.2 i hi j hj ((hadj i j).2 h), rfl⟩

  obtain ⟨b, hb, a1, h1, a2, h2, a3, h3, h12, h13, h23, e1, e2, e3⟩ := d_branch hD
  have e1' := (hadj _ _).1 e1
  have e2' := (hadj _ _).1 e2
  have e3' := (hadj _ _).1 e3
  have n1 : (e a1).val ≠ (e a2).val := fun h => h12 (inj h)
  have n2 : (e a1).val ≠ (e a3).val := fun h => h13 (inj h)
  have n3 : (e a2).val ≠ (e a3).val := fun h => h23 (inj h)
  have hb3 : (e b).val = 3 := by omega
  have q3 : q 3 := ⟨b, hb, hb3⟩
  have three : ∀ k, (k = 1 ∨ k = 2 ∨ k = 4) → q k := by
    intro k hk
    have : (e a1).val = k ∨ (e a2).val = k ∨ (e a3).val = k := by omega
    rcases this with h | h | h
    · exact ⟨a1, h1, h⟩
    · exact ⟨a2, h2, h⟩
    · exact ⟨a3, h3, h⟩
  have q1 := three 1 (by omega)
  have q2 := three 2 (by omega)
  have q4 := three 4 (by omega)

  have cut : ∀ k, 4 ≤ k → ¬p (k + 1) → ∀ l, q l → l ≤ k := by
    rintro k hk hp l ⟨i, hi, rfl⟩
    have hDcl : Cl M I {i | i ∈ I ∧ (e i).val ≤ k} := by
      refine ⟨fun _ h => h.1, fun i hi j hj h => ⟨hj, ?_⟩⟩
      have h4 := (hadj i j).1 h
      have h5 := hi.2
      by_contra h6
      exact hp ⟨j, hj, by omega⟩
    exact (comp_sub hC0 hDcl hb ⟨hC0.1 hb, by omega⟩ hi).2
  -- not both ends
  have ends : ¬(p 0 ∧ p 5) := by
    rintro ⟨p0, p5⟩
    obtain ⟨x0, hx0, f0⟩ := cl 2 0 q2 p0 (by omega)
    obtain ⟨x5, hx5, f5⟩ := cl 4 5 q4 p5 (by omega)
    obtain ⟨x1, hx1, f1⟩ := q1
    obtain ⟨x2, hx2, f2⟩ := q2
    obtain ⟨x4, hx4, f4⟩ := q4
    obtain ⟨hr, f, hf⟩ := hD
    have fadj : ∀ i j (hi : i ∈ C0) (hj : j ∈ C0), (F16.coxeterGraph M).Adj i j → _ := fun i j hi hj h =>
      (HXP4EGB.dLabel_iff (f ⟨i, hi⟩) (f ⟨j, hj⟩)).1 (by
        rw [← hf]
        have h4 := (adj_iff i j).1 h
        have h5 := (hf ⟨i, hi⟩ ⟨j, hj⟩).trans (HXP4EGB.dLabel_eq _ _)
        change M i j = _ at h5
        change M i j = 3
        split_ifs at h5 with c1 c2
        · exact absurd (congrArg Subtype.val (f.injective c1)) h4.1
        · exact h5
        · exact absurd h5 h4.2)
    have fne : ∀ i j (hi : i ∈ C0) (hj : j ∈ C0), (e i).val ≠ (e j).val → (f ⟨i, hi⟩).val ≠ (f ⟨j, hj⟩).val := fun i j hi hj h h' =>
      h (congrArg (fun x => (e x).val) (congrArg Subtype.val (f.injective (Fin.ext h')) : i = j))
    have g1 := fadj b x1 hb hx1 ((hadj _ _).2 (by omega))
    have g2 := fadj b x2 hb hx2 ((hadj _ _).2 (by omega))
    have g4 := fadj b x4 hb hx4 ((hadj _ _).2 (by omega))
    have g0 := fadj x2 x0 hx2 hx0 ((hadj _ _).2 (by omega))
    have g5 := fadj x4 x5 hx4 hx5 ((hadj _ _).2 (by omega))
    have k1 := fne x1 x2 hx1 hx2 (by omega)
    have k2 := fne x1 x4 hx1 hx4 (by omega)
    have k3 := fne x2 x4 hx2 hx4 (by omega)
    have k4 := fne b x0 hb hx0 (by omega)
    have k5 := fne b x5 hb hx5 (by omega)
    have m1 : (f ⟨b, hb⟩).val + 3 = r := by omega
    have m2 : (f ⟨x2, hx2⟩).val + 4 = r := by omega
    have m3 : (f ⟨x4, hx4⟩).val + 4 = r := by omega
    omega
  -- counting
  have count : ∀ (S : Set B) (s : ℕ → Prop), (∀ i, i ∈ S ↔ s (e i).val) → (∀ k, s k → ∃ i ∈ S, (e i).val = k) →
      Nat.card S = ∑ k ∈ Finset.range 8, if s k then 1 else 0 := by
    intro S s hS hs
    rw [← Finset.card_filter, Nat.card_coe_set_eq, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective S (f := fun i => (e i).val) (fun i j h => inj h)]
    congr 1
    ext k
    simp only [Set.mem_image, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by have := (e i).isLt; omega, (hS i).1 hi⟩
    · rintro ⟨-, h⟩
      exact hs k h
  have cC := count C0 q qm (fun k h => h)
  have cI := count I p pm (fun k h => h)
  have hr : Nat.card C0 = r := by
    obtain ⟨-, f, -⟩ := hD
    rw [Nat.card_congr f, Nat.card_fin]
  have p1 := qp 1 q1
  have p2 := qp 2 q2
  have p3 := qp 3 q3
  have p4 := qp 4 q4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, p1, p2, p3, p4, q1, q2, q3, q4, ite_true] at cC cI
  have p8 : ¬p 8 := fun h => by have := plt 8 h; omega
  by_cases p0 : p 0
  · exfalso
    have p5 : ¬p 5 := fun h => ends ⟨p0, h⟩
    have q0 := cl 2 0 q2 p0 (by omega)
    have c := cut 4 le_rfl p5
    have q5 : ¬q 5 := fun h => by have := c 5 h; omega
    have q6 : ¬q 6 := fun h => by have := c 6 h; omega
    have q7 : ¬q 7 := fun h => by have := c 7 h; omega
    simp only [q0, q5, q6, q7, ite_true, ite_false] at cC
    rw [cC] at evC
    revert evC; decide
  · have q0 : ¬q 0 := fun h => p0 (qp 0 h)
    by_cases p5 : p 5
    · have q5 := cl 4 5 q4 p5 (by omega)
      by_cases p6 : p 6
      · have q6 := cl 5 6 q5 p6 (by omega)
        by_cases p7 : p 7
        · exfalso
          have q7 := cl 6 7 q6 p7 (by omega)
          simp only [q0, q5, q6, q7, ite_true, ite_false] at cC
          rw [cC] at evC
          revert evC; decide
        · have q7 : ¬q 7 := fun h => p7 (qp 7 h)
          simp only [q0, q5, q6, q7, ite_true, ite_false] at cC
          refine ⟨Or.inr (by omega), Or.inl (Set.Subset.antisymm hC0.1 fun i hi => ?_)⟩
          have h5 := (pm i).1 hi
          rw [qm]
          have h6 := (e i).isLt
          generalize (e i).val = k at h5 h6
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact absurd h5 p0 | exact absurd h5 p7
      · exfalso
        have c := cut 5 (by omega) p6
        have q6 : ¬q 6 := fun h => by have := c 6 h; omega
        have q7 : ¬q 7 := fun h => by have := c 7 h; omega
        simp only [q0, q5, q6, q7, ite_true, ite_false] at cC
        rw [cC] at evC
        revert evC; decide
    · have c := cut 4 le_rfl p5
      have q5 : ¬q 5 := fun h => by have := c 5 h; omega
      have q6 : ¬q 6 := fun h => by have := c 6 h; omega
      have q7 : ¬q 7 := fun h => by have := c 7 h; omega
      simp only [q0, q5, q6, q7, ite_true, ite_false] at cC
      have hr4 : r = 4 := by omega
      refine ⟨Or.inl hr4, ?_⟩
      by_cases p6 : p 6
      · by_cases p7 : p 7
        · right
          refine ⟨by have := plt 7 p7; omega, hr4, {i | i ∈ I ∧ 6 ≤ (e i).val}, ?_, ?_, ?_⟩
          · obtain ⟨x6, hx6, f6⟩ := p6
            obtain ⟨x7, hx7, f7⟩ := p7
            refine ⟨fun _ h => h.1, ?_, ?_⟩
            · have : Nonempty ({i | i ∈ I ∧ 6 ≤ (e i).val} : Set B) := ⟨⟨x6, hx6, by omega⟩⟩
              refine SimpleGraph.Connected.mk ?_
              rintro ⟨i, hi, hi'⟩ ⟨j, hj, hj'⟩
              by_cases hij : i = j
              · subst hij; exact SimpleGraph.Reachable.refl _
              · refine SimpleGraph.Adj.reachable ?_
                change (F16.coxeterGraph M).Adj i j
                rw [hadj]
                have h5 := (e i).isLt
                have h6 := (e j).isLt
                have h7 : (e i).val ≠ (e j).val := fun h => hij (inj h)
                omega
            · rintro i ⟨hi, hi'⟩ j hj h
              refine ⟨hj, ?_⟩
              have h5 := (hadj i j).1 h
              by_contra h6
              exact p5 ⟨j, hj, by omega⟩
          · ext i
            constructor
            · intro hi
              by_cases h6 : 6 ≤ (e i).val
              · exact Or.inr ⟨hi, h6⟩
              · left
                have h5 := (pm i).1 hi
                rw [qm]
                generalize (e i).val = k at h5 h6
                have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact absurd h5 p0 | exact absurd h5 p5
            · rintro (h | h)
              · exact hC0.1 h
              · exact h.1
          · obtain ⟨x6, hx6, f6⟩ := p6
            obtain ⟨x7, hx7, f7⟩ := p7
            let g : ({i | i ∈ I ∧ 6 ≤ (e i).val} : Set B) → Fin 2 := fun i => ⟨(e i.val).val - 6, by have := (e i.val).isLt; omega⟩
            have hgi : Function.Injective g := by
              intro i j h
              have h5 := congrArg Fin.val h
              have h6 := i.2.2
              have h7 := j.2.2
              simp only [g] at h5
              exact Subtype.ext (inj (by omega))
            have hgs : Function.Surjective g := by
              intro k
              have := k.isLt
              rcases (show k.val = 0 ∨ k.val = 1 by omega) with h | h
              · exact ⟨⟨x6, hx6, by omega⟩, Fin.ext (by simp only [g]; omega)⟩
              · exact ⟨⟨x7, hx7, by omega⟩, Fin.ext (by simp only [g]; omega)⟩
            refine ⟨by norm_num, Equiv.ofBijective g ⟨hgi, hgs⟩, fun i j => ?_⟩
            change M i.val j.val = aLabel (g i) (g j)
            by_cases hij : i = j
            · subst hij; rw [M.diagonal]; simp [aLabel]
            · have h5 : g i ≠ g j := fun h => hij (hgi h)
              have h5' : (g i).val ≠ (g j).val := fun h => h5 (Fin.ext h)
              have h8 : (e i.val).val ≠ (e j.val).val := fun h => hij (Subtype.ext (inj h))
              have h6 := i.2.2
              have h7 := j.2.2
              have h9 := (e i.val).isLt
              have h10 := (e j.val).isLt
              unfold aLabel
              rw [ite_eq_right h5, he]
              unfold eLabel
              rw [ite_eq_right (fun h => h8 (congrArg Fin.val h))]
              simp only [g] at h5' ⊢
              rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · exfalso
          simp only [p0, p5, p6, p7, ite_true, ite_false] at cI
          rw [cI] at evI
          revert evI; decide
      · by_cases p7 : p 7
        · exfalso
          simp only [p0, p5, p6, p7, ite_true, ite_false] at cI
          rw [cI] at evI
          revert evI; decide
        · left
          refine Set.Subset.antisymm hC0.1 fun i hi => ?_
          have h5 := (pm i).1 hi
          rw [qm]
          have h6 := (e i).isLt
          generalize (e i).val = k at h5 h6
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | assumption | exact absurd h5 p0 | exact absurd h5 p5 | exact absurd h5 p6 | exact absurd h5 p7

theorem not_type_empty {I C0 : Set B} {r : ℕ} (hC0 : IsDiagramComponent M I C0) (h : C0 = I) : (comps M I).erase C0 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro C hC
  rw [Finset.mem_erase, mem_comps] at hC
  obtain ⟨x, hx⟩ := comp_nonempty hC.2
  exact hC.1 (comp_eq hC.2 hC0 hx (h ▸ hC.2.1 hx))

/-- The sum over the type `A` components is 0 in type `E_n`. -/
theorem asum_e (hirr : F16.IsIrreducible M) {n : ℕ} {I C0 : Set B} {r : ℕ} (hC0 : IsDiagramComponent M I C0) (hD : IsTypeDOn M C0 r)
    (h : C0 = I ∨ (n = 8 ∧ r = 4 ∧ ∃ C', IsDiagramComponent M I C' ∧ I = C0 ∪ C' ∧ IsTypeAOn M C' 2)) (cs : CoxeterSystem M W) :
    typeAsum M I = 0 := by
  rw [asum_eq hirr hC0 hD cs]
  rcases h with h | ⟨-, -, C', hC', hI, -, f, -⟩
  · rw [not_type_empty (r := r) hC0 h, Finset.sum_empty]
  · refine Finset.sum_eq_zero fun C hC => ?_
    rw [Finset.mem_erase, mem_comps] at hC
    obtain ⟨x, hx⟩ := comp_nonempty hC.2
    have h1 : x ∈ C0 ∪ C' := hI ▸ hC.2.1 hx
    rcases h1 with h1 | h1
    · exact absurd (comp_eq hC.2 hC0 hx h1) hC.1
    · rw [comp_eq hC.2 hC' hx h1, Nat.card_congr f, Nat.card_fin]
      apply padicValNat.eq_zero_of_not_dvd
      norm_num

theorem main : UNIT_P4EBIT := by
  intro B W _ _ _ M cs hirr
  refine ⟨fun w => ⟨pres_exists cs w, fun x I hP => ?_⟩, fun u v hcp ht => ?_⟩
  · refine ⟨residual_eq cs hP, fun h => ⟨branch_types hirr h cs, (rule cs hirr hP h).2.1⟩, rule_a cs hP, fun h =>
      ⟨(rule cs hirr hP h).1, (rule cs hirr hP h).2.2⟩, fun n hE => ?_⟩
    have evI : Even (Nat.card I) := by
      have h1 := parabolicRank_eq_card_presentation cs hP
      change Module.finrank ℝ (Submodule.span ℝ (parabolicRoots cs w)) = Nat.card I at h1
      rw [parabolicRank_eq_twice_nonrealPairs] at h1
      exact ⟨nonrealPairs cs w, by omega⟩
    have tab : ∀ C j, IsDiagramComponent M I C → IsTypeDOn M C j → (j = 4 ∨ j = 6) ∧
        (C = I ∨ (n = 8 ∧ j = 4 ∧ ∃ C', IsDiagramComponent M I C' ∧ I = C ∪ C' ∧ IsTypeAOn M C' 2)) := by
      intro C j hC hD
      have hg := good_of_pres cs hP
      obtain ⟨q0, ν, δ, hd⟩ := exists_dec cs hg
      obtain ⟨b, hb, hbC, hδb⟩ := δ_branch cs hirr hC hD hd
      obtain ⟨-, -, -, -, -, evC, -⟩ := main_val cs hirr hg hd hC hb hbC hδb
      exact e_table hE hC hD evI evC
    have hzero : HasD M I → typeAsum M I = 0 := by
      rintro ⟨C, j, hC, hD⟩
      exact asum_e hirr (n := n) hC hD (tab C j hC hD).2 cs
    refine ⟨fun C j hC hD => (tab C j hC hD).1, fun h => ⟨?_, by rw [hzero h]⟩, fun d hd => ?_⟩
    · obtain ⟨C, j, hC, hD⟩ := h
      obtain ⟨h1, h2⟩ := tab C j hC hD
      rcases h2 with rfl | ⟨hn, rfl, C', hC', hI, hA⟩
      · rcases h1 with rfl | rfl
        · exact Or.inl hD
        · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr ⟨hn, C, C', hC, hC', hI, hD, hA⟩)
    · constructor
      · intro h1
        have h2 := hasD_of_obstruction cs hP h1
        have h3 := ((rule cs hirr hP h2).2.2 d hd).1 h1
        rw [hzero h2] at h3
        obtain ⟨C, j, hC, hD⟩ := h2
        refine ⟨⟨C, hC, ?_⟩, by rw [Nat.even_iff]; exact h3⟩
        rcases (tab C j hC hD).1 with rfl | rfl
        · exact Or.inl hD
        · exact Or.inr hD
      · rintro ⟨⟨C, hC, hD⟩, h1⟩
        have h2 : HasD M I := by
          rcases hD with hD | hD
          · exact ⟨C, 4, hC, hD⟩
          · exact ⟨C, 6, hC, hD⟩
        rw [(rule cs hirr hP h2).2.2 d hd, hzero h2]
        rw [Nat.even_iff] at h1
        exact h1
  · have hdet := movingDet_charpoly cs hcp
    have ht' := ht
    obtain ⟨x, y, I, J, e, hu, hv, he⟩ := ht
    have hob : obstruction cs u = obstruction cs v := by
      by_cases h : HasD M I
      · have h' := hasD_iso e he h
        obtain ⟨-, ⟨d, -, hd⟩, r1⟩ := rule cs hirr hu h
        obtain ⟨-, -, r2⟩ := rule cs hirr hv h'
        have h1 := r1 d hd
        have h2 := r2 d (hd.trans hdet)
        rw [asum_iso e he, ← h2] at h1
        have b1 := obstruction_binary cs u
        have b2 := obstruction_binary cs v
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at b1 b2
        omega
      · have h' : ¬HasD M J := fun h' => h (hasD_iso e.symm (he_symm e he) h')
        rw [rule_a cs hu h, rule_a cs hv h']
    refine ⟨hob, fun hn χ F => ?_⟩
    have h1 := (PaperIV.main.1 B W cs χ hirr hn).1.1
    rw [h1 u F, h1 v F, hob, nonrealPairs_eq_of_sameClosureType cs ht']

end

end HXP4EGL

theorem P4EBIT.unitProof_P4EBIT : P4EBIT.UNIT_P4EBIT := HXP4EGL.main
