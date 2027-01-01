/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7fkb
public import Library.Steps.P1t63
public import Library.Steps.P1sec2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P1T64

open F1 F16 FUSS P1OF

open Classical in
/-- `col_C(a)`: the number of the partners `l < a` of `a`, a partner being a label `l ≠ a` such that `(C ∖ a) ∪ l` is a cluster. -/
noncomputable def col {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (a : (B →₀ ℝ) × ℕ) : ℕ :=
  ((labelsM cs m).filter fun l => l ≠ a ∧ IsCl χ m (insert l (C.erase a)) ∧ ρ l < ρ a).card

open Classical in

noncomputable def Ceq {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (k : ℕ) : Finset ((B →₀ ℝ) × ℕ) :=
  C.filter fun a => col χ m ρ C a = k

open Classical in

noncomputable def Cge {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (k : ℕ) : Finset ((B →₀ ℝ) × ℕ) :=
  C.filter fun a => k ≤ col χ m ρ C a

/-- `δ_k(C) = u(C_{=k})`, `u(S)` the product of the reflections of the labels of `S` in increasing order. -/
noncomputable def del {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (k : ℕ) : W :=
  P1L61.uf cs ρ (Ceq χ m ρ C k)

/-- `x ≤_T y`: `ℓ_T(x) + ℓ_T(x⁻¹ y) = ℓ_T(y)`. -/
def leT {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x y : W) : Prop :=
  F9.reflLength cs x + F9.reflLength cs (x⁻¹ * y) = F9.reflLength cs y

/-- The multichains `π_1 ≤_T π_2 ≤_T ⋯ ≤_T π_m ≤_T γ` in `W` (the entry of index `i : Fin m` is `π_{i+1}`). -/
def multichains {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (m : ℕ) : Set (Fin m → W) :=
  {w | (∀ i j : Fin m, i ≤ j → leT cs (w i) (w j)) ∧ ∀ i, leT cs (w i) (P1L61.gam χ)}

/-- `N_m(π)`: the number of the multichains with first term `π_1 = π`. -/
noncomputable def Nm {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (m : ℕ) (π : W) : ℕ :=
  {w | w ∈ multichains cs χ m ∧ ∀ i : Fin m, (i : ℕ) = 0 → w i = π}.ncard

open Classical in
/-- `π ∈ NC` is `leT cs π γ`. -/
def THM64 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      (∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C →
        -- (a) the commutation, the factorisation of `u(C_{≥k})`, and the delta sequence of `γ`
        (∀ a ∈ C, ∀ b ∈ C, ρ a < ρ b → col χ m ρ C b < col χ m ρ C a →
          rootRefl cs a.1 * rootRefl cs b.1 = rootRefl cs b.1 * rootRefl cs a.1) ∧
        (∀ k ≤ m, P1L61.uf cs ρ (Cge χ m ρ C k) = ((List.range' k (m + 1 - k)).map (del χ m ρ C)).prod) ∧
        ((List.range (m + 1)).map (del χ m ρ C)).prod = P1L61.gam χ ∧
        ∑ k ∈ Finset.range (m + 1), F9.reflLength cs (del χ m ρ C k) = Fintype.card B ∧
        -- (b), second half: `π_1(C) = π(C) = u(C ∖ D(C))`
        P1L61.gam χ * (P1L61.uf cs ρ (Cge χ m ρ C 1))⁻¹ = P1T63.piC cs χ m ρ C ∧
        P1T63.piC cs χ m ρ C = P1L61.uf cs ρ (C \ Dset χ m ρ C)) ∧
      -- (b) `C ↦ (π_1(C), …, π_m(C))`, `π_k(C) = γ u(C_{≥k})⁻¹`, is a bijection onto the multichains
      Set.BijOn (fun (C : Finset ((B →₀ ℝ) × ℕ)) (i : Fin m) => P1L61.gam χ * (P1L61.uf cs ρ (Cge χ m ρ C ((i : ℕ) + 1)))⁻¹)
        {C | IsCl χ m C} (multichains cs χ m) ∧
      -- (c) `φ_m(π) = N_m(π)` on `NC`, the formula for the `h`-polynomial, and the case `m = 1`
      (∀ π : W, leT cs π (P1L61.gam χ) → P1T63.phi cs χ m ρ π = Nm cs χ m π) ∧
      P1OD3.hX (cpfL cs χ m) (Fintype.card B) =
        ∑ π ∈ Finset.univ.filter (fun π : W => leT cs π (P1L61.gam χ)), (Nm cs χ m π : Polynomial ℤ) *
          (Polynomial.X ^ (Fintype.card B - F9.reflLength cs π) *
            ((P1T63.idx cs (PRINTBR.fixSp cs π) : Polynomial ℤ) * P1H12.DesX cs (PRINTBR.fixSp cs π))) ∧
      (m = 1 → Set.BijOn (P1T63.piC cs χ m ρ) {C | IsCl χ m C} {π | leT cs π (P1L61.gam χ)})

/-- Theorem 6.4 of the earlier paper on shellings. -/
def UNIT_P1T64 : Prop := THM64

end P1T64

namespace HXP1T64Aux

open F1 F16 FUSS P1OF P1T64
open HXP1SEC2Aux (memf memi face_iff face_sub u_product)
open private degree ordered_degree wall_symm from Library.Steps.Propertyi

section Order

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Two lists with the same members, both strictly increasing for `ρ`, are equal. -/
theorem sorted_unique {A : Type} (ρ : A → ℕ) {l l' : List A} (h : l.Pairwise (fun a b => ρ a < ρ b))
    (h' : l'.Pairwise (fun a b => ρ a < ρ b)) (hm : ∀ a, a ∈ l ↔ a ∈ l') : l = l' := by
  have hn : l.Nodup := h.imp (fun {a b} hab e => (e ▸ hab).false)
  have hn' : l'.Nodup := h'.imp (fun {a b} hab e => (e ▸ hab).false)
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup hn hn').mpr hm
  exact hp.eq_of_pairwise (fun a b _ _ hab hba => (lt_asymm hab hba).elim) h h'

/-- The increasing list of a finite set of labels. -/
theorem ordList {A : Type} (f : Finset A) (ρ : A → ℕ) (hinj : Set.InjOn ρ (↑f : Set A)) :
    (∀ a, a ∈ f.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b)) ↔ a ∈ f) ∧
      (f.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b))).Pairwise (fun a b => ρ a < ρ b) := by
  set l := f.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b)) with hl
  have hp : l.Perm f.toList := List.mergeSort_perm _ _
  have hm : ∀ a, a ∈ l ↔ a ∈ f := fun a => hp.mem_iff.trans Finset.mem_toList
  have hn : l.Nodup := hp.nodup_iff.mpr f.nodup_toList
  have ho : l.Pairwise (fun a b => ρ a ≤ ρ b) := by
    have h := List.pairwise_mergeSort (le := fun a b : A => decide (ρ a ≤ ρ b))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) f.toList
    exact h.imp (fun {a b} h => by simpa using h)
  refine ⟨hm, ?_⟩
  refine (ho.and hn).imp_of_mem ?_
  rintro a b ha hb ⟨h1, h2⟩
  refine lt_of_le_of_ne h1 fun e => h2 ?_
  exact hinj (Finset.mem_coe.mpr ((hm a).mp ha)) (Finset.mem_coe.mpr ((hm b).mp hb)) e

/-- `u(S ∪ {x}) = u(S) r_x` when `x` is after every label of `S`. -/
theorem uf_insert_last {ρ : (B →₀ ℝ) × ℕ → ℕ} {S T : Finset ((B →₀ ℝ) × ℕ)} {x : (B →₀ ℝ) × ℕ}
    (hT : ∀ y, y ∈ T ↔ y = x ∨ y ∈ S) (hinj : Set.InjOn ρ (↑T : Set ((B →₀ ℝ) × ℕ))) (hx : ∀ y ∈ S, ρ y < ρ x) :
    P1L61.uf cs ρ T = P1L61.uf cs ρ S * rootRefl cs x.1 := by
  have hinjS : Set.InjOn ρ (↑S : Set ((B →₀ ℝ) × ℕ)) :=
    hinj.mono fun y hy => Finset.mem_coe.mpr ((hT y).mpr (Or.inr (Finset.mem_coe.mp hy)))
  obtain ⟨m1, o1⟩ := ordList T ρ hinj
  obtain ⟨m2, o2⟩ := ordList S ρ hinjS
  have h : T.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b)) = S.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b)) ++ [x] := by
    refine sorted_unique ρ o1 ?_ ?_
    · refine List.pairwise_append.mpr ⟨o2, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      exact hb ▸ hx a ((m2 a).mp ha)
    · intro a
      rw [m1, hT, List.mem_append, m2, List.mem_singleton]
      exact or_comm
  unfold P1L61.uf
  rw [h, List.map_append, List.prod_append]
  simp

theorem uf_empty {ρ : (B →₀ ℝ) × ℕ → ℕ} : P1L61.uf cs ρ ∅ = 1 := by
  unfold P1L61.uf
  simp

theorem uf_commute {ρ : (B →₀ ℝ) × ℕ → ℕ} {S : Finset ((B →₀ ℝ) × ℕ)} {g : W}
    (h : ∀ a ∈ S, Commute (rootRefl cs a.1) g) : Commute (P1L61.uf cs ρ S) g := by
  unfold P1L61.uf
  refine Commute.list_prod_left _ _ fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  exact h a (Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp ha))

/-- The splitting lemma: if every label of `S₂` commutes with the later labels of `S₁`, then `u(S₁ ∪ S₂) = u(S₁) u(S₂)`. -/
theorem uf_split {ρ : (B →₀ ℝ) × ℕ → ℕ} (n : ℕ) : ∀ {S S₁ S₂ : Finset ((B →₀ ℝ) × ℕ)}, S.card = n →
    Set.InjOn ρ (↑S : Set ((B →₀ ℝ) × ℕ)) → (∀ y, y ∈ S ↔ y ∈ S₁ ∨ y ∈ S₂) → (∀ y ∈ S₁, y ∉ S₂) →
    (∀ a ∈ S₂, ∀ b ∈ S₁, ρ a < ρ b → Commute (rootRefl cs a.1) (rootRefl cs b.1)) →
    P1L61.uf cs ρ S = P1L61.uf cs ρ S₁ * P1L61.uf cs ρ S₂ := by
  classical
  induction n with
  | zero =>
    intro S S₁ S₂ hn _ hS _ _
    have h0 : S = ∅ := Finset.card_eq_zero.mp hn
    subst h0
    have h1 : S₁ = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => Finset.notMem_empty y ((hS y).mpr (Or.inl hy))
    have h2 : S₂ = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => Finset.notMem_empty y ((hS y).mpr (Or.inr hy))
    rw [h1, h2, uf_empty, one_mul]
  | succ n ih =>
    intro S S₁ S₂ hn hinj hS hdis hcomm
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image S ρ hne
    have hlt : ∀ y ∈ S, y ≠ x → ρ y < ρ x := fun y hy hyx =>
      lt_of_le_of_ne (hmax y hy) fun e => hyx (hinj (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hxS) e)
    have hcard : (S.erase x).card = n := by rw [Finset.card_erase_of_mem hxS, hn]; rfl
    have hinj' : Set.InjOn ρ (↑(S.erase x) : Set ((B →₀ ℝ) × ℕ)) :=
      hinj.mono fun y hy => Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hy))
    have hs1 : Set.InjOn ρ (↑S₁ : Set ((B →₀ ℝ) × ℕ)) :=
      hinj.mono fun y hy => Finset.mem_coe.mpr ((hS y).mpr (Or.inl (Finset.mem_coe.mp hy)))
    have hs2 : Set.InjOn ρ (↑S₂ : Set ((B →₀ ℝ) × ℕ)) :=
      hinj.mono fun y hy => Finset.mem_coe.mpr ((hS y).mpr (Or.inr (Finset.mem_coe.mp hy)))
    have hmemS : ∀ y, y ∈ S ↔ y = x ∨ y ∈ S.erase x := by
      intro y
      by_cases h : y = x
      · simp [h, hxS]
      · simp [h]
    have eS : P1L61.uf cs ρ S = P1L61.uf cs ρ (S.erase x) * rootRefl cs x.1 :=
      uf_insert_last hmemS hinj fun y hy => hlt y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
    rcases (hS x).mp hxS with hx | hx
    · -- the last label is in `S₁`: it commutes with all of `S₂`
      have hx2 : x ∉ S₂ := hdis x hx
      have e1 : P1L61.uf cs ρ S₁ = P1L61.uf cs ρ (S₁.erase x) * rootRefl cs x.1 := by
        refine uf_insert_last (fun y => ?_) hs1 fun y hy =>
          hlt y ((hS y).mpr (Or.inl (Finset.mem_of_mem_erase hy))) (Finset.ne_of_mem_erase hy)
        by_cases h : y = x
        · simp [h, hx]
        · simp [h]
      have hrec := ih (S := S.erase x) (S₁ := S₁.erase x) (S₂ := S₂) hcard hinj'
        (fun y => by
          by_cases h : y = x
          · simp [h, hx2]
          · simp [h, hS y])
        (fun y hy => hdis y (Finset.mem_of_mem_erase hy))
        (fun a ha b hb => hcomm a ha b (Finset.mem_of_mem_erase hb))
      have hc : Commute (P1L61.uf cs ρ S₂) (rootRefl cs x.1) :=
        uf_commute fun a ha => hcomm a ha x hx (hlt a ((hS a).mpr (Or.inr ha)) fun e => hx2 (e ▸ ha))
      rw [eS, hrec, e1, mul_assoc, hc.eq, ← mul_assoc]
    · have hx1 : x ∉ S₁ := fun h => hdis x h hx
      have e2 : P1L61.uf cs ρ S₂ = P1L61.uf cs ρ (S₂.erase x) * rootRefl cs x.1 := by
        refine uf_insert_last (fun y => ?_) hs2 fun y hy =>
          hlt y ((hS y).mpr (Or.inr (Finset.mem_of_mem_erase hy))) (Finset.ne_of_mem_erase hy)
        by_cases h : y = x
        · simp [h, hx]
        · simp [h]
      have hrec := ih (S := S.erase x) (S₁ := S₁) (S₂ := S₂.erase x) hcard hinj'
        (fun y => by
          by_cases h : y = x
          · simp [h, hx1]
          · simp [h, hS y])
        (fun y hy h => hdis y hy (Finset.mem_of_mem_erase h))
        (fun a ha b hb => hcomm a (Finset.mem_of_mem_erase ha) b hb)
      rw [eS, hrec, e2, mul_assoc]

end Order

section Fibres

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem col_eq_degC (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (C : Finset ((B →₀ ℝ) × ℕ)) (a : (B →₀ ℝ) × ℕ) :
    col χ m ρ C a = P7P28.degC (F18.CoxFactor.mk B M W cs χ hirr) m ρ C a := by
  unfold col P7P28.degC
  congr 1
  ext l
  rw [memf, memf]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by convert h3, h4⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun e => (e ▸ h3).false, by convert h2, h3⟩

theorem mem_Cge {χ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} {C : Finset ((B →₀ ℝ) × ℕ)} {k : ℕ}
    {a : (B →₀ ℝ) × ℕ} : a ∈ Cge χ m ρ C k ↔ a ∈ C ∧ k ≤ col χ m ρ C a := by
  unfold Cge
  rw [memf]

theorem mem_Ceq {χ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} {C : Finset ((B →₀ ℝ) × ℕ)} {k : ℕ}
    {a : (B →₀ ℝ) × ℕ} : a ∈ Ceq χ m ρ C k ↔ a ∈ C ∧ col χ m ρ C a = k := by
  unfold Ceq
  rw [memf]

theorem Cge_eq_Dge (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (C : Finset ((B →₀ ℝ) × ℕ)) (k : ℕ) : Cge χ m ρ C k = P7P28.Dge (F18.CoxFactor.mk B M W cs χ hirr) m ρ C k := by
  ext a
  rw [mem_Cge, col_eq_degC hirr]
  unfold P7P28.Dge
  rw [memf]

theorem col_le (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ C) :
    col χ m ρ C a ≤ m := by
  rw [col_eq_degC hirr, ordered_degree (F18.CoxFactor.mk B M W cs χ hirr) hm hρ hC ha]
  exact HXP7FKBAux.degree_le χ hirr hm hC ha

/-- (a), the commutation. -/
theorem commute_desc (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ C) (hb : b ∈ C)
    (hab : ρ a < ρ b) (hd : col χ m ρ C b < col χ m ρ C a) : Commute (rootRefl cs a.1) (rootRefl cs b.1) := by
  have h1 : P1L42.E χ a.1 b.1 = 0 := HXP1L61Aux.face_pairing cs hirr χ m hm ρ hρ hC.1 a ha b hb hab
  rw [col_eq_degC hirr, col_eq_degC hirr, ordered_degree (F18.CoxFactor.mk B M W cs χ hirr) hm hρ hC ha,
    ordered_degree (F18.CoxFactor.mk B M W cs χ hirr) hm hρ hC hb] at hd
  have h2 : P1L42.E χ b.1 a.1 = 0 := HXP7FKBAux.form_low_high χ hirr hm hC hb ha hd
  have hsub := face_sub hC.1
  refine F48.RootApi.commute_rootRefl_of_orthogonal cs (HXP1L24EAux.label_root cs (hsub ha))
    (HXP1L24EAux.label_root cs (hsub hb)) ?_
  rw [← wall_symm χ a.1 b.1, h1, h2, add_zero]

theorem inj_sub {χ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C S : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) (hS : S ⊆ C) :
    Set.InjOn ρ (↑S : Set ((B →₀ ℝ) × ℕ)) :=
  hρ.1.mono fun y hy => Finset.mem_coe.mpr (face_sub hC.1 (hS (Finset.mem_coe.mp hy)))

/-- `u(C_{≥k}) = δ_k(C) u(C_{≥k+1})`. -/
theorem step_split (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) (k : ℕ) :
    P1L61.uf cs ρ (Cge χ m ρ C k) = del χ m ρ C k * P1L61.uf cs ρ (Cge χ m ρ C (k + 1)) := by
  refine uf_split _ rfl (inj_sub hρ hC fun y hy => (mem_Cge.mp hy).1) (fun y => ?_) (fun y hy h => ?_) fun a ha b hb hab => ?_
  · rw [mem_Cge, mem_Ceq, mem_Cge]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge k (col χ m ρ C y) with h | h
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl ⟨h1, le_antisymm h h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.ge⟩
      · exact ⟨h1, by omega⟩
  · have h1 := (mem_Ceq.mp hy).2
    have h2 := (mem_Cge.mp h).2
    omega
  · obtain ⟨a1, a2⟩ := mem_Cge.mp ha
    obtain ⟨b1, b2⟩ := mem_Ceq.mp hb
    exact commute_desc hirr hm hρ hC a1 b1 hab (by omega)

theorem Cge_top (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) : Cge χ m ρ C (m + 1) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨h1, h2⟩ := mem_Cge.mp ha
    have := col_le hirr hm hρ hC h1
    omega

theorem Cge_zero {χ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} {C : Finset ((B →₀ ℝ) × ℕ)} : Cge χ m ρ C 0 = C := by
  ext a
  rw [mem_Cge]
  exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_le _⟩⟩

/-- The factorisation of `u(C_{≥k})`. -/
theorem factor (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) (d : ℕ) : ∀ k, k + d = m + 1 →
    P1L61.uf cs ρ (Cge χ m ρ C k) = ((List.range' k d).map (del χ m ρ C)).prod := by
  induction d with
  | zero =>
    intro k hk
    have : k = m + 1 := by omega
    subst this
    rw [Cge_top hirr hm hρ hC, uf_empty]
    simp
  | succ d ih =>
    intro k hk
    rw [step_split hirr hm hρ hC k, ih (k + 1) (by omega), List.range'_succ, List.map_cons, List.prod_cons]

theorem len_del (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) (k : ℕ) :
    F9.reflLength cs (del χ m ρ C k) = (Ceq χ m ρ C k).card := by
  have hf : Ceq χ m ρ C k ∈ gammaP χ m := by
    obtain ⟨h1, h2⟩ := face_iff.mp hC.1
    have hsub : Ceq χ m ρ C k ⊆ C := fun a ha => (mem_Ceq.mp ha).1
    exact face_iff.mpr ⟨hsub.trans h1, fun a ha b hb => h2 a (hsub ha) b (hsub hb)⟩
  exact (u_product hirr χ m hm hρ hf).2.1

theorem piC_eq (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) : Cge χ m ρ C 1 = Dset χ m ρ C := by
  rw [Cge_eq_Dge hirr]
  exact (P7FKB.unitProof_P7FKB (F18.CoxFactor.mk B M W cs χ hirr) m hm ρ hρ).2.1 C hC

theorem chains_eq (χ : Bicolouring cs) (m : ℕ) : P1PF.chainsNC cs (P1T51B.swapC χ) m = multichains cs χ m := by
  have hg : PRINTBR.coxC (P1T51B.swapC χ) = P1L61.gam χ := by
    unfold PRINTBR.coxC P1L61.gam
    rw [HXP1T51BAux.Half.swap_prod, HXP1T51BAux.Half.swap_prod]
    rfl
  ext w
  unfold P1PF.chainsNC multichains PRINTBR.NC
  simp only [Set.mem_ofPred_eq, hg]
  exact and_comm

/-- (b), the bijection. -/
theorem bij (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) :
    Set.BijOn (fun (C : Finset ((B →₀ ℝ) × ℕ)) (i : Fin m) => P1L61.gam χ * (P1L61.uf cs ρ (Cge χ m ρ C ((i : ℕ) + 1)))⁻¹)
      {C | IsCl χ m C} (multichains cs χ m) := by
  have h := (P7FKB.unitProof_P7FKB (F18.CoxFactor.mk B M W cs χ hirr) m hm ρ hρ).2.2.2.1
  have h' : Set.BijOn (P7FKB.FK (F18.CoxFactor.mk B M W cs χ hirr) m ρ) {C | IsCl χ m C} (multichains cs χ m) := by
    rw [← chains_eq]
    exact h
  refine h'.congr fun C hC => ?_
  funext i
  change P1L61.gam χ * (P1L61.uf cs ρ (P7P28.Dge (F18.CoxFactor.mk B M W cs χ hirr) m ρ C ((i : ℕ) + 1)))⁻¹ = _
  rw [← Cge_eq_Dge hirr]

theorem phi_eq (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) (π : W) : P1T63.phi cs χ m ρ π = Nm cs χ m π := by
  have hb := bij (cs := cs) hirr hm hρ
  have h1 : P1T63.phi cs χ m ρ π = {C | IsCl χ m C ∧ P1T63.piC cs χ m ρ C = π}.ncard := by
    unfold P1T63.phi
    rw [← Set.ncard_coe_finset]
    congr 1
    ext C
    rw [Finset.mem_coe, memf]
    exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩
  rw [h1]
  unfold Nm
  have hfirst : ∀ C, IsCl χ m C → ∀ i : Fin m, (i : ℕ) = 0 →
      P1L61.gam χ * (P1L61.uf cs ρ (Cge χ m ρ C ((i : ℕ) + 1)))⁻¹ = P1T63.piC cs χ m ρ C := by
    intro C hC i hi
    rw [hi, zero_add, piC_eq hirr hm hρ hC]
    rfl
  refine Set.ncard_congr (fun C _ (i : Fin m) => P1L61.gam χ * (P1L61.uf cs ρ (Cge χ m ρ C ((i : ℕ) + 1)))⁻¹) ?_ ?_ ?_
  · rintro C ⟨hC, hπ⟩
    exact ⟨hb.mapsTo hC, fun i hi => (hfirst C hC i hi).trans hπ⟩
  · rintro C K ⟨hC, -⟩ ⟨hK, -⟩ h
    exact hb.injOn hC hK h
  · rintro w ⟨hw, h0⟩
    obtain ⟨C, hC, rfl⟩ := hb.surjOn hw
    exact ⟨C, ⟨hC, (hfirst C hC ⟨0, hm⟩ rfl).symm.trans (h0 ⟨0, hm⟩ rfl)⟩, rfl⟩

end Fibres

theorem thm64 : THM64 := by
  classical
  intro B W _ _ M _ _ _ cs hirr χ m hm ρ hρ
  have hb := bij (cs := cs) hirr hm hρ
  refine ⟨fun C hC => ?_, hb, fun π _ => phi_eq hirr hm hρ π, ?_, ?_⟩
  · have hu : P1L61.uf cs ρ C = P1L61.gam χ := (P1L61.unitProof_P1L61 B W M cs hirr χ m hm ρ hρ C hC.1).2 hC
    have hD := piC_eq (cs := cs) hirr hm hρ hC
    refine ⟨fun a ha b hb hab hd => commute_desc hirr hm hρ hC ha hb hab hd,
      fun k hk => factor hirr hm hρ hC (m + 1 - k) k (by omega), ?_, ?_, by rw [hD]; rfl, ?_⟩
    · have h := factor hirr hm hρ hC (m + 1) 0 (by omega)
      rw [Cge_zero, hu] at h
      rw [List.range_eq_range']
      exact h.symm
    · rw [Finset.sum_congr rfl fun k _ => len_del hirr hm hρ hC k]
      rw [← hC.2]
      have := Finset.card_eq_sum_card_fiberwise (s := C) (t := Finset.range (m + 1)) (f := col χ m ρ C)
        (fun a ha => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (col_le hirr hm hρ hC (Finset.mem_coe.mp ha)))))
      rw [this]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
    · have h := step_split hirr hm hρ hC 0
      rw [Cge_zero, hu, zero_add, hD] at h
      have hC0 : Ceq χ m ρ C 0 = C \ Dset χ m ρ C := by
        ext a
        rw [mem_Ceq, Finset.mem_sdiff, ← hD, mem_Cge]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun h3 => by omega⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_contra h3
          exact h2 ⟨h1, Nat.one_le_iff_ne_zero.mpr h3⟩
      unfold P1T63.piC
      rw [h, mul_inv_cancel_right]
      unfold del
      rw [hC0]
  · have h := (P1T63.unitProof_P1T63.1 B W M cs hirr χ m hm ρ hρ).2
    rw [h]
    refine Finset.sum_congr ?_ fun π _ => by rw [phi_eq hirr hm hρ π]
    ext π
    simp only [Finset.mem_filter]
    rfl
  · rintro rfl
    have hfirst : ∀ C, IsCl χ 1 C → P1L61.gam χ * (P1L61.uf cs ρ (Cge χ 1 ρ C ((0 : ℕ) + 1)))⁻¹ = P1T63.piC cs χ 1 ρ C := by
      intro C hC
      rw [zero_add, piC_eq hirr hm hρ hC]
      rfl
    refine ⟨fun C hC => ?_, fun C hC K hK h => ?_, fun π hπ => ?_⟩
    · have := (hb.mapsTo hC).2 0
      change leT cs (P1L61.gam χ * (P1L61.uf cs ρ (Cge χ 1 ρ C ((0 : ℕ) + 1)))⁻¹) _ at this
      rwa [hfirst C hC] at this
    · refine hb.injOn hC hK ?_
      funext i
      have hi : (i : ℕ) = 0 := by omega
      change P1L61.gam χ * (P1L61.uf cs ρ (Cge χ 1 ρ C ((i : ℕ) + 1)))⁻¹ = P1L61.gam χ * (P1L61.uf cs ρ (Cge χ 1 ρ K ((i : ℕ) + 1)))⁻¹
      rw [hi, hfirst C hC, hfirst K hK]
      exact h
    · have hw : (fun _ : Fin 1 => π) ∈ multichains cs χ 1 := by
        refine ⟨fun i j _ => ?_, fun _ => hπ⟩
        unfold leT
        rw [inv_mul_cancel, show F9.reflLength cs (1 : W) = 0 from F48.RlApi.reflLength_one cs, add_zero]
      obtain ⟨C, hC, h⟩ := hb.surjOn hw
      have h0 := congrFun h 0
      change P1L61.gam χ * (P1L61.uf cs ρ (Cge χ 1 ρ C ((0 : ℕ) + 1)))⁻¹ = π at h0
      exact ⟨C, hC, (hfirst C hC).symm.trans h0⟩

end HXP1T64Aux

/-- Theorem 6.4 of the earlier paper on shellings. -/
theorem P1T64.unitProof_P1T64 : P1T64.UNIT_P1T64 := HXP1T64Aux.thm64
