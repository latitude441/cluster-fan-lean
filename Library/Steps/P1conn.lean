/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1a7
public import Library.Steps.Propertyi
public import Library.Steps.P1jb
public import Library.Steps.P1c75ars

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P1CONN

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The graph of a complex with the vertices of `S` removed: the vertices are the vertices of `Δ` outside `S`, the edges the faces `{u, v}`, `u ≠ v`. -/
def gr {V : Type} [DecidableEq V] (Δ : Finset (Finset V)) (S : Finset V) : SimpleGraph {v : V // {v} ∈ Δ ∧ v ∉ S} where
  Adj u v := u.1 ≠ v.1 ∧ ({u.1, v.1} : Finset V) ∈ Δ
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- `Δ - S`: the faces of `Δ` that contain no vertex of `S`. -/
def rem {V : Type} [DecidableEq V] (Δ : Finset (Finset V)) (S : Finset V) : Finset (Finset V) := Δ.filter fun s => Disjoint s S

/-- `Δ` is `k`-Cohen-Macaulay over `ℤ`: the removal of any set of fewer than `k` vertices leaves a Cohen-Macaulay complex of the same dimension. -/
def IsKCM {V : Type} [LinearOrder V] (k : ℕ) (Δ : Finset (Finset V)) : Prop :=
  ∀ S : Finset V, S.card < k → IsCM (rem Δ S) ∧ dim (rem Δ S) = dim Δ

/-- **Proposition 7.6 of the earlier paper on shellings, whole.**  `W` finite irreducible of rank 2, any colouring, `m ≥ 1`, `Δ = CPF^(m)(W)`: the graph `Δ` has vertex
connectivity `2m + 2` (it is connected after the removal of any set of at most `2m + 1` vertices, and it is not connected after the removal of some set of
`2m + 2` vertices); so `Δ` is `(2m + 2)`-Cohen-Macaulay and not `(2m + 3)`-Cohen-Macaulay. -/
def PROP76 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      dim (cpfL cs χ m) = 1 ∧
      (∀ S : Finset (FussVtx B), S.card ≤ 2 * m + 1 → (gr (cpfL cs χ m) S).Connected) ∧
      (∃ S : Finset (FussVtx B), S.card = 2 * m + 2 ∧ ¬ (gr (cpfL cs χ m) S).Connected) ∧
      IsKCM (2 * m + 2) (cpfL cs χ m) ∧ ¬ IsKCM (2 * m + 3) (cpfL cs χ m)

/-- Proposition 7.6 of the earlier paper on shellings. -/
def UNIT_P1CONN : Prop := PROP76

end P1CONN

namespace HXP1CONNAux

open Relation

/-! ### Sheets glued along vertices -/

section Sheets

variable {L V W : Type} [Fintype L] [DecidableEq L] [DecidableEq V] [Group W] [DecidableEq W]
  (t : L → W) (φ : L → W → V) (adj : L → L → Prop) (Ev : W → Prop) (m : ℕ) (S : Finset V)

/-- The labels of the sheet `z` whose vertex lies in `S`. -/
def hit (z : W) : Finset L := Finset.univ.filter fun a => φ a z ∈ S

/-- One step outside `S` inside a sheet. -/
def Stp (u v : V) : Prop := u ∉ S ∧ v ∉ S ∧ ∃ x y z, adj x y ∧ u = φ x z ∧ v = φ y z

theorem sheets (hφ : ∀ a z b w, φ a z = φ b w ↔ a = b ∧ (w = z ∨ w = z * t a)) (hEv : ∀ a z, Ev (z * t a) ↔ ¬ Ev z)
    (ht : ∀ a, t a * t a = 1) (hsym : ∀ a b, adj a b → adj b a) (hne : ∀ a b, adj a b → t a ≠ t b)
    (hmany : ∀ z w, (Ev z ↔ ¬ Ev w) → ∃ A : Finset L, m ≤ A.card ∧ ∀ a ∈ A, z * t a = w)
    (hdeg : ∀ a, ∃ A : Finset L, m + 1 ≤ A.card ∧ ∀ b ∈ A, adj a b)
    (hcon : ∀ Y : Finset L, Y.card ≤ m → ∀ a b, a ∉ Y → b ∉ Y → ReflTransGen (fun x y => adj x y ∧ x ∉ Y ∧ y ∉ Y) a b)
    (hthree : ∀ e : Prop, ∃ x : Fin 3 → W, Function.Injective x ∧ ∀ i, (Ev (x i) ↔ e))
    (hm : 1 ≤ m) (hS : S.card ≤ 2 * m + 1) (hlab : Nonempty L) :
    ∀ a z b w, φ a z ∉ S → φ b w ∉ S → ReflTransGen (Stp φ adj S) (φ a z) (φ b w) := by
  classical
  have hmem : ∀ z a, a ∈ hit φ S z ↔ φ a z ∈ S := fun z a => by simp [hit]
  have hsheet : ∀ z a b, φ a z = φ b z → a = b := fun z a b h => ((hφ _ _ _ _).mp h).1
  have hstab : ∀ a z, φ a (z * t a) = φ a z := fun a z => ((hφ a z a (z * t a)).mpr ⟨rfl, Or.inr rfl⟩).symm
  -- counting in sheets of one parity
  have hcount : ∀ Z : Finset W, (∀ z ∈ Z, ∀ w ∈ Z, (Ev z ↔ Ev w)) → ∑ z ∈ Z, (hit φ S z).card ≤ S.card := by
    intro Z hZ
    have h1 : ∀ z, ((hit φ S z).image fun a => φ a z).card = (hit φ S z).card := fun z =>
      Finset.card_image_of_injOn fun a _ b _ h => hsheet z a b h
    calc ∑ z ∈ Z, (hit φ S z).card = ∑ z ∈ Z, ((hit φ S z).image fun a => φ a z).card := Finset.sum_congr rfl fun z _ => (h1 z).symm
      _ = (Z.biUnion fun z => (hit φ S z).image fun a => φ a z).card := by
          symm
          refine Finset.card_biUnion fun z hz w hw hzw => Finset.disjoint_left.mpr fun v hv hv' => ?_
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hv'
          obtain ⟨-, h | h⟩ := (hφ a z b w).mp hb.symm
          · exact hzw h.symm
          · have h2 := hEv a z
            have h3 := hZ z hz w hw
            rw [← h] at h2
            tauto
      _ ≤ S.card := Finset.card_le_card fun v hv => by
          obtain ⟨z, -, hv⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
          exact (hmem z a).mp ha
  have hbad : ∀ z w, z ≠ w → (Ev z ↔ Ev w) → (hit φ S z).card ≤ m ∨ (hit φ S w).card ≤ m := by
    intro z w hzw he
    by_contra hn
    push Not at hn
    have h := hcount {z, w} (by
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto)
    rw [Finset.sum_pair hzw] at h
    omega
  -- connection inside a good sheet
  have hin : ∀ z, (hit φ S z).card ≤ m → ∀ a b, φ a z ∉ S → φ b z ∉ S → ReflTransGen (Stp φ adj S) (φ a z) (φ b z) := by
    intro z hz a b ha hb
    have h := hcon _ hz a b (fun h => ha ((hmem z a).mp h)) (fun h => hb ((hmem z b).mp h))
    refine ReflTransGen.lift (p := Stp φ adj S) (fun x => φ x z) (fun x y hxy => ?_) _ _ h
    exact ⟨fun h => hxy.2.1 ((hmem z x).mpr h), fun h => hxy.2.2 ((hmem z y).mpr h), x, y, z, hxy.1, rfl, rfl⟩
  -- two sheets of opposite parity without a common vertex outside `S`
  let lk : W → W → Prop := fun z w => ∃ a, φ a z ∉ S ∧ φ a w = φ a z
  have hlk : ∀ z w, (Ev z ↔ ¬ Ev w) → ¬ lk z w → ∃ A : Finset L, m ≤ A.card ∧ A ⊆ hit φ S z ∧ A ⊆ hit φ S w ∧ ∀ a ∈ A, z * t a = w := by
    intro z w hzw hn
    obtain ⟨A, hA, hA'⟩ := hmany z w hzw
    have h1 : ∀ a ∈ A, φ a w = φ a z := fun a ha => by rw [← hA' a ha, hstab]
    have h2 : ∀ a ∈ A, φ a z ∈ S := fun a ha => by
      by_contra h
      exact hn ⟨a, h, h1 a ha⟩
    exact ⟨A, hA, fun a ha => (hmem z a).mpr (h2 a ha), fun a ha => (hmem w a).mpr (by rw [h1 a ha]; exact h2 a ha), hA'⟩
  have hjoin : ∀ z w, (hit φ S z).card ≤ m → (hit φ S w).card ≤ m → lk z w → ∀ a b, φ a z ∉ S → φ b w ∉ S →
      ReflTransGen (Stp φ adj S) (φ a z) (φ b w) := by
    rintro z w hz hw ⟨c, hc, hcw⟩ a b ha hb
    refine (hin z hz a c ha hc).trans ?_
    rw [← hcw]
    exact hin w hw c b (by rw [hcw]; exact hc) hb
  have hlksymm : ∀ z w, lk z w → lk w z := fun z w ⟨a, h1, h2⟩ => ⟨a, by rw [h2]; exact h1, h2.symm⟩
  -- two good sheets of one parity
  have hsame : ∀ z1 z2, (Ev z1 ↔ Ev z2) → (hit φ S z1).card ≤ m → (hit φ S z2).card ≤ m →
      ∃ w, (hit φ S w).card ≤ m ∧ lk z1 w ∧ lk z2 w := by
    intro z1 z2 he h1 h2
    obtain ⟨x, hx, hxe⟩ := hthree (¬ Ev z1)
    by_contra hn
    push Not at hn
    have hpar : ∀ i, (Ev z1 ↔ ¬ Ev (x i)) ∧ (Ev z2 ↔ ¬ Ev (x i)) := fun i => by
      have := hxe i
      constructor <;> tauto
    have hge : ∀ i, m ≤ (hit φ S (x i)).card := by
      intro i
      by_contra h
      have hi : (hit φ S (x i)).card ≤ m := by omega
      by_cases hl : lk z1 (x i)
      · obtain ⟨A, hA, -, hA2, -⟩ := hlk z2 (x i) (hpar i).2 (hn _ hi hl)
        have := Finset.card_le_card hA2
        omega
      · obtain ⟨A, hA, -, hA2, -⟩ := hlk z1 (x i) (hpar i).1 hl
        have := Finset.card_le_card hA2
        omega
    have hsum := hcount (Finset.univ.image x) (by
      intro u hu v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      rw [hxe i, hxe j])
    rw [Finset.sum_image fun i _ j _ h => hx h, Fin.sum_univ_three] at hsum
    have g0 := hge 0
    have g1 := hge 1
    have g2 := hge 2
    have hm1 : m = 1 := by omega
    subst hm1
    have hle : ∀ i, (hit φ S (x i)).card ≤ 1 := by
      intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    -- each of the three sheets meets `z1` or `z2` in a vertex of `S`
    have hpick : ∀ i, ∃ a, (a ∈ hit φ S z1 ∧ z1 * t a = x i) ∨ (a ∈ hit φ S z2 ∧ z2 * t a = x i) := by
      intro i
      by_cases hl : lk z1 (x i)
      · obtain ⟨A, hA, hA1, -, hA3⟩ := hlk z2 (x i) (hpar i).2 (hn _ (hle i) hl)
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
        exact ⟨a, Or.inr ⟨hA1 ha, hA3 a ha⟩⟩
      · obtain ⟨A, hA, hA1, -, hA3⟩ := hlk z1 (x i) (hpar i).1 hl
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
        exact ⟨a, Or.inl ⟨hA1 ha, hA3 a ha⟩⟩
    choose p hp using hpick
    have htwo : ∀ z, (hit φ S z).card ≤ 1 → ∀ i j, i ≠ j → p i ∈ hit φ S z → p j ∈ hit φ S z → z * t (p i) = x i → z * t (p j) = x j → False := by
      intro z hz i j hij h1 h2 h3 h4
      have := Finset.card_le_one.mp hz _ h1 _ h2
      rw [this, h4] at h3
      exact hij (hx h3).symm
    rcases hp 0 with a0 | a0 <;> rcases hp 1 with a1 | a1 <;> rcases hp 2 with a2 | a2
    · exact htwo z1 h1 0 1 (by decide) a0.1 a1.1 a0.2 a1.2
    · exact htwo z1 h1 0 1 (by decide) a0.1 a1.1 a0.2 a1.2
    · exact htwo z1 h1 0 2 (by decide) a0.1 a2.1 a0.2 a2.2
    · exact htwo z2 h2 1 2 (by decide) a1.1 a2.1 a1.2 a2.2
    · exact htwo z1 h1 1 2 (by decide) a1.1 a2.1 a1.2 a2.2
    · exact htwo z2 h2 0 2 (by decide) a0.1 a2.1 a0.2 a2.2
    · exact htwo z2 h2 0 1 (by decide) a0.1 a1.1 a0.2 a1.2
    · exact htwo z2 h2 0 1 (by decide) a0.1 a1.1 a0.2 a1.2
  -- all good sheets are connected
  have hsame' : ∀ z1 z2, (Ev z1 ↔ Ev z2) → (hit φ S z1).card ≤ m → (hit φ S z2).card ≤ m → ∀ a b, φ a z1 ∉ S → φ b z2 ∉ S →
      ReflTransGen (Stp φ adj S) (φ a z1) (φ b z2) := by
    intro z1 z2 he h1 h2 a b ha hb
    obtain ⟨w, hw, l1, l2⟩ := hsame z1 z2 he h1 h2
    obtain ⟨c, hc, hcw⟩ := l1
    have hc' : φ c w ∉ S := by rw [hcw]; exact hc
    exact (hjoin z1 w h1 hw ⟨c, hc, hcw⟩ a c ha hc').trans (hjoin w z2 hw h2 (hlksymm _ _ l2) c b hc' hb)
  have hgood : ∀ z1 z2, (hit φ S z1).card ≤ m → (hit φ S z2).card ≤ m → ∀ a b, φ a z1 ∉ S → φ b z2 ∉ S →
      ReflTransGen (Stp φ adj S) (φ a z1) (φ b z2) := by
    intro z1 z2 h1 h2 a b ha hb
    by_cases he : Ev z1 ↔ Ev z2
    · exact hsame' z1 z2 he h1 h2 a b ha hb
    · obtain ⟨x, hx, hxe⟩ := hthree (Ev z1)
      have hpar : ∀ i, (Ev (x i) ↔ ¬ Ev z2) := fun i => by have := hxe i; tauto
      have hfind : ∃ i, (hit φ S (x i)).card ≤ m ∧ lk (x i) z2 := by
        by_contra hn
        push Not at hn
        -- two of the three are not linked, or two are bad
        have hnl : ∀ i j, i ≠ j → ¬ lk (x i) z2 → ¬ lk (x j) z2 → False := by
          intro i j hij n1 n2
          obtain ⟨A, hA, -, hA2, hA3⟩ := hlk _ _ (hpar i) n1
          obtain ⟨A', hA', -, hA2', hA3'⟩ := hlk _ _ (hpar j) n2
          have hd : Disjoint A A' := Finset.disjoint_left.mpr fun a ha ha' => hij (hx (mul_right_cancel ((hA3 a ha).trans (hA3' a ha').symm)))
          have := Finset.card_le_card (Finset.union_subset hA2 hA2')
          rw [Finset.card_union_of_disjoint hd] at this
          omega
        have hbb : ∀ i j, i ≠ j → m < (hit φ S (x i)).card → m < (hit φ S (x j)).card → False := by
          intro i j hij b1 b2
          rcases hbad (x i) (x j) (fun h => hij (hx h)) (by rw [hxe i, hxe j]) with h | h <;> omega
        have hor : ∀ i, m < (hit φ S (x i)).card ∨ ¬ lk (x i) z2 := fun i => by
          by_cases h : (hit φ S (x i)).card ≤ m
          · exact Or.inr (hn i h)
          · exact Or.inl (by omega)
        rcases hor 0 with a0 | a0 <;> rcases hor 1 with a1 | a1 <;> rcases hor 2 with a2 | a2
        · exact hbb 0 1 (by decide) a0 a1
        · exact hbb 0 1 (by decide) a0 a1
        · exact hbb 0 2 (by decide) a0 a2
        · exact hnl 1 2 (by decide) a1 a2
        · exact hbb 1 2 (by decide) a1 a2
        · exact hnl 0 2 (by decide) a0 a2
        · exact hnl 0 1 (by decide) a0 a1
        · exact hnl 0 1 (by decide) a0 a1
      obtain ⟨i, hi, c, hc, hc2⟩ := hfind
      exact (hsame' z1 (x i) (hxe i).symm h1 hi a c ha hc).trans (hjoin (x i) z2 hi h2 ⟨c, hc, hc2⟩ c b hc hb)
  -- from any vertex to a good sheet
  have hreach : ∀ a z, φ a z ∉ S → ∃ b w, (hit φ S w).card ≤ m ∧ φ b w ∉ S ∧ ReflTransGen (Stp φ adj S) (φ a z) (φ b w) := by
    intro a z ha
    by_cases h1 : (hit φ S z).card ≤ m
    · exact ⟨a, z, h1, ha, .refl⟩
    by_cases h2 : (hit φ S (z * t a)).card ≤ m
    · exact ⟨a, z * t a, h2, by rw [hstab]; exact ha, by rw [hstab]⟩
    obtain ⟨A, hA, hadj⟩ := hdeg a
    -- some neighbour is not in `S`
    have hsome : ∃ b ∈ A, φ b z ∉ S ∨ φ b (z * t a) ∉ S := by
      by_contra hn
      push Not at hn
      have hsub : (A.image fun b => φ b z) ∪ (A.image fun b => φ b (z * t a)) ⊆ S := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv <;> obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        · exact (hn b hb).1
        · exact (hn b hb).2
      have hd : Disjoint (A.image fun b => φ b z) (A.image fun b => φ b (z * t a)) := by
        refine Finset.disjoint_left.mpr fun v hv hv' => ?_
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hv'
        obtain ⟨-, h | h⟩ := (hφ b z c (z * t a)).mp he.symm
        · have h3 := hEv a z
          rw [h] at h3
          tauto
        · exact hne a b (hadj b hb) (mul_left_cancel h)
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn (fun b _ c _ h => hsheet _ b c h),
        Finset.card_image_of_injOn (fun b _ c _ h => hsheet _ b c h)] at h3
      omega
    obtain ⟨b, hb, h3 | h3⟩ := hsome
    · refine ⟨b, z * t b, ?_, by rw [hstab]; exact h3, .single ⟨ha, by rw [hstab]; exact h3, a, b, z, hadj b hb, rfl, hstab b z⟩⟩
      exact (hbad (z * t b) (z * t a) (fun h => hne a b (hadj b hb) (mul_left_cancel h).symm) (by rw [hEv, hEv])).resolve_right h2
    · refine ⟨b, z * t a * t b, ?_, by rw [hstab]; exact h3, .single ⟨ha, by rw [hstab]; exact h3, a, b, z * t a, hadj b hb, (hstab a z).symm, hstab b _⟩⟩
      refine (hbad (z * t a * t b) z (fun h => hne a b (hadj b hb) ?_) (by rw [hEv, hEv]; tauto)).resolve_right h1
      have h4 : t a * t b = 1 := by
        rw [mul_assoc] at h
        exact mul_eq_left.mp h
      exact mul_left_cancel ((ht a).trans h4.symm)
  have hsymm : ∀ u v, ReflTransGen (Stp φ adj S) u v → ReflTransGen (Stp φ adj S) v u := by
    intro u v h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨h1, h2, x, y, z, h3, h4, h5⟩ := h
      exact ReflTransGen.head ⟨h2, h1, y, x, z, hsym _ _ h3, h5, h4⟩ ih
  intro a z b w ha hb
  obtain ⟨a', z', h1, h2, h3⟩ := hreach a z ha
  obtain ⟨b', w', h4, h5, h6⟩ := hreach b w hb
  exact (h3.trans (hgood z' w' h1 h4 a' b' h2 h5)).trans (hsymm _ _ h6)

end Sheets

/-! ### The label graph: the positions modulo `m h + 2` -/

/-- After the removal of at most `m` positions the graph on the positions modulo `m h + 2`, `p` next to `p + 1 + i h`, is connected. -/
theorem circulant {L : Type} [DecidableEq L] {m h : ℕ} (hh : 1 ≤ h) (ℓ : ℕ → L) (hsurj : ∀ a, ∃ n, ℓ n = a) (hper : ∀ n, ℓ (n + (m * h + 2)) = ℓ n)
    (hinj : ∀ p q, p < m * h + 2 → q < m * h + 2 → ℓ p = ℓ q → p = q) (adj : L → L → Prop) (hsym : ∀ a b, adj a b → adj b a)
    (hadj : ∀ n i, i ≤ m → adj (ℓ n) (ℓ (n + 1 + i * h))) (Y : Finset L) (hY : Y.card ≤ m) :
    ∀ a b, a ∉ Y → b ∉ Y → ReflTransGen (fun x y => adj x y ∧ x ∉ Y ∧ y ∉ Y) a b := by
  classical
  let N := m * h + 2
  have hmod : ∀ n, ℓ (n % N) = ℓ n := by
    intro n
    have : ∀ k r, ℓ (r + N * k) = ℓ r := by
      intro k
      induction k with
      | zero => intro r; rfl
      | succ k ih => intro r; rw [Nat.mul_succ, ← add_assoc, hper, ih]
    conv_rhs => rw [← Nat.mod_add_div n N, this]
  -- a window of `h` positions outside `Y`
  have hwin : ∃ p, ∀ ν < h, ℓ (p + ν) ∉ Y := by
    by_contra hn
    push Not at hn
    choose ν hν hνY using hn
    let g : ℕ → L × ℕ := fun p => (ℓ (p + ν p), ν p)
    have h1 : ((Finset.range N).image g).card ≤ (Y ×ˢ Finset.range h).card := Finset.card_le_card fun x hx => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨hνY p, Finset.mem_range.mpr (hν p)⟩
    have h2 : Set.InjOn g ↑(Finset.range N) := by
      intro p hp q hq he
      have hp' := Finset.mem_range.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_range.mp (Finset.mem_coe.mp hq)
      have e1 : ν p = ν q := congrArg Prod.snd he
      have e2 : ℓ (p + ν p) = ℓ (q + ν q) := congrArg Prod.fst he
      rw [← hmod, ← hmod (q + ν q)] at e2
      have e3 := hinj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e2
      rw [e1] at e3
      have e4 : p ≡ q [MOD N] := Nat.ModEq.add_right_cancel' (ν q) e3
      exact Nat.ModEq.eq_of_lt_of_lt e4 hp' hq'
    rw [Finset.card_image_of_injOn h2, Finset.card_range, Finset.card_product, Finset.card_range] at h1
    have := Nat.mul_le_mul_right h hY
    omega
  obtain ⟨p, hp⟩ := hwin
  have hsymm : ∀ u v, ReflTransGen (fun x y => adj x y ∧ x ∉ Y ∧ y ∉ Y) u v → ReflTransGen (fun x y => adj x y ∧ x ∉ Y ∧ y ∉ Y) v u := by
    intro u v h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ReflTransGen.head ⟨hsym _ _ h.1, h.2.2, h.2.1⟩ ih
  have hrun : ∀ ν < h, ReflTransGen (fun x y => adj x y ∧ x ∉ Y ∧ y ∉ Y) (ℓ p) (ℓ (p + ν)) := by
    intro ν
    induction ν with
    | zero => intro _; exact .refl
    | succ ν ih =>
      intro hν
      refine (ih (by omega)).tail ⟨?_, hp ν (by omega), hp (ν + 1) hν⟩
      have := hadj (p + ν) 0 (Nat.zero_le _)
      rw [Nat.zero_mul, Nat.add_zero, add_assoc] at this
      exact this
  have hall : ∀ a, a ∉ Y → ReflTransGen (fun x y => adj x y ∧ x ∉ Y ∧ y ∉ Y) (ℓ p) a := by
    intro a ha
    obtain ⟨n, rfl⟩ := hsurj a
    -- write `n` as `p + 1 + d` modulo `N`, `d < N`
    obtain ⟨d, hd, hnd⟩ : ∃ d < N, ℓ n = ℓ (p + 1 + d) := by
      refine ⟨(n + (p + 1) * (N - 1)) % N, Nat.mod_lt _ (by omega), ?_⟩
      rw [← hmod n, ← hmod (p + 1 + _)]
      congr 1
      rw [Nat.add_mod_mod]
      have e : p + 1 + (n + (p + 1) * (N - 1)) = n + N * (p + 1) := by
        have : N = (N - 1) + 1 := by omega
        conv_rhs => rw [this]
        ring
      rw [e, Nat.add_mul_mod_self_left]
    rw [hnd] at ha ⊢
    -- `d = ν + i h`, `ν < h`, `i ≤ m`, or `d = m h + 1` for `h = 1`
    by_cases hdm : d / h ≤ m
    · have hν := Nat.mod_lt d (show 0 < h by omega)
      refine (hrun (d % h) hν).tail ⟨?_, hp _ hν, ha⟩
      have := hadj (p + d % h) (d / h) hdm
      have e : p + d % h + 1 + d / h * h = p + 1 + d := by
        have := Nat.div_add_mod d h
        rw [mul_comm] at this
        omega
      rwa [e] at this
    · -- only for `h = 1`, `d = m + 1`: this position is `p` itself
      have h1 : (m + 1) * h ≤ d := by
        have := Nat.div_mul_le_self d h
        have h2 : (m + 1) * h ≤ d / h * h := Nat.mul_le_mul_right _ (by omega)
        omega
      have h3 : h = 1 := by
        rw [Nat.add_mul] at h1
        change d < m * h + 2 at hd
        omega
      subst h3
      have h4 : p + 1 + d = p + (m * 1 + 2) := by
        change d < m * 1 + 2 at hd
        omega
      rw [h4, hper]
  intro a b ha hb
  exact (hsymm _ _ (hall a ha)).trans (hall b hb)

/-! ### A connected graph is shellable -/

section Graph

open F1

theorem graph_shell {V : Type} [LinearOrder V] {K : Finset (Finset V)} (hK : IsComplex K) (hcard : ∀ s ∈ K, s.card ≤ 2)
    (htwo : ∃ u v, u ≠ v ∧ {u} ∈ K ∧ {v} ∈ K) (hcon : ∀ u v, {u} ∈ K → {v} ∈ K → ReflTransGen (fun x y => x ≠ y ∧ ({x, y} : Finset V) ∈ K) u v) :
    SHL.Shellable K ∧ dim K = 1 := by
  classical
  let E := K.filter fun s => s.card = 2
  have hE : ∀ s, s ∈ E ↔ s ∈ K ∧ s.card = 2 := fun s => Finset.mem_filter
  -- every vertex lies in an edge
  have hver : ∀ v, {v} ∈ K → ∃ e ∈ E, v ∈ e := by
    intro v hv
    obtain ⟨a, b, hab, ha, hb⟩ := htwo
    obtain ⟨u, huv, hu⟩ : ∃ u, u ≠ v ∧ {u} ∈ K := by
      by_cases h : a = v
      · exact ⟨b, fun h' => hab (h.trans h'.symm), hb⟩
      · exact ⟨a, h, ha⟩
    rcases ReflTransGen.cases_head (hcon v u hv hu) with h | ⟨y, ⟨h1, h2⟩, -⟩
    · exact absurd h.symm huv
    · exact ⟨{v, y}, (hE _).mpr ⟨h2, Finset.card_pair h1⟩, Finset.mem_insert_self _ _⟩
  have hsub1 : ∀ s ∈ K, ∀ v ∈ s, {v} ∈ K := fun s hs v hv => hK.2 s hs _ (Finset.singleton_subset_iff.mpr hv)
  have hEpos : 0 < E.card := by
    obtain ⟨a, -, -, ha, -⟩ := htwo
    obtain ⟨e, he, -⟩ := hver a ha
    exact Finset.card_pos.mpr ⟨e, he⟩
  have hgrow : ∀ n, 1 ≤ n → n ≤ E.card → ∃ F : ℕ → Finset V, (∀ i < n, F i ∈ E) ∧ (∀ i < n, ∀ j < n, F i = F j → i = j) ∧
      ∀ i < n, 0 < i → ∃ l < i, (F l ∩ F i).Nonempty := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨e, he⟩ := Finset.card_pos.mp hEpos
      exact ⟨fun _ => e, fun _ _ => he, fun i hi j hj _ => by omega, fun i hi h => by omega⟩
    | succ n hn ih =>
      intro hle
      obtain ⟨F, h1, h2, h3⟩ := ih (by omega)
      let T := (Finset.range n).image F
      have hTcard : T.card = n := by
        rw [Finset.card_image_of_injOn fun i hi j hj h => h2 i (Finset.mem_range.mp (Finset.mem_coe.mp hi)) j (Finset.mem_range.mp (Finset.mem_coe.mp hj)) h,
          Finset.card_range]
      have hTE : T ⊆ E := fun e he => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        exact h1 i (Finset.mem_range.mp hi)
      have hex : ∃ e ∈ E, e ∉ T ∧ ∃ i < n, (F i ∩ e).Nonempty := by
        by_contra hno
        push Not at hno
        obtain ⟨e, heE, heT⟩ : ∃ e ∈ E, e ∉ T := by
          by_contra hall
          push Not at hall
          have := Finset.card_le_card hall
          omega
        have hclosed : ∀ x y, (∃ i < n, x ∈ F i) → (x ≠ y ∧ ({x, y} : Finset V) ∈ K) → ∃ i < n, y ∈ F i := by
          rintro x y ⟨i, hi, hx⟩ ⟨hxy, hK'⟩
          have hed : ({x, y} : Finset V) ∈ E := (hE _).mpr ⟨hK', Finset.card_pair hxy⟩
          by_cases hT : ({x, y} : Finset V) ∈ T
          · obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hT
            exact ⟨l, Finset.mem_range.mp hl, by rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
          · have := hno _ hed hT i hi
            exact absurd (Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_self x {y}⟩) (this ▸ Finset.notMem_empty x)
        have hall : ∀ x y, ReflTransGen (fun x y => x ≠ y ∧ ({x, y} : Finset V) ∈ K) x y → (∃ i < n, x ∈ F i) → ∃ i < n, y ∈ F i := by
          intro x y h hx
          induction h with
          | refl => exact hx
          | tail _ h ih => exact hclosed _ _ ih h
        obtain ⟨x, hx⟩ : (F 0).Nonempty := by
          rw [← Finset.card_pos, ((hE _).mp (h1 0 (by omega))).2]
          norm_num
        obtain ⟨y, hy⟩ : e.Nonempty := by
          rw [← Finset.card_pos, ((hE _).mp heE).2]
          norm_num
        obtain ⟨i, hi, hyi⟩ := hall x y (hcon x y (hsub1 _ ((hE _).mp (h1 0 (by omega))).1 x hx) (hsub1 _ ((hE _).mp heE).1 y hy)) ⟨0, by omega, hx⟩
        have := hno e heE heT i hi
        exact absurd (Finset.mem_inter.mpr ⟨hyi, hy⟩) (this ▸ Finset.notMem_empty y)
      obtain ⟨e, heE, heT, i0, hi0, hne⟩ := hex
      refine ⟨fun i => if i < n then F i else e, fun i hi => ?_, fun i hi j hj h => ?_, fun i hi h0 => ?_⟩
      · by_cases h : i < n
        · simp only [ite_eq_left h]; exact h1 i h
        · simp only [ite_eq_right h]; exact heE
      · by_cases hi' : i < n <;> by_cases hj' : j < n
        · simp only [ite_eq_left hi', ite_eq_left hj'] at h; exact h2 i hi' j hj' h
        · simp only [ite_eq_left hi', ite_eq_right hj'] at h
          exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi', h⟩) heT
        · simp only [ite_eq_right hi', ite_eq_left hj'] at h
          exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj', h.symm⟩) heT
        · omega
      · by_cases h : i < n
        · obtain ⟨l, hl, hl'⟩ := h3 i h h0
          exact ⟨l, hl, by simp only [ite_eq_left h, ite_eq_left (hl.trans h)]; exact hl'⟩
        · exact ⟨i0, by omega, by simp only [ite_eq_right h, ite_eq_left hi0]; exact hne⟩
  obtain ⟨F, h1, h2, h3⟩ := hgrow E.card hEpos le_rfl
  have hsurj : ∀ e ∈ E, ∃ i < E.card, F i = e := by
    intro e he
    have hT : (Finset.range E.card).image F = E := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact h1 i (Finset.mem_range.mp hi)
      · rw [Finset.card_image_of_injOn fun i hi j hj h => h2 i (Finset.mem_range.mp (Finset.mem_coe.mp hi)) j (Finset.mem_range.mp (Finset.mem_coe.mp hj)) h,
          Finset.card_range]
    rw [← hT] at he
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp he
    exact ⟨i, Finset.mem_range.mp hi, h⟩
  have hdim : dim K = 1 := by
    have hsup : K.sup Finset.card = 2 := by
      apply le_antisymm
      · exact Finset.sup_le hcard
      · have h := (hE _).mp (h1 0 hEpos)
        rw [← h.2]
        exact Finset.le_sup (f := Finset.card) h.1
    unfold dim
    rw [hsup]
    norm_num
  refine ⟨⟨E.card, F, hEpos, fun s => ⟨fun hs => ?_, ?_⟩, fun i hi => ?_, fun i j hij hj => ⟨fun h => ?_, ?_⟩⟩, hdim⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨0, hEpos, Finset.empty_subset _⟩
    · have hc := hcard s hs
      have hc' : 0 < s.card := Finset.card_pos.mpr ⟨v, hv⟩
      by_cases h : s.card = 2
      · obtain ⟨i, hi, h'⟩ := hsurj s ((hE s).mpr ⟨hs, h⟩)
        exact ⟨i, hi, h'.symm.subset⟩
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
        obtain ⟨e, he, hwe⟩ := hver w hs
        obtain ⟨i, hi, rfl⟩ := hsurj e he
        exact ⟨i, hi, Finset.singleton_subset_iff.mpr hwe⟩
  · rintro ⟨i, hi, hsi⟩
    exact hK.2 _ ((hE _).mp (h1 i hi)).1 s hsi
  · rw [((hE _).mp (h1 i hi)).2, hdim]
    norm_num
  · exact hij.ne (h2 i (hij.trans hj) j hj h)
  · -- a common vertex of two different edges gives a ridge
    have key : ∀ l < j, (F l ∩ F j).Nonempty → ∃ x ∈ F j, F l ∩ F j = (F j).erase x := by
      intro l hl hne
      have hc2 := ((hE _).mp (h1 j hj)).2
      have hc2' := ((hE _).mp (h1 l (hl.trans hj))).2
      have hlt : (F l ∩ F j).card < 2 := by
        by_contra h
        have e1 : F l ∩ F j = F j := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have e2 : F l ∩ F j = F l := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact hl.ne (h2 l (hl.trans hj) j hj (e2.symm.trans e1))
      have hc1 : (F l ∩ F j).card = 1 := by
        have := Finset.card_pos.mpr hne
        omega
      have hs : (F j \ (F l ∩ F j)).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
      have hx' : x ∈ F j \ (F l ∩ F j) := by rw [hx]; exact Finset.mem_singleton_self x
      refine ⟨x, (Finset.mem_sdiff.mp hx').1, ?_⟩
      ext y
      rw [Finset.mem_erase]
      constructor
      · intro hy
        exact ⟨fun h => (Finset.mem_sdiff.mp hx').2 (h ▸ hy), (Finset.mem_inter.mp hy).2⟩
      · rintro ⟨hyx, hy⟩
        by_contra hn
        have : y ∈ F j \ (F l ∩ F j) := Finset.mem_sdiff.mpr ⟨hy, hn⟩
        rw [hx, Finset.mem_singleton] at this
        exact hyx this
    by_cases hne : (F i ∩ F j).Nonempty
    · obtain ⟨x, hx, he⟩ := key i hij hne
      exact ⟨i, hij, Finset.inter_subset_left, x, hx, he⟩
    · obtain ⟨l, hl, hne'⟩ := h3 j hj (by omega)
      obtain ⟨x, hx, he⟩ := key l hl hne'
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨l, hl, by rw [hne]; exact Finset.empty_subset _, x, hx, he⟩

end Graph

/-! ### Rank 2 -/

section Rank2

open F1 F16 FUSS P1OF P1CONN

attribute [local instance] FUSS.FussVtx.linearOrder

open private label_pos_zero pos_le_last from Library.Steps.Propertyi
open private isPure_of_isCM from Library.Steps.P1c75ars

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Gf" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => CoxeterSystem.geometricRepresentation cs

/-- The two nodes. -/
structure Nodes (χ : Bicolouring cs) (j k : B) : Prop where
  ne : j ≠ k
  all : ∀ i, i = j ∨ i = k
  cj : χ.colour j = true
  ck : χ.colour k = false
  three : 3 ≤ M j k

theorem nodes_exist (hirr : IsIrreducible M) (h2 : Fintype.card B = 2) (χ : Bicolouring cs) : ∃ j k, Nodes χ j k := by
  classical
  obtain ⟨x, y, hxy, hall⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans h2)
  have hB : ∀ i, i = x ∨ i = y := fun i => by
    have := Finset.mem_univ i
    rw [hall] at this
    simpa using this
  have hord : ∀ a b : B, orderOf (cs.simple a * cs.simple b) = M a b := F16.Glue.orderOf_simple_mul_simple cs
  have hadj : ∀ a b : B, a ≠ b → (∀ i, i = a ∨ i = b) → M a b ≠ 2 := by
    intro a b hab hB' h
    have h' : M b a = 2 := by rw [M.symmetric b a]; exact h
    have hno : ∀ u v, ¬ (coxeterGraph M).Adj u v := by
      rintro u v ⟨huv, h3 | h3⟩ <;> rcases hB' u with rfl | rfl <;> rcases hB' v with rfl | rfl <;>
        first | exact huv rfl | exact h3 h | exact h3 h'
    obtain ⟨p⟩ := hirr.2.preconnected a b
    cases p with
    | nil => exact hab rfl
    | cons h4 _ => exact hno _ _ h4
  have hthree : ∀ a b : B, a ≠ b → (∀ i, i = a ∨ i = b) → 3 ≤ M a b := by
    intro a b hab hB'
    have h1 := hadj a b hab hB'
    have h2 : M a b ≠ 1 := M.off_diagonal a b hab
    have h3 : 0 < M a b := by rw [← hord a b]; exact orderOf_pos _
    omega
  have hcol : χ.colour x ≠ χ.colour y := by
    intro h
    have hc := χ.comm x y h
    have h1 : (cs.simple x * cs.simple y) ^ 2 = 1 := by
      rw [hc.mul_pow, pow_two, pow_two, cs.simple_mul_simple_self, cs.simple_mul_simple_self, one_mul]
    have h3 := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    have := hthree x y hxy hB
    omega
  cases hx : χ.colour x with
  | true =>
    refine ⟨x, y, hxy, hB, hx, ?_, hthree x y hxy hB⟩
    cases hy : χ.colour y with
    | true => exact absurd (hx.trans hy.symm) hcol
    | false => rfl
  | false =>
    refine ⟨y, x, hxy.symm, fun i => (hB i).symm, ?_, hx, hthree y x hxy.symm fun i => (hB i).symm⟩
    cases hy : χ.colour y with
    | false => exact absurd (hx.trans hy.symm) hcol
    | true => rfl

variable {χ : Bicolouring cs} {j k : B}

theorem prodJ (h : Nodes χ j k) : χ.prod true = cs.simple j := HXP1A7Aux.prod_one χ fun i =>
  ⟨fun hi => (h.all i).resolve_right fun e => by rw [e, h.ck] at hi; exact absurd hi (by decide), fun hi => by rw [hi]; exact h.cj⟩

theorem prodK (h : Nodes χ j k) : χ.prod false = cs.simple k := by
  have h1 := HXP1A7Aux.prod_one (P1T51B.swapC χ) (j := k) fun i =>
    ⟨fun hi => (h.all i).resolve_left fun e => by
      change (!χ.colour i) = true at hi
      rw [e, h.cj] at hi; exact absurd hi (by decide), fun hi => by
      change (!χ.colour i) = true
      rw [hi, h.ck]; rfl⟩
  rw [HXP1T51BAux.Half.swap_prod] at h1
  exact h1

theorem order_eq (h : Nodes χ j k) : χ.order = M j k := by
  unfold F16.Bicolouring.order
  rw [prodJ h, prodK h]
  exact F16.Glue.orderOf_simple_mul_simple cs j k

/-- A root with coefficient `0` at `k` that is positive is `α_j`. -/
theorem root_of_zero (h : Nodes χ j k) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (h0 : x k = 0) : x = simpleRoot j := by
  obtain ⟨⟨w, i, hw⟩, hpos⟩ := hx
  have h1 : Gf x x = 1 := by rw [← hw]; exact F16.Glue.geometricForm_root_self cs w i
  have h2 : x = x j • simpleRoot j := by
    ext i
    rcases h.all i with rfl | rfl
    · simp [simpleRoot]
    · simp [simpleRoot, h0, h.ne]
  rw [h2] at h1
  simp only [map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one] at h1
  have h3 : x j = 1 := by nlinarith [hpos j]
  rw [h2, h3, one_smul]

theorem label_cases {m : ℕ} {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) :
    (a.1 ∈ positiveRoots cs ∧ 1 ≤ a.2 ∧ a.2 ≤ m) ∨ ∃ i, a = (-simpleRoot i, 1) := by
  obtain ⟨x, c⟩ := a
  obtain ⟨c1, c2, hc | ⟨⟨i, rfl⟩, rfl⟩⟩ := (HXP1T51BAux.Half.label_iff m x c).mp ha
  · exact Or.inl ⟨hc, c1, c2⟩
  · exact Or.inr ⟨i, rfl⟩

theorem pos_neg_j (h : Nodes χ j k) (m : ℕ) : pos χ m (-simpleRoot j, 1) = m * χ.order + 1 := by
  classical
  unfold pos
  rw [ite_eq_right (by
    rintro ⟨i', hi', h'⟩
    have := HXP1MCAux.simple_inj' (neg_injective h')
    rw [← this, h.cj] at hi'
    cases hi'), ite_eq_left ⟨_, h.cj, rfl⟩]

theorem pos_neg_k (h : Nodes χ j k) (m : ℕ) : pos χ m (-simpleRoot k, 1) = 0 := by
  classical
  unfold pos
  rw [ite_eq_left ⟨k, h.ck, rfl⟩]

theorem slice_one (hirr : IsIrreducible M) (h : Nodes χ j k) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) : sliceOf χ x = 1 ↔ x = simpleRoot j := by
  constructor
  · intro h5
    have hne : {s | InSlice χ s x}.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      unfold sliceOf at h5
      rw [hn, Nat.sInf_empty] at h5
      omega
    have h6 := Nat.sInf_mem hne
    change InSlice χ (sliceOf χ x) x at h6
    rw [h5] at h6
    obtain ⟨-, -, i, hi, hx'⟩ := h6
    have hx'' : simpleRoot i = x := by
      have e : (altProd (χ.prod true) (χ.prod false) (1 - 1) : W) = 1 := rfl
      rw [e, map_one] at hx'
      exact hx'
    rcases h.all i with rfl | rfl
    · exact hx''.symm
    · rw [h.ck] at hi; simp at hi
  · rintro rfl
    rw [HXP1L41Aux.simple_slice χ hirr j, ite_eq_left h.cj]

/-- the labels compatible with `-α_k` and at another position are those at the positions `1 + i h`. -/
theorem compat_zero (hirr : IsIrreducible M) (h : Nodes χ j k) {m : ℕ} (hm : 1 ≤ m) {b : (B →₀ ℝ) × ℕ} (hb : b ∈ labelsM cs m) (hb0 : 0 < pos χ m b) :
    CompatP χ m (-simpleRoot k, 1) b ↔ pos χ m b % χ.order = 1 := by
  have h3 : 3 ≤ χ.order := by rw [order_eq h]; exact h.three
  have hne : b ≠ (-simpleRoot k, 1) := by
    rintro rfl
    rw [pos_neg_k h] at hb0
    exact lt_irrefl _ hb0
  have hcrit : CompatP χ m (-simpleRoot k, 1) b ↔ b.1 k = 0 := by
    rw [HXP1L43AAux.compat_swap]
    exact HXP1L43AAux.neg_criterion (F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr) m hm k hb hne
  rw [hcrit]
  rcases label_cases hb with ⟨hp, h1, h2⟩ | ⟨i, rfl⟩
  · obtain ⟨e1, e2, e3⟩ := HXP1MCAux.pos_formula hirr χ m hp b.2
    have e1' : pos χ m b = sliceOf χ b.1 + (b.2 - 1) * χ.order := e1
    rw [e1', Nat.add_mul_mod_self_right]
    constructor
    · intro h0
      rw [(slice_one hirr h hp).mpr (root_of_zero h hp h0)]
      exact Nat.mod_eq_of_lt (by omega)
    · intro h0
      have h5 : sliceOf χ b.1 = 1 := by
        rcases e3.lt_or_eq with e4 | e4
        · rwa [Nat.mod_eq_of_lt e4] at h0
        · rw [e4, Nat.mod_self] at h0; omega
      rw [(slice_one hirr h hp).mp h5]
      simp [simpleRoot, h.ne]
  · rcases h.all i with rfl | rfl
    · rw [pos_neg_j h]
      constructor
      · intro _
        rw [add_comm, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      · intro _
        simp [simpleRoot, h.ne]
    · exact absurd rfl hne

theorem nodes_swap (h : Nodes χ j k) : Nodes (P1T51B.swapC χ) k j where
  ne := h.ne.symm
  all i := (h.all i).symm
  cj := by change (!χ.colour k) = true; rw [h.ck]; rfl
  ck := by change (!χ.colour j) = false; rw [h.cj]; rfl
  three := by rw [M.symmetric k j]; exact h.three

theorem compat_pos (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) (p : ℕ) : ∀ (χ : Bicolouring cs) (j k : B), Nodes χ j k → ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m,
    pos χ m a = p → p < pos χ m b → (CompatP χ m a b ↔ (pos χ m b - p) % χ.order = 1) := by
  induction p with
  | zero =>
    intro χ j k h a ha b hb hp hpb
    obtain ⟨x, c⟩ := a
    obtain ⟨i, hi, hx⟩ := (label_pos_zero χ hirr ha).1 hp
    have hik : i = k := by
      rcases h.all i with rfl | rfl
      · rw [h.cj] at hi; cases hi
      · rfl
    rcases label_cases ha with ⟨hp', -, -⟩ | ⟨i', hi'⟩
    · exact absurd (congrArg Prod.fst hx) (HXP1MCAux.not_neg_simple hp' i)
    · have : ((x, c) : (B →₀ ℝ) × ℕ) = (-simpleRoot k, 1) := by
        rw [hx, hik]
      rw [this, Nat.sub_zero]
      exact compat_zero hirr h hm hb hpb
  | succ p ih =>
    intro χ j k h a ha b hb hp hpb
    have e1 := HXP1L41Aux.halfStep_pos_pred χ hirr m hm a ha (by omega)
    have e2 := HXP1L41Aux.halfStep_pos_pred χ hirr m hm b hb (by omega)
    have h1 := ih (P1T51B.swapC χ) k j (nodes_swap h) _ (HXP1T51BAux.Half.halfStep_mem_labels χ m hm a ha) _
      (HXP1T51BAux.Half.halfStep_mem_labels χ m hm b hb) (e1.trans (by omega)) (lt_of_lt_of_eq (by omega) e2.symm)
    rw [HXP1T51BAux.Half.halfStep_compat χ m hm ha hb] at h1
    have e3 : (P1T51B.swapC χ).order = χ.order := HXP1L41Aux.swap_order χ
    have e2' : pos (P1T51B.swapC χ) m (P1T51B.H χ m b) = pos χ m b - 1 := e2
    rw [h1, e2', e3]
    have : pos χ m b - 1 - p = pos χ m b - (p + 1) := by omega
    rw [this]

/-- At each position there is exactly one label. -/
theorem label_at (hirr : IsIrreducible M) (h : Nodes χ j k) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (hn : n ≤ m * χ.order + 1) :
    ∃! a, a ∈ labelsM cs m ∧ pos χ m a = n := by
  have hne : Nonempty B := ⟨j⟩
  have hb := HXP1MCAux.idx_bij hirr hm n χ hn
  have huniq : ∀ i i' : B, χ.colour i = decide (n % 2 = 1) → χ.colour i' = decide (n % 2 = 1) → i = i' := by
    intro i i' h1 h2
    rw [← h2] at h1
    rcases h.all i with rfl | rfl <;> rcases h.all i' with rfl | rfl
    · rfl
    · rw [h.cj, h.ck] at h1; cases h1
    · rw [h.cj, h.ck] at h1; cases h1
    · rfl
  obtain ⟨i, hi⟩ : ∃ i, χ.colour i = decide (n % 2 = 1) := by
    cases decide (n % 2 = 1) with
    | true => exact ⟨j, h.cj⟩
    | false => exact ⟨k, h.ck⟩
  obtain ⟨a, ha, -⟩ := hb.surjOn hi
  exact ⟨a, ha, fun b hb' => hb.injOn hb' ha (huniq _ _ (hb.mapsTo hb') (hb.mapsTo ha))⟩

theorem pos_le {m : ℕ} (hirr : IsIrreducible M) (h : Nodes χ j k) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) : pos χ m a ≤ m * χ.order + 1 := by
  rcases label_cases ha with ⟨hp, h1, h2⟩ | ⟨i, rfl⟩
  · obtain ⟨e1, e2, e3⟩ := HXP1MCAux.pos_formula hirr χ m hp a.2
    have e1' : pos χ m a = sliceOf χ a.1 + (a.2 - 1) * χ.order := e1
    rw [e1']
    have h4 : (a.2 - 1 + 1) * χ.order ≤ m * χ.order := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at h4
    omega
  · rcases h.all i with rfl | rfl
    · rw [pos_neg_j h]
    · rw [pos_neg_k h]; omega

/-- The reflection of position `p`: `γ^p s_j`, `γ = s_k s_j`. -/
noncomputable def tp (cs : CoxeterSystem M W) (j k : B) (p : ℕ) : W := (cs.simple k * cs.simple j) ^ p * cs.simple j

theorem gam_order (h : Nodes χ j k) : orderOf (cs.simple k * cs.simple j) = χ.order := by
  rw [F16.Glue.orderOf_simple_mul_simple cs k j, M.symmetric k j, order_eq h]

theorem tp_succ_conj (p : ℕ) : (cs.simple k * cs.simple j) * tp cs j k p * (cs.simple k * cs.simple j)⁻¹ = tp cs j k (p + 2) := by
  have hj := cs.simple_mul_simple_self j
  have hk := cs.simple_mul_simple_self k
  unfold tp
  rw [mul_inv_rev, cs.inv_simple, cs.inv_simple, pow_add, pow_two]
  have : (cs.simple k * cs.simple j) ^ p * (cs.simple k * cs.simple j) = (cs.simple k * cs.simple j) * (cs.simple k * cs.simple j) ^ p := by
    rw [← pow_succ, ← pow_succ']
  calc cs.simple k * cs.simple j * ((cs.simple k * cs.simple j) ^ p * cs.simple j) * (cs.simple j * cs.simple k)
      = (cs.simple k * cs.simple j) * (cs.simple k * cs.simple j) ^ p * (cs.simple j * cs.simple j) * cs.simple k := by simp only [mul_assoc]
    _ = (cs.simple k * cs.simple j) ^ p * (cs.simple k * cs.simple j) * cs.simple k := by rw [hj, mul_one, this]
    _ = (cs.simple k * cs.simple j) ^ p * (cs.simple k * cs.simple j) * cs.simple k * (cs.simple j * cs.simple j) := by rw [hj, mul_one]
    _ = _ := by simp only [mul_assoc]

theorem weight_fix {i i' : B} (h : i ≠ i') : σ (cs.simple i) (TWM.fundW M i') = TWM.fundW M i' := by
  have h1 : 2 * Gf (simpleRoot i) (TWM.fundW M i') = 0 := by
    have h2 := HXP1WALLYAux.weight_spec (cs := cs) i' i
    rw [ite_eq_right h] at h2
    exact h2
  rw [F16.Glue.geometricRepresentation_simple_apply, h1, zero_smul, sub_zero]

theorem lam_j (h : Nodes χ j k) : TWU.lamV χ (simpleRoot j) = TWM.fundW M j := by
  simp [TWU.lamV, F16.simpleRoot, TWU.epsCol, h.cj]

theorem lam_k (h : Nodes χ j k) : TWU.lamV χ (simpleRoot k) = -TWM.fundW M k := by
  simp [TWU.lamV, F16.simpleRoot, TWU.epsCol, h.ck]

/-- The reflection `tp s` fixes `λ` of the root of slice `s`. -/
theorem tp_slice (h : Nodes χ j k) (n : ℕ) : ∀ i : B, χ.colour i = decide ((n + 1) % 2 = 1) →
    σ (tp cs j k (n + 1)) (TWU.lamV χ (σ (altProd (χ.prod true) (χ.prod false) n) (simpleRoot i))) =
      TWU.lamV χ (σ (altProd (χ.prod true) (χ.prod false) n) (simpleRoot i)) := by
  have hE := fun v => (HXP1JBAux.lem21p B W M cs χ).1 v
  have hjj := cs.simple_mul_simple_self j
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    match n, ih, hi with
    | 0, _, hi =>
      have hij : i = j := (h.all i).resolve_right fun e => by rw [e, h.ck] at hi; simp at hi
      subst hij
      have e1 : (altProd (χ.prod true) (χ.prod false) 0 : W) = 1 := rfl
      have e2 : tp cs i k (0 + 1) = cs.simple k := by
        unfold tp
        rw [zero_add, pow_one, mul_assoc, hjj, mul_one]
      rw [e1, map_one, e2]
      change σ (cs.simple k) (TWU.lamV χ (simpleRoot i)) = TWU.lamV χ (simpleRoot i)
      rw [lam_j h, weight_fix h.ne.symm]
    | 1, _, hi =>
      have hik : i = k := (h.all i).resolve_left fun e => by rw [e, h.cj] at hi; simp at hi
      subst hik
      have e1 : (altProd (χ.prod true) (χ.prod false) 1 : W) = χ.prod true := by simp [altProd]
      have e2 : tp cs j i (1 + 1) = cs.simple i * cs.simple j * cs.simple i := by
        unfold tp
        rw [pow_two]
        calc cs.simple i * cs.simple j * (cs.simple i * cs.simple j) * cs.simple j = cs.simple i * cs.simple j * cs.simple i * (cs.simple j * cs.simple j) := by
              simp only [mul_assoc]
          _ = _ := by rw [hjj, mul_one]
      rw [e1, (hE _).2.2, lam_k h]
      simp only [map_neg, neg_neg]
      rw [prodK h, e2, HXP1SEC2Aux.act_mul, HXP1SEC2Aux.act_mul]
      have e3 : σ (cs.simple i) (σ (cs.simple i) (TWM.fundW M i)) = TWM.fundW M i := by
        rw [← HXP1SEC2Aux.act_mul, cs.simple_mul_simple_self, map_one]
        rfl
      rw [e3, weight_fix h.ne]
    | n + 2, ih, hi =>
      have hi' : χ.colour i = decide ((n + 1) % 2 = 1) := by
        rw [hi]
        congr 1
        apply propext
        omega
      have h1 := ih n (by omega) i hi'
      have e1 : (altProd (χ.prod true) (χ.prod false) (n + 2) : W) = χ.prod true * (χ.prod false * altProd (χ.prod true) (χ.prod false) n) := rfl
      generalize altProd (χ.prod true) (χ.prod false) n = q at h1 e1
      rw [e1, HXP1SEC2Aux.act_mul, HXP1SEC2Aux.act_mul, (hE _).2.2, (hE _).2.1]
      simp only [map_neg, neg_neg]
      rw [prodJ h, prodK h]
      have e2 : tp cs j k (n + 2 + 1) = (cs.simple k * cs.simple j) * tp cs j k (n + 1) * (cs.simple k * cs.simple j)⁻¹ := (tp_succ_conj (n + 1)).symm
      rw [e2, HXP1SEC2Aux.act_mul, HXP1SEC2Aux.act_mul, ← HXP1SEC2Aux.act_mul (cs.simple k) (cs.simple j),
        ← HXP1SEC2Aux.act_mul (cs.simple k * cs.simple j)⁻¹ (cs.simple k * cs.simple j), inv_mul_cancel, map_one]
      change σ (cs.simple k * cs.simple j) (σ (tp cs j k (n + 1)) (TWU.lamV χ (σ q (simpleRoot i)))) = _
      rw [h1]

theorem tp_mod (h : Nodes χ j k) (p i : ℕ) : tp cs j k (p + i * χ.order) = tp cs j k p := by
  unfold tp
  rw [pow_add, mul_comm i, pow_mul, ← gam_order h, pow_orderOf_eq_one, one_pow, mul_one]

theorem tp_fix (hirr : IsIrreducible M) (h : Nodes χ j k) {m : ℕ} {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) :
    σ (tp cs j k (pos χ m a)) (TWU.lamV χ a.1) = TWU.lamV χ a.1 := by
  rcases label_cases ha with ⟨hp, h1, h2⟩ | ⟨i, rfl⟩
  · obtain ⟨e1, e2, e3⟩ := HXP1MCAux.pos_formula hirr χ m hp a.2
    have e1' : pos χ m a = sliceOf χ a.1 + (a.2 - 1) * χ.order := e1
    rw [e1', tp_mod h]
    have hne : {s | InSlice χ s a.1}.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      unfold sliceOf at e2
      rw [hn, Nat.sInf_empty] at e2
      omega
    have h6 := Nat.sInf_mem hne
    change InSlice χ (sliceOf χ a.1) a.1 at h6
    obtain ⟨n, hn⟩ : ∃ n, sliceOf χ a.1 = n + 1 := ⟨sliceOf χ a.1 - 1, by omega⟩
    rw [hn] at h6 ⊢
    obtain ⟨-, -, i, hi, hx⟩ := h6
    rw [Nat.add_sub_cancel] at hx
    have h7 := tp_slice h n i hi
    rw [hx] at h7
    exact h7
  · change σ _ (TWU.lamV χ (-simpleRoot i)) = TWU.lamV χ (-simpleRoot i)
    rw [HXP1MCAux.lamV_neg, map_neg]
    congr 1
    rcases h.all i with rfl | rfl
    · rw [pos_neg_j h, add_comm, tp_mod h, lam_j h]
      have e2 : tp cs i k 1 = cs.simple k := by
        unfold tp
        rw [pow_one, mul_assoc, cs.simple_mul_simple_self, mul_one]
      rw [e2, weight_fix h.ne.symm]
    · rw [pos_neg_k h, lam_k h, map_neg]
      have e2 : tp cs j i 0 = cs.simple j := by
        unfold tp
        rw [pow_zero, one_mul]
      rw [e2, weight_fix h.ne]

theorem lam_ne {m : ℕ} (h : Nodes χ j k) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) : TWU.lamV χ a.1 ≠ 0 := by
  intro h0
  have h1 := HXP1L61Aux.colour_difference cs χ a.1
  rw [h0, map_zero, map_zero, sub_zero] at h1
  rcases label_cases ha with ⟨⟨⟨w, i, hw⟩, -⟩, -⟩ | ⟨i, rfl⟩
  · have h2 : Gf a.1 a.1 = 1 := by rw [← hw]; exact F16.Glue.geometricForm_root_self cs w i
    rw [← h1, map_zero] at h2
    norm_num at h2
  · have := congrArg (fun v : B →₀ ℝ => v i) h1
    simp [simpleRoot] at this

/-- In rank 2 the stabiliser of a nonzero vector that is fixed by `t ≠ 1` is `{1, t}`. -/
theorem stab_two (h : Nodes χ j k) {v : B →₀ ℝ} (hv : v ≠ 0) {t w : W} (ht : t ≠ 1) (htv : σ t v = v) (hwv : σ w v = v) : w = 1 ∨ w = t := by
  have hdec : ∀ x : B →₀ ℝ, x = x j • simpleRoot j + x k • simpleRoot k := by
    intro x
    ext i
    rcases h.all i with rfl | rfl
    · simp [simpleRoot, h.ne.symm]
    · simp [simpleRoot, h.ne]
  have hpos : ∀ x : B →₀ ℝ, x ≠ 0 → 0 < Gf x x := fun x hx => F16.Glue.geometricForm_pos cs x hx
  let P := Gf (simpleRoot j) v
  let Q := Gf (simpleRoot k) v
  have hG : ∀ x : B →₀ ℝ, Gf x v = x j * P + x k * Q := by
    intro x
    conv_lhs => rw [hdec x]
    simp [P, Q]
  let u : B →₀ ℝ := Q • simpleRoot j - P • simpleRoot k
  have huj : u j = Q := by simp [u, simpleRoot, h.ne.symm]
  have huk : u k = -P := by simp [u, simpleRoot, h.ne]
  have hu0 : Gf u v = 0 := by rw [hG, huj, huk]; ring
  have hPQ : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra hn
    push Not at hn
    have := hpos v hv
    rw [hG, hn.1, hn.2] at this
    simp at this
  have hu : u ≠ 0 := by
    intro h0
    rw [h0] at huj huk
    simp at huj huk
    rcases hPQ with h' | h'
    · exact h' huk
    · exact h' huj.symm
  -- a vector orthogonal to `v` is a multiple of `u`
  have hmul : ∀ x : B →₀ ℝ, Gf x v = 0 → ∃ c : ℝ, x = c • u := by
    intro x hx
    rw [hG] at hx
    by_cases hQ : Q = 0
    · have hP : P ≠ 0 := hPQ.resolve_right fun h => h hQ
      have hxj : x j = 0 := by
        rw [hQ, mul_zero, add_zero] at hx
        exact (mul_eq_zero.mp hx).resolve_right hP
      refine ⟨-(x k / P), ?_⟩
      ext i
      rcases h.all i with rfl | rfl
      · rw [Finsupp.smul_apply, huj, hQ, hxj]; simp
      · rw [Finsupp.smul_apply, huk, smul_eq_mul]; field_simp
    · refine ⟨x j / Q, ?_⟩
      ext i
      rcases h.all i with rfl | rfl
      · rw [Finsupp.smul_apply, huj, smul_eq_mul]; field_simp
      · rw [Finsupp.smul_apply, huk, smul_eq_mul]
        field_simp
        linarith
  have hinv : ∀ (z : W) (x y : B →₀ ℝ), Gf (σ z x) (σ z y) = Gf x y := fun z x y => F16.Glue.geometricForm_geometricRepresentation cs z x y
  have hact : ∀ z : W, σ z v = v → σ z u = u ∨ σ z u = -u := by
    intro z hz
    obtain ⟨c, hc⟩ := hmul (σ z u) (by
      conv_lhs => rw [← hz]
      rw [hinv, hu0])
    have h1 := hinv z u u
    rw [hc] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have h2 := hpos u hu
    have h3 : c * c = 1 := by
      have : (c * c - 1) * Gf u u = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' h2.ne'
    rcases mul_self_eq_one_iff.mp h3 with rfl | rfl
    · exact Or.inl (by rw [hc, one_smul])
    · exact Or.inr (by rw [hc, neg_smul, one_smul])
  -- two elements that agree on `v` and `u` are equal
  have hfaith : ∀ y z : W, σ y v = σ z v → σ y u = σ z u → y = z := by
    intro y z h1 h2
    refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun x => ?_)
    have hvv := (hpos v hv).ne'
    obtain ⟨c, hc⟩ := hmul (x - (Gf x v / Gf v v) • v) (by
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp
      ring)
    have hx : x = (Gf x v / Gf v v) • v + c • u := by rw [← hc]; abel
    rw [hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]
  have h1v : σ (1 : W) v = v := by rw [map_one]; rfl
  have h1u : σ (1 : W) u = u := by rw [map_one]; rfl
  have htu : σ t u = -u := by
    rcases hact t htv with h' | h'
    · exact absurd (hfaith t 1 (by rw [htv, h1v]) (by rw [h', h1u])) ht
    · exact h'
  rcases hact w hwv with h' | h'
  · exact Or.inl (hfaith w 1 (by rw [hwv, h1v]) (by rw [h', h1u]))
  · exact Or.inr (hfaith w t (by rw [hwv, htv]) (by rw [h', htu]))

/-- Parity in `W`. -/
def Ev (cs : CoxeterSystem M W) (z : W) : Prop := cs.length z % 2 = 0

theorem ev_mul (z w : W) : Ev cs (z * w) ↔ (Ev cs z ↔ Ev cs w) := by
  unfold Ev
  rw [cs.length_mul_mod_two]
  omega

theorem ev_simple (i : B) : ¬ Ev cs (cs.simple i) := by
  unfold Ev
  rw [cs.length_simple]
  norm_num

theorem ev_gam (n : ℕ) : Ev cs ((cs.simple k * cs.simple j) ^ n) := by
  induction n with
  | zero => unfold Ev; rw [pow_zero, cs.length_one]
  | succ n ih =>
    have h1 := ev_simple (cs := cs) k
    have h2 := ev_simple (cs := cs) j
    rw [pow_succ, ev_mul, ev_mul]
    tauto

theorem ev_tp (p : ℕ) : ¬ Ev cs (tp cs j k p) := by
  unfold tp
  rw [ev_mul]
  exact fun h => ev_simple j (h.mp (ev_gam p))

/-- Every element of `W` of odd length is some `tp r`, `r < h`. -/
theorem odd_form (h : Nodes χ j k) (w : W) (hw : ¬ Ev cs w) : ∃ r < χ.order, w = tp cs j k r := by
  have hh : 0 < χ.order := by rw [order_eq h]; have := h.three; omega
  have hj := cs.simple_mul_simple_self j
  have hk := cs.simple_mul_simple_self k
  let g : W := cs.simple k * cs.simple j
  have hall : ∀ w : W, ∃ n : ℤ, w = g ^ n ∨ w = g ^ n * cs.simple j := by
    intro w
    refine cs.simple_induction_right (p := fun w => ∃ n : ℤ, w = g ^ n ∨ w = g ^ n * cs.simple j) w ⟨0, Or.inl (zpow_zero g).symm⟩ fun w i ih => ?_
    obtain ⟨n, rfl | rfl⟩ := ih <;> rcases h.all i with rfl | rfl
    · exact ⟨n, Or.inr rfl⟩
    · refine ⟨n + 1, Or.inr ?_⟩
      rw [zpow_add_one, mul_assoc, mul_assoc, hj, mul_one]
    · refine ⟨n, Or.inl ?_⟩
      rw [mul_assoc, hj, mul_one]
    · refine ⟨n - 1, Or.inl ?_⟩
      rw [zpow_sub_one, mul_inv_rev, cs.inv_simple, cs.inv_simple, mul_assoc]
  have hev : ∀ n : ℤ, Ev cs (g ^ n) := by
    intro n
    obtain ⟨r, hr⟩ : ∃ r : ℕ, g ^ n = g ^ r := by
      have := mem_powers_iff_mem_zpowers.mpr (Subgroup.zpow_mem_zpowers g n)
      obtain ⟨r, hr⟩ := this
      exact ⟨r, hr.symm⟩
    rw [hr]
    exact ev_gam r
  obtain ⟨n, rfl | rfl⟩ := hall w
  · exact absurd (hev n) hw
  · refine ⟨(n % χ.order).toNat, ?_, ?_⟩
    · have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < χ.order by exact_mod_cast hh)
      have h2 := Int.emod_nonneg n (show (χ.order : ℤ) ≠ 0 by exact_mod_cast hh.ne')
      omega
    · unfold tp
      congr 1
      change g ^ n = g ^ (n % χ.order).toNat
      have h2 := Int.emod_nonneg n (show (χ.order : ℤ) ≠ 0 by exact_mod_cast hh.ne')
      rw [← zpow_natCast, Int.toNat_of_nonneg h2, ← gam_order h, zpow_mod_orderOf]

theorem tp_inj (h : Nodes χ j k) {p q : ℕ} (hpq : tp cs j k p = tp cs j k q) : p ≡ q [MOD χ.order] := by
  have h1 := mul_right_cancel hpq
  rw [← gam_order h]
  exact pow_eq_pow_iff_modEq.mp h1

/-! ### The proposition -/

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {j k : B}

local notation "σ" => CoxeterSystem.geometricRepresentation cs

theorem first_step {V : Type} {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) : u = v ∨ ∃ w, G.Adj u w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact Or.inl rfl
  | cons h1 _ => exact Or.inr ⟨_, h1⟩

/-- The vertex `(a, z λ(a))`. -/
noncomputable def ph (χ : Bicolouring cs) (m : ℕ) (a : ↥(labelsM cs m)) (z : W) : FussVtx B := ⟨a.1.1, a.1.2, σ z (lamL χ a.1)⟩

/-- Adjacent labels: different and compatible. -/
def Ad (χ : Bicolouring cs) (m : ℕ) (a b : ↥(labelsM cs m)) : Prop := a ≠ b ∧ CompatP χ m a.1 b.1

theorem ph_iff (hirr : IsIrreducible M) (h : Nodes χ j k) (m : ℕ) (a : ↥(labelsM cs m)) (z : W) (b : ↥(labelsM cs m)) (w : W) :
    ph χ m a z = ph χ m b w ↔ a = b ∧ (w = z ∨ w = z * tp cs j k (pos χ m a.1)) := by
  constructor
  · intro he
    simp only [ph, FussVtx.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    have hab : a = b := Subtype.ext (Prod.ext e1 e2)
    subst hab
    refine ⟨rfl, ?_⟩
    have h1 : σ (z⁻¹ * w) (TWU.lamV χ a.1.1) = TWU.lamV χ a.1.1 := by
      rw [HXP1SEC2Aux.act_mul]
      change σ z⁻¹ (σ w (lamL χ a.1)) = _
      rw [← e3, ← HXP1SEC2Aux.act_mul, inv_mul_cancel, map_one]
      rfl
    have ht : tp cs j k (pos χ m a.1) ≠ 1 := by
      intro h2
      refine ev_tp (cs := cs) (j := j) (k := k) (pos χ m a.1) ?_
      rw [h2]
      unfold Ev
      rw [cs.length_one]
    rcases stab_two h (lam_ne h a.2) ht (tp_fix hirr h a.2) h1 with h2 | h2
    · exact Or.inl (inv_mul_eq_one.mp h2).symm
    · exact Or.inr (inv_mul_eq_iff_eq_mul.mp h2)
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · simp only [ph, FussVtx.mk.injEq, true_and]
      rw [HXP1SEC2Aux.act_mul]
      congr 1
      exact (tp_fix hirr h a.2).symm

theorem ph_vertex (hirr : IsIrreducible M) {m : ℕ} {v : FussVtx B} : {v} ∈ cpfL cs χ m ↔ ∃ a z, v = ph χ m a z := by
  rw [HXP1SEC2Aux.mem_cpfL]
  constructor
  · rintro ⟨f, hf, z, he⟩
    have hv : v ∈ pf χ f z := by rw [← he]; exact Finset.mem_singleton_self v
    obtain ⟨a, ha, hav⟩ := HXP1SEC2Aux.mem_pf.mp hv
    exact ⟨⟨a, HXP1SEC2Aux.face_sub hf ha⟩, z, hav.symm⟩
  · rintro ⟨a, z, rfl⟩
    refine ⟨{a.1}, HXP1SEC2Aux.single_face a.2, z, ?_⟩
    ext u
    rw [HXP1SEC2Aux.mem_pf, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨a.1, Finset.mem_singleton_self _, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [Finset.mem_singleton.mp hb]
      rfl

theorem ad_symm (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) (a b : ↥(labelsM cs m)) (h : Ad χ m a b) : Ad χ m b a :=
  ⟨h.1.symm, HXP1MCAux.compat_symm χ hirr hm a.2 b.2 (fun e => h.1 (Subtype.ext e)) h.2⟩

theorem ph_edge (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {u v : FussVtx B} (huv : u ≠ v) :
    ({u, v} : Finset (FussVtx B)) ∈ cpfL cs χ m ↔ ∃ a b z, Ad χ m a b ∧ u = ph χ m a z ∧ v = ph χ m b z := by
  rw [HXP1SEC2Aux.mem_cpfL]
  constructor
  · rintro ⟨f, hf, z, he⟩
    have hu : u ∈ pf χ f z := by rw [← he]; exact Finset.mem_insert_self _ _
    have hv : v ∈ pf χ f z := by rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    obtain ⟨a, ha, hau⟩ := HXP1SEC2Aux.mem_pf.mp hu
    obtain ⟨b, hb, hbv⟩ := HXP1SEC2Aux.mem_pf.mp hv
    have hab : a ≠ b := by
      rintro rfl
      exact huv (hau.symm.trans hbv)
    refine ⟨⟨a, HXP1SEC2Aux.face_sub hf ha⟩, ⟨b, HXP1SEC2Aux.face_sub hf hb⟩, z, ⟨fun e => hab (congrArg Subtype.val e), ?_⟩, hau.symm, hbv.symm⟩
    exact (HXP1SEC2Aux.face_iff.mp hf).2 a ha b hb hab
  · rintro ⟨a, b, z, hab, rfl, rfl⟩
    have hba := ad_symm hirr hm a b hab
    refine ⟨{a.1, b.1}, HXP1SEC2Aux.face_iff.mpr ⟨?_, ?_⟩, z, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact a.2
      · rw [Finset.mem_singleton.mp hx]; exact b.2
    · intro x hx y hy hxy
      have hx' := Finset.mem_insert.mp hx
      have hy' := Finset.mem_insert.mp hy
      rw [Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hxy
      · exact hab.2
      · exact hba.2
      · exact absurd rfl hxy
    · ext u
      rw [HXP1SEC2Aux.mem_pf, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨a.1, Finset.mem_insert_self _ _, rfl⟩
        · exact ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.mp hx]; exact Or.inr rfl

/-- The data of the label graph. -/
theorem label_graph (hirr : IsIrreducible M) (h : Nodes χ j k) {m : ℕ} (hm : 1 ≤ m) : ∃ ℓ : ℕ → ↥(labelsM cs m),
    (∀ n, pos χ m (ℓ n).1 = n % (m * χ.order + 2)) ∧ (∀ a, ℓ (pos χ m a.1) = a) ∧
    (∀ n i, i ≤ m → Ad χ m (ℓ n) (ℓ (n + 1 + i * χ.order))) ∧
    ∀ a b, Ad χ m a b → ∃ i ≤ m, b = ℓ (pos χ m a.1 + 1 + i * χ.order) := by
  have h3 : 3 ≤ χ.order := by rw [order_eq h]; exact h.three
  let N := m * χ.order + 2
  have hex : ∀ n, ∃ a : ↥(labelsM cs m), pos χ m a.1 = n % N := by
    intro n
    have hn := Nat.mod_lt n (show 0 < N by omega)
    obtain ⟨a, ⟨ha, hp⟩, -⟩ := label_at hirr h hm (n % N) (by change n % N < m * χ.order + 2 at hn; omega)
    exact ⟨⟨a, ha⟩, hp⟩
  choose ℓ hℓ using hex
  have hlt : ∀ a : ↥(labelsM cs m), pos χ m a.1 < N := fun a => by
    have := pos_le hirr h a.2
    omega
  have huniq : ∀ a b : ↥(labelsM cs m), pos χ m a.1 = pos χ m b.1 → a = b := by
    intro a b hab
    have hn := hlt b
    obtain ⟨c, -, hc⟩ := label_at hirr h hm (pos χ m b.1) (by change _ < m * χ.order + 2 at hn; omega)
    exact Subtype.ext ((hc _ ⟨a.2, hab⟩).trans (hc _ ⟨b.2, rfl⟩).symm)
  have hback : ∀ a, ℓ (pos χ m a.1) = a := fun a => huniq _ _ (by rw [hℓ, Nat.mod_eq_of_lt (hlt a)])
  -- compatibility by positions
  have hcomp : ∀ a b : ↥(labelsM cs m), pos χ m a.1 < pos χ m b.1 → (CompatP χ m a.1 b.1 ↔ (pos χ m b.1 - pos χ m a.1) % χ.order = 1) :=
    fun a b hab => compat_pos hirr hm _ χ j k h a.1 a.2 b.1 b.2 rfl hab
  refine ⟨ℓ, hℓ, hback, fun n i hi => ?_, fun a b hab => ?_⟩
  · have hiN : i * χ.order ≤ m * χ.order := Nat.mul_le_mul_right _ hi
    have hp := hℓ n
    have hq := hℓ (n + 1 + i * χ.order)
    have hnN := Nat.mod_lt n (show 0 < N by omega)
    have hq' : (n + 1 + i * χ.order) % N = (n % N + 1 + i * χ.order) % N := by
      rw [add_assoc, add_assoc, Nat.mod_add_mod]
    change _ < m * χ.order + 2 at hnN
    by_cases hc : n % N + 1 + i * χ.order < N
    · rw [hq', Nat.mod_eq_of_lt hc] at hq
      have hltp : pos χ m (ℓ n).1 < pos χ m (ℓ (n + 1 + i * χ.order)).1 := by rw [hp, hq]; omega
      refine ⟨fun e => by rw [← e] at hltp; exact lt_irrefl _ hltp, (hcomp _ _ hltp).mpr ?_⟩
      rw [hp, hq]
      have : n % N + 1 + i * χ.order - n % N = 1 + i * χ.order := by omega
      rw [this, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
    · have e1 : (n % N + 1 + i * χ.order) % N = n % N + 1 + i * χ.order - N := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by change _ < m * χ.order + 2; omega)
      rw [hq', e1] at hq
      have hltp : pos χ m (ℓ (n + 1 + i * χ.order)).1 < pos χ m (ℓ n).1 := by
        rw [hp, hq]
        change _ - (m * χ.order + 2) < _
        omega
      have hcq := (hcomp _ _ hltp).mpr (by
        rw [hp, hq]
        have e2 : (m - i) * χ.order = m * χ.order - i * χ.order := Nat.sub_mul _ _ _
        have : n % N - (n % N + 1 + i * χ.order - N) = 1 + (m - i) * χ.order := by
          rw [e2]
          change _ - (_ - (m * χ.order + 2)) = _
          change ¬ _ < m * χ.order + 2 at hc
          omega
        rw [this, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega))
      exact ad_symm hirr hm _ _ ⟨fun e => by rw [e] at hltp; exact lt_irrefl _ hltp, hcq⟩
  · have ha := hlt a
    have hb := hlt b
    change _ < m * χ.order + 2 at ha hb
    rcases lt_trichotomy (pos χ m a.1) (pos χ m b.1) with hl | he | hl
    · have h1 := (hcomp a b hl).mp hab.2
      have h2 := Nat.div_add_mod (pos χ m b.1 - pos χ m a.1) χ.order
      rw [h1, mul_comm] at h2
      set i := (pos χ m b.1 - pos χ m a.1) / χ.order
      refine ⟨i, ?_, ?_⟩
      · by_contra hi
        have := Nat.mul_le_mul_right χ.order (show m + 1 ≤ i by omega)
        rw [Nat.add_mul] at this
        omega
      · have : pos χ m a.1 + 1 + i * χ.order = pos χ m b.1 := by omega
        rw [this, hback]
    · exact absurd (huniq a b he) hab.1
    · have h1 := (hcomp b a hl).mp (ad_symm hirr hm a b hab).2
      have h2 := Nat.div_add_mod (pos χ m a.1 - pos χ m b.1) χ.order
      rw [h1, mul_comm] at h2
      set i := (pos χ m a.1 - pos χ m b.1) / χ.order
      have him : i ≤ m := by
        by_contra hi
        have := Nat.mul_le_mul_right χ.order (show m + 1 ≤ i by omega)
        rw [Nat.add_mul] at this
        omega
      refine ⟨m - i, Nat.sub_le m i, huniq _ _ ?_⟩
      have e2 : (m - i) * χ.order = m * χ.order - i * χ.order := Nat.sub_mul _ _ _
      have hiN : i * χ.order ≤ m * χ.order := Nat.mul_le_mul_right _ him
      have e3 : pos χ m a.1 + 1 + (m - i) * χ.order = pos χ m b.1 + N := by
        change _ = _ + (m * χ.order + 2)
        omega
      rw [hℓ, e3, Nat.add_mod_right, Nat.mod_eq_of_lt (hlt b)]

theorem prop76 : PROP76 := by
  classical
  intro B W _ _ M _ _ cs hirr h2 χ m hm
  obtain ⟨j, k, h⟩ := nodes_exist hirr h2 χ
  have h3 : 3 ≤ χ.order := by rw [order_eq h]; exact h.three
  obtain ⟨ℓ, hℓ, hback, hadj, hnbr⟩ := label_graph hirr h hm
  have hK := HXP1T51ASAux.cpfL_complex cs χ m
  let t : ↥(labelsM cs m) → W := fun a => tp cs j k (pos χ m a.1)
  have hφ := ph_iff hirr h m
  have hmN : m * 3 ≤ m * χ.order := Nat.mul_le_mul_left m h3
  have hinjℓ : ∀ p q, p < m * χ.order + 2 → q < m * χ.order + 2 → ℓ p = ℓ q → p = q := by
    intro p q hp hq he
    have h1 := hℓ p
    rw [he, hℓ q, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at h1
    exact h1.symm
  have hper : ∀ n, ℓ (n + (m * χ.order + 2)) = ℓ n := by
    intro n
    rw [← hback (ℓ (n + (m * χ.order + 2))), ← hback (ℓ n), hℓ, hℓ, Nat.add_mod_right]
  have hEvt : ∀ a z, Ev cs (z * t a) ↔ ¬ Ev cs z := by
    intro a z
    have := ev_tp (cs := cs) (j := j) (k := k) (pos χ m a.1)
    change Ev cs (z * tp cs j k (pos χ m a.1)) ↔ _
    rw [ev_mul]
    tauto
  have hne : ∀ a b, Ad χ m a b → t a ≠ t b := by
    intro a b hab he
    have key : ∀ a b : ↥(labelsM cs m), pos χ m a.1 < pos χ m b.1 → CompatP χ m a.1 b.1 → t a ≠ t b := by
      intro a b hl hc he
      have h1 := (compat_pos hirr hm _ χ j k h a.1 a.2 b.1 b.2 rfl hl).mp hc
      have h4 := (Nat.modEq_iff_dvd' hl.le).mp (tp_inj h he)
      have h5 := Nat.mod_eq_zero_of_dvd h4
      omega
    rcases lt_trichotomy (pos χ m a.1) (pos χ m b.1) with hl | hl | hl
    · exact key a b hl hab.2 he
    · exact hab.1 (by rw [← hback a, ← hback b, hl])
    · exact key b a hl (ad_symm hirr hm a b hab).2 he.symm
  have hdeg : ∀ a, ∃ A : Finset ↥(labelsM cs m), m + 1 ≤ A.card ∧ ∀ b ∈ A, Ad χ m a b := by
    intro a
    refine ⟨(Finset.range (m + 1)).image fun i => ℓ (pos χ m a.1 + 1 + i * χ.order), ?_, fun b hb => ?_⟩
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi i' hi' he
      have hi1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hi2 := Finset.mem_range.mp (Finset.mem_coe.mp hi')
      have e1 : (pos χ m a.1 + 1 + i * χ.order) % (m * χ.order + 2) = (pos χ m a.1 + 1 + i' * χ.order) % (m * χ.order + 2) := by
        rw [← hℓ, ← hℓ]
        exact congrArg (fun x : ↥(labelsM cs m) => pos χ m x.1) he
      have e2 : i * χ.order ≡ i' * χ.order [MOD m * χ.order + 2] := Nat.ModEq.add_left_cancel' _ e1
      have l1 := Nat.mul_le_mul_right χ.order (show i ≤ m by omega)
      have l2 := Nat.mul_le_mul_right χ.order (show i' ≤ m by omega)
      have e3 := Nat.ModEq.eq_of_lt_of_lt e2 (by omega) (by omega)
      exact Nat.eq_of_mul_eq_mul_right (by omega) e3
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
      have h1 := hadj (pos χ m a.1) i (by have := Finset.mem_range.mp hi; omega)
      rw [hback] at h1
      exact h1
  have hmany : ∀ z w, (Ev cs z ↔ ¬ Ev cs w) → ∃ A : Finset ↥(labelsM cs m), m ≤ A.card ∧ ∀ a ∈ A, z * t a = w := by
    intro z w hzw
    have h1 : ¬ Ev cs (z⁻¹ * w) := by
      rw [ev_mul]
      have : Ev cs z⁻¹ ↔ Ev cs z := by unfold Ev; rw [cs.length_inv]
      tauto
    obtain ⟨r, hr, he⟩ := odd_form h _ h1
    have hbd : ∀ i < m, r + i * χ.order < m * χ.order + 2 := by
      intro i hi
      have := Nat.mul_le_mul_right χ.order (show i + 1 ≤ m by omega)
      rw [Nat.add_mul] at this
      omega
    refine ⟨(Finset.range m).image fun i => ℓ (r + i * χ.order), ?_, fun a ha => ?_⟩
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi i' hi' he'
      have e3 := hinjℓ _ _ (hbd i (Finset.mem_range.mp (Finset.mem_coe.mp hi))) (hbd i' (Finset.mem_range.mp (Finset.mem_coe.mp hi'))) he'
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < χ.order) (Nat.add_left_cancel e3)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      change z * tp cs j k (pos χ m (ℓ (r + i * χ.order)).1) = w
      rw [hℓ, Nat.mod_eq_of_lt (hbd i (Finset.mem_range.mp hi)), tp_mod h, ← he]
      group
  have hthree : ∀ e : Prop, ∃ x : Fin 3 → W, Function.Injective x ∧ ∀ i, (Ev cs (x i) ↔ e) := by
    intro e
    have hinj : ∀ p q, p < 3 → q < 3 → (cs.simple k * cs.simple j) ^ p = (cs.simple k * cs.simple j) ^ q → p = q := by
      intro p q hp hq he
      refine pow_injOn_Iio_orderOf ?_ ?_ he <;> rw [gam_order h] <;> exact Set.mem_Iio.mpr (by omega)
    by_cases he : e
    · refine ⟨fun i => (cs.simple k * cs.simple j) ^ i.1, fun a b hab => Fin.ext (hinj _ _ a.2 b.2 hab), fun i => ?_⟩
      exact ⟨fun _ => he, fun _ => ev_gam _⟩
    · refine ⟨fun i => tp cs j k i.1, fun a b hab => Fin.ext (hinj _ _ a.2 b.2 (mul_right_cancel hab)), fun i => ?_⟩
      exact ⟨fun h' => absurd h' (ev_tp _), fun h' => absurd h' he⟩
  have ht2 : ∀ a, t a * t a = 1 := by
    intro a
    have h1 := (hφ a 1 a (t a * t a)).mp (by
      have e1 := (hφ a 1 a (1 * t a)).mpr ⟨rfl, Or.inr rfl⟩
      have e2 := (hφ a (1 * t a) a (1 * t a * t a)).mpr ⟨rfl, Or.inr rfl⟩
      rw [one_mul] at e1 e2
      exact e1.trans e2)
    rcases h1.2 with h4 | h4
    · exact h4
    · exfalso
      have h5 : t a = 1 := by
        change t a * t a = 1 * t a at h4
        rw [one_mul] at h4
        exact mul_eq_left.mp h4
      have h6 := hEvt a 1
      rw [h5, mul_one] at h6
      tauto
  have hcon : ∀ Y : Finset ↥(labelsM cs m), Y.card ≤ m → ∀ a b, a ∉ Y → b ∉ Y → ReflTransGen (fun x y => Ad χ m x y ∧ x ∉ Y ∧ y ∉ Y) a b :=
    fun Y hY => circulant (by omega) ℓ (fun a => ⟨_, hback a⟩) hper hinjℓ (Ad χ m) (ad_symm hirr hm) hadj Y hY
  have hlab : Nonempty ↥(labelsM cs m) := ⟨ℓ 0⟩
  -- connection after the removal of at most `2 m + 1` vertices
  have hmain : ∀ S : Finset (FussVtx B), S.card ≤ 2 * m + 1 → ∀ u v, {u} ∈ cpfL cs χ m → {v} ∈ cpfL cs χ m → u ∉ S → v ∉ S →
      ReflTransGen (Stp (ph χ m) (Ad χ m) S) u v := by
    intro S hS u v hu hv huS hvS
    obtain ⟨a, z, rfl⟩ := (ph_vertex hirr).mp hu
    obtain ⟨b, w, rfl⟩ := (ph_vertex hirr).mp hv
    exact sheets t (ph χ m) (Ad χ m) (Ev cs) m S hφ hEvt ht2 (ad_symm hirr hm) hne hmany hdeg hcon hthree hm hS hlab a z b w huS hvS
  have hstep : ∀ S u v, Stp (ph χ m) (Ad χ m) S u v → u ≠ v ∧ ({u, v} : Finset (FussVtx B)) ∈ cpfL cs χ m := by
    rintro S u v ⟨-, -, x, y, z, hxy, rfl, rfl⟩
    have hn : ph χ m x z ≠ ph χ m y z := fun he => hxy.1 ((hφ _ _ _ _).mp he).1
    exact ⟨hn, (ph_edge hirr hm hn).mpr ⟨x, y, z, hxy, rfl, rfl⟩⟩
  -- two vertices remain
  have hrest : ∀ S : Finset (FussVtx B), S.card ≤ 2 * m + 1 → ∃ u v, u ≠ v ∧ {u} ∈ cpfL cs χ m ∧ {v} ∈ cpfL cs χ m ∧ u ∉ S ∧ v ∉ S := by
    intro S hS
    let P : Finset (FussVtx B) := (Finset.range (m * χ.order + 2)).image fun n => ph χ m (ℓ n) 1
    have hP : P.card = m * χ.order + 2 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro p hp q hq he
      exact hinjℓ p q (Finset.mem_range.mp (Finset.mem_coe.mp hp)) (Finset.mem_range.mp (Finset.mem_coe.mp hq)) ((hφ _ _ _ _).mp he).1
    have h1 : 1 < (P \ S).card := by
      have := Finset.le_card_sdiff S P
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
    have hver : ∀ u ∈ P, {u} ∈ cpfL cs χ m := fun u hu => by
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hu
      exact (ph_vertex hirr).mpr ⟨_, _, rfl⟩
    exact ⟨u, v, huv, hver u (Finset.mem_sdiff.mp hu).1, hver v (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hu).2, (Finset.mem_sdiff.mp hv).2⟩
  -- the faces have at most two vertices
  have hface : ∀ s ∈ cpfL cs χ m, s.card ≤ 2 := by
    intro s hs
    obtain ⟨f, hf, z, rfl⟩ := HXP1SEC2Aux.mem_cpfL.mp hs
    obtain ⟨C, hC, hfC⟩ := P1MIN4.lem43b_proved B W M cs hirr χ m hm f hf
    have h1 : (pf χ f z).card ≤ f.card := Finset.card_image_le
    have h4 := Finset.card_le_card hfC
    rw [hC.2, h2] at h4
    omega
  have hmemrem : ∀ (S : Finset (FussVtx B)) s, s ∈ rem (cpfL cs χ m) S ↔ s ∈ cpfL cs χ m ∧ Disjoint s S := fun S s => Finset.mem_filter
  have hremK : ∀ S : Finset (FussVtx B), IsComplex (rem (cpfL cs χ m) S) := fun S =>
    ⟨(hmemrem S _).mpr ⟨hK.1, Finset.disjoint_empty_left S⟩, fun s hs t' ht' =>
      (hmemrem S _).mpr ⟨hK.2 s ((hmemrem S s).mp hs).1 t' ht', Finset.disjoint_of_subset_left ht' ((hmemrem S s).mp hs).2⟩⟩
  have hver1 : ∀ (S : Finset (FussVtx B)) v, {v} ∈ rem (cpfL cs χ m) S ↔ {v} ∈ cpfL cs χ m ∧ v ∉ S := fun S v => by
    rw [hmemrem, Finset.disjoint_singleton_left]
  have hshell : ∀ S : Finset (FussVtx B), S.card ≤ 2 * m + 1 → SHL.Shellable (rem (cpfL cs χ m) S) ∧ dim (rem (cpfL cs χ m) S) = 1 := by
    intro S hS
    refine graph_shell (hremK S) (fun s hs => hface s ((hmemrem S s).mp hs).1) ?_ fun u v hu hv => ?_
    · obtain ⟨u, v, h1, h4, h5, h6, h7⟩ := hrest S hS
      exact ⟨u, v, h1, (hver1 S u).mpr ⟨h4, h6⟩, (hver1 S v).mpr ⟨h5, h7⟩⟩
    · obtain ⟨hu1, hu2⟩ := (hver1 S u).mp hu
      obtain ⟨hv1, hv2⟩ := (hver1 S v).mp hv
      have h1 := hmain S hS u v hu1 hv1 hu2 hv2
      have hgo : ∀ x y, Stp (ph χ m) (Ad χ m) S x y → x ≠ y ∧ ({x, y} : Finset (FussVtx B)) ∈ rem (cpfL cs χ m) S := by
        intro x y hxy
        obtain ⟨h4, h5⟩ := hstep S x y hxy
        refine ⟨h4, (hmemrem S _).mpr ⟨h5, ?_⟩⟩
        rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
        exact ⟨hxy.1, hxy.2.1⟩
      clear hu hv hu1 hu2 hv1 hv2
      induction h1 with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail (hgo _ _ h)
  have hrem0 : rem (cpfL cs χ m) ∅ = cpfL cs χ m := by
    ext s
    rw [hmemrem]
    exact and_iff_left (Finset.disjoint_empty_right s)
  have hdim : dim (cpfL cs χ m) = 1 := by
    have h1 := (hshell ∅ (by rw [Finset.card_empty]; omega)).2
    rwa [hrem0] at h1
  have hconn : ∀ S : Finset (FussVtx B), S.card ≤ 2 * m + 1 → (gr (cpfL cs χ m) S).Connected := by
    intro S hS
    obtain ⟨u0, -, -, h4, -, h6, -⟩ := hrest S hS
    have hne0 : Nonempty {v : FussVtx B // {v} ∈ cpfL cs χ m ∧ v ∉ S} := ⟨⟨u0, h4, h6⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩
    have h1 := hmain S hS u v hu1 hv1 hu2 hv2
    have hgo : ∀ y, ReflTransGen (Stp (ph χ m) (Ad χ m) S) u y → ∀ (hy1 : {y} ∈ cpfL cs χ m) (hy2 : y ∉ S), (gr (cpfL cs χ m) S).Reachable ⟨u, hu1, hu2⟩ ⟨y, hy1, hy2⟩ := by
      intro y hy
      induction hy with
      | refl => intro _ _; exact SimpleGraph.Reachable.refl _
      | @tail x y _ hxy ih =>
        intro hy1 hy2
        obtain ⟨h4, h5⟩ := hstep S x y hxy
        have hx1 : {x} ∈ cpfL cs χ m := hK.2 _ h5 _ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        refine (ih hx1 hxy.1).trans (SimpleGraph.Adj.reachable ?_)
        exact ⟨h4, h5⟩
    exact hgo v h1 hv1 hv2
  -- the neighbours of one vertex
  let a0 := ℓ 0
  let Nb : Finset ↥(labelsM cs m) := Finset.univ.filter fun b => Ad χ m a0 b
  have hNb : Nb.card ≤ m + 1 := by
    have hsub : Nb ⊆ (Finset.range (m + 1)).image fun i => ℓ (pos χ m a0.1 + 1 + i * χ.order) := by
      intro b hb
      obtain ⟨i, hi, he⟩ := hnbr a0 b (Finset.mem_filter.mp hb).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), he.symm⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_range]
  let S0 : Finset (FussVtx B) := (Nb.image fun b => ph χ m b 1) ∪ Nb.image fun b => ph χ m b (t a0)
  have hS0 : S0.card ≤ 2 * m + 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (Nb.image fun b => ph χ m b 1).card ≤ Nb.card := Finset.card_image_le
    have h4 : (Nb.image fun b => ph χ m b (t a0)).card ≤ Nb.card := Finset.card_image_le
    omega
  have hout : ∀ z, ph χ m a0 z ∉ S0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz <;> obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hz <;>
      exact (Finset.mem_filter.mp hb).2.1 ((hφ _ _ _ _).mp he).1.symm
  have hiso : ∀ u, ph χ m a0 1 ≠ u → ({ph χ m a0 1, u} : Finset (FussVtx B)) ∈ cpfL cs χ m → u ∈ S0 := by
    intro u hu hf
    obtain ⟨a, b, z, hab, e1, rfl⟩ := (ph_edge hirr hm hu).mp hf
    obtain ⟨rfl, h4⟩ := (hφ _ _ _ _).mp e1
    have hbN : b ∈ Nb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    rcases h4 with rfl | h4
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hbN, rfl⟩)
    · rw [one_mul] at h4
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbN, by rw [h4]⟩)
  have hv0 : {ph χ m a0 1} ∈ cpfL cs χ m := (ph_vertex hirr).mpr ⟨_, _, rfl⟩
  have hnot : ¬ (gr (cpfL cs χ m) S0).Connected := by
    intro hc
    have hg : cs.simple k * cs.simple j ≠ 1 := by
      intro h1
      have h4 := gam_order h
      rw [h1, orderOf_one] at h4
      omega
    have hw : ph χ m a0 1 ≠ ph χ m a0 (cs.simple k * cs.simple j) := by
      intro he
      rcases ((hφ _ _ _ _).mp he).2 with h1 | h1
      · exact hg h1
      · have h4 := ev_gam (cs := cs) (j := j) (k := k) 1
        rw [pow_one, h1, one_mul] at h4
        exact ev_tp _ h4
    rcases first_step (hc.preconnected ⟨ph χ m a0 1, hv0, hout 1⟩ ⟨ph χ m a0 (cs.simple k * cs.simple j), (ph_vertex hirr).mpr ⟨_, _, rfl⟩, hout _⟩) with h1 | ⟨u, h1⟩
    · exact hw (congrArg Subtype.val h1)
    · exact u.2.2 (hiso u.1 h1.1 h1.2)
  have hS0' : S0.card = 2 * m + 2 := by
    by_contra hn
    exact hnot (hconn S0 (by omega))
  refine ⟨hdim, hconn, ⟨S0, hS0', hnot⟩, fun S hS => ?_, fun hk => ?_⟩
  · obtain ⟨h1, h4⟩ := hshell S (by omega)
    exact ⟨HXP1C75AAux.isCM_of_shellable _ h1, by rw [h4, hdim]⟩
  · obtain ⟨h1, h4⟩ := hk S0 (by omega)
    have hpure := isPure_of_isCM h1
    have hfac : {ph χ m a0 1} ∈ facets (rem (cpfL cs χ m) S0) := by
      refine Finset.mem_filter.mpr ⟨(hver1 S0 _).mpr ⟨hv0, hout 1⟩, fun s hs hsub => ?_⟩
      by_contra hne'
      obtain ⟨u, hu, hu'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩)
      obtain ⟨h5, h6⟩ := (hmemrem S0 s).mp hs
      have h7 : ({ph χ m a0 1, u} : Finset (FussVtx B)) ∈ cpfL cs χ m := hK.2 s h5 _ (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hsub (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton.mp hx]; exact hu)
      have h8 := hiso u (fun e => hu' (by rw [e]; exact Finset.mem_singleton_self u)) h7
      exact Finset.disjoint_left.mp h6 hu h8
    have h9 := hpure _ hfac
    rw [h4, hdim, Finset.card_singleton] at h9
    norm_num at h9

end Main

end Rank2

end HXP1CONNAux

theorem P1CONN.unitProof_P1CONN : P1CONN.UNIT_P1CONN := HXP1CONNAux.prop76
