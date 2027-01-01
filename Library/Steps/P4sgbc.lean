/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4l31e

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4SGBC

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The converse: a component of `Z(w)` of type `D_(2k)` on which `w` acts as an element of its group is an odd branch component. -/
def UNIT_P4SGBC : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (C : Set (Q.B →₀ ℝ)), IsCompS Q (RHOP.Zs Q w) C →
    (∃ k : ℕ, 2 ≤ k ∧ ∃ e : Fin (2 * k) ≃ C, ∀ a b : Fin (2 * k), bf Q (e a) (e b) = P4L31E.DGram (2 * k) a b) →
    (∃ v : Q.G, (∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x) ∧ ∀ c ∈ C, grp Q w c = grp Q v c) →
    C ∈ RHOP.oddComps Q w

end P4SGBC

namespace HXP4SGBCAux

open F1 F16 F18 HXT486 HXRF RSIDE DIMC P4L31E

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private theorem mem_of_adjacent_iff {m : ℕ} {P : Fin m → Prop}
    (hstep : ∀ i j : Fin m, i.val + 1 = j.val → (P i ↔ P j))
    {i : Fin m} (hi : P i) (j : Fin m) : P j := by
  have hpos : 0 < m := by
    have := i.isLt
    omega
  have hzero (t : ℕ) (ht : t < m) :
      P ⟨t, ht⟩ ↔ P ⟨0, hpos⟩ := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t < m := by omega
      exact (hstep ⟨t, ht'⟩ ⟨t + 1, ht⟩ rfl).symm.trans (ih ht')
  exact (hzero j.val j.isLt).mpr ((hzero i.val i.isLt).mp hi)

/-- The branch of the `D_n` diagram has odd arms when `n - 3` is odd. -/
theorem exists_oddShape_of_dGram {Q : CoxFactor} {Z C : Set (Q.B →₀ ℝ)} {n : ℕ}
    (hn : 4 ≤ n) (hodd : Odd (n - 3)) (hC : IsCompS Q Z C) (e : Fin n ≃ C)
    (hGram : ∀ i j : Fin n, bf Q (e i) (e j) = DGram n i j) :
    ∃ b, OddShape Q Z C b := by
  classical
  let f (i : Fin n) : Q.B →₀ ℝ := (e i).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hmem (i : Fin n) : f i ∈ C := (e i).property
  have hsurj (x : Q.B →₀ ℝ) (hx : x ∈ C) : ∃ i, f i = x := by
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hAdj (i j : Fin n) : Jn Q (f i) (f j) ↔ DAdj n i j := by
    by_cases hij : i = j
    · subst j
      have hii : ¬ DAdj n i i := by
        unfold DAdj
        omega
      simp [Jn, hii]
    · have hne : f i ≠ f j := fun h => hij (hf h)
      have hfGram : bf Q (f i) (f j) = DGram n i j := hGram i j
      rw [Jn, hfGram]
      by_cases hadj : DAdj n i j
      · norm_num [DGram, hij, hadj, hne]
      · simp [DGram, hij, hadj]
  let b : Fin n := ⟨n - 3, by omega⟩
  let prev : Fin n := ⟨n - 4, by omega⟩
  let leaf₁ : Fin n := ⟨n - 2, by omega⟩
  let leaf₂ : Fin n := ⟨n - 1, by omega⟩
  have hneighbors (i : Fin n) : DAdj n b i ↔ i = prev ∨ i = leaf₁ ∨ i = leaf₂ := by
    unfold DAdj
    simp only [← Fin.val_inj, b, prev, leaf₁, leaf₂]
    omega
  refine ⟨f b, hC, hmem b, ?_, ?_⟩
  · have hne {i j : Fin n} (h : i.val ≠ j.val) : f i ≠ f j :=
      fun he => h (congrArg Fin.val (hf he))
    refine Set.ncard_eq_three.mpr ⟨f prev, f leaf₁, f leaf₂, hne ?_, hne ?_, hne ?_, ?_⟩
    · change n - 4 ≠ n - 2
      omega
    · change n - 4 ≠ n - 1
      omega
    · change n - 2 ≠ n - 1
      omega
    · ext x
      constructor
      · rintro ⟨hx, hadj⟩
        obtain ⟨i, rfl⟩ := hsurj x hx
        rcases (hneighbors i).mp ((hAdj b i).mp hadj) with rfl | rfl | rfl <;> simp
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl | rfl)
        · exact ⟨hmem prev, (hAdj b prev).mpr ((hneighbors prev).mpr (Or.inl rfl))⟩
        · exact ⟨hmem leaf₁, (hAdj b leaf₁).mpr ((hneighbors leaf₁).mpr (Or.inr (Or.inl rfl)))⟩
        · exact ⟨hmem leaf₂, (hAdj b leaf₂).mpr ((hneighbors leaf₂).mpr (Or.inr (Or.inr rfl)))⟩
  · intro D hD
    have hdeleted (x : Q.B →₀ ℝ) (hx : x ∈ C \ {f b}) :
        ∃ i : Fin n, i ≠ b ∧ f i = x := by
      obtain ⟨i, hi⟩ := hsurj x hx.1
      refine ⟨i, ?_, hi⟩
      rintro rfl
      exact hx.2 (Set.mem_singleton_iff.mpr hi.symm)
    -- Every remaining edge has both endpoints on the long arm.
    have hbelow {i j : Fin n} (hib : i ≠ b) (hjb : j ≠ b)
        (h : Jn Q (f i) (f j)) : i.val < n - 3 ∧ j.val < n - 3 := by
      have hi : i.val ≠ n - 3 := fun he => hib (Fin.ext he)
      have hj : j.val ≠ n - 3 := fun he => hjb (Fin.ext he)
      have hadj := (hAdj i j).mp h
      unfold DAdj at hadj
      omega
    obtain ⟨x, hx⟩ := hD.2.1
    obtain ⟨i, hib, rfl⟩ := hdeleted x (hD.1 hx)
    by_cases hi : i.val < n - 3
    · let index := Fin.castLE (show n - 3 ≤ n by omega)
      let path (j : Fin (n - 3)) := f (index j)
      have hindex (j : Fin (n - 3)) : index j ≠ b := by
        intro h
        have he : j.val = n - 3 := congrArg Fin.val h
        have := j.isLt
        omega
      have hpathMem (a : Fin n) (ha : a.val < n - 3) : f a ∈ Set.range path := by
        refine ⟨⟨a.val, ha⟩, ?_⟩
        exact congrArg f (Fin.ext rfl)
      have hstep (a d : Fin (n - 3)) (h : a.val + 1 = d.val) :
          Jn Q (path a) (path d) ∧ Jn Q (path d) (path a) := by
        have hd := d.isLt
        have hchain : a.val + 1 = d.val ∧ d.val + 2 ≤ n := ⟨h, by omega⟩
        exact ⟨(hAdj (index a) (index d)).mpr (Or.inl hchain),
          (hAdj (index d) (index a)).mpr (Or.inr (Or.inl hchain))⟩
      have hPath : IsCompS Q (C \ {f b}) (Set.range path) := by
        refine ⟨?_, ⟨f i, hpathMem i hi⟩, ?_, ?_⟩
        · rintro _ ⟨j, rfl⟩
          refine ⟨hmem (index j), ?_⟩
          intro h
          exact hindex j (hf (Set.mem_singleton_iff.mp h))
        · rintro _ ⟨j, rfl⟩ y hy hjy
          obtain ⟨a, hab, rfl⟩ := hdeleted y hy
          exact hpathMem a (hbelow (hindex j) hab hjy).2
        · intro S hS hSne hSclosed
          obtain ⟨x, hxS⟩ := hSne
          obtain ⟨a, rfl⟩ := hS hxS
          refine Set.Subset.antisymm hS ?_
          rintro _ ⟨j, rfl⟩
          refine mem_of_adjacent_iff (P := fun t => path t ∈ S) ?_ hxS j
          intro s t h
          have hst := hstep s t h
          exact ⟨fun hs => hSclosed _ hs _ ⟨t, rfl⟩ hst.1,
            fun ht => hSclosed _ ht _ ⟨s, rfl⟩ hst.2⟩
      have hEq := HXRHOPAux.comp_eq Q (C \ {f b}) D (Set.range path) (f i)
        hD hPath hx (hpathMem i hi)
      have hInjective : Function.Injective path := by
        intro a d h
        have he : index a = index d := hf h
        exact Fin.ext (congrArg (fun t : Fin n => t.val) he)
      rw [hEq, Set.ncard_range_of_injective hInjective, Nat.card_fin]
      exact hodd
    · have hSingle : ({f i} : Set (Q.B →₀ ℝ)) = D := by
        refine hD.2.2.2 _ (Set.singleton_subset_iff.mpr hx) ⟨f i, Set.mem_singleton _⟩ ?_
        intro x hx' y hy hxy
        have he : x = f i := Set.mem_singleton_iff.mp hx'
        subst x
        obtain ⟨j, hjb, rfl⟩ := hdeleted y (hD.1 hy)
        exact (hi (hbelow hib hjb hxy).1).elim
      rw [← hSingle, Set.ncard_singleton]
      exact ⟨0, rfl⟩

end HXP4SGBCAux

theorem P4SGBC.unitProof_P4SGBC : P4SGBC.UNIT_P4SGBC := by
  intro Q w C hC hType hAct
  obtain ⟨k, hk, e, hGram⟩ := hType
  have hrank : 4 ≤ 2 * k := by omega
  have hodd : Odd (2 * k - 3) := ⟨k - 2, by omega⟩
  obtain ⟨b, hb⟩ := HXP4SGBCAux.exists_oddShape_of_dGram hrank hodd hC e hGram
  exact ⟨b, hb, hAct⟩
