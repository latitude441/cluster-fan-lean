/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.Unfold

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*}

/-- The unfolded path: `f k = t (n - k)` for `k ≤ n` (the half `t` reversed) and `f k = ι (t (k - (n + 1)))` for
`k > n` (its image under `ι`). -/
def unfoldPath (ι : B → B) (n : ℕ) (t : Fin (n + 1) → B) (k : Fin (2 * (n + 1))) : B :=
  if (k : ℕ) ≤ n then t ⟨n - k, by omega⟩ else ι (t ⟨k - (n + 1), by omega⟩)

/-- On the first half, `f k = t a` with `k + a = n`. -/
theorem unfoldPath_lo (ι : B → B) (n : ℕ) (t : Fin (n + 1) → B) (k : Fin (2 * (n + 1))) (a : Fin (n + 1))
    (h : (k : ℕ) + a = n) : unfoldPath ι n t k = t a := by
  have hk : (k : ℕ) ≤ n := by omega
  rw [unfoldPath, ite_eq_left hk]
  congr 1
  exact Fin.ext (show n - (k : ℕ) = a by omega)

/-- On the second half, `f k = ι (t a)` with `k = n + 1 + a`. -/
theorem unfoldPath_hi (ι : B → B) (n : ℕ) (t : Fin (n + 1) → B) (k : Fin (2 * (n + 1))) (a : Fin (n + 1))
    (h : (k : ℕ) = n + 1 + a) : unfoldPath ι n t k = ι (t a) := by
  have hk : ¬ (k : ℕ) ≤ n := by omega
  rw [unfoldPath, ite_eq_right hk]
  congr 2
  exact Fin.ext (show (k : ℕ) - (n + 1) = a by omega)

/-- Every position lies on one of the two halves. -/
theorem unfoldPath_cases (ι : B → B) (n : ℕ) (t : Fin (n + 1) → B) (k : Fin (2 * (n + 1))) :
    (∃ a : Fin (n + 1), (k : ℕ) + a = n ∧ unfoldPath ι n t k = t a) ∨
      (∃ a : Fin (n + 1), (k : ℕ) = n + 1 + a ∧ unfoldPath ι n t k = ι (t a)) := by
  by_cases hk : (k : ℕ) ≤ n
  · have h : (k : ℕ) + (⟨n - k, by omega⟩ : Fin (n + 1)) = n := by
      show (k : ℕ) + (n - k) = n
      omega
    exact Or.inl ⟨_, h, unfoldPath_lo ι n t k _ h⟩
  · have h : (k : ℕ) = n + 1 + (⟨k - (n + 1), by omega⟩ : Fin (n + 1)) := by
      show (k : ℕ) = n + 1 + (k - (n + 1))
      omega
    exact Or.inr ⟨_, h, unfoldPath_hi ι n t k _ h⟩

/-- **Unfolding a half** (export). -/
theorem isOddHUPath_of_half (M : CoxeterMatrix B) (ι : B → B) (K0 T : Finset B) (u : B) (n : ℕ)
    (t : Fin (n + 1) → B) (hmaps : ∀ i ∈ K0, ι i ∈ K0) (hinv : ∀ i ∈ K0, ι (ι i) = i)
    (hM : ∀ i ∈ K0, ∀ j ∈ K0, M (ι i) (ι j) = M i j) (hTK : T ⊆ K0)
    (hpart : ∀ i ∈ K0, i ∈ T ↔ ι i ∉ T)
    (hedge : ∀ x ∈ T, ∀ y ∈ K0, y ∉ T → M x y ≠ 2 → x = u ∧ y = ι u)
    (ht : IsLabel3Path M t) (ht0 : t 0 = u) (hrange : Set.range t = (T : Set B))
    (hodd : Odd (M u (ι u))) (h3 : M u (ι u) = 3 ∨ n = 0) :
    ∃ f : Fin (2 * (n + 1)) → B, IsOddHUPath M ι K0 (n + 1) f := by
  -- facts about the half `t`
  have htT : ∀ a, t a ∈ T := fun a => by
    have h : t a ∈ Set.range t := ⟨a, rfl⟩
    rw [hrange] at h
    exact Finset.mem_coe.mp h
  have htK : ∀ a, t a ∈ K0 := fun a => hTK (htT a)
  have hιt : ∀ a, ι (t a) ∉ T := fun a => (hpart _ (htK a)).mp (htT a)
  have tinj : Function.Injective t := ht.1
  have tval : ∀ a b : Fin (n + 1), t a = t b → (a : ℕ) = b := fun a b h => congrArg Fin.val (tinj h)
  have ιinj : ∀ a b : Fin (n + 1), ι (t a) = ι (t b) → t a = t b := fun a b h => by
    rw [← hinv _ (htK a), h, hinv _ (htK b)]
  have tu : ∀ a : Fin (n + 1), t a = u → (a : ℕ) = 0 := fun a h => by
    have h' := tval a 0 (h.trans ht0.symm)
    rw [Fin.val_zero] at h'
    exact h'
  have ιtu : ∀ a : Fin (n + 1), ι (t a) = ι u → (a : ℕ) = 0 := fun a h => by
    rw [← ht0] at h
    exact tu a ((ιinj a 0 h).trans ht0)
  refine ⟨unfoldPath ι n t, ?_⟩
  unfold IsOddHUPath
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- injective
    intro k l hkl
    apply Fin.ext
    rcases unfoldPath_cases ι n t k with ⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩ <;>
      rcases unfoldPath_cases ι n t l with ⟨b, hb, hfb⟩ | ⟨b, hb, hfb⟩ <;>
      rw [hfa, hfb] at hkl
    · have := tval a b hkl
      omega
    · exact absurd (show ι (t b) ∈ T by rw [← hkl]; exact htT a) (hιt b)
    · exact absurd (show ι (t a) ∈ T by rw [hkl]; exact htT b) (hιt a)
    · have := tval a b (ιinj a b hkl)
      omega
  · -- range
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      rcases unfoldPath_cases ι n t k with ⟨a, -, hfa⟩ | ⟨a, -, hfa⟩ <;> rw [hfa]
      · exact Finset.mem_coe.mpr (htK a)
      · exact Finset.mem_coe.mpr (hmaps _ (htK a))
    · intro hx
      have hxK : x ∈ K0 := Finset.mem_coe.mp hx
      by_cases hxT : x ∈ T
      · have hr : x ∈ Set.range t := by rw [hrange]; exact Finset.mem_coe.mpr hxT
        obtain ⟨a, rfl⟩ := hr
        exact ⟨⟨n - a, by omega⟩, unfoldPath_lo ι n t _ a (show n - (a : ℕ) + a = n by omega)⟩
      · have hιx : ι x ∈ T := by
          by_contra h
          exact hxT ((hpart x hxK).mpr h)
        have hr : ι x ∈ Set.range t := by rw [hrange]; exact Finset.mem_coe.mpr hιx
        obtain ⟨a, ha⟩ := hr
        refine ⟨⟨n + 1 + a, by omega⟩, ?_⟩
        rw [unfoldPath_hi ι n t _ a rfl, ha, hinv x hxK]
  · -- non-consecutive: label 2
    intro k l hkl h1 h2
    have hkl' : (k : ℕ) ≠ l := fun h => hkl (Fin.ext h)
    rcases unfoldPath_cases ι n t k with ⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩ <;>
      rcases unfoldPath_cases ι n t l with ⟨b, hb, hfb⟩ | ⟨b, hb, hfb⟩ <;>
      rw [hfa, hfb]
    · exact ht.2.2 a b (Fin.ne_of_val_ne (by omega)) (by omega) (by omega)
    · by_contra hne
      obtain ⟨hau, hbu⟩ := hedge (t a) (htT a) (ι (t b)) (hmaps _ (htK b)) (hιt b) hne
      have := tu a hau
      have := ιtu b hbu
      omega
    · rw [M.symmetric]
      by_contra hne
      obtain ⟨hbu, hau⟩ := hedge (t b) (htT b) (ι (t a)) (hmaps _ (htK a)) (hιt a) hne
      have := tu b hbu
      have := ιtu a hau
      omega
    · rw [hM _ (htK a) _ (htK b)]
      exact ht.2.2 a b (Fin.ne_of_val_ne (by omega)) (by omega) (by omega)
  · -- consecutive, not the middle pair: label 3
    intro k l hkl hl
    rcases unfoldPath_cases ι n t k with ⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩ <;>
      rcases unfoldPath_cases ι n t l with ⟨b, hb, hfb⟩ | ⟨b, hb, hfb⟩ <;>
      rw [hfa, hfb]
    · rw [M.symmetric]
      exact ht.2.1 b a (by omega)
    · omega
    · omega
    · rw [hM _ (htK a) _ (htK b)]
      exact ht.2.1 a b (by omega)
  · -- the middle pair `(f n, f (n + 1)) = (u, ι u)`
    intro k l hk hl
    rcases unfoldPath_cases ι n t k with ⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩
    · rcases unfoldPath_cases ι n t l with ⟨b, hb, hfb⟩ | ⟨b, hb, hfb⟩
      · omega
      · have ha0 : a = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        have hb0 : b = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        rw [hfa, hfb, ha0, hb0, ht0]
        exact ⟨hodd, h3.imp id (fun h => by omega)⟩
    · omega
  · -- the reversal
    intro k
    have hrev : (k.rev : ℕ) = 2 * (n + 1) - ((k : ℕ) + 1) := Fin.val_rev k
    rcases unfoldPath_cases ι n t k with ⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩ <;>
      rcases unfoldPath_cases ι n t k.rev with ⟨b, hb, hfb⟩ | ⟨b, hb, hfb⟩ <;>
      rw [hfa, hfb]
    · omega
    · have hab : a = b := Fin.ext (by omega)
      rw [hab]
    · have hab : a = b := Fin.ext (by omega)
      rw [hab, hinv _ (htK b)]
    · omega

/-- **The crystallographic clause** (export). -/
theorem isLabel3Path_of_labels (M : CoxeterMatrix B) (ι : B → B) (K0 : Finset B) (r : ℕ)
    (f : Fin (2 * r) → B) (hf : IsOddHUPath M ι K0 r f)
    (hlab : ∀ i ∈ K0, ∀ j ∈ K0, i ≠ j → M i j ∈ ({2, 3, 4, 6} : Finset ℕ)) :
    IsLabel3Path M f := by
  obtain ⟨-, hinj, hrange, h2, h3, hmid, -⟩ := hf
  have hfK : ∀ k, f k ∈ K0 := fun k => by
    have h : f k ∈ Set.range f := ⟨k, rfl⟩
    rw [hrange] at h
    exact Finset.mem_coe.mp h
  refine ⟨hinj, fun k l hkl => ?_, h2⟩
  by_cases hl : (l : ℕ) = r
  · -- the middle pair: an odd label in `{2, 3, 4, 6}` is `3`
    obtain ⟨hodd, -⟩ := hmid k l (by omega) hl
    have hne : f k ≠ f l := fun h => by
      have := congrArg Fin.val (hinj h)
      omega
    have hmem := hlab _ (hfK k) _ (hfK l) hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [Nat.odd_iff] at hodd
    rcases hmem with h | h | h | h <;> omega
  · exact h3 k l hkl hl

end F13.Unfold
