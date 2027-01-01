/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4nfodd
public import Library.Steps.P6thmb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4TR
open Finset
open scoped Classical

variable {α : Type*} [Fintype α]

/-- the labelled `m`-allowable diagonals of the polygon with vertices `0, ..., L - 1`: ends `i < j`, and the set of the letters on
the side `[i, j]` -/
noncomputable def LP (α : Type*) [Fintype α] (m L : ℕ) : Finset (LV α) :=
  ((range L) ×ˢ (range L) ×ˢ (univ : Finset (Finset α))).filter
    (fun x => x.2.1 = x.1 + m * x.2.2.card + 1 ∧ x.2.2 ≠ ∅ ∧ x.2.2 ≠ univ)

theorem mem_LP {m L : ℕ} {x : LV α} :
    x ∈ LP α m L ↔ x.2.1 < L ∧ x.2.1 = x.1 + m * x.2.2.card + 1 ∧ x.2.2 ≠ ∅ ∧ x.2.2 ≠ univ := by
  simp only [LP, mem_filter, mem_product, mem_range, mem_univ, and_true]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, h1⟩, h2, h3⟩

/-- the complex of the labelled dissections of the `L`-gon -/
noncomputable def YP (α : Type*) [Fintype α] (m L : ℕ) : Finset (Finset (LV α)) :=
  (LP α m L).powerset.filter (Clq CL)

theorem mem_YP {m L : ℕ} {f : Finset (LV α)} : f ∈ YP α m L ↔ f ⊆ LP α m L ∧ Clq CL f := by simp [YP]

/-- relabel by `σ` and reflect the `L`-gon by `v ↦ -v` (mod `L`). A diagonal from the vertex `0` goes to a diagonal from `0`, and
the letters on its side `[0, L - j]` are the complement of the image. -/
noncomputable def gP (σ : Equiv.Perm α) (L : ℕ) (x : LV α) : LV α :=
  if x.1 = 0 then (0, L - x.2.1, univ \ x.2.2.image σ) else (L - x.2.1, L - x.1, x.2.2.image σ)

/-- arcs of `[0, L]`, where `L` stands for the vertex `0` again -/
def EX (m L : ℕ) (x : LV α) : Prop :=
  x.2.1 ≤ L ∧ x.2.1 = x.1 + m * x.2.2.card + 1 ∧ x.2.2 ≠ ∅ ∧ x.2.2 ≠ univ

/-- write an arc that ends at `L` from the other side -/
noncomputable def nrm (L : ℕ) (x : LV α) : LV α := if x.2.1 = L then (0, x.1, univ \ x.2.2) else x

theorem cmpl_cmpl (A : Finset α) : univ \ (univ \ A) = A := by simp

theorem cmpl_card (A : Finset α) : (univ \ A).card + A.card = Fintype.card α := by
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A), Finset.card_univ]

theorem cmpl_ne {A : Finset α} (h0 : A ≠ ∅) (hu : A ≠ univ) : univ \ A ≠ ∅ ∧ univ \ A ≠ univ := by
  constructor
  · intro h; apply hu
    exact Finset.Subset.antisymm (Finset.subset_univ _) (Finset.sdiff_eq_empty_iff_subset.mp h)
  · intro h; apply h0; rw [← cmpl_cmpl A, h, Finset.sdiff_self]

theorem cmpl_image (σ : Equiv.Perm α) (A : Finset α) : (univ \ A).image σ = univ \ A.image σ := by
  ext x; simp only [mem_image, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩ ⟨z, hz, h⟩; rw [σ.injective h] at hz; exact hy hz
  · intro h; exact ⟨σ⁻¹ x, fun hx => h ⟨_, hx, ap_inv σ x⟩, ap_inv σ x⟩

theorem ssub_cmpl {A B : Finset α} : univ \ B ⊂ univ \ A ↔ A ⊂ B := by
  have key : ∀ {A B : Finset α}, A ⊂ B → univ \ B ⊂ univ \ A := by
    intro A B hAB
    refine ⟨Finset.sdiff_subset_sdiff subset_rfl hAB.subset, fun hh' => hAB.not_subset ?_⟩
    intro z hz; by_contra hz'
    exact (mem_sdiff.mp (hh' (mem_sdiff.mpr ⟨mem_univ z, hz'⟩))).2 hz
  exact ⟨fun h => by have := key h; rwa [cmpl_cmpl, cmpl_cmpl] at this, key⟩

theorem dis_cmpl {A B : Finset α} : Disjoint A B ↔ B ⊆ univ \ A := by
  rw [Finset.disjoint_left]
  constructor
  · intro h z hz; exact mem_sdiff.mpr ⟨mem_univ _, fun hA => h hA hz⟩
  · intro h z hz hz'; exact (mem_sdiff.mp (h hz')).2 hz

theorem mul_card_lt {m : ℕ} (hm : 0 < m) {A : Finset α} (hu : A ≠ univ) : m * A.card + m ≤ m * Fintype.card α := by
  have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hu)
  rw [Finset.card_univ] at h
  have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this; exact this

theorem mul_cmpl (m : ℕ) (A : Finset α) : m * (univ \ A).card + m * A.card = m * Fintype.card α := by
  rw [← Nat.mul_add, cmpl_card]

theorem nrm_mem {m L : ℕ} (hm : 0 < m) (hL : L = m * Fintype.card α + 2) {x : LV α} (hx : EX m L x) : nrm L x ∈ LP α m L := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h5 := mul_card_lt hm h4
  have h6 := mul_cmpl m x.2.2
  unfold nrm; rw [mem_LP]
  split_ifs with h
  · exact ⟨by simp only; omega, by simp only; omega, (cmpl_ne h3 h4).1, (cmpl_ne h3 h4).2⟩
  · exact ⟨by omega, h2, h3, h4⟩

theorem EX_of_LP {m L : ℕ} {x : LV α} (hx : x ∈ LP α m L) : EX m L x ∧ nrm L x = x := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_LP.mp hx
  exact ⟨⟨h1.le, h2, h3, h4⟩, by unfold nrm; rw [if_neg (by omega)]⟩

/-- the extended reflection `[0, L] → [0, L]` -/
noncomputable def gX (σ : Equiv.Perm α) (L : ℕ) (x : LV α) : LV α := (L - x.2.1, L - x.1, x.2.2.image σ)

theorem gX_EX {m L : ℕ} {σ : Equiv.Perm α} {x : LV α} (hx : EX m L x) : EX m L (gX σ L x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hc : (x.2.2.image σ).card = x.2.2.card := Finset.card_image_of_injective _ σ.injective
  refine ⟨by simp only [gX]; omega, by simp only [gX, hc]; omega, by simpa [gX] using h3, ?_⟩
  simp only [gX]; intro he; apply h4
  rw [← Finset.card_eq_iff_eq_univ] at he ⊢; omega

theorem gP_nrm {m L : ℕ} (hm : 0 < m) (hL : L = m * Fintype.card α + 2) (σ : Equiv.Perm α) {x : LV α} (hx : EX m L x) :
    gP σ L (nrm L x) = nrm L (gX σ L x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h5 := mul_card_lt hm h4
  obtain ⟨i, j, A⟩ := x
  simp only at h1 h2 h3 h4 h5
  by_cases hj : j = L
  · have e1 : nrm L (i, j, A) = (0, i, univ \ A) := by unfold nrm; rw [if_pos hj]
    have e2 : nrm L (gX σ L (i, j, A)) = gX σ L (i, j, A) := by
      unfold nrm; rw [if_neg]; simp only [gX]; omega
    rw [e1, e2]; unfold gP gX
    rw [if_pos rfl, cmpl_image, cmpl_cmpl]
    simp only [Prod.mk.injEq, and_true]; omega
  · have e1 : nrm L (i, j, A) = (i, j, A) := by unfold nrm; rw [if_neg hj]
    rw [e1]; unfold gP gX nrm
    by_cases hi : i = 0
    · rw [if_pos hi, if_pos (by simp only; omega)]
    · rw [if_neg hi, if_neg (by simp only; omega)]

/-- the covering condition: an arc that ends at `L` does not meet an arc that starts at `0` -/
def CV (L : ℕ) (x y : LV α) : Prop := x.2.1 = L → y.1 = 0 → y.2.1 ≤ x.1

theorem nrm_CL_one {m L : ℕ} (hm : 0 < m) (hL : L = m * Fintype.card α + 2) {x y : LV α} (hx : EX m L x) (hy : EX m L y)
    (h1 : CV L x y) (hxL : x.2.1 = L) (hyL : y.2.1 ≠ L) (hne : nrm L x ≠ nrm L y) :
    CL (nrm L x) (nrm L y) ↔ CL x y := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  have a5 := mul_card_lt hm a4
  have b5 := mul_card_lt hm b4
  have a6 := mul_cmpl m x.2.2
  obtain ⟨i, j, A⟩ := x
  obtain ⟨p, q, B⟩ := y
  have e1 : nrm L (i, j, A) = (0, i, univ \ A) := by unfold nrm; rw [if_pos hxL]
  have e2 : nrm L (p, q, B) = (p, q, B) := by unfold nrm; rw [if_neg hyL]
  rw [e1, e2] at hne ⊢
  unfold CV at h1
  simp only at *
  have hcB : 0 < m * B.card := Nat.mul_pos hm (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr b3))
  unfold CL
  simp only
  constructor
  · rintro (⟨c1, c2⟩ | ⟨c1, _⟩ | ⟨_, c1, c2⟩ | ⟨c1, c2, c3⟩)
    · rw [dis_cmpl, cmpl_cmpl] at c2
      refine Or.inr (Or.inr (Or.inl ⟨c1, by omega, lt_of_le_of_ne c2 ?_⟩))
      rintro rfl; omega
    · omega
    · exact Or.inr (Or.inl ⟨c1, dis_cmpl.mpr c2.subset⟩)
    · have hp : p = 0 := by omega
      have := h1 hxL hp
      have hlt := Nat.mul_lt_mul_of_pos_left (Finset.card_lt_card c3) hm
      omega
  · rintro (⟨c1, _⟩ | ⟨c1, c2⟩ | ⟨c1, _, c2⟩ | ⟨_, c1, _⟩)
    · omega
    · refine Or.inr (Or.inr (Or.inl ⟨Nat.zero_le _, c1, lt_of_le_of_ne (dis_cmpl.mp c2) ?_⟩))
      intro he; apply hne
      have hc : B = univ \ A := he
      rw [hc] at b2
      rw [hc]
      exact Prod.ext (by simp only; omega) (Prod.ext (by simp only; omega) rfl)
    · refine Or.inl ⟨c1, ?_⟩
      rw [dis_cmpl, cmpl_cmpl]; exact c2.subset
    · omega

theorem CL_comm {x y : LV α} : CL x y ↔ CL y x := ⟨CL_symm x y, CL_symm y x⟩

theorem nrm_CL {m L : ℕ} (hm : 0 < m) (hL : L = m * Fintype.card α + 2) {x y : LV α} (hx : EX m L x) (hy : EX m L y)
    (h1 : CV L x y) (h2 : CV L y x) (hne : nrm L x ≠ nrm L y) : CL (nrm L x) (nrm L y) ↔ CL x y := by
  by_cases hxL : x.2.1 = L <;> by_cases hyL : y.2.1 = L
  · obtain ⟨a1, a2, a3, a4⟩ := hx
    obtain ⟨b1, b2, b3, b4⟩ := hy
    have a5 := mul_card_lt hm a4
    have b5 := mul_card_lt hm b4
    obtain ⟨i, j, A⟩ := x
    obtain ⟨p, q, B⟩ := y
    have e1 : nrm L (i, j, A) = (0, i, univ \ A) := by unfold nrm; rw [if_pos hxL]
    have e2 : nrm L (p, q, B) = (0, p, univ \ B) := by unfold nrm; rw [if_pos hyL]
    rw [e1, e2]
    simp only at *
    unfold CL
    simp only [ssub_cmpl]
    constructor
    · rintro (⟨c1, _⟩ | ⟨c1, _⟩ | ⟨_, c1, c2⟩ | ⟨_, c1, c2⟩)
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inr ⟨c1, by omega, c2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨c1, by omega, c2⟩))
    · rintro (⟨c1, _⟩ | ⟨c1, _⟩ | ⟨c1, _, c2⟩ | ⟨c1, _, c2⟩)
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inr ⟨le_rfl, c1, c2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨le_rfl, c1, c2⟩))
  · exact nrm_CL_one hm hL hx hy h1 hxL hyL hne
  · rw [CL_comm, nrm_CL_one hm hL hy hx h2 hyL hxL hne.symm, CL_comm]
  · have e1 : nrm L x = x := by unfold nrm; rw [if_neg hxL]
    have e2 : nrm L y = y := by unfold nrm; rw [if_neg hyL]
    rw [e1, e2]

/-- two arcs with the same normal form are equal or adjacent halves of the polygon -/
theorem CL_of_nrm_eq {m L : ℕ} (hm : 0 < m) (hL : L = m * Fintype.card α + 2) {x y : LV α} (hx : EX m L x) (hy : EX m L y)
    (hne : x ≠ y) (h : nrm L x = nrm L y) : CL x y := by
  have key : ∀ {x y : LV α}, EX m L x → EX m L y → x.2.1 = L → y.2.1 ≠ L → nrm L x = nrm L y → CL x y := by
    intro x y hx hy hxL hyL h
    have e1 : nrm L x = (0, x.1, univ \ x.2.2) := by unfold nrm; rw [if_pos hxL]
    have e2 : nrm L y = y := by unfold nrm; rw [if_neg hyL]
    rw [e1, e2] at h
    refine Or.inr (Or.inl ⟨by rw [← h], ?_⟩)
    rw [← h]; exact dis_cmpl.mpr subset_rfl
  by_cases hxL : x.2.1 = L <;> by_cases hyL : y.2.1 = L
  · exfalso; apply hne
    have e1 : nrm L x = (0, x.1, univ \ x.2.2) := by unfold nrm; rw [if_pos hxL]
    have e2 : nrm L y = (0, y.1, univ \ y.2.2) := by unfold nrm; rw [if_pos hyL]
    rw [e1, e2] at h
    simp only [Prod.mk.injEq, true_and] at h
    have h3 := congrArg (fun S => univ \ S) h.2
    simp only [cmpl_cmpl] at h3
    exact Prod.ext h.1 (Prod.ext (hxL.trans hyL.symm) h3)
  · exact key hx hy hxL hyL h
  · exact CL_symm _ _ (key hy hx hyL hxL h.symm)
  · exfalso; apply hne
    have e1 : nrm L x = x := by unfold nrm; rw [if_neg hxL]
    have e2 : nrm L y = y := by unfold nrm; rw [if_neg hyL]
    rwa [e1, e2] at h

theorem Clq_nrm {m L : ℕ} (hm : 0 < m) (hL : L = m * Fintype.card α + 2) {s : Finset (LV α)} (hs : ∀ x ∈ s, EX m L x)
    (hc : ∀ x ∈ s, ∀ y ∈ s, CV L x y) : Clq CL (s.image (nrm L)) ↔ Clq CL s := by
  constructor
  · intro h x hx y hy hxy
    by_cases he : nrm L x = nrm L y
    · exact CL_of_nrm_eq hm hL (hs x hx) (hs y hy) hxy he
    · exact (nrm_CL hm hL (hs x hx) (hs y hy) (hc x hx y hy) (hc y hy x hx) he).mp
        (h _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) he)
  · intro h x' hx' y' hy' hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    exact (nrm_CL hm hL (hs x hx) (hs y hy) (hc x hx y hy) (hc y hy x hx) hne).mpr
      (h x hx y hy (fun e => hne (by rw [e])))

section main
variable {m h : ℕ} {σ : Equiv.Perm α}

/-- the atom of `(σ, reflection)` that belongs to an atom of the half polygon -/
noncomputable def eB (σ : Equiv.Perm α) (h : ℕ) (a : AT (Orb σ)) : Finset (LV α) := (eA σ h a).image (nrm (2 * h))

theorem dimg {A B : Finset (Orb σ)} : Disjoint (A.image (mir σ)) (B.image (mir σ)) ↔ Disjoint A B :=
  Finset.disjoint_image (fun u v huv => by rw [← mir_mir σ u, huv, mir_mir])

theorem simg {A B : Finset (Orb σ)} : A.image (mir σ) ⊂ B.image (mir σ) ↔ A ⊂ B := by
  have key : ∀ {A B : Finset (Orb σ)}, A ⊂ B → A.image (mir σ) ⊂ B.image (mir σ) := by
    intro A B hAB
    exact Finset.image_ssubset_image (fun u v huv => by rw [← mir_mir σ u, huv, mir_mir]) |>.mpr hAB
  exact ⟨fun hh => by have := key hh; rwa [im_im, im_im] at this, key⟩

theorem pre_ne_univ {J : Finset (Orb σ)} (hJ : J ≠ univ) : pre σ J ≠ univ := by
  intro he; rw [← pre_univ σ] at he; exact hJ (pre_inj.mp he)

theorem sideE (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) {x : SA (Orb σ)} (hx : x ∈ V m (osz σ) (mir σ) 0 h univ) :
    EX m (2 * h) (vx σ h x) ∧ EX m (2 * h) (vy σ h x) ∧ gX σ (2 * h) (vx σ h x) = vy σ h x ∧
      gX σ (2 * h) (vy σ h x) = vx σ h x ∧ CL (vx σ h x) (vy σ h x) := by
  obtain ⟨a, b, J⟩ := x
  obtain ⟨_, h2, _, h4, h5, h6⟩ := mem_V.mp hx
  simp only at h2 h4 h5 h6
  have hJu : J ≠ univ := by
    rintro rfl
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h5
    exact Finset.disjoint_left.mp h4 hc ((mem_im (mir_mir σ)).mpr (mem_univ _))
  have hJ' : J.image (mir σ) ≠ ∅ := by simpa using h5
  have hJu' : J.image (mir σ) ≠ univ := by
    intro he; apply hJu; rw [← im_im σ J, he]; ext c; simp [mem_im (mir_mir σ)]
  have hw := wt_image (osz σ) (mir_mir σ) (osz_mir σ) J
  refine ⟨⟨?_, ?_, fun he => h5 (pre_eq_empty.mp he), pre_ne_univ hJu⟩,
    ⟨?_, ?_, fun he => hJ' (pre_eq_empty.mp he), pre_ne_univ hJu'⟩, ?_, ?_, ?_⟩
  · simp only [vx]; omega
  · simp only [vx, card_pre]; omega
  · simp only [vy]; omega
  · simp only [vy, card_pre, hw]; omega
  · simp only [gX, vx, vy, pre_image, Prod.mk.injEq, and_true]; omega
  · simp only [gX, vx, vy, pre_image, im_im, Prod.mk.injEq, and_true]; omega
  · exact Or.inl ⟨by simp only [vx, vy]; omega, pre_disjoint.mpr h4⟩

theorem perpE (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) {P : Finset (Orb σ)}
    (hP : P ∈ perps m (osz σ) (mir σ) 1 univ) :
    vq σ h (hf m (osz σ) 1 P, P) ∈ LP α m (2 * h) ∧
      gX σ (2 * h) (vq σ h (hf m (osz σ) 1 P, P)) = vq σ h (hf m (osz σ) 1 P, P) ∧
      2 * hf m (osz σ) 1 P = m * wt (osz σ) P + 1 ∧ hf m (osz σ) 1 P < h := by
  obtain ⟨_, h2, h3, h4, h5⟩ := mem_perps.mp hP
  have h6 : 2 * hf m (osz σ) 1 P = m * wt (osz σ) P + 1 := by unfold hf; exact Nat.two_mul_div_two_of_even h5
  have h7 : hf m (osz σ) 1 P < h := by
    have := mul_card_lt hm (pre_ne_univ h4)
    rw [card_pre] at this
    omega
  have h8 : P.image (mir σ) = P := by ext c; rw [mem_im (mir_mir σ), h2 c]
  refine ⟨mem_LP.mpr ⟨?_, ?_, fun he => h3 (pre_eq_empty.mp he), pre_ne_univ h4⟩, ?_, h6, h7⟩
  · simp only [vq]; omega
  · simp only [vq, card_pre]; omega
  · simp only [gX, vq, pre_image, h8, Prod.mk.injEq, and_true]; omega

/-- the vertices of the arcs of an atom: they are extended arcs, and they satisfy the covering condition in each half -/
theorem eA_reg (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) {a : AT (Orb σ)} (ha : a ∈ At m (osz σ) (mir σ) 1 h univ) :
    ∀ x ∈ eA σ h a, EX m (2 * h) x ∧ (x.2.1 = 2 * h → h ≤ x.1) ∧ (x.1 = 0 → x.2.1 ≤ h) := by
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨h1, h2, _⟩ := sideE hm hh hx
    intro y hy; simp only [eA, mem_insert, mem_singleton] at hy
    obtain ⟨_, g2, _, _, _, g6⟩ := mem_V.mp hx
    rcases hy with rfl | rfl
    · exact ⟨h1, by simp only [vx]; omega, by simp only [vx]; omega⟩
    · exact ⟨h2, by simp only [vy]; omega, by simp only [vy]; omega⟩
  · obtain ⟨P, hP, rfl⟩ := mem_image.mp ha
    obtain ⟨h1, _, h3, h4⟩ := perpE hm hh hP
    intro y hy; simp only [eA, mem_singleton] at hy
    subst hy
    exact ⟨(EX_of_LP h1).1, by simp only [vq]; omega, by simp only [vq]; omega⟩

theorem eA_CV (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) {a b : AT (Orb σ)} (ha : a ∈ At m (osz σ) (mir σ) 1 h univ)
    (hb : b ∈ At m (osz σ) (mir σ) 1 h univ) : ∀ x ∈ eA σ h a ∪ eA σ h b, EX m (2 * h) x ∧
      ∀ y ∈ eA σ h a ∪ eA σ h b, CV (2 * h) x y := by
  have key : ∀ x ∈ eA σ h a ∪ eA σ h b, EX m (2 * h) x ∧ (x.2.1 = 2 * h → h ≤ x.1) ∧ (x.1 = 0 → x.2.1 ≤ h) := by
    intro x hx; rcases mem_union.mp hx with hx | hx
    · exact eA_reg hm hh ha x hx
    · exact eA_reg hm hh hb x hx
  intro x hx
  refine ⟨(key x hx).1, fun y hy h1 h2 => ?_⟩
  exact ((key y hy).2.2 h2).trans ((key x hx).2.1 h1)

theorem eA_clq (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) {a : AT (Orb σ)} (ha : a ∈ At m (osz σ) (mir σ) 1 h univ) :
    Clq CL (eA σ h a) := by
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have h5 := (sideE hm hh hx).2.2.2.2
    intro y hy z hz hyz; simp only [eA, mem_insert, mem_singleton] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact absurd rfl hyz
    · exact h5
    · exact CL_symm _ _ h5
    · exact absurd rfl hyz
  · obtain ⟨P, hP, rfl⟩ := mem_image.mp ha
    intro y hy z hz hyz; simp only [eA, mem_singleton] at hy hz
    exact absurd (hy.trans hz.symm) hyz

theorem eB_mem (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) {a : AT (Orb σ)} (ha : a ∈ At m (osz σ) (mir σ) 1 h univ) :
    eB σ h a ∈ YP α m (2 * h) := by
  refine mem_YP.mpr ⟨?_, ?_⟩
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact nrm_mem hm hh (eA_reg hm hh ha x hx).1
  · have hc := eA_CV hm hh ha ha
    rw [Finset.union_self] at hc
    exact (Clq_nrm hm hh (fun x hx => (hc x hx).1) (fun x hx => (hc x hx).2)).mpr (eA_clq hm hh ha)

theorem gP_gP {x : LV α} (hx : x ∈ LP α m (2 * h)) :
    gP σ (2 * h) (gP σ (2 * h) x) = (x.1, x.2.1, (x.2.2.image σ).image σ) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_LP.mp hx
  obtain ⟨i, j, A⟩ := x
  simp only at h1 h2
  by_cases hi : i = 0
  · have e1 : gP σ (2 * h) (i, j, A) = (0, 2 * h - j, univ \ A.image σ) := by unfold gP; rw [if_pos hi]
    rw [e1]; unfold gP; rw [if_pos rfl, cmpl_image, cmpl_cmpl]
    simp only [Prod.mk.injEq, and_true]; omega
  · have e1 : gP σ (2 * h) (i, j, A) = (2 * h - j, 2 * h - i, A.image σ) := by unfold gP; rw [if_neg hi]
    rw [e1]; unfold gP; rw [if_neg (by simp only; omega)]
    simp only [Prod.mk.injEq, and_true]; omega

theorem gP_mem (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) {x : LV α} (hx : x ∈ LP α m (2 * h)) :
    gP σ (2 * h) x ∈ LP α m (2 * h) := by
  obtain ⟨h1, h2⟩ := EX_of_LP hx
  rw [← h2, gP_nrm hm hh σ h1]; exact nrm_mem hm hh (gX_EX h1)

/-- a pair `{x, g x}` with `x` in one half is the atom of a side arc -/
theorem half_atom (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) {i j : ℕ} {J : Finset (Orb σ)}
    (hx : (i, j, pre σ J) ∈ LP α m (2 * h)) (hj : j ≤ h)
    (hc : CL (i, j, pre σ J) (gP σ (2 * h) (i, j, pre σ J)) ∨ gP σ (2 * h) (i, j, pre σ J) = (i, j, pre σ J)) :
    ∃ a ∈ At m (osz σ) (mir σ) 1 h univ, eB σ h a = {(i, j, pre σ J), gP σ (2 * h) (i, j, pre σ J)} := by
  obtain ⟨a1, a2, a3, a4⟩ := mem_LP.mp hx
  have hcard := card_pre σ J
  simp only at a1 a2 a3 a4
  have hJ0 : J ≠ ∅ := fun he => a3 (by rw [he, pre_empty])
  have hdis : Disjoint J (J.image (mir σ)) := by
    by_cases hi : i = 0
    · have e1 : gP σ (2 * h) (i, j, pre σ J) = (0, 2 * h - j, univ \ pre σ (J.image (mir σ))) := by
        unfold gP; rw [if_pos hi, pre_image]
      rw [e1] at hc
      rw [← pre_disjoint, disjoint_comm, dis_cmpl]
      rcases hc with (⟨c1, _⟩ | ⟨c1, _⟩ | ⟨_, c1, c2⟩ | ⟨_, _, c2⟩) | c
      · simp only at c1; omega
      · simp only at c1; omega
      · exfalso
        simp only at c1 c2
        have k1 := Nat.mul_lt_mul_of_pos_left (Finset.card_lt_card c2) hm
        have k2 := mul_cmpl m (pre σ (J.image (mir σ)))
        rw [card_pre σ (J.image (mir σ)), wt_image (osz σ) (mir_mir σ) (osz_mir σ) J, ← hcard] at k2
        omega
      · exact c2.subset
      · simp only [Prod.mk.injEq] at c; rw [c.2.2]
    · have e1 : gP σ (2 * h) (i, j, pre σ J) = (2 * h - j, 2 * h - i, pre σ (J.image (mir σ))) := by
        unfold gP; rw [if_neg hi, pre_image]
      rw [e1] at hc
      rcases hc with (⟨_, c2⟩ | ⟨c1, _⟩ | ⟨_, c1, _⟩ | ⟨c1, _, _⟩) | c
      · exact pre_disjoint.mp c2
      · simp only at c1; omega
      · simp only at c1; omega
      · simp only at c1; omega
      · simp only [Prod.mk.injEq] at c; omega
  have a2' := a2
  rw [hcard] at a2'
  have hV : (h - j, h - i, J) ∈ V m (osz σ) (mir σ) 0 h univ :=
    mem_V.mpr ⟨Nat.zero_le _, by simp only; omega, Finset.subset_univ _, hdis, hJ0, by simp only; omega⟩
  refine ⟨Sum.inl (h - j, h - i, J), mem_union_left _ (mem_image_of_mem _ hV), ?_⟩
  obtain ⟨s1, s2, s3, _⟩ := sideE hm hh hV
  have e1 : vx σ h (h - j, h - i, J) = (i, j, pre σ J) := by
    simp only [vx, Prod.mk.injEq, and_true]; omega
  rw [e1] at s3
  have e2 := (EX_of_LP hx).2
  unfold eB
  simp only [eA, Finset.image_insert, Finset.image_singleton, e1, e2]
  rw [← s3, ← gP_nrm hm hh σ (EX_of_LP hx).1, e2]

theorem eB_atoms (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) :
    (At m (osz σ) (mir σ) 1 h univ).image (eB σ h) = atomsG (YP α m (2 * h)) (gP σ (2 * h)) := by
  ext t
  rw [mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hY := eB_mem hm hh ha
    rcases mem_union.mp ha with ha' | ha'
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha'
      obtain ⟨h1, h2, h3, h4, h5⟩ := sideE hm hh hx
      have g3 : gP σ (2 * h) (nrm (2 * h) (vx σ h x)) = nrm (2 * h) (vy σ h x) := by rw [gP_nrm hm hh σ h1, h3]
      have g4 : gP σ (2 * h) (nrm (2 * h) (vy σ h x)) = nrm (2 * h) (vx σ h x) := by rw [gP_nrm hm hh σ h2, h4]
      have e0 : eB σ h (Sum.inl x) = {nrm (2 * h) (vx σ h x), nrm (2 * h) (vy σ h x)} := by
        unfold eB; simp only [eA, Finset.image_insert, Finset.image_singleton]
      refine mem_atomsG.mpr ⟨hY, ⟨nrm (2 * h) (vx σ h x), by rw [e0]; exact mem_insert_self _ _⟩, ?_, ?_⟩
      · rw [e0, Finset.image_insert, Finset.image_singleton, g3, g4]; exact Finset.pair_comm _ _
      · intro t _ ht ⟨y, hy⟩ hinv
        have key : ∀ y ∈ t, gP σ (2 * h) y ∈ t := fun y hy => by rw [← hinv]; exact mem_image_of_mem _ hy
        have hy' := ht hy
        rw [e0, mem_insert, mem_singleton] at hy'
        have hk := key y hy
        refine Finset.Subset.antisymm ht ?_
        intro z hz; rw [e0, mem_insert, mem_singleton] at hz
        rcases hy' with e | e <;> rcases hz with e' | e' <;> rw [e] at hy hk <;> rw [e']
        · exact hy
        · rwa [g3] at hk
        · rwa [g4] at hk
        · exact hy
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp ha'
      obtain ⟨h1, h2, _, _⟩ := perpE hm hh hP
      obtain ⟨k1, k2⟩ := EX_of_LP h1
      have e0 : eB σ h (Sum.inr (hf m (osz σ) 1 P, P)) = {vq σ h (hf m (osz σ) 1 P, P)} := by
        unfold eB; simp only [eA, Finset.image_singleton, k2]
      have g : gP σ (2 * h) (vq σ h (hf m (osz σ) 1 P, P)) = vq σ h (hf m (osz σ) 1 P, P) := by
        have := gP_nrm hm hh σ k1; rwa [h2, k2] at this
      refine mem_atomsG.mpr ⟨hY, ⟨_, by rw [e0]; exact mem_singleton_self _⟩, ?_, ?_⟩
      · rw [e0, Finset.image_singleton, g]
      · intro t _ ht hne _
        rw [e0] at ht ⊢
        exact (Finset.subset_singleton_iff.mp ht).resolve_left hne.ne_empty
  · intro ht
    obtain ⟨hY, ⟨x, hx⟩, hinv, hmin⟩ := mem_atomsG.mp ht
    obtain ⟨hL, hC⟩ := mem_YP.mp hY
    have key : ∀ y ∈ t, gP σ (2 * h) y ∈ t := fun y hy => by rw [← hinv]; exact mem_image_of_mem _ hy
    -- the label sets are `σ²`-invariant
    have hgg : ∀ x ∈ t, gP σ (2 * h) (gP σ (2 * h) x) = x := by
      intro x hx
      have hggx := key _ (key x hx)
      have e := gP_gP (σ := σ) (hL hx)
      by_contra hne
      have hc := hC _ hggx _ hx hne
      rw [e] at hc
      have e1 : ((x.2.2.image σ).image σ).card = x.2.2.card := by
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_image_of_injective _ σ.injective]
      obtain ⟨_, a2, _, _⟩ := mem_LP.mp (hL hx)
      rcases hc with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨_, _, c3⟩ | ⟨_, _, c3⟩
      · simp only at c1; omega
      · simp only at c1; omega
      · have := Finset.card_lt_card c3; simp only at this; omega
      · have := Finset.card_lt_card c3; simp only at this; omega
    have hlab : ∀ x ∈ t, ∃ J, pre σ J = x.2.2 := by
      intro x hx
      apply exists_pre
      have := (gP_gP (σ := σ) (hL hx)).symm.trans (hgg x hx)
      exact congrArg (fun z : LV α => z.2.2) this
    have hpair : ∀ x ∈ t, t = {x, gP σ (2 * h) x} := by
      intro x hx
      symm
      have hsub : ({x, gP σ (2 * h) x} : Finset (LV α)) ⊆ t := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · rw [mem_singleton.mp hz]; exact key x hx
      refine hmin _ (mem_YP.mpr ⟨hsub.trans hL, fun y hy z hz => hC y (hsub hy) z (hsub hz)⟩) hsub ⟨_, mem_insert_self _ _⟩ ?_
      rw [Finset.image_insert, Finset.image_singleton, hgg x hx]; exact Finset.pair_comm _ _
    have half : ∀ x ∈ t, x.2.1 ≤ h → ∃ a ∈ At m (osz σ) (mir σ) 1 h univ, eB σ h a = t := by
      intro x hx hj
      obtain ⟨J, hJ⟩ := hlab x hx
      obtain ⟨i, j, A⟩ := x
      simp only at hJ hj; subst hJ
      obtain ⟨a, ha, he⟩ := half_atom hm hh (hL hx) hj (by
        by_cases e : gP σ (2 * h) (i, j, pre σ J) = (i, j, pre σ J)
        · exact Or.inr e
        · exact Or.inl (hC _ hx _ (key _ hx) (Ne.symm e)))
      exact ⟨a, ha, by rw [he, ← hpair _ hx]⟩
    by_cases hj : x.2.1 ≤ h
    · exact half x hx hj
    by_cases hj' : (gP σ (2 * h) x).2.1 ≤ h
    · exact half _ (key x hx) hj'
    -- the remaining case: a perpendicular diagonal
    obtain ⟨J, hJ⟩ := hlab x hx
    obtain ⟨i, j, A⟩ := x
    simp only at hJ hj; subst hJ
    obtain ⟨a1, a2, a3, a4⟩ := mem_LP.mp (hL hx)
    simp only at a1 a2 a3 a4
    have hi : i ≠ 0 := by
      intro hi; apply hj'; unfold gP; rw [if_pos hi]; simp only; omega
    have e1 : gP σ (2 * h) (i, j, pre σ J) = (2 * h - j, 2 * h - i, pre σ (J.image (mir σ))) := by
      unfold gP; rw [if_neg hi, pre_image]
    rw [e1] at hj'
    simp only at hj'
    have hcw := card_pre σ J
    have hfix : gP σ (2 * h) (i, j, pre σ J) = (i, j, pre σ J) := by
      by_contra hne
      have hcl := hC _ hx _ (key _ hx) (Ne.symm hne)
      have e2 := wt_image (osz σ) (mir_mir σ) (osz_mir σ) J
      have hnn : ∀ {A B : Finset (Orb σ)}, wt (osz σ) A = wt (osz σ) B → ¬ A ⊂ B := by
        intro A B he hlt; have := wt_lt (osz σ) (osz_pos σ) hlt; omega
      rw [e1] at hcl
      simp only [CL, pre_disjoint, pre_ssubset] at hcl
      rcases hcl with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨_, _, c3⟩ | ⟨_, _, c3⟩
      · omega
      · omega
      · exact hnn e2 c3
      · exact hnn e2.symm c3
    have hp := hpair _ hx
    rw [hfix, Finset.pair_eq_singleton] at hp
    rw [e1] at hfix
    simp only [Prod.mk.injEq, pre_inj] at hfix
    obtain ⟨b1, b2, b3⟩ := hfix
    have hInv : Inv (mir σ) J := by
      intro c; rw [← mem_im (mir_mir σ), b3]
    have hJ0 : J ≠ ∅ := fun he => a3 (by rw [he, pre_empty])
    have hJu : J ≠ univ := fun he => a4 (by rw [he, pre_univ])
    rw [hcw] at a2
    have hE : Even (m * wt (osz σ) J + 1) := ⟨h - i, by omega⟩
    have hhf : hf m (osz σ) 1 J = h - i := by unfold hf; omega
    have hPm : J ∈ perps m (osz σ) (mir σ) 1 univ := mem_perps.mpr ⟨Finset.subset_univ _, hInv, hJ0, hJu, hE⟩
    refine ⟨Sum.inr (hf m (osz σ) 1 J, J), mem_union_right _ (mem_image_of_mem _ hPm), ?_⟩
    obtain ⟨k1, _⟩ := perpE hm hh hPm
    unfold eB
    simp only [eA, Finset.image_singleton, (EX_of_LP k1).2]
    rw [hp]
    simp only [vq, hhf, Finset.singleton_inj, Prod.mk.injEq, and_true]; omega

/-- compatibility of the atoms of the half polygon is compatibility of their diagonals -/
theorem Ca_iff (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) {x y : AT (Orb σ)}
    (hx : x ∈ At m (osz σ) (mir σ) 1 h univ) (hy : y ∈ At m (osz σ) (mir σ) 1 h univ) (hxy : x ≠ y) :
    Ca (mir σ) x y ↔ Clq CL (eA σ h x ∪ eA σ h y) := by
  have hxY := eA_clq hm hh hx
  have hyY := eA_clq hm hh hy
  have hS : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, x.2.1 ≤ h ∧ x.1 < x.2.1 ∧ Disjoint x.2.2 (x.2.2.image (mir σ)) ∧ x.2.2 ≠ ∅ ∧
      x.2.1 = x.1 + m * wt (osz σ) x.2.2 + 1 := by
    intro x hx; obtain ⟨_, h2, _, h4, h5, h6⟩ := mem_V.mp hx
    exact ⟨by omega, by omega, h4, h5, h6⟩
  have inj1 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ y ∈ V m (osz σ) (mir σ) 0 h univ, vx σ h x = vx σ h y → x = y := by
    intro x hx y hy hxy
    have h1 := hS x hx; have h2 := hS y hy
    simp only [vx, Prod.mk.injEq, pre_inj] at hxy
    obtain ⟨c1, c2, c3⟩ := hxy
    exact Prod.ext (by omega) (Prod.ext (by omega) c3)
  have inj2 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ y ∈ V m (osz σ) (mir σ) 0 h univ, vy σ h x = vy σ h y → x = y := by
    intro x hx y hy hxy
    have h1 := hS x hx; have h2 := hS y hy
    simp only [vy, Prod.mk.injEq, pre_inj] at hxy
    obtain ⟨c1, c2, c3⟩ := hxy
    refine Prod.ext (by omega) (Prod.ext (by omega) ?_)
    rw [← im_im σ x.2.2, c3, im_im]
  have hne : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ y ∈ V m (osz σ) (mir σ) 0 h univ, vx σ h x ≠ vy σ h y := by
    intro x hx y hy hxy
    have h1 := hS x hx; have h2 := hS y hy
    simp only [vx, vy, Prod.mk.injEq] at hxy; omega
  have hQ : ∀ P ∈ perps m (osz σ) (mir σ) 1 univ, 2 * hf m (osz σ) 1 P = m * wt (osz σ) P + 1 ∧ hf m (osz σ) 1 P ≤ h ∧
      Inv (mir σ) P := fun P hP => ⟨(perpE hm hh hP).2.2.1, (perpE hm hh hP).2.2.2.le, (mem_perps.mp hP).2.1⟩
  have hq1 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ P ∈ perps m (osz σ) (mir σ) 1 univ,
      vx σ h x ≠ vq σ h (hf m (osz σ) 1 P, P) ∧ vy σ h x ≠ vq σ h (hf m (osz σ) 1 P, P) := by
    intro x hx P hP
    have h1 := hS x hx; have h2 := hQ P hP
    constructor <;> intro hxy <;> simp only [vx, vy, vq, Prod.mk.injEq] at hxy <;> omega
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁; obtain ⟨y, hy₁, rfl⟩ := mem_image.mp hy; have hy := hy₁
    have hxy' : x ≠ y := fun he => hxy (by rw [he])
    rw [clq_union CL_symm hxY hyY]
    · obtain ⟨a, b, J⟩ := x; obtain ⟨a', b', K⟩ := y
      obtain ⟨h1, h1', h2, h3, h4⟩ := hS _ hx; obtain ⟨k1, k1', k2, k3, k4⟩ := hS _ hy
      simp only at h1 h1' h2 h3 h4 k1 k1' k2 k3 k4
      have d2 : Disjoint (J.image (mir σ)) K ↔ Disjoint J (K.image (mir σ)) := by
        rw [← dimg, im_im]
      simp only [eA, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, CL, vx, vy, pre_disjoint, pre_ssubset, dimg, d2,
        simg, Ca, Cs, dj]
      constructor
      · rintro (⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩)
        · exact ⟨⟨Or.inr (Or.inl ⟨by omega, c2⟩), Or.inl ⟨by omega, c3⟩⟩, Or.inr (Or.inl ⟨by omega, c3⟩), Or.inl ⟨by omega, c2⟩⟩
        · exact ⟨⟨Or.inl ⟨by omega, c2⟩, Or.inl ⟨by omega, c3⟩⟩, Or.inr (Or.inl ⟨by omega, c3⟩), Or.inr (Or.inl ⟨by omega, c2⟩)⟩
        · have c4 : Disjoint J (K.image (mir σ)) := h2.mono_right (Finset.image_subset_image c3.subset)
          exact ⟨⟨Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c3⟩)), Or.inl ⟨by omega, c4⟩⟩, Or.inr (Or.inl ⟨by omega, c4⟩),
            Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c3⟩))⟩
        · have c4 : Disjoint J (K.image (mir σ)) := k2.mono_left c3.subset
          exact ⟨⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩)), Or.inl ⟨by omega, c4⟩⟩, Or.inr (Or.inl ⟨by omega, c4⟩),
            Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩))⟩
      · rintro ⟨⟨c, e⟩, _, _⟩
        have e' : Disjoint J (K.image (mir σ)) := by
          rcases e with ⟨_, e⟩ | ⟨_, e⟩ | ⟨e, _, _⟩ | ⟨_, e, _⟩
          · exact e
          · exact e
          · omega
          · omega
        rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · exact Or.inr (Or.inl ⟨by omega, c2, e'⟩)
        · exact Or.inl ⟨by omega, c2, e'⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩))
    · intro u hu v hv
      simp only [eA, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact fun e => hxy' (inj1 x hx y hy e)
      · exact hne x hx y hy
      · exact fun e => hne y hy x hx e.symm
      · exact fun e => hxy' (inj2 x hx y hy e)
  · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁; obtain ⟨P, hP, rfl⟩ := mem_image.mp hy
    exact side_perp hS hQ hq1 hxY hyY hx hP
  · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hy; have hx := hx₁
    rw [Finset.union_comm]
    have := side_perp hS hQ hq1 hyY hxY hx hP
    exact this
  · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨Q, hQ', rfl⟩ := mem_image.mp hy
    have hPQ : P ≠ Q := fun he => hxy (by rw [he])
    obtain ⟨h1, h2, h3⟩ := hQ P hP; obtain ⟨k1, k2, k3⟩ := hQ Q hQ'
    rw [clq_union CL_symm hxY hyY]
    · simp only [eA, mem_singleton, forall_eq, CL, vq, pre_disjoint, pre_ssubset, Ca]
      constructor
      · rintro (⟨c1, c2⟩ | ⟨c1, c2⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c2⟩))
      · rintro (⟨c1, _⟩ | ⟨c1, _⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩)
        · omega
        · omega
        · have := Nat.mul_lt_mul_of_pos_left (wt_lt (osz σ) (osz_pos σ) c3) hm
          exact Or.inr ⟨by omega, c3⟩
        · have := Nat.mul_lt_mul_of_pos_left (wt_lt (osz σ) (osz_pos σ) c3) hm
          exact Or.inl ⟨by omega, c3⟩
    · intro u hu v hv e
      simp only [eA, mem_singleton] at hu hv
      rw [hu, hv] at e
      simp only [vq, Prod.mk.injEq, pre_inj] at e
      exact hPQ e.2.2

/-- different atoms of the half polygon give different atoms -/
theorem eB_inj (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) {x y : AT (Orb σ)}
    (hx : x ∈ At m (osz σ) (mir σ) 1 h univ) (hy : y ∈ At m (osz σ) (mir σ) 1 h univ) (hxy : eB σ h x = eB σ h y) : x = y := by
  have n1 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, nrm (2 * h) (vx σ h x) = vx σ h x := by
    intro x hx; obtain ⟨_, g2, _, _, _, g6⟩ := mem_V.mp hx
    unfold nrm; rw [if_neg]; simp only [vx]; omega
  have m1 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, vx σ h x ∈ eB σ h (Sum.inl x) := by
    intro x hx; rw [← n1 x hx]; exact mem_image_of_mem _ (by simp [eA])
  have m2 : ∀ P ∈ perps m (osz σ) (mir σ) 1 univ, eB σ h (Sum.inr (hf m (osz σ) 1 P, P)) = {vq σ h (hf m (osz σ) 1 P, P)} := by
    intro P hP; unfold eB; simp only [eA, Finset.image_singleton, (EX_of_LP (perpE hm hh hP).1).2]
  have m3 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ P ∈ perps m (osz σ) (mir σ) 1 univ,
      vx σ h x ≠ vq σ h (hf m (osz σ) 1 P, P) := by
    intro x hx P hP e
    obtain ⟨_, g2, _, _, _, g6⟩ := mem_V.mp hx
    have := (perpE hm hh hP).2.2.1
    simp only [vx, vq, Prod.mk.injEq] at e; omega
  have m4 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ y ∈ V m (osz σ) (mir σ) 0 h univ,
      eB σ h (Sum.inl x) = eB σ h (Sum.inl y) → x = y := by
    intro x hx y hy hxy
    have h1 := m1 x hx
    rw [hxy] at h1
    obtain ⟨_, g2, _, g4, _, g6⟩ := mem_V.mp hx
    obtain ⟨_, k2, _, k4, _, k6⟩ := mem_V.mp hy
    have e0 : eB σ h (Sum.inl y) = {vx σ h y, nrm (2 * h) (vy σ h y)} := by
      unfold eB; simp only [eA, Finset.image_insert, Finset.image_singleton, n1 y hy]
    rw [e0, mem_insert, mem_singleton] at h1
    obtain ⟨a, b, J⟩ := x; obtain ⟨a', b', K⟩ := y
    simp only at g2 g4 g6 k2 k4 k6
    rcases h1 with e | e
    · simp only [vx, Prod.mk.injEq, pre_inj] at e
      obtain ⟨c1, c2, c3⟩ := e
      exact Prod.ext (by simp only; omega) (Prod.ext (by simp only; omega) c3)
    · by_cases hb : h + b' = 2 * h
      · have e1 : nrm (2 * h) (vy σ h (a', b', K)) = (0, h + a', univ \ pre σ (K.image (mir σ))) := by
          unfold nrm vy; rw [if_pos hb]
        rw [e1] at e
        simp only [vx, Prod.mk.injEq] at e
        obtain ⟨c1, c2, c3⟩ := e
        have ha' : a' = 0 := by omega
        have hK : univ \ pre σ (K.image (mir σ)) = pre σ K := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · apply dis_cmpl.mp; rw [pre_disjoint]; exact k4.symm
          · have k7 := mul_cmpl m (pre σ (K.image (mir σ)))
            rw [card_pre σ (K.image (mir σ)), wt_image (osz σ) (mir_mir σ) (osz_mir σ) K, ← card_pre σ K] at k7
            rw [← card_pre σ K] at k6
            exact Nat.le_of_mul_le_mul_left (by omega : m * _ ≤ m * _) hm
        rw [hK, pre_inj] at c3
        exact Prod.ext (by simp only; omega) (Prod.ext (by simp only; omega) c3)
      · have e1 : nrm (2 * h) (vy σ h (a', b', K)) = vy σ h (a', b', K) := by
          unfold nrm; rw [if_neg]; simp only [vy]; exact hb
        rw [e1] at e
        simp only [vx, vy, Prod.mk.injEq] at e; omega
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; obtain ⟨y, hy₁, rfl⟩ := mem_image.mp hy
    rw [m4 x hx₁ y hy₁ hxy]
  · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; obtain ⟨P, hP, rfl⟩ := mem_image.mp hy
    have := m1 x hx₁
    rw [hxy, m2 P hP, mem_singleton] at this
    exact absurd this (m3 x hx₁ P hP)
  · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hy
    have := m1 x hx₁
    rw [← hxy, m2 P hP, mem_singleton] at this
    exact absurd this (m3 x hx₁ P hP)
  · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨Q, hQ', rfl⟩ := mem_image.mp hy
    rw [m2 P hP, m2 Q hQ', Finset.singleton_inj] at hxy
    simp only [vq, Prod.mk.injEq, pre_inj] at hxy
    rw [hxy.2.2]

/-- **The orbit complex of `(σ, reflection)` on the labelled dissections, axis through two vertices.** -/
theorem orbSumP_eq_Tot (hm : 0 < m) (hh : 2 * h = m * Fintype.card α + 2) :
    orbSum (YP α m (2 * h)) (gP σ (2 * h)) = Tot m (osz σ) (mir σ) 1 h univ := by
  rw [orbSum_flag (C := CL) (X := LP α m (2 * h)) (fun f => mem_YP), ← eB_atoms hm hh]
  apply cl_image
  · intro x hx y hy hxy
    exact eB_inj hm hh (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy) hxy
  · intro x hx y hy hxy
    have hxY := mem_YP.mp (eB_mem hm hh hx)
    have hyY := mem_YP.mp (eB_mem hm hh hy)
    have hc := eA_CV hm hh hx hy
    have hU : (eB σ h x ∪ eB σ h y ∈ YP α m (2 * h)) ↔ Clq CL (eA σ h x ∪ eA σ h y) := by
      rw [mem_YP, and_iff_right (Finset.union_subset hxY.1 hyY.1)]
      unfold eB
      rw [← Finset.image_union]
      exact Clq_nrm hm hh (fun x hx => (hc x hx).1) (fun x hx => (hc x hx).2)
    rw [hU]; exact Ca_iff hm hh hx hy hxy

theorem polygon_even (hmo : Odd m) (hN : Even (Fintype.card α)) (hh : 2 * h = m * Fintype.card α + 2) :
    orbSum (YP α m (2 * h)) (gP σ (2 * h)) =
      sz ((cycs σ).filter (fun C => Odd C.card)).card *
        Φ m (Fintype.card α) (∑ C ∈ (cycs σ).filter (fun C => Odd C.card), C.card)
          ((cycs σ).filter (fun C => Even C.card)).card := by
  have hW : wt (osz σ) (univ : Finset (Orb σ)) = Fintype.card α := by
    rw [← card_pre, pre_univ, Finset.card_univ]
  rw [orbSumP_eq_Tot hmo.pos hh, Tot_even m hmo (osz σ) (mir σ) (osz_pos σ) (mir_mir σ) (osz_mir σ) (osz_odd σ) (inv_univ σ)
    (by rw [hW]; exact hN) (by rw [hW]; exact hh), hW, card_even]
  have h1 := sum_odd σ (fun _ => 1)
  have h2 := sum_odd σ id
  simp only [Finset.sum_const, smul_eq_mul, mul_one, id] at h1 h2
  rw [h1]; congr 2

end main
end P4TR

namespace P4TR
open Finset F1 F16 DICTA
open scoped Classical
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section
variable {n : ℕ} {cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))} (χ : Bicolouring cs)

/-- the sign of the base point of a label: `x_a = sgn a •` the centred indicator of the base label set -/
noncomputable def sgn (a : Fin n →₀ ℝ) : ℝ := (-1 : ℝ) ^ tz χ a * (if wp χ = 0 then 1 else -1)

theorem sgn_ne (a : Fin n →₀ ℝ) : sgn χ a ≠ 0 := by
  unfold sgn
  refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) ?_
  split_ifs <;> norm_num

/-- `x` is the label of `f` with the sign `ε` -/
def RepS (ε : ℝ) (f : Fin (n + 1) → ℝ) (x : LV (Fin (n + 1))) : Prop := x.2.1 = x.1 + x.2.2.card + 1 ∧ f = ε • ind x.2.2

theorem RepS_unique {ε : ℝ} (hε : ε ≠ 0) {f : Fin (n + 1) → ℝ} {x y : LV (Fin (n + 1))} (hx : RepS ε f x) (hy : RepS ε f y)
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  have hc : x.2.2.card = y.2.2.card := by have := hx.1; have := hy.1; omega
  refine Prod.ext h1 (Prod.ext h2 (ind_inj hc ?_))
  have h := hx.2.symm.trans hy.2
  funext z
  have h' := congrFun h z
  simp only [Pi.smul_apply, smul_eq_mul] at h'
  exact mul_left_cancel₀ hε h'

theorem E_actS (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (u : Equiv.Perm (Fin (n + 1))) (v : Fin n →₀ ℝ) (ε : ℝ)
    (B : Finset (Fin (n + 1))) (h : E v = ε • ind B) :
    E (F16.CoxeterSystem.geometricRepresentation cs u v) = ε • ind (B.image u) := by
  funext z
  rw [E_act cs hcs, h]
  simp only [Pi.smul_apply, ind_perm u B z]

variable (hn : 0 < n)

include hn in
theorem E_xvS {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) : E (xv χ a) = sgn χ a • ind (bs χ a) := by
  obtain ⟨h1, h2, h3⟩ := dict_internal χ ha
  set k := (dict χ a).2 - (dict χ a).1 - 1 with hk
  set x : ℤ := (dict χ a).1 + tz χ a with hx
  have hxv : (-1 : ℝ) ^ tz χ a • ∑ t ∈ range k, wv (wp χ) n (x + t) = xv χ a := by
    apply F28.GlueOpt.eq_xv_of_sub_eq cs ⟨χ.colour, χ.comm⟩
    change (-1 : ℝ) ^ tz χ a • ∑ t ∈ range k, wv (wp χ) n (x + t) -
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        ((-1 : ℝ) ^ tz χ a • ∑ t ∈ range k, wv (wp χ) n (x + t)) = a
    rw [map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    simp only [cox_wv χ hn _ 0]
    have h4 : ∑ t ∈ range k, (wv (wp χ) n (x + t) - wv (wp χ) n (x + t + 1)) = wv (wp χ) n x - wv (wp χ) n (x + k) := by
      have := Finset.sum_range_sub' (fun t : ℕ => wv (wp χ) n (x + t)) k
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at this
      exact this
    rw [h4, wv_sub]
    conv_rhs => rw [lift_base χ hn ha (tz χ a) (tz_spec χ hn ha)]
    unfold liftZ
    have e2 : ((dict χ a).2 : ℤ) + tz χ a - 1 = x + k := by omega
    rw [e2]
  rw [← hxv]
  have h5 : ∀ (c : ℝ) (v : Fin n →₀ ℝ), E (c • v) = c • E v := by intro c v; funext z; simp [E]
  rw [h5, E_sum_wv _ _ _ (by omega)]
  have hb : bs χ a = seg (wp χ) n x k := rfl
  rw [hb]
  unfold sgn
  split_ifs
  · rw [mul_one]
  · rw [mul_neg_one, neg_smul, smul_neg]

theorem LP_iff {x : LV (Fin (n + 1))} : x ∈ LP (Fin (n + 1)) 1 (n + 3) ↔
    x.2.1 ≤ n + 2 ∧ x.2.1 = x.1 + x.2.2.card + 1 ∧ x.2.2 ≠ ∅ ∧ x.2.2 ≠ univ := by
  rw [mem_LP, one_mul, Nat.lt_succ_iff]

/-- the labelled diagonal of a vertex, with the sign of its root -/
noncomputable def LaE (v : CPFVtx (Fin n)) : LV (Fin (n + 1)) :=
  ((dict χ v.root).1, (dict χ v.root).2,
    Classical.epsilon fun A : Finset (Fin (n + 1)) => RepS (sgn χ v.root) (E v.pt) ((dict χ v.root).1, (dict χ v.root).2, A))

theorem LP_internal {x : LV (Fin (n + 1))} (hx : x ∈ LP (Fin (n + 1)) 1 (n + 3)) : EarLimit.Internal (n + 2) (arc x) := by
  obtain ⟨h1, h2, h3, h4⟩ := LP_iff.mp hx
  have h5 : 0 < x.2.2.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h3)
  have h6 : x.2.2.card < n + 1 := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h4)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  refine ⟨?_, h1, ?_⟩ <;> simp only [arc] <;> omega

theorem base_memP {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (u : Equiv.Perm (Fin (n + 1))) :
    ((dict χ a).1, (dict χ a).2, (bs χ a).image u) ∈ LP (Fin (n + 1)) 1 (n + 3) := by
  obtain ⟨h1, h2, h3⟩ := bs_card χ ha
  have h4 := (dict_internal χ ha).2.1
  have h5 : ((bs χ a).image u).card = (bs χ a).card := Finset.card_image_of_injective _ u.injective
  rw [LP_iff]
  refine ⟨h4, by simp only [h5]; exact h1, fun h => ?_, fun h => ?_⟩
  · simp only at h; rw [h] at h5; simp at h5; omega
  · simp only at h; rw [h, Finset.card_univ, Fintype.card_fin] at h5; omega

variable (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ)

include hcs hn in
theorem RepS_base {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (u : Equiv.Perm (Fin (n + 1))) :
    RepS (sgn χ a) (E (F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)))
      ((dict χ a).1, (dict χ a).2, (bs χ a).image u) := by
  refine ⟨?_, E_actS hcs u _ _ _ (E_xvS χ hn ha)⟩
  simp only [Finset.card_image_of_injective _ u.injective]; exact (bs_card χ ha).1

include hcs hn in
/-- the labelled diagonal of `(a, u x_a)` -/
theorem LaE_eq {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (u : Equiv.Perm (Fin (n + 1))) :
    LaE χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ =
      ((dict χ a).1, (dict χ a).2, (bs χ a).image u) := by
  have h1 := RepS_base χ hn hcs ha u
  have h2 : RepS (sgn χ a) (E (F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)))
      (LaE χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩) :=
    Classical.epsilon_spec (p := fun A : Finset (Fin (n + 1)) =>
      RepS (sgn χ a) (E (F16.CoxeterSystem.geometricRepresentation cs u (xv χ a))) ((dict χ a).1, (dict χ a).2, A)) ⟨_, h1⟩
  exact (RepS_unique (sgn_ne χ a) h1 h2 rfl rfl).symm

include hcs hn in
theorem LaE_mem {v : CPFVtx (Fin n)} (hv : v ∈ verts (cpf cs χ)) :
    LaE χ v ∈ LP (Fin (n + 1)) 1 (n + 3) ∧ RepS (sgn χ v.root) (E v.pt) (LaE χ v) ∧ arc (LaE χ v) = dict χ v.root := by
  obtain ⟨ha, u, hu⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
  obtain ⟨a, y⟩ := v
  simp only at ha hu; subst hu
  rw [LaE_eq χ hn hcs ha u]
  exact ⟨base_memP χ ha u, RepS_base χ hn hcs ha u, rfl⟩

theorem CLP_not_cross {x y : LV (Fin (n + 1))} (hx : x ∈ LP (Fin (n + 1)) 1 (n + 3))
    (hy : y ∈ LP (Fin (n + 1)) 1 (n + 3)) (hc : CL x y) : ¬ EarLimit.Cross (arc x) (arc y) := by
  obtain ⟨h1, h2, _, _⟩ := LP_iff.mp hx
  obtain ⟨k1, k2, _, _⟩ := LP_iff.mp hy
  unfold EarLimit.Cross arc
  rcases hc with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨c1, c2, _⟩ | ⟨c1, c2, _⟩ <;> simp only <;> omega

theorem CLP_arc_ne {x y : LV (Fin (n + 1))} (hx : x ∈ LP (Fin (n + 1)) 1 (n + 3))
    (hy : y ∈ LP (Fin (n + 1)) 1 (n + 3)) (hc : CL x y) : arc x ≠ arc y := by
  obtain ⟨h1, h2, _, _⟩ := LP_iff.mp hx
  obtain ⟨k1, k2, _, _⟩ := LP_iff.mp hy
  intro he
  simp only [arc, Prod.mk.injEq] at he
  rcases hc with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨_, _, c3⟩ | ⟨_, _, c3⟩
  · omega
  · omega
  · have := Finset.card_lt_card c3; omega
  · have := Finset.card_lt_card c3; omega

theorem CLP_two {x y x' y' : LV (Fin (n + 1))} (hx : x ∈ LP (Fin (n + 1)) 1 (n + 3))
    (hy : y ∈ LP (Fin (n + 1)) 1 (n + 3)) (hx' : x' ∈ LP (Fin (n + 1)) 1 (n + 3)) (hy' : y' ∈ LP (Fin (n + 1)) 1 (n + 3))
    (ex : arc x = arc x') (ey : arc y = arc y') (h1 : CL x y) (h2 : CL x' y') :
    (x.2.2 ⊂ y.2.2 ∧ x'.2.2 ⊂ y'.2.2) ∨ (y.2.2 ⊂ x.2.2 ∧ y'.2.2 ⊂ x'.2.2) ∨
      (Disjoint x.2.2 y.2.2 ∧ Disjoint x'.2.2 y'.2.2) := by
  obtain ⟨a1, a2, _, _⟩ := LP_iff.mp hx
  obtain ⟨b1, b2, _, _⟩ := LP_iff.mp hy
  obtain ⟨c1, c2, _, _⟩ := LP_iff.mp hx'
  obtain ⟨d1, d2, _, _⟩ := LP_iff.mp hy'
  simp only [arc, Prod.mk.injEq] at ex ey
  rcases h1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;>
    rcases h2 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;>
    first
      | exact Or.inr (Or.inr ⟨p2, q2⟩)
      | exact Or.inr (Or.inl ⟨p3, q3⟩)
      | exact Or.inl ⟨p3, q3⟩
      | (exfalso; have := Finset.card_lt_card p3; have := Finset.card_lt_card q3; omega)
      | (exfalso; omega)

/-! ### the faces -/

include hcs hn in
theorem LaE_inj : Set.InjOn (LaE χ) (verts (cpf cs χ) : Set (CPFVtx (Fin n))) := by
  intro v hv v' hv' h1
  have hv := Finset.mem_coe.mp hv; have hv' := Finset.mem_coe.mp hv'
  obtain ⟨ha, u, hu⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
  obtain ⟨ha', u', hu'⟩ := (F44.Vert.mem_verts_cpf cs χ v').1 hv'
  obtain ⟨a, y⟩ := v; obtain ⟨a', y'⟩ := v'
  simp only at ha hu ha' hu'; subst hu; subst hu'
  rw [LaE_eq χ hn hcs ha u, LaE_eq χ hn hcs ha' u'] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨e1, e2, e3⟩ := h1
  have haa : a = a' := (dict_bijOn χ).injOn (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr ha') (Prod.ext e1 e2)
  subst haa
  congr 1
  apply E_inj
  rw [E_actS hcs u _ _ _ (E_xvS χ hn ha), E_actS hcs u' _ _ _ (E_xvS χ hn ha), e3]

include hcs hn in
theorem LaE_image : (verts (cpf cs χ)).image (LaE χ) = LP (Fin (n + 1)) 1 (n + 3) := by
  ext x; rw [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (LaE_mem χ hn hcs hv).1
  · intro hx
    obtain ⟨a, ha, hax⟩ := (dict_bijOn χ).surjOn (LP_internal hx)
    have ha := Finset.mem_coe.mp ha
    obtain ⟨h1, h2, h3⟩ := bs_card χ ha
    have k2 := (LP_iff.mp hx).2.1
    have e1 : (dict χ a).1 = x.1 := congrArg Prod.fst hax
    have e2 : (dict χ a).2 = x.2.1 := congrArg Prod.snd hax
    obtain ⟨τ, hτ, _⟩ := swap_sets _ (bs χ a) x.2.2 rfl (by omega)
    refine ⟨⟨a, F16.CoxeterSystem.geometricRepresentation cs τ (xv χ a)⟩, F44.Vert.mk_mem_verts cs χ ha τ, ?_⟩
    rw [LaE_eq χ hn hcs ha τ, hτ, e1, e2]

include hcs hn in
/-- the faces of `CPF(A_n)` are the pairwise compatible sets of labelled diagonals -/
theorem faceE_iff (f : Finset (CPFVtx (Fin n))) :
    f ∈ cpf cs χ ↔ f ⊆ verts (cpf cs χ) ∧ Clq CL (f.image (LaE χ)) := by
  constructor
  · intro hf
    obtain ⟨F, hF, u, hu⟩ := (F16.CpfApi.mem_cpf_iff cs χ f).1 hf
    obtain ⟨hFa, hFc⟩ := (F16.CpfApi.mem_gammaC_iff χ F).1 hF
    refine ⟨fun v hv => F44.Vert.mem_verts_of_mem_face cs χ hf hv, ?_⟩
    intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨v', hv', rfl⟩ := mem_image.mp hy
    obtain ⟨a, ha, rfl⟩ := (hu v).1 hv
    obtain ⟨b, hb, rfl⟩ := (hu v').1 hv'
    have hab : a ≠ b := by rintro rfl; exact hxy rfl
    have hc := (compat_iff χ hn (hFa ha) (hFa hb)).1 (hFc a ha b hb hab)
    have hdn : dict χ a ≠ dict χ b := fun e =>
      hab ((dict_bijOn χ).injOn (Finset.mem_coe.mpr (hFa ha)) (Finset.mem_coe.mpr (hFa hb)) e)
    rw [LaE_eq χ hn hcs (hFa ha) u, LaE_eq χ hn hcs (hFa hb) u]
    exact CL_image u (base_CL χ hn (hFa ha) (hFa hb) hdn hc.2)
  · rintro ⟨hf, hC⟩
    have hroot : ∀ v ∈ f, v.root ∈ aPos cs := fun v hv => ((F44.Vert.mem_verts_cpf cs χ v).1 (hf hv)).1
    have mΘ : ∀ v ∈ f, LaE χ v ∈ LP (Fin (n + 1)) 1 (n + 3) := fun v hv => (LaE_mem χ hn hcs (hf hv)).1
    set Bk : CPFVtx (Fin n) → LV (Fin (n + 1)) := fun v =>
      ((dict χ v.root).1, (dict χ v.root).2, (bs χ v.root).image (1 : Equiv.Perm (Fin (n + 1)))) with hBk
    have mB : ∀ v ∈ f, Bk v ∈ LP (Fin (n + 1)) 1 (n + 3) := fun v hv => base_memP χ (hroot v hv) 1
    have ear : ∀ v ∈ f, arc (Bk v) = arc (LaE χ v) := fun v hv => (LaE_mem χ hn hcs (hf hv)).2.2.symm
    have hCL : ∀ v ∈ f, ∀ v' ∈ f, v ≠ v' → CL (LaE χ v) (LaE χ v') := by
      intro v hv v' hv' hne
      exact hC _ (mem_image_of_mem _ hv) _ (mem_image_of_mem _ hv')
        (fun e => hne (LaE_inj χ hn hcs (Finset.mem_coe.mpr (hf hv)) (Finset.mem_coe.mpr (hf hv')) e))
    have hdn : ∀ v ∈ f, ∀ v' ∈ f, v ≠ v' → dict χ v.root ≠ dict χ v'.root ∧
        ¬ EarLimit.Cross (dict χ v.root) (dict χ v'.root) := by
      intro v hv v' hv' hne
      have c := hCL v hv v' hv' hne
      have e1 := (LaE_mem χ hn hcs (hf hv)).2.2
      have e2 := (LaE_mem χ hn hcs (hf hv')).2.2
      rw [← e1, ← e2]
      exact ⟨CLP_arc_ne (mΘ v hv) (mΘ v' hv') c, CLP_not_cross (mΘ v hv) (mΘ v' hv') c⟩
    have hBCL : ∀ v ∈ f, ∀ v' ∈ f, v ≠ v' → CL (Bk v) (Bk v') := by
      intro v hv v' hv' hne
      obtain ⟨d1, d2⟩ := hdn v hv v' hv' hne
      exact CL_image 1 (base_CL χ hn (hroot v hv) (hroot v' hv') d1 d2)
    obtain ⟨u, hu⟩ := laminar _ f rfl (fun v => (Bk v).2.2) (fun v => (LaE χ v).2.2)
      (by
        intro v hv
        have a1 := (LP_iff.mp (mB v hv)).2.1
        have a2 := (LP_iff.mp (mΘ v hv)).2.1
        have e := ear v hv
        simp only [arc, Prod.mk.injEq] at e; omega)
      (fun v hv v' hv' hne => CLP_two (mB v hv) (mB v' hv') (mΘ v hv) (mΘ v' hv') (ear v hv) (ear v' hv')
        (hBCL v hv v' hv' hne) (hCL v hv v' hv' hne))
    have hpt : ∀ v ∈ f, F16.CoxeterSystem.geometricRepresentation cs u (xv χ v.root) = v.pt := by
      intro v hv
      have ha := hroot v hv
      apply E_inj
      rw [E_actS hcs u _ _ _ (E_xvS χ hn ha), (LaE_mem χ hn hcs (hf hv)).2.1.2]
      congr 2
      rw [← hu v hv]
      simp only [hBk]
      congr 1; ext z; simp
    refine (F16.CpfApi.mem_cpf_iff cs χ f).2 ⟨f.image CPFVtx.root, ?_, u, ?_⟩
    · refine (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨?_, ?_⟩
      · intro a ha; obtain ⟨v, hv, rfl⟩ := mem_image.mp ha; exact hroot v hv
      · intro a ha b hb hab
        obtain ⟨v, hv, rfl⟩ := mem_image.mp ha; obtain ⟨v', hv', rfl⟩ := mem_image.mp hb
        have hne : v ≠ v' := by rintro rfl; exact hab rfl
        exact (compat_iff χ hn (hroot v hv) (hroot v' hv')).2 ⟨hab, (hdn v hv v' hv' hne).2⟩
    · intro v
      constructor
      · intro hv; exact ⟨v.root, mem_image_of_mem _ hv, by rw [hpt v hv]⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
        rw [hpt v hv]; exact hv

/-! ### the reflection `v ↦ -v` -/

include hn in
/-- the labels `-α_i` with `i` in the colour class of the node `0` are the diagonals perpendicular to the axis -/
theorem perp_iff {b : Bool} (hb : colourParity χ hn b = 0) {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) :
    (∃ i, χ.colour i = b ∧ a = -simpleRoot i) ↔ (dict χ a).1 + (dict χ a).2 = n + 3 := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hp := (colour_iff_parity χ hn b i).1 hi
    rw [hb] at hp
    have := i.isLt
    rw [dict_neg_simple]
    unfold snake; rw [if_pos hp]; simp only; omega
  · intro hs
    obtain ⟨h1, h2, h3⟩ := dict_internal χ ha
    have hk : 2 * ((dict χ a).1 - 1) < n := by omega
    refine ⟨⟨2 * ((dict χ a).1 - 1), hk⟩, (colour_iff_parity χ hn b _).2 (by rw [hb]; simp only; omega), ?_⟩
    apply (dict_bijOn χ).injOn (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr (F44.Vert.neg_simpleRoot_mem_aPos cs _))
    rw [dict_neg_simple]
    unfold snake; rw [if_pos (by simp only; omega)]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega

include hn in
/-- the turn number of a label -/
theorem tz_val {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) : tz χ a =
    if wp χ = 0 then (if (dict χ a).1 + (dict χ a).2 < n + 3 then 0 else -1)
      else (if (dict χ a).1 + (dict χ a).2 ≤ n + 3 then -1 else -2) := by
  have h1 := tz_spec χ hn ha
  have l1 : HXT41.levIdx χ a < n + 3 := by rw [level_eq χ hn ha]; exact Nat.mod_lt _ (by omega)
  obtain ⟨a1, a2, a3⟩ := dict_internal χ ha
  have hp : (0 : ℤ) < (n : ℤ) + 3 := by positivity
  have up : ∀ c : ℤ, (c * ((n : ℤ) + 3) < tz χ a * ((n : ℤ) + 3)) → c < tz χ a := fun c h => lt_of_mul_lt_mul_right h hp.le
  have dn : ∀ c : ℤ, (tz χ a * ((n : ℤ) + 3) < c * ((n : ℤ) + 3)) → tz χ a < c := fun c h => lt_of_mul_lt_mul_right h hp.le
  unfold kap at h1
  split_ifs at h1 ⊢ with h0 h2 h2
  · have := up (-1) (by omega); have := dn 1 (by omega); omega
  · have := up (-2) (by omega); have := dn 0 (by omega); omega
  · push_cast at h1
    have := up (-2) (by omega); have := dn 0 (by omega); omega
  · push_cast at h1
    have := up (-3) (by omega); have := dn (-1) (by omega); omega

theorem sgn_neg {a a' : Fin n →₀ ℝ} (h : tz χ a' = tz χ a + 1 ∨ tz χ a = tz χ a' + 1) : sgn χ a' = -sgn χ a := by
  have hm : (-1 : ℝ) ≠ 0 := by norm_num
  unfold sgn
  rcases h with h | h
  · rw [h, zpow_add_one₀ hm]; ring
  · rw [h, zpow_add_one₀ hm]; ring

include hn in
/-- one of the two reflections is `v ↦ -v`; it keeps the point exactly on the diagonals perpendicular to the axis -/
theorem exists_vertex_axis : ∃ F : Refl, ∀ v ∈ verts (cpf cs χ), Fx χ F v ∈ verts (cpf cs χ) ∧
    dict χ (Fx χ F v).root = reflE n 0 (dict χ v.root) ∧
      (Fx χ F v).pt = if (dict χ v.root).1 + (dict χ v.root).2 = n + 3 then v.pt else -v.pt := by
  have hL := F44.OptApi.levelsL1_at cs (path_irreducible hn) χ
  by_cases hP : wp χ = 0
  · refine ⟨Refl.S, fun v hv => ?_⟩
    have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
    have hb : colourParity χ hn false = 0 := by rw [← wp_eq χ hn]; exact hP
    change Sx χ v ∈ _ ∧ dict χ (Sx χ v).root = _ ∧ (Sx χ v).pt = _
    refine ⟨F44.Vert.mk_mem_verts cs χ (F44.Bridge.sphi_mem_aPos cs χ ha) _, ?_, ?_⟩
    · have := dict_sphi χ hn ha; rw [if_pos hP] at this; exact this
    · rw [F44.SLift.slift cs χ v hv]
      simp only [perp_iff χ hn hb ha]
  · refine ⟨Refl.SR, fun v hv => ?_⟩
    have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
    have hR := (F44.Bridge.rphi_bijOn cs χ).mapsTo (Finset.mem_coe.2 ha)
    have hb : colourParity χ hn true = 0 := by
      have := wp_le χ hn
      rw [parity_true, ← wp_eq χ hn]; omega
    change SRx χ v ∈ _ ∧ dict χ (SRx χ v).root = _ ∧ (SRx χ v).pt = _
    refine ⟨F44.Vert.mk_mem_verts cs χ (F44.Bridge.sphi_mem_aPos cs χ (Finset.mem_coe.1 hR)) _, ?_, ?_⟩
    · have := dict_srphi χ hn ha; rw [if_neg hP] at this; exact this
    · rw [(F44.RLift.rlift cs χ hL v hv).2]
      simp only [perp_iff χ hn hb ha]

theorem gP_eq (w : Equiv.Perm (Fin (n + 1))) (L : ℕ) (x : LV (Fin (n + 1))) :
    gP w L x = if x.1 = 0 then (0, L - x.2.1, univ \ x.2.2.image w) else (L - x.2.1, L - x.1, x.2.2.image w) := by
  unfold gP; congr!

include hcs hn in
theorem LaE_map : ∃ F : Refl, ∀ w : Equiv.Perm (Fin (n + 1)), ∀ v ∈ verts (cpf cs χ), Tmap χ F w v ∈ verts (cpf cs χ) ∧
    LaE χ (Tmap χ F w v) = gP w (n + 3) (LaE χ v) := by
  obtain ⟨F, hF⟩ := exists_vertex_axis χ hn
  refine ⟨F, fun w v hv => ?_⟩
  have hw : act cs w v ∈ verts (cpf cs χ) := F44.Vert.act_mem_verts cs χ w hv
  obtain ⟨t1, t2, t3⟩ := hF _ hw
  change Fx χ F (act cs w v) ∈ _ ∧ LaE χ (Fx χ F (act cs w v)) = _
  refine ⟨t1, ?_⟩
  obtain ⟨l1, l2, l3⟩ := LaE_mem χ hn hcs t1
  obtain ⟨m1, m2, m3⟩ := LaE_mem χ hn hcs hv
  have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  have ha' := ((F44.Vert.mem_verts_cpf cs χ _).1 t1).1
  have hr : (act cs w v).root = v.root := rfl
  have hq : (act cs w v).pt = F16.CoxeterSystem.geometricRepresentation cs w v.pt := rfl
  rw [hr] at t2 t3
  rw [hq] at t3
  obtain ⟨d1, d2, d3⟩ := dict_internal χ ha
  have c1 := (LP_iff.mp m1).2.1
  have e1 : (LaE χ v).1 = (dict χ v.root).1 := congrArg Prod.fst m3
  have e2 : (LaE χ v).2.1 = (dict χ v.root).2 := congrArg Prod.snd m3
  have hE := E_actS hcs w _ _ _ m2.2
  have hcw : ((LaE χ v).2.2.image w).card = (LaE χ v).2.2.card := Finset.card_image_of_injective _ w.injective
  have z1 := tz_val χ hn ha
  have z2 := tz_val χ hn ha'
  have r1 : refl n 0 (dict χ v.root).1 = if (dict χ v.root).1 = 0 then 0 else n + 3 - (dict χ v.root).1 := by
    rw [refl_eq (by omega) (by omega)]; split_ifs <;> omega
  have r2 : refl n 0 (dict χ v.root).2 = n + 3 - (dict χ v.root).2 := by
    rw [refl_eq (by omega) d2, if_neg (by omega)]; omega
  have f0 : (dict χ (Fx χ F (act cs w v)).root).1 = (gP w (n + 3) (LaE χ v)).1 ∧
      (dict χ (Fx χ F (act cs w v)).root).2 = (gP w (n + 3) (LaE χ v)).2.1 := by
    rw [t2, gP_eq, e1, e2]
    unfold reflE EarLimit.edge
    rw [r1, r2]
    split_ifs with h0 <;> simp only <;> omega
  have g1 : (LaE χ (Fx χ F (act cs w v))).1 = (gP w (n + 3) (LaE χ v)).1 := (congrArg Prod.fst l3).trans f0.1
  have g2 : (LaE χ (Fx χ F (act cs w v))).2.1 = (gP w (n + 3) (LaE χ v)).2.1 := (congrArg Prod.snd l3).trans f0.2
  refine RepS_unique (sgn_ne χ _) l2 ?_ g1 g2
  by_cases h0 : (dict χ v.root).1 = 0
  · have eg : gP w (n + 3) (LaE χ v) = (0, n + 3 - (LaE χ v).2.1, univ \ (LaE χ v).2.2.image w) := by
      rw [gP_eq, if_pos (by rw [e1]; exact h0)]
    rw [eg] at f0 ⊢
    simp only at f0
    rw [f0.1, f0.2, e2] at z2
    have hz : tz χ (Fx χ F (act cs w v)).root = tz χ v.root := by
      rw [z1, z2]; split_ifs <;> omega
    have hs : sgn χ (Fx χ F (act cs w v)).root = sgn χ v.root := by unfold sgn; rw [hz]
    refine ⟨?_, ?_⟩
    · have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((LaE χ v).2.2.image w))
      rw [Finset.card_univ, Fintype.card_fin] at this
      simp only; omega
    · rw [t3, if_neg (by omega), E_neg, hE, hs]
      have hi : ind (univ \ (LaE χ v).2.2.image w) = -ind ((LaE χ v).2.2.image w) := by
        have := ind_compl (α := Fin (n + 1)) (by rw [Fintype.card_fin]; omega) ((LaE χ v).2.2.image w)
        convert this
      change _ = sgn χ v.root • ind (univ \ (LaE χ v).2.2.image w)
      rw [hi, smul_neg]
  · have eg : gP w (n + 3) (LaE χ v) = (n + 3 - (LaE χ v).2.1, n + 3 - (LaE χ v).1, (LaE χ v).2.2.image w) := by
      rw [gP_eq, if_neg (by rw [e1]; exact h0)]
    rw [eg] at f0 ⊢
    simp only at f0
    rw [f0.1, f0.2, e1, e2] at z2
    refine ⟨by simp only; omega, ?_⟩
    by_cases hp : (dict χ v.root).1 + (dict χ v.root).2 = n + 3
    · have hz : tz χ (Fx χ F (act cs w v)).root = tz χ v.root := by
        rw [z1, z2]; split_ifs <;> omega
      have hs : sgn χ (Fx χ F (act cs w v)).root = sgn χ v.root := by unfold sgn; rw [hz]
      rw [t3, if_pos hp, hE, hs]
    · have hs : sgn χ (Fx χ F (act cs w v)).root = -sgn χ v.root := by
        apply sgn_neg
        rw [z1, z2]; split_ifs <;> omega
      rw [t3, if_neg hp, E_neg, hE, hs, neg_smul]

include hcs hn in
/-- the orbit sum of `F ∘ w` on `CPF(A_n)`, `n` odd, for one of the two reflections -/
theorem orbSum_cpfE (hod : Odd n) : ∃ F : Refl, ∀ w : Equiv.Perm (Fin (n + 1)),
    orbSum (cpf cs χ) (Tmap χ F w) =
      sz ((cycs w).filter (fun C => Odd C.card)).card *
        Φ 1 (n + 1) (∑ C ∈ (cycs w).filter (fun C => Odd C.card), C.card) ((cycs w).filter (fun C => Even C.card)).card := by
  obtain ⟨F, hF⟩ := LaE_map χ hn hcs
  refine ⟨F, fun w => ?_⟩
  obtain ⟨h, hh'⟩ := hod
  have hh : 2 * (h + 2) = n + 3 := by omega
  rw [orbSum_transport (C' := CL) (Y' := YP (Fin (n + 1)) 1 (n + 3)) (X := verts (cpf cs χ)) (X' := LP (Fin (n + 1)) 1 (n + 3))
    (LaE χ) (LaE_inj χ hn hcs) (LaE_image χ hn hcs) (faceE_iff χ hn hcs) (fun f => mem_YP) (Tmap χ F w) (gP w (n + 3)) (hF w)]
  have hp := polygon_even (h := h + 2) (σ := w) odd_one (by rw [Fintype.card_fin]; exact ⟨h + 1, by omega⟩)
    (by rw [Fintype.card_fin]; omega)
  rw [hh, Fintype.card_fin] at hp
  convert hp using 2

end

/-! ### the theorem on `N_F(w)` -/

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **N_F(w) in type `A_n`, `n` odd (an even number of letters).**  `N_F(w) = E_f` if `w` has no even cycle, and
`E_f (b + 1) (n + 2)^(r - 1)` if it has `r ≥ 1` even cycles; `f` = number of odd cycles (fixed points included), `b` = number of
letters in them, `sec x + tan x = ∑ E_n x^n / n!`. Both colourings, `F = S` and `F = S R`. -/
theorem NF_typeA_odd {n : ℕ} (hn : 0 < n) (hod : Odd n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (F : Refl) (w : Equiv.Perm (Fin (n + 1))) :
    SG3N.NF (QA hn cs χ) F w =
      zz (oddNo w) * (if evenNo w = 0 then 1 else ((oddSum w : ℚ) + 1) * ((n : ℚ) + 2) ^ (evenNo w - 1)) := by
  obtain ⟨F₀, hF₀⟩ := orbSum_cpfE χ hn hcs hod
  have hsym : SG3N.NF (QA hn cs χ) F w = SG3N.NF (QA hn cs χ) F₀ w := by
    have h := (P6THMB.unitProof_P6THMB (QA hn cs χ) w).2.2
    cases F <;> cases F₀
    · rfl
    · exact h
    · exact h.symm
    · rfl
  rw [hsym]
  have h0 : 0 ≤ SG3N.NF (QA hn cs χ) F₀ w := SG3N.unitProof_SG3N.2 (QA hn cs χ) F₀ w
  rw [← abs_of_nonneg h0]
  have h1 : SG3N.NF (QA hn cs χ) F₀ w = LTJ.sg (SG3N.rJ (QA hn cs χ) F₀ w - 1) * ((LCTRE.rchi (Kfw cs χ F₀ w) : ℤ) : ℚ) := rfl
  have h2 : Kfw cs χ F₀ w = orbitC (cpf cs χ) (Tmap χ F₀ w) := rfl
  rw [h1, abs_mul, abs_sg, one_mul, h2, rchi_orbit, abs_neg, hF₀ w, abs_mul]
  have hz := (ZZ.zz_pos (oddNo w)).le
  congr 1
  · change |sz (oddNo w)| = _
    unfold sz; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hz]
  · change |Φ 1 (n + 1) (oddSum w) (evenNo w)| = _
    unfold Φ
    split_ifs with hr
    · exact abs_one
    · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      push_cast; ring

/-- **N_F(w) in type `A_n`, every `n ≥ 1`**: the two parities together. -/
theorem NF_typeA {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (F : Refl) (w : Equiv.Perm (Fin (n + 1))) :
    SG3N.NF (QA hn cs χ) F w =
      zz (oddNo w) * (if evenNo w = 0 then 1 else ((oddSum w : ℚ) + 1) * ((n : ℚ) + 2) ^ (evenNo w - 1)) := by
  rcases Nat.even_or_odd n with h | h
  · exact NF_typeA_even hn h cs hcs χ F w
  · exact NF_typeA_odd hn h cs hcs χ F w

end P4TR

namespace P4TR
open Finset
open scoped Classical

section kappa
variable {ι : Type*}

/-- half the number of the labels moved by the mirror map -/
noncomputable def mv (s : ι → ι) (P : Finset ι) : ℕ := (P.filter (fun i => s i ≠ i)).card / 2

/-- the cell weight for an axis that ends in a side midpoint -/
noncomputable def κ0 (s : ι → ι) (P : Finset ι) : ℚ := if P = ∅ then 1 else -((-1) ^ mv s P * sz (fx s P).card)

theorem sz_zero : sz 0 = 1 := by simp [sz, ZZ.zz_zero]

/-- the signed sum over the invariant subsets with an even number of fixed labels is 0 -/
theorem Z_zero (s : ι → ι) (hs : ∀ i, s (s i) = i) {F : Finset ι} (hF : Inv s F) (h0 : F ≠ ∅) (hE : Even (fx s F).card) :
    ∑ P ∈ invsub s F, (if Even (fx s P).card then (-1 : ℚ) ^ mv s P * sz (fx s P).card else 0) = 0 := by
  by_cases hmv : ∃ t ∈ F, s t ≠ t
  · obtain ⟨t, htF, ht⟩ := hmv
    have hst : s t ∈ F := (hF t).mpr htF
    have hne : t ≠ s t := fun h => ht h.symm
    let g : Finset ι → Finset ι := fun P => if t ∈ P then P \ {t, s t} else P ∪ {t, s t}
    have pairI : ∀ x, x ∈ ({t, s t} : Finset ι) ↔ x = t ∨ x = s t := by intro x; simp
    have pairS : ∀ x, s x ∈ ({t, s t} : Finset ι) ↔ x ∈ ({t, s t} : Finset ι) := by
      intro x; rw [pairI, pairI]
      constructor
      · rintro (h | h)
        · right; rw [← h, hs]
        · left; have := congrArg s h; rwa [hs, hs] at this
      · rintro (h | h)
        · right; rw [h]
        · left; rw [h, hs]
    have gI : ∀ P, Inv s P → Inv s (g P) := by
      intro P hP x
      simp only [g]; split_ifs
      · rw [mem_sdiff, mem_sdiff, hP x, pairS x]
      · rw [mem_union, mem_union, hP x, pairS x]
    have gfx : ∀ P, fx s (g P) = fx s P := by
      intro P; ext x
      have hx : s x = x → x ∉ ({t, s t} : Finset ι) := by
        intro h h'; rcases (pairI x).mp h' with e | e
        · rw [e] at h; exact ht h
        · rw [e, hs] at h; exact hne h
      simp only [fx, mem_filter, g]; split_ifs
      · rw [mem_sdiff]; tauto
      · rw [mem_union]; tauto
    have gm : ∀ P, Inv s P → mv s (g P) = mv s P + 1 ∨ mv s P = mv s (g P) + 1 := by
      intro P hP
      have hpf : ∀ x ∈ ({t, s t} : Finset ι), s x ≠ x := by
        intro x hx; rcases (pairI x).mp hx with e | e
        · rw [e]; exact ht
        · rw [e, hs]; exact hne
      have hcp : ({t, s t} : Finset ι).card = 2 := Finset.card_pair hne
      have hdis : ∀ Q : Finset ι, Disjoint Q ({t, s t} : Finset ι) →
          ((Q ∪ {t, s t}).filter (fun i => s i ≠ i)).card = (Q.filter (fun i => s i ≠ i)).card + 2 := by
        intro Q hQ
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hQ),
          Finset.filter_true_of_mem hpf, hcp]
      by_cases h : t ∈ P
      · right
        have hsub : ({t, s t} : Finset ι) ⊆ P := by
          intro x hx; rcases (pairI x).mp hx with e | e
          · rw [e]; exact h
          · rw [e]; exact (hP t).mpr h
        have e := hdis (P \ {t, s t}) Finset.sdiff_disjoint
        rw [Finset.sdiff_union_of_subset hsub] at e
        have eg : g P = P \ {t, s t} := by simp only [g]; rw [if_pos h]
        unfold mv; rw [eg]; omega
      · left
        have hd : Disjoint P ({t, s t} : Finset ι) := by
          rw [Finset.disjoint_left]; intro x hx hx'
          rcases (pairI x).mp hx' with e | e
          · rw [e] at hx; exact h hx
          · rw [e] at hx; exact h ((hP t).mp hx)
        have e := hdis P hd
        have eg : g P = P ∪ {t, s t} := by simp only [g]; rw [if_neg h]
        unfold mv; rw [eg]; omega
    refine Finset.sum_involution (fun P _ => g P) ?_ ?_ ?_ ?_
    · intro P hP
      have hP' := (mem_invsub.mp hP).2
      rw [gfx P]
      split_ifs
      · rcases gm P hP' with e | e
        · rw [e, pow_succ]; ring
        · rw [e, pow_succ]; ring
      · ring
    · intro P hP _ he
      rcases gm P (mem_invsub.mp hP).2 with e | e
      · rw [he] at e; omega
      · rw [he] at e; omega
    · intro P hP
      obtain ⟨h1, h2⟩ := mem_invsub.mp hP
      refine mem_invsub.mpr ⟨?_, gI P h2⟩
      have hp : ({t, s t} : Finset ι) ⊆ F := by
        intro x hx; rcases (pairI x).mp hx with e | e
        · rw [e]; exact htF
        · rw [e]; exact hst
      simp only [g]; split_ifs
      · exact Finset.sdiff_subset.trans h1
      · exact Finset.union_subset h1 hp
    · intro P hP
      have h2 := (mem_invsub.mp hP).2
      by_cases h : t ∈ P
      · have e1 : g P = P \ {t, s t} := by simp only [g]; rw [if_pos h]
        have e2 : t ∉ P \ {t, s t} := by simp
        have hsub : ({t, s t} : Finset ι) ⊆ P := by
          intro x hx; rcases (pairI x).mp hx with e | e
          · rw [e]; exact h
          · rw [e]; exact (h2 t).mpr h
        simp only [e1]; simp only [g]; rw [if_neg e2]; exact Finset.sdiff_union_of_subset hsub
      · have e1 : g P = P ∪ {t, s t} := by simp only [g]; rw [if_neg h]
        have e2 : t ∈ P ∪ {t, s t} := by simp
        have hd : Disjoint P ({t, s t} : Finset ι) := by
          rw [Finset.disjoint_left]; intro x hx hx'
          rcases (pairI x).mp hx' with e | e
          · rw [e] at hx; exact h hx
          · rw [e] at hx; exact h ((h2 t).mp hx)
        simp only [e1]; simp only [g]; rw [if_pos e2]; exact Finset.union_sdiff_cancel_right hd
  · push Not at hmv
    have h1 : ∀ P ⊆ F, fx s P = P := fun P hP => by
      unfold fx; exact Finset.filter_true_of_mem fun i hi => hmv i (hP hi)
    have h2 : invsub s F = F.powerset := by
      ext P; rw [mem_invsub, mem_powerset, and_iff_left_iff_imp]
      intro hP x
      constructor
      · intro hx; have := hmv _ (hP hx); rw [hs] at this; rwa [← this] at hx
      · intro hx; rwa [hmv x (hP hx)]
    have h3 : ∀ P ∈ F.powerset, (if Even (fx s P).card then (-1 : ℚ) ^ mv s P * sz (fx s P).card else 0) =
        (if Even P.card then sz P.card else 0) := by
      intro P hP
      have hP := mem_powerset.mp hP
      have hm : mv s P = 0 := by
        unfold mv; rw [Finset.filter_false_of_mem (fun i hi => by rw [hmv i (hP hi)]; simp)]; simp
      rw [h1 P hP, hm, pow_zero, one_mul]
    rw [h2, Finset.sum_congr rfl h3, Finset.sum_powerset_apply_card (fun k => if Even k then sz k else 0)]
    rw [h1 F subset_rfl] at hE
    refine Eq.trans ?_ (ZZ.even_sum' hE (fun h => h0 (Finset.card_eq_zero.mp h)))
    exact Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]

theorem Sk0 (m : ℕ) (hmo : Odd m) (w : ι → ℕ) (s : ι → ι) (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i)
    (ho : ∀ i, s i = i → Odd (w i)) {F : Finset ι} (hF : Inv s F) (h0 : F ≠ ∅) (hE : Even (m * wt w F + 0)) :
    Sk m w s 0 (κ0 s) F = 2 := by
  have par : ∀ P, Inv s P → (Even (m * wt w P + 0) ↔ Even (fx s P).card) := by
    intro P hP
    rw [add_zero, Nat.even_mul, ← wt_parity w s hs hws ho hP]
    have := Nat.not_even_iff_odd.mpr hmo; tauto
  have hz := Z_zero s hs hF h0 ((par F hF).mp hE)
  have he : ∅ ∈ invsub s F := mem_invsub.mpr ⟨Finset.empty_subset _, inv_empty s⟩
  have t1 : (if Even (fx s (∅ : Finset ι)).card then (-1 : ℚ) ^ mv s ∅ * sz (fx s (∅ : Finset ι)).card else 0) = 1 := by
    simp [fx, mv, sz_zero]
  have t2 : (if Even (m * wt w (∅ : Finset ι) + 0) then κ0 s ∅ else 0) = 1 := by
    simp [wt_empty, κ0]
  unfold Sk
  rw [← Finset.add_sum_erase _ _ he, t1] at hz
  rw [← Finset.add_sum_erase _ _ he, t2]
  have h3 : ∑ P ∈ (invsub s F).erase ∅, (if Even (m * wt w P + 0) then κ0 s P else 0) =
      -∑ P ∈ (invsub s F).erase ∅, (if Even (fx s P).card then (-1 : ℚ) ^ mv s P * sz (fx s P).card else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hne, hP⟩ := mem_erase.mp hP
    by_cases hc : Even (fx s P).card
    · rw [if_pos ((par P (mem_invsub.mp hP).2).mpr hc), if_pos hc]; unfold κ0; rw [if_neg hne]
    · rw [if_neg (fun h => hc ((par P (mem_invsub.mp hP).2).mp h)), if_neg hc, neg_zero]
  rw [h3]; linarith

theorem card_moved (s : ι → ι) (P : Finset ι) : (fx s P).card + (P.filter (fun i => s i ≠ i)).card = P.card :=
  Finset.card_filter_add_card_filter_not _

/-- even size, both ends of the axis are side midpoints -/
theorem eval_MM (m : ℕ) (hm : 0 < m) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (s : ι → ι) (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i)
    {S T : Finset ι} (hS : Inv s S) (hne : S ≠ ∅) (hT : Trans s S T) :
    Kf m w s 0 (κ0 s) S = -(sz (fx s S).card * Φ m (wt w S) (wt w (fx s S)) T.card) := by
  have hTr := wt_rest w hs hws hS (hT.lab hs)
  have hTc := wt_rest (fun _ => 1) hs (fun _ => rfl) hS (hT.lab hs)
  rw [hT.rest_eq hs] at hTr hTc
  rw [wt_one, wt_one, wt_one] at hTc
  set X : ℚ := (m * wt w S : ℚ) / 2 with hXd
  have hX : X ≠ 0 := by
    have := wt_pos w hw (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [hXd]; positivity
  let g : ℕ → ℕ → ℚ := fun n W => -(sz (fx s S).card * (-1) ^ T.card) * ((-1) ^ n * q m (X - (m * W : ℕ)) n W)
  have h1 : ∀ J ∈ lab0 s S, κ0 s (rest s S J) * p m w (hq m w 0 (rest s S J)) J = g J.card (wt w J) := by
    intro J hJ
    have hJw := wt_rest w hs hws hS hJ
    have hJc := wt_rest (fun _ => 1) hs (fun _ => rfl) hS hJ
    rw [wt_one, wt_one, wt_one] at hJc
    have e1 : hq m w 0 (rest s S J) = X - (m * wt w J : ℕ) := by
      unfold hq; rw [hXd, ← hJw]; push_cast; ring
    by_cases hF : rest s S J = ∅
    · have hJne : J ≠ ∅ := by rintro rfl; exact hne (by rwa [rest_empty] at hF)
      have e0 : hq m w 0 (rest s S J) = 0 := by rw [hF]; simp [hq, wt_empty]
      have e2 : p m w (hq m w 0 (rest s S J)) J = 0 := by rw [e0]; exact p_zero m w hJne
      simp only [g]
      rw [← p_eq_q, ← e1, e2]; ring
    · have hm1 := card_moved s (rest s S J)
      rw [fx_rest hs hJ] at hm1
      have hmv : mv s (rest s S J) + J.card = T.card := by unfold mv; omega
      have hsg : (-1 : ℚ) ^ mv s (rest s S J) = (-1) ^ T.card * (-1) ^ J.card := by
        rw [← hmv, pow_add, mul_assoc, ← mul_pow]; simp
      unfold κ0
      rw [if_neg hF, fx_rest hs hJ, hsg, e1, p_eq_q]
      simp only [g]; ring
  unfold Kf
  rw [Finset.sum_congr rfl h1, count w hs hws hS hT g]
  have h2 : ∀ B ∈ T.powerset, (2 : ℚ) ^ B.card * g B.card (wt w B) =
      -(sz (fx s S).card * (-1) ^ T.card) * (2 ^ B.card * ((-1) ^ B.card * q m (X - (m * wt w B : ℕ)) B.card (wt w B))) := by
    intro B _; simp only [g]; ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, pair_sum m w T (-1) X hX trivial]
  unfold Φ
  split_ifs with h0
  · rw [h0]; ring
  · have e1 : 1 - 2 * (-1) * X = (m * wt w S + 1 : ℚ) := by rw [hXd]; ring
    have e2 : (wt w S : ℚ) = wt w (fx s S) + 2 * wt w T := by rw [← hTr]; push_cast; ring
    have e3 : (m * wt w S + 1 : ℚ) + 2 * (-1) * m * wt w T = m * wt w (fx s S) + 1 := by rw [e2]; ring
    rw [e1, e3]; ring

/-- **The clique sum of the axis structure, even size, axis through two side midpoints.** -/
theorem Tot_mid [Countable ι] (m : ℕ) (hmo : Odd m) (w : ι → ℕ) (s : ι → ι) (hw : ∀ i, 0 < w i)
    (hs : ∀ i, s (s i) = i) (hws : ∀ i, w (s i) = w i) (ho : ∀ i, s i = i → Odd (w i)) {S : Finset ι}
    (hS : Inv s S) (hne : S ≠ ∅) (hE : Even (wt w S)) {l : ℕ} (hl : 2 * l = m * wt w S) :
    Tot m w s 0 l S = -(sz (fx s S).card * Φ m (wt w S) (wt w (fx s S)) ((S.card - (fx s S).card) / 2)) := by
  obtain ⟨T, hT⟩ := exists_trans s hs hS
  have hTc := wt_rest (fun _ => 1) hs (fun _ => rfl) hS (hT.lab hs)
  rw [hT.rest_eq hs, wt_one, wt_one, wt_one] at hTc
  have hTc' : (S.card - (fx s S).card) / 2 = T.card := by omega
  have hl' : l = hf m w 0 S := by unfold hf; omega
  rw [hTc', hl', Tot_closed m w s hmo.pos hw hs hws 0 (by omega) (κ0 s) (fun _ => by simp [κ0]) S _ _ S subset_rfl rfl hS hne
    (by rw [add_zero]; exact hE.mul_left m), eval_MM m hmo.pos w hw s hs hws hS hne hT]
  intro F _ hF hF0 hFE
  rw [if_pos rfl]; exact Sk0 m hmo w s hs hws ho hF hF0 hFE

end kappa

variable {α : Type*} [Fintype α]

/-- relabel by `σ` and reflect the polygon with vertices `0, ..., 2h + 1` by `v ↦ 2h + 1 - v` -/
noncomputable def gM (σ : Equiv.Perm α) (h : ℕ) (x : LV α) : LV α := (2 * h + 1 - x.2.1, 2 * h + 1 - x.1, x.2.2.image σ)

noncomputable def ux (σ : Equiv.Perm α) (h : ℕ) (x : SA (Orb σ)) : LV α := (h - x.2.1, h - x.1, pre σ x.2.2)

noncomputable def uy (σ : Equiv.Perm α) (h : ℕ) (x : SA (Orb σ)) : LV α :=
  (h + 1 + x.1, h + 1 + x.2.1, pre σ (x.2.2.image (mir σ)))

noncomputable def uq (σ : Equiv.Perm α) (h : ℕ) (q : ℕ × Finset (Orb σ)) : LV α := (h - q.1, h + 1 + q.1, pre σ q.2)

/-- the atom of `(σ, reflection)` that belongs to an atom of the half polygon -/
noncomputable def eM (σ : Equiv.Perm α) (h : ℕ) : AT (Orb σ) → Finset (LV α)
  | .inl x => {ux σ h x, uy σ h x}
  | .inr q => {uq σ h q}

section main
variable {m h : ℕ} {σ : Equiv.Perm α}

theorem side_factsM (hm : 0 < m) {x : SA (Orb σ)} (hx : x ∈ V m (osz σ) (mir σ) 0 h univ) :
    ux σ h x ∈ LP α m (2 * h + 2) ∧ uy σ h x ∈ LP α m (2 * h + 2) ∧ gM σ h (ux σ h x) = uy σ h x ∧ gM σ h (uy σ h x) = ux σ h x ∧
      CL (ux σ h x) (uy σ h x) := by
  obtain ⟨a, b, J⟩ := x
  obtain ⟨_, h2, _, h4, h5, h6⟩ := mem_V.mp hx
  simp only at h2 h4 h5 h6
  have hJu : J ≠ univ := by
    rintro rfl
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h5
    exact Finset.disjoint_left.mp h4 hc ((mem_im (mir_mir σ)).mpr (mem_univ _))
  have hJ' : J.image (mir σ) ≠ ∅ := by simpa using h5
  have hJu' : J.image (mir σ) ≠ univ := by
    intro he; apply hJu; rw [← im_im σ J, he]; ext c; simp [mem_im (mir_mir σ)]
  have hw := wt_image (osz σ) (mir_mir σ) (osz_mir σ) J
  have hu : ∀ {K : Finset (Orb σ)}, K ≠ univ → pre σ K ≠ univ := by
    intro K hK he; rw [← pre_univ σ] at he; exact hK (pre_inj.mp he)
  refine ⟨mem_LP.mpr ⟨?_, ?_, fun he => h5 (pre_eq_empty.mp he), hu hJu⟩,
    mem_LP.mpr ⟨?_, ?_, fun he => hJ' (pre_eq_empty.mp he), hu hJu'⟩, ?_, ?_, ?_⟩
  · simp only [ux]; omega
  · simp only [ux, card_pre]; omega
  · simp only [uy]; omega
  · simp only [uy, card_pre, hw]; omega
  · simp only [gM, ux, uy, pre_image, Prod.mk.injEq, and_true]; omega
  · simp only [gM, ux, uy, pre_image, im_im, Prod.mk.injEq, and_true]; omega
  · exact Or.inl ⟨by simp only [ux, uy]; omega, pre_disjoint.mpr h4⟩

theorem perp_factsM (hm : 0 < m) (hh : 2 * h = m * Fintype.card α) {P : Finset (Orb σ)}
    (hP : P ∈ perps m (osz σ) (mir σ) 0 univ) :
    uq σ h (hf m (osz σ) 0 P, P) ∈ LP α m (2 * h + 2) ∧ gM σ h (uq σ h (hf m (osz σ) 0 P, P)) = uq σ h (hf m (osz σ) 0 P, P) ∧
      2 * hf m (osz σ) 0 P = m * wt (osz σ) P + 0 ∧ hf m (osz σ) 0 P ≤ h := by
  obtain ⟨_, h2, h3, h4, h5⟩ := mem_perps.mp hP
  have h6 : 2 * hf m (osz σ) 0 P = m * wt (osz σ) P + 0 := by unfold hf; exact Nat.two_mul_div_two_of_even h5
  have h7 : hf m (osz σ) 0 P ≤ h := by
    have := Finset.card_le_univ (pre σ P)
    rw [card_pre] at this
    have := Nat.mul_le_mul_left m this
    omega
  have h8 : P.image (mir σ) = P := by ext c; rw [mem_im (mir_mir σ), h2 c]
  refine ⟨mem_LP.mpr ⟨?_, ?_, fun he => h3 (pre_eq_empty.mp he), fun he => h4 ?_⟩, ?_, h6, h7⟩
  · simp only [uq]; omega
  · simp only [uq, card_pre]; omega
  · simp only [uq] at he; rw [← pre_univ σ] at he; exact pre_inj.mp he
  · simp only [gM, uq, pre_image, h8, Prod.mk.injEq, and_true]; omega

theorem eM_atoms (hm : 0 < m) (hh : 2 * h = m * Fintype.card α) :
    (At m (osz σ) (mir σ) 0 h univ).image (eM σ h) = atomsG (YP α m (2 * h + 2)) (gM σ h) := by
  ext t
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁
      obtain ⟨h1, h2, h3, h4, h5⟩ := side_factsM hm hx
      refine mem_atomsG.mpr ⟨mem_YP.mpr ⟨?_, ?_⟩, ⟨ux σ h x, by simp [eM]⟩, ?_, ?_⟩
      · intro y hy; simp only [eM, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · intro y hy z hz hyz; simp only [eM, mem_insert, mem_singleton] at hy hz
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
        · exact absurd rfl hyz
        · exact h5
        · exact CL_symm _ _ h5
        · exact absurd rfl hyz
      · simp only [eM, Finset.image_insert, Finset.image_singleton, h3, h4]; exact Finset.pair_comm _ _
      · intro t _ ht ⟨y, hy⟩ hinv
        have key : ∀ y ∈ t, gM σ h y ∈ t := fun y hy => by rw [← hinv]; exact mem_image_of_mem _ hy
        have hy' := ht hy
        simp only [eM, mem_insert, mem_singleton] at hy'
        have hk := key y hy
        refine Finset.Subset.antisymm ht ?_
        intro z hz; simp only [eM, mem_insert, mem_singleton] at hz
        rcases hy' with rfl | rfl <;> rcases hz with rfl | rfl
        · exact hy
        · rwa [h3] at hk
        · rwa [h4] at hk
        · exact hy
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx
      obtain ⟨h1, h2, _, _⟩ := perp_factsM hm hh hP
      refine mem_atomsG.mpr ⟨mem_YP.mpr ⟨?_, ?_⟩, ⟨_, by simp only [eM]; exact mem_singleton_self _⟩, ?_, ?_⟩
      · simpa [eM] using h1
      · intro y hy z hz hyz; simp only [eM, mem_singleton] at hy hz
        exact absurd (hy.trans hz.symm) hyz
      · simp only [eM, Finset.image_singleton, h2]
      · intro t _ ht hne _
        simp only [eM] at ht ⊢
        exact (Finset.subset_singleton_iff.mp ht).resolve_left hne.ne_empty
  · intro ht
    obtain ⟨hY, ⟨x, hx⟩, hinv, hmin⟩ := mem_atomsG.mp ht
    obtain ⟨hL, hC⟩ := mem_YP.mp hY
    have key : ∀ y ∈ t, gM σ h y ∈ t := fun y hy => by rw [← hinv]; exact mem_image_of_mem _ hy
    have hgx := key x hx
    have hggx := key _ hgx
    obtain ⟨a1, a2, a3, a4⟩ := mem_LP.mp (hL hx)
    have hcard : ∀ {A B : Finset α}, A ⊂ B → A.card < B.card := Finset.card_lt_card
    obtain ⟨i, j, A⟩ := x
    simp only at a1 a2 a3 a4
    have hA2 : (A.image σ).image σ = A := by
      by_contra hne
      have hc := hC _ hggx _ hx (by
        intro he; apply hne
        exact congrArg (fun z : LV α => z.2.2) he)
      have e1 : ((A.image σ).image σ).card = A.card := by
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_image_of_injective _ σ.injective]
      rcases hc with ⟨c1, _⟩ | ⟨c1, _⟩ | ⟨_, _, c3⟩ | ⟨_, _, c3⟩
      · simp only [gM] at c1; omega
      · simp only [gM] at c1; omega
      · have := hcard c3; simp only [gM] at this; omega
      · have := hcard c3; simp only [gM] at this; omega
    obtain ⟨J, rfl⟩ := exists_pre hA2
    have hgg : gM σ h (gM σ h (i, j, pre σ J)) = (i, j, pre σ J) := by
      simp only [gM, hA2, Prod.mk.injEq, and_true]; omega
    have hpair : t = {(i, j, pre σ J), gM σ h (i, j, pre σ J)} := by
      symm
      have hsub : ({(i, j, pre σ J), gM σ h (i, j, pre σ J)} : Finset (LV α)) ⊆ t := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · rw [mem_singleton.mp hz]; exact hgx
      refine hmin _ (mem_YP.mpr ⟨hsub.trans hL, fun y hy z hz => hC y (hsub hy) z (hsub hz)⟩) hsub ⟨_, mem_insert_self _ _⟩ ?_
      rw [Finset.image_insert, Finset.image_singleton, hgg]; exact Finset.pair_comm _ _
    have hJ0 : J ≠ ∅ := fun he => a3 (by rw [he, pre_empty])
    have hJu : J ≠ univ := fun he => a4 (by rw [he, pre_univ])
    have hc := card_pre σ J
    rw [hc] at a2
    by_cases hfix : gM σ h (i, j, pre σ J) = (i, j, pre σ J)
    · simp only [gM, Prod.mk.injEq, pre_image, pre_inj] at hfix
      obtain ⟨b1, b2, b3⟩ := hfix
      have hInv : Inv (mir σ) J := by
        intro c; rw [← mem_im (mir_mir σ), b3]
      have hE : Even (m * wt (osz σ) J + 0) := ⟨h - i, by omega⟩
      have hhf : hf m (osz σ) 0 J = h - i := by unfold hf; omega
      refine ⟨Sum.inr (hf m (osz σ) 0 J, J), mem_union_right _ (mem_image_of_mem _
        (mem_perps.mpr ⟨Finset.subset_univ _, hInv, hJ0, hJu, hE⟩)), ?_⟩
      rw [hpair]
      have e1 : gM σ h (i, j, pre σ J) = (i, j, pre σ J) := by
        simp only [gM, Prod.mk.injEq, pre_image, pre_inj]; exact ⟨b1, b2, b3⟩
      rw [e1, Finset.pair_eq_singleton]
      simp only [eM, uq, hhf, Finset.singleton_inj, Prod.mk.injEq, and_true]; omega
    · have hcl := hC _ hx _ hgx (Ne.symm hfix)
      have e2 := wt_image (osz σ) (mir_mir σ) (osz_mir σ) J
      have hnn : ∀ {A B : Finset (Orb σ)}, wt (osz σ) A = wt (osz σ) B → ¬ A ⊂ B := by
        intro A B he hlt; have := wt_lt (osz σ) (osz_pos σ) hlt; omega
      simp only [CL, gM, pre_image, pre_disjoint, pre_ssubset] at hcl
      have hcl' : (j ≤ h ∨ h + 1 ≤ i) ∧ Disjoint J (J.image (mir σ)) := by
        rcases hcl with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨_, _, c3⟩ | ⟨_, _, c3⟩
        · exact ⟨Or.inl (by omega), c2⟩
        · exact ⟨Or.inr (by omega), c2⟩
        · exact absurd c3 (hnn e2)
        · exact absurd c3 (hnn e2.symm)
      obtain ⟨hs, hdis⟩ := hcl'
      rcases hs with hs | hs
      · refine ⟨Sum.inl (h - j, h - i, J), mem_union_left _ (mem_image_of_mem _
          (mem_V.mpr ⟨Nat.zero_le _, by simp only; omega, Finset.subset_univ _, hdis, hJ0, by simp only; omega⟩)), ?_⟩
        rw [hpair]
        simp only [eM, ux, uy, gM, pre_image]
        congr 1
        · simp only [Prod.mk.injEq, and_true]; omega
        · simp only [Finset.singleton_inj, Prod.mk.injEq, and_true]; omega
      · refine ⟨Sum.inl (i - (h + 1), j - (h + 1), J.image (mir σ)), mem_union_left _ (mem_image_of_mem _
          (mem_V.mpr ⟨Nat.zero_le _, by simp only; omega, Finset.subset_univ _, ?_, ?_, ?_⟩)), ?_⟩
        · simp only; rw [im_im]; exact hdis.symm
        · simpa using hJ0
        · simp only; rw [e2]; omega
        · rw [hpair, Finset.pair_comm]
          simp only [eM, ux, uy, gM, pre_image, im_im]
          congr 1
          · simp only [Prod.mk.injEq, and_true]; omega
          · simp only [Finset.singleton_inj, Prod.mk.injEq, and_true]; omega

/-- compatibility of a side pair and a perpendicular diagonal -/
theorem side_perpM
    (hS : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, x.2.1 ≤ h ∧ x.1 < x.2.1 ∧ Disjoint x.2.2 (x.2.2.image (mir σ)) ∧ x.2.2 ≠ ∅ ∧
      x.2.1 = x.1 + m * wt (osz σ) x.2.2 + 1)
    (hQ : ∀ P ∈ perps m (osz σ) (mir σ) 0 univ, 2 * hf m (osz σ) 0 P = m * wt (osz σ) P + 0 ∧ hf m (osz σ) 0 P ≤ h ∧
      Inv (mir σ) P)
    (hq1 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ P ∈ perps m (osz σ) (mir σ) 0 univ,
      ux σ h x ≠ uq σ h (hf m (osz σ) 0 P, P) ∧ uy σ h x ≠ uq σ h (hf m (osz σ) 0 P, P))
    {x : SA (Orb σ)} {P : Finset (Orb σ)}
    (h1 : Clq CL (eM σ h (Sum.inl x))) (h2 : Clq CL (eM σ h (Sum.inr (hf m (osz σ) 0 P, P))))
    (hx : x ∈ V m (osz σ) (mir σ) 0 h univ) (hP : P ∈ perps m (osz σ) (mir σ) 0 univ) :
    ((x.2.1 ≤ hf m (osz σ) 0 P ∧ x.2.2 ⊆ P) ∨ (hf m (osz σ) 0 P ≤ x.1 ∧ Disjoint x.2.2 P)) ↔
      Clq CL (eM σ h (Sum.inl x) ∪ eM σ h (Sum.inr (hf m (osz σ) 0 P, P))) := by
  rw [clq_union CL_symm h1 h2]
  · obtain ⟨a, b, J⟩ := x
    obtain ⟨g1, g1', g2, g3, g4⟩ := hS _ hx; obtain ⟨k1, k2, k3⟩ := hQ P hP
    simp only at g1 g1' g2 g3 g4
    have hPi : P.image (mir σ) = P := by ext c; rw [mem_im (mir_mir σ), k3 c]
    have d1 : ∀ {A B : Finset (Orb σ)}, Disjoint (A.image (mir σ)) (B.image (mir σ)) ↔ Disjoint A B := by
      intro A B; exact Finset.disjoint_image (fun u v huv => by rw [← mir_mir σ u, huv, mir_mir])
    have d2 : Disjoint (J.image (mir σ)) P ↔ Disjoint J P := by
      conv_lhs => rw [← hPi]
      exact d1
    have hstr : J ⊆ P → J ⊂ P ∧ J.image (mir σ) ⊂ P := by
      intro hJ
      have hJ' : J.image (mir σ) ⊆ P := by rw [← hPi]; exact Finset.image_subset_image hJ
      obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr g3
      have hc' : mir σ c ∈ J.image (mir σ) := mem_image_of_mem _ hc
      refine ⟨⟨hJ, fun hh => ?_⟩, ⟨hJ', fun hh => ?_⟩⟩
      · exact Finset.disjoint_left.mp g2 (hh (hJ' hc')) hc'
      · exact Finset.disjoint_left.mp g2 hc (hh (hJ hc))
    simp only [eM, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, CL, ux, uy, uq, pre_disjoint, pre_ssubset, d2]
    constructor
    · rintro (⟨c1, c2⟩ | ⟨c1, c2⟩)
      · obtain ⟨c3, c4⟩ := hstr c2
        exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩)), Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c4⟩))⟩
      · exact ⟨Or.inl ⟨by omega, c2⟩, Or.inr (Or.inl ⟨by omega, c2⟩)⟩
    · rintro ⟨⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩, _⟩
      · exact Or.inr ⟨by omega, c2⟩
      · omega
      · omega
      · exact Or.inl ⟨by omega, c3.subset⟩
  · intro u hu v hv
    simp only [eM, mem_insert, mem_singleton] at hu hv
    rw [hv]
    rcases hu with rfl | rfl
    · exact (hq1 x hx P hP).1
    · exact (hq1 x hx P hP).2

/-- **The orbit complex of `(σ, reflection)` on the labelled dissections, axis through two side midpoints.** -/
theorem orbSumM_eq_Tot (hm : 0 < m) (hh : 2 * h = m * Fintype.card α) :
    orbSum (YP α m (2 * h + 2)) (gM σ h) = Tot m (osz σ) (mir σ) 0 h univ := by
  rw [orbSum_flag (C := CL) (X := LP α m (2 * h + 2)) (fun f => mem_YP), ← eM_atoms hm hh]
  have hsV : ∀ x ∈ At m (osz σ) (mir σ) 0 h univ, eM σ h x ∈ YP α m (2 * h + 2) := by
    intro x hx
    have := mem_image_of_mem (eM σ h) hx
    rw [eM_atoms hm hh] at this; exact (mem_atomsG.mp this).1
  -- facts on one atom
  have hS : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, x.2.1 ≤ h ∧ x.1 < x.2.1 ∧ Disjoint x.2.2 (x.2.2.image (mir σ)) ∧ x.2.2 ≠ ∅ ∧
      x.2.1 = x.1 + m * wt (osz σ) x.2.2 + 1 := by
    intro x hx; obtain ⟨_, h2, _, h4, h5, h6⟩ := mem_V.mp hx
    exact ⟨by omega, by omega, h4, h5, h6⟩
  have inj1 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ y ∈ V m (osz σ) (mir σ) 0 h univ, ux σ h x = ux σ h y → x = y := by
    intro x hx y hy hxy
    have h1 := hS x hx; have h2 := hS y hy
    simp only [ux, Prod.mk.injEq, pre_inj] at hxy
    obtain ⟨c1, c2, c3⟩ := hxy
    exact Prod.ext (by omega) (Prod.ext (by omega) c3)
  have inj2 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ y ∈ V m (osz σ) (mir σ) 0 h univ, uy σ h x = uy σ h y → x = y := by
    intro x hx y hy hxy
    have h1 := hS x hx; have h2 := hS y hy
    simp only [uy, Prod.mk.injEq, pre_inj] at hxy
    obtain ⟨c1, c2, c3⟩ := hxy
    refine Prod.ext (by omega) (Prod.ext (by omega) ?_)
    rw [← im_im σ x.2.2, c3, im_im]
  have hne : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ y ∈ V m (osz σ) (mir σ) 0 h univ, ux σ h x ≠ uy σ h y := by
    intro x hx y hy hxy
    have h1 := hS x hx; have h2 := hS y hy
    simp only [ux, uy, Prod.mk.injEq] at hxy; omega
  have hQ : ∀ P ∈ perps m (osz σ) (mir σ) 0 univ, 2 * hf m (osz σ) 0 P = m * wt (osz σ) P + 0 ∧ hf m (osz σ) 0 P ≤ h ∧
      Inv (mir σ) P := fun P hP => ⟨(perp_factsM hm hh hP).2.2.1, (perp_factsM hm hh hP).2.2.2, (mem_perps.mp hP).2.1⟩
  have hq1 : ∀ x ∈ V m (osz σ) (mir σ) 0 h univ, ∀ P ∈ perps m (osz σ) (mir σ) 0 univ,
      ux σ h x ≠ uq σ h (hf m (osz σ) 0 P, P) ∧ uy σ h x ≠ uq σ h (hf m (osz σ) 0 P, P) := by
    intro x hx P hP
    have h1 := hS x hx; have h2 := hQ P hP
    constructor <;> intro hxy <;> simp only [ux, uy, uq, Prod.mk.injEq] at hxy <;> omega
  apply cl_image
  · intro x hx y hy hxy
    rcases mem_union.mp (Finset.mem_coe.mp hx) with hx | hx <;> rcases mem_union.mp (Finset.mem_coe.mp hy) with hy | hy
    · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁; obtain ⟨y, hy₁, rfl⟩ := mem_image.mp hy; have hy := hy₁
      have : ux σ h x ∈ eM σ h (Sum.inl y) := by rw [← hxy]; simp [eM]
      simp only [eM, mem_insert, mem_singleton] at this
      rcases this with e | e
      · rw [inj1 x hx y hy e]
      · exact absurd e (hne x hx y hy)
    · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁; obtain ⟨P, hP, rfl⟩ := mem_image.mp hy
      have : ux σ h x ∈ eM σ h (Sum.inr (hf m (osz σ) 0 P, P)) := by rw [← hxy]; simp [eM]
      simp only [eM, mem_singleton] at this
      exact absurd this (hq1 x hx P hP).1
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hy; have hx := hx₁
      have : ux σ h x ∈ eM σ h (Sum.inr (hf m (osz σ) 0 P, P)) := by rw [hxy]; simp [eM]
      simp only [eM, mem_singleton] at this
      exact absurd this (hq1 x hx P hP).1
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨Q, hQ', rfl⟩ := mem_image.mp hy
      simp only [eM, Finset.singleton_inj, uq, Prod.mk.injEq, pre_inj] at hxy
      rw [hxy.2.2]
  · intro x hx y hy hxy
    have hxY := mem_YP.mp (hsV x hx)
    have hyY := mem_YP.mp (hsV y hy)
    have hU : (eM σ h x ∪ eM σ h y ∈ YP α m (2 * h + 2)) ↔ Clq CL (eM σ h x ∪ eM σ h y) := by
      rw [mem_YP, and_iff_right (Finset.union_subset hxY.1 hyY.1)]
    rw [hU]
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁; obtain ⟨y, hy₁, rfl⟩ := mem_image.mp hy; have hy := hy₁
      have hxy' : x ≠ y := fun he => hxy (by rw [he])
      rw [clq_union CL_symm hxY.2 hyY.2]
      · obtain ⟨a, b, J⟩ := x; obtain ⟨a', b', K⟩ := y
        obtain ⟨h1, h1', h2, h3, h4⟩ := hS _ hx; obtain ⟨k1, k1', k2, k3, k4⟩ := hS _ hy
        simp only at h1 h1' h2 h3 h4 k1 k1' k2 k3 k4
        have d1 : ∀ {A B : Finset (Orb σ)}, Disjoint (A.image (mir σ)) (B.image (mir σ)) ↔ Disjoint A B := by
          intro A B; exact Finset.disjoint_image (fun u v huv => by rw [← mir_mir σ u, huv, mir_mir])
        have d2 : Disjoint (J.image (mir σ)) K ↔ Disjoint J (K.image (mir σ)) := by
          rw [← d1, im_im]
        have d3 : ∀ {A B : Finset (Orb σ)}, A.image (mir σ) ⊂ B.image (mir σ) ↔ A ⊂ B := by
          intro A B
          have : ∀ {A B : Finset (Orb σ)}, A ⊂ B → A.image (mir σ) ⊂ B.image (mir σ) := by
            intro A B hAB
            exact Finset.image_ssubset_image (fun u v huv => by rw [← mir_mir σ u, huv, mir_mir]) |>.mpr hAB
          exact ⟨fun hh => by have := this hh; rwa [im_im, im_im] at this, this⟩
        simp only [eM, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, CL, ux, uy, pre_disjoint, pre_ssubset, d1, d2, d3,
          Ca, Cs, dj]
        constructor
        · rintro (⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩)
          · exact ⟨⟨Or.inr (Or.inl ⟨by omega, c2⟩), Or.inl ⟨by omega, c3⟩⟩, Or.inr (Or.inl ⟨by omega, c3⟩), Or.inl ⟨by omega, c2⟩⟩
          · exact ⟨⟨Or.inl ⟨by omega, c2⟩, Or.inl ⟨by omega, c3⟩⟩, Or.inr (Or.inl ⟨by omega, c3⟩), Or.inr (Or.inl ⟨by omega, c2⟩)⟩
          · have c4 : Disjoint J (K.image (mir σ)) := h2.mono_right (Finset.image_subset_image c3.subset)
            exact ⟨⟨Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c3⟩)), Or.inl ⟨by omega, c4⟩⟩, Or.inr (Or.inl ⟨by omega, c4⟩),
              Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c3⟩))⟩
          · have c4 : Disjoint J (K.image (mir σ)) := k2.mono_left c3.subset
            exact ⟨⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩)), Or.inl ⟨by omega, c4⟩⟩, Or.inr (Or.inl ⟨by omega, c4⟩),
              Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩))⟩
        · rintro ⟨⟨c, e⟩, _, _⟩
          have e' : Disjoint J (K.image (mir σ)) := by
            rcases e with ⟨_, e⟩ | ⟨_, e⟩ | ⟨e, _, _⟩ | ⟨_, e, _⟩
            · exact e
            · exact e
            · omega
            · omega
          rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · exact Or.inr (Or.inl ⟨by omega, c2, e'⟩)
          · exact Or.inl ⟨by omega, c2, e'⟩
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c3⟩))
      · intro u hu v hv
        simp only [eM, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact fun e => hxy' (inj1 x hx y hy e)
        · exact hne x hx y hy
        · exact fun e => hne y hy x hx e.symm
        · exact fun e => hxy' (inj2 x hx y hy e)
    · obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx; have hx := hx₁; obtain ⟨P, hP, rfl⟩ := mem_image.mp hy
      exact side_perpM hS hQ hq1 hxY.2 hyY.2 hx hP
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hy; have hx := hx₁
      rw [Finset.union_comm]
      have := side_perpM hS hQ hq1 hyY.2 hxY.2 hx hP
      exact this
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp hx; obtain ⟨Q, hQ', rfl⟩ := mem_image.mp hy
      have hPQ : P ≠ Q := fun he => hxy (by rw [he])
      obtain ⟨h1, h2, h3⟩ := hQ P hP; obtain ⟨k1, k2, k3⟩ := hQ Q hQ'
      rw [clq_union CL_symm hxY.2 hyY.2]
      · simp only [eM, mem_singleton, forall_eq, CL, uq, pre_disjoint, pre_ssubset, Ca]
        constructor
        · rintro (⟨c1, c2⟩ | ⟨c1, c2⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c2⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c2⟩))
        · rintro (⟨c1, _⟩ | ⟨c1, _⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩)
          · omega
          · omega
          · have := Nat.mul_lt_mul_of_pos_left (wt_lt (osz σ) (osz_pos σ) c3) hm
            exact Or.inr ⟨by omega, c3⟩
          · have := Nat.mul_lt_mul_of_pos_left (wt_lt (osz σ) (osz_pos σ) c3) hm
            exact Or.inl ⟨by omega, c3⟩
      · intro u hu v hv e
        simp only [eM, mem_singleton] at hu hv
        rw [hu, hv] at e
        simp only [uq, Prod.mk.injEq, pre_inj] at e
        exact hPQ e.2.2

/-- Source: a step towards the counts of Example 13.6 of the paper on the doubled fan, for a reflection
of the polygon and a permutation of the labels. The paper prints only the case of the hexagon.

Hand proof: The polygon has 2h+2 corners, the reflection is v -> 2h+1-v, and its axis goes through
the middle points of two sides. The set of the labels has N elements, N is even, m is odd and 2h =
mN. An orbit of diagonals without a crossing is either a diagonal that is perpendicular to the axis
or a pair of mirrored diagonals on the two sides of the axis. So a labelled dissection that the pair
(reflection, sigma) keeps is the same as a compatible set of such atoms on one half of the polygon,
where compatible means nested or disjoint. The signed sum over the dissections becomes a sum over
these sets. The library theorem Tot_closed writes it with the signed sums over the invariant sets of
blocks that have an even number of fixed blocks. Their values follow from one fact: the signed sum over
the invariant sets with an even number of fixed blocks is zero. With these values the closed form is the formula. Here the blocks are the orbits of sigma^2 on the labels, and sigma acts on them: an odd
cycle of sigma is one fixed block, and an even cycle is two blocks that sigma exchanges. So the
fixed blocks give the number of the odd cycles and of their letters, and half the number of the
other blocks is the number of the even cycles.

Fidelity: The statement is more general than the example: for m = 1 and N = 4 the polygon is the
hexagon. The value is given with the functions sz and Phi of the library, not with the numbers of
the example. Here h is half of mN, not the Coxeter number. -/
theorem polygon_even_mid (hmo : Odd m) (hN : Even (Fintype.card α)) (hN0 : 0 < Fintype.card α) (hh : 2 * h = m * Fintype.card α) :
    orbSum (YP α m (2 * h + 2)) (gM σ h) =
      -(sz ((cycs σ).filter (fun C => Odd C.card)).card *
        Φ m (Fintype.card α) (∑ C ∈ (cycs σ).filter (fun C => Odd C.card), C.card)
          ((cycs σ).filter (fun C => Even C.card)).card) := by
  have hW : wt (osz σ) (univ : Finset (Orb σ)) = Fintype.card α := by
    rw [← card_pre, pre_univ, Finset.card_univ]
  have hne : (univ : Finset (Orb σ)) ≠ ∅ := by
    intro he; rw [he, wt_empty] at hW; omega
  rw [orbSumM_eq_Tot hmo.pos hh, Tot_mid m hmo (osz σ) (mir σ) (osz_pos σ) (mir_mir σ) (osz_mir σ) (osz_odd σ) (inv_univ σ) hne
    (by rw [hW]; exact hN) (by rw [hW]; exact hh), hW, card_even]
  have h1 := sum_odd σ (fun _ => 1)
  have h2 := sum_odd σ id
  simp only [Finset.sum_const, smul_eq_mul, mul_one, id] at h1 h2
  rw [h1]; congr 3

end main
end P4TR
