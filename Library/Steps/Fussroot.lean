/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Fussfan
public import Library.Steps.Fussfanab
public import Library.Steps.Fussj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FUSSROOT
open Finset

/-- Frames: at each integer time a finite set of vectors, a bilinear form `E` with `E v v = 0` only for `v = 0`, and the half turn `t ↦ t + h`, `d ↦ -d`. -/
structure Frames (V : Type*) [AddCommGroup V] [Module ℝ V] where
  E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  pos : ∀ v, E v v = 0 → v = 0
  h : ℕ
  hpos : 0 < h
  Fr : ℤ → Finset V
  ne : ∀ {t : ℤ} {a : V}, a ∈ Fr t → a ≠ 0
  neg_mem : ∀ {t : ℤ} {a : V}, a ∈ Fr (t + h) ↔ -a ∈ Fr t

namespace Frames

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (G : Frames V)

open Classical in
/-- the places (time, vector) with times in `[p, q)` -/
noncomputable def Pls (p q : ℤ) : Finset (ℤ × V) := (Ico p q).biUnion fun t => (G.Fr t).image fun d => (t, d)

theorem mem_Pls {p q : ℤ} {x : ℤ × V} : x ∈ G.Pls p q ↔ (p ≤ x.1 ∧ x.1 < q) ∧ x.2 ∈ G.Fr x.1 := by
  classical
  unfold Pls
  simp only [mem_biUnion, mem_Ico, mem_image]
  constructor
  · rintro ⟨t, ht, d, hd, rfl⟩; exact ⟨ht, hd⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.1, h1, x.2, h2, rfl⟩

/-- (c1): `E(x, y) = 0` for different `x`, `y` in `C` with `t_x ≤ t_y` -/
def Ex (C : Finset (ℤ × V)) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → G.E x.2 y.2 = 0

/-- (c2): `E(b, a) = 0` if `b` is earlier than `a`, and `E(a, b) = 0` if `b` is later than `a + h` -/
def Lk2 (C D : Finset (ℤ × V)) : Prop := ∀ a ∈ C, ∀ b ∈ D, (b.1 < a.1 → G.E b.2 a.2 = 0) ∧ (a.1 + G.h < b.1 → G.E a.2 b.2 = 0)

/-- the span of the vectors of the places in `C` -/
def sp (C : Finset (ℤ × V)) : Submodule ℝ V := Submodule.span ℝ (Prod.snd '' (C : Set (ℤ × V)))

/-- a linear pair in the window `[p, q)` -/
structure Good (p q : ℤ) (C D : Finset (ℤ × V)) : Prop where
  subC : C ⊆ G.Pls p q
  subD : D ⊆ G.Pls p q
  exC : G.Ex C
  exD : G.Ex D
  lk : G.Lk2 C D
  span : sp C = sp D

open Classical in
/-- the linear pairs in the window `[p, q)` that span `U` -/
noncomputable def Lin (U : Submodule ℝ V) (p q : ℤ) : Finset (Finset (ℤ × V) × Finset (ℤ × V)) :=
  ((G.Pls p q).powerset ×ˢ (G.Pls p q).powerset).filter fun z => G.Good p q z.1 z.2 ∧ sp z.1 = U

open Classical in
/-- the linear pairs in the window `[p, q)` with a span in `U` -/
noncomputable def Fst (U : Submodule ℝ V) (p q : ℤ) : Finset (Finset (ℤ × V) × Finset (ℤ × V)) :=
  ((G.Pls p q).powerset ×ˢ (G.Pls p q).powerset).filter fun z => G.Good p q z.1 z.2 ∧ sp z.1 ≤ U

variable {G}

theorem mem_Lin {U : Submodule ℝ V} {p q : ℤ} {z : Finset (ℤ × V) × Finset (ℤ × V)} : z ∈ G.Lin U p q ↔ G.Good p q z.1 z.2 ∧ sp z.1 = U := by
  classical
  unfold Lin
  rw [mem_filter, mem_product, mem_powerset, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.subC, h.1.subD⟩, h⟩⟩

theorem mem_Fst {U : Submodule ℝ V} {p q : ℤ} {z : Finset (ℤ × V) × Finset (ℤ × V)} : z ∈ G.Fst U p q ↔ G.Good p q z.1 z.2 ∧ sp z.1 ≤ U := by
  classical
  unfold Fst
  rw [mem_filter, mem_product, mem_powerset, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.subC, h.1.subD⟩, h⟩⟩

variable (G)

/-- the pair is cut at the time `s`: `E(a, b) = 0` for `a` in `C` before `s` and `b` in `D` not before `s` -/
def Cut (s : ℤ) (C D : Finset (ℤ × V)) : Prop := ∀ a ∈ C, ∀ b ∈ D, a.1 < s → s ≤ b.1 → G.E a.2 b.2 = 0

/-- the vectors `y` with `E(x, y) = 0` for all `x` in `U` -/
def ro (U : Submodule ℝ V) : Submodule ℝ V where
  carrier := {y | ∀ x ∈ U, G.E x y = 0}
  add_mem' := fun ha hb x hx => by rw [map_add, ha x hx, hb x hx, add_zero]
  zero_mem' := fun x _ => map_zero _
  smul_mem' := fun c y hy x hx => by rw [map_smul, hy x hx, smul_zero]

variable {G}

theorem mem_ro {U : Submodule ℝ V} {y : V} : y ∈ G.ro U ↔ ∀ x ∈ U, G.E x y = 0 := Iff.rfl

/-- the part before `s` -/
def lo (s : ℤ) (C : Finset (ℤ × V)) : Finset (ℤ × V) := C.filter fun x => x.1 < s
/-- the part from `s` on -/
def hi (s : ℤ) (C : Finset (ℤ × V)) : Finset (ℤ × V) := C.filter fun x => s ≤ x.1

theorem mem_lo {s : ℤ} {C : Finset (ℤ × V)} {x : ℤ × V} : x ∈ lo s C ↔ x ∈ C ∧ x.1 < s := mem_filter
theorem mem_hi {s : ℤ} {C : Finset (ℤ × V)} {x : ℤ × V} : x ∈ hi s C ↔ x ∈ C ∧ s ≤ x.1 := mem_filter

theorem lo_union_hi [DecidableEq (ℤ × V)] (s : ℤ) (C : Finset (ℤ × V)) : lo s C ∪ hi s C = C := by
  ext x; rw [mem_union, mem_lo, mem_hi]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h; rcases lt_or_ge x.1 s with h1 | h1
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h1⟩

theorem snd_mem_sp {C : Finset (ℤ × V)} {x : ℤ × V} (h : x ∈ C) : x.2 ∈ sp C := Submodule.subset_span ⟨x, h, rfl⟩

theorem sp_mono {C D : Finset (ℤ × V)} (h : C ⊆ D) : sp C ≤ sp D := Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

theorem sp_le {C : Finset (ℤ × V)} {U : Submodule ℝ V} (h : ∀ x ∈ C, x.2 ∈ U) : sp C ≤ U := by
  unfold sp; rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; exact h x hx

theorem sp_union [DecidableEq (ℤ × V)] (C D : Finset (ℤ × V)) : sp (C ∪ D) = sp C ⊔ sp D := by
  unfold sp; rw [coe_union, Set.image_union, Submodule.span_union]

theorem E_sp {C D : Finset (ℤ × V)} (h : ∀ a ∈ C, ∀ b ∈ D, G.E a.2 b.2 = 0) : ∀ x ∈ sp C, ∀ y ∈ sp D, G.E x y = 0 := by
  have h1 : ∀ a ∈ C, ∀ y ∈ sp D, G.E a.2 y = 0 := fun a ha y hy => by
    have : sp D ≤ LinearMap.ker (G.E a.2) := sp_le fun b hb => LinearMap.mem_ker.2 (h a ha b hb)
    exact LinearMap.mem_ker.1 (this hy)
  intro x hx y hy
  have : sp C ≤ LinearMap.ker (G.E.flip y) := sp_le fun a ha => LinearMap.mem_ker.2 (h1 a ha y hy)
  exact LinearMap.mem_ker.1 (this hx)

section LinAlg

theorem inf_ro (A : Submodule ℝ V) : A ⊓ G.ro A = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨h1, h2⟩
  exact (Submodule.mem_bot ℝ).2 (G.pos x (h2 x h1))

variable [FiniteDimensional ℝ V]

theorem sup_ro {A U : Submodule ℝ V} (h : A ≤ U) : A ⊔ (U ⊓ G.ro A) = U := by
  refine le_antisymm (sup_le h inf_le_left) fun u hu => ?_
  let f : A →ₗ[ℝ] Module.Dual ℝ A := A.subtype.dualMap ∘ₗ G.E.flip ∘ₗ A.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h1 := LinearMap.congr_fun ha a
    exact Subtype.ext (G.pos a h1)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := ℝ) (V := A)).symm).1 hf
  obtain ⟨a, ha⟩ := hs (A.subtype.dualMap (G.E.flip u))
  refine Submodule.mem_sup.2 ⟨a, a.2, u - a, ⟨U.sub_mem hu (h a.2), fun x hx => ?_⟩, by abel⟩
  have h1 : G.E x a = G.E x u := LinearMap.congr_fun ha ⟨x, hx⟩
  rw [map_sub, h1, sub_self]

theorem finrank_ro {A U : Submodule ℝ V} (h : A ≤ U) : Module.finrank ℝ A + Module.finrank ℝ (U ⊓ G.ro A : Submodule ℝ V) = Module.finrank ℝ U := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A (U ⊓ G.ro A)
  rw [sup_ro h, show A ⊓ (U ⊓ G.ro A) = ⊥ by
    rw [eq_bot_iff, ← inf_ro (G := G) A]; exact inf_le_inf_left _ inf_le_right, finrank_bot, add_zero] at h1
  exact h1.symm

end LinAlg

theorem Ex.mono {C D : Finset (ℤ × V)} (h : G.Ex D) (hs : C ⊆ D) : G.Ex C := fun x hx y hy => h x (hs hx) y (hs hy)

/-- the vectors of a (c1) set are independent -/
theorem indep {C : Finset (ℤ × V)} (hC : G.Ex C) (hne : ∀ x ∈ C, x.2 ≠ 0) : LinearIndependent ℝ (fun x : C => x.1.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := hcon
  obtain ⟨j, hj, hmin⟩ := (univ.filter fun i : C => g i ≠ 0).exists_min_image (fun i => i.1.1) ⟨i, by simp [hi]⟩
  have h1 := congrArg (G.E j.1.2) hg
  rw [map_zero, map_sum, sum_eq_single j] at h1
  · rw [map_smul, smul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact (mem_filter.1 hj).2 h2
    · exact hne j.1 j.2 (G.pos _ h2)
  · intro b _ hb
    rw [map_smul, smul_eq_mul]
    by_cases hgb : g b = 0
    · rw [hgb, zero_mul]
    · rw [hC j.1 j.2 b.1 b.2 (fun h => hb (Subtype.ext h.symm)) (hmin b (by simp [hgb])), mul_zero]
  · intro h; exact absurd (mem_univ j) h

theorem card_eq {C : Finset (ℤ × V)} (hC : G.Ex C) (hne : ∀ x ∈ C, x.2 ≠ 0) : C.card = Module.finrank ℝ (sp C) := by
  have h := finrank_span_eq_card (indep hC hne)
  rw [Fintype.card_coe] at h
  have e : Prod.snd '' (C : Set (ℤ × V)) = Set.range (fun x : C => x.1.2) := by ext v; simp
  unfold sp; rw [e]; exact h.symm

theorem Good.neC {p q : ℤ} {C D : Finset (ℤ × V)} (h : G.Good p q C D) : ∀ x ∈ C, x.2 ≠ 0 := fun _ hx => G.ne (G.mem_Pls.1 (h.subC hx)).2
theorem Good.neD {p q : ℤ} {C D : Finset (ℤ × V)} (h : G.Good p q C D) : ∀ x ∈ D, x.2 ≠ 0 := fun _ hx => G.ne (G.mem_Pls.1 (h.subD hx)).2

theorem Good.cardC {p q : ℤ} {C D : Finset (ℤ × V)} (h : G.Good p q C D) : C.card = Module.finrank ℝ (sp C) := card_eq h.exC h.neC
theorem Good.cardD {p q : ℤ} {C D : Finset (ℤ × V)} (h : G.Good p q C D) : D.card = Module.finrank ℝ (sp C) := by rw [h.span]; exact card_eq h.exD h.neD

theorem Good.nonempty {p q : ℤ} {C D : Finset (ℤ × V)} (h : G.Good p q C D) (hD : D.Nonempty) : C.Nonempty := by
  rw [← card_pos] at hD ⊢; rw [h.cardC, ← h.cardD]; exact hD

/-- **the cover bound**: a pair that is not cut at the times `r, ..., s - 1` has `s - r ≤ #C h` -/
theorem cover {C D : Finset (ℤ × V)} (hl : G.Lk2 C D) {r s : ℤ} (hn : ∀ s', r ≤ s' → s' < s → ¬ G.Cut s' C D) : s - r ≤ C.card * G.h := by
  classical
  have h1 : Ico r s ⊆ C.biUnion fun a => Ioc a.1 (a.1 + G.h) := by
    intro s' hs'
    rw [mem_Ico] at hs'
    have h2 := hn s' hs'.1 hs'.2
    unfold Cut at h2
    push Not at h2
    obtain ⟨a, ha, b, hb, h3, h4, h5⟩ := h2
    refine mem_biUnion.2 ⟨a, ha, mem_Ioc.2 ⟨h3, ?_⟩⟩
    by_contra h6
    exact h5 ((hl a ha b hb).2 (by omega))
  have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ G.h fun a _ => by rw [Int.card_Ioc]; omega)
  rw [Int.card_Ico] at h2
  have : ((s - r).toNat : ℤ) ≤ C.card * G.h := by exact_mod_cast h2
  omega

/-- a first cut exists in `[r, r + #C h]` -/
theorem first_cut {C D : Finset (ℤ × V)} (hl : G.Lk2 C D) (r : ℤ) : ∃ s, r ≤ s ∧ s ≤ r + C.card * G.h ∧ G.Cut s C D ∧ ∀ s', r ≤ s' → s' < s → ¬ G.Cut s' C D := by
  classical
  have h1 : ((Icc r (r + C.card * G.h)).filter fun s => G.Cut s C D).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hcon
    have := cover hl (r := r) (s := r + C.card * G.h + 1) fun s' h1 h2 => hcon (mem_Icc.2 ⟨h1, by omega⟩)
    omega
  obtain ⟨s, hs, hmin⟩ := exists_min_image _ id h1
  rw [mem_filter, mem_Icc] at hs
  refine ⟨s, hs.1.1, hs.1.2, hs.2, fun s' h2 h3 h4 => ?_⟩
  have := hmin s' (mem_filter.2 ⟨mem_Icc.2 ⟨h2, by omega⟩, h4⟩)
  simp only [id] at this; omega

/-- before a cut the cuts are those of the first part -/
theorem cut_lo {C D : Finset (ℤ × V)} {s s' : ℤ} (h : G.Cut s C D) (hs : s' ≤ s) : G.Cut s' (lo s C) (lo s D) ↔ G.Cut s' C D := by
  constructor
  · intro h1 a ha b hb h2 h3
    rcases lt_or_ge b.1 s with h4 | h4
    · exact h1 a (mem_lo.2 ⟨ha, by omega⟩) b (mem_lo.2 ⟨hb, h4⟩) h2 h3
    · exact h a ha b hb (by omega) h4
  · intro h1 a ha b hb
    exact h1 a (mem_lo.1 ha).1 b (mem_lo.1 hb).1

/-- **splitting at a cut** -/
theorem split_fwd {p q s : ℤ} {C D : Finset (ℤ × V)} (hg : G.Good p q C D) (hc : G.Cut s C D) :
    G.Good p s (lo s C) (lo s D) ∧ G.Good s q (hi s C) (hi s D) ∧ sp (hi s C) = sp C ⊓ G.ro (sp (lo s C)) := by
  classical
  have hloC : lo s C ⊆ C := filter_subset _ _
  have hloD : lo s D ⊆ D := filter_subset _ _
  have hhiC : hi s C ⊆ C := filter_subset _ _
  have hhiD : hi s D ⊆ D := filter_subset _ _
  have z1 : ∀ x ∈ sp (lo s C), ∀ y ∈ sp (hi s C), G.E x y = 0 := E_sp fun a ha b hb => by
    rw [mem_lo] at ha; rw [mem_hi] at hb
    exact hg.exC a ha.1 b hb.1 (fun h => by rw [h] at ha; omega) (by omega)
  have z2 : ∀ x ∈ sp (lo s D), ∀ y ∈ sp (hi s D), G.E x y = 0 := E_sp fun a ha b hb => by
    rw [mem_lo] at ha; rw [mem_hi] at hb
    exact hg.exD a ha.1 b hb.1 (fun h => by rw [h] at ha; omega) (by omega)
  have z3 : ∀ x ∈ sp (lo s D), ∀ y ∈ sp (hi s C), G.E x y = 0 := E_sp fun b hb a ha => by
    rw [mem_lo] at hb; rw [mem_hi] at ha
    exact (hg.lk a ha.1 b hb.1).1 (by omega)
  have z4 : ∀ x ∈ sp (lo s C), ∀ y ∈ sp (hi s D), G.E x y = 0 := E_sp fun a ha b hb => by
    rw [mem_lo] at ha; rw [mem_hi] at hb
    exact hc a ha.1 b hb.1 ha.2 hb.2
  have uC : sp C = sp (lo s C) ⊔ sp (hi s C) := by rw [← sp_union, lo_union_hi]
  have uD : sp C = sp (lo s D) ⊔ sp (hi s D) := by rw [hg.span, ← sp_union, lo_union_hi]
  have e2 : sp (hi s C) = sp (hi s D) := by
    apply le_antisymm
    · intro y hy
      have h1 : y ∈ sp C := sp_mono hhiC hy
      rw [uD] at h1
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 h1
      have h2 := z3 b1 hb1 _ hy
      rw [map_add, z2 b1 hb1 b2 hb2, add_zero] at h2
      rw [G.pos _ h2, zero_add]; exact hb2
    · intro y hy
      have h1 : y ∈ sp C := by rw [hg.span]; exact sp_mono hhiD hy
      rw [uC] at h1
      obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Submodule.mem_sup.1 h1
      have h2 := z4 a1 ha1 _ hy
      rw [map_add, z1 a1 ha1 a2 ha2, add_zero] at h2
      rw [G.pos _ h2, zero_add]; exact ha2
  have e1 : sp (lo s C) = sp (lo s D) := by
    apply le_antisymm
    · intro x hx
      have h1 : x ∈ sp C := sp_mono hloC hx
      rw [uD] at h1
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 h1
      have h2 := z4 _ hx b2 hb2
      rw [map_add, LinearMap.add_apply, z2 b1 hb1 b2 hb2, zero_add] at h2
      rw [G.pos _ h2, add_zero]; exact hb1
    · intro x hx
      have h1 : x ∈ sp C := by rw [hg.span]; exact sp_mono hloD hx
      rw [uC] at h1
      obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Submodule.mem_sup.1 h1
      have h2 := z3 _ hx a2 ha2
      rw [map_add, LinearMap.add_apply, z1 a1 ha1 a2 ha2, zero_add] at h2
      rw [G.pos _ h2, add_zero]; exact ha1
  refine ⟨⟨?_, ?_, hg.exC.mono hloC, hg.exD.mono hloD, fun a ha b hb => hg.lk a (hloC ha) b (hloD hb), e1⟩,
    ⟨?_, ?_, hg.exC.mono hhiC, hg.exD.mono hhiD, fun a ha b hb => hg.lk a (hhiC ha) b (hhiD hb), e2⟩, ?_⟩
  · intro x hx; have h1 := G.mem_Pls.1 (hg.subC (hloC hx)); exact G.mem_Pls.2 ⟨⟨h1.1.1, (mem_lo.1 hx).2⟩, h1.2⟩
  · intro x hx; have h1 := G.mem_Pls.1 (hg.subD (hloD hx)); exact G.mem_Pls.2 ⟨⟨h1.1.1, (mem_lo.1 hx).2⟩, h1.2⟩
  · intro x hx; have h1 := G.mem_Pls.1 (hg.subC (hhiC hx)); exact G.mem_Pls.2 ⟨⟨(mem_hi.1 hx).2, h1.1.2⟩, h1.2⟩
  · intro x hx; have h1 := G.mem_Pls.1 (hg.subD (hhiD hx)); exact G.mem_Pls.2 ⟨⟨(mem_hi.1 hx).2, h1.1.2⟩, h1.2⟩
  · apply le_antisymm
    · exact fun y hy => ⟨sp_mono hhiC hy, fun x hx => z1 x hx y hy⟩
    · rintro y ⟨h1, h3⟩
      have h1' : y ∈ sp C := h1
      rw [uC] at h1'
      obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Submodule.mem_sup.1 h1'
      have h2 := h3 a1 ha1
      rw [map_add, z1 a1 ha1 a2 ha2, add_zero] at h2
      rw [G.pos _ h2, zero_add]; exact ha2

theorem lo_union [DecidableEq (ℤ × V)] {p q s : ℤ} {C1 C2 : Finset (ℤ × V)} (h1 : C1 ⊆ G.Pls p s) (h2 : C2 ⊆ G.Pls s q) : lo s (C1 ∪ C2) = C1 ∧ hi s (C1 ∪ C2) = C2 := by
  constructor
  · ext x; rw [mem_lo, mem_union]
    refine ⟨fun h => h.1.resolve_right fun h3 => ?_, fun h => ⟨Or.inl h, (G.mem_Pls.1 (h1 h)).1.2⟩⟩
    have := (G.mem_Pls.1 (h2 h3)).1.1; omega
  · ext x; rw [mem_hi, mem_union]
    refine ⟨fun h => h.1.resolve_left fun h3 => ?_, fun h => ⟨Or.inr h, (G.mem_Pls.1 (h2 h)).1.1⟩⟩
    have := (G.mem_Pls.1 (h1 h3)).1.2; omega

open Classical in
/-- **gluing** -/
theorem split_bwd [FiniteDimensional ℝ V] {p q s : ℤ} (hps : p ≤ s) (hsq : s ≤ q) {U : Submodule ℝ V} {C1 D1 C2 D2 : Finset (ℤ × V)} (h1 : G.Good p s C1 D1) (h2 : G.Good s q C2 D2)
    (hU : sp C1 ≤ U) (hU2 : sp C2 = U ⊓ G.ro (sp C1)) : G.Good p q (C1 ∪ C2) (D1 ∪ D2) ∧ sp (C1 ∪ C2) = U ∧ G.Cut s (C1 ∪ C2) (D1 ∪ D2) := by
  have t1 : ∀ x ∈ C1, x.1 < s := fun x hx => (G.mem_Pls.1 (h1.subC hx)).1.2
  have t2 : ∀ x ∈ D1, x.1 < s := fun x hx => (G.mem_Pls.1 (h1.subD hx)).1.2
  have t3 : ∀ x ∈ C2, s ≤ x.1 := fun x hx => (G.mem_Pls.1 (h2.subC hx)).1.1
  have t4 : ∀ x ∈ D2, s ≤ x.1 := fun x hx => (G.mem_Pls.1 (h2.subD hx)).1.1
  have key : ∀ x ∈ sp C1, ∀ y ∈ sp C2, G.E x y = 0 := fun x hx y hy => by rw [hU2] at hy; exact hy.2 x hx
  have k1 : ∀ x ∈ C1, ∀ y ∈ C2, G.E x.2 y.2 = 0 := fun x hx y hy => key _ (snd_mem_sp hx) _ (snd_mem_sp hy)
  have k2 : ∀ x ∈ C1, ∀ y ∈ D2, G.E x.2 y.2 = 0 := fun x hx y hy => key _ (snd_mem_sp hx) _ (by rw [h2.span]; exact snd_mem_sp hy)
  have k3 : ∀ x ∈ D1, ∀ y ∈ C2, G.E x.2 y.2 = 0 := fun x hx y hy => key _ (by rw [h1.span]; exact snd_mem_sp hx) _ (snd_mem_sp hy)
  have k4 : ∀ x ∈ D1, ∀ y ∈ D2, G.E x.2 y.2 = 0 := fun x hx y hy => key _ (by rw [h1.span]; exact snd_mem_sp hx) _ (by rw [h2.span]; exact snd_mem_sp hy)
  have w1 : G.Pls p s ⊆ G.Pls p q := fun x hx => by rw [mem_Pls] at hx ⊢; exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  have w2 : G.Pls s q ⊆ G.Pls p q := fun x hx => by rw [mem_Pls] at hx ⊢; exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩
  refine ⟨⟨union_subset (h1.subC.trans w1) (h2.subC.trans w2), union_subset (h1.subD.trans w1) (h2.subD.trans w2), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hne hle
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact h1.exC x hx y hy hne hle
    · exact k1 x hx y hy
    · have := t3 x hx; have := t1 y hy; omega
    · exact h2.exC x hx y hy hne hle
  · intro x hx y hy hne hle
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact h1.exD x hx y hy hne hle
    · exact k4 x hx y hy
    · have := t4 x hx; have := t2 y hy; omega
    · exact h2.exD x hx y hy hne hle
  · intro a ha b hb
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact h1.lk a ha b hb
    · exact ⟨fun h => by have := t1 a ha; have := t4 b hb; omega, fun _ => k2 a ha b hb⟩
    · exact ⟨fun _ => k3 b hb a ha, fun h => by have := t3 a ha; have := t2 b hb; omega⟩
    · exact h2.lk a ha b hb
  · rw [sp_union, sp_union, h1.span, h2.span]
  · rw [sp_union, hU2, sup_ro hU]
  · intro a ha b hb h3 h4
    rcases mem_union.1 ha with ha | ha
    · rcases mem_union.1 hb with hb | hb
      · have := t2 b hb; omega
      · exact k2 a ha b hb
    · have := t3 a ha; omega

open Classical in
/-- **the count of the pairs cut at `s`** -/
theorem split_sum [FiniteDimensional ℝ V] {p q s : ℤ} (hps : p ≤ s) (hsq : s ≤ q) (U : Submodule ℝ V) (Φ : Finset (ℤ × V) → Finset (ℤ × V) → ℝ) :
    ∑ z ∈ (G.Lin U p q).filter (fun z => G.Cut s z.1 z.2), Φ (lo s z.1) (lo s z.2) =
      ∑ w ∈ G.Fst U p s, Φ w.1 w.2 * ((G.Lin (U ⊓ G.ro (sp w.1)) s q).card : ℝ) := by
  have e : ∀ w ∈ G.Fst U p s, Φ w.1 w.2 * ((G.Lin (U ⊓ G.ro (sp w.1)) s q).card : ℝ) = ∑ _v ∈ G.Lin (U ⊓ G.ro (sp w.1)) s q, Φ w.1 w.2 := fun w _ => by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl e, sum_sigma']
  refine sum_bij' (fun z _ => ⟨(lo s z.1, lo s z.2), (hi s z.1, hi s z.2)⟩) (fun w _ => (w.1.1 ∪ w.2.1, w.1.2 ∪ w.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_filter, mem_Lin] at hz
    obtain ⟨h1, h2, h3⟩ := split_fwd hz.1.1 hz.2
    rw [mem_sigma, mem_Fst, mem_Lin]
    exact ⟨⟨h1, hz.1.2 ▸ sp_mono (filter_subset _ _)⟩, h2, by rw [← hz.1.2]; exact h3⟩
  · intro w hw
    rw [mem_sigma, mem_Fst, mem_Lin] at hw
    obtain ⟨h1, h2, h3⟩ := split_bwd hps hsq hw.1.1 hw.2.1 hw.1.2 hw.2.2
    exact mem_filter.2 ⟨mem_Lin.2 ⟨h1, h2⟩, h3⟩
  · intro z _
    exact Prod.ext (lo_union_hi s z.1) (lo_union_hi s z.2)
  · intro w hw
    rw [mem_sigma, mem_Fst, mem_Lin] at hw
    obtain ⟨a1, a2⟩ := lo_union hw.1.1.subC hw.2.1.subC
    obtain ⟨b1, b2⟩ := lo_union hw.1.1.subD hw.2.1.subD
    simp only [a1, a2, b1, b2]
  · intro z _; rfl

end Frames
end FUSSROOT

namespace FUSSROOT
open Finset

/-- on the progression `q0 + m h`, from `b` on, `f` is a polynomial of `m` -/
def EvPoly (h : ℤ) (f : ℤ → ℝ) (q0 b : ℤ) : Prop := ∃ P : Polynomial ℝ, ∀ m : ℤ, b ≤ q0 + m * h → f (q0 + m * h) = P.eval (m : ℝ)

namespace EvPoly
variable {h : ℤ} {q0 b : ℤ}

theorem mono {f : ℤ → ℝ} {b' : ℤ} (hf : EvPoly h f q0 b) (hb : b ≤ b') : EvPoly h f q0 b' := by
  obtain ⟨P, hP⟩ := hf; exact ⟨P, fun m hm => hP m (hb.trans hm)⟩

theorem congr {f g : ℤ → ℝ} (hf : EvPoly h f q0 b) (hfg : ∀ q, b ≤ q → g q = f q) : EvPoly h g q0 b := by
  obtain ⟨P, hP⟩ := hf; exact ⟨P, fun m hm => by rw [hfg _ hm, hP m hm]⟩

theorem const (c : ℝ) : EvPoly h (fun _ => c) q0 b := ⟨Polynomial.C c, fun m _ => by simp⟩

theorem const_mul {f : ℤ → ℝ} (c : ℝ) (hf : EvPoly h f q0 b) : EvPoly h (fun q => c * f q) q0 b := by
  obtain ⟨P, hP⟩ := hf; exact ⟨Polynomial.C c * P, fun m hm => by simp [hP m hm]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℤ → ℝ} (hf : ∀ i ∈ s, EvPoly h (f i) q0 b) : EvPoly h (fun q => ∑ i ∈ s, f i q) q0 b := by
  classical
  choose! P hP using hf
  exact ⟨∑ i ∈ s, P i, fun m hm => by rw [Polynomial.eval_finsetSum]; exact sum_congr rfl fun i hi => hP i hi m hm⟩

/-- each real polynomial is a difference `Q(x + 1) - Q(x)` -/
theorem antidiff (P : Polynomial ℝ) : ∃ Q : Polynomial ℝ, ∀ x : ℝ, Q.eval (x + 1) - Q.eval x = P.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp; obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, fun x => by rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add, ← hP, ← hQ]; ring⟩
  | monomial n a =>
    refine ⟨Polynomial.C (a / (n + 1)) * (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℝ), fun x => ?_⟩
    have h1 := congrArg (fun p : Polynomial ℚ => (p.map (algebraMap ℚ ℝ)).eval x) (Polynomial.bernoulli_comp_one_add_X (n + 1))
    simp only [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_add, Polynomial.eval_add, Polynomial.map_one, Polynomial.map_X, Polynomial.eval_one, Polynomial.eval_X, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_natCast, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.map_smul, Polynomial.eval_smul, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_monomial]
    rw [add_comm x 1, h1]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- if `f(q + h) - f(q)` is a polynomial from `b` on, then `f` is one -/
theorem of_diff {f : ℤ → ℝ} (hh : 0 < h) (hd : EvPoly h (fun q => f (q + h) - f q) q0 b) : EvPoly h f q0 b := by
  obtain ⟨P, hP⟩ := hd
  obtain ⟨Q, hQ⟩ := antidiff P
  -- the least index
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℤ, ∀ m : ℤ, b ≤ q0 + m * h ↔ m0 ≤ m := by
    refine ⟨-((q0 - b) / h), fun m => ?_⟩
    rw [neg_le, Int.le_ediv_iff_mul_le hh]
    constructor <;> intro h1 <;> nlinarith
  refine ⟨Q + Polynomial.C (f (q0 + m0 * h) - Q.eval (m0 : ℝ)), fun m hm => ?_⟩
  have h1 := (hm0 m).1 hm
  clear hm
  induction m, h1 using Int.leInduction with
  | base => simp
  | succ k hk ih =>
    have h2 := hP k ((hm0 k).2 hk)
    have h3 := hQ (k : ℝ)
    simp only at h2
    rw [show q0 + (k + 1) * h = q0 + k * h + h by ring, sub_eq_iff_eq_add.1 h2, ih]
    push_cast
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_C, ← h3]
    ring

end EvPoly

namespace Frames
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Frames V}

open Classical in
/-- the sum over the first cut `s ≥ r`, with a weight that depends on `s` and on the part before `s` -/
theorem first_sum {U : Submodule ℝ V} {p q r : ℤ} (Ω : ℤ → Finset (ℤ × V) → Finset (ℤ × V) → ℝ) (F : Finset (ℤ × V) → Finset (ℤ × V) → ℝ)
    (hF : ∀ z ∈ G.Lin U p q, ∀ s, r ≤ s → G.Cut s z.1 z.2 → (∀ s', r ≤ s' → s' < s → ¬ G.Cut s' z.1 z.2) → Ω s (lo s z.1) (lo s z.2) = F z.1 z.2) :
    ∑ z ∈ G.Lin U p q, F z.1 z.2 = ∑ s ∈ Icc r (r + Module.finrank ℝ U * G.h), ∑ z ∈ (G.Lin U p q).filter (fun z => G.Cut s z.1 z.2 ∧ ∀ s', r ≤ s' → s' < s → ¬ G.Cut s' z.1 z.2),
      Ω s (lo s z.1) (lo s z.2) := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hg := (mem_Lin.1 hz).1
  obtain ⟨s, h1, h2, h3, h4⟩ := first_cut hg.lk r
  rw [hg.cardC, (mem_Lin.1 hz).2] at h2
  rw [sum_eq_single s, if_pos ⟨h3, h4⟩, hF z hz s h1 h3 h4]
  · intro s' hs' hne
    rw [mem_Icc] at hs'
    rw [if_neg]
    rintro ⟨h5, h6⟩
    rcases lt_or_gt_of_ne hne with h7 | h7
    · exact h4 s' hs'.1 h7 h5
    · exact h6 s h1 h7 h3
  · intro h; exact absurd (mem_Icc.2 ⟨h1, h2⟩) h

variable [FiniteDimensional ℝ V]

open Classical in
/-- **one step of the recursion**: the sum over the first cut is a polynomial of the length, if the counts in smaller dimension are -/
theorem first_poly {U : Submodule ℝ V}
    (IH : ∀ U' : Submodule ℝ V, Module.finrank ℝ U' < Module.finrank ℝ U → ∀ p q0, EvPoly G.h (fun q => ((G.Lin U' p q).card : ℝ)) q0 (p + Module.finrank ℝ U' * G.h))
    (Ω : ℤ → Finset (ℤ × V) → Finset (ℤ × V) → ℝ) {p r : ℤ} (hΩ : ∀ s C D, G.Good p s C D → Ω s C D ≠ 0 → C.Nonempty) (q0 : ℤ) (hpr : p ≤ r) :
    EvPoly G.h (fun q => ∑ s ∈ Icc r (r + Module.finrank ℝ U * G.h), ∑ z ∈ (G.Lin U p q).filter (fun z => G.Cut s z.1 z.2 ∧ ∀ s', r ≤ s' → s' < s → ¬ G.Cut s' z.1 z.2),
      Ω s (lo s z.1) (lo s z.2)) q0 (r + Module.finrank ℝ U * G.h) := by
  refine EvPoly.sum _ fun s hs => ?_
  rw [mem_Icc] at hs
  let Φ : Finset (ℤ × V) → Finset (ℤ × V) → ℝ := fun C D => if ∀ s', r ≤ s' → s' < s → ¬ G.Cut s' C D then Ω s C D else 0
  have h1 : EvPoly G.h (fun q => ∑ w ∈ G.Fst U p s, Φ w.1 w.2 * ((G.Lin (U ⊓ G.ro (sp w.1)) s q).card : ℝ)) q0 (r + Module.finrank ℝ U * G.h) := by
    refine EvPoly.sum _ fun w hw => ?_
    rw [mem_Fst] at hw
    by_cases h0 : Φ w.1 w.2 = 0
    · exact (EvPoly.const 0).congr fun q _ => by rw [h0, zero_mul]
    · refine EvPoly.const_mul _ ?_
      have hn : ∀ s', r ≤ s' → s' < s → ¬ G.Cut s' w.1 w.2 := by
        by_contra hcon; exact h0 (if_neg hcon)
      have hne : w.1.Nonempty := hΩ s w.1 w.2 hw.1 (by rw [show Φ w.1 w.2 = Ω s w.1 w.2 from if_pos hn] at h0; exact h0)
      have hc := hw.1.cardC
      have hr := finrank_ro (G := G) hw.2
      have hp : 0 < w.1.card := card_pos.2 hne
      have hcov := cover hw.1.lk hn
      refine (IH _ (by omega) s q0).mono ?_
      have : (Module.finrank ℝ U : ℤ) = w.1.card + Module.finrank ℝ (U ⊓ G.ro (sp w.1) : Submodule ℝ V) := by rw [hc]; exact_mod_cast hr.symm
      rw [this, add_mul]; linarith
  refine h1.congr fun q hq => ?_
  rw [← split_sum (hpr.trans hs.1) (hs.2.trans hq) U Φ, ← filter_filter, sum_filter]
  refine sum_congr rfl fun z hz => ?_
  have hc := (mem_filter.1 hz).2
  have : (∀ s', r ≤ s' → s' < s → ¬ G.Cut s' z.1 z.2) ↔ ∀ s', r ≤ s' → s' < s → ¬ G.Cut s' (lo s z.1) (lo s z.2) :=
    forall_congr' fun s' => imp_congr_right fun _ => ⟨fun h h2 => by rw [cut_lo hc h2.le]; exact h h2, fun h h2 => by rw [← cut_lo hc h2.le]; exact h h2⟩
  simp only [Φ, this]

omit [FiniteDimensional ℝ V] in
/-- the half turn on places -/
def up (h : ℤ) (x : ℤ × V) : ℤ × V := (x.1 + h, -x.2)

omit [FiniteDimensional ℝ V] in
theorem up_inj (h : ℤ) : Function.Injective (up (V := V) h) := fun x y e => by
  have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e
  simp only [up] at h1 h2
  exact Prod.ext (by omega) (neg_injective h2)

omit [FiniteDimensional ℝ V] in
theorem up_dn (h : ℤ) (x : ℤ × V) : up h (up (-h) x) = x := by unfold up; simp

omit [FiniteDimensional ℝ V] in
theorem dn_up (h : ℤ) (x : ℤ × V) : up (-h) (up h x) = x := by unfold up; simp

open Classical in
omit [FiniteDimensional ℝ V] in
theorem good_up {p q : ℤ} {C D : Finset (ℤ × V)} (k : ℤ) (hk : ∀ x : ℤ × V, x.2 ∈ G.Fr x.1 → -x.2 ∈ G.Fr (x.1 + k)) (hg : G.Good p q C D) :
    G.Good (p + k) (q + k) (C.image (up k)) (D.image (up k)) ∧ sp (C.image (up k)) = sp C := by
  have hsp : ∀ C : Finset (ℤ × V), sp (C.image (up k)) = sp C := fun C => le_antisymm
    (sp_le fun x hx => by obtain ⟨y, hy, rfl⟩ := mem_image.1 hx; exact Submodule.neg_mem _ (snd_mem_sp hy))
    (sp_le fun x hx => by have := snd_mem_sp (mem_image_of_mem (up k) hx); simpa [up] using Submodule.neg_mem _ this)
  have hP : ∀ C : Finset (ℤ × V), C ⊆ G.Pls p q → C.image (up k) ⊆ G.Pls (p + k) (q + k) := fun C hC x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have := G.mem_Pls.1 (hC hy)
    exact G.mem_Pls.2 ⟨by unfold up; constructor <;> simp only <;> omega, hk y this.2⟩
  have hE : ∀ C : Finset (ℤ × V), G.Ex C → G.Ex (C.image (up k)) := fun C hC x hx y hy hne hle => by
    obtain ⟨x, hx', rfl⟩ := mem_image.1 hx; obtain ⟨y, hy', rfl⟩ := mem_image.1 hy
    simp only [up] at hle ⊢
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact hC x hx' y hy' (fun e => hne (by rw [e])) (by omega)
  refine ⟨⟨hP C hg.subC, hP D hg.subD, hE C hg.exC, hE D hg.exD, fun a ha b hb => ?_, by rw [hsp, hsp, hg.span]⟩, hsp C⟩
  obtain ⟨a, ha', rfl⟩ := mem_image.1 ha; obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
  have := hg.lk a ha' b hb'
  simp only [up]
  rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  exact ⟨fun h => this.1 (by omega), fun h => this.2 (by omega)⟩

open Classical in
omit [FiniteDimensional ℝ V] in
theorem card_up (U : Submodule ℝ V) (p q : ℤ) : (G.Lin U (p + G.h) (q + G.h)).card = (G.Lin U p q).card := by
  refine card_bij' (fun z _ => (z.1.image (up (-G.h)), z.2.image (up (-G.h)))) (fun z _ => (z.1.image (up G.h), z.2.image (up G.h))) ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_Lin] at hz ⊢
    have := good_up (G := G) (-G.h) (fun x hx => by rw [← G.neg_mem]; simpa using hx) hz.1
    simp only [add_neg_cancel_right] at this
    exact ⟨this.1, this.2.trans hz.2⟩
  · intro z hz
    rw [mem_Lin] at hz ⊢
    have := good_up (G := G) G.h (fun x hx => by rw [G.neg_mem, neg_neg]; exact hx) hz.1
    exact ⟨this.1, this.2.trans hz.2⟩
  · intro z _; simp only [image_image, Function.comp_def, up_dn, image_id']
  · intro z _; simp only [image_image, Function.comp_def, dn_up, image_id']

open Classical in

theorem lin_poly : ∀ (k : ℕ) (U : Submodule ℝ V), Module.finrank ℝ U = k → ∀ p q0, EvPoly G.h (fun q => ((G.Lin U p q).card : ℝ)) q0 (p + Module.finrank ℝ U * G.h) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U hU p q0
    have hh : (0 : ℤ) < G.h := by exact_mod_cast G.hpos
    refine EvPoly.of_diff hh ?_
    let F : Finset (ℤ × V) → Finset (ℤ × V) → ℝ := fun C D => if ∃ x ∈ C ∪ D, x.1 < p + G.h then 1 else 0
    have h1 := first_poly (G := G) (U := U) (fun U' hU' => ih _ (by omega) U' rfl) (fun _ C D => F C D) (p := p) (r := p + G.h)
      (fun s C D hg hne => by
        have : ∃ x ∈ C ∪ D, x.1 < p + G.h := by by_contra hcon; exact hne (if_neg hcon)
        obtain ⟨x, hx, -⟩ := this
        rcases mem_union.1 hx with hx | hx
        · exact ⟨x, hx⟩
        · exact hg.nonempty ⟨x, hx⟩) (q0 + G.h) (by omega)
    have h2 : EvPoly G.h (fun q => ∑ z ∈ G.Lin U p q, F z.1 z.2) (q0 + G.h) (p + G.h + Module.finrank ℝ U * G.h) := by
      refine h1.congr fun q _ => first_sum (r := p + G.h) (fun _ C D => F C D) F fun z hz s hs _ _ => ?_
      simp only [F]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨x, hx, hlt⟩
        refine ⟨x, ?_, hlt⟩
        rcases mem_union.1 hx with hx | hx
        · exact mem_union_left _ (mem_lo.1 hx).1
        · exact mem_union_right _ (mem_lo.1 hx).1
      · rintro ⟨x, hx, hlt⟩
        refine ⟨x, ?_, hlt⟩
        rcases mem_union.1 hx with hx | hx
        · exact mem_union_left _ (mem_lo.2 ⟨hx, by omega⟩)
        · exact mem_union_right _ (mem_lo.2 ⟨hx, by omega⟩)
    have h3 : ∀ q, ((G.Lin U p (q + G.h)).card : ℝ) - ((G.Lin U p q).card : ℝ) = ∑ z ∈ G.Lin U p (q + G.h), F z.1 z.2 := by
      intro q
      rw [← card_up U p q]
      have e : G.Lin U (p + G.h) (q + G.h) = (G.Lin U p (q + G.h)).filter fun z => ¬ ∃ x ∈ z.1 ∪ z.2, x.1 < p + G.h := by
        ext z
        rw [mem_filter, mem_Lin, mem_Lin]
        constructor
        · rintro ⟨hg, hs⟩
          have w : G.Pls (p + G.h) (q + G.h) ⊆ G.Pls p (q + G.h) := fun x hx => by rw [mem_Pls] at hx ⊢; exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩
          refine ⟨⟨⟨hg.subC.trans w, hg.subD.trans w, hg.exC, hg.exD, hg.lk, hg.span⟩, hs⟩, ?_⟩
          rintro ⟨x, hx, hlt⟩
          have := (G.mem_Pls.1 (union_subset hg.subC hg.subD hx)).1.1
          omega
        · rintro ⟨⟨hg, hs⟩, hn⟩
          push Not at hn
          refine ⟨⟨fun x hx => ?_, fun x hx => ?_, hg.exC, hg.exD, hg.lk, hg.span⟩, hs⟩
          · have := G.mem_Pls.1 (hg.subC hx); exact G.mem_Pls.2 ⟨⟨hn x (mem_union_left _ hx), this.1.2⟩, this.2⟩
          · have := G.mem_Pls.1 (hg.subD hx); exact G.mem_Pls.2 ⟨⟨hn x (mem_union_right _ hx), this.1.2⟩, this.2⟩
      rw [e, ← card_filter_add_card_filter_not (s := G.Lin U p (q + G.h)) (fun z => ∃ x ∈ z.1 ∪ z.2, x.1 < p + G.h)]
      simp only [F, sum_boole]
      push_cast; ring
    obtain ⟨P, hP⟩ := h2
    refine ⟨P, fun m hm => ?_⟩
    simp only
    rw [h3, show q0 + m * (G.h : ℤ) + G.h = q0 + G.h + m * G.h by ring]
    exact hP m (by linarith)

end Frames
end FUSSROOT

namespace FUSSROOT
open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN Finset

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Geo
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "gg" => SGINST.cox cs χ

variable (hM : IsIrreducible M)
local notation "GG" => SGINST.gal cs χ hM

/-- the frames of `W`: the places `(t, d)` of the Fuss complexes and the form `E(x, y) = 2 ⟨d_x, l_y⟩` -/
noncomputable def frm : Frames (B →₀ ℝ) where
  E := (GG).B.compl₂ (GG).X
  pos := by
    intro v hv
    rw [LinearMap.compl₂_apply] at hv
    by_contra hne
    have h1 := (GG).euler v v
    have h2 : (GG).B v v = (GG).B v ((GG).X v - (GG).c ((GG).X v)) := by rw [(GG).X_sub]
    rw [map_sub, h1, (GG).symm ((GG).X v) v, hv] at h2
    rw [B_eq] at h2
    have := F16.Glue.geometricForm_pos cs v hne
    linarith
  h := χ.order
  hpos := by have := two_le_ord cs χ hM; omega
  Fr := (GG).Fr
  ne := fun {t a} ha h0 => by
    have := (GG).norm ha
    rw [h0, map_zero] at this; norm_num at this
  neg_mem := (GG).neg_mem

local notation "FF" => frm cs χ hM

theorem frm_E (x y : V) : (FF).E x y = 2 * M.geometricForm x (xv χ y) := rfl
theorem frm_h : (FF).h = χ.order := rfl

theorem E_iff (x y : ℤ × V) : (FF).E x.2 y.2 = 0 ↔ M.geometricForm x.2 (lw χ y) = 0 := by
  rw [frm_E]; unfold lw; constructor <;> intro h <;> linarith

theorem mem_pl {p q : ℤ} {x : ℤ × V} : x ∈ (FF).Pls p q ↔ (p ≤ x.1 ∧ x.1 < q) ∧ IsPl cs χ x := by
  rw [Frames.mem_Pls, fr_iff cs χ hM]; rfl

include hM in
/-- `E` and the shift: `E(sh a, b)` against `E(b, a)` -/
theorem E_sh (m : ℕ) (a b : ℤ × V) : M.geometricForm b.2 (lw χ (sh cs χ m 1 a)) = 0 ↔ M.geometricForm a.2 (lw χ b) = 0 := by
  rw [lw_sh cs χ hM, map_smul, zpow_one, zpow_one]
  have h := f_eu cs χ hM b.2 a.2
  change M.geometricForm b.2 (ρ cs gg (lw χ a)) = -M.geometricForm a.2 (lw χ b) at h
  rw [h, smul_eq_mul, mul_eq_zero, neg_eq_zero]
  exact or_iff_right (eps_ne m)

include hM in
theorem E_sh2 (m : ℕ) (k : ℤ) (a b : ℤ × V) : M.geometricForm (sh cs χ m k a).2 (lw χ (sh cs χ m k b)) = M.geometricForm a.2 (lw χ b) := by
  rw [lw_sh cs χ hM, map_smul]
  change _ • M.geometricForm ((((-1 : ℝ) ^ m) ^ k) • ρ cs (gg ^ k) a.2) _ = _
  rw [map_smul, LinearMap.smul_apply, smul_smul, eps_zz, one_smul, F16.Glue.geometricForm_geometricRepresentation]

include hM in
/-- **the group element of a slide**: `u` fixes each vector orthogonal to the roots of `C`, and `u g l_x = l_x` for `x` in `C` -/
theorem slide_el (C : Finset (ℤ × V)) : (∀ x ∈ C, IsPl cs χ x) → (∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → M.geometricForm x.2 (lw χ y) = 0) →
    ∃ u : W, (∀ v, (∀ x ∈ C, M.geometricForm x.2 v = 0) → ρ cs u v = v) ∧ ∀ x ∈ C, ρ cs u (ρ cs gg (lw χ x)) = lw χ x := by
  classical
  induction C using Finset.induction_on_min_value (fun x : ℤ × V => x.1) with
  | empty => exact fun _ _ => ⟨1, fun v _ => rone cs v, fun x hx => absurd hx (notMem_empty x)⟩
  | insert a s ha hmin ih =>
    intro hP hE
    obtain ⟨u, h1, h2⟩ := ih (fun x hx => hP x (mem_insert_of_mem hx)) (fun x hx y hy => hE x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    have haP := hP a (mem_insert_self _ _)
    obtain ⟨r, hr⟩ := refl_el cs χ hM ((fr_iff cs χ hM).1 haP)
    have hE' : ∀ x ∈ s, M.geometricForm a.2 (lw χ x) = 0 := fun x hx => hE a (mem_insert_self _ _) x (mem_insert_of_mem hx) (fun e => ha (e ▸ hx)) (hmin x hx)
    refine ⟨r * u, fun v hv => ?_, fun x hx => ?_⟩
    · rw [rmul, h1 v fun x hx => hv x (mem_insert_of_mem hx), hr, B_eq, hv a (mem_insert_self _ _), mul_zero, zero_smul, sub_zero]
    · rw [rmul]
      rcases mem_insert.1 hx with rfl | hx
      · rw [h1 _ fun y hy => ?_]
        · have h4 : (GG).B x.2 (ρ cs gg (lw χ x)) = -1 := by
            have := (GG).euler x.2 x.2
            rw [(GG).wt_self ((fr_iff cs χ hM).1 haP)] at this
            exact this
          rw [hr, h4, neg_one_smul, sub_neg_eq_add]
          have := (GG).X_sub x.2
          change lw χ x - ρ cs gg (lw χ x) = x.2 at this
          rw [← this]; abel
        · have h := f_eu cs χ hM y.2 x.2
          change M.geometricForm y.2 (ρ cs gg (lw χ x)) = -M.geometricForm x.2 (lw χ y) at h
          rw [h, hE' y hy, neg_zero]
      · rw [h2 x hx, hr, B_eq, hE' x hx, mul_zero, zero_smul, sub_zero]

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : Mdl cs χ m vt)

/-- the vertices `[x; g l_x]`, `x` in `C` -/
noncomputable def fac (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (g : W) (C : Finset (ℤ × (B →₀ ℝ))) : Finset (FUSS.FussVtx B) :=
  C.image fun x => vt x (ρ cs g (lw χ x))

theorem mem_fac {g : W} {C : Finset (ℤ × V)} {v : FUSS.FussVtx B} : v ∈ fac cs χ vt g C ↔ ∃ x ∈ C, vt x (ρ cs g (lw χ x)) = v := mem_image

theorem sh_fst (k : ℤ) (x : ℤ × V) : (sh cs χ m k x).1 = x.1 + k * per χ m := rfl

theorem sh_zero (x : ℤ × V) : sh cs χ m 0 x = x := by
  unfold sh; rw [zero_mul, add_zero, zpow_zero, zpow_zero, one_smul, rone]

include hV in
/-- two places of one window with the same vertex are equal -/
theorem win_eq {x y : ℤ × V} {s : ℤ} (hx : IsPl cs χ x) (hy : IsPl cs χ y) (h1 : s ≤ x.1) (h2 : x.1 < s + per χ m) (h3 : s ≤ y.1) (h4 : y.1 < s + per χ m) {g g' : W}
    (h : vt x (ρ cs g (lw χ x)) = vt y (ρ cs g' (lw χ y))) : y = x ∧ ρ cs g' (lw χ x) = ρ cs g (lw χ x) := by
  obtain ⟨k, e1, e2⟩ := (hV.eqv x y hx hy g g').1 h
  dsimp only at e1 e2
  have e3 : y.1 = x.1 + k * per χ m := by rw [e1]; rfl
  have hp := per_pos cs χ m
  have hk : k = 0 := by
    rcases lt_trichotomy k 0 with h0 | h0 | h0
    · nlinarith
    · exact h0
    · nlinarith
  subst hk
  rw [sh_zero] at e1
  subst e1
  rw [zpow_zero, one_smul] at e2
  exact ⟨rfl, e2⟩

include hM in
theorem xv_span {f f' : V →ₗ[ℝ] V} {C : Finset (ℤ × V)} (hC : Frames.sp C = ⊤) (h : ∀ x ∈ C, f (lw χ x) = f' (lw χ x)) : f = f' := by
  have h1 : Frames.sp C ≤ LinearMap.eqLocus (f ∘ₗ (GG).X) (f' ∘ₗ (GG).X) := Frames.sp_le fun x hx => h x hx
  rw [hC] at h1
  refine LinearMap.ext fun v => ?_
  have h2 : f ((GG).X (v - (GG).c v)) = f' ((GG).X (v - (GG).c v)) := h1 (Submodule.mem_top (x := v - (GG).c v))
  rwa [map_sub, (GG).cX, (GG).X_sub] at h2

include hV in
/-- the pair `(g, C)` is determined by the vertices and the window -/
theorem fac_inj {s : ℤ} {C C' : Finset (ℤ × V)} {g g' : W} (h1 : C ⊆ (FF).Pls s (s + per χ m)) (h2 : C' ⊆ (FF).Pls s (s + per χ m)) (hC : Frames.sp C = ⊤)
    (h : fac cs χ vt g C = fac cs χ vt g' C') : C = C' ∧ g = g' := by
  have key : ∀ x ∈ C, x ∈ C' ∧ ρ cs g' (lw χ x) = ρ cs g (lw χ x) := fun x hx => by
    have h3 : vt x (ρ cs g (lw χ x)) ∈ fac cs χ vt g' C' := h ▸ (mem_fac cs χ).2 ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := (mem_fac cs χ).1 h3
    have a1 := (mem_pl cs χ hM).1 (h1 hx)
    have a2 := (mem_pl cs χ hM).1 (h2 hy)
    obtain ⟨rfl, e2⟩ := win_eq cs χ hV a1.2 a2.2 a1.1.1 a1.1.2 a2.1.1 a2.1.2 he.symm
    exact ⟨hy, e2⟩
  have hg : g = g' := by
    apply F16.Glue.geometricRepresentation_injective cs
    exact (xv_span cs χ hM hC fun x hx => (key x hx).2).symm
  refine ⟨Subset.antisymm (fun x hx => (key x hx).1) fun y hy => ?_, hg⟩
  have h3 : vt y (ρ cs g' (lw χ y)) ∈ fac cs χ vt g C := h ▸ (mem_fac cs χ).2 ⟨y, hy, rfl⟩
  obtain ⟨x, hx, he⟩ := (mem_fac cs χ).1 h3
  have a1 := (mem_pl cs χ hM).1 (h1 hx)
  have a2 := (mem_pl cs χ hM).1 (h2 hy)
  obtain ⟨rfl, -⟩ := win_eq cs χ hV a1.2 a2.2 a1.1.1 a1.1.2 a2.1.1 a2.1.2 he
  exact hx

/-- `Rep s A A'`: the pair `(A, A')` comes from a linear pair in the window `[s, s + L)` -/
def Rep (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (s : ℤ) (A A' : Finset (FUSS.FussVtx B)) : Prop :=
  ∃ g : W, ∃ z ∈ (FF).Lin ⊤ s (s + per χ m), A = fac cs χ vt g z.1 ∧ A' = fac cs χ vt g z.2

include hV in
/-- a full (c1) set in a window gives a facet -/
theorem fa_of {s : ℤ} {C : Finset (ℤ × V)} (g : W) (h1 : C ⊆ (FF).Pls s (s + per χ m)) (h2 : (FF).Ex C) (h3 : Frames.sp C = ⊤) : Fa cs χ m (fac cs χ vt g C) := by
  constructor
  · refine hV.win C s g (fun x hx => ?_) fun x hx y hy hne hle => (E_iff cs χ hM x y).1 (h2 x hx y hy hne hle)
    have := (mem_pl cs χ hM).1 (h1 hx); exact ⟨this.2, this.1.1, this.1.2⟩
  · unfold fac
    rw [card_image_of_injOn, Frames.card_eq h2 fun x hx => (FF).ne ((FF).mem_Pls.1 (h1 hx)).2, h3, finrank_top, Module.finrank_finsupp_self]
    intro x hx y hy h
    have a1 := (mem_pl cs χ hM).1 (h1 hx)
    have a2 := (mem_pl cs χ hM).1 (h1 hy)
    exact (win_eq cs χ hV a1.2 a2.2 a1.1.1 a1.1.2 a2.1.1 a2.1.2 h).1.symm

include hV in
/-- a linear pair in a window gives a linked pair of facets -/
theorem pr_of {s : ℤ} {z : Finset (ℤ × V) × Finset (ℤ × V)} (g : W) (hz : z ∈ (FF).Lin ⊤ s (s + per χ m)) : Pr cs χ m vt (fac cs χ vt g z.1) (fac cs χ vt g z.2) := by
  obtain ⟨hg, hs⟩ := Frames.mem_Lin.1 hz
  refine ⟨fa_of cs χ hM hV g hg.subC hg.exC hs, fa_of cs χ hM hV g hg.subD hg.exD (hg.span ▸ hs), fun v hv v' hv' => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (mem_fac cs χ).1 hv
  obtain ⟨b, hb, rfl⟩ := (mem_fac cs χ).1 hv'
  have a1 := (mem_pl cs χ hM).1 (hg.subC ha)
  have a2 := (mem_pl cs χ hM).1 (hg.subD hb)
  have hl := hg.lk a ha b hb
  rcases le_or_gt a.1 b.1 with h | h
  · refine ⟨a, b, g, a1.2, a2.2, by omega, by omega, ?_, rfl, rfl⟩
    by_cases h5 : b.1 - a.1 ≤ χ.order
    · exact Or.inl h5
    · exact Or.inr ((E_iff cs χ hM a b).1 (hl.2 (by rw [frm_h]; omega)))
  · exact wrap cs χ hM hV a2.2 a1.2 (by omega) (by omega) ((E_iff cs χ hM b a).1 (hl.1 h)) g

open Classical in
include hV in
/-- **the slide**: a linear pair in `[p, p + L)` that is cut at `s` gives the same pair of facets from the window `[s, s + L)` -/
theorem slide {p s : ℤ} (hps : p ≤ s) (hsp : s ≤ p + per χ m) {z : Finset (ℤ × V) × Finset (ℤ × V)} (hz : z ∈ (FF).Lin ⊤ p (p + per χ m)) (hc : (FF).Cut s z.1 z.2) (g : W) :
    Rep cs χ hM m vt s (fac cs χ vt g z.1) (fac cs χ vt g z.2) := by
  obtain ⟨C, D⟩ := z
  obtain ⟨hg, hs⟩ := Frames.mem_Lin.1 hz
  dsimp only at hg hs hc ⊢
  obtain ⟨g1, g2, g3⟩ := Frames.split_fwd hg hc
  have pC := fun x (hx : x ∈ C) => (mem_pl cs χ hM).1 (hg.subC hx)
  have pD := fun x (hx : x ∈ D) => (mem_pl cs χ hM).1 (hg.subD hx)
  obtain ⟨u, u1, u2⟩ := slide_el cs χ hM (Frames.lo s C) (fun x hx => (pC x (Frames.mem_lo.1 hx).1).2)
    (fun x hx y hy hne hle => (E_iff cs χ hM x y).1 (g1.exC x hx y hy hne hle))
  -- `u g l_x = l_x` on the span
  have u3 : ∀ x ∈ Frames.lo s D, ρ cs u (ρ cs gg (lw χ x)) = lw χ x := fun x hx => by
    have h1 : Frames.sp (Frames.lo s C) ≤ LinearMap.eqLocus (ρ cs u ∘ₗ ρ cs gg ∘ₗ (GG).X) (GG).X := Frames.sp_le fun y hy => u2 y hy
    exact h1 (by rw [g1.span]; exact Frames.snd_mem_sp hx)
  have key : ∀ x ∈ Frames.sp (Frames.lo s C), ∀ y ∈ Frames.sp (Frames.hi s C), (FF).E x y = 0 := fun x hx y hy => by rw [g3] at hy; exact hy.2 x hx
  have u4 : ∀ x ∈ Frames.hi s C, ρ cs u (lw χ x) = lw χ x := fun x hx => u1 _ fun a ha => (E_iff cs χ hM a x).1 (key _ (Frames.snd_mem_sp ha) _ (Frames.snd_mem_sp hx))
  have u5 : ∀ x ∈ Frames.hi s D, ρ cs u (lw χ x) = lw χ x := fun x hx => u1 _ fun a ha => (E_iff cs χ hM a x).1
    (key _ (Frames.snd_mem_sp ha) _ (by rw [g2.span]; exact Frames.snd_mem_sp hx))
  -- the general statement for one set
  have one : ∀ X : Finset (ℤ × V), X ⊆ (FF).Pls p (p + per χ m) → (FF).Ex X → Frames.sp X = ⊤ → (∀ x ∈ Frames.lo s X, ρ cs u (ρ cs gg (lw χ x)) = lw χ x) →
      (∀ x ∈ Frames.hi s X, ρ cs u (lw χ x) = lw χ x) →
      Frames.hi s X ∪ (Frames.lo s X).image (sh cs χ m 1) ⊆ (FF).Pls s (s + per χ m) ∧ (FF).Ex (Frames.hi s X ∪ (Frames.lo s X).image (sh cs χ m 1)) ∧
      Frames.sp (Frames.hi s X ∪ (Frames.lo s X).image (sh cs χ m 1)) = ⊤ ∧ fac cs χ vt g X = fac cs χ vt (g * u) (Frames.hi s X ∪ (Frames.lo s X).image (sh cs χ m 1)) := by
    intro X hX hE hsX v1 v2
    have pX := fun x (hx : x ∈ X) => (mem_pl cs χ hM).1 (hX hx)
    have c1 : Frames.hi s X ∪ (Frames.lo s X).image (sh cs χ m 1) ⊆ (FF).Pls s (s + per χ m) := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · have h1 := Frames.mem_hi.1 hx; have h2 := pX x h1.1
        exact (mem_pl cs χ hM).2 ⟨⟨h1.2, by omega⟩, h2.2⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        have h1 := Frames.mem_lo.1 hy; have h2 := pX y h1.1
        refine (mem_pl cs χ hM).2 ⟨?_, sh_pl cs χ hM h2.2 1⟩
        rw [sh_fst]; constructor <;> linarith [h2.1.1, h2.1.2]
    have c2 : (FF).Ex (Frames.hi s X ∪ (Frames.lo s X).image (sh cs χ m 1)) := by
      intro x hx y hy hne hle
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hE x (Frames.mem_hi.1 hx).1 y (Frames.mem_hi.1 hy).1 hne hle
      · obtain ⟨y, hy', rfl⟩ := mem_image.1 hy
        rw [E_iff, E_sh cs χ hM]
        have h1 := Frames.mem_hi.1 hx; have h2 := Frames.mem_lo.1 hy'
        exact (E_iff cs χ hM y x).1 (hE y h2.1 x h1.1 (fun e => by rw [e] at h2; omega) (by omega))
      · obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
        have h1 := Frames.mem_hi.1 hy; have h2 := pX x (Frames.mem_lo.1 hx').1; have h3 := pX y h1.1
        rw [sh_fst] at hle; linarith [h2.1.1, h3.1.2]
      · obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
        obtain ⟨y, hy', rfl⟩ := mem_image.1 hy
        rw [E_iff, E_sh2 cs χ hM]
        rw [sh_fst, sh_fst] at hle
        exact (E_iff cs χ hM x y).1 (hE x (Frames.mem_lo.1 hx').1 y (Frames.mem_lo.1 hy').1 (fun e => hne (by rw [e])) (by linarith))
    have shinj : Set.InjOn (sh cs χ m 1) (Frames.lo s X : Set (ℤ × V)) := fun x _ y _ e => by
      have e1 := congrArg Prod.fst e
      rw [sh_fst, sh_fst] at e1
      have e2 := congrArg Prod.snd e
      change _ • ρ cs _ x.2 = _ • ρ cs _ y.2 at e2
      have e3 := smul_right_injective _ (zpow_ne_zero 1 (eps_ne m)) e2
      refine Prod.ext (by linarith) ?_
      rw [← rinv cs (gg ^ (1 : ℤ)) x.2, e3, rinv]
    have c3 : (Frames.hi s X ∪ (Frames.lo s X).image (sh cs χ m 1)).card = X.card := by
      rw [card_union_of_disjoint, card_image_of_injOn shinj, add_comm, ← card_union_of_disjoint, Frames.lo_union_hi]
      · exact disjoint_left.2 fun x h1 h2 => by have := (Frames.mem_lo.1 h1).2; have := (Frames.mem_hi.1 h2).2; omega
      · refine disjoint_left.2 fun x h1 h2 => ?_
        obtain ⟨y, hy, rfl⟩ := mem_image.1 h2
        have h3 := pX _ (Frames.mem_hi.1 h1).1; have h4 := pX y (Frames.mem_lo.1 hy).1
        rw [sh_fst] at h3; linarith [h3.1.2, h4.1.1]
    have nz : ∀ {p q : ℤ} {X : Finset (ℤ × V)}, X ⊆ (FF).Pls p q → ∀ x ∈ X, x.2 ≠ 0 := fun h x hx => (FF).ne ((FF).mem_Pls.1 (h hx)).2
    refine ⟨c1, c2, ?_, ?_⟩
    · apply Submodule.eq_top_of_finrank_eq
      rw [← Frames.card_eq c2 (nz c1), c3, Frames.card_eq hE (nz hX), hsX, finrank_top]
    · unfold fac
      rw [image_union, image_image]
      conv_lhs => rw [← Frames.lo_union_hi s X, image_union, union_comm]
      congr 1
      · exact image_congr fun x hx => by rw [rmul, v2 x hx]
      · refine image_congr fun x hx => ?_
        refine vt_sh cs χ hM hV (pX x (Frames.mem_lo.1 hx).1).2 g (g * u) 1 ?_
        rw [zpow_one, rmul, v1 x hx]
  obtain ⟨c1, c2, c3, c4⟩ := one C hg.subC hg.exC hs u2 u4
  obtain ⟨d1, d2, d3, d4⟩ := one D hg.subD hg.exD (hg.span ▸ hs) u3 u5
  refine ⟨g * u, (_, _), Frames.mem_Lin.2 ⟨⟨c1, d1, c2, d2, ?_, c3.trans d3.symm⟩, c3⟩, c4, d4⟩
  intro a ha b hb
  dsimp only at ha hb
  rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
  · exact hg.lk a (Frames.mem_hi.1 ha).1 b (Frames.mem_hi.1 hb).1
  · obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
    have h1 := Frames.mem_hi.1 ha; have h2 := Frames.mem_lo.1 hb'; have h3 := pC a h1.1; have h4 := pD b h2.1
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · rw [sh_fst] at h; linarith [h3.1.2, h4.1.1]
    · rw [E_iff, E_sh cs χ hM]
      exact (E_iff cs χ hM b a).1 ((hg.lk a h1.1 b h2.1).1 (by omega))
  · obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
    have h1 := Frames.mem_lo.1 ha'; have h2 := Frames.mem_hi.1 hb; have h3 := pC a h1.1; have h4 := pD b h2.1
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · rw [E_iff, E_sh cs χ hM]
      exact (E_iff cs χ hM a b).1 (hc a h1.1 b h2.1 h1.2 h2.2)
    · rw [sh_fst, frm_h] at h; have : (0 : ℤ) ≤ χ.order := by positivity
      linarith [h3.1.1, h4.1.2]
  · obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
    have h := hg.lk a (Frames.mem_lo.1 ha').1 b (Frames.mem_lo.1 hb').1
    rw [E_iff, E_iff, E_sh2 cs χ hM, E_sh2 cs χ hM, sh_fst, sh_fst]
    rw [E_iff, E_iff] at h
    exact ⟨fun h1 => h.1 (by linarith), fun h1 => h.2 (by linarith)⟩

include hV in
/-- conversely, if the pair of facets of a linear pair in `[p, p + L)` comes from the window `[s, s + L)`, the linear pair is cut at `s` -/
theorem cut_of {p s : ℤ} (hps : p ≤ s) (hsp : s ≤ p + per χ m) {z : Finset (ℤ × V) × Finset (ℤ × V)} (hz : z ∈ (FF).Lin ⊤ p (p + per χ m)) {g : W}
    (h : Rep cs χ hM m vt s (fac cs χ vt g z.1) (fac cs χ vt g z.2)) : (FF).Cut s z.1 z.2 := by
  obtain ⟨g', z', hz', e1, e2⟩ := h
  have hg := (Frames.mem_Lin.1 hz).1
  have hg' := (Frames.mem_Lin.1 hz').1
  intro a ha b hb h1 h2
  have pa := (mem_pl cs χ hM).1 (hg.subC ha)
  have pb := (mem_pl cs χ hM).1 (hg.subD hb)
  obtain ⟨a', ha', ea⟩ := (mem_fac cs χ).1 (e1 ▸ (mem_fac cs χ).2 ⟨a, ha, rfl⟩ : vt a (ρ cs g (lw χ a)) ∈ fac cs χ vt g' z'.1)
  obtain ⟨b', hb', eb⟩ := (mem_fac cs χ).1 (e2 ▸ (mem_fac cs χ).2 ⟨b, hb, rfl⟩ : vt b (ρ cs g (lw χ b)) ∈ fac cs χ vt g' z'.2)
  have pa' := (mem_pl cs χ hM).1 (hg'.subC ha')
  have pb' := (mem_pl cs χ hM).1 (hg'.subD hb')
  obtain ⟨k, k1, -⟩ := (hV.eqv a a' pa.2 pa'.2 g g').1 ea.symm
  obtain ⟨j, j1, -⟩ := (hV.eqv b b' pb.2 pb'.2 g g').1 eb.symm
  dsimp only at k1 j1
  have k2 : a'.1 = a.1 + k * per χ m := by rw [k1]; rfl
  have j2 : b'.1 = b.1 + j * per χ m := by rw [j1]; rfl
  have hp := per_pos cs χ m
  have hk : k = 1 := by
    have h3 : 0 < k := by by_contra hcon; push Not at hcon; nlinarith [pa'.1.1]
    have h4 : k < 2 := by by_contra hcon; push Not at hcon; nlinarith [pa'.1.2, pa.1.1]
    omega
  have hj : j = 0 := by
    have h3 : -1 < j := by by_contra hcon; push Not at hcon; nlinarith [pb'.1.1, pb.1.2]
    have h4 : j < 1 := by by_contra hcon; push Not at hcon; nlinarith [pb'.1.2]
    omega
  subst hk hj
  rw [sh_zero] at j1
  subst j1
  have h5 := (hg'.lk a' ha' b' hb').1 (by linarith [pb.1.2, pa.1.1])
  rw [k1, E_iff, E_sh cs χ hM] at h5
  exact (E_iff cs χ hM a b').2 h5

end Geo
end FUSSROOT

namespace FUSSROOT
open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN Finset

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Geo
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "gg" => SGINST.cox cs χ

variable (hM : IsIrreducible M)
local notation "GG" => SGINST.gal cs χ hM
local notation "FF" => frm cs χ hM

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : Mdl cs χ m vt)

theorem nz {p q : ℤ} {X : Finset (ℤ × V)} (h : X ⊆ (FF).Pls p q) : ∀ x ∈ X, x.2 ≠ 0 := fun x hx => (FF).ne ((FF).mem_Pls.1 (h hx)).2

/-- a full (c1) set in a window, paired with itself, is a linear pair -/
theorem self_lin {s q : ℤ} {C : Finset (ℤ × V)} (h1 : C ⊆ (FF).Pls s q) (h2 : (FF).Ex C) (h3 : Frames.sp C = ⊤) : (C, C) ∈ (FF).Lin ⊤ s q := by
  refine Frames.mem_Lin.2 ⟨⟨h1, h1, h2, h2, fun a ha b hb => ⟨fun h => ?_, fun h => ?_⟩, rfl⟩, h3⟩
  · exact h2 b hb a ha (fun e => by rw [e] at h; omega) h.le
  · refine h2 a ha b hb (fun e => by rw [e] at h; omega) (by omega)

include hV in
/-- a facet in the window `[s, s + L)`, `0 ≤ s ≤ L` -/
theorem facet_win {A : Finset (FUSS.FussVtx B)} (hA : Fa cs χ m A) {s : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ per χ m) :
    ∃ g : W, ∃ C : Finset (ℤ × V), C ⊆ (FF).Pls s (s + per χ m) ∧ (FF).Ex C ∧ Frames.sp C = ⊤ ∧ A = fac cs χ vt g C := by
  classical
  obtain ⟨x, u, hx, rfl⟩ := (hV.full A).1 hA
  have c1 : (univ.image x : Finset (ℤ × V)) ⊆ (FF).Pls 0 (0 + per χ m) := fun y hy => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    have := hx.lbl i
    exact (mem_pl cs χ hM).2 ⟨⟨this.2.1, by rw [zero_add]; exact this.2.2⟩, this.1⟩
  have c2 : (FF).Ex (univ.image x) := by
    intro y hy z hz hne hle
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy; obtain ⟨j, -, rfl⟩ := mem_image.1 hz
    exact (E_iff cs χ hM _ _).2 (lpr cs χ hx (fun e => hne (by rw [e])) hle)
  have c3 : Frames.sp (univ.image x) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Frames.card_eq c2 (nz cs χ hM c1), card_image_of_injective _ hx.inj, card_univ, Module.finrank_finsupp_self]
  have hz := self_lin cs χ hM c1 c2 c3
  have hcut : (FF).Cut s (univ.image x) (univ.image x) := fun a ha b hb h2 h3 => c2 a ha b hb (fun e => by rw [e] at h2; omega) (by omega)
  obtain ⟨g', z', hz', e1, -⟩ := slide cs χ hM hV h0 (by rw [zero_add]; exact h1) hz hcut u
  have hg' := Frames.mem_Lin.1 hz'
  refine ⟨g', z'.1, hg'.1.subC, hg'.1.exC, hg'.2, ?_⟩
  rw [← e1]; unfold fac; rw [image_image]; rfl

include hM hV in
/-- the linking relation of two vertices, for given lifts -/
theorem LK_nf {a b : ℤ × V} (ha : IsPl cs χ a) (hb : IsPl cs χ b) {g g' : W} (h : LK cs χ m vt (vt a (ρ cs g (lw χ a))) (vt b (ρ cs g' (lw χ b)))) :
    ∃ (j : ℤ) (w : W), 0 ≤ b.1 + j * per χ m - a.1 ∧ b.1 + j * per χ m - a.1 < per χ m ∧
      (b.1 + j * per χ m - a.1 ≤ χ.order ∨ M.geometricForm a.2 (lw χ (sh cs χ m j b)) = 0) ∧
      ρ cs w (lw χ a) = ρ cs g (lw χ a) ∧ ρ cs w (ρ cs (gg ^ j) (lw χ b)) = ρ cs g' (lw χ b) := by
  obtain ⟨x, x', w, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨k, e1, e2⟩ := (hV.eqv a x ha h1 g w).1 h6
  obtain ⟨k', e3, e4⟩ := (hV.eqv b x' hb h2 g' w).1 h7
  dsimp only at e1 e2 e3 e4
  have t1 : x.1 = a.1 + k * per χ m := by rw [e1]; rfl
  have t2 : x'.1 = b.1 + k' * per χ m := by rw [e3]; rfl
  have e5 : x' = sh cs χ m k (sh cs χ m (k' - k) b) := by
    rw [e3]
    refine Prod.ext ?_ ?_
    · rw [sh_fst, sh_fst, sh_fst]; ring
    · change _ • ρ cs _ b.2 = _ • ρ cs _ (_ • ρ cs _ b.2)
      rw [map_smul, smul_smul, ← rmul, ← zpow_add, ← zpow_add₀ (eps_ne m)]
      congr 2 <;> [skip; congr 1] <;> ring_nf
  rw [e1, lw_sh cs χ hM, map_smul] at e2
  rw [e3, lw_sh cs χ hM, map_smul] at e4
  have e2' := smul_right_injective _ (zpow_ne_zero k (eps_ne m)) e2
  have e4' := smul_right_injective _ (zpow_ne_zero k' (eps_ne m)) e4
  have t3 : b.1 + (k' - k) * per χ m - a.1 = x'.1 - x.1 := by rw [t1, t2]; ring
  refine ⟨k' - k, w * gg ^ k, by rw [t3]; exact h3, by rw [t3]; exact h4, ?_, by rw [rmul, e2'], ?_⟩
  · rw [t3]
    refine h5.imp id fun h => ?_
    rw [e5, e1, E_sh2 cs χ hM] at h
    exact h
  · rw [rmul, ← rmul cs (gg ^ k), ← zpow_add, add_sub_cancel, e4']

/-- a vertex at the time `e` -/
def At (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (e : ℤ) (v : FUSS.FussVtx B) : Prop := ∃ x : ℤ × V, IsPl cs χ x ∧ x.1 = e ∧ ∃ g : W, v = vt x (ρ cs g (lw χ x))

include hM hV in
theorem At_sh {e : ℤ} {v : FUSS.FussVtx B} (h : At cs χ m vt e v) (k : ℤ) : At cs χ m vt (e + k * per χ m) v := by
  obtain ⟨x, h1, rfl, g, rfl⟩ := h
  refine ⟨sh cs χ m k x, sh_pl cs χ hM h1 k, rfl, g * (gg ^ k)⁻¹, vt_sh cs χ hM hV h1 g _ k ?_⟩
  rw [rmul, rinv]

include hV in
theorem At_win {e : ℤ} {x : ℤ × V} (hx : IsPl cs χ x) (g : W) (h1 : x.1 - per χ m < e) (h2 : e < x.1 + per χ m) : At cs χ m vt e (vt x (ρ cs g (lw χ x))) ↔ x.1 = e := by
  constructor
  · rintro ⟨y, h3, rfl, g', h4⟩
    rcases le_total x.1 y.1 with h | h
    · rw [(win_eq cs χ hV hx h3 le_rfl (by linarith [per_pos cs χ m]) h h2 h4).1]
    · rw [(win_eq cs χ hV h3 hx le_rfl (by linarith [per_pos cs χ m]) h (by linarith) h4.symm).1]
  · intro h; exact ⟨x, hx, h, g, rfl⟩

include hV in
/-- **a linked pair with no vertex of `A` at the times `s - h, ..., s - 1` comes from the window `[s, s + L)`** -/
theorem rep_of {A A' : Finset (FUSS.FussVtx B)} (h : Pr cs χ m vt A A') {s : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ per χ m)
    (hn : ∀ v ∈ A, ∀ e, s - χ.order ≤ e → e < s → ¬ At cs χ m vt e v) : Rep cs χ hM m vt s A A' := by
  obtain ⟨hA, hA', hl⟩ := h
  obtain ⟨g, C, c1, c2, c3, rfl⟩ := facet_win cs χ hM hV hA h0 h1
  obtain ⟨g', D, d1, d2, d3, rfl⟩ := facet_win cs χ hM hV hA' h0 h1
  have pC := fun x (hx : x ∈ C) => (mem_pl cs χ hM).1 (c1 hx)
  have pD := fun x (hx : x ∈ D) => (mem_pl cs χ hM).1 (d1 hx)
  have hp := per_pos cs χ m
  have key : ∀ a ∈ C, ∀ b ∈ D, ((b.1 < a.1 → (FF).E b.2 a.2 = 0) ∧ (a.1 + (FF).h < b.1 → (FF).E a.2 b.2 = 0)) ∧
      M.geometricForm (ρ cs g (lw χ a)) (ρ cs g' (lw χ b)) = M.geometricForm (lw χ a) (lw χ b) := by
    intro a ha b hb
    have pa := pC a ha
    have pb := pD b hb
    obtain ⟨j, w, j1, j2, j3, j4, j5⟩ := LK_nf cs χ hM hV pa.2 pb.2 (hl _ ((mem_fac cs χ).2 ⟨a, ha, rfl⟩) _ ((mem_fac cs χ).2 ⟨b, hb, rfl⟩))
    rcases le_or_gt a.1 b.1 with hab | hab
    · have hj : j = 0 := by
        have h3 : -1 < j := by by_contra hcon; push Not at hcon; nlinarith [pb.1.2, pa.1.1]
        have h4 : j < 1 := by by_contra hcon; push Not at hcon; nlinarith
        omega
      subst hj
      rw [zpow_zero, rone] at j5
      refine ⟨⟨fun h => by omega, fun h => ?_⟩, by rw [← j4, ← j5, F16.Glue.geometricForm_geometricRepresentation]⟩
      rw [frm_h] at h
      rw [E_iff]
      rw [sh_zero] at j3
      exact j3.resolve_left (by linarith)
    · have hj : j = 1 := by
        have h3 : 0 < j := by by_contra hcon; push Not at hcon; nlinarith
        have h4 : j < 2 := by by_contra hcon; push Not at hcon; nlinarith [pb.1.1, pa.1.2]
        omega
      subst hj
      have h5 : M.geometricForm b.2 (lw χ a) = 0 := by
        refine (E_sh cs χ hM m b a).1 (j3.resolve_left fun h6 => ?_)
        have h7 : At cs χ m vt a.1 (vt a (ρ cs g (lw χ a))) := ⟨a, pa.2, rfl, g, rfl⟩
        exact hn _ ((mem_fac cs χ).2 ⟨a, ha, rfl⟩) _ (by linarith [pb.1.1]) (by linarith [pa.1.2]) (At_sh cs χ hM hV h7 (-1))
      refine ⟨⟨fun _ => (E_iff cs χ hM b a).2 h5, fun h => by rw [frm_h] at h; omega⟩, ?_⟩
      rw [← j4, ← j5, F16.Glue.geometricForm_geometricRepresentation, zpow_one]
      have h6 : ρ cs gg (lw χ b) = lw χ b - b.2 := by
        have := (GG).X_sub b.2
        change lw χ b - ρ cs gg (lw χ b) = b.2 at this
        rw [← this]; abel
      rw [h6, map_sub, F16.Glue.geometricForm_comm (lw χ a) b.2, h5, sub_zero]
  have hg : g = g' := by
    have h2 : ρ cs (g⁻¹ * g') = ρ cs 1 := by
      refine xv_span cs χ hM d3 fun b hb => ?_
      rw [rone]
      have h3 : (M.geometricForm).flip (ρ cs (g⁻¹ * g') (lw χ b)) = (M.geometricForm).flip (lw χ b) := by
        -- agreement on the weights of `C`
        have h4 : Frames.sp C ≤ LinearMap.eqLocus ((M.geometricForm).flip (ρ cs (g⁻¹ * g') (lw χ b)) ∘ₗ (GG).X) ((M.geometricForm).flip (lw χ b) ∘ₗ (GG).X) :=
          Frames.sp_le fun a ha => by
            change M.geometricForm (lw χ a) (ρ cs (g⁻¹ * g') (lw χ b)) = M.geometricForm (lw χ a) (lw χ b)
            rw [← (key a ha b hb).2, ← F16.Glue.geometricForm_geometricRepresentation cs g (lw χ a), rmul, rinv']
        rw [c3] at h4
        refine LinearMap.ext fun v => ?_
        have h5 := h4 (Submodule.mem_top (x := v - (GG).c v))
        change (M.geometricForm).flip _ ((GG).X (v - (GG).c v)) = (M.geometricForm).flip _ ((GG).X (v - (GG).c v)) at h5
        rwa [map_sub, (GG).cX, (GG).X_sub] at h5
      have h4 := LinearMap.congr_fun h3 (ρ cs (g⁻¹ * g') (lw χ b) - lw χ b)
      change M.geometricForm (ρ cs (g⁻¹ * g') (lw χ b) - lw χ b) (ρ cs (g⁻¹ * g') (lw χ b)) = M.geometricForm (ρ cs (g⁻¹ * g') (lw χ b) - lw χ b) (lw χ b) at h4
      rw [← sub_eq_zero, ← map_sub] at h4
      by_contra hne
      exact (F16.Glue.geometricForm_pos cs _ (sub_ne_zero.2 hne)).ne' h4
    exact inv_mul_eq_one.1 (F16.Glue.geometricRepresentation_injective cs h2)
  subst hg
  exact ⟨g, (C, D), Frames.mem_Lin.2 ⟨⟨c1, d1, c2, d2, fun a ha b hb => (key a ha b hb).1, c3.trans d3.symm⟩, c3⟩, rfl, rfl⟩

include hV in
/-- **a cut exists**: among `nh + 1` consecutive times (in `[0, L]`) there is one from which the pair comes -/
theorem ex_rep {A A' : Finset (FUSS.FussVtx B)} (h : Pr cs χ m vt A A') {s0 : ℤ} (h0 : 0 ≤ s0) (h1 : s0 + Fintype.card B * χ.order < per χ m) :
    ∃ s, s0 ≤ s ∧ s ≤ s0 + Fintype.card B * χ.order ∧ Rep cs χ hM m vt s A A' := by
  classical
  by_contra hcon
  push Not at hcon
  have h2 : ∀ s ∈ Icc s0 (s0 + Fintype.card B * χ.order), ∃ q : FUSS.FussVtx B × ℤ, q ∈ A ×ˢ Icc (1 : ℤ) χ.order ∧ At cs χ m vt (s - q.2) q.1 := by
    intro s hs
    rw [mem_Icc] at hs
    by_contra hno
    push Not at hno
    refine hcon s hs.1 hs.2 (rep_of cs χ hM hV h (by omega) (by omega) fun v hv e he1 he2 hat => ?_)
    exact hno (v, s - e) (mem_product.2 ⟨hv, mem_Icc.2 ⟨by omega, by omega⟩⟩) (by simpa using hat)
  have hne : Nonempty (FUSS.FussVtx B × ℤ) := ⟨(h2 s0 (mem_Icc.2 ⟨le_rfl, by linarith [show (0 : ℤ) ≤ Fintype.card B * χ.order by positivity]⟩)).choose⟩
  choose! f hf1 hf2 using h2
  have h3 := card_le_card_of_injOn f hf1 (by
    intro s hs t ht hst
    have a1 := hf2 s hs
    have a2 := hf2 t ht
    rw [mem_coe, mem_Icc] at hs ht
    rw [← hst] at a2
    obtain ⟨x, x1, x2, g, x3⟩ := a1
    have q1 := (mem_Icc.1 (mem_product.1 (hf1 s (mem_Icc.2 hs))).2)
    rw [x3, At_win cs χ hV x1 g (by omega) (by omega)] at a2
    omega)
  rw [card_product, Int.card_Icc, Int.card_Icc, h.1.2] at h3
  have h4 : (s0 + Fintype.card B * χ.order + 1 - s0).toNat = Fintype.card B * χ.order + 1 := by
    rw [show s0 + (Fintype.card B : ℤ) * χ.order + 1 - s0 = ((Fintype.card B * χ.order + 1 : ℕ) : ℤ) by push_cast; ring]; exact Int.toNat_natCast _
  rw [h4, show ((χ.order : ℤ) + 1 - 1).toNat = χ.order by simp] at h3
  omega

end Geo
end FUSSROOT

namespace FUSSROOT
open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN Finset

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-- a sum over one period of a function with `S (e + 2) = S e` -/
theorem two_sum {L : ℕ} (S : ℤ → ℕ) (h2 : ∀ e, S (e + 2) = S e) (hL : ∀ e, S (e + L) = S e) (a : ℤ) : 2 * ∑ i ∈ range L, S (i : ℤ) = L * (S a + S (a + 1)) := by
  have h1 : ∀ e, S (e + 1) + S (e + 1 + 1) = S e + S (e + 1) := fun e => by rw [show e + 1 + 1 = e + 2 by ring, h2, add_comm]
  have h3 : ∀ e : ℤ, S e + S (e + 1) = S 0 + S (0 + 1) := fun e => by
    induction e using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [h1, ih]
    | pred n ih => rw [← ih, ← h1 (-(n : ℤ) - 1), sub_add_cancel]
  have h4 : ∑ i ∈ range L, S ((i : ℤ) + 1) = ∑ i ∈ range L, S (i : ℤ) := by
    have h5 := sum_range_succ (fun i : ℕ => S (i : ℤ)) L
    rw [sum_range_succ'] at h5
    have h6 := hL 0
    rw [zero_add] at h6
    push_cast at h5
    omega
  calc 2 * ∑ i ∈ range L, S (i : ℤ) = ∑ i ∈ range L, (S (i : ℤ) + S ((i : ℤ) + 1)) := by rw [sum_add_distrib, h4, two_mul]
    _ = ∑ _i ∈ range L, (S a + S (a + 1)) := sum_congr rfl fun i _ => by rw [h3 i, h3 a]
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

section Geo
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "gg" => SGINST.cox cs χ
local notation "Vx" => FUSS.FussVtx B

variable (hM : IsIrreducible M)
local notation "GG" => SGINST.gal cs χ hM
local notation "FF" => frm cs χ hM

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : Mdl cs χ m vt)

open Classical in
/-- the linked pairs of facets -/
noncomputable def PP (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) : Finset (Finset Vx × Finset Vx) :=
  (P1OF.cpfL cs χ m ×ˢ P1OF.cpfL cs χ m).filter fun p => Pr cs χ m vt p.1 p.2

theorem mem_PP {p : Finset Vx × Finset Vx} : p ∈ PP cs χ m vt ↔ Pr cs χ m vt p.1 p.2 := by
  classical
  unfold PP
  rw [mem_filter, mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.2.1.1⟩, h⟩⟩

open Classical in
/-- the number of the pairs `((A, A'), v)`, `v` a vertex of `A` at the time `e` -/
noncomputable def SS (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (e : ℤ) : ℕ := ∑ p ∈ PP cs χ m vt, (p.1.filter fun v => At cs χ m vt e v).card

include hM hV in
theorem SS_sum : ∑ i ∈ range (m * χ.order + 2), SS cs χ m vt (i : ℤ) = Fintype.card B * FUSSJ.numLinked cs χ m vt := by
  classical
  unfold SS
  rw [sum_comm]
  have h1 : ∀ p ∈ PP cs χ m vt, ∑ i ∈ range (m * χ.order + 2), (p.1.filter fun v => At cs χ m vt (i : ℤ) v).card = Fintype.card B := by
    intro p hp
    have hA := ((mem_PP cs χ).1 hp).1
    simp_rw [card_filter]
    rw [sum_comm, ← hA.2, card_eq_sum_ones]
    refine sum_congr rfl fun v hv => ?_
    rw [← card_filter, card_eq_one]
    obtain ⟨g, C, c1, c2, c3, e1⟩ := facet_win cs χ hM hV hA le_rfl (per_pos cs χ m).le
    rw [e1] at hv
    obtain ⟨x, hx, rfl⟩ := (mem_fac cs χ).1 hv
    have px := (mem_pl cs χ hM).1 (c1 hx)
    have hL : per χ m = ((m * χ.order + 2 : ℕ) : ℤ) := by unfold per; push_cast; ring
    refine ⟨x.1.toNat, ?_⟩
    ext i
    rw [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨h2, h3⟩
      have := (At_win cs χ hV px.2 g (by omega) (by omega)).1 h3
      omega
    · rintro rfl
      exact ⟨by omega, (At_win cs χ hV px.2 g (by omega) (by omega)).2 (by omega)⟩
  rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]
  rfl

include hM hV in
theorem SS_per (e k : ℤ) : SS cs χ m vt (e + k * per χ m) = SS cs χ m vt e := by
  classical
  unfold SS
  refine sum_congr rfl fun p _ => ?_
  congr 1
  refine filter_congr fun v _ => ⟨fun h => ?_, fun h => At_sh cs χ hM hV h k⟩
  have := At_sh cs χ hM hV h (-k)
  rwa [neg_mul, add_neg_cancel_right] at this

include hM hV in
theorem SS_le (hm : 1 ≤ m) (e : ℤ) : SS cs χ m vt e ≤ SS cs χ m vt (e + χ.order) := by
  classical
  have hvs : ∀ {A : Finset Vx}, Fa cs χ m A → ∀ v ∈ A, v ∈ verts (P1OF.cpfL cs χ m) := fun hA v hv => fa_vert cs χ hM hV hm hA.1 hv
  have him : ∀ {A A' : Finset Vx}, Fa cs χ m A → Fa cs χ m A' → A.image (R3EVEN.fuR χ m) = A'.image (R3EVEN.fuR χ m) → A ⊆ A' := fun hA hA' h v hv => by
    obtain ⟨w, hw, e1⟩ := mem_image.1 (h ▸ mem_image_of_mem _ hv : R3EVEN.fuR χ m v ∈ _)
    rw [R_inj cs χ hM hV hm (hvs hA v hv) (hvs hA' w hw) e1.symm]; exact hw
  unfold SS
  calc ∑ p ∈ PP cs χ m vt, (p.1.filter fun v => At cs χ m vt e v).card
      ≤ ∑ p ∈ PP cs χ m vt, ((p.1.image (R3EVEN.fuR χ m)).filter fun v => At cs χ m vt (e + χ.order) v).card := by
        refine sum_le_sum fun p hp => ?_
        have hA := ((mem_PP cs χ).1 hp).1
        refine card_le_card_of_injOn (R3EVEN.fuR χ m) (fun v hv => ?_) fun v hv w hw h => ?_
        · rw [mem_coe, mem_filter] at hv
          rw [mem_coe, mem_filter]
          obtain ⟨hv, x, h1, rfl, g, rfl⟩ := hv
          exact ⟨mem_image_of_mem _ hv, (x.1 + χ.order, -x.2), up_pl cs χ hM h1, rfl, g, hV.rot x h1 g⟩
        · rw [mem_coe, mem_filter] at hv hw
          exact R_inj cs χ hM hV hm (hvs hA v hv.1) (hvs hA w hw.1) h
    _ = ∑ q ∈ (PP cs χ m vt).image (fun p => (p.1.image (R3EVEN.fuR χ m), p.2.image (R3EVEN.fuR χ m))), (q.1.filter fun v => At cs χ m vt (e + χ.order) v).card := by
        rw [sum_image]
        intro p hp q hq h
        have a1 := (mem_PP cs χ).1 hp; have a2 := (mem_PP cs χ).1 hq
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        exact Prod.ext (Subset.antisymm (him a1.1 a2.1 h1) (him a2.1 a1.1 h1.symm)) (Subset.antisymm (him a1.2.1 a2.2.1 h2) (him a2.2.1 a1.2.1 h2.symm))
    _ ≤ _ := sum_le_sum_of_subset fun q hq => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
        exact (mem_PP cs χ).2 (Pr_R cs χ hM hV hm ((mem_PP cs χ).1 hp))

include hM hV in
theorem SS_two (hm : 1 ≤ m) (e : ℤ) : SS cs χ m vt (e + 2) = SS cs χ m vt e := by
  have h1 : ∀ (k : ℕ) (e : ℤ), SS cs χ m vt e ≤ SS cs χ m vt (e + k * χ.order) := fun k => by
    induction k with
    | zero => intro e; simp
    | succ k ih => intro e; refine (ih e).trans ((SS_le cs χ hM hV hm _).trans (le_of_eq ?_)); congr 1; push_cast; ring
  have h2 : ∀ (k : ℕ) (e : ℤ), SS cs χ m vt (e + k * χ.order) = SS cs χ m vt e := fun k e => by
    refine le_antisymm ?_ (h1 k e)
    refine (h1 (k * (m * χ.order + 1)) (e + k * χ.order)).trans (le_of_eq ?_)
    rw [← SS_per cs χ hM hV e (k * χ.order)]
    congr 1
    unfold per; push_cast; ring
  rw [← h2 m (e + 2), ← SS_per cs χ hM hV e 1]
  congr 1
  unfold per; ring

/-- the number of the places of `C` at the time `e` -/
def cnt (e : ℤ) (C : Finset (ℤ × (B →₀ ℝ))) : ℕ := (C.filter fun x => x.1 = e).card

include hV in
theorem cnt_fac {s e : ℤ} (h1 : s ≤ e) (h2 : e < s + per χ m) {C : Finset (ℤ × V)} (hC : C ⊆ (FF).Pls s (s + per χ m)) (g : W) [DecidablePred fun v => At cs χ m vt e v] :
    ((fac cs χ vt g C).filter fun v => At cs χ m vt e v).card = cnt e C := by
  have pC := fun x (hx : x ∈ C) => (mem_pl cs χ hM).1 (hC hx)
  unfold fac cnt
  rw [filter_image, card_image_of_injOn]
  · congr 1
    exact filter_congr fun x hx => At_win cs χ hV (pC x hx).2 g (by linarith [(pC x hx).1.2]) (by linarith [(pC x hx).1.1])
  · intro x hx y hy h
    have a1 := pC x (mem_filter.1 hx).1; have a2 := pC y (mem_filter.1 hy).1
    exact (win_eq cs χ hV a1.2 a2.2 a1.1.1 a1.1.2 a2.1.1 a2.1.2 h).1.symm

open Classical in
/-- the linear pairs of the window `[s, q)` with no cut at `s + 1, ..., e` -/
noncomputable def LL (s q e : ℤ) : Finset (Finset (ℤ × V) × Finset (ℤ × V)) := ((FF).Lin ⊤ s q).filter fun z => ∀ s', s < s' → s' ≤ e → ¬ (FF).Cut s' z.1 z.2

include hV in
/-- **the count at one time `e`, by the last cut `s ≤ e`** -/
theorem SS_eq {e : ℤ} (h0 : (Fintype.card B * χ.order : ℤ) ≤ e) (h1 : e < per χ m) :
    SS cs χ m vt e = Nat.card W * ∑ s ∈ Icc (e - Fintype.card B * χ.order) e, ∑ z ∈ LL cs χ hM s (s + per χ m) e, cnt e z.1 := by
  classical
  let _ := Fintype.ofFinite W
  have e1 : Nat.card W * ∑ s ∈ Icc (e - Fintype.card B * χ.order) e, ∑ z ∈ LL cs χ hM s (s + per χ m) e, cnt e z.1 =
      ∑ y ∈ (Icc (e - Fintype.card B * χ.order) e).sigma fun s => (univ : Finset W) ×ˢ LL cs χ hM s (s + per χ m) e, cnt e y.2.2.1 := by
    rw [sum_sigma, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_product]
    change _ = ∑ _x : W, ∑ z ∈ LL cs χ hM s (s + per χ m) e, cnt e z.1
    rw [sum_const, card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
  rw [e1]
  unfold SS
  symm
  have key : ∀ y ∈ (Icc (e - Fintype.card B * χ.order) e).sigma fun s => (univ : Finset W) ×ˢ LL cs χ hM s (s + per χ m) e,
      (0 ≤ y.1 ∧ y.1 ≤ e) ∧ y.2.2 ∈ (FF).Lin ⊤ y.1 (y.1 + per χ m) ∧ ∀ s', y.1 < s' → s' ≤ e → ¬ (FF).Cut s' y.2.2.1 y.2.2.2 := by
    rintro ⟨s, g, z⟩ hy
    rw [mem_sigma, mem_product, mem_Icc] at hy
    have h3 := mem_filter.1 hy.2.2
    exact ⟨⟨by linarith [hy.1.1], hy.1.2⟩, h3.1, h3.2⟩
  refine sum_nbij (fun y => (fac cs χ vt y.2.1 y.2.2.1, fac cs χ vt y.2.1 y.2.2.2)) ?_ ?_ ?_ ?_
  · intro y hy
    exact (mem_PP cs χ).2 (pr_of cs χ hM hV y.2.1 (key y hy).2.1)
  · have lt : ∀ y ∈ (Icc (e - Fintype.card B * χ.order) e).sigma fun s => (univ : Finset W) ×ˢ LL cs χ hM s (s + per χ m) e,
        ∀ y' ∈ (Icc (e - Fintype.card B * χ.order) e).sigma fun s => (univ : Finset W) ×ˢ LL cs χ hM s (s + per χ m) e,
        (fac cs χ vt y.2.1 y.2.2.1, fac cs χ vt y.2.1 y.2.2.2) = (fac cs χ vt y'.2.1 y'.2.2.1, fac cs χ vt y'.2.1 y'.2.2.2) → ¬ y.1 < y'.1 := by
      intro y hy y' hy' h hlt
      obtain ⟨a1, a2, a3⟩ := key y hy
      obtain ⟨b1, b2, b3⟩ := key y' hy'
      refine a3 y'.1 hlt b1.2 (cut_of cs χ hM hV (g := y.2.1) hlt.le (by linarith) a2 ⟨y'.2.1, y'.2.2, b2, congrArg Prod.fst h, congrArg Prod.snd h⟩)
    intro y hy y' hy' h
    have hs : y.1 = y'.1 := le_antisymm (not_lt.1 (lt y' hy' y hy h.symm)) (not_lt.1 (lt y hy y' hy' h))
    obtain ⟨-, a2, -⟩ := key y hy
    obtain ⟨-, b2, -⟩ := key y' hy'
    obtain ⟨s, g, C, D⟩ := y
    obtain ⟨s', g', C', D'⟩ := y'
    dsimp only at hs a2 b2 h
    subst hs
    have a := Frames.mem_Lin.1 a2; have b := Frames.mem_Lin.1 b2
    obtain ⟨rfl, rfl⟩ := fac_inj cs χ hM hV a.1.subC b.1.subC a.2 (congrArg Prod.fst h)
    obtain ⟨rfl, -⟩ := fac_inj cs χ hM hV a.1.subD b.1.subD (a.1.span ▸ a.2) (congrArg Prod.snd h)
    rfl
  · rintro ⟨A, A'⟩ hp
    have hp' := (mem_PP cs χ).1 hp
    obtain ⟨s1, h2, h3, h4⟩ := ex_rep cs χ hM hV hp' (s0 := e - Fintype.card B * χ.order) (by linarith) (by linarith)
    have hne : ((Icc (e - Fintype.card B * χ.order) e).filter fun s => Rep cs χ hM m vt s A A').Nonempty := ⟨s1, mem_filter.2 ⟨mem_Icc.2 ⟨h2, by linarith⟩, h4⟩⟩
    obtain ⟨s, hs, hmax⟩ := exists_max_image _ (fun s : ℤ => s) hne
    obtain ⟨hs1, g, z, hz, rfl, rfl⟩ := mem_filter.1 hs
    rw [mem_Icc] at hs1
    refine ⟨⟨s, g, z⟩, ?_, rfl⟩
    rw [mem_coe, mem_sigma, mem_product]
    refine ⟨mem_Icc.2 hs1, mem_univ _, mem_filter.2 ⟨hz, fun s' h5 h6 hc => ?_⟩⟩
    have h7 := slide cs χ hM hV h5.le (by linarith) hz hc g
    have h8 := hmax s' (mem_filter.2 ⟨mem_Icc.2 ⟨by linarith, h6⟩, h7⟩)
    exact absurd h5 (not_lt.2 h8)
  · intro y hy
    obtain ⟨a1, a2, -⟩ := key y hy
    exact (cnt_fac cs χ hM hV a1.2 (by linarith) (Frames.mem_Lin.1 a2).1.subC y.2.1).symm

/-- the inner count is a polynomial of the window length -/
theorem LL_poly (s e q0 : ℤ) : EvPoly χ.order (fun q => ∑ z ∈ LL cs χ hM s q e, (cnt e z.1 : ℝ)) q0 (s + 1 + Fintype.card B * χ.order) := by
  classical
  let Ω : ℤ → Finset (ℤ × V) → Finset (ℤ × V) → ℝ := fun t C _ => if e < t then (cnt e C : ℝ) else 0
  let F : Finset (ℤ × V) → Finset (ℤ × V) → ℝ := fun C D => if ∀ s', s < s' → s' ≤ e → ¬ (FF).Cut s' C D then (cnt e C : ℝ) else 0
  have hfr : Module.finrank ℝ (⊤ : Submodule ℝ V) = Fintype.card B := by rw [finrank_top, Module.finrank_finsupp_self]
  have h1 := Frames.first_poly (G := FF) (U := ⊤) (fun U' _ p q0 => Frames.lin_poly (G := FF) _ U' rfl p q0) Ω (p := s) (r := s + 1) (fun t C D _ h => by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    exact h (by simp [Ω, hne, cnt])) q0 (by omega)
  rw [hfr] at h1
  refine EvPoly.congr h1 fun q _ => ?_
  have h2 := Frames.first_sum (G := FF) (U := ⊤) (p := s) (q := q) (r := s + 1) Ω F (fun z hz t ht hc hn => ?_)
  · rw [hfr] at h2
    rw [← h2]
    unfold LL
    rw [sum_filter]
  · by_cases het : e < t
    · have h3 : ∀ s', s < s' → s' ≤ e → ¬ (FF).Cut s' z.1 z.2 := fun s' h4 h5 => hn s' (by omega) (by omega)
      simp only [Ω, F, if_pos het]
      rw [if_pos h3]
      congr 1
      unfold cnt
      congr 1
      ext x
      rw [mem_filter, mem_filter, Frames.mem_lo]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
    · simp only [Ω, F, if_neg het]
      rw [if_neg]
      intro h; exact h t (by omega) (by omega) hc

/-- there is one polynomial `q` with `q(-2/h) = 0` such that for each `m ≥ n` the number of the linked pairs of facets of
`CPF^(m)(W)` is `q(m)`. -/
theorem root (hM : IsIrreducible M) : ∃ q : Polynomial ℝ, q.eval (-2 / (χ.order : ℝ)) = 0 ∧
    ∀ (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B), Fintype.card B ≤ m → Mdl cs χ m vt → (FUSSJ.numLinked cs χ m vt : ℝ) = q.eval (m : ℝ) := by
  classical
  have hne : Nonempty B := hM.1
  have hn : 0 < Fintype.card B := Fintype.card_pos
  have ho := two_le_ord cs χ hM
  have hh : (χ.order : ℝ) ≠ 0 := by positivity
  choose P hP using fun (e s : ℤ) => LL_poly cs χ hM s e (s + 2)
  let QQ : ℤ → Polynomial ℝ := fun e => ∑ s ∈ Icc (e - Fintype.card B * χ.order) e, P e s
  let e0 : ℤ := Fintype.card B * χ.order
  refine ⟨Polynomial.C ((Nat.card W : ℝ) / (2 * Fintype.card B)) * (Polynomial.C (χ.order : ℝ) * Polynomial.X + Polynomial.C 2) * (QQ e0 + QQ (e0 + 1)), ?_, fun m vt hm hV => ?_⟩
  · have : (χ.order : ℝ) * (-2 / (χ.order : ℝ)) + 2 = 0 := by field_simp; norm_num
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, this, mul_zero, zero_mul]
  · have hL : per χ m = ((m * χ.order + 2 : ℕ) : ℤ) := by unfold per; push_cast; ring
    have hmn : (Fintype.card B * χ.order : ℤ) ≤ m * χ.order := by exact_mod_cast Nat.mul_le_mul_right _ hm
    have hS : ∀ e : ℤ, e0 ≤ e → e ≤ e0 + 1 → (SS cs χ m vt e : ℝ) = Nat.card W * (QQ e).eval (m : ℝ) := by
      intro e h1 h2
      rw [SS_eq cs χ hM hV h1 (by rw [hL]; push_cast; simp only [e0] at h2; linarith)]
      push_cast
      congr 1
      simp only [QQ]
      rw [Polynomial.eval_finsetSum]
      refine sum_congr rfl fun s _ => ?_
      have := hP e s m (by linarith)
      rw [Int.cast_natCast] at this
      rw [← this, show s + per χ m = s + 2 + (m : ℤ) * χ.order by unfold per; ring]
    have h3 := two_sum (L := m * χ.order + 2) (SS cs χ m vt) (SS_two cs χ hM hV (by omega)) (fun e => by have := SS_per cs χ hM hV e 1; rwa [one_mul, hL] at this) e0
    rw [SS_sum cs χ hM hV] at h3
    have h4 : (2 : ℝ) * (Fintype.card B * FUSSJ.numLinked cs χ m vt) = (m * χ.order + 2) * (SS cs χ m vt e0 + SS cs χ m vt (e0 + 1)) := by exact_mod_cast h3
    rw [hS e0 le_rfl (by omega), hS (e0 + 1) (by omega) le_rfl] at h4
    have hn' : (Fintype.card B : ℝ) ≠ 0 := by positivity
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    field_simp
    linear_combination h4

end Geo
end FUSSROOT

namespace FUSSROOT
open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN Finset

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

theorem typeA (W : ℕ → Type) [∀ N, Group (W N)] [∀ N, Finite (W N)] (cs : ∀ N, CoxeterSystem (CoxeterMatrix.A (N - 1)) (W N)) (χ : ∀ N, Bicolouring (cs N))
    (vt : ∀ N : ℕ, ℕ → ℤ × (Fin (N - 1) →₀ ℝ) → (Fin (N - 1) →₀ ℝ) → FUSS.FussVtx (Fin (N - 1))) (M : ℕ → Set ℕ) (hM : ∀ N m, 2 ≤ N → N ≤ m + 1 → m ∈ M N)
    (hV : ∀ N, 2 ≤ N → ∀ m ∈ M N, Mdl (cs N) (χ N) m (vt N m)) :
    (∃ α φ : ℕ → ℝ, ∀ N : ℕ, 2 ≤ N → ∀ c : Equiv.Perm (Fin N), (∀ i j, c.SameCycle i j) → ∀ m ∈ M N,
        (FUSSJ.numLinked (cs N) (χ N) m (vt N m) : ℝ) / Nat.card (W N) = FUSSJ.conv FUSSJ.tl (FUSSJ.multA α) (FUSSJ.npow FUSSJ.tl (FUSSJ.multA φ) m) c) ↔
      ∃ G : PowerSeries ℝ, PowerSeries.constantCoeff G = 0 ∧ ∀ N : ℕ, 2 ≤ N → ∀ m ∈ M N,
        (FUSSJ.numLinked (cs N) (χ N) m (vt N m) : ℝ) / Nat.card (W N) = 1 / (N : ℝ) * PowerSeries.coeff (N - 1) (FUSSJ.EX G (m * N + 2)) := by
  refine FUSSJ.corollary5 (fun N m => (FUSSJ.numLinked (cs N) (χ N) m (vt N m) : ℝ) / Nat.card (W N)) M hM fun N hN => ?_
  obtain ⟨q, h1, h2⟩ := root (cs N) (χ N) (FUSSFIX.irr_typeA (n := N - 1) (by omega))
  have ho : (χ N).order = N := by rw [FUSSFIX.order_A (cs N) (χ N) (by omega)]; omega
  rw [ho] at h1
  refine ⟨Polynomial.C ((Nat.card (W N) : ℝ)⁻¹) * q, by rw [Polynomial.eval_mul, h1, mul_zero], fun m hm => ?_⟩
  rw [h2 m (vt N m) (by rw [Fintype.card_fin]; omega) (hV N hN m (hM N m hN hm)), Polynomial.eval_mul, Polynomial.eval_C, div_eq_inv_mul]

/-- a two-colouring of the diagram of `A_n` (by the parity of the node) exists for each Coxeter system of type `A_n` -/
theorem col_A {n : ℕ} {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) : Nonempty (Bicolouring cs) := by
  refine ⟨⟨fun i => decide (i.val % 2 = 0), fun i j hc => ?_⟩⟩
  by_cases hij : i = j
  · rw [hij]
  · have h1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h4 : (i.val % 2 = 0) ↔ (j.val % 2 = 0) := by simpa using hc
    have hM : CoxeterMatrix.A n i j = 2 := by
      change (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 2
      rw [if_neg hij, if_neg (by omega)]
    have h5 := cs.simple_mul_simple_pow i j
    rw [hM, pow_two] at h5
    have h2 : cs.simple i * cs.simple j = (cs.simple i * cs.simple j)⁻¹ := eq_inv_of_mul_eq_one_left h5
    rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h2
    exact h2

/-- the data of `typeA` exist (the groups with the presentation of type `A`, any two-colourings), so `typeA` is not empty -/
theorem typeA_ex : ∃ (_ : ∀ N, Finite (CoxeterMatrix.A (N - 1)).Group) (χ : ∀ N, Bicolouring (CoxeterMatrix.A (N - 1)).toCoxeterSystem)
    (vt : ∀ N : ℕ, ℕ → ℤ × (Fin (N - 1) →₀ ℝ) → (Fin (N - 1) →₀ ℝ) → FUSS.FussVtx (Fin (N - 1))), ∀ N, 2 ≤ N → ∀ m, 1 ≤ m → Mdl (CoxeterMatrix.A (N - 1)).toCoxeterSystem (χ N) m (vt N m) := by
  classical
  have hf : ∀ N, Finite (CoxeterMatrix.A (N - 1)).Group := fun N => FOLDB.finite_A (CoxeterMatrix.A (N - 1)).toCoxeterSystem
  let χ := fun N => (col_A (CoxeterMatrix.A (N - 1)).toCoxeterSystem).some
  have h2 : ∀ N m, 2 ≤ N → 1 ≤ m → ∃ vt, Mdl (CoxeterMatrix.A (N - 1)).toCoxeterSystem (χ N) m vt := fun N m h1 h2 => mdl_ex _ (FUSSFIX.irr_typeA (by omega)) (χ N) h2
  let vt : ∀ N : ℕ, ℕ → ℤ × (Fin (N - 1) →₀ ℝ) → (Fin (N - 1) →₀ ℝ) → FUSS.FussVtx (Fin (N - 1)) := fun N m =>
    if h : 2 ≤ N ∧ 1 ≤ m then (h2 N m h.1 h.2).choose else fun _ _ => ⟨0, 0, 0⟩
  exact ⟨hf, χ, vt, fun N hN m hm => by simp only [vt, dif_pos (And.intro hN hm)]; exact (h2 N m hN hm).choose_spec⟩

section Gen
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- **under the equation of (N*)** the numbers `N(W, m)`, on the whole range `m ≥ 1`, `2m + 4 > n`, are the values of one polynomial of degree at most `n` that vanishes at `-2/h` -/
theorem nstar_root (hM : IsIrreducible M) (h : FUSSJ.NstarAt cs χ) : ∃ q : Polynomial ℝ, q.natDegree ≤ Fintype.card B ∧ q.eval (-2 / (χ.order : ℝ)) = 0 ∧
    ∀ (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B), 1 ≤ m → Fintype.card B < 2 * m + 4 → Mdl cs χ m vt → (FUSSJ.numLinked cs χ m vt : ℝ) = q.eval (m : ℝ) := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨A, Φ, hΦ, hN⟩ := h
  have h5 : F9.reflLength cs (1⁻¹ * (χ.prod true * χ.prod false)) ≤ Fintype.card B := by
    have := F9.carter_reflLength_add_finrank_ker cs (1⁻¹ * (χ.prod true * χ.prod false))
    omega
  obtain ⟨b, hb⟩ := FUSSJ.iconv_ipow (FUSSJ.isLen_refl cs) A hΦ h5
  let p : Polynomial ℝ := ∑ j ∈ range (Fintype.card B + 1), Polynomial.C ((Nat.card W : ℝ) * (b j / (j.factorial : ℝ))) * descPochhammer ℝ j
  have hp : ∀ m : ℕ, p.eval (m : ℝ) = Nat.card W * FUSSJ.iconv (F9.reflLength cs) A (FUSSJ.ipow (F9.reflLength cs) Φ m) 1 (χ.prod true * χ.prod false) := fun m => by
    rw [hb, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  obtain ⟨q, q1, q2⟩ := root cs χ hM
  have hn : 0 < Fintype.card B := by have := hM.1; exact Fintype.card_pos
  have hpq : p = q := by
    refine Polynomial.eq_of_infinite_eval_eq p q (Set.Infinite.mono (s := (fun m : ℕ => (m : ℝ)) '' Set.Ici (Fintype.card B)) ?_ ((Set.Ici_infinite _).image Nat.cast_injective.injOn))
    rintro _ ⟨m, hm, rfl⟩
    rw [Set.mem_Ici] at hm
    obtain ⟨vt, hV⟩ := mdl_ex cs hM χ (m := m) (by omega)
    change p.eval (m : ℝ) = q.eval (m : ℝ)
    rw [← q2 m vt hm hV, hN m vt (by omega) (by omega) hV, hp]
  refine ⟨p, ?_, hpq ▸ q1, fun m vt h1 h2 hV => by rw [hp, hN m vt h1 h2 hV]⟩
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  rw [mem_range] at hj; omega

/-- **the fifth difference**: in rank at most `5` the equation of (N*) forces the fifth difference of `N(W, m)/(mh + 2)`, `m = 1, ..., 6`, to be `0` -/
theorem nstar_fifth (hM : IsIrreducible M) (hB : Fintype.card B ≤ 5) (h : FUSSJ.NstarAt cs χ) (vt : ℕ → ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (hV : ∀ m, 1 ≤ m → Mdl cs χ m (vt m)) :
    let f := fun m : ℕ => (FUSSJ.numLinked cs χ m (vt m) : ℝ) / (m * χ.order + 2)
    f 1 - 5 * f 2 + 10 * f 3 - 10 * f 4 + 5 * f 5 - f 6 = 0 := by
  intro f
  obtain ⟨q, q1, q2, q3⟩ := nstar_root cs χ hM h
  have ho := two_le_ord cs χ hM
  have hh : (χ.order : ℝ) ≠ 0 := by positivity
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.2 q2
  by_cases hr0 : r = 0
  · have hf : ∀ m : ℕ, 1 ≤ m → f m = 0 := fun m hm => by
      simp only [f]; rw [q3 m (vt m) hm (by omega) (hV m hm), hr, hr0, mul_zero, Polynomial.eval_zero, zero_div]
    rw [hf 1 (by omega), hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), hf 5 (by omega), hf 6 (by omega)]; norm_num
  have hd : r.natDegree < 5 := by
    have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (-2 / (χ.order : ℝ))) hr0
    rw [← hr, Polynomial.natDegree_X_sub_C] at this
    omega
  have hf : ∀ m : ℕ, 1 ≤ m → f m = r.eval (m : ℝ) / χ.order := fun m hm => by
    simp only [f]
    have h1 : (m * χ.order + 2 : ℝ) ≠ 0 := by positivity
    rw [q3 m (vt m) hm (by omega) (hV m hm), hr, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    field_simp
    ring
  rw [hf 1 (by omega), hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), hf 5 (by omega), hf 6 (by omega)]
  simp only [Polynomial.eval_eq_sum_range' hd, sum_range_succ, sum_range_zero]
  push_cast
  ring

end Gen

def countsB5six : List (ℕ × ℕ) := [(1, 63504), (2, 357940), (3, 1291968), (4, 3599526), (5, 8442564), (6, 17511032)]

/-- six counts are enough for the failure of (N*) at `B_5` (the count at `m = 7` is not needed) -/
theorem nstar_B5_six {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B 5) W) (χ : Bicolouring cs) (vt : ℕ → ℤ × (Fin 5 →₀ ℝ) → (Fin 5 →₀ ℝ) → FUSS.FussVtx (Fin 5))
    (hV : ∀ m, 1 ≤ m → Mdl cs χ m (vt m)) (COUNTS : ∀ p ∈ countsB5six, FUSSJ.numLinked cs χ p.1 (vt p.1) = Nat.card W * p.2) : ¬ FUSSJ.NstarAt cs χ := by
  intro h
  have ho : χ.order = 10 := by
    exact FOLDB.order_B (m := 4) (CoxeterMatrix.A (2 * 4 + 1)).toCoxeterSystem χ
  have h1 := nstar_fifth cs χ FUSSJ.B5_irreducible (by simp) h vt hV
  have hW : (Nat.card W : ℝ) ≠ 0 := by have := Nat.card_pos (α := W); positivity
  have c : ∀ p ∈ countsB5six, (FUSSJ.numLinked cs χ p.1 (vt p.1) : ℝ) = Nat.card W * p.2 := fun p hp => by exact_mod_cast COUNTS p hp
  have c1 := c (1, 63504) (by decide)
  have c2 := c (2, 357940) (by decide)
  have c3 := c (3, 1291968) (by decide)
  have c4 := c (4, 3599526) (by decide)
  have c5 := c (5, 8442564) (by decide)
  have c6 := c (6, 17511032) (by decide)
  dsimp only at h1 c1 c2 c3 c4 c5 c6
  rw [c1, c2, c3, c4, c5, c6, ho] at h1
  push_cast at h1
  apply hW
  linear_combination h1

end FUSSROOT

namespace FUSSROOT
open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN

/-- There is one polynomial `q` with `q(-2/h) = 0` and `N(W, m) = q(m)` for all `m ≥ n`. -/
def ROOT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∃ q : Polynomial ℝ, q.eval (-2 / (χ.order : ℝ)) = 0 ∧
      ∀ (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B), Fintype.card B ≤ m → FUSSFAN.Mdl cs χ m vt → (FUSSJ.numLinked cs χ m vt : ℝ) = q.eval (m : ℝ)

/-- `M N` a set of levels that holds all `m ≥ N - 1`. The equation
`N(W N, m)/#(W N) = (α * φ^m)(c)` holds for all `N ≥ 2`, all `N`-cycles `c`, all `m` in `M N` with one pair of multiplicative functions if and only if there is one power series `G` without constant term with
`N(W N, m)/#(W N) = (1/N) [y^(N-1)] exp ((m N + 2) G(y))` for all `N ≥ 2` and all `m` in `M N`. -/
def NSTARA : Prop :=
  ∀ (W : ℕ → Type) [∀ N, Group (W N)] [∀ N, Finite (W N)] (cs : ∀ N, CoxeterSystem (CoxeterMatrix.A (N - 1)) (W N)) (χ : ∀ N, Bicolouring (cs N))
    (vt : ∀ N : ℕ, ℕ → ℤ × (Fin (N - 1) →₀ ℝ) → (Fin (N - 1) →₀ ℝ) → FUSS.FussVtx (Fin (N - 1))) (M : ℕ → Set ℕ),
    (∀ N m, 2 ≤ N → N ≤ m + 1 → m ∈ M N) → (∀ N, 2 ≤ N → ∀ m ∈ M N, FUSSFAN.Mdl (cs N) (χ N) m (vt N m)) →
    ((∃ α φ : ℕ → ℝ, ∀ N : ℕ, 2 ≤ N → ∀ c : Equiv.Perm (Fin N), (∀ i j, c.SameCycle i j) → ∀ m ∈ M N,
        (FUSSJ.numLinked (cs N) (χ N) m (vt N m) : ℝ) / Nat.card (W N) = FUSSJ.conv FUSSJ.tl (FUSSJ.multA α) (FUSSJ.npow FUSSJ.tl (FUSSJ.multA φ) m) c) ↔
      ∃ G : PowerSeries ℝ, PowerSeries.constantCoeff G = 0 ∧ ∀ N : ℕ, 2 ≤ N → ∀ m ∈ M N,
        (FUSSJ.numLinked (cs N) (χ N) m (vt N m) : ℝ) / Nat.card (W N) = 1 / (N : ℝ) * PowerSeries.coeff (N - 1) (FUSSJ.EX G (m * N + 2)))

/-- **Clause 3 (the data of clause 2 exist).** -/
def NSTARAEX : Prop :=
  ∃ (_ : ∀ N, Finite (CoxeterMatrix.A (N - 1)).Group) (χ : ∀ N, Bicolouring (CoxeterMatrix.A (N - 1)).toCoxeterSystem)
    (vt : ∀ N : ℕ, ℕ → ℤ × (Fin (N - 1) →₀ ℝ) → (Fin (N - 1) →₀ ℝ) → FUSS.FussVtx (Fin (N - 1))),
    ∀ N, 2 ≤ N → ∀ m, 1 ≤ m → FUSSFAN.Mdl (CoxeterMatrix.A (N - 1)).toCoxeterSystem (χ N) m (vt N m)

def NSTARROOT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, FUSSJ.NstarAt cs χ →
    ∃ q : Polynomial ℝ, q.natDegree ≤ Fintype.card B ∧ q.eval (-2 / (χ.order : ℝ)) = 0 ∧
      ∀ (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B), 1 ≤ m → Fintype.card B < 2 * m + 4 → FUSSFAN.Mdl cs χ m vt → (FUSSJ.numLinked cs χ m vt : ℝ) = q.eval (m : ℝ)

def SIX : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B 5) W) (χ : Bicolouring cs) (vt : ℕ → ℤ × (Fin 5 →₀ ℝ) → (Fin 5 →₀ ℝ) → FUSS.FussVtx (Fin 5)),
    (∀ m, 1 ≤ m → FUSSFAN.Mdl cs χ m (vt m)) → (∀ p ∈ countsB5six, FUSSJ.numLinked cs χ p.1 (vt p.1) = Nat.card W * p.2) → ¬ FUSSJ.NstarAt cs χ

/-- Clause 5 has the six counts as a premise. No published theorem is a premise. -/
def UNIT_FUSSROOT : Prop := ROOT ∧ NSTARA ∧ NSTARAEX ∧ NSTARROOT ∧ SIX

theorem unitProof_FUSSROOT : UNIT_FUSSROOT := by
  refine ⟨?_, ?_, typeA_ex, ?_, ?_⟩
  · intro B W _ _ M _ _ cs hM χ; exact root cs χ hM
  · intro W _ _ cs χ vt M hM hV; exact typeA W cs χ vt M hM hV
  · intro B W _ _ M _ _ cs hM χ h; exact nstar_root cs χ hM h
  · intro W _ _ cs χ vt hV h; exact nstar_B5_six cs χ vt hV h

end FUSSROOT
