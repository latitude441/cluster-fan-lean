/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.Comp

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*}

section PathLemmas

variable {M : CoxeterMatrix B}

/-- Adjacency along a label-3 path: `f q ~ f q'` in the Coxeter graph iff `q` and `q'` are consecutive. -/
theorem adj_iff_of_isLabel3Path {N : ℕ} {f : Fin N → B} (hf : IsLabel3Path M f) (q q' : Fin N) :
    (coxeterGraph M).Adj (f q) (f q') ↔ ((q : ℕ) + 1 = q' ∨ (q' : ℕ) + 1 = q) := by
  obtain ⟨hinj, h3, h2⟩ := hf
  rw [Glue.coxeterGraph_adj_iff]
  constructor
  · rintro ⟨hne, hm⟩
    by_contra hc
    rw [not_or] at hc
    have hqq : q ≠ q' := fun h => hne (congrArg f h)
    exact hm (h2 q q' hqq hc.1 hc.2)
  · rintro (h | h)
    · refine ⟨fun he => ?_, ?_⟩
      · have := congrArg Fin.val (hinj he)
        omega
      · rw [h3 q q' h]
        omega
    · refine ⟨fun he => ?_, ?_⟩
      · have := congrArg Fin.val (hinj he)
        omega
      · rw [M.symmetric, h3 q' q h]
        omega

/-- The reversed path `f ∘ Fin.rev` is a label-3 path. -/
theorem isLabel3Path_comp_rev {N : ℕ} {f : Fin N → B} (hf : IsLabel3Path M f) :
    IsLabel3Path M (f ∘ Fin.rev) := by
  obtain ⟨hinj, h3, h2⟩ := hf
  refine ⟨hinj.comp Fin.rev_injective, fun k l hkl => ?_, fun k l hkl h1 h1' => ?_⟩
  · simp only [Function.comp_apply]
    rw [M.symmetric]
    apply h3
    rw [Fin.val_rev, Fin.val_rev]
    have := k.isLt
    have := l.isLt
    omega
  · simp only [Function.comp_apply]
    apply h2
    · exact fun h => hkl (Fin.rev_injective h)
    · rw [Fin.val_rev, Fin.val_rev]
      have := k.isLt
      have := l.isLt
      omega
    · rw [Fin.val_rev, Fin.val_rev]
      have := k.isLt
      have := l.isLt
      omega

/-- The segment `f lo, f (lo + 1), …, f (lo + len - 1)` of `f : Fin N → B` (`lo + len ≤ N`). -/
def seg {N : ℕ} (f : Fin N → B) (lo len : ℕ) (h : lo + len ≤ N) : Fin len → B :=
  fun k => f ⟨lo + k, by have := k.isLt; omega⟩

theorem seg_apply {N : ℕ} (f : Fin N → B) (lo len : ℕ) (h : lo + len ≤ N) (k : Fin len) :
    seg f lo len h k = f ⟨lo + k, by have := k.isLt; omega⟩ :=
  rfl

/-- A segment of a label-3 path is a label-3 path. -/
theorem isLabel3Path_seg {N : ℕ} {f : Fin N → B} (hf : IsLabel3Path M f) (lo len : ℕ)
    (h : lo + len ≤ N) : IsLabel3Path M (seg f lo len h) := by
  obtain ⟨hinj, h3, h2⟩ := hf
  refine ⟨fun k l hkl => ?_, fun k l hkl => ?_, fun k l hkl h1 h1' => ?_⟩
  · rw [seg_apply, seg_apply] at hkl
    have := Fin.mk.inj_iff.mp (hinj hkl)
    exact Fin.ext (by omega)
  · have hk := k.isLt
    have hl := l.isLt
    exact h3 ⟨lo + k, by omega⟩ ⟨lo + l, by omega⟩
      (show lo + (k : ℕ) + 1 = lo + (l : ℕ) by omega)
  · have hk := k.isLt
    have hl := l.isLt
    refine h2 ⟨lo + k, by omega⟩ ⟨lo + l, by omega⟩ (fun he => hkl (Fin.ext ?_))
      (show lo + (k : ℕ) + 1 ≠ lo + (l : ℕ) by omega)
      (show lo + (l : ℕ) + 1 ≠ lo + (k : ℕ) by omega)
    have := Fin.mk.inj_iff.mp he
    omega

/-- The range of a label-3 path with at least one node is connected. -/
theorem isConnectedOn_image [DecidableEq B] {n : ℕ} {x : Fin n → B} (hx : IsLabel3Path M x)
    (hn : 0 < n) : IsConnectedOn M (Finset.univ.image x) := by
  obtain ⟨hinj, h3, -⟩ := hx
  have hmem : ∀ k : Fin n, x k ∈ ((Finset.univ.image x : Finset B) : Set B) := fun k =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ k))
  have key : ∀ (m : ℕ) (hm : m < n),
      ((coxeterGraph M).induce ((Finset.univ.image x : Finset B) : Set B)).Reachable
        ⟨x ⟨0, hn⟩, hmem _⟩ ⟨x ⟨m, hm⟩, hmem _⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show (coxeterGraph M).Adj (x ⟨m, by omega⟩) (x ⟨m + 1, hm⟩)
      rw [Glue.coxeterGraph_adj_iff]
      refine ⟨fun he => ?_, ?_⟩
      · have := Fin.mk.inj_iff.mp (hinj he)
        omega
      · rw [h3 ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl]
        omega
  unfold IsConnectedOn
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x ⟨0, hn⟩, hmem _⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  exact key k k.isLt

/-- Membership in the range of a segment. -/
theorem mem_image_seg [DecidableEq B] {N : ℕ} {f : Fin N → B} {lo len : ℕ} {h : lo + len ≤ N}
    {i : B} :
    i ∈ Finset.univ.image (seg f lo len h) ↔
      ∃ q : Fin N, lo ≤ (q : ℕ) ∧ (q : ℕ) < lo + len ∧ f q = i := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, -, rfl⟩
    have hk := k.isLt
    exact ⟨⟨lo + k, by omega⟩, show lo ≤ lo + (k : ℕ) by omega,
      show lo + (k : ℕ) < lo + len by omega, rfl⟩
  · rintro ⟨q, h1, h2, rfl⟩
    refine ⟨⟨(q : ℕ) - lo, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [seg_apply]
    exact congrArg f (Fin.ext (show lo + ((q : ℕ) - lo) = q by omega))

/-- Two components of `K` that share a node: the first is contained in the second. -/
theorem IsComponent.subset_of_mem {K C D : Finset B} (hC : IsComponent M K C)
    (hD : IsComponent M K D) {c : B} (hcC : c ∈ C) (hcD : c ∈ D) : C ⊆ D := by
  obtain ⟨hCK, hCconn, -⟩ := hC
  obtain ⟨-, -, hDcl⟩ := hD
  have hCconn' : ((coxeterGraph M).induce (C : Set B)).Connected := hCconn
  intro v hv
  have hreach := hCconn'.preconnected ⟨c, Finset.mem_coe.mpr hcC⟩ ⟨v, Finset.mem_coe.mpr hv⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  suffices H : ∀ w : ((C : Finset B) : Set B),
      Relation.ReflTransGen ((coxeterGraph M).induce (C : Set B)).Adj
        ⟨c, Finset.mem_coe.mpr hcC⟩ w → (w : B) ∈ D from H _ hreach
  intro w hw
  induction hw with
  | refl => exact hcD
  | @tail u w' _ hadj ih =>
    by_contra hn
    exact hDcl (u : B) ih (w' : B) (hCK (Finset.mem_coe.mp w'.2)) hn hadj

/-- Two components of `K` that share a node are equal. -/
theorem IsComponent.eq_of_mem {K C D : Finset B} (hC : IsComponent M K C)
    (hD : IsComponent M K D) {c : B} (hcC : c ∈ C) (hcD : c ∈ D) : C = D :=
  Finset.Subset.antisymm (IsComponent.subset_of_mem hC hD hcC hcD)
    (IsComponent.subset_of_mem hD hC hcD hcC)

/-- A maximal segment of `[0, N) \ {p}` (the piece before `p` or the piece after `p`) is a component of
`range f - f p`. -/
theorem isComponent_seg [DecidableEq B] {N : ℕ} {f : Fin N → B} (hf : IsLabel3Path M f)
    {K0 : Finset B} (hrange : Set.range f = (K0 : Set B)) (p : Fin N) (lo len : ℕ)
    (h : lo + len ≤ N) (hlen : 0 < len)
    (hseg : (lo = 0 ∧ len = (p : ℕ)) ∨ (lo = (p : ℕ) + 1 ∧ lo + len = N)) :
    IsComponent M (K0.erase (f p)) (Finset.univ.image (seg f lo len h)) := by
  have hmemK : ∀ q : Fin N, f q ∈ K0 := fun q => by
    have hq : f q ∈ Set.range f := Set.mem_range_self q
    rw [hrange] at hq
    exact Finset.mem_coe.mp hq
  have hp := p.isLt
  refine ⟨?_, isConnectedOn_image (isLabel3Path_seg hf lo len h) hlen, ?_⟩
  · intro i hi
    obtain ⟨q, h1, h2, rfl⟩ := mem_image_seg.mp hi
    rw [Finset.mem_erase]
    refine ⟨fun he => ?_, hmemK q⟩
    have := congrArg Fin.val (hf.1 he)
    omega
  · intro i hi j hj hjn hadj
    obtain ⟨q, h1, h2, rfl⟩ := mem_image_seg.mp hi
    rw [Finset.mem_erase] at hj
    obtain ⟨hjp, hjK⟩ := hj
    have hjr : j ∈ Set.range f := by
      rw [hrange]
      exact Finset.mem_coe.mpr hjK
    obtain ⟨q', rfl⟩ := hjr
    have hq'p : (q' : ℕ) ≠ p := fun he => hjp (congrArg f (Fin.ext he))
    have hq'n : ¬ (lo ≤ (q' : ℕ) ∧ (q' : ℕ) < lo + len) := fun hh =>
      hjn (mem_image_seg.mpr ⟨q', hh.1, hh.2, rfl⟩)
    rw [adj_iff_of_isLabel3Path hf] at hadj
    have := q'.isLt
    have := q.isLt
    omega

end PathLemmas

section MainLemma

variable [DecidableEq B] {M : CoxeterMatrix B}

/-- The export when `a = f p` with `p` even: the piece after `p` is the odd component. -/
theorem exists_oddComponent_of_even (K0 : Finset B) (r : ℕ) (f : Fin (2 * r) → B)
    (hf : IsLabel3Path M f) (hrange : Set.range f = (K0 : Set B)) (p : Fin (2 * r))
    (hp : Even (p : ℕ)) {a : B} (hap : f p = a) :
    ∃ C1 : Finset B, (IsComponent M (K0.erase a) C1 ∧ Odd C1.card) ∧
      (∀ C : Finset B, IsComponent M (K0.erase a) C → Odd C.card → C = C1) ∧
      ∃ (j : ℕ) (x : Fin (2 * j - 1) → B), 1 ≤ j ∧ IsLabel3Path M x ∧ Set.range x = (C1 : Set B) ∧
        (∀ k : Fin (2 * j - 1), M a (x k) = if (k : ℕ) = 0 then 3 else 2) := by
  subst hap
  obtain ⟨t, ht⟩ := hp
  have hpN := p.isLt
  have hlen : (p : ℕ) + 1 + (2 * (r - t) - 1) ≤ 2 * r := by omega
  have hxpath : IsLabel3Path M (seg f ((p : ℕ) + 1) (2 * (r - t) - 1) hlen) :=
    isLabel3Path_seg hf _ _ hlen
  have hcomp : IsComponent M (K0.erase (f p))
      (Finset.univ.image (seg f ((p : ℕ) + 1) (2 * (r - t) - 1) hlen)) :=
    isComponent_seg hf hrange p _ _ hlen (by omega) (Or.inr ⟨rfl, by omega⟩)
  have hcard : (Finset.univ.image (seg f ((p : ℕ) + 1) (2 * (r - t) - 1) hlen)).card =
      2 * (r - t) - 1 := by
    rw [Finset.card_image_of_injective _ hxpath.1, Finset.card_univ, Fintype.card_fin]
  refine ⟨Finset.univ.image (seg f ((p : ℕ) + 1) (2 * (r - t) - 1) hlen), ⟨hcomp, ?_⟩, ?_,
    r - t, seg f ((p : ℕ) + 1) (2 * (r - t) - 1) hlen, by omega, hxpath, ?_, ?_⟩
  · rw [hcard]
    exact ⟨r - t - 1, by omega⟩
  · intro C hC hodd
    have hCconn : ((coxeterGraph M).induce (C : Set B)).Connected := hC.2.1
    obtain ⟨⟨c, hcC⟩⟩ := hCconn.nonempty
    have hcK : c ∈ K0.erase (f p) := hC.1 (Finset.mem_coe.mp hcC)
    rw [Finset.mem_erase] at hcK
    obtain ⟨hcp, hcK0⟩ := hcK
    have hcr : c ∈ Set.range f := by
      rw [hrange]
      exact Finset.mem_coe.mpr hcK0
    obtain ⟨q, rfl⟩ := hcr
    have hqp : (q : ℕ) ≠ p := fun he => hcp (congrArg f (Fin.ext he))
    have hqN := q.isLt
    rcases Nat.lt_or_gt_of_ne hqp with hlt | hgt
    · exfalso
      have hlenL : 0 + (p : ℕ) ≤ 2 * r := by omega
      have hL : IsComponent M (K0.erase (f p)) (Finset.univ.image (seg f 0 p hlenL)) :=
        isComponent_seg hf hrange p 0 p hlenL (by omega) (Or.inl ⟨rfl, rfl⟩)
      have hqL : f q ∈ Finset.univ.image (seg f 0 p hlenL) :=
        mem_image_seg.mpr ⟨q, by omega, by omega, rfl⟩
      have hCL := IsComponent.eq_of_mem hC hL (Finset.mem_coe.mp hcC) hqL
      have hcardL : (Finset.univ.image (seg f 0 p hlenL)).card = p := by
        rw [Finset.card_image_of_injective _ (isLabel3Path_seg hf 0 p hlenL).1, Finset.card_univ,
          Fintype.card_fin]
      rw [hCL, hcardL] at hodd
      obtain ⟨u, hu⟩ := hodd
      omega
    · exact IsComponent.eq_of_mem hC hcomp (Finset.mem_coe.mp hcC)
        (mem_image_seg.mpr ⟨q, by omega, by omega, rfl⟩)
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · intro k
    have hk := k.isLt
    rw [seg_apply]
    split_ifs with hk0
    · exact hf.2.1 p ⟨(p : ℕ) + 1 + k, by omega⟩ (show (p : ℕ) + 1 = (p : ℕ) + 1 + k by omega)
    · refine hf.2.2 p ⟨(p : ℕ) + 1 + k, by omega⟩ (fun he => ?_)
        (show (p : ℕ) + 1 ≠ (p : ℕ) + 1 + k by omega)
        (show (p : ℕ) + 1 + k + 1 ≠ (p : ℕ) by omega)
      have := congrArg Fin.val he
      change (p : ℕ) = (p : ℕ) + 1 + k at this
      omega

end MainLemma

/-- **The odd component** (export; pure, no group). If `f : -/
theorem exists_oddComponent [DecidableEq B] (M : CoxeterMatrix B) (K0 : Finset B) (r : ℕ)
    (f : Fin (2 * r) → B) (hr : 1 ≤ r) (hf : IsLabel3Path M f) (hrange : Set.range f = (K0 : Set B))
    {a : B} (ha : a ∈ K0) :
    ∃ C1 : Finset B, (IsComponent M (K0.erase a) C1 ∧ Odd C1.card) ∧
      (∀ C : Finset B, IsComponent M (K0.erase a) C → Odd C.card → C = C1) ∧
      ∃ (j : ℕ) (x : Fin (2 * j - 1) → B), 1 ≤ j ∧ IsLabel3Path M x ∧ Set.range x = (C1 : Set B) ∧
        (∀ k : Fin (2 * j - 1), M a (x k) = if (k : ℕ) = 0 then 3 else 2) := by
  have ha' : a ∈ Set.range f := by
    rw [hrange]
    exact Finset.mem_coe.mpr ha
  obtain ⟨p, hp⟩ := ha'
  rcases Nat.even_or_odd (p : ℕ) with he | ho
  · exact exists_oddComponent_of_even K0 r f hf hrange p he hp
  · have hpN := p.isLt
    refine exists_oddComponent_of_even K0 r (f ∘ Fin.rev) (isLabel3Path_comp_rev hf) ?_ p.rev ?_ ?_
    · rw [Function.Surjective.range_comp Fin.rev_surjective, hrange]
    · rw [Fin.val_rev]
      obtain ⟨u, hu⟩ := ho
      exact ⟨r - u - 1, by omega⟩
    · rw [Function.comp_apply, Fin.rev_rev]
      exact hp

end F13.Comp
