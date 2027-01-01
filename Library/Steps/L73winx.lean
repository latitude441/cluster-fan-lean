/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base079.Main
public import Library.Base080.Opt77
public import Library.Steps.L73areax

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- ===== BasisA =====
namespace EarLimit

set_option linter.unusedSimpArgs false

open scoped BigOperators

/-! # Part A. A chord of the Q polygon is the shear combination of the diagonals of a triangulation -/

section Telescope

variable {V : Type*} [AddCommGroup V]

/-- the telescope of the triangles of a triangulation, with values in an additive group -/
theorem telescope_in_add {n : ℕ} (T : Triangulation n) (h : ℕ → ℕ → V) :
    ∀ d a b : ℕ, b = a + d → T.Has (a,b) →
      ∑ t ∈ trisIn T a b, (h t.1 t.2.1 + h t.2.1 t.2.2 - h t.1 t.2.2) =
        (∑ m ∈ Finset.Ico a b, h m (m+1)) - h a b := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b hd hab
    have hlt := (T.has_order hab).1
    simp only at hlt
    by_cases hlong : a + 1 < b
    · obtain ⟨u, hau, hub, _, _, _, h1, h2⟩ := T.exists_inside hab hlong
      have h1' := has_edge_of_le hau.le h1
      have h2' := has_edge_of_ge hub.le h2
      have i1 := ih (u - a) (by omega) a u (by omega) h1'
      have i2 := ih (b - u) (by omega) u b (by omega) h2'
      have hset : trisIn T a b = insert (a,u,b) (trisIn T a u ∪ trisIn T u b) := by
        ext ⟨x, y, z⟩
        simp only [Finset.mem_insert, Finset.mem_union, mem_trisIn, Prod.mk.injEq]
        constructor
        · rintro ⟨ht, hx, hz⟩
          obtain ⟨hxy, hyz, e1, e2, e3⟩ := id ht
          have c1 := T.has_compatible e3 h1'
          have c2 := T.has_compatible e3 h2'
          have c3 := T.has_compatible e1 h2'
          have c4 := T.has_compatible e2 h1'
          simp only [Cross] at c1 c2 c3 c4 hxy hyz hx hz
          have : (x = a ∧ y = u ∧ z = b) ∨ z ≤ u ∨ u ≤ x := by omega
          rcases this with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨ht, hx, h⟩)
          · exact Or.inr (Or.inr ⟨ht, h, hz⟩)
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨ht, hx, hz⟩ | ⟨ht, hx, hz⟩)
          · exact ⟨⟨hau, hub, h1', h2', hab⟩, le_rfl, le_rfl⟩
          · exact ⟨ht, hx, le_trans hz hub.le⟩
          · exact ⟨ht, le_trans hau.le hx, hz⟩
      have hdisj : Disjoint (trisIn T a u) (trisIn T u b) := by
        rw [Finset.disjoint_left]
        rintro ⟨x, y, z⟩ hs ht
        rw [mem_trisIn] at hs ht
        have := hs.1.1
        have := hs.1.2.1
        simp only at *
        omega
      have hnot : (a,u,b) ∉ trisIn T a u ∪ trisIn T u b := by
        rw [Finset.mem_union, mem_trisIn, mem_trisIn]
        simp only
        omega
      rw [hset, Finset.sum_insert hnot, Finset.sum_union hdisj, i1, i2,
        ← Finset.sum_Ico_consecutive (fun m => h m (m+1)) hau.le hub.le]
      abel
    · have hb : b = a + 1 := by omega
      subst hb
      have : trisIn T a (a+1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨x, y, z⟩ hs
        rw [mem_trisIn] at hs
        have := hs.1.1
        have := hs.1.2.1
        simp only at *
        omega
      rw [this]
      simp

theorem telescope_add {n : ℕ} (T : Triangulation n) (h : ℕ → ℕ → V) :
    ∑ t ∈ tris T, (h t.1 t.2.1 + h t.2.1 t.2.2 - h t.1 t.2.2) =
      (∑ m ∈ Finset.range (n+2), h m (m+1)) - h 0 (n+2) := by
  have h1 := telescope_in_add T h (n+2) 0 (n+2) (by omega) T.root
  have h2 : trisIn T 0 (n+2) = tris T := by
    ext t
    rw [mem_trisIn, mem_tris]
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_le _, h.le⟩⟩
  rw [h2] at h1
  rw [h1, Finset.range_eq_Ico]

/-- the triangles are the inner triangles of the diagonals, and the triangle at the root edge -/
theorem sum_tris_long {n : ℕ} (T : Triangulation n) (f : ℕ × ℕ × ℕ → V) :
    ∑ t ∈ tris T, f t = (∑ r, f ((T.diag r).1, inside T (T.diag r), (T.diag r).2)) +
      f (0, inside T (0,n+2), n+2) := by
  classical
  let g : Option (Fin n) → ℕ × ℕ × ℕ := fun o => match o with
    | none => (0, inside T (0,n+2), n+2)
    | some r => ((T.diag r).1, inside T (T.diag r), (T.diag r).2)
  have hroot := inside_spec T (e := (0,n+2)) T.root (by simp only; omega)
  have hmem : ∀ o, T.Tri (g o) := by
    intro o
    rcases o with _ | r
    · exact ⟨hroot.1, hroot.2.1, has_edge_of_le hroot.1.le hroot.2.2.2.2.2.1,
        has_edge_of_ge hroot.2.1.le hroot.2.2.2.2.2.2, T.root⟩
    · have h := inside_diag T r
      exact ⟨h.1, h.2.1, has_edge_of_le h.1.le h.2.2.2.2.2.1,
        has_edge_of_ge h.2.1.le h.2.2.2.2.2.2, Or.inr ⟨r, rfl⟩⟩
  have hinj : Function.Injective g := by
    intro o o' h
    have h1 : (g o).1 = (g o').1 := by rw [h]
    have h2 : (g o).2.2 = (g o').2.2 := by rw [h]
    rcases o with _ | r <;> rcases o' with _ | r'
    · rfl
    · have hi := T.internal r'
      simp only [g, Internal] at h1 h2 hi
      omega
    · have hi := T.internal r
      simp only [g, Internal] at h1 h2 hi
      omega
    · exact congrArg some (T.injective_diag (Prod.ext h1 h2))
  have himg : tris T = Finset.univ.image g := by
    ext t
    rw [mem_tris, Finset.mem_image]
    constructor
    · intro ht
      have hz := ht.le
      have hl : T.Has (t.1, t.2.2) := ht.2.2.2.2
      have h12 := ht.1
      have h23 := ht.2.1
      rcases hl with hs | ⟨r, hr⟩
      · refine ⟨none, Finset.mem_univ _, ?_⟩
        have hh : t.1 = 0 ∧ t.2.2 = n+2 := by
          simp only [Side] at hs
          omega
        exact in_unique (hmem none) ht ⟨rfl, rfl⟩ hh
      · refine ⟨some r, Finset.mem_univ _, ?_⟩
        refine in_unique (a := (T.diag r).1) (b := (T.diag r).2) (hmem (some r)) ht ⟨rfl, rfl⟩ ?_
        rw [hr]
        exact ⟨rfl, rfl⟩
    · rintro ⟨o, _, rfl⟩
      exact hmem o
  rw [himg, Finset.sum_image (fun a _ b _ h => hinj h), Fintype.sum_option]
  simp only [g]
  abel

end Telescope

section Chord

variable {V : Type*} [AddCommGroup V]

/-- the vertex x lies on the side {p+1, ..., q} of the chord Q_p Q_q -/
def OnR (p q x : ℕ) : Prop := p < x ∧ x ≤ q

open Classical in
/-- +1 if (x,y) is crossed with y on the side {p+1, ..., q}, -1 if x is on this side, 0 if not crossed -/
noncomputable def kap (p q x y : ℕ) : ℤ :=
  (if OnR p q y then 1 else 0) - (if OnR p q x then 1 else 0)

open Classical in
/-- +1 if at least two of the three vertices lie on the side {p+1, ..., q}, otherwise -1 -/
noncomputable def turn (p q x y z : ℕ) : ℤ :=
  if (OnR p q x ∧ OnR p q y) ∨ (OnR p q y ∧ OnR p q z) ∨ (OnR p q x ∧ OnR p q z) then 1 else -1

open Classical in
/-- the difference of F along an edge that is not crossed -/
noncomputable def om (F : ℕ → V) (p q x y : ℕ) : V :=
  if (OnR p q x ↔ OnR p q y) then F y - F x else 0

set_option maxHeartbeats 4000000 in
/-- turn rule: twice the shear entry is the difference of the turns of the two triangles -/
theorem two_shearAt {a k b l p q : ℕ} (hak : a < k) (hkb : k < b) (hl : l < a ∨ b < l)
    (hpq : p < q) :
    2 * shearAt a k b l p q = kap p q a b * (turn p q a k b - turn p q a b l) := by
  classical
  unfold shearAt kap turn
  split_ifs <;> first | rfl | (exfalso; simp only [Arc, OnR] at *; omega)

/-- one triangle: the three crossed sides, with the turn, give the not crossed side -/
theorem triangle_local (F : ℕ → V) {p q x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    (kap p q x z * turn p q x y z) • (F x + F z) - (kap p q x y * turn p q x y z) • (F x + F y)
      - (kap p q y z * turn p q x y z) • (F y + F z) =
      om F p q x y + om F p q y z - om F p q x z := by
  classical
  have h2 : ¬ (OnR p q x ∧ ¬ OnR p q y ∧ OnR p q z) := by unfold OnR; omega
  unfold kap turn om
  by_cases h1 : OnR p q x <;> by_cases h3 : OnR p q y <;> by_cases h4 : OnR p q z <;>
    simp only [h1, h3, h4, and_true, and_false, true_and, false_and, or_true, or_false, true_or,
      false_or, ite_true, ite_false, iff_true, iff_false, true_iff, false_iff, not_true_eq_false,
      not_false_eq_true] at h2 ⊢ <;>
    norm_num <;> abel

theorem turn_perm (p q a b l : ℕ) : turn p q a b l = turn p q b l a ∧ turn p q a b l = turn p q l a b := by
  classical
  unfold turn
  constructor <;> (congr 1; apply propext; tauto)

end Chord

end EarLimit

-- ===== BasisB =====
namespace EarLimit

open scoped BigOperators

section Expansion

variable {V : Type*} [AddCommGroup V] {n : ℕ}

theorem kap_long (p q : ℕ) (hq : q < n+2) : kap p q 0 (n+2) = 0 := by
  unfold kap OnR
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

theorem kap_unit {p q m : ℕ} (h1 : m ≠ p) (h2 : m ≠ q) : kap p q m (m+1) = 0 := by
  unfold kap OnR
  by_cases h : p < m ∧ m ≤ q
  · rw [ite_eq_left (by omega), ite_eq_left h]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right h]; rfl

/-- the sum of the not crossed boundary sides -/
theorem om_boundary (F : ℕ → V) {p q : ℕ} (hpq : p < q) (hq : q ≤ n+2)
    (h1 : F (p+1) = - F p) (h2 : q < n+2 → F (q+1) = - F q) (h3 : q = n+2 → F 0 = - F (n+2)) :
    (∑ m ∈ Finset.range (n+2), om F p q m (m+1)) - om F p q 0 (n+2) =
      (F p + F q) + (F p + F q) := by
  classical
  have e1 : ∀ m ∈ Finset.range (n+2), om F p q m (m+1) =
      (F (m+1) - F m) - (if m = p then F (m+1) - F m else 0) - (if m = q then F (m+1) - F m else 0) := by
    intro m _
    unfold om OnR
    by_cases hp : m = p
    · subst hp
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
      abel
    · by_cases hq' : m = q
      · subst hq'
        rw [ite_eq_right (by omega), ite_eq_right hp, ite_eq_left rfl]
        abel
      · rw [ite_eq_left (by omega), ite_eq_right hp, ite_eq_right hq']
        abel
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_sub,
    Finset.sum_ite_eq' (Finset.range (n+2)) p (fun m => F (m+1) - F m),
    Finset.sum_ite_eq' (Finset.range (n+2)) q (fun m => F (m+1) - F m),
    ite_eq_left (Finset.mem_range.2 (by omega)), h1]
  by_cases hqn : q = n+2
  · subst hqn
    have h4 : om F p (n+2) 0 (n+2) = 0 := by
      unfold om OnR
      rw [ite_eq_right (by omega)]
    rw [ite_eq_right (by simp), h4, h3 rfl]
    abel
  · have h4 : om F p q 0 (n+2) = F (n+2) - F 0 := by
      unfold om OnR
      rw [ite_eq_left (by omega)]
    rw [ite_eq_left (Finset.mem_range.2 (by omega)), h4, h2 (by omega)]
    abel

/-- C a triangulation of the P polygon, (p,q) a chord of the Q polygon, F a function on the
vertices that changes its sign along the two sides of the polygon where the chord ends. Then the shear
combination of the values F i + F j of the diagonals (i,j) of C is F p + F q. -/
theorem chord_expansion (htor : ∀ v : V, v + v = 0 → v = 0) (C : Triangulation n) (F : ℕ → V)
    {p q : ℕ} (hpq : p < q) (hq : q ≤ n+2)
    (h1 : F (p+1) = - F p) (h2 : q < n+2 → F (q+1) = - F q) (h3 : q = n+2 → F 0 = - F (n+2)) :
    ∑ r, shearEdge C r (p,q) • (F (C.diag r).1 + F (C.diag r).2) = F p + F q := by
  classical
  let h : ℕ → ℕ → V := fun x y => (kap p q x y * turn p q x y (outside C (x,y))) • (F x + F y)
  let g : ℕ × ℕ × ℕ → V := fun t =>
    (kap p q t.1 t.2.2 * turn p q t.1 t.2.1 t.2.2) • (F t.1 + F t.2.2) - h t.1 t.2.2
  have hloc : ∀ t ∈ tris C, g t - (h t.1 t.2.1 + h t.2.1 t.2.2 - h t.1 t.2.2) =
      om F p q t.1 t.2.1 + om F p q t.2.1 t.2.2 - om F p q t.1 t.2.2 := by
    rintro ⟨x, y, z⟩ ht
    rw [mem_tris] at ht
    have hz := ht.le
    obtain ⟨hxy, hyz, e1, e2, e3⟩ := ht
    simp only at hxy hyz e1 e2 e3 hz
    have o1 : outside C (x,y) = z := by
      refine C.outer_unique hxy (outside_spec C e1 (by simp only [ne_eq, Prod.mk.injEq]; omega))
        ⟨Or.inr hyz, hz, by simp only; omega, by simp only; omega, ?_, ?_⟩
      · simpa only [edge_of_le (hxy.trans hyz).le] using e3
      · simpa only [edge_of_le hyz.le] using e2
    have o2 : outside C (y,z) = x := by
      refine C.outer_unique hyz (outside_spec C e2 (by simp only [ne_eq, Prod.mk.injEq]; omega))
        ⟨Or.inl hxy, by omega, by simp only; omega, by simp only; omega, ?_, ?_⟩
      · simpa only [edge_of_ge hxy.le] using e1
      · simpa only [edge_of_ge (hxy.trans hyz).le] using e3
    rw [← triangle_local F hxy hyz]
    simp only [g, h, o1, o2]
    rw [← (turn_perm p q x y z).1]
    abel
  have hsum := Finset.sum_congr rfl hloc
  rw [Finset.sum_sub_distrib, telescope_add C h, telescope_add C (om F p q),
    om_boundary F hpq hq h1 h2 h3, sum_tris_long C g] at hsum
  have hb : ∑ m ∈ Finset.range (n+2), h m (m+1) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    simp only [h]
    by_cases hp : m = p
    · subst hp; rw [h1, add_neg_cancel, smul_zero]
    · by_cases hq' : m = q
      · subst hq'; rw [h2 hm, add_neg_cancel, smul_zero]
      · rw [kap_unit hp hq', zero_mul, zero_smul]
  have hr : ∀ s : ℤ, (kap p q 0 (n+2) * s) • (F 0 + F (n+2)) = 0 := by
    intro s
    by_cases hqn : q = n+2
    · rw [h3 hqn, neg_add_cancel, smul_zero]
    · rw [kap_long p q (by omega), zero_mul, zero_smul]
  have hd : ∀ r, g ((C.diag r).1, inside C (C.diag r), (C.diag r).2) =
      shearEdge C r (p,q) • (F (C.diag r).1 + F (C.diag r).2) +
        shearEdge C r (p,q) • (F (C.diag r).1 + F (C.diag r).2) := by
    intro r
    have hI := inside_diag C r
    have hO := outside_diag C r
    have ht := two_shearAt (p := p) (q := q) hI.1 hI.2.1 hO.1 hpq
    rw [← add_smul, ← two_mul]
    simp only [g, h, shearEdge, Prod.mk.eta]
    rw [ht, ← sub_smul, mul_sub]
  rw [hb, Finset.sum_congr rfl (fun r _ => hd r), Finset.sum_add_distrib] at hsum
  simp only [g, h, hr] at hsum
  have := htor (∑ r, shearEdge C r (p,q) • (F (C.diag r).1 + F (C.diag r).2) - (F p + F q)) (by
    have h5 := sub_eq_zero.mpr hsum
    rw [← h5]; abel)
  exact sub_eq_zero.mp this

end Expansion

end EarLimit

-- ===== BasisC =====
namespace EarLimit

open scoped BigOperators

section Lift

variable {V : Type*} [AddCommGroup V] {n : ℕ}

/-- the lift number z of the chord e = (i,j): (-1)^z (U(i+z) - U(j+z-1)) -/
def liftZ (U : ℤ → V) (e : Edge) (z : ℤ) : V :=
  ((z.negOnePow : ℤˣ) : ℤ) • (U ((e.1:ℤ) + z) - U ((e.2:ℤ) + z - 1))

/-- the time of the lift number z of the chord e = (i,j): i + j + z L, L = n+3 -/
def timeZ (n : ℕ) (e : Edge) (z : ℤ) : ℤ := (e.1:ℤ) + e.2 + z * ((n:ℤ)+3)

theorem liftZ_shift (U : ℤ → V) (e : Edge) (z k : ℤ) :
    liftZ U e (z+k) = ((k.negOnePow : ℤˣ) : ℤ) • liftZ (fun m => U (m+k)) e z := by
  unfold liftZ
  rw [smul_smul, Int.negOnePow_add, Units.val_mul, mul_comm]
  congr 3 <;> ring_nf

theorem mul_window {d L s : ℤ} (hs : 0 ≤ s) (hs' : s ≤ L - 2) (h1 : s + 1 - L ≤ d * L)
    (h2 : d * L ≤ s + 1) : d = 0 := by
  have a1 : d < 1 := by
    by_contra h
    push_neg at h
    nlinarith
  have a2 : -1 < d := by
    by_contra h
    push_neg at h
    nlinarith
  omega

theorem mul_window' {d L s : ℤ} (hs : s ≤ -2) (hs' : 1 - L ≤ s) (h1 : s + 1 - L ≤ d * L)
    (h2 : d * L ≤ s + 1) : d = -1 := by
  have a1 : d < 0 := by
    by_contra h
    push_neg at h
    nlinarith
  have a2 : -2 < d := by
    by_contra h
    push_neg at h
    nlinarith
  omega

/-- Each lift of a chord (p,q) of the Q polygon is the shear combination of the lifts of
the diagonals of C whose times lie at most L - 1 before and at most 1 after the time of the lift of (p,q). -/
theorem window_expansion (htor : ∀ v : V, v + v = 0 → v = 0) (C : Triangulation n) (U : ℤ → V)
    (hU : ∀ m, U (m + ((n:ℤ)+1)) = U m) {p q : ℕ} (hpq : p < q) (hq : q ≤ n+2) (z : ℤ)
    (T : Fin n → ℤ)
    (hT : ∀ r, timeZ n (p,q) z - ((n:ℤ)+2) ≤ timeZ n (C.diag r) (T r) ∧
      timeZ n (C.diag r) (T r) ≤ timeZ n (p,q) z + 1) :
    ∑ r, shearEdge C r (p,q) • liftZ U (C.diag r) (T r) = liftZ U (p,q) z := by
  classical
  set ε : ℤ := ((z.negOnePow : ℤˣ) : ℤ) with hε
  let F : ℕ → V := fun x => ε • (if x ≤ p then U (x+z) else if x ≤ q then - U ((x:ℤ)-1+z) else U ((x:ℤ)-2+z))
  have hFl : ∀ x : ℕ, x ≤ p → F x = ε • U (x+z) := fun x hx => by
    simp only [F]; rw [ite_eq_left hx]
  have hFr : ∀ x : ℕ, p < x → x ≤ q → F x = - (ε • U ((x:ℤ)-1+z)) := fun x hx hx' => by
    simp only [F]; rw [ite_eq_right (by omega), ite_eq_left hx', smul_neg]
  have hFo : ∀ x : ℕ, q < x → F x = ε • U ((x:ℤ)-2+z) := fun x hx => by
    simp only [F]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have h1 : F (p+1) = - F p := by
    rw [hFr (p+1) (by omega) (by omega), hFl p le_rfl]
    push_cast; ring_nf
  have h2 : q < n+2 → F (q+1) = - F q := fun _ => by
    rw [hFo (q+1) (by omega), hFr q hpq le_rfl, neg_neg]
    push_cast; ring_nf
  have h3 : q = n+2 → F 0 = - F (n+2) := fun h => by
    subst h
    rw [hFl 0 (by omega), hFr (n+2) hpq le_rfl, neg_neg, ← hU (((0:ℕ):ℤ)+z)]
    push_cast; ring_nf
  have key := chord_expansion htor C F hpq hq h1 h2 h3
  have hv : F p + F q = liftZ U (p,q) z := by
    rw [hFl p le_rfl, hFr q hpq le_rfl, ← sub_eq_add_neg, ← smul_sub]
    unfold liftZ
    simp only
    rw [show (q:ℤ) - 1 + z = (q:ℤ) + z - 1 by ring]
  rw [← hv, ← key]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hI := inside_diag C r
  have hO := outside_diag C r
  have hN := (C.internal r).2.1
  have ht := two_shearAt (p := p) (q := q) hI.1 hI.2.1 hO.1 hpq
  have hw := hT r
  have hsh : shearEdge C r (p,q) = shearAt (C.diag r).1 (inside C (C.diag r)) (C.diag r).2
    (outside C (C.diag r)) p q := rfl
  have hlt : (C.diag r).1 < (C.diag r).2 := by omega
  rcases hij : C.diag r with ⟨i, j⟩
  rw [hij] at hw hlt hN ht hsh
  simp only [timeZ] at hw hlt hN ht hsh
  by_cases hc : i ≤ p ∧ p < j ∧ j ≤ q
  · have hz : T r - z = 0 := by
      refine mul_window (L := (n:ℤ)+3) (s := (p:ℤ)+q-i-j) (by omega) (by omega) ?_ ?_ <;>
        rw [sub_mul] <;> linarith [hw.1, hw.2]
    have hz' : T r = z := by omega
    simp only
    rw [hFl i hc.1, hFr j hc.2.1 hc.2.2, hz']
    unfold liftZ
    simp only
    rw [← sub_eq_add_neg, ← smul_sub, show (j:ℤ) - 1 + z = (j:ℤ) + z - 1 by ring]
  · by_cases hd : p < i ∧ i ≤ q ∧ q < j
    · have hz : T r - z = -1 := by
        refine mul_window' (L := (n:ℤ)+3) (s := (p:ℤ)+q-i-j) (by omega) (by omega) ?_ ?_ <;>
          rw [sub_mul] <;> linarith [hw.1, hw.2]
      have hz' : T r = z - 1 := by omega
      simp only
      rw [hFr i hd.1 hd.2.1, hFo j hd.2.2, hz']
      unfold liftZ
      simp only
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, ← hε, neg_add_eq_sub, ← smul_sub,
        show (i:ℤ) + (z-1) = (i:ℤ) - 1 + z by ring, show (j:ℤ) + (z-1) - 1 = (j:ℤ) - 2 + z by ring]
      simp only [Units.val_neg, Units.val_one, mul_neg, mul_one, neg_smul, inv_neg, inv_one]
      rw [← smul_neg, neg_sub]
    · have hk : kap p q i j = 0 := by
        unfold kap OnR
        by_cases h : p < i ∧ i ≤ q
        · rw [ite_eq_left (by omega), ite_eq_left h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h]; rfl
      rw [hk, zero_mul] at ht
      have h0 : shearEdge C r (p,q) = 0 := by rw [hsh]; omega
      rw [h0, zero_smul, zero_smul]

end Lift

end EarLimit

-- ===== BasisD =====
namespace EarLimit

open scoped BigOperators

section Window

variable {V : Type*} [AddCommGroup V] {n : ℕ}

/-- the number z of the lift of e whose time lies in the window [m, m+L-1] -/
def winZ (n : ℕ) (m : ℤ) (e : Edge) : ℤ := (m + n + 2 - ((e.1:ℤ) + e.2)) / ((n:ℤ)+3)

theorem winZ_mem (n : ℕ) (m : ℤ) (e : Edge) :
    m ≤ timeZ n e (winZ n m e) ∧ timeZ n e (winZ n m e) ≤ m + n + 2 := by
  unfold timeZ winZ
  have hL : (0:ℤ) < (n:ℤ)+3 := by positivity
  have h1 := Int.emod_add_mul_ediv (m + n + 2 - ((e.1:ℤ) + e.2)) ((n:ℤ)+3)
  have h2 := Int.emod_nonneg (m + n + 2 - ((e.1:ℤ) + e.2)) hL.ne'
  have h3 := Int.emod_lt_of_pos (m + n + 2 - ((e.1:ℤ) + e.2)) hL
  rw [mul_comm] at h1
  constructor <;> linarith

/-- the lift with time in a window of length L is unique -/
theorem winZ_unique {m : ℤ} {e : Edge} {z : ℤ} (h : m ≤ timeZ n e z ∧ timeZ n e z ≤ m + n + 2) :
    z = winZ n m e := by
  have h' := winZ_mem n m e
  unfold timeZ at h h'
  set w := winZ n m e
  have a1 : z - w < 1 := by by_contra hh; push_neg at hh; nlinarith [h.1, h.2, h'.1, h'.2]
  have a2 : -1 < z - w := by by_contra hh; push_neg at hh; nlinarith [h.1, h.2, h'.1, h'.2]
  omega

theorem per_mul {U : ℤ → V} {h : ℤ} (hU : ∀ m, U (m + h) = U m) (m k : ℤ) : U (m + k * h) = U m :=
  (Function.Periodic.int_mul hU k) m

/-- an integer pair (x,y) with 2 <= y - x <= L - 2 is the lift of a chord -/
theorem pair_lift (U : ℤ → V) (hU : ∀ m, U (m + ((n:ℤ)+1)) = U m) {x y : ℤ} (h1 : x + 2 ≤ y)
    (h2 : y ≤ x + n + 1) :
    ∃ (p q : ℕ) (z : ℤ), p < q ∧ q ≤ n+2 ∧ timeZ n (p,q) z = x + y ∧
      liftZ U (p,q) z = U x - U (y-1) := by
  have hL : (0:ℤ) < (n:ℤ)+3 := by positivity
  set k := x / ((n:ℤ)+3) with hk
  have e1 := Int.emod_add_mul_ediv x ((n:ℤ)+3)
  have e2 := Int.emod_nonneg x hL.ne'
  have e3 := Int.emod_lt_of_pos x hL
  rw [← hk] at e1
  obtain ⟨x', hx'⟩ := Int.eq_ofNat_of_zero_le e2
  rw [hx'] at e1 e3
  by_cases hy : y - k * ((n:ℤ)+3) ≤ n + 2
  · obtain ⟨y', hy'⟩ := Int.eq_ofNat_of_zero_le (a := y - k * ((n:ℤ)+3)) (by linarith)
    have hxx : x = x' + k * ((n:ℤ)+3) := by linarith
    have hyy : y = y' + k * ((n:ℤ)+3) := by linarith
    refine ⟨x', y', 2*k, by exact_mod_cast (show (x':ℤ) < y' by linarith),
      by exact_mod_cast (show (y':ℤ) ≤ n+2 by linarith), ?_, ?_⟩
    · unfold timeZ; simp only; rw [hxx, hyy]; ring
    · unfold liftZ
      simp only
      rw [Int.negOnePow_two_mul, Units.val_one, one_smul, ← per_mul hU ((x':ℤ) + 2*k) k,
        ← per_mul hU ((y':ℤ) + 2*k - 1) k, hxx, hyy]
      congr 2 <;> ring
  · push_neg at hy
    obtain ⟨y', hy'⟩ := Int.eq_ofNat_of_zero_le (a := y - k * ((n:ℤ)+3) - ((n:ℤ)+3)) (by linarith)
    have hxx : x = x' + k * ((n:ℤ)+3) := by linarith
    have hyy : y = y' + k * ((n:ℤ)+3) + ((n:ℤ)+3) := by linarith
    refine ⟨y', x', 2*k+1, by exact_mod_cast (show (y':ℤ) < x' by linarith),
      by exact_mod_cast (show (x':ℤ) ≤ n+2 by linarith), ?_, ?_⟩
    · unfold timeZ; simp only; rw [hxx, hyy]; ring
    · unfold liftZ
      simp only
      rw [Int.negOnePow_succ, Int.negOnePow_two_mul, Units.val_neg, Units.val_one, neg_one_smul,
        ← per_mul hU ((y':ℤ) + (2*k+1)) (k+1), ← per_mul hU ((x':ℤ) + (2*k+1) - 1) k, hxx, hyy, neg_sub]
      congr 2 <;> ring

/-- The lifts of the diagonals of a triangulation with times in a window of L consecutive
integers generate every difference U a - U b (over the integers). -/
theorem window_generates (htor : ∀ v : V, v + v = 0 → v = 0) (C : Triangulation n) (U : ℤ → V)
    (hU : ∀ m, U (m + ((n:ℤ)+1)) = U m) (m : ℤ) (T : Fin n → ℤ)
    (hT : ∀ r, m ≤ timeZ n (C.diag r) (T r) ∧ timeZ n (C.diag r) (T r) ≤ m + n + 2)
    (P : AddSubgroup V) (hP : ∀ r, liftZ U (C.diag r) (T r) ∈ P) (a b : ℤ) : U a - U b ∈ P := by
  have hchord : ∀ x y : ℤ, x + 2 ≤ y → y ≤ x + n + 1 → (x + y = m + n + 1 ∨ x + y = m + n + 2) →
      U x - U (y-1) ∈ P := by
    intro x y h1 h2 h3
    obtain ⟨p, q, z, hpq, hq, ht, hl⟩ := pair_lift U hU h1 h2
    rw [← hl, ← window_expansion htor C U hU hpq hq z T (fun r => by
      have := hT r
      rw [ht]
      omega)]
    exact P.sum_mem fun r _ => P.zsmul_mem (hP r) _
  have hnest : ∀ l : ℕ, l ≤ n → ∃ x : ℤ, (2*x + l + 1 = m + n + 1 ∨ 2*x + l + 1 = m + n + 2) ∧
      ∀ c, x ≤ c → c ≤ x + l → U c - U x ∈ P := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨(m+n+1)/2, by push_cast; omega, fun c h1 h2 => ?_⟩
      have : c = (m+n+1)/2 := by push_cast at h2; omega
      rw [this, sub_self]
      exact P.zero_mem
    | succ l ih =>
      intro hl
      obtain ⟨x, hx, hc⟩ := ih (by omega)
      rcases hx with hx | hx
      · refine ⟨x, by push_cast; omega, fun c h1 h2 => ?_⟩
        by_cases h3 : c ≤ x + l
        · exact hc c h1 h3
        · have h4 := hchord x (c+1) (by push_cast at h2; omega) (by push_cast at h2; omega) (by push_cast at h2; omega)
          rw [add_sub_cancel_right] at h4
          rw [← neg_sub]
          exact P.neg_mem h4
      · have h4 := hchord (x-1) (x+l+1) (by omega) (by omega) (by omega)
        rw [add_sub_cancel_right] at h4
        refine ⟨x-1, by push_cast; omega, fun c h1 h2 => ?_⟩
        by_cases h3 : c = x - 1
        · rw [h3, sub_self]
          exact P.zero_mem
        · have h5 := P.sub_mem (P.sub_mem (hc c (by omega) (by push_cast at h2; omega))
            (hc (x+l) (by omega) le_rfl)) h4
          convert h5 using 1
          abel
  obtain ⟨x, _, hx⟩ := hnest n le_rfl
  have hall : ∀ c, U c - U x ∈ P := by
    intro c
    have hh : (0:ℤ) < (n:ℤ)+1 := by positivity
    have e1 := Int.emod_add_mul_ediv (c - x) ((n:ℤ)+1)
    have e2 := Int.emod_nonneg (c - x) hh.ne'
    have e3 := Int.emod_lt_of_pos (c - x) hh
    have e4 : U c = U (x + (c - x) % ((n:ℤ)+1)) := by
      rw [← per_mul hU (x + (c - x) % ((n:ℤ)+1)) ((c - x) / ((n:ℤ)+1))]
      congr 1
      linarith
    rw [e4]
    exact hx _ (by omega) (by omega)
  have := P.sub_mem (hall a) (hall b)
  rwa [sub_sub_sub_cancel_right] at this

variable {R : Type*} [CommRing R] [Nontrivial R] [Module R V]

/-- the root lattice; R = the real numbers: -/
theorem window_basis (htor : ∀ v : V, v + v = 0 → v = 0) (C : Triangulation n) (U : ℤ → V)
    (hU : ∀ m, U (m + ((n:ℤ)+1)) = U m)
    (hspan : Submodule.span R (Set.range fun ab : ℤ × ℤ => U ab.1 - U ab.2) = ⊤)
    (v : Module.Basis (Fin n) R V) (m : ℤ) (T : Fin n → ℤ)
    (hT : ∀ r, m ≤ timeZ n (C.diag r) (T r) ∧ timeZ n (C.diag r) (T r) ≤ m + n + 2) :
    LinearIndependent R (fun r => liftZ U (C.diag r) (T r)) ∧
      Submodule.span R (Set.range fun r => liftZ U (C.diag r) (T r)) = ⊤ ∧
      IsUnit (v.det fun r => liftZ U (C.diag r) (T r)) := by
  have htop : Submodule.span R (Set.range fun r => liftZ U (C.diag r) (T r)) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact window_generates htor C U hU m T hT
      (Submodule.span R (Set.range fun r => liftZ U (C.diag r) (T r))).toAddSubgroup
      (fun r => Submodule.subset_span ⟨r, rfl⟩) a b
  have hli : LinearIndependent R (fun r => liftZ U (C.diag r) (T r)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (Module.finrank_eq_card_basis v).symm
  exact ⟨hli, htop, (Module.Basis.is_basis_iff_det v).1 ⟨hli, htop⟩⟩

/-- the determinant of the window lifts is 1 or -1. -/
theorem window_det_int {V : Type*} [AddCommGroup V] (htor : ∀ v : V, v + v = 0 → v = 0)
    (C : Triangulation n) (U : ℤ → V) (hU : ∀ m, U (m + ((n:ℤ)+1)) = U m)
    (hspan : Submodule.span ℤ (Set.range fun ab : ℤ × ℤ => U ab.1 - U ab.2) = ⊤)
    (v : Module.Basis (Fin n) ℤ V) (m : ℤ) (T : Fin n → ℤ)
    (hT : ∀ r, m ≤ timeZ n (C.diag r) (T r) ∧ timeZ n (C.diag r) (T r) ≤ m + n + 2) :
    (v.det fun r => liftZ U (C.diag r) (T r)) = 1 ∨ (v.det fun r => liftZ U (C.diag r) (T r)) = -1 :=
  Int.isUnit_iff.1 (window_basis htor C U hU hspan v m T hT).2.2

/-- the times of the window lifts of the crossed diagonals, relative to the chord (p,q) -/
theorem support_time (C : Triangulation n) {p q : ℕ} (hpq : p < q) (hq : q ≤ n+2) (z : ℤ) (r : Fin n) (t : ℤ)
    (hT : timeZ n (p,q) z - ((n:ℤ)+2) ≤ timeZ n (C.diag r) t ∧
      timeZ n (C.diag r) t ≤ timeZ n (p,q) z + 1) (hs : shearEdge C r (p,q) ≠ 0) :
    1 ≤ timeZ n (p,q) z + 1 - timeZ n (C.diag r) t ∧ timeZ n (p,q) z + 1 - timeZ n (C.diag r) t ≤ n + 2 := by
  have hI := inside_diag C r
  have hO := outside_diag C r
  have hN := (C.internal r).2.1
  have ht := two_shearAt (p := p) (q := q) hI.1 hI.2.1 hO.1 hpq
  have hsh : shearEdge C r (p,q) = shearAt (C.diag r).1 (inside C (C.diag r)) (C.diag r).2
    (outside C (C.diag r)) p q := rfl
  have hlt : (C.diag r).1 < (C.diag r).2 := by omega
  have hk : kap p q (C.diag r).1 (C.diag r).2 ≠ 0 := by
    intro h
    rw [h, zero_mul] at ht
    omega
  rcases hij : C.diag r with ⟨i, j⟩
  rw [hij] at hT hlt hN hk
  unfold kap OnR at hk
  simp only [timeZ] at hT hlt hN hk ⊢
  have hcase : (i ≤ p ∧ p < j ∧ j ≤ q) ∨ (p < i ∧ i ≤ q ∧ q < j) := by
    by_contra hcon
    apply hk
    by_cases h : p < i ∧ i ≤ q
    · rw [ite_eq_left (by omega), ite_eq_left h]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h]; rfl
  rcases hcase with hc | hd
  · have hz : t - z = 0 := by
      refine mul_window (L := (n:ℤ)+3) (s := (p:ℤ)+q-i-j) (by omega) (by omega) ?_ ?_ <;>
        rw [sub_mul] <;> linarith [hT.1, hT.2]
    have hz' : t = z := by omega
    rw [hz']
    constructor <;> linarith [(by omega : (0:ℤ) ≤ (p:ℤ)+q-i-j), (by omega : (p:ℤ)+q-i-j ≤ n+1)]
  · have hz : t - z = -1 := by
      refine mul_window' (L := (n:ℤ)+3) (s := (p:ℤ)+q-i-j) (by omega) (by omega) ?_ ?_ <;>
        rw [sub_mul] <;> linarith [hT.1, hT.2]
    have hz' : t = z - 1 := by omega
    rw [hz', sub_mul]
    constructor <;> linarith [(by omega : (p:ℤ)+q-i-j ≤ -2), (by omega : -((n:ℤ)+2) ≤ (p:ℤ)+q-i-j)]

/-- the time difference is u + v + 1 - i - j modulo L, for all lifts -/
theorem time_emod (a b : Edge) (z t : ℤ) :
    (timeZ n b z + 1 - timeZ n a t) % ((n:ℤ)+3) = stepE a b % ((n:ℤ)+3) := by
  have : timeZ n b z + 1 - timeZ n a t = stepE a b + (z - t) * ((n:ℤ)+3) := by
    unfold timeZ stepE; push_cast; ring
  rw [this, Int.add_mul_emod_self_right]

/-- for the window that ends one step after the time of b, the time difference is
(u + v + 1 - i - j) mod L -/
theorem time_formula (a b : Edge) (z t : ℤ)
    (h : timeZ n b z + 1 - ((n:ℤ)+2) ≤ timeZ n a t ∧ timeZ n a t ≤ timeZ n b z + 1) :
    timeZ n b z + 1 - timeZ n a t = stepE a b % ((n:ℤ)+3) := by
  rw [← time_emod a b z t, Int.emod_eq_of_lt (by linarith [h.2]) (by linarith [h.1])]

theorem time_formula_support (C : Triangulation n) {p q : ℕ} (hpq : p < q) (hq : q ≤ n+2) (z : ℤ) (r : Fin n)
    (t : ℤ) (hT : timeZ n (p,q) z - ((n:ℤ)+2) ≤ timeZ n (C.diag r) t ∧
      timeZ n (C.diag r) t ≤ timeZ n (p,q) z + 1) (hs : shearEdge C r (p,q) ≠ 0) :
    timeZ n (p,q) z + 1 - timeZ n (C.diag r) t = stepE (C.diag r) (p,q) % ((n:ℤ)+3) := by
  have h := support_time C hpq hq z r t hT hs
  rw [← time_emod (C.diag r) (p,q) z t, Int.emod_eq_of_lt (by linarith [h.1]) (by linarith [h.2])]

end Window

section Matrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

theorem real_tor (v : V) (h : v + v = 0) : v = 0 := by
  rw [← two_smul ℝ v] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- C, D triangulations; zD s the lift number of the s-th diagonal of D; T r s the lift number of the r-th
diagonal of C for the column s, all with times in one window of L integers that ends at the time of the column
or one step later. Then the matrix of the columns in the window basis is the shear matrix. -/
theorem window_matrix_eq_shear (C D : Triangulation n) (U : ℤ → V)
    (hU : ∀ m, U (m + ((n:ℤ)+1)) = U m)
    (hspan : Submodule.span ℝ (Set.range fun ab : ℤ × ℤ => U ab.1 - U ab.2) = ⊤)
    (v : Module.Basis (Fin n) ℝ V) (zD : Fin n → ℤ) (T : Fin n → Fin n → ℤ) (m : Fin n → ℤ)
    (hm : ∀ s, m s = timeZ n (D.diag s) (zD s) - ((n:ℤ)+2) ∨ m s = timeZ n (D.diag s) (zD s) - ((n:ℤ)+1))
    (hT : ∀ r s, m s ≤ timeZ n (C.diag r) (T r s) ∧ timeZ n (C.diag r) (T r s) ≤ m s + n + 2)
    (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ s, liftZ U (D.diag s) (zD s) = ∑ r, G r s • liftZ U (C.diag r) (T r s)) :
    ∀ r s, G r s = (shear C D r s : ℝ) := by
  intro r s
  have hb := (window_basis real_tor C U hU hspan v (m s) (fun r => T r s) (fun r => hT r s)).1
  have hi := (D.internal s)
  have he := window_expansion real_tor C U hU (p := (D.diag s).1) (q := (D.diag s).2) (by have := hi.1; omega) hi.2.1 (zD s)
    (fun r => T r s) (fun r => by
      have h1 := hT r s
      have h2 := hm s
      simp only [Prod.mk.eta]
      omega)
  simp only [Prod.mk.eta] at he
  rw [hG s] at he
  have h0 : ∑ r, (G r s - (shear C D r s : ℝ)) • liftZ U (C.diag r) (T r s) = 0 := by
    rw [← sub_eq_zero.2 he.symm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sub_smul, Int.cast_smul_eq_zsmul]
    rfl
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hb _ h0 r)

/-- The sign law for the window matrix, from the area form at the regular 2L-gon. -/
theorem window_sign (C D : Triangulation n) (U : ℤ → V)
    (hU : ∀ m, U (m + ((n:ℤ)+1)) = U m)
    (hspan : Submodule.span ℝ (Set.range fun ab : ℤ × ℤ => U ab.1 - U ab.2) = ⊤)
    (v : Module.Basis (Fin n) ℝ V) (zD : Fin n → ℤ) (T : Fin n → Fin n → ℤ) (m : Fin n → ℤ)
    (hm : ∀ s, m s = timeZ n (D.diag s) (zD s) - ((n:ℤ)+2) ∨ m s = timeZ n (D.diag s) (zD s) - ((n:ℤ)+1))
    (hT : ∀ r s, m s ≤ timeZ n (C.diag r) (T r s) ∧ timeZ n (C.diag r) (T r s) ≤ m s + n + 2)
    (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ s, liftZ U (D.diag s) (zD s) = ∑ r, G r s • liftZ U (C.diag r) (T r s)) :
    (G.det = 1 ∨ G.det = -1) ∧
    0 < G.det * (Matrix.of fun r s => Real.sin (Real.pi *
      ((timeZ n (D.diag s) (zD s) + 1 - timeZ n (C.diag r) (T r s) : ℤ) : ℝ) / ((n:ℝ)+3)) * G r s).det := by
  have hsh := window_matrix_eq_shear C D U hU hspan v zD T m hm hT G hG
  have e1 : G = (shear C D).map (Int.castRingHom ℝ) := by
    ext r s; rw [hsh r s]; rfl
  have e2 : G.det = ((shear C D).det : ℝ) := by
    rw [e1, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have e3 : (Matrix.of fun r s => Real.sin (Real.pi *
      ((timeZ n (D.diag s) (zD s) + 1 - timeZ n (C.diag r) (T r s) : ℤ) : ℝ) / ((n:ℝ)+3)) * G r s) =
      shWeighted C D (regW n) := by
    ext r s
    simp only [Matrix.of_apply, shWeighted]
    rw [hsh r s, mul_comm]
    by_cases h0 : shear C D r s = 0
    · rw [h0]; simp
    · have hi := D.internal s
      have ht := time_formula_support C (p := (D.diag s).1) (q := (D.diag s).2) (by have := hi.1; omega) hi.2.1 (zD s) r (T r s)
        (by
          have h1 := hT r s
          have h2 := hm s
          simp only [Prod.mk.eta]
          omega) h0
      simp only [Prod.mk.eta] at ht
      rw [ht]
      rfl
  rw [e2, e3]
  refine ⟨?_, area_regular n C D⟩
  rcases shear_det_unit n C D with h | h <;> rw [h]
  · exact Or.inl (by norm_num)
  · exact Or.inr (by norm_num)

end Matrix

end EarLimit

-- ===== BasisE =====
namespace EarLimit

open scoped BigOperators
open F1 F16 F74 F76
open HXT41 (levIdx)
open F79 (winLift elapsed)

/-! # Part E. The window lifts, the elapsed time and the sign law over the project objects -/

section Project

variable {n : ℕ} {W : Type} [Group W] [Finite W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W}

/-- to be given by part 1). U is a sequence of
vectors with period h = n+1 whose differences span V; the inverse of c = c_b c_w moves the differences one step
back; each almost positive root a is the lift of the diagonal phi a at the time lev(a) - kappa. -/
structure LiftModel (χ : Bicolouring cs) (phi : (Fin n →₀ ℝ) → Edge) (U : ℤ → Fin n →₀ ℝ) (κ : ℤ) : Prop where
  order : χ.order = n + 1
  per : ∀ m, U (m + ((n:ℤ)+1)) = U m
  span : Submodule.span ℝ (Set.range fun ab : ℤ × ℤ => U ab.1 - U ab.2) = ⊤
  deck : ∀ a b, CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) (U a - U b) =
    U (a-1) - U (b-1)
  lift : ∀ a ∈ aPos cs, Internal (n+2) (phi a) ∧
    ∃ z, (levIdx χ a : ℤ) = timeZ n (phi a) z + κ ∧ a = liftZ U (phi a) z

variable {χ : Bicolouring cs} {phi : (Fin n →₀ ℝ) → Edge} {U : ℤ → Fin n →₀ ℝ} {κ : ℤ}

theorem levIdx_le (χ : Bicolouring cs) (a : Fin n →₀ ℝ) : levIdx χ a ≤ χ.order + 1 := by
  classical
  unfold levIdx
  split_ifs with h
  · exact (Nat.find_spec h).1
  · omega

/-- the deck step: -c^(-1) lowers the lift number by one -/
theorem LiftModel.deck_lift (H : LiftModel χ phi U κ) (e : Edge) (z : ℤ) :
    -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) (liftZ U e z) = liftZ U e (z-1) := by
  unfold liftZ
  rw [map_zsmul, H.deck, Int.negOnePow_sub, Int.negOnePow_one]
  simp only [Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one, neg_smul, inv_neg, inv_one]
  congr 4 <;> ring

/-- winLift is a lift of the diagonal, and elapsed is the difference of the times -/
theorem LiftModel.winLift_eq (H : LiftModel χ phi U κ) {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (θ : ℕ) :
    ∃ t, winLift χ θ a = liftZ U (phi a) t ∧ elapsed χ θ a = θ - (timeZ n (phi a) t + κ) ∧
      (θ ≤ n + 2 → (θ:ℤ) - (n+2) ≤ timeZ n (phi a) t + κ ∧ timeZ n (phi a) t + κ ≤ θ) ∧
      (θ = n + 3 → 0 ≤ timeZ n (phi a) t + κ ∧ timeZ n (phi a) t + κ ≤ n + 2) := by
  obtain ⟨-, z, hz, hl⟩ := H.lift a ha
  have hle := levIdx_le χ a
  rw [H.order] at hle
  by_cases h : levIdx χ a ≤ θ
  · refine ⟨z, ?_, ?_, ?_, ?_⟩
    · unfold winLift; rw [ite_eq_left h]; exact hl
    · unfold elapsed; rw [ite_eq_left h, hz]
    · intro h1; rw [← hz]; omega
    · intro h1; rw [← hz]; omega
  · have e1 : timeZ n (phi a) (z-1) + κ = levIdx χ a - ((n:ℤ)+3) := by
      rw [hz]; unfold timeZ; ring
    refine ⟨z-1, ?_, ?_, ?_, ?_⟩
    · unfold winLift; rw [ite_eq_right h]
      conv_lhs => rw [hl]
      exact H.deck_lift _ _
    · unfold elapsed; rw [ite_eq_right h, H.order, e1]; push_cast; ring
    · intro h1; rw [e1]; omega
    · intro h1; omega

/-- the two facts on one column: a common window of L times -/
theorem LiftModel.column (H : LiftModel χ phi U κ) {b : Fin n →₀ ℝ} (hb : b ∈ aPos cs) :
    ∃ (z m : ℤ), b = liftZ U (phi b) z ∧ (levIdx χ b : ℤ) = timeZ n (phi b) z + κ ∧
      (m = timeZ n (phi b) z - ((n:ℤ)+2) ∨ m = timeZ n (phi b) z - ((n:ℤ)+1)) ∧
      ∀ a ∈ aPos cs, ∃ t, winLift χ (levIdx χ b + 1) a = liftZ U (phi a) t ∧
        elapsed χ (levIdx χ b + 1) a = timeZ n (phi b) z + 1 - timeZ n (phi a) t ∧
        m ≤ timeZ n (phi a) t ∧ timeZ n (phi a) t ≤ m + n + 2 := by
  obtain ⟨-, z, hz, hl⟩ := H.lift b hb
  have hle := levIdx_le χ b
  rw [H.order] at hle
  by_cases h : levIdx χ b + 1 ≤ n + 2
  · refine ⟨z, timeZ n (phi b) z - ((n:ℤ)+1), hl, hz, Or.inr rfl, fun a ha => ?_⟩
    obtain ⟨t, h1, h2, h3, -⟩ := H.winLift_eq ha (levIdx χ b + 1)
    have h4 := h3 h
    refine ⟨t, h1, ?_, ?_, ?_⟩
    · rw [h2]; push_cast; rw [hz]; ring
    · have := h4.1; push_cast at this; linarith
    · have := h4.2; push_cast at this; linarith
  · refine ⟨z, timeZ n (phi b) z - ((n:ℤ)+2), hl, hz, Or.inl rfl, fun a ha => ?_⟩
    obtain ⟨t, h1, h2, -, h3⟩ := H.winLift_eq ha (levIdx χ b + 1)
    have h4 := h3 (by omega)
    have h5 : (levIdx χ b : ℤ) = n + 2 := by omega
    refine ⟨t, h1, ?_, ?_, ?_⟩
    · rw [h2]; push_cast; rw [hz]; ring
    · linarith [h4.1]
    · linarith [h4.2]

/-- each almost positive root b is the
combination of the window lifts of a family of roots drawn as a triangulation, with the shear entries. -/
theorem LiftModel.expansion (H : LiftModel χ phi U κ) (a : Fin n → Fin n →₀ ℝ) (ha : ∀ r, a r ∈ aPos cs)
    (C : Triangulation n) (hC : ∀ r, C.diag r = phi (a r)) {b : Fin n →₀ ℝ} (hb : b ∈ aPos cs) :
    b = ∑ r, (shearEdge C r (phi b) : ℝ) • winLift χ (levIdx χ b + 1) (a r) := by
  obtain ⟨z, m, h1, -, h3, h4⟩ := H.column hb
  choose! t ht using h4
  have hi := (H.lift b hb).1
  have he := window_expansion real_tor C U H.per (p := (phi b).1) (q := (phi b).2)
    (by have := hi.1; omega) hi.2.1 z (fun r => t (a r)) (fun r => by
      have h5 := ht (a r) (ha r)
      rw [hC r]
      simp only [Prod.mk.eta]
      omega)
  simp only [Prod.mk.eta] at he
  conv_lhs => rw [h1, ← he]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(ht (a r) (ha r)).1, hC r, Int.cast_smul_eq_zsmul]

theorem LiftModel.basis (H : LiftModel χ phi U κ) (a : Fin n → Fin n →₀ ℝ) (ha : ∀ r, a r ∈ aPos cs)
    (C : Triangulation n) (hC : ∀ r, C.diag r = phi (a r)) (θ : ℕ) (hθ : θ ≤ n + 3) :
    LinearIndependent ℝ (fun r => winLift χ θ (a r)) ∧
      Submodule.span ℝ (Set.range fun r => winLift χ θ (a r)) = ⊤ := by
  choose! t ht using fun (x : Fin n →₀ ℝ) (hx : x ∈ aPos cs) => H.winLift_eq hx θ
  have hw : (fun r => winLift χ θ (a r)) = fun r => liftZ U (C.diag r) (t (a r)) := by
    funext r
    rw [(ht (a r) (ha r)).1, hC r]
  rw [hw]
  have hT : ∃ m : ℤ, ∀ r, m ≤ timeZ n (C.diag r) (t (a r)) ∧ timeZ n (C.diag r) (t (a r)) ≤ m + n + 2 := by
    by_cases h : θ ≤ n + 2
    · refine ⟨θ - (n+2) - κ, fun r => ?_⟩
      have h1 := (ht (a r) (ha r)).2.2.1 h
      rw [hC r]
      constructor <;> linarith [h1.1, h1.2]
    · refine ⟨-κ, fun r => ?_⟩
      have h1 := (ht (a r) (ha r)).2.2.2 (by omega)
      rw [hC r]
      constructor <;> linarith [h1.1, h1.2]
  obtain ⟨m, hm⟩ := hT
  have h := window_basis real_tor C U H.per H.span Finsupp.basisSingleOne m _ hm
  exact ⟨h.1, h.2.1⟩

/-- elapsed is (u + v + 1 - i - j) mod L, except that it is L (and not 0)
when b has the last level h+1 and the level of a is 0. -/
theorem LiftModel.elapsed_eq (H : LiftModel χ phi U κ) {a b : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    elapsed χ (levIdx χ b + 1) a =
      if levIdx χ b = n + 2 ∧ levIdx χ a = 0 then (n:ℤ) + 3 else stepE (phi a) (phi b) % ((n:ℤ)+3) := by
  split_ifs with h
  · unfold elapsed
    rw [h.1, h.2, ite_eq_left (by omega)]
    push_cast; ring
  · obtain ⟨z, m, -, -, -, h4⟩ := H.column hb
    obtain ⟨t, -, h5, -, -⟩ := h4 a ha
    have hla := levIdx_le χ a
    have hlb := levIdx_le χ b
    rw [H.order] at hla hlb
    rw [← time_emod (phi a) (phi b) z t, ← h5]
    refine (Int.emod_eq_of_lt ?_ ?_).symm <;> unfold elapsed <;> split_ifs <;> (try rw [H.order]) <;>
      push_cast <;> omega

/-- the window matrix is the shear matrix, its determinant is
1 or -1, and the determinant with the elapsed-time sines has the same sign. -/
theorem LiftModel.window (H : LiftModel χ phi U κ) (a a' : Fin n → Fin n →₀ ℝ) (ha : ∀ r, a r ∈ aPos cs)
    (ha' : ∀ s, a' s ∈ aPos cs) (C D : Triangulation n) (hC : ∀ r, C.diag r = phi (a r))
    (hD : ∀ s, D.diag s = phi (a' s)) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) :
    (∀ r s, G r s = (shear C D r s : ℝ)) ∧ (G.det = 1 ∨ G.det = -1) ∧
      0 < G.det * (Matrix.of fun i j => Real.sin (Real.pi *
        (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j).det := by
  choose zD m h1 _ h3 h4 using fun s => H.column (ha' s)
  choose t ht using fun r s => h4 s (a r) (ha r)
  have hG' : ∀ s, liftZ U (D.diag s) (zD s) = ∑ r, G r s • liftZ U (C.diag r) (t r s) := by
    intro s
    rw [hD s, ← h1 s, hG s]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(ht r s).1, hC r]
  have hm : ∀ s, m s = timeZ n (D.diag s) (zD s) - ((n:ℤ)+2) ∨ m s = timeZ n (D.diag s) (zD s) - ((n:ℤ)+1) :=
    fun s => by rw [hD s]; exact h3 s
  have hT : ∀ r s, m s ≤ timeZ n (C.diag r) (t r s) ∧ timeZ n (C.diag r) (t r s) ≤ m s + n + 2 :=
    fun r s => by rw [hC r]; exact (ht r s).2.2
  have hS := window_sign C D U H.per H.span Finsupp.basisSingleOne zD t m hm hT G hG'
  refine ⟨window_matrix_eq_shear C D U H.per H.span Finsupp.basisSingleOne zD t m hm hT G hG', hS.1, ?_⟩
  have hE : (Matrix.of fun i j => Real.sin (Real.pi *
        (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j) =
      (Matrix.of fun r s => Real.sin (Real.pi *
      ((timeZ n (D.diag s) (zD s) + 1 - timeZ n (C.diag r) (t r s) : ℤ) : ℝ) / ((n:ℝ)+3)) * G r s) := by
    ext r s
    simp only [Matrix.of_apply]
    rw [(ht r s).2.1, H.order, hC r, hD s, show (((n+1:ℕ):ℝ)+2) = (n:ℝ)+3 by push_cast; ring]
  rw [hE]
  exact hS.2

theorem LiftModel.mSign (H : LiftModel χ phi U κ)
    (hT : ∀ a : Fin n → Fin n →₀ ℝ, Function.Injective a → IsCluster χ (Finset.univ.image a) →
      (∀ r, a r ∈ aPos cs) ∧ ∃ C : Triangulation n, ∀ r, C.diag r = phi (a r)) : F79.MSign cs χ := by
  intro a a' hi hi' hc hc' G hG
  obtain ⟨ha, C, hC⟩ := hT a hi hc
  obtain ⟨ha', D, hD⟩ := hT a' hi' hc'
  have h := (H.window a a' ha ha' C D hC hD G hG).2
  rcases h.1 with h1 | h1
  · rw [h1, one_mul] at h
    rw [h1, sign_one]
    exact sign_pos h.2
  · rw [h1] at h
    rw [h1]
    have h2 := h.2
    rw [sign_neg (by linarith : _ < (0:ℝ)), sign_neg (by norm_num : (-1:ℝ) < 0)]

end Project

section AllTypes

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the window lifts of the roots of a cluster are a basis of V. -/
theorem winLift_basis (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (e : B → B →₀ ℝ)
    (he : Function.Injective e) (hC : IsCluster χ (Finset.univ.image e)) (θ : ℕ) :
    LinearIndependent ℝ (fun i => winLift χ θ (e i)) ∧
      Submodule.span ℝ (Set.range fun i => winLift χ θ (e i)) = ⊤ := by
  have hspan : Submodule.span ℝ (Set.range fun i => winLift χ θ (e i)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, hg⟩ := F80.Opt77.hx77.1 cs χ (F79.Base.spec cs hM χ) (F79.Base.chainFixLow cs hM χ)
      (F79.Base.chainFixHigh cs hM χ) (F79.Base.clusterSpans cs hM χ) (F79.Base.clusterPure cs χ)
      (Finset.univ.image e) hC θ v
    rw [Finset.sum_image he.injOn] at hg
    rw [hg]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
    (Module.finrank_eq_card_basis Finsupp.basisSingleOne).symm, hspan⟩

end AllTypes

end EarLimit

namespace DICTA

open F16

/-- Applying one common power of the signed Coxeter transformation to a root. -/
noncomputable def deck {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : ℤ) :
    Module.End ℝ (B →₀ ℝ) :=
  ((-1 : ℝ) ^ z) • F16.CoxeterSystem.geometricRepresentation cs
    ((χ.prod true * χ.prod false) ^ z)
def vertex (u z : ℕ) : ℝ := if z = u then 1 else 0

/-- The oriented edge with endpoints numbered from zero. -/
def edge (u v : ℕ) : ℕ → ℝ := vertex u - vertex v

noncomputable def edgeCoordinates (n : ℕ) : (Fin n →₀ ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  Finsupp.linearCombination ℝ (fun i : Fin n => edge i (i.val + 1))

theorem coords_simple {n : ℕ} (i : Fin n) :
    edgeCoordinates n (simpleRoot i) = edge i (i.val + 1) := by
  simp [edgeCoordinates, simpleRoot]

theorem edge_swap (a u v z : ℕ) :
    edge u v (Equiv.swap a (a + 1) z) =
      edge (Equiv.swap a (a + 1) u) (Equiv.swap a (a + 1) v) z := by
  have hs (p : ℕ) : Equiv.swap a (a + 1) z = p ↔ z = Equiv.swap a (a + 1) p :=
    (Equiv.swap a (a + 1)).eq_symm_apply.symm
  simp only [edge, Pi.sub_apply, vertex, hs]

theorem coords_simple_reflection {n : ℕ} {W : Type} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) (i j : Fin n) (z : ℕ) :
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot j)) z =
      edge j (j.val + 1) (Equiv.swap i.val (i.val + 1) z) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot,
    map_sub, map_smul, coords_simple, coords_simple, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    edge_swap]
  by_cases he : i = j
  · subst j
    simp [CoxeterMatrix.A, edge]
    <;> ring
  · have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
    by_cases hl : j.val + 1 = i.val
    · have hs₁ : Equiv.swap i.val (i.val + 1) j.val = j.val :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      have hs₂ : Equiv.swap i.val (i.val + 1) (j.val + 1) = i.val + 1 := by
        rw [hl, Equiv.swap_apply_left]
      rw [hs₁, hs₂]
      simp [CoxeterMatrix.A, he, hl, edge, Real.cos_pi_div_three]
    · by_cases hr : i.val + 1 = j.val
      · have hs₁ : Equiv.swap i.val (i.val + 1) j.val = i.val := by
          rw [← hr, Equiv.swap_apply_right]
        have hs₂ : Equiv.swap i.val (i.val + 1) (j.val + 1) = j.val + 1 :=
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        rw [hs₂, hs₁]
        simp [CoxeterMatrix.A, he, hr, edge, Real.cos_pi_div_three]
      · have hs₁ : Equiv.swap i.val (i.val + 1) j.val = j.val :=
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        have hs₂ : Equiv.swap i.val (i.val + 1) (j.val + 1) = j.val + 1 :=
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        simp [CoxeterMatrix.A, he, hl, hr, hs₁, hs₂, Real.cos_pi_div_two]

theorem coords_reflection {n : ℕ} {W : Type} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) (i : Fin n) (v : Fin n →₀ ℝ) (z : ℕ) :
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v) z =
      edgeCoordinates n v (Equiv.swap i.val (i.val + 1) z) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg]
  | single j t =>
    have H : Finsupp.single j t = t • simpleRoot j := by simp [simpleRoot, Finsupp.smul_single]
    simp only [H, map_smul, Pi.smul_apply, coords_simple_reflection, coords_simple]

def IsEdge (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ u v : ℕ, u ≤ n ∧ v ≤ n ∧ u ≠ v ∧ f = edge u v

theorem isEdge_neg {n : ℕ} {f : ℕ → ℝ} (hf : IsEdge n f) : IsEdge n (-f) := by
  obtain ⟨u, v, hu, hv, hne, rfl⟩ := hf
  exact ⟨v, u, hv, hu, hne.symm, neg_sub _ _⟩

theorem isEdge_geometricRepresentation {n : ℕ} {W : Type} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) (w : W) {v : Fin n →₀ ℝ}
    (hv : IsEdge n (edgeCoordinates n v)) :
    IsEdge n (edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs w v)) := by
  induction w using cs.simple_induction_left with
  | one => simpa using hv
  | mul_simple_left w i ih =>
    obtain ⟨a, b, ha, hb, hab, he⟩ := ih
    let e := Equiv.swap i.val (i.val + 1)
    have bound {p : ℕ} (hp : p ≤ n) : e p ≤ n := by
      simp only [e, Equiv.swap_apply_def]
      split_ifs <;> omega
    refine ⟨e a, e b, bound ha, bound hb, e.injective.ne hab, ?_⟩
    ext z
    rw [map_mul, Module.End.mul_apply, coords_reflection, he, edge_swap]

theorem isEdge_simple {n : ℕ} (i : Fin n) : IsEdge n (edgeCoordinates n (simpleRoot i)) :=
  ⟨i, i.val + 1, i.isLt.le, i.isLt, by omega, coords_simple i⟩

theorem isEdge_label {n : ℕ} {W : Type} [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) {v : Fin n →₀ ℝ} (hv : v ∈ aPos cs) :
    IsEdge n (edgeCoordinates n v) := by
  rcases (F16.mem_aPos cs v).mp hv with h | ⟨i, rfl⟩
  · obtain ⟨w, i, rfl⟩ := h.1
    exact isEdge_geometricRepresentation cs w (isEdge_simple i)
  · rw [map_neg]
    exact isEdge_neg (isEdge_simple i)

theorem adjacent_nodes {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) :
    (coxeterGraph (CoxeterMatrix.A n)).Adj i j := by
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl (by simp [CoxeterMatrix.A, hij, h])⟩

theorem path_irreducible {n : ℕ} (hn : 0 < n) : IsIrreducible (CoxeterMatrix.A n) := by
  let o : Fin n := ⟨0, hn⟩
  have reach : ∀ z : Fin n, (coxeterGraph (CoxeterMatrix.A n)).Reachable o z := by
    rintro ⟨z, hz⟩
    induction z with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ z ih =>
      have hz' : z < n := by omega
      exact (ih hz').trans (adjacent_nodes (i := ⟨z, hz'⟩) (j := ⟨z + 1, hz⟩) rfl).reachable
  letI : Nonempty (Fin n) := ⟨o⟩
  exact ⟨inferInstance, { preconnected := fun u v => (reach u).symm.trans (reach v) }⟩

def colourParity {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) (b : Bool) : ℕ :=
  if χ.colour ⟨0, hn⟩ = b then 0 else 1

theorem colour_iff_parity {n : ℕ} {W : Type} [Group W]
    {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)
    (b : Bool) (i : Fin n) : χ.colour i = b ↔ i.val % 2 = colourParity χ hn b := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => simp only [colourParity]; split <;> simp_all
  | succ m ih =>
    have hm' : m < n := by omega
    have hpre := ih hm'
    change χ.colour ⟨m, hm'⟩ = b ↔ m % 2 = _ at hpre
    have hdiff := Glue.colour_ne_of_adj χ
      (adjacent_nodes (i := ⟨m, hm'⟩) (j := ⟨m + 1, hm⟩) rfl)
    have hflip : χ.colour ⟨m + 1, hm⟩ = b ↔ χ.colour ⟨m, hm'⟩ ≠ b := by
      cases b <;> cases h₁ : χ.colour ⟨m, hm'⟩ <;> cases h₂ : χ.colour ⟨m + 1, hm⟩ <;> simp_all
    change χ.colour ⟨m + 1, hm⟩ = b ↔ (m + 1) % 2 = _
    rw [hflip, ne_eq, hpre]
    unfold colourParity
    split <;> omega

/-- The half-step on the coordinate vertices for the simple edges of parity p. -/
def halfStep (n p z : ℕ) : ℕ :=
  if z < n ∧ z % 2 = p then z + 1
  else if 0 < z ∧ z ≤ n ∧ (z - 1) % 2 = p then z - 1 else z

theorem noncommProd_fix_vertex {n : ℕ} {W : Type} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) (s : Finset (Fin n)) (comm) (z : ℕ)
    (fixes : ∀ i ∈ s, z ≠ i.val ∧ z ≠ i.val + 1) :
    ∀ v, edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs
      (s.noncommProd cs.simple comm) v) z = edgeCoordinates n v z := by
  apply s.noncommProd_induction cs.simple comm (fun w => ∀ v,
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs w v) z = edgeCoordinates n v z)
  · intro w u hw hu v
    rw [map_mul, Module.End.mul_apply, hw, hu]
  · simp
  · intro i hi v
    rw [coords_reflection, Equiv.swap_apply_of_ne_of_ne (fixes i hi).1 (fixes i hi).2]

theorem noncommProd_at_vertex {n : ℕ} {W : Type} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) (s : Finset (Fin n)) (comm)
    (i : Fin n) (hi : i ∈ s) (z : ℕ)
    (fixes : ∀ j ∈ s, j ≠ i → z ≠ j.val ∧ z ≠ j.val + 1) (v : Fin n →₀ ℝ) :
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (s.noncommProd cs.simple comm) v) z =
      edgeCoordinates n v (Equiv.swap i.val (i.val + 1) z) := by
  rw [← Finset.noncommProd_erase_mul s hi cs.simple comm, map_mul, Module.End.mul_apply]
  exact (noncommProd_fix_vertex cs (s.erase i) _ z (fun j hj => fixes j
      (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
      (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v)).trans (coords_reflection cs i v z)

theorem colour_product_coordinates {n : ℕ} {W : Type} [Group W]
    {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)
    (b : Bool) (v : Fin n →₀ ℝ) (z : ℕ) :
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v) z =
      edgeCoordinates n v (halfStep n (colourParity χ hn b) z) := by
  let s := Finset.univ.filter fun i => χ.colour i = b
  have mem (i : Fin n) : i ∈ s ↔ i.val % 2 = colourParity χ hn b := by
    simp [s, colour_iff_parity χ hn]
  unfold Bicolouring.prod halfStep
  split
  · rename_i h
    let i : Fin n := ⟨z, h.1⟩
    have hi := (mem i).2 h.2
    have hf (j : Fin n) (hj : j ∈ s) (hne : j ≠ i) : z ≠ j.val ∧ z ≠ j.val + 1 := by
      have hj' := (mem j).1 hj
      have hji : j.val ≠ z := fun e => hne (Fin.ext e)
      omega
    exact (noncommProd_at_vertex cs s _ i hi z hf v).trans (by simp [i])
  · rename_i h
    split
    · rename_i h'
      let i : Fin n := ⟨z - 1, by omega⟩
      have hi := (mem i).2 h'.2.2
      have hstep : i.val + 1 = z := by dsimp [i]; omega
      have hf (j : Fin n) (hj : j ∈ s) (hne : j ≠ i) : z ≠ j.val ∧ z ≠ j.val + 1 := by
        have hj' := (mem j).1 hj
        have hji : j.val ≠ z - 1 := fun e => hne (Fin.ext e)
        omega
      exact (noncommProd_at_vertex cs s _ i hi z hf v).trans (by
        conv_lhs => rw [← hstep, Equiv.swap_apply_right])
    · rename_i h'
      apply noncommProd_fix_vertex cs s _ z _ v
      intro j hj
      have := (mem j).1 hj
      have := j.isLt
      omega

/-- The cyclic numbering of the coordinate vertices, increasing along the even
    vertices and returning along the odd vertices. -/
def polygonIndex (n z : ℕ) : ℕ := if z % 2 = 0 then z / 2 else n - z / 2

theorem polygonIndex_le {n z : ℕ} (hz : z ≤ n) : polygonIndex n z ≤ n := by
  unfold polygonIndex
  split <;> omega

theorem polygonIndex_injective {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (h : polygonIndex n a = polygonIndex n b) : a = b := by
  unfold polygonIndex at h
  split at h <;> split at h <;> omega

theorem halfStep_le {n p z : ℕ} (hz : z ≤ n) : halfStep n p z ≤ n := by
  unfold halfStep
  split_ifs <;> omega

theorem halfStep_modEq {n p z : ℕ} (hp : p ≤ 1) (hz : z ≤ n) :
    (↑(polygonIndex n (halfStep n p z)) : ℤ) + polygonIndex n z ≡
      (p : ℤ) - 1 [ZMOD (n : ℤ) + 1] := by
  have h : polygonIndex n (halfStep n p z) + polygonIndex n z + 1 = p ∨
      polygonIndex n (halfStep n p z) + polygonIndex n z + 1 = p + (n + 1) ∨
      polygonIndex n (halfStep n p z) + polygonIndex n z + 1 = p + 2 * (n + 1) := by
    unfold halfStep polygonIndex
    split_ifs <;> omega
  apply Int.modEq_iff_dvd.mpr
  rcases h with h | h | h
  · exact ⟨0, by push_cast at *; omega⟩
  · exact ⟨-1, by push_cast at *; omega⟩
  · exact ⟨-2, by push_cast at *; omega⟩

def coordTurn {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) (z : ℕ) : ℕ :=
  halfStep n (colourParity χ hn false) (halfStep n (colourParity χ hn true) z)

def direction {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) : ℤ :=
  (colourParity χ hn true : ℤ) - colourParity χ hn false

theorem direction_sign {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) : direction χ hn = 1 ∨ direction χ hn = -1 := by
  cases h : χ.colour ⟨0, hn⟩ <;> simp [direction, colourParity, h]

theorem turn_modEq {n z : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) (hz : z ≤ n) :
    (polygonIndex n (coordTurn χ hn z) : ℤ) ≡
      (polygonIndex n z : ℤ) - direction χ hn [ZMOD (n : ℤ) + 1] := by
  have hp (b : Bool) : colourParity χ hn b ≤ 1 := by unfold colourParity; split <;> decide
  have H := (halfStep_modEq (hp false) (halfStep_le (p := colourParity χ hn true) hz)).sub
    (halfStep_modEq (hp true) hz)
  apply Int.modEq_iff_dvd.mpr
  convert H.dvd using 1 <;> unfold coordTurn direction <;> ring

theorem turn_iterate_le {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) (k : ℕ) {z : ℕ} (hz : z ≤ n) :
    (coordTurn χ hn)^[k] z ≤ n := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact halfStep_le (halfStep_le ih)

theorem turn_iterate_modEq {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) (k : ℕ) {z : ℕ} (hz : z ≤ n) :
    (polygonIndex n ((coordTurn χ hn)^[k] z) : ℤ) ≡
      (polygonIndex n z : ℤ) - k * direction χ hn [ZMOD (n : ℤ) + 1] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (turn_modEq χ hn (turn_iterate_le χ hn k hz)).trans ?_
    convert ih.sub (Int.ModEq.refl (direction χ hn)) using 1 <;> push_cast <;> ring

theorem coxeter_power_coordinates {n : ℕ} {W : Type} [Group W]
    {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)
    (k : ℕ) (v : Fin n →₀ ℝ) (z : ℕ) :
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)^k) v) z =
      edgeCoordinates n v ((coordTurn χ hn)^[k] z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply,
      colour_product_coordinates χ hn, colour_product_coordinates χ hn, Function.iterate_succ_apply]
    apply ih

theorem edgeCoordinates_prefix {n : ℕ} (v : Fin n →₀ ℝ) (i : Fin n) :
    ∑ z ∈ Finset.range (i.val + 1), edgeCoordinates n v z = v i := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [Finset.sum_add_distrib, hf, hg]
  | single j t =>
    have H : Finsupp.single j t = t • simpleRoot j := by simp [simpleRoot, Finsupp.smul_single]
    rw [H, map_smul, coords_simple]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, edge, Pi.sub_apply,
      Finset.sum_sub_distrib, vertex]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Finsupp.smul_apply, smul_eq_mul,
      simpleRoot, Finsupp.single_apply]
    split_ifs <;> simp_all <;> omega

theorem edgeCoordinates_injective (n : ℕ) : Function.Injective (edgeCoordinates n) := by
  intro v w h
  ext i
  rw [← edgeCoordinates_prefix v i, ← edgeCoordinates_prefix w i, h]

theorem edge_pos_vertex {a b z : ℕ} (h : edge a b z = 1) : z = a := by
  simp only [edge, Pi.sub_apply, vertex] at h
  split_ifs at h <;> simp_all <;> norm_num at h

theorem edge_neg_vertex {a b z : ℕ} (h : edge a b z = -1) : z = b := by
  simp only [edge, Pi.sub_apply, vertex] at h
  split_ifs at h <;> simp_all <;> norm_num at h

theorem typeA_order {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) : χ.order = n + 1 := by
  let c := χ.prod true * χ.prod false
  have ht (z : ℕ) : (coordTurn χ hn)^[n + 1] z = z := by
    by_cases hz : z ≤ n
    · have H := turn_iterate_modEq χ hn (n + 1) hz
      have H' : (polygonIndex n ((coordTurn χ hn)^[n+1] z) : ℤ) ≡ polygonIndex n z
          [ZMOD (n : ℤ) + 1] := H.trans (Int.modEq_iff_dvd.2 ⟨direction χ hn, by push_cast; ring⟩)
      have l := polygonIndex_le (turn_iterate_le χ hn (n + 1) hz)
      have r := polygonIndex_le hz
      unfold Int.ModEq at H'
      rw [Int.emod_eq_of_lt (by positivity) (by omega),
        Int.emod_eq_of_lt (by positivity) (by omega)] at H'
      apply polygonIndex_injective (turn_iterate_le χ hn _ hz) hz
      exact_mod_cast H'
    · have H : coordTurn χ hn z = z := by
        have hz' : ¬ z < n := by omega
        simp [coordTurn, halfStep, hz, hz']
      exact Function.iterate_fixed H _
  have hpow : c ^ (n + 1) = 1 := by
    apply Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro v
    apply edgeCoordinates_injective n
    ext z
    simpa [c, ht] using coxeter_power_coordinates χ hn (n + 1) v z
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow)
  let o : Fin n := ⟨0, hn⟩
  have h0 := coxeter_power_coordinates χ hn χ.order (simpleRoot o) 0
  change edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (c ^ orderOf c) (simpleRoot o)) 0 =
      edgeCoordinates n (simpleRoot o) ((coordTurn χ hn)^[χ.order] 0) at h0
  rw [pow_orderOf_eq_one, map_one, Module.End.one_apply, coords_simple] at h0
  have hz : (coordTurn χ hn)^[χ.order] 0 = 0 := by
    apply edge_pos_vertex (a := 0) (b := 1)
    exact h0.symm.trans (by norm_num [edge, vertex, o])
  have H := (turn_iterate_modEq χ hn χ.order (z := 0) (by omega)).dvd
  rw [hz] at H
  have hd : (↑(n + 1) : ℤ) ∣ (χ.order : ℤ) := by
    rcases direction_sign χ hn with hs | hs <;> simpa [hs] using H
  exact_mod_cast hd

end DICTA

/-! Part B: the explicit dictionary of type A, its statement objects and the polygon arithmetic. -/

namespace DICTA

open F16

/-! ## The explicit objects -/

section Defs

variable {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}

open Classical in
/-- The parity of the white nodes (`colour = false`): `0` if the node `0` is white, `1` if it is black. -/
noncomputable def wp (χ : Bicolouring cs) : ℕ :=
  if ∃ i : Fin n, i.val = 0 ∧ χ.colour i = false then 0 else 1

/-- The place of the vertex `v` in the zigzag order `0, L-1, 1, L-2, 2, ...` of the `L`-gon, `L = n + 3`. -/
def pos0 (n v : ℕ) : ℕ := if 2 * v ≤ n + 2 then 2 * v else 2 * (n + 3 - v) - 1

/-- The place of the vertex `v` in the zigzag order of the colouring: for `P = 0` the order above, for `P = 1` its
mirror image `0, 1, L-1, 2, L-2, ...`. -/
def pos (P n v : ℕ) : ℕ := if P = 0 then pos0 n v else if v = 0 then 0 else pos0 n (n + 3 - v)

/-- The label of the diagonal `e`.  Let `a < b` be the places of its ends.  If `b = a + 1` the label is
`-α_(a-1)`; otherwise it is `α_a + ... + α_(b-3)`. -/
noncomputable def lab (P n : ℕ) (e : EarLimit.Edge) : Fin n →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun k : Fin n =>
    let a := min (pos P n e.1) (pos P n e.2)
    let b := max (pos P n e.1) (pos P n e.2)
    if b = a + 1 then (if k.val + 1 = a then -1 else 0)
    else if a ≤ k.val ∧ k.val + 2 < b then 1 else 0

/-- the diagonal of a label (the inverse of `lab` on the diagonals of the `(n+3)`-gon). -/
noncomputable def dict (χ : Bicolouring cs) : (Fin n →₀ ℝ) → EarLimit.Edge :=
  Function.invFunOn (lab (wp χ) n) {e | EarLimit.Internal (n + 2) e}

/-- The rotation `v ↦ v + 1` of the `(n+3)`-gon on its diagonals. -/
def rotE (n : ℕ) (e : EarLimit.Edge) : EarLimit.Edge :=
  EarLimit.edge ((e.1 + 1) % (n + 3)) ((e.2 + 1) % (n + 3))

/-- The reflection `v ↦ s - v` of the `(n+3)`-gon on its vertices. -/
def refl (n s v : ℕ) : ℕ := (s + (n + 3) - v) % (n + 3)

/-- The reflection `v ↦ s - v` on the diagonals. -/
def reflE (n s : ℕ) (e : EarLimit.Edge) : EarLimit.Edge := EarLimit.edge (refl n s e.1) (refl n s e.2)

/-- The snake: the diagonal of `-α_k`.  For `P = 0` it is `(p, L-p)` for `k = 2p-2` and `(p, L-1-p)` for `k = 2p-1`; for
`P = 1` it is `(p, L-p)` for `k = 2p-2` and `(p+1, L-p)` for `k = 2p-1`. -/
def snake (P n k : ℕ) : EarLimit.Edge :=
  if k % 2 = 0 then (k / 2 + 1, n + 3 - (k / 2 + 1))
  else if P = 0 then ((k + 1) / 2, n + 2 - (k + 1) / 2)
  else ((k + 1) / 2 + 1, n + 3 - (k + 1) / 2)

/-- The constant of the level formula: `0` for white = even nodes, `L - 1` for white = odd nodes. -/
noncomputable def kap (χ : Bicolouring cs) : ℕ := if wp χ = 0 then 0 else n + 2

/-- The number `ζ(m)` of the coordinate vector `u_m` (period `h = n + 1`): `c e_ζ(m) = e_ζ(m+1)`. -/
def zeta (P n : ℕ) (m : ℤ) : ℕ :=
  let r := (m % ((n : ℤ) + 1)).toNat
  if P = 0 then (if 2 * r ≤ n then 2 * r else 2 * (n + 1 - r) - 1)
  else (if 2 * r + 1 ≤ n then 2 * r + 1 else 2 * (n + 1 - r) - 2)

/-- The vector `U_m`: `e_ζ(m) - e_0` for `P = 0` and `e_0 - e_ζ(m)` for `P = 1`, with `α_k = e_k - e_(k+1)`. -/
noncomputable def uvec (P n : ℕ) (m : ℤ) : Fin n →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun k : Fin n =>
    if k.val < zeta P n m then (if P = 0 then -1 else 1) else 0

/-- The lift of the diagonal `e = (i, j)` at the time `i + j + z L` (moved by the constant of the level formula). -/
noncomputable def liftZ {V : Type*} [AddCommGroup V] [Module ℝ V] (U : ℤ → V) (e : EarLimit.Edge) (z : ℤ) : V :=
  ((-1 : ℝ) ^ z) • (U (e.1 + z) - U (e.2 + z - 1))

end Defs

/-! ## Polygon arithmetic -/

theorem pos0_le {n v : ℕ} (hv : v ≤ n + 2) : pos0 n v ≤ n + 2 := by unfold pos0; split <;> omega

theorem pos_le {P n v : ℕ} (hv : v ≤ n + 2) : pos P n v ≤ n + 2 := by
  unfold pos; split_ifs
  · exact pos0_le hv
  · omega
  · exact pos0_le (by omega)

theorem pos_inj {P n v w : ℕ} (hv : v ≤ n + 2) (hw : w ≤ n + 2) (h : pos P n v = pos P n w) : v = w := by
  unfold pos pos0 at h; split_ifs at h <;> omega

/-- The vertex at the place `m`. -/
def vtx (P n m : ℕ) : ℕ :=
  if P = 0 then (if m % 2 = 0 then m / 2 else n + 3 - (m + 1) / 2)
  else (if m = 0 then 0 else if m % 2 = 0 then n + 3 - m / 2 else (m + 1) / 2)

theorem vtx_le {P n m : ℕ} (hm : m ≤ n + 2) : vtx P n m ≤ n + 2 := by unfold vtx; split_ifs <;> omega

theorem pos_vtx {P n m : ℕ} (hm : m ≤ n + 2) : pos P n (vtx P n m) = m := by
  unfold vtx pos pos0; split_ifs <;> omega

/-- The admissible pairs of places of a diagonal. -/
def Good (n a b : ℕ) : Prop := b ≤ n + 2 ∧ (a + 3 ≤ b ∨ (b = a + 1 ∧ 1 ≤ a ∧ b ≤ n + 1))

theorem good_of_internal {P n : ℕ} {e : EarLimit.Edge} (h : EarLimit.Internal (n + 2) e) :
    Good n (min (pos P n e.1) (pos P n e.2)) (max (pos P n e.1) (pos P n e.2)) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Good pos pos0
  split_ifs <;> omega

theorem internal_of_good {P n a b : ℕ} (h : Good n a b) :
    EarLimit.Internal (n + 2) (EarLimit.edge (vtx P n a) (vtx P n b)) := by
  obtain ⟨h1, h2⟩ := h
  unfold EarLimit.Internal EarLimit.edge vtx
  dsimp only
  split_ifs <;> omega

theorem places_edge {P n a b : ℕ} (h : Good n a b) :
    min (pos P n (EarLimit.edge (vtx P n a) (vtx P n b)).1) (pos P n (EarLimit.edge (vtx P n a) (vtx P n b)).2) = a ∧
    max (pos P n (EarLimit.edge (vtx P n a) (vtx P n b)).1) (pos P n (EarLimit.edge (vtx P n a) (vtx P n b)).2) = b := by
  have hb : b ≤ n + 2 := h.1
  have hab : a < b := by have := h.2; omega
  have ha : a ≤ n + 2 := by omega
  have e1 := pos_vtx (P := P) ha
  have e2 := pos_vtx (P := P) hb
  unfold EarLimit.edge
  dsimp only
  rcases le_total (vtx P n a) (vtx P n b) with hl | hl
  · rw [min_eq_left hl, max_eq_right hl, e1, e2]; omega
  · rw [min_eq_right hl, max_eq_left hl, e1, e2]; omega

theorem edge_ext_places {P n : ℕ} {e f : EarLimit.Edge} (he : EarLimit.Internal (n + 2) e)
    (hf : EarLimit.Internal (n + 2) f)
    (h1 : min (pos P n e.1) (pos P n e.2) = min (pos P n f.1) (pos P n f.2))
    (h2 : max (pos P n e.1) (pos P n e.2) = max (pos P n f.1) (pos P n f.2)) : e = f := by
  obtain ⟨a1, a2, -⟩ := he
  obtain ⟨b1, b2, -⟩ := hf
  have inj : ∀ {v w}, v ≤ n + 2 → w ≤ n + 2 → pos P n v = pos P n w → v = w := fun hv hw => pos_inj hv hw
  have H : (pos P n e.1 = pos P n f.1 ∧ pos P n e.2 = pos P n f.2) ∨
      (pos P n e.1 = pos P n f.2 ∧ pos P n e.2 = pos P n f.1) := by omega
  rcases H with ⟨p, q⟩ | ⟨p, q⟩
  · exact Prod.ext (inj (by omega) (by omega) p) (inj (by omega) (by omega) q)
  · have p' := inj (by omega) (by omega) p
    have q' := inj (by omega) (by omega) q
    omega

/-! ## Coordinates of a label -/

theorem coords_apply {n : ℕ} (v : Fin n →₀ ℝ) (z : ℕ) :
    edgeCoordinates n v z =
      (if h : z < n then v ⟨z, h⟩ else 0) - (if h : 0 < z ∧ z ≤ n then v ⟨z - 1, by omega⟩ else 0) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Pi.add_apply, hf, hg, Finsupp.add_apply]
    split_ifs <;> ring
  | single j t =>
    have H : Finsupp.single j t = t • simpleRoot j := by simp [simpleRoot, Finsupp.smul_single]
    rw [H, map_smul, coords_simple]
    have hj := j.isLt
    simp only [Pi.smul_apply, smul_eq_mul, edge, Pi.sub_apply, vertex, Finsupp.smul_apply, simpleRoot,
      Finsupp.single_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp

theorem coords_lab {P n : ℕ} {e : EarLimit.Edge} (h : EarLimit.Internal (n + 2) e) :
    edgeCoordinates n (lab P n e) =
      edge (min (pos P n e.1) (pos P n e.2)) (max (pos P n e.1) (pos P n e.2) - 2) := by
  have hg := good_of_internal (P := P) h
  funext z
  rw [coords_apply]
  simp only [lab, Finsupp.equivFunOnFinite_symm_apply_apply]
  generalize min (pos P n e.1) (pos P n e.2) = a at hg ⊢
  generalize max (pos P n e.1) (pos P n e.2) = b at hg ⊢
  obtain ⟨h1, h2⟩ := hg
  simp only [edge, Pi.sub_apply, vertex]
  split_ifs <;> first | omega | norm_num

theorem edge_inj {u v s t : ℕ} (hst : s ≠ t) (he : edge u v = edge s t) : s = u ∧ t = v := by
  constructor
  · apply edge_pos_vertex (b := v)
    rw [he]
    simp [edge, vertex, hst]
  · apply edge_neg_vertex (a := u)
    rw [he]
    simp [edge, vertex, hst.symm]

theorem lab_injOn (P n : ℕ) : Set.InjOn (lab P n) {e | EarLimit.Internal (n + 2) e} := by
  intro e he f hf h
  have H := congrArg (edgeCoordinates n) h
  rw [coords_lab he, coords_lab hf] at H
  have g1 := good_of_internal (P := P) he
  have g2 := good_of_internal (P := P) hf
  obtain ⟨r, s⟩ := edge_inj (by have := g2.2; omega) H
  have := g1.2
  have := g2.2
  exact edge_ext_places (P := P) he hf r.symm (by omega)

end DICTA

/-! Part C: the labels are the almost positive roots; the reflections and the rotation; crossing is invariant. -/

namespace DICTA

open F16

variable {n : ℕ} {W : Type} [Group W]

/-! ## The labels are the almost positive roots -/

theorem exists_root (cs : CoxeterSystem (CoxeterMatrix.A n) W) (a d : ℕ) (h : a + d + 1 ≤ n) :
    ∃ v ∈ roots cs, edgeCoordinates n v = edge a (a + d + 1) := by
  induction d with
  | zero => exact ⟨simpleRoot ⟨a, by omega⟩, F16.Glue.simpleRoot_mem_roots cs _, coords_simple _⟩
  | succ d ih =>
    obtain ⟨v, hv, he⟩ := ih (by omega)
    refine ⟨_, F16.Glue.geometricRepresentation_mem_roots cs (cs.simple ⟨a + d + 1, by omega⟩) hv, ?_⟩
    funext z
    rw [coords_reflection, he, edge_swap]
    dsimp only
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_left]
    rfl

theorem coords_neg_simple (i : Fin n) : edgeCoordinates n (-simpleRoot i) = edge (i.val + 1) i.val := by
  rw [map_neg, coords_simple, edge, edge, neg_sub]

theorem lab_mem_aPos [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (P : ℕ) {e : EarLimit.Edge}
    (he : EarLimit.Internal (n + 2) e) : lab P n e ∈ aPos cs := by
  have hc := coords_lab (P := P) he
  have hg := good_of_internal (P := P) he
  have hnn : ∀ k : Fin n, max (pos P n e.1) (pos P n e.2) ≠ min (pos P n e.1) (pos P n e.2) + 1 →
      0 ≤ lab P n e k := by
    intro k hk
    simp only [lab, Finsupp.equivFunOnFinite_symm_apply_apply, ite_eq_right hk]
    split_ifs <;> norm_num
  generalize min (pos P n e.1) (pos P n e.2) = a at *
  generalize max (pos P n e.1) (pos P n e.2) = b at *
  obtain ⟨h1, h2 | ⟨h2, h3, h4⟩⟩ := hg
  · obtain ⟨v, hv, hv'⟩ := exists_root cs a (b - a - 3) (by omega)
    have hE : lab P n e = v := edgeCoordinates_injective n (by
      rw [hc, hv']; congr 1; omega)
    refine (F16.mem_aPos cs _).mpr (Or.inl ⟨hE ▸ hv, fun k => hnn k (by omega)⟩)
  · refine (F16.mem_aPos cs _).mpr (Or.inr ⟨⟨a - 1, by omega⟩, edgeCoordinates_injective n ?_⟩)
    rw [hc, coords_neg_simple]
    dsimp only
    congr 1 <;> omega

theorem lab_surj [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (P : ℕ) {v : Fin n →₀ ℝ}
    (hv : v ∈ aPos cs) : ∃ e, EarLimit.Internal (n + 2) e ∧ lab P n e = v := by
  have key : ∃ a b, Good n a b ∧ edgeCoordinates n v = edge a (b - 2) := by
    rcases (F16.mem_aPos cs v).mp hv with h | ⟨i, rfl⟩
    · obtain ⟨u, w, hu, hw, hne, he⟩ := isEdge_label cs hv
      have huw : u < w := by
        by_contra hlt
        have hw' : w < n := by omega
        have hs := edgeCoordinates_prefix v ⟨w, hw'⟩
        have h0 := h.2 ⟨w, hw'⟩
        rw [← hs, he] at h0
        simp only [edge, Pi.sub_apply, Finset.sum_sub_distrib, vertex, Finset.sum_ite_eq', Finset.mem_range] at h0
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h0
        norm_num at h0
      exact ⟨u, w + 2, ⟨by omega, Or.inl (by omega)⟩, by rw [he]; rfl⟩
    · have := i.isLt
      exact ⟨i.val + 1, i.val + 2, ⟨by omega, Or.inr ⟨rfl, by omega, by omega⟩⟩, coords_neg_simple i⟩
  obtain ⟨a, b, hg, he⟩ := key
  refine ⟨_, internal_of_good (P := P) hg, edgeCoordinates_injective n ?_⟩
  rw [coords_lab (internal_of_good (P := P) hg), he, (places_edge hg).1, (places_edge hg).2]

theorem lab_bijOn [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (P : ℕ) :
    Set.BijOn (lab P n) {e | EarLimit.Internal (n + 2) e} (aPos cs : Set (Fin n →₀ ℝ)) :=
  ⟨fun _ he => lab_mem_aPos cs P he, lab_injOn P n, fun _ hv => lab_surj cs P hv⟩

section Dict

variable [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs)

theorem dict_lab {e : EarLimit.Edge} (he : EarLimit.Internal (n + 2) e) : dict χ (lab (wp χ) n e) = e :=
  (lab_injOn (wp χ) n).leftInvOn_invFunOn he

theorem dict_internal {v : Fin n →₀ ℝ} (hv : v ∈ aPos cs) : EarLimit.Internal (n + 2) (dict χ v) :=
  Function.invFunOn_mem (s := {e | EarLimit.Internal (n + 2) e}) (f := lab (wp χ) n) (lab_surj cs (wp χ) hv)

theorem lab_dict {v : Fin n →₀ ℝ} (hv : v ∈ aPos cs) : lab (wp χ) n (dict χ v) = v :=
  Function.invFunOn_eq (lab_surj cs (wp χ) hv)

theorem dict_bijOn : Set.BijOn (dict χ) (aPos cs : Set (Fin n →₀ ℝ)) {e | EarLimit.Internal (n + 2) e} := by
  refine ⟨fun v hv => dict_internal χ hv, fun v hv w hw h => ?_, fun e he => ?_⟩
  · rw [← lab_dict χ hv, ← lab_dict χ hw, h]
  · exact ⟨_, lab_mem_aPos cs (wp χ) he, dict_lab χ he⟩

end Dict

/-! ## The two reflections and the rotation -/

/-- The centre of the reflection for the nodes of parity `p`. -/
def ctr (P n p : ℕ) : ℕ := if p = 0 then (if P = 0 then n + 2 else 1) else 0

theorem refl_eq {n s v : ℕ} (hs : s ≤ n + 2) (hv : v ≤ n + 2) :
    refl n s v = if v ≤ s then s - v else s + (n + 3) - v := by
  unfold refl
  split_ifs with h
  · rw [show s + (n + 3) - v = s - v + (n + 3) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem ctr_le (P n p : ℕ) : ctr P n p ≤ n + 2 := by unfold ctr; split_ifs <;> omega

theorem refl_le {n s v : ℕ} : refl n s v ≤ n + 2 := by
  have := Nat.mod_lt (s + (n + 3) - v) (show 0 < n + 3 by omega)
  unfold refl; omega

theorem pos_refl {P n p v : ℕ} (hp : p ≤ 1) (hv : v ≤ n + 2) :
    pos P n (refl n (ctr P n p) v) = halfStep (n + 2) p (pos P n v) := by
  rw [refl_eq (ctr_le P n p) hv]
  have hp' : p = 0 ∨ p = 1 := by omega
  by_cases hP : P = 0
  · rcases hp' with rfl | rfl
    · simp only [ctr, pos, hP, ite_true, pos0, ite_eq_left hv]
      have h0 : n + 3 - v = n + 2 - v + 1 := by omega
      unfold halfStep
      by_cases h : 2 * v ≤ n + 2
      · simp only [ite_eq_left h]
        split_ifs <;> omega
      · simp only [ite_eq_right h]
        split_ifs <;> omega
    · simp only [ctr, pos, hP, ite_true, pos0, one_ne_zero, ite_false]
      unfold halfStep
      by_cases h : 2 * v ≤ n + 2
      · simp only [ite_eq_left h]
        split_ifs <;> omega
      · simp only [ite_eq_right h]
        split_ifs <;> omega
  · rcases hp' with rfl | rfl
    · simp only [ctr, pos, hP, ite_true, ite_false, pos0]
      by_cases h0 : v = 0
      · subst h0
        unfold halfStep
        simp
        try omega
      · by_cases h : 2 * (n + 3 - v) ≤ n + 2
        · simp only [ite_eq_left h, ite_eq_right h0]
          unfold halfStep
          split_ifs <;> omega
        · simp only [ite_eq_right h, ite_eq_right h0]
          unfold halfStep
          split_ifs <;> omega
    · simp only [ctr, pos, hP, ite_false, pos0, one_ne_zero]
      by_cases h0 : v = 0
      · subst h0
        unfold halfStep
        simp
      · by_cases h : 2 * (n + 3 - v) ≤ n + 2
        · simp only [ite_eq_left h, ite_eq_right h0]
          unfold halfStep
          split_ifs <;> omega
        · simp only [ite_eq_right h, ite_eq_right h0]
          unfold halfStep
          split_ifs <;> omega

theorem half_fixed {n p i : ℕ} (hi : i < n) (hp : p ≤ 1) (h : ¬ i % 2 = p) :
    halfStep (n + 2) p (i + 1) = i + 2 ∧ halfStep (n + 2) p (i + 2) = i + 1 := by
  unfold halfStep
  constructor
  · rw [ite_eq_left ⟨by omega, by omega⟩]
  · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, by omega⟩]
    omega

theorem half_moved {n p a c : ℕ} (hp : p ≤ 1) (hg : Good n a c) (h : c = a + 1 → (a - 1) % 2 = p) :
    halfStep (n + 2) p a = halfStep n p a ∧ halfStep (n + 2) p c = halfStep n p (c - 2) + 2 ∧
      halfStep (n + 2) p a < halfStep (n + 2) p c := by
  obtain ⟨h1, h2⟩ := hg
  have A : halfStep (n + 2) p a = halfStep n p a := by
    unfold halfStep; split_ifs <;> omega
  have C : halfStep (n + 2) p c = halfStep n p (c - 2) + 2 := by
    unfold halfStep; split_ifs <;> omega
  refine ⟨A, C, ?_⟩
  unfold halfStep
  split_ifs <;> omega

theorem min_pos_edge (P n v w : ℕ) :
    min (pos P n (EarLimit.edge v w).1) (pos P n (EarLimit.edge v w).2) = min (pos P n v) (pos P n w) ∧
    max (pos P n (EarLimit.edge v w).1) (pos P n (EarLimit.edge v w).2) = max (pos P n v) (pos P n w) := by
  unfold EarLimit.edge
  dsimp only
  rcases le_total v w with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ⟨rfl, rfl⟩
  · rw [min_eq_right h, max_eq_left h]; exact ⟨min_comm _ _, max_comm _ _⟩

theorem internal_reflE {n s : ℕ} (hs : s ≤ n + 2) {e : EarLimit.Edge} (he : EarLimit.Internal (n + 2) e) :
    EarLimit.Internal (n + 2) (reflE n s e) := by
  obtain ⟨h1, h2, h3⟩ := he
  unfold reflE EarLimit.Internal EarLimit.edge
  rw [refl_eq hs (show e.1 ≤ n + 2 by omega), refl_eq hs h2]
  dsimp only
  split_ifs <;> omega

theorem cross_reflE {n s : ℕ} (hs : s ≤ n + 2) {e f : EarLimit.Edge} (he : EarLimit.Internal (n + 2) e)
    (hf : EarLimit.Internal (n + 2) f) :
    EarLimit.Cross (reflE n s e) (reflE n s f) ↔ EarLimit.Cross e f := by
  obtain ⟨h1, h2, h3⟩ := he
  obtain ⟨k1, k2, k3⟩ := hf
  unfold reflE EarLimit.Cross EarLimit.edge
  rw [refl_eq hs (show e.1 ≤ n + 2 by omega), refl_eq hs h2, refl_eq hs (show f.1 ≤ n + 2 by omega), refl_eq hs k2]
  dsimp only
  split_ifs <;> omega

theorem halfStep_invol {N p z : ℕ} : halfStep N p (halfStep N p z) = z := by
  unfold halfStep; split_ifs <;> omega

theorem edge_halfStep (N p s t z : ℕ) :
    edge s t (halfStep N p z) = edge (halfStep N p s) (halfStep N p t) z := by
  have H (u : ℕ) : halfStep N p z = u ↔ z = halfStep N p u :=
    ⟨fun h => by rw [← h, halfStep_invol], fun h => by rw [h, halfStep_invol]⟩
  simp only [edge, Pi.sub_apply, vertex, H]

theorem colourParity_le {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n) (b : Bool) :
    colourParity χ hn b ≤ 1 := by unfold colourParity; split <;> decide

theorem wp_eq {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n) :
    wp χ = colourParity χ hn false := by
  unfold wp colourParity
  have : (∃ i : Fin n, i.val = 0 ∧ χ.colour i = false) ↔ χ.colour ⟨0, hn⟩ = false := by
    constructor
    · rintro ⟨i, hi, h⟩
      have : i = ⟨0, hn⟩ := Fin.ext hi
      rwa [← this]
    · exact fun h => ⟨_, rfl, h⟩
  simp only [this]

theorem parity_true {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n) :
    colourParity χ hn true = 1 - colourParity χ hn false := by
  unfold colourParity
  cases χ.colour ⟨0, hn⟩ <;> simp

/-- The map `τ_b` of the labels is a reflection of the polygon (Fomin and Zelevinsky, Proposition 3.14 (1)). -/
theorem tau_lab [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n) (P : ℕ)
    (b : Bool) {e : EarLimit.Edge} (he : EarLimit.Internal (n + 2) e) :
    F32.tauC (F44.Bridge.to32 χ) b (lab P n e) = lab P n (reflE n (ctr P n (colourParity χ hn b)) e) := by
  have hp := colourParity_le χ hn b
  have hcol := colour_iff_parity χ hn b
  have hprod := colour_product_coordinates χ hn b (lab P n e)
  generalize colourParity χ hn b = p at *
  have hs := ctr_le P n p
  apply edgeCoordinates_injective n
  rw [coords_lab (internal_reflE hs he)]
  unfold reflE
  rw [(min_pos_edge _ _ _ _).1, (min_pos_edge _ _ _ _).2]
  have he1 : e.1 ≤ n + 2 := by obtain ⟨h1, h2, -⟩ := he; omega
  rw [pos_refl hp he1, pos_refl hp he.2.1]
  have hg := good_of_internal (P := P) he
  have hc := coords_lab (P := P) he
  have hmm : (pos P n e.1 = min (pos P n e.1) (pos P n e.2) ∧ pos P n e.2 = max (pos P n e.1) (pos P n e.2)) ∨
      (pos P n e.2 = min (pos P n e.1) (pos P n e.2) ∧ pos P n e.1 = max (pos P n e.1) (pos P n e.2)) := by omega
  have hA : min (halfStep (n + 2) p (pos P n e.1)) (halfStep (n + 2) p (pos P n e.2)) =
      min (halfStep (n + 2) p (min (pos P n e.1) (pos P n e.2))) (halfStep (n + 2) p (max (pos P n e.1) (pos P n e.2))) := by
    rcases hmm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, min_comm]
  have hB : max (halfStep (n + 2) p (pos P n e.1)) (halfStep (n + 2) p (pos P n e.2)) =
      max (halfStep (n + 2) p (min (pos P n e.1) (pos P n e.2))) (halfStep (n + 2) p (max (pos P n e.1) (pos P n e.2))) := by
    rcases hmm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, max_comm]
  rw [hA, hB]
  clear hA hB hmm
  generalize min (pos P n e.1) (pos P n e.2) = a at *
  generalize max (pos P n e.1) (pos P n e.2) = c at *
  obtain ⟨h1, h2⟩ := hg
  unfold F32.tauC
  split_ifs with hx
  · obtain ⟨i, hi, hE⟩ := hx
    have hE' : lab P n e = -simpleRoot i := hE
    have hi' : ¬ i.val % 2 = p := fun h => hi ((hcol i).2 h)
    rw [hE', coords_neg_simple] at hc
    obtain ⟨q1, q2⟩ := edge_inj (by omega) hc
    obtain ⟨r1, r2⟩ := half_fixed (n := n) i.isLt hp hi'
    have hc2 : c = i.val + 2 := by omega
    rw [hE', coords_neg_simple, q1, hc2, r1, r2]
    congr 1 <;> omega
  · funext z
    refine (hprod z).trans ?_
    rw [hc, edge_halfStep]
    have hx' : c = a + 1 → (a - 1) % 2 = p := by
      intro hca
      by_contra hne
      refine hx ⟨⟨a - 1, by omega⟩, fun h => hne ((hcol _).1 h), ?_⟩
      apply edgeCoordinates_injective n
      refine hc.trans ?_
      refine Eq.trans ?_ (coords_neg_simple (⟨a - 1, by omega⟩ : Fin n)).symm
      dsimp only
      congr 1 <;> omega
    obtain ⟨r1, r2, r3⟩ := half_moved hp ⟨h1, h2⟩ hx'
    rw [min_eq_left r3.le, max_eq_right r3.le, r1, r2]
    rfl

theorem rot_vertex {P n p v : ℕ} (hP : p = if P = 0 then 0 else 1) (hv : v ≤ n + 2) :
    refl n (ctr P n (1 - p)) (refl n (ctr P n p) v) = (v + 1) % (n + 3) := by
  rw [refl_eq (ctr_le _ _ _) refl_le, refl_eq (ctr_le _ _ _) hv]
  have h1 : (v + 1) % (n + 3) = if v = n + 2 then 0 else v + 1 := by
    split_ifs with h
    · subst h; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  by_cases h0 : P = 0
  · simp only [h0, ite_true] at hP
    subst hP
    simp only [ctr, h0, ite_true, Nat.sub_zero, one_ne_zero, ite_false, ite_eq_left hv]
    split_ifs <;> omega
  · simp only [h0, ite_false] at hP
    subst hP
    simp only [ctr, h0, ite_true, Nat.sub_self, one_ne_zero, ite_false]
    by_cases hv0 : v ≤ 0
    · simp only [ite_eq_left hv0]; split_ifs <;> omega
    · simp only [ite_eq_right hv0]; split_ifs <;> omega

theorem rotE_eq {P n p : ℕ} (hP : p = if P = 0 then 0 else 1) {e : EarLimit.Edge} (he : EarLimit.Internal (n + 2) e) :
    reflE n (ctr P n (1 - p)) (reflE n (ctr P n p) e) = rotE n e := by
  have hr : ∀ v, v ≤ n + 2 → refl n (ctr P n (1 - p)) (refl n (ctr P n p) v) = (v + 1) % (n + 3) :=
    fun v hv => rot_vertex hP hv
  obtain ⟨h1, h2, -⟩ := he
  unfold rotE
  rw [← hr e.1 (by omega), ← hr e.2 h2]
  unfold reflE EarLimit.edge
  dsimp only
  rcases le_total (refl n (ctr P n p) e.1) (refl n (ctr P n p) e.2) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, min_comm, max_comm]

section Rot

variable [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)

include hn in
/-- `S = τ_b` is the reflection for the black nodes. -/
theorem dict_sphi {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) :
    dict χ (Sphi χ a) = reflE n (if wp χ = 0 then 0 else 1) (dict χ a) := by
  have h := tau_lab χ hn (wp χ) true (dict_internal χ ha)
  rw [lab_dict χ ha, ← F44.Bridge.sphi_eq_tau cs χ a, parity_true, ← wp_eq χ hn] at h
  have hc : ctr (wp χ) n (1 - wp χ) = if wp χ = 0 then 0 else 1 := by
    have := colourParity_le χ hn false
    rw [← wp_eq χ hn] at this
    unfold ctr; split_ifs <;> omega
  rw [h, dict_lab χ (internal_reflE (ctr_le _ _ _) (dict_internal χ ha)), hc]

include hn in
/-- `S R = τ_w` is the reflection for the white nodes. -/
theorem dict_srphi {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) :
    dict χ (Sphi χ (Rphi χ a)) = reflE n (if wp χ = 0 then n + 2 else 0) (dict χ a) := by
  have h := tau_lab χ hn (wp χ) false (dict_internal χ ha)
  rw [lab_dict χ ha, ← F44.Bridge.srphi_eq_tau cs χ ha, ← wp_eq χ hn] at h
  have hc : ctr (wp χ) n (wp χ) = if wp χ = 0 then n + 2 else 0 := by
    unfold ctr; split_ifs <;> rfl
  rw [h, dict_lab χ (internal_reflE (ctr_le _ _ _) (dict_internal χ ha)), hc]

include hn in
/-- The rotation: `φ(R a) = ρ(φ a)`. -/
theorem dict_rphi {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) : dict χ (Rphi χ a) = rotE n (dict χ a) := by
  have hR : Rphi χ a = Sphi χ (Sphi χ (Rphi χ a)) :=
    (F44.Bridge.sphi_sphi cs χ ((F44.Bridge.rphi_bijOn cs χ).mapsTo ha)).symm
  rw [hR, dict_sphi χ hn (F44.Bridge.srphi_mem_aPos cs χ ha), dict_srphi χ hn ha]
  have hw := colourParity_le χ hn false
  rw [← wp_eq χ hn] at hw
  have H := rotE_eq (P := wp χ) (p := wp χ) (by split_ifs <;> omega) (dict_internal χ ha)
  rw [← H]
  congr 1
  · unfold ctr; split_ifs <;> omega
  · congr 1; unfold ctr; split_ifs <;> rfl

theorem cross_rotE {e f : EarLimit.Edge} (he : EarLimit.Internal (n + 2) e) (hf : EarLimit.Internal (n + 2) f) :
    EarLimit.Cross (rotE n e) (rotE n f) ↔ EarLimit.Cross e f := by
  rw [← rotE_eq (P := 0) (p := 0) rfl he, ← rotE_eq (P := 0) (p := 0) rfl hf,
    cross_reflE (ctr_le _ _ _) (internal_reflE (ctr_le _ _ _) he) (internal_reflE (ctr_le _ _ _) hf),
    cross_reflE (ctr_le _ _ _) he hf]

end Rot

end DICTA

/-! Part D: compatibility is "not crossing"; the level formula; the time formula; the lifts; clusters and triangulations. -/

namespace DICTA

open F16

variable {n : ℕ} {W : Type} [Group W]

/-! ## The snake -/

theorem snake_internal {P n k : ℕ} (hk : k < n) : EarLimit.Internal (n + 2) (snake P n k) := by
  unfold snake EarLimit.Internal
  split_ifs <;> dsimp only <;> omega

theorem pos_zero (n v : ℕ) : pos 0 n v = if 2 * v ≤ n + 2 then 2 * v else 2 * (n + 3 - v) - 1 := rfl

theorem pos_ne {P n v : ℕ} (hP : P ≠ 0) (hv : v ≠ 0) (hv' : v ≤ n + 2) :
    pos P n v = if n + 4 ≤ 2 * v then 2 * (n + 3 - v) else 2 * v - 1 := by
  unfold pos pos0
  rw [ite_eq_right hP, ite_eq_right hv]
  split_ifs <;> omega

theorem places_snake {P n k : ℕ} (hk : k < n) :
    min (pos P n (snake P n k).1) (pos P n (snake P n k).2) = k + 1 ∧
      max (pos P n (snake P n k).1) (pos P n (snake P n k).2) = k + 2 := by
  obtain ⟨m, hm | hm⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  · subst hm
    have e1 : 2 * m % 2 = 0 := by omega
    have e2 : 2 * m / 2 = m := by omega
    unfold snake
    simp only [e1, e2, ite_true]
    by_cases hP : P = 0
    · subst hP
      rw [pos_zero, pos_zero]
      split_ifs <;> omega
    · rw [pos_ne hP (by omega) (by omega), pos_ne hP (by omega) (by omega)]
      split_ifs <;> omega
  · subst hm
    have e1 : ¬ (2 * m + 1) % 2 = 0 := by omega
    have e2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    unfold snake
    simp only [e1, e2, ite_false]
    by_cases hP : P = 0
    · subst hP
      simp only [ite_true]
      rw [pos_zero, pos_zero]
      split_ifs <;> omega
    · simp only [hP, ite_false]
      rw [pos_ne hP (by omega) (by omega), pos_ne hP (by omega) (by omega)]
      split_ifs <;> omega

theorem lab_snake {P : ℕ} (i : Fin n) : lab P n (snake P n i.val) = -simpleRoot i := by
  apply edgeCoordinates_injective n
  rw [coords_lab (snake_internal i.isLt), coords_neg_simple, (places_snake i.isLt).1, (places_snake i.isLt).2]
  rfl

/-- A diagonal crosses the diagonal `k` of the snake if and only if its ends lie on the two sides in the zigzag order. -/
theorem cross_snake {P n k : ℕ} (hk : k < n) {f : EarLimit.Edge} (hf : EarLimit.Internal (n + 2) f) :
    EarLimit.Cross (snake P n k) f ↔
      min (pos P n f.1) (pos P n f.2) ≤ k ∧ k + 3 ≤ max (pos P n f.1) (pos P n f.2) := by
  obtain ⟨h1, h2, h3⟩ := hf
  obtain ⟨x, y⟩ := f
  dsimp only at h1 h2 h3 ⊢
  obtain ⟨m, hm | hm⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  · subst hm
    have e1 : 2 * m % 2 = 0 := by omega
    have e2 : 2 * m / 2 = m := by omega
    unfold snake EarLimit.Cross
    simp only [e1, e2, ite_true]
    unfold pos pos0
    split_ifs <;> omega
  · subst hm
    have e1 : ¬ (2 * m + 1) % 2 = 0 := by omega
    have e2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    unfold snake EarLimit.Cross
    simp only [e1, e2, ite_false]
    by_cases hP : P = 0
    · simp only [hP, ite_true]
      unfold pos pos0
      split_ifs <;> omega
    · simp only [hP, ite_false]
      unfold pos pos0
      split_ifs <;> omega

/-- The coefficient of `α_i` in a label is `0` if and only if the diagonal is not the diagonal `i` of the snake and does not
cross it. -/
theorem lab_apply_eq_zero {P : ℕ} (i : Fin n) {f : EarLimit.Edge} (hf : EarLimit.Internal (n + 2) f) :
    lab P n f i = 0 ↔ f ≠ snake P n i.val ∧ ¬ EarLimit.Cross (snake P n i.val) f := by
  have hg := good_of_internal (P := P) hf
  have hs := places_snake (P := P) i.isLt
  have hne : f = snake P n i.val ↔
      (min (pos P n f.1) (pos P n f.2) = i.val + 1 ∧ max (pos P n f.1) (pos P n f.2) = i.val + 2) := by
    constructor
    · rintro rfl; exact hs
    · rintro ⟨h1, h2⟩
      exact edge_ext_places (P := P) hf (snake_internal i.isLt) (h1.trans hs.1.symm) (h2.trans hs.2.symm)
  rw [cross_snake i.isLt hf, ne_eq, hne]
  simp only [lab, Finsupp.equivFunOnFinite_symm_apply_apply]
  generalize min (pos P n f.1) (pos P n f.2) = a at *
  generalize max (pos P n f.1) (pos P n f.2) = b at *
  obtain ⟨h1, h2⟩ := hg
  split_ifs <;> norm_num <;> omega

/-! ## Compatibility -/

section Compat

variable [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)

theorem dict_neg_simple (i : Fin n) : dict χ (-simpleRoot i) = snake (wp χ) n i.val := by
  rw [← lab_snake (P := wp χ) i, dict_lab χ (snake_internal i.isLt)]

include hn in
theorem compat_base (i : Fin n) {b : Fin n →₀ ℝ} (hb : b ∈ aPos cs) :
    Compat χ (-simpleRoot i) b ↔
      -simpleRoot i ≠ b ∧ ¬ EarLimit.Cross (dict χ (-simpleRoot i)) (dict χ b) := by
  have hirr := path_irreducible hn
  have h0 : Compat χ (-simpleRoot i) b ↔ b i = 0 := by
    rcases (F16.mem_aPos cs b).mp hb with h | ⟨j, rfl⟩
    · exact F44.Bridge.compat_neg_simpleRoot cs hirr χ i h
    · by_cases hij : i = j
      · subst hij
        refine iff_of_false (F44.Bridge.not_compat_self cs hirr χ _) ?_
        simp [simpleRoot]
      · refine iff_of_true (F44.Bridge.compat_neg_neg cs hirr χ hij) ?_
        simp [simpleRoot, Finsupp.single_apply, Ne.symm hij]
  have hv := lab_apply_eq_zero (P := wp χ) i (dict_internal χ hb)
  rw [lab_dict χ hb] at hv
  rw [h0, hv, dict_neg_simple]
  refine and_congr_left fun _ => not_congr ?_
  constructor
  · intro h
    rw [← lab_dict χ hb, h, lab_snake]
  · intro h
    rw [← h, dict_neg_simple]

/-- Every label is `R^m(-α_i)` for some `m` and `i`. -/
theorem exists_orbit (hn : 0 < n) {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) :
    ∃ (m : ℕ) (i : Fin n), a = (Rphi χ)^[m] (-simpleRoot i) := by
  obtain ⟨-, h⟩ := HXT41.levIdx_spec cs (path_irreducible hn) χ ha
  unfold lev at h
  split_ifs at h with hp
  · obtain ⟨x, ⟨j, -, rfl⟩, hx⟩ := h
    exact ⟨_, j, hx.symm⟩
  · obtain ⟨x, ⟨j, hj, rfl⟩, hx⟩ := h
    refine ⟨HXT41.levIdx χ a / 2 + 1, j, ?_⟩
    rw [Function.iterate_succ_apply, F44.Vert.rphi_black χ hj, hx]

theorem iter_mem (m : ℕ) {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) : (Rphi χ)^[m] a ∈ aPos cs := by
  induction m with
  | zero => exact ha
  | succ m ih => rw [Function.iterate_succ_apply']; exact (F44.Bridge.rphi_bijOn cs χ).mapsTo ih

include hn in
/-- Compatibility is "different and not crossing". -/
theorem compat_iff {a b : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ a b ↔ a ≠ b ∧ ¬ EarLimit.Cross (dict χ a) (dict χ b) := by
  have hirr := path_irreducible hn
  obtain ⟨m, i, rfl⟩ := exists_orbit χ hn ha
  clear ha
  have hi := F44.Vert.neg_simpleRoot_mem_aPos cs i
  induction m generalizing b with
  | zero => exact compat_base χ hn i hb
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hx := iter_mem χ m hi
    generalize (Rphi χ)^[m] (-simpleRoot i) = x at *
    obtain ⟨y, hy, rfl⟩ := (F44.Bridge.rphi_bijOn cs χ).surjOn hb
    by_cases hxy : x = y
    · subst hxy
      exact iff_of_false (F44.Bridge.not_compat_self cs hirr χ _) (fun h => h.1 rfl)
    · refine (F44.Bridge.compat_rphi cs hirr χ hx hy hxy).trans ((ih hy).trans ?_)
      rw [dict_rphi χ hn hx, dict_rphi χ hn hy,
        cross_rotE (dict_internal χ hx) (dict_internal χ hy)]
      refine and_congr_left fun _ => not_congr ?_
      exact ((F44.Bridge.rphi_bijOn cs χ).injOn.eq_iff hx hy).symm

end Compat

/-! ## The level formula -/

theorem rotE_sum {e : EarLimit.Edge} (he : EarLimit.Internal (n + 2) e) :
    (rotE n e).1 + (rotE n e).2 ≡ e.1 + e.2 + 2 [MOD n + 3] := by
  obtain ⟨h1, h2, -⟩ := he
  have hx : (e.1 + 1) % (n + 3) = e.1 + 1 := Nat.mod_eq_of_lt (by omega)
  have hs : (rotE n e).1 + (rotE n e).2 = (e.1 + 1) % (n + 3) + (e.2 + 1) % (n + 3) := min_add_max _ _
  rw [hs, hx]
  exact ((Nat.mod_modEq (e.2 + 1) (n + 3)).add_left (e.1 + 1)).trans (by
    rw [show e.1 + 1 + (e.2 + 1) = e.1 + e.2 + 2 by omega])

section Level

variable [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)

include hn in
theorem iter_sum (m : ℕ) {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) :
    (dict χ ((Rphi χ)^[m] a)).1 + (dict χ ((Rphi χ)^[m] a)).2 ≡ (dict χ a).1 + (dict χ a).2 + 2 * m [MOD n + 3] := by
  induction m with
  | zero => exact Nat.ModEq.refl _
  | succ m ih =>
    rw [Function.iterate_succ_apply', dict_rphi χ hn (iter_mem χ m ha)]
    refine (rotE_sum (dict_internal χ (iter_mem χ m ha))).trans ((ih.add_right 2).trans ?_)
    rw [show (dict χ a).1 + (dict χ a).2 + 2 * m + 2 = (dict χ a).1 + (dict χ a).2 + 2 * (m + 1) by ring]

theorem wp_le (hn : 0 < n) : wp χ = 0 ∨ wp χ = 1 := by
  have := colourParity_le χ hn false
  rw [← wp_eq χ hn] at this
  omega

include hn in
/-- The sum of the ends of the snake diagonal `j`: `-κ` for a white node, `-κ - 1` for a black node. -/
theorem snake_sum (j : Fin n) (b : Bool) (hj : χ.colour j = b) :
    (snake (wp χ) n j.val).1 + (snake (wp χ) n j.val).2 + kap χ + (if b then 1 else 0) ≡ 0 [MOD n + 3] := by
  have hc := (colour_iff_parity χ hn b j).1 hj
  have hj' := j.isLt
  have key : ∃ q, (snake (wp χ) n j.val).1 + (snake (wp χ) n j.val).2 + kap χ + (if b then 1 else 0) = q * (n + 3) := by
    rcases wp_le χ hn with hw | hw
    · cases b
      · rw [← wp_eq χ hn, hw] at hc
        refine ⟨1, ?_⟩
        simp only [snake, kap, hw, hc, ite_true]
        simp
        omega
      · rw [parity_true, ← wp_eq χ hn, hw] at hc
        refine ⟨1, ?_⟩
        simp only [snake, kap, hw, hc, ite_true]
        simp
        omega
    · cases b
      · rw [← wp_eq χ hn, hw] at hc
        refine ⟨2, ?_⟩
        simp only [snake, kap, hw, hc, ite_true]
        simp
        omega
      · rw [parity_true, ← wp_eq χ hn, hw] at hc
        refine ⟨2, ?_⟩
        simp only [snake, kap, hw, hc, ite_true]
        simp
        omega
  obtain ⟨q, hq⟩ := key
  rw [hq]
  exact (Nat.modEq_zero_iff_dvd).2 (dvd_mul_left _ _)

include hn in
/-- the level of a label is `i + j + κ` modulo `L = n + 3`. -/
theorem level_eq {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) :
    HXT41.levIdx χ a = ((dict χ a).1 + (dict χ a).2 + kap χ) % (n + 3) := by
  obtain ⟨hle, h⟩ := HXT41.levIdx_spec cs (path_irreducible hn) χ ha
  rw [typeA_order χ hn] at hle
  suffices H : (dict χ a).1 + (dict χ a).2 + kap χ ≡ HXT41.levIdx χ a [MOD n + 3] by
    rw [H, Nat.mod_eq_of_lt (by omega)]
  generalize HXT41.levIdx χ a = p at *
  unfold lev at h
  split_ifs at h with hp
  · obtain ⟨x, ⟨j, hj, rfl⟩, rfl⟩ := h
    have h1 := (iter_sum χ hn (p / 2) (F44.Vert.neg_simpleRoot_mem_aPos cs j)).add_right (kap χ)
    have h2 := (snake_sum χ hn j false hj).add_right p
    rw [dict_neg_simple] at h1
    refine h1.trans ?_
    convert h2 using 1
    · simp only [Bool.false_eq_true, ite_false]; omega
    · omega
  · obtain ⟨x, ⟨j, hj, rfl⟩, rfl⟩ := h
    have h1 := (iter_sum χ hn (p / 2 + 1) (F44.Vert.neg_simpleRoot_mem_aPos cs j)).add_right (kap χ)
    have h2 := (snake_sum χ hn j true hj).add_right p
    rw [dict_neg_simple, Function.iterate_succ_apply, F44.Vert.rphi_black χ hj] at h1
    refine h1.trans ?_
    convert h2 using 1
    · simp only [ite_true]; omega
    · omega

/-- The time difference `w1 + w2 + 1 - i - j` of `a = (i, j)` and `b = (w1, w2)` (the `stepE` of the area form). -/
def stepE (a b : EarLimit.Edge) : ℤ := (b.1 + b.2 + 1 : ℤ) - (a.1 + a.2)

include hn in

theorem elapsed_eq {a b : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    F79.elapsed χ (HXT41.levIdx χ b + 1) a =
      if HXT41.levIdx χ b = n + 2 ∧ HXT41.levIdx χ a = 0 then (n : ℤ) + 3
      else stepE (dict χ a) (dict χ b) % ((n : ℤ) + 3) := by
  have h1 := level_eq χ hn ha
  have h2 := level_eq χ hn hb
  have l1 : HXT41.levIdx χ a < n + 3 := by rw [h1]; exact Nat.mod_lt _ (by omega)
  have l2 : HXT41.levIdx χ b < n + 3 := by rw [h2]; exact Nat.mod_lt _ (by omega)
  have d1 := Nat.div_add_mod ((dict χ a).1 + (dict χ a).2 + kap χ) (n + 3)
  have d2 := Nat.div_add_mod ((dict χ b).1 + (dict χ b).2 + kap χ) (n + 3)
  rw [← h1] at d1
  rw [← h2] at d2
  generalize ((dict χ a).1 + (dict χ a).2 + kap χ) / (n + 3) = q1 at d1
  generalize ((dict χ b).1 + (dict χ b).2 + kap χ) / (n + 3) = q2 at d2
  have hstep : stepE (dict χ a) (dict χ b) =
      ((HXT41.levIdx χ b : ℤ) + 1 - HXT41.levIdx χ a) + ((n : ℤ) + 3) * ((q2 : ℤ) - q1) := by
    unfold stepE
    have e1 := congrArg (Nat.cast : ℕ → ℤ) d1
    have e2 := congrArg (Nat.cast : ℕ → ℤ) d2
    push_cast at e1 e2
    linarith
  rw [hstep, Int.add_mul_emod_self_left]
  unfold F79.elapsed
  rw [typeA_order χ hn]
  generalize HXT41.levIdx χ a = x at *
  generalize HXT41.levIdx χ b = y at *
  clear h1 h2 d1 d2 hstep
  by_cases hc : y = n + 2 ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := hc
    simp
    ring
  · rw [ite_eq_right hc]
    split_ifs with hxy
    · rw [Int.emod_eq_of_lt (by push_cast; omega) (by push_cast; omega)]
      push_cast; ring
    · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by push_cast; omega) (by push_cast; omega)]
      push_cast; ring

include hn in

theorem sin_elapsed {a b : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Real.sin (Real.pi * (F79.elapsed χ (HXT41.levIdx χ b + 1) a : ℝ) / ((χ.order : ℝ) + 2)) =
      Real.sin (Real.pi * ((stepE (dict χ a) (dict χ b) % ((n : ℤ) + 3) : ℤ) : ℝ) / ((n : ℝ) + 3)) := by
  have ho : ((χ.order : ℝ) + 2) = (n : ℝ) + 3 := by rw [typeA_order χ hn]; push_cast; ring
  have hL : ((n : ℝ) + 3) ≠ 0 := by positivity
  rw [ho, elapsed_eq χ hn ha hb]
  split_ifs with hc
  · have h1 := level_eq χ hn ha
    have h2 := level_eq χ hn hb
    rw [hc.2] at h1
    rw [hc.1] at h2
    have d1 := Nat.div_add_mod ((dict χ a).1 + (dict χ a).2 + kap χ) (n + 3)
    have d2 := Nat.div_add_mod ((dict χ b).1 + (dict χ b).2 + kap χ) (n + 3)
    rw [← h1] at d1
    rw [← h2] at d2
    generalize ((dict χ a).1 + (dict χ a).2 + kap χ) / (n + 3) = q1 at d1
    generalize ((dict χ b).1 + (dict χ b).2 + kap χ) / (n + 3) = q2 at d2
    have hstep : stepE (dict χ a) (dict χ b) = ((n : ℤ) + 3) * ((q2 : ℤ) - q1 + 1) := by
      unfold stepE
      have e1 := congrArg (Nat.cast : ℕ → ℤ) d1
      have e2 := congrArg (Nat.cast : ℕ → ℤ) d2
      push_cast at e1 e2
      linarith
    rw [hstep, Int.mul_emod_right]
    push_cast
    rw [mul_div_assoc, div_self hL]
    simp
  · rfl

end Level

end DICTA

namespace DICTA

open F16

variable {n : ℕ} {W : Type} [Group W]

/-! ## The numbering `ζ` and the vectors `U` -/

theorem zeta_of {P n r : ℕ} {m : ℤ} (q : ℤ) (hm : m = r + ((n : ℤ) + 1) * q) (hr : r ≤ n) :
    zeta P n m = if P = 0 then (if 2 * r ≤ n then 2 * r else 2 * (n + 1 - r) - 1)
      else (if 2 * r + 1 ≤ n then 2 * r + 1 else 2 * (n + 1 - r) - 2) := by
  have h : (m % ((n : ℤ) + 1)).toNat = r := by
    rw [hm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega)]
    exact Int.toNat_natCast r
  unfold zeta
  simp only [h]

/-- Each integer is `r + (n+1) q` with `0 ≤ r ≤ n`. -/
theorem residue (n : ℕ) (m : ℤ) : ∃ (r : ℕ) (q : ℤ), m = r + ((n : ℤ) + 1) * q ∧ r ≤ n := by
  have h0 : (0 : ℤ) < (n : ℤ) + 1 := by positivity
  have h1 := Int.emod_nonneg m h0.ne'
  have h2 := Int.emod_lt_of_pos m h0
  refine ⟨(m % ((n : ℤ) + 1)).toNat, m / ((n : ℤ) + 1), ?_, by omega⟩
  rw [Int.toNat_of_nonneg h1]
  exact (Int.emod_add_mul_ediv m _).symm

theorem zeta_le (P n : ℕ) (m : ℤ) : zeta P n m ≤ n := by
  obtain ⟨r, q, hm, hr⟩ := residue n m
  rw [zeta_of q hm hr]
  split_ifs <;> omega

theorem zeta_add_period (P n : ℕ) (m : ℤ) : zeta P n (m + (n + 1)) = zeta P n m := by
  unfold zeta
  rw [Int.add_emod_right]

theorem uvec_period (P n : ℕ) (m : ℤ) : uvec P n (m + (n + 1)) = uvec P n m := by
  unfold uvec
  rw [zeta_add_period]

/-- The Coxeter element moves `ζ(m)` to `ζ(m+1)`. -/
theorem zeta_succ {P n : ℕ} (hP : P ≤ 1) (m : ℤ) :
    halfStep n (1 - P) (halfStep n P (zeta P n m)) = zeta P n (m + 1) := by
  obtain ⟨r, q, hm, hr⟩ := residue n m
  have h1 : zeta P n (m + 1) = if r = n then (if P = 0 then 0 else if 1 ≤ n then 1 else 0) else
      if P = 0 then (if 2 * (r + 1) ≤ n then 2 * (r + 1) else 2 * (n + 1 - (r + 1)) - 1)
      else (if 2 * (r + 1) + 1 ≤ n then 2 * (r + 1) + 1 else 2 * (n + 1 - (r + 1)) - 2) := by
    split_ifs with h
    all_goals first
      | (rw [zeta_of (r := 0) (q + 1) (by rw [hm, h]; push_cast; ring) (by omega)]; split_ifs <;> omega)
      | (rw [zeta_of (r := r + 1) q (by rw [hm]; push_cast; ring) (by omega)]; split_ifs <;> omega)
  rw [h1, zeta_of q hm hr]
  have hP' : P = 0 ∨ P = 1 := by omega
  rcases hP' with rfl | rfl
  · simp only [ite_true, Nat.sub_zero]
    by_cases h : 2 * r ≤ n
    · simp only [ite_eq_left h]
      have e : halfStep n 0 (2 * r) = if 2 * r < n then 2 * r + 1 else 2 * r := by
        unfold halfStep; split_ifs <;> omega
      rw [e]
      unfold halfStep
      split_ifs <;> omega
    · simp only [ite_eq_right h]
      have e : halfStep n 0 (2 * (n + 1 - r) - 1) = 2 * (n + 1 - r) - 2 := by
        unfold halfStep; split_ifs <;> omega
      rw [e]
      unfold halfStep
      split_ifs <;> omega
  · simp only [one_ne_zero, ite_false, Nat.sub_self]
    by_cases h : 2 * r + 1 ≤ n
    · simp only [ite_eq_left h]
      have e : halfStep n 1 (2 * r + 1) = if 2 * r + 1 < n then 2 * r + 2 else 2 * r + 1 := by
        unfold halfStep; split_ifs <;> omega
      rw [e]
      unfold halfStep
      split_ifs <;> omega
    · simp only [ite_eq_right h]
      have e : halfStep n 1 (2 * (n + 1 - r) - 2) = 2 * (n + 1 - r) - 2 - 1 := by
        unfold halfStep; split_ifs <;> omega
      rw [e]
      unfold halfStep
      split_ifs <;> omega

theorem coords_uvec (P n : ℕ) (m : ℤ) :
    edgeCoordinates n (uvec P n m) = if P = 0 then edge (zeta P n m) 0 else edge 0 (zeta P n m) := by
  have h := zeta_le P n m
  funext z
  rw [coords_apply]
  simp only [uvec, Finsupp.equivFunOnFinite_symm_apply_apply]
  generalize zeta P n m = s at *
  by_cases hP : P = 0
  · simp only [hP, ite_true, edge, Pi.sub_apply, vertex]
    split_ifs <;> first | omega | norm_num
  · simp only [hP, ite_false, edge, Pi.sub_apply, vertex]
    split_ifs <;> first | omega | norm_num

/-- The coordinates of a difference of two vectors `U`. -/
theorem coords_udiff (P n : ℕ) (a b : ℤ) :
    edgeCoordinates n (uvec P n a - uvec P n b) =
      if P = 0 then edge (zeta P n a) (zeta P n b) else edge (zeta P n b) (zeta P n a) := by
  rw [map_sub, coords_uvec, coords_uvec]
  split_ifs <;> simp only [edge] <;> abel

section Lift

variable [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)

include hn in
/-- The Coxeter element moves the differences of the vectors `U` by one step. -/
theorem cox_udiff (a b : ℤ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      (uvec (wp χ) n a - uvec (wp χ) n b) = uvec (wp χ) n (a + 1) - uvec (wp χ) n (b + 1) := by
  apply edgeCoordinates_injective n
  funext z
  have hw := wp_le χ hn
  rw [map_mul, Module.End.mul_apply, colour_product_coordinates χ hn, colour_product_coordinates χ hn, coords_udiff,
    coords_udiff, parity_true, ← wp_eq χ hn, ← zeta_succ (by omega), ← zeta_succ (by omega)]
  split_ifs <;> rw [edge_halfStep, edge_halfStep]

include hn in
theorem liftZ_step (e : EarLimit.Edge) (z : ℤ) :
    -F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (liftZ (uvec (wp χ) n) e z) =
      liftZ (uvec (wp χ) n) e (z + 1) := by
  unfold liftZ
  rw [map_smul, cox_udiff χ hn, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one, neg_smul]
  congr 3
  · congr 1; ring
  · congr 1; ring

include hn in
theorem liftZ_step_inv (e : EarLimit.Edge) (z : ℤ) :
    -F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) (liftZ (uvec (wp χ) n) e z) =
      liftZ (uvec (wp χ) n) e (z - 1) := by
  have h := liftZ_step χ hn e (z - 1)
  rw [sub_add_cancel] at h
  rw [← h, map_neg, neg_neg, F16.Glue.geometricRepresentation_inv_apply_apply]

include hn in
/-- a label is the lift of its diagonal at the time `levIdx a = i + j + κ + z L`. -/
theorem lift_base {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (z : ℤ)
    (hz : (HXT41.levIdx χ a : ℤ) = (dict χ a).1 + (dict χ a).2 + kap χ + z * ((n : ℤ) + 3)) :
    a = liftZ (uvec (wp χ) n) (dict χ a) z := by
  have hl : HXT41.levIdx χ a < n + 3 := by rw [level_eq χ hn ha]; exact Nat.mod_lt _ (by omega)
  have hi := dict_internal χ ha
  have hc := coords_lab (P := wp χ) hi
  rw [lab_dict χ ha] at hc
  apply edgeCoordinates_injective n
  rw [hc]
  obtain ⟨h1, h2, h3⟩ := hi
  generalize dict χ a = e at *
  obtain ⟨i, j⟩ := e
  dsimp only at *
  have hw := wp_le χ hn
  unfold kap at hz
  unfold liftZ
  rw [map_smul, coords_udiff]
  dsimp only
  rcases hw with hw | hw
  · simp only [hw, ite_true, Nat.cast_zero, add_zero] at hz ⊢
    have hz' : z = 0 ∧ i + j ≤ n + 2 ∨ z = -1 ∧ n + 3 ≤ i + j := by
      have u1 : -2 < z := by by_contra hh; nlinarith
      have u2 : z < 1 := by by_contra hh; nlinarith
      have : z = 0 ∨ z = -1 := by omega
      rcases this with rfl | rfl <;> omega
    rw [pos_zero, pos_zero]
    rcases hz' with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · rw [zeta_of (r := i) 0 (by push_cast; ring) (by omega),
        zeta_of (r := j - 1) 0 (by push_cast [show 1 ≤ j by omega]; ring) (by omega), zpow_zero, one_smul]
      simp only [ite_true]
      congr 1 <;> split_ifs <;> omega
    · rw [zeta_of (r := i - 1) 0 (by push_cast [show 1 ≤ i by omega]; ring) (by omega),
        zeta_of (r := j - 2) 0 (by push_cast [show 2 ≤ j by omega]; ring) (by omega)]
      simp only [ite_true]
      have sg : ∀ s t, ((-1 : ℝ) ^ (-1 : ℤ)) • edge s t = edge t s := by
        intro s t; rw [zpow_neg_one, inv_neg_one, neg_one_smul, edge, edge, neg_sub]
      rw [sg]
      congr 1 <;> split_ifs <;> omega
  · simp only [hw, one_ne_zero, ite_false] at hz ⊢
    push_cast at hz
    have hz' : z = -1 ∧ i + j ≤ n + 3 ∨ z = -2 ∧ n + 4 ≤ i + j := by
      have u1 : -3 < z := by by_contra hh; nlinarith
      have u2 : z < 0 := by by_contra hh; nlinarith
      have : z = -1 ∨ z = -2 := by omega
      rcases this with rfl | rfl <;> omega
    rw [pos_ne one_ne_zero (by omega : j ≠ 0) h2]
    rcases hz' with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · have sg : ∀ s t, ((-1 : ℝ) ^ (-1 : ℤ)) • edge s t = edge t s := by
        intro s t; rw [zpow_neg_one, inv_neg_one, neg_one_smul, edge, edge, neg_sub]
      rw [sg, zeta_of (m := (j : ℤ) + -1 - 1) (r := j - 2) 0 (by push_cast [show 2 ≤ j by omega]; ring) (by omega)]
      by_cases hi0 : i = 0
      · subst hi0
        rw [zeta_of (m := ((0 : ℕ) : ℤ) + -1) (r := n) (-1) (by push_cast; ring) le_rfl]
        simp only [pos, pos0, one_ne_zero, ite_false, ite_true]
        congr 1 <;> split_ifs <;> omega
      · rw [pos_ne one_ne_zero hi0 (by omega),
          zeta_of (m := (i : ℤ) + -1) (r := i - 1) 0 (by push_cast [show 1 ≤ i by omega]; ring) (by omega)]
        simp only [one_ne_zero, ite_false]
        congr 1 <;> split_ifs <;> omega
    · have sg : ∀ s t, ((-1 : ℝ) ^ (-2 : ℤ)) • edge s t = edge s t := by
        intro s t; norm_num
      rw [sg, pos_ne one_ne_zero (by omega : i ≠ 0) (by omega),
        zeta_of (m := (i : ℤ) + -2) (r := i - 2) 0 (by push_cast [show 2 ≤ i by omega]; ring) (by omega),
        zeta_of (m := (j : ℤ) + -2 - 1) (r := j - 3) 0 (by push_cast [show 3 ≤ j by omega]; ring) (by omega)]
      simp only [one_ne_zero, ite_false]
      congr 1 <;> split_ifs <;> omega

/-- `deck χ (k+1) = -c ∘ deck χ k`. -/
theorem deck_succ (k : ℤ) (v : Fin n →₀ ℝ) :
    deck χ (k + 1) v =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (deck χ k v) := by
  have hs : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one]
  rw [deck, deck, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hs, neg_smul, add_comm k 1, zpow_add,
    zpow_one, map_mul, Module.End.mul_apply]

include hn in
/-- `(-c)^k a` is the lift of the diagonal of `a` at the time `levIdx a + k L`. -/
theorem lift_deck {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (z : ℤ)
    (hz : (HXT41.levIdx χ a : ℤ) = (dict χ a).1 + (dict χ a).2 + kap χ + z * ((n : ℤ) + 3)) (k : ℤ) :
    deck χ k a = liftZ (uvec (wp χ) n) (dict χ a) (z + k) := by
  induction k using Int.induction_on with
  | zero =>
    rw [add_zero, ← lift_base χ hn ha z hz]
    simp [deck]
  | succ k ih => rw [deck_succ, ih, liftZ_step χ hn, add_assoc]
  | pred k ih =>
    have h := deck_succ χ (-(k : ℤ) - 1) a
    rw [sub_add_cancel, ih, ← sub_add_cancel (z + -(k : ℤ)) 1, ← liftZ_step χ hn, neg_inj] at h
    have := F16.Glue.geometricRepresentation_apply_injective cs (χ.prod true * χ.prod false) h
    rw [← this]
    congr 1
    ring

include hn in

theorem winLift_eq {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) (z : ℤ)
    (hz : (HXT41.levIdx χ a : ℤ) = (dict χ a).1 + (dict χ a).2 + kap χ + z * ((n : ℤ) + 3)) (θ : ℕ) :
    F79.winLift χ θ a =
      liftZ (uvec (wp χ) n) (dict χ a) (if HXT41.levIdx χ a ≤ θ then z else z - 1) := by
  have hb := lift_base χ hn ha z hz
  unfold F79.winLift
  split_ifs with h
  · exact hb
  · conv_lhs => rw [hb]
    exact liftZ_step_inv χ hn _ z

include hn in
/-- The number `z` of the lift exists. -/
theorem exists_turn {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) :
    ∃ z : ℤ, (HXT41.levIdx χ a : ℤ) = (dict χ a).1 + (dict χ a).2 + kap χ + z * ((n : ℤ) + 3) := by
  have h := level_eq χ hn ha
  have d := Nat.div_add_mod ((dict χ a).1 + (dict χ a).2 + kap χ) (n + 3)
  rw [← h] at d
  refine ⟨-(((dict χ a).1 + (dict χ a).2 + kap χ) / (n + 3) : ℕ), ?_⟩
  generalize ((dict χ a).1 + (dict χ a).2 + kap χ) / (n + 3) = q at d
  have e := congrArg (Nat.cast : ℕ → ℤ) d
  push_cast at e
  linarith

include hn in
/-- The differences of the vectors `U` span the space. -/
theorem uvec_span : Submodule.span ℝ (Set.range fun p : ℤ × ℤ => uvec (wp χ) n p.1 - uvec (wp χ) n p.2) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ (hf trivial) (hg trivial)
  | single j t =>
    have H : Finsupp.single j t = t • simpleRoot j := by simp [simpleRoot, Finsupp.smul_single]
    rw [H]
    refine Submodule.smul_mem _ _ ?_
    have ha := F44.Vert.simpleRoot_mem_aPos cs j
    obtain ⟨z, hz⟩ := exists_turn χ hn ha
    rw [lift_base χ hn ha z hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩)

end Lift

/-! ## Clusters and triangulations -/

section Cluster

variable [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)

include hn in
/-- An enumerated cluster gives a triangulation. -/
theorem cluster_to_tri (a : Fin n → Fin n →₀ ℝ) (hinj : Function.Injective a)
    (hC : F74.IsCluster χ (Finset.univ.image a)) :
    ∃ T : EarLimit.Triangulation n, ∀ r, T.diag r = dict χ (a r) := by
  obtain ⟨hs, hc⟩ := (F16.CpfApi.mem_gammaC_iff χ _).mp hC.1
  have hm : ∀ r, a r ∈ Finset.univ.image a := fun r => Finset.mem_image_of_mem a (Finset.mem_univ r)
  refine ⟨⟨fun r => dict χ (a r), ?_, fun r => dict_internal χ (hs (hm r)), ?_⟩, fun r => rfl⟩
  · intro r s h
    exact hinj ((dict_bijOn χ).injOn (hs (hm r)) (hs (hm s)) h)
  · intro r s
    by_cases hrs : a r = a s
    · rw [hrs]
      unfold EarLimit.Cross
      omega
    · exact ((compat_iff χ hn (hs (hm r)) (hs (hm s))).1 (hc _ (hm r) _ (hm s) hrs)).2

include hn in
/-- A triangulation gives an enumerated cluster. -/
theorem tri_to_cluster (T : EarLimit.Triangulation n) :
    ∃ a : Fin n → Fin n →₀ ℝ, Function.Injective a ∧ F74.IsCluster χ (Finset.univ.image a) ∧
      ∀ r, T.diag r = dict χ (a r) := by
  let a : Fin n → Fin n →₀ ℝ := fun r => lab (wp χ) n (T.diag r)
  have ha : ∀ r, a r ∈ aPos cs := fun r => lab_mem_aPos cs _ (T.internal r)
  have hd : ∀ r, dict χ (a r) = T.diag r := fun r => dict_lab χ (T.internal r)
  have hinj : Function.Injective a := fun r s h => T.injective_diag (by rw [← hd r, ← hd s, h])
  have hg : Finset.univ.image a ∈ gammaC χ := by
    refine (F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
      exact ha r
    · intro x hx y hy hxy
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
      refine (compat_iff χ hn (ha r) (ha s)).2 ⟨hxy, ?_⟩
      rw [hd, hd]
      exact T.compatible r s
  refine ⟨a, hinj, ⟨hg, fun D hD hsub => ?_⟩, fun r => (hd r).symm⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  exact (F60.gamma_pure cs χ D hD).1

/-- Each cluster has an enumeration by `Fin n`. -/
theorem cluster_enum (C : Finset (Fin n →₀ ℝ)) (hC : F74.IsCluster χ C) :
    ∃ a : Fin n → Fin n →₀ ℝ, Function.Injective a ∧ C = Finset.univ.image a := by
  have hcard : C.card = n := by rw [F79.Base.clusterPure cs χ C hC, Fintype.card_fin]
  let e := C.equivFinOfCardEq hcard
  refine ⟨fun r => (e.symm r).1, fun r s h => e.symm.injective (Subtype.ext h), ?_⟩
  ext x
  constructor
  · intro hx
    exact Finset.mem_image.mpr ⟨e ⟨x, hx⟩, Finset.mem_univ _, by simp⟩
  · intro hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    exact (e.symm r).2

end Cluster

/--
(1) `φ` is a bijection from the almost positive roots to the diagonals of the `L`-gon;
(2) `φ(-α_k)` is the diagonal `k` of the snake;
(3) for a label `a ≠ -α_k`, the coefficient of `α_k` in `a` is not `0` if and only if `φ a` crosses `φ(-α_k)`;
(4) the two reflections: `φ(S a)` and `φ(S R a)` are the images of `φ a` under `v ↦ s - v`;
(5) the rotation: `φ(R a) = ρ(φ a)`, `ρ(v) = v + 1`;
(6) `a` and `b` are compatible if and only if they are different and `φ a`, `φ b` do not cross;
(7) the enumerated clusters are the triangulations;
(8) the level: `lev a = (i + j + κ) mod L`, `φ a = (i, j)`;
(10) the lifts:
(11) the vectors `U` have the period `n + 1`, the Coxeter element moves their differences by one step, and these span the
space. -/
def DICTIONARY : Prop :=
  ∀ (n : ℕ) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs), 0 < n →
    Set.BijOn (dict χ) (aPos cs : Set (Fin n →₀ ℝ)) {e | EarLimit.Internal (n + 2) e} ∧
    (∀ k : Fin n, dict χ (-simpleRoot k) = snake (wp χ) n k.val) ∧
    (∀ a ∈ aPos cs, ∀ k : Fin n, a ≠ -simpleRoot k →
      (a k ≠ 0 ↔ EarLimit.Cross (dict χ (-simpleRoot k)) (dict χ a))) ∧
    (∀ a ∈ aPos cs, dict χ (Sphi χ a) = reflE n (if wp χ = 0 then 0 else 1) (dict χ a) ∧
      dict χ (Sphi χ (Rphi χ a)) = reflE n (if wp χ = 0 then n + 2 else 0) (dict χ a)) ∧
    (∀ a ∈ aPos cs, dict χ (Rphi χ a) = rotE n (dict χ a)) ∧
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ a ≠ b ∧ ¬ EarLimit.Cross (dict χ a) (dict χ b)) ∧
    ((∀ a : Fin n → Fin n →₀ ℝ, Function.Injective a → F74.IsCluster χ (Finset.univ.image a) →
        ∃ T : EarLimit.Triangulation n, ∀ r, T.diag r = dict χ (a r)) ∧
      (∀ T : EarLimit.Triangulation n, ∃ a : Fin n → Fin n →₀ ℝ, Function.Injective a ∧
        F74.IsCluster χ (Finset.univ.image a) ∧ ∀ r, T.diag r = dict χ (a r)) ∧
      (∀ C : Finset (Fin n →₀ ℝ), F74.IsCluster χ C →
        ∃ a : Fin n → Fin n →₀ ℝ, Function.Injective a ∧ C = Finset.univ.image a)) ∧
    (∀ a ∈ aPos cs, HXT41.levIdx χ a = ((dict χ a).1 + (dict χ a).2 + kap χ) % (n + 3)) ∧
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
      F79.elapsed χ (HXT41.levIdx χ b + 1) a =
        (if HXT41.levIdx χ b = n + 2 ∧ HXT41.levIdx χ a = 0 then (n : ℤ) + 3
          else stepE (dict χ a) (dict χ b) % ((n : ℤ) + 3)) ∧
      Real.sin (Real.pi * (F79.elapsed χ (HXT41.levIdx χ b + 1) a : ℝ) / ((χ.order : ℝ) + 2)) =
        Real.sin (Real.pi * ((stepE (dict χ a) (dict χ b) % ((n : ℤ) + 3) : ℤ) : ℝ) / ((n : ℝ) + 3))) ∧
    (∀ a ∈ aPos cs, ∀ z : ℤ,
      (HXT41.levIdx χ a : ℤ) = (dict χ a).1 + (dict χ a).2 + kap χ + z * ((n : ℤ) + 3) →
        (∀ k : ℤ, deck χ k a = liftZ (uvec (wp χ) n) (dict χ a) (z + k)) ∧
        ∀ θ : ℕ, F79.winLift χ θ a =
          liftZ (uvec (wp χ) n) (dict χ a) (if HXT41.levIdx χ a ≤ θ then z else z - 1)) ∧
    (∀ a ∈ aPos cs, ∃ z : ℤ,
      (HXT41.levIdx χ a : ℤ) = (dict χ a).1 + (dict χ a).2 + kap χ + z * ((n : ℤ) + 3)) ∧
    (∀ m : ℤ, uvec (wp χ) n (m + (n + 1)) = uvec (wp χ) n m) ∧
    (∀ x y : ℤ, F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      (uvec (wp χ) n x - uvec (wp χ) n y) = uvec (wp χ) n (x + 1) - uvec (wp χ) n (y + 1)) ∧
    Submodule.span ℝ (Set.range fun p : ℤ × ℤ => uvec (wp χ) n p.1 - uvec (wp χ) n p.2) = ⊤

theorem dictionary : DICTIONARY := by
  intro n W _ _ cs χ hn
  refine ⟨dict_bijOn χ, dict_neg_simple χ, ?_, fun a ha => ⟨dict_sphi χ hn ha, dict_srphi χ hn ha⟩,
    fun a ha => dict_rphi χ hn ha, fun a ha b hb => compat_iff χ hn ha hb,
    ⟨cluster_to_tri χ hn, tri_to_cluster χ hn, cluster_enum χ⟩, fun a ha => level_eq χ hn ha,
    fun a ha b hb => ⟨elapsed_eq χ hn ha hb, sin_elapsed χ hn ha hb⟩,
    fun a ha z hz => ⟨lift_deck χ hn ha z hz, winLift_eq χ hn ha z hz⟩,
    fun a ha => exists_turn χ hn ha, uvec_period _ n, cox_udiff χ hn, uvec_span χ hn⟩
  intro a ha k hk
  have h := lab_apply_eq_zero (P := wp χ) k (dict_internal χ ha)
  rw [lab_dict χ ha] at h
  have hne : dict χ a ≠ snake (wp χ) n k.val := by
    intro e
    apply hk
    rw [← lab_dict χ ha, e, lab_snake]
  rw [dict_neg_simple, ne_eq, h]
  constructor
  · intro q
    by_contra c
    exact q ⟨hne, c⟩
  · exact fun c q => q.2 c

/-- The case distinction in the time formula is necessary: for each `n ≥ 2` and each colouring there are two labels (a white and
a black negative simple root) with `elapsed = L`, while `(w1 + w2 + 1 - i - j) mod L = 0`. -/
theorem elapsed_boundary {n : ℕ} {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 2 ≤ n) :
    ∃ i j : Fin n, F79.elapsed χ (HXT41.levIdx χ (-simpleRoot j) + 1) (-simpleRoot i) = (n : ℤ) + 3 ∧
      stepE (dict χ (-simpleRoot i)) (dict χ (-simpleRoot j)) % ((n : ℤ) + 3) = 0 := by
  have hn' : 0 < n := by omega
  have key : ∃ i j : Fin n, χ.colour i = false ∧ χ.colour j = true := by
    have hd := F16.Glue.colour_ne_of_adj χ (adjacent_nodes (i := ⟨0, hn'⟩) (j := ⟨1, by omega⟩) rfl)
    cases h0 : χ.colour ⟨0, hn'⟩ <;> cases h1 : χ.colour ⟨1, by omega⟩
    · exact absurd (h0.trans h1.symm) hd
    · exact ⟨_, _, h0, h1⟩
    · exact ⟨_, _, h1, h0⟩
    · exact absurd (h0.trans h1.symm) hd
  obtain ⟨i, j, hi, hj⟩ := key
  have ha := F44.Vert.neg_simpleRoot_mem_aPos cs i
  have hb := F44.Vert.neg_simpleRoot_mem_aPos cs j
  have s1 := snake_sum χ hn' i false hi
  have s2 := snake_sum χ hn' j true hj
  have l1 : HXT41.levIdx χ (-simpleRoot i) = 0 := by
    rw [level_eq χ hn' ha, dict_neg_simple]
    simpa [Nat.ModEq] using s1
  have l2 : HXT41.levIdx χ (-simpleRoot j) = n + 2 := by
    rw [level_eq χ hn' hb, dict_neg_simple]
    have hlt := Nat.mod_lt ((snake (wp χ) n j.val).1 + (snake (wp χ) n j.val).2 + kap χ) (show 0 < n + 3 by omega)
    have hd := Nat.div_add_mod ((snake (wp χ) n j.val).1 + (snake (wp χ) n j.val).2 + kap χ) (n + 3)
    obtain ⟨q, hq⟩ := (Nat.modEq_zero_iff_dvd).1 s2
    simp only [ite_true] at hq
    generalize (snake (wp χ) n j.val).1 + (snake (wp χ) n j.val).2 + kap χ = x at *
    have h3 : (x % (n + 3) + 1) % (n + 3) = 0 := by
      rw [Nat.mod_add_mod, hq]; exact Nat.mul_mod_right _ _
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at h3
    omega
  refine ⟨i, j, ?_, ?_⟩
  · rw [elapsed_eq χ hn' ha hb, ite_eq_left ⟨l2, l1⟩]
  · have e1 := level_eq χ hn' ha
    have e2 := level_eq χ hn' hb
    rw [l1] at e1
    rw [l2] at e2
    have d1 := Nat.div_add_mod ((dict χ (-simpleRoot i)).1 + (dict χ (-simpleRoot i)).2 + kap χ) (n + 3)
    have d2 := Nat.div_add_mod ((dict χ (-simpleRoot j)).1 + (dict χ (-simpleRoot j)).2 + kap χ) (n + 3)
    rw [← e1] at d1
    rw [← e2] at d2
    generalize ((dict χ (-simpleRoot i)).1 + (dict χ (-simpleRoot i)).2 + kap χ) / (n + 3) = q1 at d1
    generalize ((dict χ (-simpleRoot j)).1 + (dict χ (-simpleRoot j)).2 + kap χ) / (n + 3) = q2 at d2
    have hstep : stepE (dict χ (-simpleRoot i)) (dict χ (-simpleRoot j)) = ((n : ℤ) + 3) * ((q2 : ℤ) - q1 + 1) := by
      unfold stepE
      have f1 := congrArg (Nat.cast : ℕ → ℤ) d1
      have f2 := congrArg (Nat.cast : ℕ → ℤ) d2
      push_cast at f1 f2
      linarith
    rw [hstep, Int.mul_emod_right]

end DICTA

-- ===== BasisF =====
namespace EarLimit

open scoped BigOperators
open F1 F16 F74 F76
open HXT41 (levIdx)
open F79 (winLift elapsed)

/-! # Part F. The lift model holds for the dictionary of part 1 -/

section TypeA

variable {n : ℕ} {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}

theorem liftZ_eq_dicta {V : Type*} [AddCommGroup V] [Module ℝ V] (U : ℤ → V) (e : Edge) (z : ℤ) :
    DICTA.liftZ U e z = liftZ U e z := by
  unfold DICTA.liftZ liftZ
  rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow]

theorem liftModel_typeA (hn : 0 < n) (χ : Bicolouring cs) :
    LiftModel χ (DICTA.dict χ) (DICTA.uvec (DICTA.wp χ) n) (DICTA.kap χ : ℤ) := by
  have hlift : ∀ a ∈ aPos cs, Internal (n+2) (DICTA.dict χ a) ∧
      ∃ z, (levIdx χ a : ℤ) = timeZ n (DICTA.dict χ a) z + (DICTA.kap χ : ℤ) ∧
        a = liftZ (DICTA.uvec (DICTA.wp χ) n) (DICTA.dict χ a) z := by
    intro a ha
    refine ⟨DICTA.dict_internal χ ha, ?_⟩
    have h := DICTA.level_eq χ hn ha
    have d := Nat.div_add_mod ((DICTA.dict χ a).1 + (DICTA.dict χ a).2 + DICTA.kap χ) (n + 3)
    rw [← h] at d
    generalize ((DICTA.dict χ a).1 + (DICTA.dict χ a).2 + DICTA.kap χ) / (n + 3) = q at d
    have d' := congrArg (Nat.cast : ℕ → ℤ) d
    push_cast at d'
    refine ⟨-(q:ℤ), ?_, ?_⟩
    · unfold timeZ; linarith
    · rw [← liftZ_eq_dicta]
      exact DICTA.lift_base χ hn ha _ (by linarith)
  refine ⟨DICTA.typeA_order χ hn, fun m => DICTA.uvec_period _ n m, ?_, ?_, hlift⟩
  · rw [eq_top_iff, ← (Finsupp.basisSingleOne : Module.Basis (Fin n) ℝ (Fin n →₀ ℝ)).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : -simpleRoot k ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨k, rfl⟩)
    obtain ⟨-, z, -, hz⟩ := hlift _ hk
    have h1 : (Finsupp.basisSingleOne : Module.Basis (Fin n) ℝ (Fin n →₀ ℝ)) k = -(-simpleRoot k) := by
      rw [neg_neg]; simp [simpleRoot]
    rw [SetLike.mem_coe, h1, hz]
    unfold liftZ
    exact Submodule.neg_mem _ (Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩))
  · intro a b
    have h := DICTA.cox_udiff χ hn (a-1) (b-1)
    rw [sub_add_cancel, sub_add_cancel] at h
    rw [← h, F16.Glue.geometricRepresentation_inv_apply_apply]

theorem cluster_data (hn : 0 < n) (χ : Bicolouring cs) (a : Fin n → Fin n →₀ ℝ) (hi : Function.Injective a)
    (hC : IsCluster χ (Finset.univ.image a)) :
    (∀ r, a r ∈ aPos cs) ∧ ∃ C : Triangulation n, ∀ r, C.diag r = DICTA.dict χ (a r) :=
  ⟨fun r => ((F16.CpfApi.mem_gammaC_iff χ _).1 hC.1).1 (Finset.mem_image_of_mem a (Finset.mem_univ r)),
    DICTA.cluster_to_tri χ hn a hi hC⟩

/-- let a(lev a + k L) = (-c)^k a. For each cluster and each set J of L consecutive integers
    the lifts of its roots with times in J are a basis of V. for two clusters drawn as the triangulations C and D the window matrix is unique, exists, and is the
    shear matrix sh(C, D).
(3) det sh = 1 or -1, thus det G = 1 or -1.
(4) The time formula: elapsed = (u + v + 1 - i - j) mod L, except elapsed = L for lev b = h+1 and lev a = 0;
    where the shear entry is not 0, the first form holds and 1 <= elapsed <= h+1. -/
def BRIDGE2 : Prop :=
  ∀ (n : ℕ) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs), 0 < n →
    (∀ a : Fin n → Fin n →₀ ℝ, Function.Injective a → IsCluster χ (Finset.univ.image a) →
      ∀ (m : ℤ) (k : Fin n → ℤ),
        (∀ r, m ≤ levIdx χ (a r) + k r * ((n:ℤ)+3) ∧ levIdx χ (a r) + k r * ((n:ℤ)+3) ≤ m + n + 2) →
        LinearIndependent ℝ (fun r => DICTA.deck χ (k r) (a r)) ∧
          Submodule.span ℝ (Set.range fun r => DICTA.deck χ (k r) (a r)) = ⊤) ∧
    (∀ a : Fin n → Fin n →₀ ℝ, Function.Injective a → IsCluster χ (Finset.univ.image a) → ∀ θ ≤ n + 3,
      LinearIndependent ℝ (fun r => winLift χ θ (a r)) ∧
        Submodule.span ℝ (Set.range fun r => winLift χ θ (a r)) = ⊤) ∧
    (∀ a a' : Fin n → Fin n →₀ ℝ, Function.Injective a → Function.Injective a' →
      IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
      ∀ C D : Triangulation n, (∀ r, C.diag r = DICTA.dict χ (a r)) → (∀ s, D.diag s = DICTA.dict χ (a' s)) →
        ((shear C D).det = 1 ∨ (shear C D).det = -1) ∧
        ∀ G : Matrix (Fin n) (Fin n) ℝ,
          (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) ↔ ∀ r s, G r s = (shear C D r s : ℝ)) ∧
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
      elapsed χ (levIdx χ b + 1) a =
        if levIdx χ b = n + 2 ∧ levIdx χ a = 0 then (n:ℤ) + 3
        else stepE (DICTA.dict χ a) (DICTA.dict χ b) % ((n:ℤ)+3)) ∧
    (∀ (C : Triangulation n) (r : Fin n), ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, C.diag r = DICTA.dict χ a →
      shearEdge C r (DICTA.dict χ b) ≠ 0 →
        elapsed χ (levIdx χ b + 1) a = stepE (DICTA.dict χ a) (DICTA.dict χ b) % ((n:ℤ)+3) ∧
        1 ≤ elapsed χ (levIdx χ b + 1) a ∧ elapsed χ (levIdx χ b + 1) a ≤ n + 2)

theorem bridge2 : BRIDGE2 := by
  intro n W _ _ cs χ hn
  have H := liftModel_typeA hn χ
  refine ⟨fun a hi hC m k hk => ?_, fun a hi hC θ hθ => ?_, fun a a' hi hi' hc hc' C D hC hD => ⟨shear_det_unit n C D, fun G => ⟨?_, ?_⟩⟩,
    fun a ha b hb => H.elapsed_eq ha hb, fun C r a ha b hb hC hs => ?_⟩
  · obtain ⟨ha, C, hd⟩ := cluster_data hn χ a hi hC
    choose _ z hz _ using fun r => H.lift (a r) (ha r)
    have e1 : (fun r => DICTA.deck χ (k r) (a r)) =
        fun r => liftZ (DICTA.uvec (DICTA.wp χ) n) (C.diag r) (z r + k r) := by
      funext r
      rw [hd r, ← liftZ_eq_dicta]
      exact DICTA.lift_deck χ hn (ha r) (z r) (by rw [hz r]; unfold timeZ; ring) (k r)
    have h := window_basis real_tor C _ H.per H.span Finsupp.basisSingleOne (m - (DICTA.kap χ : ℤ))
      (fun r => z r + k r) (fun r => by
        have h1 := hk r
        have h2 : timeZ n (C.diag r) (z r + k r) = levIdx χ (a r) + k r * ((n:ℤ)+3) - (DICTA.kap χ : ℤ) := by
          rw [hz r, hd r]; unfold timeZ; ring
        rw [h2]
        constructor <;> linarith [h1.1, h1.2])
    rw [e1]
    exact ⟨h.1, h.2.1⟩
  · obtain ⟨ha, C, hd⟩ := cluster_data hn χ a hi hC
    exact H.basis a ha C hd θ hθ
  · intro hG
    exact (H.window a a' (cluster_data hn χ a hi hc).1 (cluster_data hn χ a' hi' hc').1 C D hC hD G hG).1
  · intro hG j
    have h := H.expansion a (cluster_data hn χ a hi hc).1 C hC ((cluster_data hn χ a' hi' hc').1 j)
    refine h.trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [hG r j, ← hD j]
    rfl
  · obtain ⟨z, m, -, -, h3, h4⟩ := H.column hb
    obtain ⟨t, -, h5, h6, h7⟩ := h4 a ha
    have hi := (H.lift b hb).1
    have hT : timeZ n ((DICTA.dict χ b).1, (DICTA.dict χ b).2) z - ((n:ℤ)+2) ≤ timeZ n (C.diag r) t ∧
        timeZ n (C.diag r) t ≤ timeZ n ((DICTA.dict χ b).1, (DICTA.dict χ b).2) z + 1 := by
      rw [hC]
      simp only [Prod.mk.eta]
      omega
    have hlt : (DICTA.dict χ b).1 < (DICTA.dict χ b).2 := by have := hi.1; omega
    have k1 := time_formula_support C hlt hi.2.1 z r t hT hs
    have k2 := support_time C hlt hi.2.1 z r t hT hs
    rw [hC] at k1 k2
    simp only [Prod.mk.eta] at k1 k2
    rw [h5]
    exact ⟨k1, k2⟩

theorem mSign_typeA (n : ℕ) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
    (χ : Bicolouring cs) : F79.MSign cs χ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro a a' _ _ _ _ G _
    rw [Matrix.det_isEmpty, Matrix.det_isEmpty]
  · exact (liftModel_typeA hn χ).mSign (cluster_data hn χ)

end TypeA

end EarLimit
