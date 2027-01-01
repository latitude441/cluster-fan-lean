/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Cfussb
public import Library.Steps.L73areax

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The triangulation of a quadrangulation: each cell `c` is cut by the diagonal `(c 0, c 2)` -/

namespace FUSSB
open EarLimit
namespace TT

def ix (a v : ℤ) : ℕ := ((v - a) / 2).toNat

/-- the positions of the vertices of a cell as natural numbers -/
theorem ixs (t : TT) (a : ℤ) (c : Cell t) : ∃ p0 p1 p2 p3 : ℕ, t.vx a c 0 = a + 2 * p0 ∧ t.vx a c 1 = a + 2 * p1 ∧ t.vx a c 2 = a + 2 * p2 ∧
    t.vx a c 3 = a + 2 * p3 ∧ ix a (t.vx a c 0) = p0 ∧ ix a (t.vx a c 1) = p1 ∧ ix a (t.vx a c 2) = p2 ∧ ix a (t.vx a c 3) = p3 ∧
    p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 ≤ 2 * t.sz + 1 := by
  have r := rng t a c
  simp only [Rng, fin] at r
  refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> unfold ix <;> omega

/-- the diagonals: those of the dissection, and one in each cell -/
def dg (t : TT) (a : ℤ) : {c : Cell t // ¬ IsRoot t c} ⊕ Cell t → Edge
  | Sum.inl e => (ix a (t.vx a e.1 0), ix a (t.vx a e.1 3))
  | Sum.inr c => (ix a (t.vx a c 0), ix a (t.vx a c 2))

theorem dg_inj (t : TT) (a : ℤ) : Function.Injective (dg t a) := by
  rintro (⟨e, he⟩ | e) (⟨f, hf⟩ | f) h
  all_goals
    obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs t a e
    obtain ⟨q0, q1, q2, q3, c0, c1, c2, c3, d0, d1, d2, d3, m1, m2, m3, m4⟩ := ixs t a f
    simp only [dg, Prod.mk.injEq, b0, b1, b2, b3, d0, d1, d2, d3] at h
    by_cases hef : e = f
    · subst hef; first | rfl | (exfalso; omega)
    · exfalso
      have := non t a e f hef
      simp only [Non, Ins] at this
      omega

theorem dg_int (t : TT) (a : ℤ) (x) : Internal (2 * t.sz + 1) (dg t a x) := by
  rcases x with ⟨e, he⟩ | e
  all_goals
    obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs t a e
    simp only [dg, Internal, b0, b1, b2, b3]
  · have := (root_iff t a e).not.1 he
    simp only [fin] at this
    omega
  · omega

theorem dg_non (t : TT) (a : ℤ) (x y) : ¬ Cross (dg t a x) (dg t a y) := by
  rcases x with ⟨e, he⟩ | e <;> rcases y with ⟨f, hf⟩ | f
  all_goals
    obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs t a e
    obtain ⟨q0, q1, q2, q3, c0, c1, c2, c3, d0, d1, d2, d3, m1, m2, m3, m4⟩ := ixs t a f
    simp only [dg, Cross, b0, b1, b2, b3, d0, d1, d2, d3]
    by_cases hef : e = f
    · subst hef; omega
    · have := non t a e f hef
      simp only [Non, Ins] at this
      omega

/-- the triangulation, for a numbering of the diagonals -/
def tri (t : TT) (a : ℤ) (M : ℕ) (hM : t.sz = M + 1) (ε : Fin (2 * M + 1) ≃ {c : Cell t // ¬ IsRoot t c} ⊕ Cell t) :
    Triangulation (2 * M + 1) where
  diag r := dg t a (ε r)
  injective_diag := (dg_inj t a).comp ε.injective
  internal r := by have := dg_int t a (ε r); rw [hM] at this; exact this
  compatible r s := dg_non t a _ _

variable {t : TT} {a : ℤ} {M : ℕ} {hM : t.sz = M + 1} {ε : Fin (2 * M + 1) ≃ {c : Cell t // ¬ IsRoot t c} ⊕ Cell t}

theorem has_dg (x) : (tri t a M hM ε).Has (dg t a x) := .inr ⟨ε.symm x, by simp [tri]⟩

theorem has_side (c : Cell t) {p q : ℤ} (h : Side (t.vx a c) p q) : (tri t a M hM ε).Has (edge (ix a p) (ix a q)) := by
  have hr := rng t a c
  simp only [Rng, fin] at hr
  rcases side_cases t a c p q h with h' | ⟨e, he, h1, h2⟩
  · left
    unfold Side at h
    unfold EarLimit.Side edge ix
    simp only
    omega
  · have := has_dg (hM := hM) (ε := ε) (a := a) (.inl ⟨e, he⟩)
    simp only [dg, h1, h2] at this
    rwa [edge_of_le]
    unfold Side at h; unfold ix; omega

theorem has_out (c : Cell t) : (tri t a M hM ε).Has (edge (ix a (t.vx a c 0)) (ix a (t.vx a c 3))) := by
  have hr := rng t a c
  simp only [Rng, fin] at hr
  by_cases h : IsRoot t c
  · have := (root_iff t a c).1 h
    simp only [fin] at this
    left
    unfold EarLimit.Side edge ix
    simp only
    omega
  · have := has_dg (hM := hM) (ε := ε) (a := a) (.inl ⟨c, h⟩)
    simp only [dg] at this
    rwa [edge_of_le]
    unfold ix; omega

theorem has_mid (c : Cell t) : (tri t a M hM ε).Has (edge (ix a (t.vx a c 0)) (ix a (t.vx a c 2))) := by
  have hr := rng t a c
  simp only [Rng, fin] at hr
  have := has_dg (hM := hM) (ε := ε) (a := a) (.inr c)
  simp only [dg] at this
  rwa [edge_of_le]
  unfold ix; omega

/-- the third vertices at the new diagonal of a cell -/
theorem third_mid (c : Cell t) : inside (tri t a M hM ε) (dg t a (.inr c)) = ix a (t.vx a c 1) ∧
    outside (tri t a M hM ε) (dg t a (.inr c)) = ix a (t.vx a c 3) := by
  have i1 := inside_diag (tri t a M hM ε) (ε.symm (.inr c))
  have i2 := outside_diag (tri t a M hM ε) (ε.symm (.inr c))
  have e : (tri t a M hM ε).diag (ε.symm (.inr c)) = dg t a (.inr c) := by simp [tri]
  rw [e] at i1 i2
  dsimp only at i1 i2
  obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs t a c
  have s1 := has_side (hM := hM) (ε := ε) (a := a) c (.inl ⟨rfl, rfl⟩)
  have s2 := has_side (hM := hM) (ε := ε) (a := a) c (.inr (.inl ⟨rfl, rfl⟩))
  have s3 := has_side (hM := hM) (ε := ε) (a := a) c (.inr (.inr ⟨rfl, rfl⟩))
  have s4 := has_out (hM := hM) (ε := ε) (a := a) c
  simp only [dg, b0, b1, b2, b3] at *
  refine ⟨(tri t a M hM ε).inner_unique i1 ⟨by omega, by omega, by omega, by simp only; omega, by simp only; omega, s1, by rw [edge_comm]; exact s2⟩,
    (tri t a M hM ε).outer_unique (by omega) i2 ⟨by omega, by omega, by simp only; omega, by simp only; omega, s4, s3⟩⟩

/-- the third vertices at a diagonal of the dissection -/
theorem third_out (c : Cell t) (hc : ¬ IsRoot t c) : inside (tri t a M hM ε) (dg t a (.inl ⟨c, hc⟩)) = ix a (t.vx a c 2) ∧
    ((t.vx a c 0 = t.vx a (t.par c) 0 ∧ t.vx a c 3 = t.vx a (t.par c) 1 ∧ outside (tri t a M hM ε) (dg t a (.inl ⟨c, hc⟩)) = ix a (t.vx a (t.par c) 2)) ∨
     (t.vx a c 0 = t.vx a (t.par c) 1 ∧ t.vx a c 3 = t.vx a (t.par c) 2 ∧ outside (tri t a M hM ε) (dg t a (.inl ⟨c, hc⟩)) = ix a (t.vx a (t.par c) 0)) ∨
     (t.vx a c 0 = t.vx a (t.par c) 2 ∧ t.vx a c 3 = t.vx a (t.par c) 3 ∧ outside (tri t a M hM ε) (dg t a (.inl ⟨c, hc⟩)) = ix a (t.vx a (t.par c) 0))) := by
  have i1 := inside_diag (tri t a M hM ε) (ε.symm (.inl ⟨c, hc⟩))
  have i2 := outside_diag (tri t a M hM ε) (ε.symm (.inl ⟨c, hc⟩))
  have e : (tri t a M hM ε).diag (ε.symm (.inl ⟨c, hc⟩)) = dg t a (.inl ⟨c, hc⟩) := by simp [tri]
  rw [e] at i1 i2
  dsimp only at i1 i2
  have hs := par_side t a c hc
  constructor
  · obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs t a c
    have s3 := has_side (hM := hM) (ε := ε) (a := a) c (.inr (.inr ⟨rfl, rfl⟩))
    have s4 := has_mid (hM := hM) (ε := ε) (a := a) c
    simp only [dg, b0, b1, b2, b3] at *
    exact (tri t a M hM ε).inner_unique i1 ⟨by omega, by omega, by omega, by simp only; omega, by simp only; omega, s4, by rw [edge_comm]; exact s3⟩
  · obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs t a (t.par c)
    have s1 := has_side (hM := hM) (ε := ε) (a := a) (t.par c) (.inl ⟨rfl, rfl⟩)
    have s2 := has_side (hM := hM) (ε := ε) (a := a) (t.par c) (.inr (.inl ⟨rfl, rfl⟩))
    have s3 := has_side (hM := hM) (ε := ε) (a := a) (t.par c) (.inr (.inr ⟨rfl, rfl⟩))
    have s4 := has_out (hM := hM) (ε := ε) (a := a) (t.par c)
    have s5 := has_mid (hM := hM) (ε := ε) (a := a) (t.par c)
    simp only [dg] at *
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine .inl ⟨h1, h2, ?_⟩
      simp only [h1, h2, b0, b1, b2, b3] at *
      exact (tri t a M hM ε).outer_unique (by omega) i2 ⟨by omega, by omega, by simp only; omega, by simp only; omega, s5, s2⟩
    · refine .inr (.inl ⟨h1, h2, ?_⟩)
      simp only [h1, h2, b0, b1, b2, b3] at *
      exact (tri t a M hM ε).outer_unique (by omega) i2 ⟨by omega, by omega, by simp only; omega, by simp only; omega, by rw [edge_comm]; exact s1, by rw [edge_comm]; exact s5⟩
    · refine .inr (.inr ⟨h1, h2, ?_⟩)
      simp only [h1, h2, b0, b1, b2, b3] at *
      exact (tri t a M hM ε).outer_unique (by omega) i2 ⟨by omega, by omega, by simp only; omega, by simp only; omega, by rw [edge_comm]; exact s5, by rw [edge_comm]; exact s4⟩

end TT
end FUSSB

/-! # The entries of the shear matrix of the refined pair -/

namespace FUSSB
open EarLimit
namespace TT

/-- `B_f`, read from the number of vertices between the ends of the diagonal of `f` -/
theorem inB_cnt {A B : TT} (h : Adapted A 0 B 1) (hs : A.sz = B.sz) (c : Cell A) (f : Cell B) :
    InB B 1 f (A.vx 0 c) ↔ (Pos B 1 f ↔ 3 ≤ cnt (A.vx 0 c) (B.vx 1 f 0) (B.vx 1 f 3)) := by
  obtain ⟨d, hd⟩ := exists_interl h hs Pair.ab c
  rw [inB_iff hs Pair.ab hd, (side_match (f := f) hd).1]
  rfl

theorem cnt3 {c : Fin 4 → ℤ} (hc : Inc c) (x y : ℤ) : (cnt c x y ≠ 2 → (3 ≤ cnt c x y ↔ ((x < c 0 ∧ c 2 < y) ∨ (x < c 1 ∧ c 3 < y))) ∧
    (¬ 3 ≤ cnt c x y ↔ (y ≤ c 1 ∨ c 2 ≤ x ∨ (c 0 ≤ x ∧ y ≤ c 2) ∨ (c 1 ≤ x ∧ y ≤ c 3)))) := by
  intro h
  have q := cnt_eq c x y
  unfold Inc at hc
  split_ifs at q <;> refine ⟨?_, ?_⟩ <;> omega

variable {A B : TT} {M : ℕ} {hA : A.sz = M + 1} {hB : B.sz = M + 1}
  {ε : Fin (2 * M + 1) ≃ {c : Cell A // ¬ IsRoot A c} ⊕ Cell A} {δ : Fin (2 * M + 1) ≃ {c : Cell B // ¬ IsRoot B c} ⊕ Cell B}

/-- the shear matrix of the refined pair, with the diagonals as indices -/
noncomputable def SS (A B : TT) (M : ℕ) (hA : A.sz = M + 1) (ε : Fin (2 * M + 1) ≃ {c : Cell A // ¬ IsRoot A c} ⊕ Cell A) :
    Matrix ({c : Cell A // ¬ IsRoot A c} ⊕ Cell A) ({c : Cell B // ¬ IsRoot B c} ⊕ Cell B) ℤ :=
  fun x y => shearAt (dg A 0 x).1 (inside (tri A 0 M hA ε) (dg A 0 x)) (dg A 0 x).2 (outside (tri A 0 M hA ε) (dg A 0 x)) (dg B 1 y).1 (dg B 1 y).2

theorem shear_SS : shear (tri A 0 M hA ε) (tri B 1 M hB δ) = (SS A B M hA ε).submatrix ε δ := by
  ext r s; rfl

/-- an inner diagonal of a cell of `Q` against a diagonal of `T`: 0 -/
theorem SS_21 (h : Adapted A 0 B 1) (c : Cell A) (f) : SS A B M hA ε (.inr c) (.inl f) = 0 := by
  obtain ⟨t1, t2⟩ := third_mid (hM := hA) (ε := ε) (a := 0) c
  unfold SS
  rw [t1, t2]
  have h2 := h f.1 f.2 c
  rw [cnt_eq] at h2
  obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs A 0 c
  obtain ⟨q0, q1, q2, q3, c0, c1, c2, c3, d0, d1, d2, d3, m1, m2, m3, m4⟩ := ixs B 1 f.1
  simp only [dg, b0, b1, b2, b3, d0, d1, d2, d3]
  rw [a0, a1, a2, a3, c0, c3] at h2
  unfold shearAt Arc
  split_ifs at h2 ⊢ <;> first | rfl | (exfalso; omega)

/-- inner diagonals of two cells that do not alternate: 0 -/
theorem SS_22 (h : Adapted A 0 B 1) (hs : A.sz = B.sz) (c : Cell A) (d : Cell B) (hn : ¬ Interl (A.vx 0 c) (B.vx 1 d)) :
    SS A B M hA ε (.inr c) (.inr d) = 0 := by
  obtain ⟨t1, t2⟩ := third_mid (hM := hA) (ε := ε) (a := 0) c
  unfold SS
  rw [t1, t2]
  obtain ⟨d', hd'⟩ := exists_interl h hs Pair.ab c
  have hne : d' ≠ d := by rintro rfl; exact hn hd'
  have nn := non B 1 d' d hne
  unfold Non Ins at nn
  unfold Interl at hd'
  obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs A 0 c
  obtain ⟨q0, q1, q2, q3, c0, c1, c2, c3, d0, d1, d2, d3, m1, m2, m3, m4⟩ := ixs B 1 d
  obtain ⟨r0, r1, r2, r3, e0, e1, e2, e3, -, -, -, -, n1, n2, n3, n4⟩ := ixs B 1 d'
  simp only [dg, b0, b1, b2, b3, d0, d1, d2, d3]
  rw [a0, a1, a2, a3, e0, e1, e2, e3] at hd'
  rw [c0, c1, c2, c3, e0, e1, e2, e3] at nn
  unfold shearAt Arc
  rw [if_neg, if_neg]
  · rcases hd' with hd' | hd' <;> rcases nn with nn | nn | nn | nn <;> omega
  · rcases hd' with hd' | hd' <;> rcases nn with nn | nn | nn | nn <;> omega

/-- inner diagonals of two cells that alternate: 1 or -1, and the time difference is not 0 -/
theorem SS_22' (c : Cell A) (d : Cell B) (hn : Interl (A.vx 0 c) (B.vx 1 d)) :
    (SS A B M hA ε (.inr c) (.inr d) = 1 ∨ SS A B M hA ε (.inr c) (.inr d) = -1) ∧
    stepE (dg A 0 (.inr c)) (dg B 1 (.inr d)) ≠ 0 ∧ |stepE (dg A 0 (.inr c)) (dg B 1 (.inr d))| < 2 * A.sz + 2 := by
  obtain ⟨t1, t2⟩ := third_mid (hM := hA) (ε := ε) (a := 0) c
  unfold SS stepE
  rw [t1, t2]
  unfold Interl at hn
  obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs A 0 c
  obtain ⟨q0, q1, q2, q3, c0, c1, c2, c3, d0, d1, d2, d3, m1, m2, m3, m4⟩ := ixs B 1 d
  simp only [dg, b0, b1, b2, b3, d0, d1, d2, d3]
  rw [a0, a1, a2, a3, c0, c1, c2, c3] at hn
  refine ⟨?_, ?_, ?_⟩
  · unfold shearAt Arc
    split_ifs <;> first | exact .inl rfl | exact .inr rfl | (exfalso; omega)
  · omega
  · rw [abs_lt]; omega

/-- the shear value, read from the sides of the four points -/
theorem shear_side {a k b l x y : ℕ} (h1 : a < k) (h2 : k < b) (h3 : l < a ∨ b < l) (h4 : x < y) :
    (shearAt a k b l x y = 1 ↔ (((x < k ∧ k ≤ y) ↔ (x < b ∧ b ≤ y)) ∧ ((x < l ∧ l ≤ y) ↔ (x < a ∧ a ≤ y)) ∧ ¬ ((x < a ∧ a ≤ y) ↔ (x < b ∧ b ≤ y)))) ∧
    (shearAt a k b l x y = -1 ↔ (((x < k ∧ k ≤ y) ↔ (x < a ∧ a ≤ y)) ∧ ((x < l ∧ l ≤ y) ↔ (x < b ∧ b ≤ y)) ∧ ¬ ((x < a ∧ a ≤ y) ↔ (x < b ∧ b ≤ y)))) := by
  unfold shearAt Arc
  split_ifs with g1 g2
  · refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, ⟨fun h => absurd h (by norm_num), fun h => ?_⟩⟩ <;> omega
  · refine ⟨⟨fun h => absurd h (by norm_num), fun h => ?_⟩, ⟨fun _ => ?_, fun _ => rfl⟩⟩ <;> omega
  · refine ⟨⟨fun h => absurd h (by norm_num), fun h => ?_⟩, ⟨fun h => absurd h (by norm_num), fun h => ?_⟩⟩ <;> omega

/-- the majority of the four vertices is the majority of each three -/
theorem cnt_maj {c : Fin 4 → ℤ} {x y : ℤ} (h : cnt c x y ≠ 2) :
    (3 ≤ cnt c x y ↔ ((x < c 0 ∧ c 0 < y) ∧ (x < c 2 ∧ c 2 < y)) ∨ ((x < c 0 ∧ c 0 < y) ∧ (x < c 3 ∧ c 3 < y)) ∨ ((x < c 2 ∧ c 2 < y) ∧ (x < c 3 ∧ c 3 < y))) ∧
    (3 ≤ cnt c x y ↔ ((x < c 0 ∧ c 0 < y) ∧ (x < c 1 ∧ c 1 < y)) ∨ ((x < c 0 ∧ c 0 < y) ∧ (x < c 2 ∧ c 2 < y)) ∨ ((x < c 1 ∧ c 1 < y) ∧ (x < c 2 ∧ c 2 < y))) := by
  have q := cnt_eq c x y
  generalize cnt c x y = n at *
  by_cases h0 : (x < c 0 ∧ c 0 < y) <;> by_cases h1 : (x < c 1 ∧ c 1 < y) <;> by_cases h2 : (x < c 2 ∧ c 2 < y) <;> by_cases h3 : (x < c 3 ∧ c 3 < y) <;>
    simp only [h0, h1, h2, h3, if_true, if_false, true_and, and_true, false_and, and_false, or_true, true_or, or_false, false_or, iff_true, iff_false, and_self, or_self] at q ⊢ <;> omega

theorem maj1 {P a b c : Prop} (h : P ↔ (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) : P ↔ (a ∧ c) ∨ (a ∧ b) ∨ (c ∧ b) := by rw [h]; tauto
theorem maj2 {P a b c : Prop} (h : P ↔ (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) : P ↔ (b ∧ a) ∨ (b ∧ c) ∨ (a ∧ c) := by rw [h]; tauto

theorem bool_key {s : ℤ} {α β κ l P1 P2 e f : Prop} [Decidable P1] [Decidable P2] [Decidable e] [Decidable f] (hv : s = 1 ∨ s = -1 ∨ s = 0)
    (h1 : s = 1 ↔ ((κ ↔ β) ∧ (l ↔ α) ∧ ¬ (α ↔ β))) (h2 : s = -1 ↔ ((κ ↔ α) ∧ (l ↔ β) ∧ ¬ (α ↔ β)))
    (p1 : P1 ↔ (α ∧ κ) ∨ (α ∧ β) ∨ (κ ∧ β)) (p2 : P2 ↔ (α ∧ l) ∨ (α ∧ β) ∨ (l ∧ β)) (c1 : α → ¬ β → (e ↔ ¬ f)) (c2 : β → ¬ α → (e ↔ f)) :
    s = if e then (if (f ↔ P1) then 1 else 0) - (if (f ↔ P2) then 1 else 0) else (if (f ↔ P2) then 1 else 0) - (if (f ↔ P1) then 1 else 0) := by
  by_cases hα : α <;> by_cases hβ : β <;> by_cases hκ : κ <;> by_cases hl : l <;> by_cases he : e <;> by_cases hf : f <;>
    simp only [hα, hβ, hκ, hl, he, hf, true_and, and_true, false_and, and_false, or_true, true_or, or_false, false_or, iff_true, iff_false, true_iff, false_iff, not_true, not_false_iff, if_true, if_false, forall_const, iff_self, true_implies, false_implies] at * <;>
    simp_all

set_option maxHeartbeats 2000000 in
/-- a diagonal of `Q` against a diagonal of `T`: the entry of the matrix of the question -/
theorem SS_11 (h : Adapted A 0 B 1) (hs : A.sz = B.sz) (e : {c : Cell A // ¬ IsRoot A c}) (f : {c : Cell B // ¬ IsRoot B c}) :
    SS A B M hA ε (.inl e) (.inl f) = Gef A 0 B 1 e.1 f.1 := by
  obtain ⟨e, he⟩ := e
  obtain ⟨f, hf⟩ := f
  obtain ⟨t1, t2⟩ := third_out (hM := hA) (ε := ε) (a := 0) e he
  have cm := cross_mod h Pair.ab e f hf
  have k1 := (cnt_maj (h f hf e)).1
  have k2 := cnt_maj (h f hf (A.par e))
  have g : Gef A 0 B 1 e f = (if Pos A 0 e then (if (Pos B 1 f ↔ 3 ≤ cnt (A.vx 0 e) (B.vx 1 f 0) (B.vx 1 f 3)) then 1 else 0) -
        (if (Pos B 1 f ↔ 3 ≤ cnt (A.vx 0 (A.par e)) (B.vx 1 f 0) (B.vx 1 f 3)) then 1 else 0)
      else (if (Pos B 1 f ↔ 3 ≤ cnt (A.vx 0 (A.par e)) (B.vx 1 f 0) (B.vx 1 f 3)) then 1 else 0) -
        (if (Pos B 1 f ↔ 3 ≤ cnt (A.vx 0 e) (B.vx 1 f 0) (B.vx 1 f 3)) then 1 else 0)) := by
    unfold Gef iC jC
    by_cases hp : Pos A 0 e
    · simp only [hp, if_true, inB_cnt h hs]
    · simp only [hp, if_false, inB_cnt h hs]
  change _ = Gef A 0 B 1 e f
  rw [g]
  generalize cnt (A.vx 0 e) (B.vx 1 f 0) (B.vx 1 f 3) = n1 at *
  generalize cnt (A.vx 0 (A.par e)) (B.vx 1 f 0) (B.vx 1 f 3) = n2 at *
  unfold SS
  rw [t1]
  have re := rng A 0 e; have rf := rng B 1 f
  simp only [Rng, fin] at re rf
  obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs A 0 e
  obtain ⟨q0, q1, q2, q3, c0, c1, c2, c3, d0, d1, d2, d3, m1, m2, m3, m4⟩ := ixs B 1 f
  obtain ⟨r0, r1, r2, r3, e0, e1, e2, e3, f0, f1, f2, f3, n1', n2', n3', n4'⟩ := ixs A 0 (A.par e)
  rw [f0, f2] at t2
  generalize outside (tri A 0 M hA ε) (dg A 0 (.inl ⟨e, he⟩)) = l at *
  have hl : (l < p0 ∨ p3 < l) ∧ (3 ≤ n2 ↔ ((q0 < p0 ∧ p0 ≤ q3) ∧ (q0 < l ∧ l ≤ q3)) ∨ ((q0 < p0 ∧ p0 ≤ q3) ∧ (q0 < p3 ∧ p3 ≤ q3)) ∨ ((q0 < l ∧ l ≤ q3) ∧ (q0 < p3 ∧ p3 ≤ q3))) := by
    have i : ∀ v : ℕ, (B.vx 1 f 0 < 0 + 2 * (v : ℤ) ∧ 0 + 2 * (v : ℤ) < B.vx 1 f 3) ↔ (q0 < v ∧ v ≤ q3) := fun v => by rw [c0, c3]; omega
    rw [e0, e1, e2, e3, i, i, i, i] at k2
    rcases t2 with ⟨u1, u2, u3⟩ | ⟨u1, u2, u3⟩ | ⟨u1, u2, u3⟩
    · have v1 : p0 = r0 := by omega
      have v2 : p3 = r1 := by omega
      refine ⟨by omega, ?_⟩
      rw [v1, v2, u3]; exact maj1 k2.2
    · have v1 : p0 = r1 := by omega
      have v2 : p3 = r2 := by omega
      refine ⟨by omega, ?_⟩
      rw [v1, v2, u3]; exact maj2 k2.2
    · have v1 : p0 = r2 := by omega
      have v2 : p3 = r3 := by omega
      refine ⟨by omega, ?_⟩
      rw [v1, v2, u3]; exact maj2 k2.1
  have sh := shear_side (a := p0) (k := p2) (b := p3) (l := l) (x := q0) (y := q3) (by omega) (by omega) hl.1 (by omega)
  simp only [dg, b0, b2, b3, d0, d3]
  refine bool_key (α := q0 < p0 ∧ p0 ≤ q3) (β := q0 < p3 ∧ p3 ≤ q3) (κ := q0 < p2 ∧ p2 ≤ q3) (l := q0 < l ∧ l ≤ q3) (shearAt_values _ _ _ _ _ _) sh.1 sh.2 ?_ hl.2 ?_ ?_
  · have i : ∀ v : ℕ, (B.vx 1 f 0 < 0 + 2 * (v : ℤ) ∧ 0 + 2 * (v : ℤ) < B.vx 1 f 3) ↔ (q0 < v ∧ v ≤ q3) := fun v => by rw [c0, c3]; omega
    rw [a0, a2, a3, i, i, i] at k1
    exact k1
  · intro h1 h2
    clear t2 hl sh k1 k2
    have := cm.1 (by omega) (by omega) (by omega)
    unfold Pos; omega
  · intro h1 h2
    clear t2 hl sh k1 k2
    have := cm.2 (by omega) (by omega) (by omega)
    unfold Pos; omega

end TT
end FUSSB

namespace FUSSB
open EarLimit
namespace Pair
open TT
variable {N : ℕ} (p : Pair N)

theorem card_idx (t : TT) (M : ℕ) (hM : t.sz = M + 1) (h : 0 < t.sz) :
    Fintype.card (Fin (2 * M + 1)) = Fintype.card ({c : Cell t // c ≠ rootOf t h} ⊕ Cell t) := by
  rw [Fintype.card_sum, Fintype.card_fin, card_cell, Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_cell]
  omega

/-- the two ways to name the diagonals of a dissection -/
def dd (t : TT) (h : 0 < t.sz) : {c : Cell t // c ≠ rootOf t h} ≃ {c : Cell t // ¬ IsRoot t c} :=
  Equiv.subtypeEquivRight fun c => (not_congr (isRoot_iff t h c)).symm

theorem regW_pos (n : ℕ) (x y : Edge) (h0 : stepE x y ≠ 0) (h1 : |stepE x y| < (n : ℤ) + 3) : 0 < regW n x y := by
  unfold regW
  have h2 : 0 < stepE x y % ((n : ℤ) + 3) := by
    rcases lt_or_ge (stepE x y) 0 with h | h
    · rw [abs_of_neg h] at h1
      rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;> omega
    · rw [abs_of_nonneg h] at h1
      rw [Int.emod_eq_of_lt h h1]; omega
  have h3 : stepE x y % ((n : ℤ) + 3) < (n : ℤ) + 3 := Int.emod_lt_of_pos _ (by positivity)
  have h2' : (0 : ℝ) < ((stepE x y % ((n : ℤ) + 3) : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((stepE x y % ((n : ℤ) + 3) : ℤ) : ℝ) < (n : ℝ) + 3 := by exact_mod_cast h3
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos; positivity
  · rw [div_lt_iff₀ (by positivity)]; have := Real.pi_pos; nlinarith

/-- where `G_ef` is not 0, the weight of the question is the weight of the regular polygon -/
theorem weight_eq (M : ℕ) (hN : N = M + 1) (e : p.DQ) (f : p.DT) (h : p.G e f ≠ 0) :
    Real.sin (Real.pi * p.E e f / (2 * N + 2)) =
      regW (2 * M + 1) (dg p.Q 0 (.inl (dd p.Q p.pQ e))) (dg p.T 1 (.inl (dd p.T p.pT f))) := by
  have hk := (p.B3_1 e f h).choose_spec
  obtain ⟨-, -, -, m, hm, hE⟩ := hk
  have hE' : p.E e f = 2 * (m : ℝ) + 1 := by
    unfold E
    rw [dif_pos h, hE]; push_cast; ring
  generalize (p.B3_1 e f h).choose = k at hE
  have key : stepE (dg p.Q 0 (.inl (dd p.Q p.pQ e))) (dg p.T 1 (.inl (dd p.T p.pT f))) % (((2 * M + 1 : ℕ) : ℤ) + 3) = 2 * m + 1 := by
    obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs p.Q 0 e.1
    obtain ⟨q0, q1, q2, q3, c0, c1, c2, c3, d0, d1, d2, d3, m1, m2, m3, m4⟩ := ixs p.T 1 f.1
    have s1 : p.Q.sz = M + 1 := by rw [p.hQ, hN]
    have s2 : p.T.sz = M + 1 := by rw [p.hT, hN]
    have st : stepE (dg p.Q 0 (.inl (dd p.Q p.pQ e))) (dg p.T 1 (.inl (dd p.T p.pT f))) = (q0 + q3 + 1 : ℤ) - (p0 + p3) := by
      change stepE (ix 0 (p.Q.vx 0 e.1 0), ix 0 (p.Q.vx 0 e.1 3)) (ix 1 (p.T.vx 1 f.1 0), ix 1 (p.T.vx 1 f.1 3)) = _
      rw [b0, b3, d0, d3]; rfl
    rw [st]
    have hc : ∃ z : ℤ, (q0 + q3 + 1 : ℤ) - (p0 + p3) = 2 * m + 1 + (2 * M + 4) * z := by
      unfold twoE beg fend TT.circ at hE
      rw [a0, a3, c0, c3, s1, s2] at hE
      push_cast at hE
      split_ifs at hE
      · exact ⟨-(2 * k), by linarith⟩
      · exact ⟨-(2 * k) + 1, by linarith⟩
      · exact ⟨-(2 * k) - 1, by linarith⟩
      · exact ⟨-(2 * k), by linarith⟩
    obtain ⟨z, hz⟩ := hc
    rw [hz]
    push_cast
    rw [show (2 * (M : ℤ) + 1 + 3) = 2 * M + 4 by ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt] <;> omega
  unfold regW
  rw [key, hE', hN]
  congr 1
  push_cast
  congr 1
  ring

/-- for every `N` and every adapted pair `(Q, T)` the determinants of `M_ef = G_ef sin(pi E_ef / L)`, `L = 2N + 2`, and of `G` have the
same sign and are not 0. No hypothesis. -/
theorem TARGET (τ : p.DQ ≃ p.DT) :
    0 < ((wt p.G fun e f => Real.sin (Real.pi * p.E e f / (2 * N + 2))).submatrix id τ).det * ((re p.G).submatrix id τ).det := by
  obtain ⟨M, hN⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := p.hN; omega⟩
  have s1 : p.Q.sz = M + 1 := by rw [p.hQ, hN]
  have s2 : p.T.sz = M + 1 := by rw [p.hT, hN]
  let uQ : p.DQ ⊕ Cell p.Q ≃ {c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q := Equiv.sumCongr (dd p.Q p.pQ) (Equiv.refl _)
  let uT : p.DT ⊕ Cell p.T ≃ {c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T := Equiv.sumCongr (dd p.T p.pT) (Equiv.refl _)
  let ε : Fin (2 * M + 1) ≃ {c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q := (Fintype.equivOfCardEq (card_idx p.Q M s1 p.pQ)).trans uQ
  let δ : Fin (2 * M + 1) ≃ {c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T := (Fintype.equivOfCardEq (card_idx p.T M s2 p.pT)).trans uT
  have law := area_regular (2 * M + 1) (tri p.Q 0 M s1 ε) (tri p.T 1 M s2 δ)
  let S := SS p.Q p.T M s1 ε
  let R : Matrix ({c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q) ({c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T) ℝ := fun x y => (S x y : ℝ)
  let W : Matrix ({c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q) ({c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T) ℝ :=
    fun x y => (S x y : ℝ) * regW (2 * M + 1) (dg p.Q 0 x) (dg p.T 1 y)
  have e1 : ((shear (tri p.Q 0 M s1 ε) (tri p.T 1 M s2 δ)).det : ℝ) = (R.submatrix ε δ).det := by
    rw [shear_SS]; exact RingHom.map_det (Int.castRingHom ℝ) _
  have e2 : (shWeighted (tri p.Q 0 M s1 ε) (tri p.T 1 M s2 δ) (regW (2 * M + 1))).det = (W.submatrix ε δ).det := rfl
  rw [e1, e2] at law
  let ρ : p.DQ ⊕ Cell p.Q ≃ {c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T := (Equiv.sumCongr τ p.φ.symm).trans uT
  rw [renum R W ε δ uQ ρ] at law
  have hφ : ∀ c, Interl (p.Q.vx 0 c) (p.T.vx 1 (p.φ.symm c)) := fun c => by
    have := p.φ_int (p.φ.symm c); rwa [Equiv.apply_symm_apply] at this
  have z21 : ∀ c f, S (.inr c) (.inl f) = 0 := fun c f => SS_21 p.ad c f
  have z22 : ∀ c d, c ≠ d → S (.inr c) (.inr (p.φ.symm d)) = 0 := fun c d hcd =>
    SS_22 p.ad p.hs c _ fun hi => hcd (by have := (p.φ_iff _ _).1 hi; rwa [Equiv.apply_symm_apply] at this)
  have z11 : ∀ e f, S (.inl (dd p.Q p.pQ e)) (.inl (dd p.T p.pT f)) = p.G e f := fun e f => SS_11 p.ad p.hs _ _
  let dR : Cell p.Q → ℝ := fun c => (S (.inr c) (.inr (p.φ.symm c)) : ℝ)
  let dW : Cell p.Q → ℝ := fun c => (S (.inr c) (.inr (p.φ.symm c)) : ℝ) * regW (2 * M + 1) (dg p.Q 0 (.inr c)) (dg p.T 1 (.inr (p.φ.symm c)))
  let B1 : Matrix p.DQ (Cell p.Q) ℝ := fun e c => R (uQ (.inl e)) (ρ (.inr c))
  let B2 : Matrix p.DQ (Cell p.Q) ℝ := fun e c => W (uQ (.inl e)) (ρ (.inr c))
  have b1 : R.submatrix uQ ρ = Matrix.fromBlocks ((re p.G).submatrix id τ) B1 0 (Matrix.diagonal dR) := by
    ext x y
    rcases x with e | c <;> rcases y with f | d
    · change ((S (.inl (dd p.Q p.pQ e)) (.inl (dd p.T p.pT (τ f))) : ℤ) : ℝ) = _
      rw [z11]; rfl
    · rfl
    · change ((S (.inr c) (.inl (dd p.T p.pT (τ f))) : ℤ) : ℝ) = 0
      rw [z21]; simp
    · change ((S (.inr c) (.inr (p.φ.symm d)) : ℤ) : ℝ) = Matrix.diagonal dR c d
      by_cases hcd : c = d
      · subst hcd; rw [Matrix.diagonal_apply_eq]
      · rw [z22 c d hcd, Matrix.diagonal_apply_ne _ hcd]; simp
  have b2 : W.submatrix uQ ρ = Matrix.fromBlocks ((wt p.G fun e f => Real.sin (Real.pi * p.E e f / (2 * N + 2))).submatrix id τ)
      B2 0 (Matrix.diagonal dW) := by
    ext x y
    rcases x with e | c <;> rcases y with f | d
    · change ((S (.inl (dd p.Q p.pQ e)) (.inl (dd p.T p.pT (τ f))) : ℤ) : ℝ) * regW (2 * M + 1) (dg p.Q 0 (.inl (dd p.Q p.pQ e))) (dg p.T 1 (.inl (dd p.T p.pT (τ f)))) =
        (p.G e (τ f) : ℝ) * Real.sin (Real.pi * p.E e (τ f) / (2 * N + 2))
      rw [z11]
      by_cases h0 : p.G e (τ f) = 0
      · rw [h0]; simp
      · rw [weight_eq p M hN e (τ f) h0]
    · rfl
    · change ((S (.inr c) (.inl (dd p.T p.pT (τ f))) : ℤ) : ℝ) * _ = 0
      rw [z21]; simp
    · change ((S (.inr c) (.inr (p.φ.symm d)) : ℤ) : ℝ) * _ = Matrix.diagonal dW c d
      by_cases hcd : c = d
      · subst hcd; rw [Matrix.diagonal_apply_eq]; rfl
      · rw [z22 c d hcd, Matrix.diagonal_apply_ne _ hcd]; simp
  rw [b1, b2, Matrix.det_fromBlocks_zero₂₁ _ B1, Matrix.det_fromBlocks_zero₂₁ _ B2, Matrix.det_diagonal, Matrix.det_diagonal] at law
  have hd : 0 < (∏ c, dR c) * ∏ c, dW c := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun c _ => ?_
    obtain ⟨h1, h2, h3⟩ := SS_22' (hA := s1) (ε := ε) c _ (hφ c)
    have hw := regW_pos (2 * M + 1) _ _ h2 (by rw [s1] at h3; push_cast at h3 ⊢; linarith)
    change 0 < (S (.inr c) (.inr (p.φ.symm c)) : ℝ) * ((S (.inr c) (.inr (p.φ.symm c)) : ℝ) * _)
    have h1' : S (.inr c) (.inr (p.φ.symm c)) = 1 ∨ S (.inr c) (.inr (p.φ.symm c)) = -1 := h1
    rcases h1' with h | h <;> rw [h] <;> simpa using hw
  by_contra hcon
  rw [not_lt] at hcon
  have h5 := mul_nonpos_of_nonpos_of_nonneg hcon hd.le
  refine absurd law (not_lt.2 (le_trans (le_of_eq ?_) h5))
  ring

end Pair
end FUSSB

namespace FUSSB.Pair
theorem exists_num {N : ℕ} (p : Pair N) : Nonempty (p.DQ ≃ p.DT) :=
  ⟨Fintype.equivOfCardEq (by rw [p.card_DQ, p.card_DT])⟩
end FUSSB.Pair
