/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ### part Geo -/

namespace FUSSB

/-- A dissection of a convex polygon into quadrangles, seen from one side of the polygon: `leaf` is a
polygon with two vertices (one side, no cell); `node A B C` is the cell on the given side, with the
dissections of the three polygons that it cuts off. -/
inductive TT : Type
  | leaf : TT
  | node : TT → TT → TT → TT

namespace TT

/-- the number of cells -/
def sz : TT → ℕ
  | leaf => 0
  | node A B C => A.sz + B.sz + C.sz + 1

/-- the cells -/
def Cell : TT → Type
  | leaf => Empty
  | node A B C => Option (Cell A ⊕ (Cell B ⊕ Cell C))

instance decCell : (t : TT) → DecidableEq (Cell t)
  | leaf => inferInstanceAs (DecidableEq Empty)
  | node A B C =>
    letI := decCell A; letI := decCell B; letI := decCell C
    inferInstanceAs (DecidableEq (Option (Cell A ⊕ (Cell B ⊕ Cell C))))

instance finCell : (t : TT) → Fintype (Cell t)
  | leaf => inferInstanceAs (Fintype Empty)
  | node A B C =>
    letI := finCell A; letI := finCell B; letI := finCell C
    inferInstanceAs (Fintype (Option (Cell A ⊕ (Cell B ⊕ Cell C))))

theorem card_cell : (t : TT) → Fintype.card (Cell t) = t.sz
  | leaf => rfl
  | node A B C => by
    have a := card_cell A; have b := card_cell B; have c := card_cell C
    have : Fintype.card (Cell (node A B C))
        = Fintype.card (Option (Cell A ⊕ (Cell B ⊕ Cell C))) := rfl
    rw [this, Fintype.card_option, Fintype.card_sum, Fintype.card_sum, a, b, c, sz]; omega

/-- the last vertex (positions are twice the printed coordinates, so neighbours differ by 2) -/
def fin (t : TT) (a : ℤ) : ℤ := a + 4 * t.sz + 2

/-- the four vertices of a cell, in increasing order; the polygon has the vertices
`a, a+2, ..., t.fin a` -/
def vx : (t : TT) → ℤ → Cell t → Fin 4 → ℤ
  | leaf, _, c => nomatch c
  | node A B C, a, none => ![a, A.fin a, B.fin (A.fin a), C.fin (B.fin (A.fin a))]
  | node A _ _, a, some (Sum.inl c) => vx A a c
  | node A B _, a, some (Sum.inr (Sum.inl c)) => vx B (A.fin a) c
  | node A B C, a, some (Sum.inr (Sum.inr c)) => vx C (B.fin (A.fin a)) c

/-- the first cell: the one on the side from `a` to `t.fin a` -/
def IsRoot : (t : TT) → Cell t → Prop
  | leaf, _ => False
  | node _ _ _, c => c = none

/-- the cell on the other side of the diagonal `(c 0, c 3)` of a cell `c`; the first cell itself for
the first cell -/
noncomputable def par : (t : TT) → Cell t → Cell t
  | leaf, c => c
  | node _ _ _, none => none
  | node A _ _, some (Sum.inl c) =>
      open Classical in if IsRoot A c then none else some (Sum.inl (par A c))
  | node _ B _, some (Sum.inr (Sum.inl c)) =>
      open Classical in if IsRoot B c then none else some (Sum.inr (Sum.inl (par B c)))
  | node _ _ C, some (Sum.inr (Sum.inr c)) =>
      open Classical in if IsRoot C c then none else some (Sum.inr (Sum.inr (par C c)))

theorem fin_node (A B C : TT) (a : ℤ) : (node A B C).fin a = C.fin (B.fin (A.fin a)) := by
  simp only [fin, sz]; push_cast; ring

theorem fin_node' (A B C : TT) (a : ℤ) :
    (node A B C).fin a = a + 4 * (A.sz + B.sz + C.sz + 1) + 2 := by
  simp only [fin, sz]; push_cast; ring

/-- induction over the cells -/
theorem cell_ind {P : (t : TT) → ℤ → Cell t → Prop}
    (h0 : ∀ A B C a, P (node A B C) a none)
    (hA : ∀ A B C a c, P A a c → P (node A B C) a (some (Sum.inl c)))
    (hB : ∀ A B C a c, P B (A.fin a) c → P (node A B C) a (some (Sum.inr (Sum.inl c))))
    (hC : ∀ A B C a c, P C (B.fin (A.fin a)) c →
      P (node A B C) a (some (Sum.inr (Sum.inr c)))) :
    ∀ t a c, P t a c := by
  intro t
  induction t with
  | leaf => intro a c; exact nomatch c
  | node A B C iA iB iC =>
    intro a c
    match c with
    | none => exact h0 A B C a
    | some (Sum.inl c) => exact hA A B C a c (iA a c)
    | some (Sum.inr (Sum.inl c)) => exact hB A B C a c (iB _ c)
    | some (Sum.inr (Sum.inr c)) => exact hC A B C a c (iC _ c)

/-- positions and residues of the vertices of a cell -/
def Rng (t : TT) (a : ℤ) (x : Fin 4 → ℤ) : Prop :=
  a ≤ x 0 ∧ x 3 ≤ t.fin a ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3 ∧
  (x 0 - a) % 2 = 0 ∧ (x 1 - x 0) % 4 = 2 ∧ (x 2 - x 1) % 4 = 2 ∧ (x 3 - x 2) % 4 = 2

theorem rng (t : TT) (a : ℤ) (c : Cell t) : Rng t a (t.vx a c) := by
  refine cell_ind (P := fun t a c => Rng t a (t.vx a c)) ?_ ?_ ?_ ?_ t a c
  · intro A B C a
    simp only [Rng, vx, fin_node, Matrix.cons_val]
    simp only [fin]; omega
  all_goals
    intro A B C a c h
    simp only [Rng, vx, fin_node] at h ⊢
    simp only [fin] at h ⊢; omega

theorem root_iff (t : TT) (a : ℤ) (c : Cell t) :
    IsRoot t c ↔ (t.vx a c 0 = a ∧ t.vx a c 3 = t.fin a) := by
  match t, c with
  | node A B C, none => exact ⟨fun _ => ⟨rfl, (fin_node A B C a).symm⟩, fun _ => rfl⟩
  | node A B C, some (Sum.inl c) =>
    have h := rng A a c
    simp only [Rng] at h
    simp only [IsRoot, vx, fin_node, reduceCtorEq, false_iff]
    simp only [fin] at h ⊢; omega
  | node A B C, some (Sum.inr (Sum.inl c)) =>
    have h := rng B (A.fin a) c
    simp only [Rng] at h
    simp only [IsRoot, vx, fin_node, reduceCtorEq, false_iff]
    simp only [fin] at h ⊢; omega
  | node A B C, some (Sum.inr (Sum.inr c)) =>
    have h := rng C (B.fin (A.fin a)) c
    simp only [Rng] at h
    simp only [IsRoot, vx, fin_node, reduceCtorEq, false_iff]
    simp only [fin] at h ⊢; omega

/-- `y` lies in one of the three inner sides of `x` -/
def Ins (x y : Fin 4 → ℤ) : Prop :=
  (x 0 ≤ y 0 ∧ y 3 ≤ x 1) ∨ (x 1 ≤ y 0 ∧ y 3 ≤ x 2) ∨ (x 2 ≤ y 0 ∧ y 3 ≤ x 3)

/-- two quadrangles that do not overlap -/
def Non (x y : Fin 4 → ℤ) : Prop := x 3 ≤ y 0 ∨ y 3 ≤ x 0 ∨ Ins x y ∨ Ins y x

theorem Non.symm {x y : Fin 4 → ℤ} (h : Non x y) : Non y x := by
  unfold Non at *; tauto

/-- two different cells do not overlap -/
theorem non (t : TT) : ∀ (a : ℤ) (c d : Cell t), c ≠ d → Non (t.vx a c) (t.vx a d) := by
  induction t with
  | leaf => intro a c; exact nomatch c
  | node A B C iA iB iC =>
    intro a c d hcd
    have rA := rng A a
    have rB := rng B (A.fin a)
    have rC := rng C (B.fin (A.fin a))
    match c, d with
    | none, none => exact absurd rfl hcd
    | none, some (Sum.inl d) =>
      have h := rA d
      simp only [Rng] at h
      simp only [Non, Ins, vx, Matrix.cons_val]; omega
    | none, some (Sum.inr (Sum.inl d)) =>
      have h := rB d
      simp only [Rng] at h
      simp only [Non, Ins, vx, Matrix.cons_val]; omega
    | none, some (Sum.inr (Sum.inr d)) =>
      have h := rC d
      simp only [Rng] at h
      simp only [Non, Ins, vx, Matrix.cons_val]; omega
    | some (Sum.inl d), none =>
      have h := rA d
      simp only [Rng] at h
      simp only [Non, Ins, vx, Matrix.cons_val]; omega
    | some (Sum.inr (Sum.inl d)), none =>
      have h := rB d
      simp only [Rng] at h
      simp only [Non, Ins, vx, Matrix.cons_val]; omega
    | some (Sum.inr (Sum.inr d)), none =>
      have h := rC d
      simp only [Rng] at h
      simp only [Non, Ins, vx, Matrix.cons_val]; omega
    | some (Sum.inl c), some (Sum.inl d) =>
      exact iA a c d (fun h => hcd (by rw [h]))
    | some (Sum.inr (Sum.inl c)), some (Sum.inr (Sum.inl d)) =>
      exact iB _ c d (fun h => hcd (by rw [h]))
    | some (Sum.inr (Sum.inr c)), some (Sum.inr (Sum.inr d)) =>
      exact iC _ c d (fun h => hcd (by rw [h]))
    | some (Sum.inl c), some (Sum.inr (Sum.inl d)) =>
      have h := rA c; have h' := rB d
      simp only [Rng] at h h'
      simp only [Non, vx]; omega
    | some (Sum.inl c), some (Sum.inr (Sum.inr d)) =>
      have h := rA c; have h' := rC d
      simp only [Rng] at h h'
      simp only [Non, vx]; simp only [fin] at *; omega
    | some (Sum.inr (Sum.inl c)), some (Sum.inl d) =>
      have h := rB c; have h' := rA d
      simp only [Rng] at h h'
      simp only [Non, vx]; omega
    | some (Sum.inr (Sum.inl c)), some (Sum.inr (Sum.inr d)) =>
      have h := rB c; have h' := rC d
      simp only [Rng] at h h'
      simp only [Non, vx]; omega
    | some (Sum.inr (Sum.inr c)), some (Sum.inl d) =>
      have h := rC c; have h' := rA d
      simp only [Rng] at h h'
      simp only [Non, vx]; simp only [fin] at *; omega
    | some (Sum.inr (Sum.inr c)), some (Sum.inr (Sum.inl d)) =>
      have h := rC c; have h' := rB d
      simp only [Rng] at h h'
      simp only [Non, vx]; omega

/-- `(p, q)` is one of the three inner sides of `x` -/
def Side (x : Fin 4 → ℤ) (p q : ℤ) : Prop :=
  (p = x 0 ∧ q = x 1) ∨ (p = x 1 ∧ q = x 2) ∨ (p = x 2 ∧ q = x 3)

/-- the diagonal of a cell that is not the first one is a side of the cell `par c` -/
theorem par_side (t : TT) (a : ℤ) (c : Cell t) :
    ¬ IsRoot t c → Side (t.vx a (t.par c)) (t.vx a c 0) (t.vx a c 3) := by
  refine cell_ind (P := fun t a c =>
    ¬ IsRoot t c → Side (t.vx a (t.par c)) (t.vx a c 0) (t.vx a c 3)) ?_ ?_ ?_ ?_ t a c
  · intro A B C a h; exact absurd rfl h
  · intro A B C a c h _
    by_cases r : IsRoot A c
    · have := (root_iff A a c).1 r
      have e : par (node A B C) (some (Sum.inl c)) = none := ite_eq_left r
      rw [e]
      simp only [Side, vx, Matrix.cons_val]; omega
    · have e : par (node A B C) (some (Sum.inl c)) = some (Sum.inl (par A c)) := ite_eq_right r
      rw [e]; exact h r
  · intro A B C a c h _
    by_cases r : IsRoot B c
    · have := (root_iff B (A.fin a) c).1 r
      have e : par (node A B C) (some (Sum.inr (Sum.inl c))) = none := ite_eq_left r
      rw [e]
      simp only [Side, vx, Matrix.cons_val]; omega
    · have e : par (node A B C) (some (Sum.inr (Sum.inl c))) = some (Sum.inr (Sum.inl (par B c))) := ite_eq_right r
      rw [e]; exact h r
  · intro A B C a c h _
    by_cases r : IsRoot C c
    · have := (root_iff C (B.fin (A.fin a)) c).1 r
      have e : par (node A B C) (some (Sum.inr (Sum.inr c))) = none := ite_eq_left r
      rw [e]
      simp only [Side, vx, Matrix.cons_val]; omega
    · have e : par (node A B C) (some (Sum.inr (Sum.inr c))) = some (Sum.inr (Sum.inr (par C c))) := ite_eq_right r
      rw [e]; exact h r

/-- A property of intervals that holds for the whole polygon and for no side of length 2 holds for the
interval of a cell and for none of its three inner sides. -/
theorem descend (P : ℤ → ℤ → Prop) (h2 : ∀ x, ¬ P x (x + 2)) :
    ∀ (t : TT) (a : ℤ), P a (t.fin a) → ∃ c : Cell t, P (t.vx a c 0) (t.vx a c 3) ∧
      ¬ P (t.vx a c 0) (t.vx a c 1) ∧ ¬ P (t.vx a c 1) (t.vx a c 2) ∧
      ¬ P (t.vx a c 2) (t.vx a c 3) := by
  intro t
  induction t with
  | leaf => intro a h; exact absurd h (by simpa [fin, sz] using h2 a)
  | node A B C iA iB iC =>
    intro a h
    by_cases hA : P a (A.fin a)
    · obtain ⟨c, hc⟩ := iA a hA; exact ⟨some (Sum.inl c), hc⟩
    by_cases hB : P (A.fin a) (B.fin (A.fin a))
    · obtain ⟨c, hc⟩ := iB _ hB; exact ⟨some (Sum.inr (Sum.inl c)), hc⟩
    by_cases hC : P (B.fin (A.fin a)) (C.fin (B.fin (A.fin a)))
    · obtain ⟨c, hc⟩ := iC _ hC; exact ⟨some (Sum.inr (Sum.inr c)), hc⟩
    refine ⟨none, ?_⟩
    simp only [vx, Matrix.cons_val]
    rw [fin_node] at h
    exact ⟨h, hA, hB, hC⟩

/-- every inner side of a cell has length 2 or is the diagonal of another cell -/
theorem side_cases (t : TT) (a : ℤ) (c : Cell t) : ∀ p q, Side (t.vx a c) p q →
    q = p + 2 ∨ ∃ e : Cell t, ¬ IsRoot t e ∧ t.vx a e 0 = p ∧ t.vx a e 3 = q := by
  have key : ∀ (t : TT) (a : ℤ), t.fin a = a + 2 ∨
      ∃ e : Cell t, t.vx a e 0 = a ∧ t.vx a e 3 = t.fin a := by
    intro t a
    match t with
    | leaf => left; simp [fin, sz]
    | node A B C => right; exact ⟨none, by simp [vx, fin_node]⟩
  refine cell_ind (P := fun t a c => ∀ p q, Side (t.vx a c) p q →
    q = p + 2 ∨ ∃ e : Cell t, ¬ IsRoot t e ∧ t.vx a e 0 = p ∧ t.vx a e 3 = q) ?_ ?_ ?_ ?_ t a c
  · intro A B C a p q h
    simp only [Side, vx, Matrix.cons_val] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases key A p with h | ⟨e, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨some (Sum.inl e), by simp [IsRoot], h1, h2⟩
    · rcases key B (A.fin a) with h | ⟨e, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨some (Sum.inr (Sum.inl e)), by simp [IsRoot], h1, h2⟩
    · rcases key C (B.fin (A.fin a)) with h | ⟨e, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨some (Sum.inr (Sum.inr e)), by simp [IsRoot], h1, h2⟩
  · intro A B C a c h p q hs
    rcases h p q hs with h | ⟨e, _, h2⟩
    · exact .inl h
    · exact .inr ⟨some (Sum.inl e), by simp [IsRoot], h2⟩
  · intro A B C a c h p q hs
    rcases h p q hs with h | ⟨e, _, h2⟩
    · exact .inl h
    · exact .inr ⟨some (Sum.inr (Sum.inl e)), by simp [IsRoot], h2⟩
  · intro A B C a c h p q hs
    rcases h p q hs with h | ⟨e, _, h2⟩
    · exact .inl h
    · exact .inr ⟨some (Sum.inr (Sum.inr e)), by simp [IsRoot], h2⟩

/-- the number of the vertices of `c` strictly between `x` and `y` -/
def cnt (c : Fin 4 → ℤ) (x y : ℤ) : ℕ := (Finset.univ.filter fun r => x < c r ∧ c r < y).card

theorem cnt_eq (c : Fin 4 → ℤ) (x y : ℤ) : cnt c x y =
    (if x < c 0 ∧ c 0 < y then 1 else 0) + (if x < c 1 ∧ c 1 < y then 1 else 0) +
    (if x < c 2 ∧ c 2 < y then 1 else 0) + (if x < c 3 ∧ c 3 < y then 1 else 0) := by
  rw [cnt, Finset.card_filter, Fin.sum_univ_four]

theorem cnt_two {c : Fin 4 → ℤ} {x z : ℤ} (h0 : x < c 0) (h1 : c 0 < c 1) (h2 : c 1 < z) (h3 : z ≤ c 2)
    (h4 : c 2 < c 3) : cnt c x z = 2 := by
  rw [cnt_eq]; split_ifs <;> omega

/-- If the point `z` is no vertex and no cell has exactly two vertices below `z`, then `z` stands
next to a vertex of the class of `a`. -/
theorem cut_parity (z : ℤ) : ∀ (t : TT) (a : ℤ), (z - a) % 2 = 1 → a < z → z < t.fin a →
    (∀ c : Cell t, cnt (t.vx a c) (a - 1) z ≠ 2) → (z - a) % 4 = 1 := by
  intro t
  induction t with
  | leaf => intro a h h1 h2 _; simp only [fin, sz] at h2; push_cast at h2; omega
  | node A B C iA iB iC =>
    intro a hp h1 h2 h
    rw [fin_node] at h2
    have h0 : cnt ![a, A.fin a, B.fin (A.fin a), C.fin (B.fin (A.fin a))] (a - 1) z ≠ 2 := h none
    have eA : A.fin a = a + 4 * A.sz + 2 := rfl
    have eB : B.fin (A.fin a) = A.fin a + 4 * B.sz + 2 := rfl
    have eC : C.fin (B.fin (A.fin a)) = B.fin (A.fin a) + 4 * C.sz + 2 := rfl
    by_cases c1 : z < A.fin a
    · exact iA a hp h1 c1 fun c => h (some (Sum.inl c))
    · by_cases c2 : z < B.fin (A.fin a)
      · exfalso; apply h0
        apply cnt_two <;> simp only [Matrix.cons_val] <;> omega
      · have := iC (B.fin (A.fin a)) (by omega) (by omega) h2 fun c hc => by
          apply h (some (Sum.inr (Sum.inr c)))
          have r := rng C (B.fin (A.fin a)) c
          simp only [Rng] at r
          rw [cnt_eq] at hc ⊢
          simp only [vx]
          rw [← hc]
          have q : ∀ i, (a - 1 < C.vx (B.fin (A.fin a)) c i ∧ C.vx (B.fin (A.fin a)) c i < z) ↔
              (B.fin (A.fin a) - 1 < C.vx (B.fin (A.fin a)) c i ∧
                C.vx (B.fin (A.fin a)) c i < z) := by
            intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
          simp only [q]
        omega

end TT
end FUSSB

/-! ### part Inter -/

namespace FUSSB
namespace TT

/-- the increasing vertices of a cell -/
def Inc (x : Fin 4 → ℤ) : Prop := x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3

theorem inc (t : TT) (a : ℤ) (c : Cell t) : Inc (t.vx a c) := by
  have := rng t a c; simp only [Rng] at this; simp only [Inc]; omega

theorem par_mod (t : TT) (a : ℤ) (c : Cell t) : ∀ r, (t.vx a c r - a) % 2 = 0 := by
  have := rng t a c; simp only [Rng] at this
  intro r; fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem cnt_ge3 {c : Fin 4 → ℤ} (hc : Inc c) {x y : ℤ} :
    3 ≤ cnt c x y ↔ (x < c 0 ∧ c 2 < y) ∨ (x < c 1 ∧ c 3 < y) := by
  unfold Inc at hc
  rw [cnt_eq]; constructor
  · intro h; split_ifs at h <;> omega
  · intro h; split_ifs <;> omega

theorem cnt_le1 {c : Fin 4 → ℤ} (hc : Inc c) {x y : ℤ} :
    cnt c x y ≤ 1 ↔ ¬ (x < c 0 ∧ c 1 < y) ∧ ¬ (x < c 1 ∧ c 2 < y) ∧ ¬ (x < c 2 ∧ c 3 < y) := by
  unfold Inc at hc
  rw [cnt_eq]; constructor
  · intro h; split_ifs at h <;> omega
  · intro h; split_ifs <;> omega

/-- (Q, T) is adapted: no cell of Q has exactly two vertices on one side of a diagonal of T. The
diagonals of T are the pairs (first vertex, last vertex) of the cells other than the first one. -/
def Adapted (A : TT) (a : ℤ) (B : TT) (b : ℤ) : Prop :=
  ∀ f : Cell B, ¬ IsRoot B f → ∀ c : Cell A, cnt (A.vx a c) (B.vx b f 0) (B.vx b f 3) ≠ 2

/-- The vertices of two quadrangles alternate on the circle. -/
def Interl (x y : Fin 4 → ℤ) : Prop :=
  (y 0 < x 0 ∧ x 0 < y 1 ∧ y 1 < x 1 ∧ x 1 < y 2 ∧ y 2 < x 2 ∧ x 2 < y 3 ∧ y 3 < x 3) ∨
  (x 0 < y 0 ∧ y 0 < x 1 ∧ x 1 < y 1 ∧ y 1 < x 2 ∧ x 2 < y 2 ∧ y 2 < x 3 ∧ x 3 < y 3)

theorem Interl.symm {x y : Fin 4 → ℤ} (h : Interl x y) : Interl y x := Or.symm h

theorem exists_interl {A B : TT} {a b : ℤ} (h : Adapted A a B b) (hs : A.sz = B.sz)
    (hab : b = a + 1 ∨ a = b + 1) (c : Cell A) : ∃ d : Cell B, Interl (A.vx a c) (B.vx b d) := by
  have ic := inc A a c
  have rc := rng A a c
  have pc := par_mod A a c
  have h2 : ∀ x, ¬ 3 ≤ cnt (A.vx a c) x (x + 2) := by
    intro x hx; rw [cnt_ge3 ic] at hx; unfold Inc at ic; omega
  obtain ⟨d, h0, h1⟩ := descend (fun x y => 3 ≤ cnt (A.vx a c) x y) h2 B b (by
    show 3 ≤ cnt (A.vx a c) b (B.fin b)
    rw [cnt_ge3 ic]
    simp only [Rng, fin] at rc ⊢
    have := pc 0; have := pc 1; have := pc 2; have := pc 3
    omega)
  refine ⟨d, ?_⟩
  have sd : ∀ p q, Side (B.vx b d) p q → ¬ 3 ≤ cnt (A.vx a c) p q → cnt (A.vx a c) p q ≤ 1 := by
    intro p q hpq hn
    rcases side_cases B b d p q hpq with e | ⟨e, he, e1, e2⟩
    · rw [cnt_le1 ic]; unfold Inc at ic
      have := pc 0; have := pc 1; have := pc 2; have := pc 3
      omega
    · have := h e he c
      rw [e1, e2] at this; omega
  have s1 := sd _ _ (.inl ⟨rfl, rfl⟩) h1.1
  have s2 := sd _ _ (.inr (.inl ⟨rfl, rfl⟩)) h1.2.1
  have s3 := sd _ _ (.inr (.inr ⟨rfl, rfl⟩)) h1.2.2
  replace h0 : 3 ≤ cnt (A.vx a c) (B.vx b d 0) (B.vx b d 3) := h0
  rw [cnt_ge3 ic] at h0
  rw [cnt_le1 ic] at s1 s2 s3
  have id := inc B b d
  have pd := par_mod B b d
  have := pc 0; have := pc 1; have := pc 2; have := pc 3
  have := pd 0; have := pd 1; have := pd 2; have := pd 3
  unfold Inc at ic id
  unfold Interl
  rcases h0 with h0 | h0
  · left; omega
  · right; omega

theorem interl_inj {A : TT} {a : ℤ} {y : Fin 4 → ℤ} {c c' : Cell A}
    (h : Interl (A.vx a c) y) (h' : Interl (A.vx a c') y) : c = c' := by
  by_contra hne
  have n := non A a c c' hne
  unfold Interl at h h'
  unfold Non Ins at n
  rcases h with h | h <;> rcases h' with h' | h' <;> omega

/-- the bijection from the cells of the second
dissection to the cells of the first one. -/
theorem exists_phi {A B : TT} {a b : ℤ} (h : Adapted A a B b) (hs : A.sz = B.sz)
    (hab : b = a + 1 ∨ a = b + 1) : ∃ φ : Cell B ≃ Cell A,
      ∀ d c, Interl (A.vx a c) (B.vx b d) ↔ c = φ d := by
  choose ψ hψ using exists_interl h hs hab
  have inj : Function.Injective ψ := by
    intro c c' e
    have h1 := hψ c; have h2 := hψ c'
    rw [← e] at h2
    exact interl_inj h1 h2
  have bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).2 ⟨inj, by rw [card_cell, card_cell, hs]⟩
  refine ⟨(Equiv.ofBijective ψ bij).symm, fun d c => ?_⟩
  rw [Equiv.eq_symm_apply]
  constructor
  · intro h; exact interl_inj (hψ c).symm h.symm
  · intro e; rw [← e]; exact hψ c

/-- For matched cells and a diagonal `(p, q)` of the second dissection, seen as the diagonal of `f`:
the cell of the first dissection has at least 3 vertices between `p` and `q` iff the cell of the second
one lies between them; else it has at most one. -/
theorem side_match {A B : TT} {a b : ℤ} {c : Cell A} {d f : Cell B}
    (hi : Interl (A.vx a c) (B.vx b d)) :
    (3 ≤ cnt (A.vx a c) (B.vx b f 0) (B.vx b f 3) ↔
      (B.vx b f 0 ≤ B.vx b d 0 ∧ B.vx b d 3 ≤ B.vx b f 3)) ∧
    (cnt (A.vx a c) (B.vx b f 0) (B.vx b f 3) ≤ 1 ↔
      ¬ (B.vx b f 0 ≤ B.vx b d 0 ∧ B.vx b d 3 ≤ B.vx b f 3)) := by
  have ic := inc A a c
  have id := inc B b d
  have if' := inc B b f
  rw [cnt_ge3 ic, cnt_le1 ic]
  unfold Inc at ic id if'
  unfold Interl at hi
  by_cases e : f = d
  · subst e; rcases hi with hi | hi <;> omega
  · have n := non B b f d e
    unfold Non Ins at n
    rcases hi with hi | hi <;> omega

/-- Adaptedness is symmetric. -/
theorem Adapted.symm {A B : TT} {a b : ℤ} (h : Adapted A a B b) (hs : A.sz = B.sz)
    (hab : b = a + 1 ∨ a = b + 1) : Adapted B b A a := by
  obtain ⟨φ, hφ⟩ := exists_phi h hs hab
  intro e _ d
  have hi := (hφ d (φ d)).2 rfl
  have := side_match (f := e) hi.symm
  omega

theorem adapted_iff {A B : TT} {a b : ℤ} (hs : A.sz = B.sz) (hab : b = a + 1 ∨ a = b + 1) :
    Adapted A a B b ↔ Adapted B b A a :=
  ⟨fun h => h.symm hs hab, fun h => h.symm hs.symm hab.symm⟩

end TT
end FUSSB

/-! ### part Two -/

namespace FUSSB
open Finset

/-- A rooted tree on a finite set of letters: parent, and the relation "`v` is `f` or below `f`". -/
structure RT (V : Type) where
  r : V
  par : V → V
  le : V → V → Prop
  rk : V → ℕ
  step : ∀ e f, e ≠ r → f ≠ r → (le e f ↔ e = f ∨ le (par e) f)
  root : ∀ f, f ≠ r → ¬ le r f
  npar : ∀ f, f ≠ r → ¬ le (par f) f
  rk_lt : ∀ e, e ≠ r → rk (par e) < rk e

namespace RT
variable {V : Type}

/-- the edges of the tree: the edge of `e` joins `e` to its parent -/
abbrev Edge (P : RT V) : Type := {e : V // e ≠ P.r}

/-- the tree as a graph on the letters -/
def graph (P : RT V) : SimpleGraph V where
  Adj v w := (v ≠ P.r ∧ P.par v = w) ∨ (w ≠ P.r ∧ P.par w = v)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨h, e⟩ | ⟨h, e⟩ <;> · have := P.rk_lt v h; rw [e] at this; omega⟩

open Classical in
/-- indicator of the letters below the edge `f` -/
noncomputable def ind (P : RT V) (f v : V) : ℤ := if P.le v f then 1 else 0

theorem ind_step [DecidableEq V] (P : RT V) {e f : V} (he : e ≠ P.r) (hf : f ≠ P.r) :
    P.ind f e - P.ind f (P.par e) = if e = f then 1 else 0 := by
  have h1 := P.step e f he hf
  have h2 := P.npar f hf
  unfold ind
  by_cases c : e = f
  · subst c; simp [h1, h2]
  · have q : P.le e f ↔ P.le (P.par e) f := by rw [h1]; simp [c]
    rw [ite_eq_right c]
    by_cases d : P.le e f
    · rw [ite_eq_left d, ite_eq_left (q.1 d)]; rfl
    · rw [ite_eq_right d, ite_eq_right (fun h => d (q.2 h))]; rfl

theorem ind_root (P : RT V) {f : V} (hf : f ≠ P.r) : P.ind f P.r = 0 := by
  classical
  simp [ind, P.root f hf]

variable [Fintype V] [DecidableEq V]

/-- summation of differences along the way to the root -/
theorem tele (P : RT V) (h : V → ℤ) : ∀ (n : ℕ) (d : V), P.rk d = n →
    ∑ f : P.Edge, P.ind f d * (h f - h (P.par f)) = h d - h P.r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hn
    by_cases c : d = P.r
    · subst c
      rw [sub_self]
      exact Finset.sum_eq_zero fun f _ => by rw [P.ind_root f.2, zero_mul]
    · have hi := ih (P.rk (P.par d)) (by rw [← hn]; exact P.rk_lt d c) (P.par d) rfl
      have : ∀ f : P.Edge, P.ind f d * (h f - h (P.par f)) =
          (if (⟨d, c⟩ : P.Edge) = f then (h f - h (P.par f)) else 0)
            + P.ind f (P.par d) * (h f - h (P.par f)) := by
        intro f
        have := P.ind_step c f.2
        have e : P.ind f d = (if (⟨d, c⟩ : P.Edge) = f then 1 else 0) + P.ind f (P.par d) := by
          rw [← sub_eq_iff_eq_add, this]; simp only [Subtype.ext_iff]
        rw [e, add_mul]; congr 1; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun f _ => this f, Finset.sum_add_distrib, hi]
      simp

/-- the matrix of the two trees: row `e` (edge of `P`), column `f` (edge of `P'`) -/
noncomputable def G (P P' : RT V) : Matrix P.Edge P'.Edge ℤ :=
  fun e f => P'.ind f e - P'.ind f (P.par e)

/-- the two matrices are inverse to each other -/
theorem G_mul (P P' : RT V) : G P P' * G P' P = 1 := by
  ext e e'
  rw [Matrix.mul_apply]
  have t1 := P'.tele (P.ind e') _ e.1 rfl
  have t2 := P'.tele (P.ind e') _ (P.par e.1) rfl
  have : ∑ f, G P P' e f * G P' P f e' = P.ind e' e - P.ind e' (P.par e) := by
    simp only [G, sub_mul, Finset.sum_sub_distrib]
    rw [t1, t2]; ring
  rw [this, P.ind_step e.2 e'.2, Matrix.one_apply]
  simp only [Subtype.ext_iff]

omit [Fintype V] [DecidableEq V] in
theorem ind_01 (P : RT V) (f v : V) : P.ind f v = 0 ∨ P.ind f v = 1 := by
  classical
  unfold ind; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
theorem adj_par (P : RT V) {e : V} (he : e ≠ P.r) : P.graph.Adj e (P.par e) := .inl ⟨he, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem conn (P : RT V) : P.graph.Connected := by
  have : ∀ (n : ℕ) (d : V), P.rk d = n → P.graph.Reachable d P.r := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hn
      by_cases c : d = P.r
      · rw [c]
      · exact (P.adj_par c).reachable.trans
          (ih _ (by rw [← hn]; exact P.rk_lt d c) (P.par d) rfl)
  have ne : Nonempty V := ⟨P.r⟩
  exact ⟨fun u v => (this _ u rfl).trans (this _ v rfl).symm⟩

/-- the edge of the graph that belongs to `e` -/
def ed (P : RT V) (e : P.Edge) : Sym2 V := s(e.1, P.par e.1)

omit [Fintype V] [DecidableEq V] in
theorem ed_inj (P : RT V) : Function.Injective P.ed := by
  intro e f h
  unfold ed at h
  rw [Sym2.eq_iff] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Subtype.ext h.1
  · have a := P.rk_lt e.1 e.2
    have b := P.rk_lt f.1 f.2
    rw [h2] at a; rw [← h1] at b; omega

omit [Fintype V] [DecidableEq V] in
theorem edgeSet_eq (P : RT V) : P.graph.edgeSet = Set.range P.ed := by
  ext x
  induction x using Sym2.ind with
  | _ v w =>
    rw [SimpleGraph.mem_edgeSet, Set.mem_range]
    constructor
    · rintro (⟨h, e⟩ | ⟨h, e⟩)
      · exact ⟨⟨v, h⟩, by rw [ed, e]⟩
      · exact ⟨⟨w, h⟩, by rw [ed, e, Sym2.eq_swap]⟩
    · rintro ⟨e, h⟩
      have := P.adj_par e.2
      rw [← SimpleGraph.mem_edgeSet] at this ⊢
      rw [← h]; exact this

theorem isTree (P : RT V) : P.graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨P.conn, ?_⟩
  rw [P.edgeSet_eq, Nat.card_range_of_injective P.ed_inj,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨P.r⟩
  simp; omega

theorem isUnit_det (P P' : RT V) (σ : P.Edge ≃ P'.Edge) :
    ((G P P').submatrix id σ).det = 1 ∨ ((G P P').submatrix id σ).det = -1 := by
  have h : (G P P').submatrix id σ * (G P' P).submatrix σ id = 1 := by
    rw [Matrix.submatrix_mul_equiv, G_mul]; simp
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ this)

omit [Fintype V] in
/-- values of a column along one step in the second tree -/
theorem step_val (P : RT V) (f : P.Edge) {a b : V} (h : P.graph.Adj a b) :
    P.ind f b - P.ind f a = (if a = P.par f ∧ b = f then 1 else 0)
      - (if a = f ∧ b = P.par f then 1 else 0) := by
  have key : ∀ {a b : V}, a ≠ P.r → P.par a = b → P.ind f b - P.ind f a =
      (if a = P.par f ∧ b = f then 1 else 0) - (if a = f ∧ b = P.par f then 1 else 0) := by
    intro a b ha e
    have h1 := P.ind_step ha f.2
    have r1 := P.rk_lt a ha
    have r2 := P.rk_lt f.1 f.2
    subst e
    have n : ¬ (a = P.par f ∧ P.par a = f) := by
      rintro ⟨h, h'⟩; rw [h'] at r1; rw [← h] at r2; omega
    have q : (a = f ∧ P.par a = P.par f) ↔ a = f := ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
    simp only [n, q, ite_false]
    linarith
  rcases h with ⟨h, e⟩ | ⟨h, e⟩
  · exact key h e
  · have := key h e
    simp only [and_comm] at this ⊢
    linarith

omit [Fintype V] in
/-- an edge that is not used by a walk has equal values at both ends -/
theorem use_edge (P : RT V) (f : P.Edge) {u v : V} (p : P.graph.Walk u v)
    (h : P.ind f v ≠ P.ind f u) : P.ed f ∈ p.edges := by
  induction p with
  | nil => exact absurd rfl h
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    by_cases e : P.ind f c = P.ind f b
    · left
      have := P.step_val f hab
      unfold ed
      split_ifs at this with h1 h2 h2
      · rw [h1.1, h1.2, Sym2.eq_swap]
      · rw [h1.1, h1.2, Sym2.eq_swap]
      · rw [h2.2, h2.1]
      · exfalso; apply h; rw [e]; linarith
    · right; exact ih e

omit [Fintype V] in
/-- along the path from `u` to `v`, the difference of the indicator of `f` is 1, -1
or 0 as the path crosses the edge `f` forward (towards `f`), backward or not at all. -/
theorem path_val (P : RT V) (f : P.Edge) {u v : V} (p : P.graph.Walk u v) (hp : p.IsPath) :
    (P.ind f v - P.ind f u = 1 ↔ ∃ d ∈ p.darts, d.fst = P.par f ∧ d.snd = f) ∧
    (P.ind f v - P.ind f u = -1 ↔ ∃ d ∈ p.darts, d.fst = f ∧ d.snd = P.par f) ∧
    (P.ind f v - P.ind f u = 0 ↔ P.ed f ∉ p.edges) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    obtain ⟨i1, i2, i3⟩ := ih hp.1
    have sv := P.step_val f hab
    have na : ∀ x, s(a, x) ∉ q.edges := fun x hx =>
      hp.2 (SimpleGraph.Walk.fst_mem_support_of_mem_edges q hx)
    have nd1 : ∀ d ∈ q.darts, d.fst ≠ a := fun d hd e =>
      hp.2 (e ▸ SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts q hd)
    have nd2 : ∀ d ∈ q.darts, d.snd ≠ a := fun d hd e =>
      hp.2 (e ▸ SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts q hd)
    have rf := P.rk_lt f.1 f.2
    have nf : P.par f ≠ f := fun h => by rw [h] at rf; omega
    simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.edges_cons, List.mem_cons,
      exists_eq_or_imp, not_or]
    by_cases h1 : a = P.par f ∧ b = f
    · have h2 : ¬ (a = f ∧ b = P.par f) := fun h => nf (h1.1.symm.trans h.1)
      have z : P.ind f c - P.ind f b = 0 := i3.2 (by
        unfold ed; rw [← h1.1, Sym2.eq_swap]; exact na _)
      rw [ite_eq_left h1, ite_eq_right h2] at sv
      have t : P.ind f c - P.ind f a = 1 := by linarith
      rw [t]
      refine ⟨by simp [h1], ?_, ?_⟩
      · constructor
        · intro h; norm_num at h
        · rintro (h | ⟨d, hd, _, h⟩)
          · exact absurd h h2
          · exact absurd (h.trans h1.1.symm) (nd2 d hd)
      · constructor
        · intro h; norm_num at h
        · rintro ⟨h, _⟩; exact absurd (by unfold ed; rw [h1.1, h1.2, Sym2.eq_swap]) h
    · by_cases h2 : a = f ∧ b = P.par f
      · have z : P.ind f c - P.ind f b = 0 := i3.2 (by
          unfold ed; rw [← h2.1]; exact na _)
        rw [ite_eq_right h1, ite_eq_left h2] at sv
        have t : P.ind f c - P.ind f a = -1 := by linarith
        rw [t]
        refine ⟨?_, by simp [h2], ?_⟩
        · constructor
          · intro h; norm_num at h
          · rintro (h | ⟨d, hd, _, h⟩)
            · exact absurd h h1
            · exact absurd (h.trans h2.1.symm) (nd2 d hd)
        · constructor
          · intro h; norm_num at h
          · rintro ⟨h, _⟩; exact absurd (by unfold ed; rw [h2.1, h2.2]) h
      · rw [ite_eq_right h1, ite_eq_right h2] at sv
        have t : P.ind f c - P.ind f a = P.ind f c - P.ind f b := by linarith
        rw [t]
        refine ⟨by rw [i1]; simp [h1], by rw [i2]; simp [h2], ?_⟩
        rw [i3]
        have : P.ed f ≠ s(a, b) := by
          unfold ed; intro h; rw [Sym2.eq_iff] at h
          rcases h with h | h
          · exact h2 ⟨h.1.symm, h.2.symm⟩
          · exact h1 ⟨h.2.symm, h.1.symm⟩
        simp [this]

end RT
end FUSSB

/-! ### part Blk -/

namespace FUSSB
open Finset
namespace RT
variable {V : Type} [Fintype V] [DecidableEq V]

/-- the columns that meet a set of rows -/
noncomputable def C (P P' : RT V) (R : Finset P.Edge) : Finset P'.Edge :=
  univ.filter fun f => ∃ e ∈ R, G P P' e f ≠ 0

theorem mem_C (P P' : RT V) (R : Finset P.Edge) (f : P'.Edge) :
    f ∈ C P P' R ↔ ∃ e ∈ R, G P P' e f ≠ 0 := by
  rw [C, mem_filter]; simp only [mem_univ, true_and]

/-- the forest on all letters with the edges `R` -/
def F (P : RT V) (R : Finset P.Edge) : SimpleGraph V := SimpleGraph.fromEdgeSet (P.ed '' R)

omit [Fintype V] [DecidableEq V] in
theorem ed_ne (P : RT V) (e : P.Edge) : e.1 ≠ P.par e.1 := fun h => by
  have := P.rk_lt e.1 e.2; rw [← h] at this; omega

omit [Fintype V] [DecidableEq V] in
theorem F_edge (P : RT V) (R : Finset P.Edge) : (P.F R).edgeSet = P.ed '' R := by
  rw [F, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨e, _, rfl⟩ h
  exact P.ed_ne e (by simpa [ed] using h)

omit [Fintype V] [DecidableEq V] in
theorem F_le (P : RT V) (R : Finset P.Edge) : P.F R ≤ P.graph := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet, F_edge, P.edgeSet_eq]
  exact Set.image_subset_range _ _

omit [Fintype V] [DecidableEq V] in
theorem F_mem (P : RT V) (R : Finset P.Edge) (e : P.Edge) : P.ed e ∈ (P.F R).edgeSet ↔ e ∈ R := by
  rw [F_edge]
  constructor
  · rintro ⟨x, hx, h⟩; rw [← P.ed_inj h]; exact hx
  · intro h; exact ⟨e, h, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem F_adj (P : RT V) {R : Finset P.Edge} {e : P.Edge} (h : e ∈ R) :
    (P.F R).Adj e (P.par e) := by
  rw [← SimpleGraph.mem_edgeSet]; exact (P.F_mem R e).2 h

omit [DecidableEq V] in
theorem F_card (P : RT V) (R : Finset P.Edge) :
    R.card + Nat.card (P.F R).ConnectedComponent = Fintype.card V := by
  classical
  have := (P.isTree.isAcyclic.anti (P.F_le R)).ncard_edgeSet_add_card_connectedComponent
  rw [F_edge, Set.ncard_image_of_injective _ P.ed_inj, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card (α := V)] at this
  exact this

theorem reach_C (P P' : RT V) {R : Finset P.Edge} {u v : V} (h : (P.F R).Reachable u v) :
    (P'.F (C P P' R)).Reachable u v := by
  have key : ∀ e ∈ R, (P'.F (C P P' R)).Reachable e (P.par e) := by
    intro e he
    obtain ⟨p, hp⟩ := (P'.conn.preconnected (P.par e.1) e.1).exists_isPath
    refine SimpleGraph.Reachable.symm ⟨p.transfer _ ?_⟩
    intro x hx
    have hx' := SimpleGraph.Walk.edges_subset_edgeSet p hx
    rw [P'.edgeSet_eq] at hx'
    obtain ⟨f, rfl⟩ := hx'
    rw [F_mem, C, mem_filter]
    refine ⟨mem_univ _, e, he, fun h0 => ?_⟩
    exact (P'.path_val f p hp).2.2.1 h0 hx
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab q ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    rw [← SimpleGraph.mem_edgeSet, F_edge] at hab
    obtain ⟨e, he, h⟩ := hab
    rw [ed, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact key e he
    · rw [← h1, ← h2]; exact (key e he).symm

/-- map of the components -/
noncomputable def cc (P P' : RT V) (R : Finset P.Edge) :
    (P.F R).ConnectedComponent → (P'.F (C P P' R)).ConnectedComponent :=
  fun K => K.lift (fun v => (P'.F (C P P' R)).connectedComponentMk v) fun _ _ p _ =>
    SimpleGraph.ConnectedComponent.sound (reach_C P P' ⟨p⟩)

theorem cc_surj (P P' : RT V) (R : Finset P.Edge) : Function.Surjective (cc P P' R) := by
  intro K
  induction K using SimpleGraph.ConnectedComponent.ind with
  | _ v => exact ⟨(P.F R).connectedComponentMk v, rfl⟩

theorem card_le_C (P P' : RT V) (R : Finset P.Edge) : R.card ≤ (C P P' R).card := by
  have h1 := P.F_card R
  have h2 := P'.F_card (C P P' R)
  have h3 := Nat.card_le_card_of_surjective _ (cc_surj P P' R)
  omega

/-- equality holds iff both forests have the same components -/
theorem card_eq_iff (P P' : RT V) (R : Finset P.Edge) : (C P P' R).card = R.card ↔
    ∀ u v, (P'.F (C P P' R)).Reachable u v → (P.F R).Reachable u v := by
  have h1 := P.F_card R
  have h2 := P'.F_card (C P P' R)
  have hs := cc_surj P P' R
  constructor
  · intro h u v huv
    have e : Nat.card (P.F R).ConnectedComponent
        = Nat.card (P'.F (C P P' R)).ConnectedComponent := by omega
    have bij := (Nat.bijective_iff_surjective_and_card (cc P P' R)).2 ⟨hs, e⟩
    have : cc P P' R ((P.F R).connectedComponentMk u) = cc P P' R ((P.F R).connectedComponentMk v) :=
      SimpleGraph.ConnectedComponent.sound huv
    exact SimpleGraph.ConnectedComponent.exact (bij.1 this)
  · intro h
    have inj : Function.Injective (cc P P' R) := by
      intro K L
      induction K using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        induction L using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          intro e
          exact SimpleGraph.ConnectedComponent.sound (h u v (SimpleGraph.ConnectedComponent.exact e))
    have := Nat.card_eq_of_bijective _ ⟨inj, hs⟩
    omega

/-- a set of letters is connected in a graph -/
def Conn (H : SimpleGraph V) (S : Set V) : Prop := (H.induce S).Connected

omit [Fintype V] [DecidableEq V] in
/-- a set in which any two points are joined by a walk of a subgraph that stays in the set -/
theorem conn_of_walks {H H' : SimpleGraph V} (hle : H' ≤ H) {S : Set V} (hne : S.Nonempty)
    (hS : ∀ u ∈ S, ∀ v, H'.Reachable u v → v ∈ S)
    (hr : ∀ u ∈ S, ∀ v ∈ S, H'.Reachable u v) : Conn H S := by
  classical
  have : Nonempty S := hne.to_subtype
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := hr u u.2 v v.2
  have hw : ∀ x ∈ (p.mapLe hle).support, x ∈ S := by
    intro x hx
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hx
    exact hS u u.2 x ⟨p.takeUntil x hx⟩
  exact ⟨(p.mapLe hle).induce S hw⟩

omit [Fintype V] [DecidableEq V] in
theorem walk_of_conn {H : SimpleGraph V} {S : Set V} (h : Conn H S) {u v : V} (hu : u ∈ S)
    (hv : v ∈ S) : ∃ p : H.Walk u v, ∀ x ∈ p.support, x ∈ S := by
  obtain ⟨p⟩ := h.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  let g : H.induce S →g H := ⟨Subtype.val, fun h => h⟩
  refine ⟨p.map g, fun x hx => ?_⟩
  replace hx : x ∈ (p.map g).support := hx
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

theorem edge_in_comp (P P' : RT V) {R : Finset P.Edge}
    (h : ∀ K : (P.F R).ConnectedComponent, Conn P'.graph K.supp) {f : P'.Edge}
    (hf : f ∈ C P P' R) : ∃ K : (P.F R).ConnectedComponent, f.1 ∈ K.supp ∧ P'.par f ∈ K.supp := by
  rw [C, mem_filter] at hf
  obtain ⟨_, e, he, h0⟩ := hf
  refine ⟨(P.F R).connectedComponentMk e, ?_⟩
  obtain ⟨p, hp⟩ := walk_of_conn (h ((P.F R).connectedComponentMk e)) (u := P.par e) (v := e)
    (SimpleGraph.ConnectedComponent.sound (P.F_adj he).reachable.symm) rfl
  have hu := P'.use_edge f p (fun hh => h0 (by rw [G, hh, sub_self]))
  exact ⟨hp _ (SimpleGraph.Walk.fst_mem_support_of_mem_edges p hu),
    hp _ (SimpleGraph.Walk.snd_mem_support_of_mem_edges p hu)⟩

theorem tight_iff (P P' : RT V) (R : Finset P.Edge) : (C P P' R).card = R.card ↔
    ∀ K : (P.F R).ConnectedComponent, Conn P'.graph K.supp := by
  rw [card_eq_iff]
  constructor
  · intro h K
    induction K using SimpleGraph.ConnectedComponent.ind with
    | _ w =>
      refine conn_of_walks (P'.F_le (C P P' R)) ⟨w, rfl⟩ ?_ ?_
      · intro u hu v huv
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
        rw [← hu]; exact SimpleGraph.ConnectedComponent.sound (h u v huv).symm
      · intro u hu v hv
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv
        exact reach_C P P' (SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm))
  · rintro h u v ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab q ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rw [← SimpleGraph.mem_edgeSet, F_edge] at hab
      obtain ⟨f, hf, e⟩ := hab
      obtain ⟨K, k1, k2⟩ := edge_in_comp P P' h hf
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at k1 k2
      rw [ed, Sym2.eq_iff] at e
      rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact SimpleGraph.ConnectedComponent.exact (k1.trans k2.symm)
      · rw [← h1, ← h2]; exact SimpleGraph.ConnectedComponent.exact (k2.trans k1.symm)

/-- the columns of a tight set of rows -/
theorem tight_C (P P' : RT V) (R : Finset P.Edge) (h : (C P P' R).card = R.card) (f : P'.Edge) :
    f ∈ C P P' R ↔ ∃ K : (P.F R).ConnectedComponent, f.1 ∈ K.supp ∧ P'.par f ∈ K.supp := by
  refine ⟨edge_in_comp P P' ((tight_iff P P' R).1 h), ?_⟩
  rintro ⟨K, k1, k2⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at k1 k2
  obtain ⟨p⟩ := reach_C P P' (SimpleGraph.ConnectedComponent.exact (k2.trans k1.symm))
  have := P'.use_edge f (p.mapLe (P'.F_le _)) (fun hh => by
    have := P'.ind_step f.2 f.2; rw [hh] at this; simp at this)
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at this
  exact (P'.F_mem _ f).1 (SimpleGraph.Walk.edges_subset_edgeSet p this)

/-- `G` is fully indecomposable: no zero block `R × (complement of D)` with `0 < |R| = |D| < N - 1` -/
def FullyInd (P P' : RT V) : Prop :=
  ¬ ∃ (R : Finset P.Edge) (D : Finset P'.Edge), 1 ≤ R.card ∧ R.card = D.card ∧
    R.card + 2 ≤ Fintype.card V ∧ ∀ e ∈ R, ∀ f, f ∉ D → G P P' e f = 0

theorem fullyInd_iff (P P' : RT V) : FullyInd P P' ↔ ¬ ∃ S : Finset V, 2 ≤ S.card ∧
    S.card + 1 ≤ Fintype.card V ∧ Conn P.graph (S : Set V) ∧ Conn P'.graph (S : Set V) := by
  classical
  rw [FullyInd, not_iff_not]
  constructor
  · rintro ⟨R, D, h1, h2, h3, h4⟩
    have hsub : C P P' R ⊆ D := by
      intro f hf
      rw [C, mem_filter] at hf
      obtain ⟨_, e, he, h0⟩ := hf
      by_contra hn; exact h0 (h4 e he f hn)
    have ht : (C P P' R).card = R.card :=
      le_antisymm ((card_le_card hsub).trans h2.symm.le) (card_le_C P P' R)
    obtain ⟨e, he⟩ := card_pos.1 h1
    set K := (P.F R).connectedComponentMk e with hK
    have m1 : e.1 ∈ K.supp := rfl
    have m2 : P.par e ∈ K.supp := SimpleGraph.ConnectedComponent.sound (P.F_adj he).reachable.symm
    refine ⟨univ.filter (· ∈ K.supp), ?_, ?_, ?_, ?_⟩
    · have : ({e.1, P.par e.1} : Finset V) ⊆ univ.filter (· ∈ K.supp) := by
        intro x hx; rw [mem_insert, mem_singleton] at hx
        rw [mem_filter]; rcases hx with rfl | rfl
        · exact ⟨mem_univ _, m1⟩
        · exact ⟨mem_univ _, m2⟩
      have := card_le_card this
      rwa [card_pair (P.ed_ne e)] at this
    · by_contra hc
      have h5 : univ.filter (· ∈ K.supp) = (univ : Finset V) := by
        apply eq_of_subset_of_card_le (filter_subset _ _); rw [card_univ]; omega
      have h6 : ∀ v, v ∈ K.supp := fun v => by
        have := mem_univ v; rw [← h5, mem_filter] at this; exact this.2
      have : Subsingleton (P.F R).ConnectedComponent := by
        refine ⟨fun A B => ?_⟩
        induction A using SimpleGraph.ConnectedComponent.ind with
        | _ a =>
          induction B using SimpleGraph.ConnectedComponent.ind with
          | _ b => exact (h6 a).trans (h6 b).symm
      have := (Finite.card_le_one_iff_subsingleton (α := (P.F R).ConnectedComponent)).2 this
      have := P.F_card R
      omega
    · rw [coe_filter]; simp only [mem_univ, true_and, Set.ofPred_mem_eq]
      refine conn_of_walks (P.F_le R) ⟨e, m1⟩ ?_ ?_
      · intro u hu v huv
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
        rw [← hu]; exact SimpleGraph.ConnectedComponent.sound huv.symm
      · intro u hu v hv
        exact SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
    · rw [coe_filter]; simp only [mem_univ, true_and, Set.ofPred_mem_eq]
      exact (tight_iff P P' R).1 ht K
  · rintro ⟨S, h1, h2, h3, h4⟩
    set R : Finset P.Edge := univ.filter fun e => e.1 ∈ S ∧ P.par e ∈ S with hR
    have r1 : ∀ u v, (P.F R).Reachable u v → u = v ∨ (u ∈ S ∧ v ∈ S) := by
      rintro u v ⟨p⟩
      induction p with
      | nil => exact .inl rfl
      | @cons a b c hab q ih =>
        rw [← SimpleGraph.mem_edgeSet, F_edge] at hab
        obtain ⟨e, he, h⟩ := hab
        rw [mem_coe, hR, mem_filter] at he
        rw [ed, Sym2.eq_iff] at h
        have : a ∈ S ∧ b ∈ S := by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact he.2
          · rw [← h1, ← h2]; exact he.2.symm
        rcases ih with rfl | ih
        · exact .inr this
        · exact .inr ⟨this.1, ih.2⟩
    have r2 : ∀ u ∈ S, ∀ v ∈ S, (P.F R).Reachable u v := by
      intro u hu v hv
      obtain ⟨p, hp⟩ := walk_of_conn h3 hu hv
      refine ⟨p.transfer _ ?_⟩
      intro x hx
      have hx' := SimpleGraph.Walk.edges_subset_edgeSet p hx
      rw [P.edgeSet_eq] at hx'
      obtain ⟨f, rfl⟩ := hx'
      rw [F_mem, hR, mem_filter]
      exact ⟨mem_univ _, hp _ (SimpleGraph.Walk.fst_mem_support_of_mem_edges p hx),
        hp _ (SimpleGraph.Walk.snd_mem_support_of_mem_edges p hx)⟩
    have ht : (C P P' R).card = R.card := by
      rw [tight_iff]
      intro K
      induction K using SimpleGraph.ConnectedComponent.ind with
      | _ w =>
        by_cases hw : w ∈ S
        · have : ((P.F R).connectedComponentMk w).supp = (S : Set V) := by
            ext x
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
            constructor
            · intro h
              rcases r1 _ _ (SimpleGraph.ConnectedComponent.exact h) with rfl | h
              · exact hw
              · exact h.1
            · intro h; exact SimpleGraph.ConnectedComponent.sound (r2 x h w hw)
          rw [this]; exact h4
        · have : ((P.F R).connectedComponentMk w).supp = ({w} : Set V) := by
            ext x
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
            constructor
            · intro h
              rcases r1 _ _ (SimpleGraph.ConnectedComponent.exact h) with rfl | h
              · rfl
              · exact absurd h.2 hw
            · rintro rfl; rfl
          rw [this]
          exact ⟨fun a b => by rw [Subsingleton.elim a b]⟩
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 h1
    obtain ⟨w, hw⟩ : ∃ w, w ∉ S := by
      by_contra hc; push Not at hc
      rw [eq_univ_iff_forall.2 hc, card_univ] at h2; omega
    have hc := P.F_card R
    have hv0 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨w⟩
    refine ⟨R, C P P' R, ?_, ht.symm, ?_, ?_⟩
    · by_contra h0
      have h0 : R = ∅ := by rw [← card_eq_zero]; omega
      obtain ⟨p⟩ := r2 u hu v hv
      cases p with
      | nil => exact huv rfl
      | cons hab q =>
        rw [← SimpleGraph.mem_edgeSet, F_edge, h0] at hab
        simp at hab
    · have : Nontrivial (P.F R).ConnectedComponent := by
        refine ⟨(P.F R).connectedComponentMk u, (P.F R).connectedComponentMk w, fun h => ?_⟩
        rcases r1 _ _ (SimpleGraph.ConnectedComponent.exact h) with rfl | h
        · exact hw hu
        · exact hw h.2
      have := Finite.one_lt_card_iff_nontrivial.2 this
      omega
    · intro e he f hf
      by_contra h0
      exact hf (by rw [C, mem_filter]; exact ⟨mem_univ _, e, he, h0⟩)

end RT
end FUSSB

/-! ### part Two2 -/

namespace FUSSB
open Finset
namespace RT
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem G_val (P P' : RT V) (e : P.Edge) (f : P'.Edge) :
    G P P' e f = 0 ∨ G P P' e f = 1 ∨ G P P' e f = -1 := by
  unfold G
  rcases P'.ind_01 f e with h | h <;> rcases P'.ind_01 f (P.par e) with h' | h' <;>
    rw [h, h'] <;> simp

theorem G_mul_apply (P P' : RT V) (e e' : P.Edge) :
    ∑ f, G P P' e f * G P' P f e' = if e = e' then 1 else 0 := by
  have := congrFun (congrFun (G_mul P P') e) e'
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

/-- the columns meet `|R|` rows in exactly `|R|` columns -/
def Tight (P P' : RT V) (R : Finset P.Edge) : Prop := (C P P' R).card = R.card

/-- An irreducible diagonal block of the block-triangular (Dulmage-Mendelsohn) form of `G`: the rows
`R₂ \ R₁` and the columns `C R₂ \ C R₁`, for tight sets `R₁ ⊂ R₂` with no tight set strictly between. -/
def Block (P P' : RT V) (R₁ R₂ : Finset P.Edge) : Prop :=
  Tight P P' R₁ ∧ Tight P P' R₂ ∧ R₁ ⊂ R₂ ∧ ∀ R, R₁ ⊆ R → R ⊆ R₂ → Tight P P' R → R = R₁ ∨ R = R₂

theorem C_mono (P P' : RT V) {R S : Finset P.Edge} (h : R ⊆ S) : C P P' R ⊆ C P P' S := by
  intro f hf
  rw [C, mem_filter] at hf ⊢
  obtain ⟨u, e, he, h0⟩ := hf
  exact ⟨u, e, h he, h0⟩

theorem not_C (P P' : RT V) {R : Finset P.Edge} {f : P'.Edge} (h : f ∉ C P P' R) {e : P.Edge}
    (he : e ∈ R) : G P P' e f = 0 := by
  by_contra h0; exact h (by rw [C, mem_filter]; exact ⟨mem_univ _, e, he, h0⟩)

/-- no irreducible block has two rows. -/
theorem no_two_block (P P' : RT V) (R₁ R₂ : Finset P.Edge) (h : Block P P' R₁ R₂) :
    R₂.card ≠ R₁.card + 2 := by
  classical
  intro hc
  obtain ⟨t1, t2, ss, hb⟩ := h
  unfold Tight at t1 t2
  have hd : (R₂ \ R₁).card = 2 := by rw [card_sdiff_of_subset ss.1]; omega
  obtain ⟨e₁, e₂, hne, h12⟩ := card_eq_two.1 hd
  have m1 : e₁ ∈ R₂ \ R₁ := by rw [h12]; simp
  have m2 : e₂ ∈ R₂ \ R₁ := by rw [h12]; simp
  rw [mem_sdiff] at m1 m2
  -- each of the two rows meets all new columns
  have full : ∀ e, e ∈ R₂ ∧ e ∉ R₁ → ∀ f ∈ C P P' R₂, f ∉ C P P' R₁ → G P P' e f ≠ 0 := by
    intro e he f hf hf' h0
    have sub : insert e R₁ ⊆ R₂ := insert_subset he.1 ss.1
    have c1 : (insert e R₁).card = R₁.card + 1 := card_insert_of_notMem he.2
    have nt : ¬ Tight P P' (insert e R₁) := by
      intro ht
      rcases hb _ (subset_insert _ _) sub ht with h | h
      · rw [h] at c1; omega
      · rw [h] at c1; omega
    have hf2 : f ∉ C P P' (insert e R₁) := by
      intro hh; rw [C, mem_filter] at hh
      obtain ⟨_, x, hx, h1⟩ := hh
      rcases mem_insert.1 hx with rfl | hx
      · exact h1 h0
      · exact h1 (not_C P P' hf' hx)
    have l1 := card_le_C P P' (insert e R₁)
    have l2 : (C P P' (insert e R₁)).card < (C P P' R₂).card :=
      card_lt_card ⟨C_mono P P' sub, fun hh => hf2 (hh hf)⟩
    exact nt (by unfold Tight; omega)
  -- matrix over the field with two elements
  let g : Matrix P.Edge P'.Edge (ZMod 2) := (G P P').map (Int.castRingHom (ZMod 2))
  let g' : Matrix P'.Edge P.Edge (ZMod 2) := (G P' P).map (Int.castRingHom (ZMod 2))
  have hg : g * g' = 1 := by
    rw [← Matrix.map_mul, G_mul]; simp
  have g0 : ∀ e f, G P P' e f = 0 → g e f = 0 := by
    intro e f h; simp [g, h]
  have g1 : ∀ e f, G P P' e f ≠ 0 → g e f = 1 := by
    intro e f h
    rcases G_val P P' e f with h' | h' | h'
    · exact absurd h' h
    · simp [g, h']
    · simp only [g, Matrix.map_apply, h']; decide
  let x : (R₁ → ZMod 2) × ZMod 2 → P.Edge → ZMod 2 := fun p e =>
    if h : e ∈ R₁ then p.1 ⟨e, h⟩ else if e = e₁ ∨ e = e₂ then p.2 else 0
  have x0 : ∀ p f, f ∉ C P P' R₁ → Matrix.vecMul (x p) g f = 0 := by
    intro p f hf
    rw [Matrix.vecMul, dotProduct]
    have hz : ∀ e, e ≠ e₁ → e ≠ e₂ → x p e * g e f = 0 := by
      intro e h1 h2
      by_cases he : e ∈ R₁
      · rw [g0 e f (not_C P P' hf he), mul_zero]
      · simp only [x, he, dite_false, h1, h2, or_self, ite_false, zero_mul]
    rw [← sum_subset (subset_univ ({e₁, e₂} : Finset P.Edge)) (by
      intro e _ he
      rw [mem_insert, mem_singleton, not_or] at he
      exact hz e he.1 he.2), sum_pair hne]
    have a1 : x p e₁ = p.2 := by simp [x, m1.2]
    have a2 : x p e₂ = p.2 := by simp [x, m2.2]
    rw [a1, a2]
    by_cases hf2 : f ∈ C P P' R₂
    · rw [g1 _ _ (full e₁ m1 f hf2 hf), g1 _ _ (full e₂ m2 f hf2 hf), mul_one]
      exact CharTwo.add_self_eq_zero _
    · rw [g0 _ _ (not_C P P' hf2 m1.1), g0 _ _ (not_C P P' hf2 m2.1)]; simp
  let Φ : (R₁ → ZMod 2) × ZMod 2 → (C P P' R₁ → ZMod 2) := fun p f => Matrix.vecMul (x p) g f
  have inj : Function.Injective Φ := by
    intro p q h
    have h1 : Matrix.vecMul (x p) g = Matrix.vecMul (x q) g := by
      funext f
      by_cases hf : f ∈ C P P' R₁
      · exact congrFun h ⟨f, hf⟩
      · rw [x0 p f hf, x0 q f hf]
    have h2 : x p = x q := by
      have := congrArg (fun v => Matrix.vecMul v g') h1
      simpa only [Matrix.vecMul_vecMul, hg, Matrix.vecMul_one] using this
    refine Prod.ext (funext fun e => ?_) ?_
    · have := congrFun h2 e.1
      simpa [x, e.2] using this
    · have := congrFun h2 e₁
      simpa [x, m1.2] using this
  have := Fintype.card_le_of_injective Φ inj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe,
    Fintype.card_coe, t1] at this
  have : 0 < 2 ^ R₁.card := by positivity
  omega

end RT
end FUSSB

/-! ### part Setting -/

namespace FUSSB
open Finset
namespace TT

/-- the first cell of a dissection with at least one cell -/
def rootOf : (t : TT) → 0 < t.sz → Cell t
  | leaf, h => absurd h (by simp [sz])
  | node _ _ _, _ => none

theorem isRoot_iff : ∀ (t : TT) (h : 0 < t.sz) (c : Cell t), IsRoot t c ↔ c = rootOf t h
  | leaf, h, _ => absurd h (by simp [sz])
  | node _ _ _, _, _ => Iff.rfl

/-- `c` lies on the side of the diagonal of `f` that does not contain the first cell -/
def Below (t : TT) (a : ℤ) (c f : Cell t) : Prop :=
  t.vx a f 0 ≤ t.vx a c 0 ∧ t.vx a c 3 ≤ t.vx a f 3

/-- the dual tree of a dissection, rooted at the first cell -/
noncomputable def rt (t : TT) (h : 0 < t.sz) (a : ℤ) : RT (Cell t) where
  r := rootOf t h
  par := t.par
  le := Below t a
  rk := fun c => (t.fin a - a - (t.vx a c 3 - t.vx a c 0)).toNat
  step := by
    intro e f he hf
    replace he := fun h' => he ((isRoot_iff t h e).1 h')
    have hs := par_side t a e he
    have i1 := inc t a e; have i2 := inc t a f; have i3 := inc t a (t.par e)
    unfold Inc at i1 i2 i3
    unfold Below
    constructor
    · intro hb
      by_cases hef : e = f
      · exact .inl hef
      right
      have n1 := non t a e f hef
      by_cases hpf : t.par e = f
      · rw [hpf]; omega
      have n2 := non t a (t.par e) f hpf
      unfold Non Ins at n1 n2; unfold Side at hs
      omega
    · rintro (rfl | hb)
      · omega
      · unfold Side at hs; omega
  root := by
    intro f hf hb
    replace hf := fun h' => hf ((isRoot_iff t h f).1 h')
    have hr := (root_iff t a (rootOf t h)).1 ((isRoot_iff t h _).2 rfl)
    apply hf; rw [root_iff t a]
    have r := rng t a f
    simp only [Rng] at r; unfold Below at hb; omega
  npar := by
    intro f hf hb
    replace hf := fun h' => hf ((isRoot_iff t h f).1 h')
    have hs := par_side t a f hf
    have i1 := inc t a f; have i3 := inc t a (t.par f)
    unfold Below at hb; unfold Side at hs; unfold Inc at i1 i3; omega
  rk_lt := by
    intro e he
    replace he := fun h' => he ((isRoot_iff t h e).1 h')
    have hs := par_side t a e he
    have i1 := inc t a e; have i3 := inc t a (t.par e)
    have r := rng t a e; have r' := rng t a (t.par e)
    simp only [Rng] at r r'; unfold Side at hs; unfold Inc at i1 i3; omega

/-- The dual tree without a root: two cells are joined if they are different and have two common
vertices. -/
def dual (t : TT) (a : ℤ) : SimpleGraph (Cell t) where
  Adj c d := c ≠ d ∧ ∃ i j k l, i < j ∧ k < l ∧ t.vx a c i = t.vx a d k ∧ t.vx a c j = t.vx a d l
  symm := ⟨fun _ _ ⟨h, i, j, k, l, h1, h2, h3, h4⟩ => ⟨h.symm, k, l, i, j, h2, h1, h3.symm, h4.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem idx {x : Fin 4 → ℤ} (hx : Inc x) {i j : Fin 4} (hij : i < j) :
    x i < x j ∧ x 0 ≤ x i ∧ x j ≤ x 3 ∧ (x i = x 0 ∨ x i = x 1 ∨ x i = x 2) ∧
      (x j = x 1 ∨ x j = x 2 ∨ x j = x 3) := by
  unfold Inc at hx
  have q : ∀ i j : Fin 4, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by decide
  rcases q i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    omega

theorem share_side {x y : Fin 4 → ℤ} (hx : Inc x) (hy : Inc y) (n : Non x y) {i j k l : Fin 4}
    (hij : i < j) (hkl : k < l) (h1 : x i = y k) (h2 : x j = y l) :
    Side x (y 0) (y 3) ∨ Side y (x 0) (x 3) := by
  unfold Inc at hx hy
  have b1 := idx hx hij
  have b2 := idx hy hkl
  rw [h1, h2] at b1
  unfold Non Ins at n; unfold Side
  generalize y k = p at *; generalize y l = q at *
  rcases n with n | n | n | n
  · omega
  · omega
  · left; omega
  · right; omega

theorem dual_eq (t : TT) (h : 0 < t.sz) (a : ℤ) : t.dual a = (t.rt h a).graph := by
  have key : ∀ c d : Cell t, Side (t.vx a c) (t.vx a d 0) (t.vx a d 3) → d ≠ rootOf t h ∧ t.par d = c := by
    intro c d hs
    have ic := inc t a c; have id := inc t a d
    have rc := rng t a c
    have hd : ¬ IsRoot t d := by
      rw [root_iff t a]; simp only [Rng] at rc; unfold Side at hs; omega
    refine ⟨fun e => hd ((isRoot_iff t h d).2 e), ?_⟩
    by_contra hne
    have n := non t a _ _ hne
    have hs' := par_side t a d hd
    have ip := inc t a (t.par d)
    unfold Non Ins at n; unfold Side at hs hs'; unfold Inc at ic id ip
    omega
  have side_mem : ∀ (x : Fin 4 → ℤ) p q, Side x p q → ∃ i j : Fin 4, i < j ∧ x i = p ∧ x j = q := by
    intro x p q hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, 1, by decide, h1.symm, h2.symm⟩
    · exact ⟨1, 2, by decide, h1.symm, h2.symm⟩
    · exact ⟨2, 3, by decide, h1.symm, h2.symm⟩
  ext c d
  constructor
  · rintro ⟨hne, i, j, k, l, h1, h2, h3, h4⟩
    rcases share_side (inc t a c) (inc t a d) (non t a c d hne) h1 h2 h3 h4 with hs | hs
    · exact .inr (key c d hs)
    · exact .inl (key d c hs)
  · intro hadj
    have hne : c ≠ d := hadj.ne
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨i, j, hij, e1, e2⟩ := side_mem _ _ _ (par_side t a c (fun e => h1 ((isRoot_iff t h c).1 e)))
      replace h2 : t.par c = d := h2
      rw [h2] at e1 e2
      exact ⟨hne, 0, 3, i, j, by decide, hij, e1.symm, e2.symm⟩
    · obtain ⟨i, j, hij, e1, e2⟩ := side_mem _ _ _ (par_side t a d (fun e => h1 ((isRoot_iff t h d).1 e)))
      replace h2 : t.par d = c := h2
      rw [h2] at e1 e2
      exact ⟨hne, i, j, 0, 3, hij, by decide, e1, e2⟩

/-! ## The oriented diagonals and the matrix of the question -/

/-- the length of the circle in the doubled coordinates: `2 L = 4 N + 4` -/
def circ (t : TT) : ℤ := 4 * t.sz + 4

/-- the first end of the diagonal is the one that the question calls `u` (or `x`) -/
def Pos (t : TT) (a : ℤ) (e : Cell t) : Prop := (t.vx a e 0 - a) % 4 = 2

instance (t : TT) (a : ℤ) (e : Cell t) : Decidable (Pos t a e) := by unfold Pos; infer_instance

/-- `u` (for `a = 0`, `u` odd) or `x` (for `a = 1`, `x + 1/2` even), doubled -/
def beg (t : TT) (a : ℤ) (e : Cell t) : ℤ := if Pos t a e then t.vx a e 0 else t.vx a e 3

/-- `v` or `y`, doubled, with `beg < fend < beg + circ` -/
def fend (t : TT) (a : ℤ) (e : Cell t) : ℤ := if Pos t a e then t.vx a e 3 else t.vx a e 0 + t.circ

/-- the cell of the diagonal `e` on the arc from `beg` to `fend` -/
noncomputable def iC (t : TT) (a : ℤ) (e : Cell t) : Cell t := if Pos t a e then e else t.par e

/-- the other cell of the diagonal `e` -/
noncomputable def jC (t : TT) (a : ℤ) (e : Cell t) : Cell t := if Pos t a e then t.par e else e

/-- the point `p` of the circle lies strictly on the arc from `x` to `y` -/
def OnArc (t : TT) (x y p : ℤ) : Prop := (x < p ∧ p < y) ∨ (x < p + t.circ ∧ p + t.circ < y)

instance (t : TT) (x y p : ℤ) : Decidable (OnArc t x y p) := by unfold OnArc; infer_instance

/-- the letter set `B_f`: the cells `c` with at least 3 vertices on the arc of `f` -/
def InB (B : TT) (b : ℤ) (f : Cell B) (c : Fin 4 → ℤ) : Prop :=
  3 ≤ (univ.filter fun r => OnArc B (B.beg b f) (B.fend b f) (c r)).card

instance (B : TT) (b : ℤ) (f : Cell B) (c : Fin 4 → ℤ) : Decidable (InB B b f c) := by
  unfold InB; infer_instance

/-- the entries `G_ef = [i in B_f] - [j in B_f]` -/
noncomputable def Gef (A : TT) (a : ℤ) (B : TT) (b : ℤ) (e : Cell A) (f : Cell B) : ℤ :=
  (if InB B b f (A.vx a (A.iC a e)) then 1 else 0) - (if InB B b f (A.vx a (A.jC a e)) then 1 else 0)

/-- The residues of the ends, and the cells `i`, `j`: both contain the two ends; `i` lies on the closed
arc from `beg` to `fend`, `j` on the closed arc from `fend` to `beg + circ`. -/
theorem ij_spec (t : TT) (a : ℤ) (e : Cell t) (he : ¬ IsRoot t e) :
    (t.beg a e - a) % 4 = 2 ∧ (t.fend a e - a) % 4 = 0 ∧
    t.beg a e < t.fend a e ∧ t.fend a e < t.beg a e + t.circ ∧
    (∀ r, ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ t.beg a e ≤ t.vx a (t.iC a e) r + k * t.circ ∧
      t.vx a (t.iC a e) r + k * t.circ ≤ t.fend a e) ∧
    (∀ r, ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ t.fend a e ≤ t.vx a (t.jC a e) r + k * t.circ ∧
      t.vx a (t.jC a e) r + k * t.circ ≤ t.beg a e + t.circ) := by
  have r := rng t a e; have r' := rng t a (t.par e)
  have hs := par_side t a e he
  have i := inc t a e; have i' := inc t a (t.par e)
  simp only [Rng, fin] at r r'
  unfold Side at hs; unfold Inc at i i'
  have ec : t.circ = 4 * t.sz + 4 := rfl
  have fo : ∀ x : Fin 4 → ℤ, Inc x → ∀ s, x s = x 0 ∨ x s = x 1 ∨ x s = x 2 ∨ x s = x 3 := by
    intro x _ s; fin_cases s <;> simp
  by_cases hp : Pos t a e
  · simp only [beg, fend, iC, jC, hp, ite_true]
    unfold Pos at hp
    refine ⟨by omega, by omega, by omega, by omega, fun s => ⟨0, .inl rfl, ?_⟩, fun s => ?_⟩
    · have := fo _ (inc t a e) s; omega
    · have := fo _ (inc t a (t.par e)) s
      by_cases hh : t.vx a e 3 ≤ t.vx a (t.par e) s
      · exact ⟨0, .inl rfl, by omega, by omega⟩
      · exact ⟨1, .inr rfl, by omega, by omega⟩
  · simp only [beg, fend, iC, jC, hp, ite_false]
    unfold Pos at hp
    refine ⟨by omega, by omega, by omega, by omega, fun s => ?_, fun s => ⟨1, .inr rfl, ?_⟩⟩
    · have := fo _ (inc t a (t.par e)) s
      by_cases hh : t.vx a e 3 ≤ t.vx a (t.par e) s
      · exact ⟨0, .inl rfl, by omega, by omega⟩
      · exact ⟨1, .inr rfl, by omega, by omega⟩
    · have := fo _ (inc t a e) s; omega

/-- the sign of a diagonal -/
def sg (t : TT) (a : ℤ) (e : Cell t) : ℤ := if Pos t a e then 1 else -1

theorem sg_sq (t : TT) (a : ℤ) (e : Cell t) : sg t a e * sg t a e = 1 := by
  unfold sg; split_ifs <;> norm_num

theorem inB_iff {A B : TT} {a b : ℤ} (hs : A.sz = B.sz) (hab : b = a + 1 ∨ a = b + 1)
    {c : Cell A} {d f : Cell B} (hi : Interl (A.vx a c) (B.vx b d)) :
    InB B b f (A.vx a c) ↔ (Pos B b f ↔ Below B b d f) := by
  have sm := side_match (f := f) hi
  have rc := rng A a c; have rf := rng B b f
  have pc := par_mod A a c; have pf := par_mod B b f
  simp only [Rng, fin] at rc rf
  have ec : B.circ = 4 * B.sz + 4 := rfl
  have q0 := pc 0; have q1 := pc 1; have q2 := pc 2; have q3 := pc 3
  have p0 := pf 0; have p3 := pf 3
  unfold InB
  by_cases hp : Pos B b f
  · have : (univ.filter fun r => OnArc B (B.beg b f) (B.fend b f) (A.vx a c r)).card
        = cnt (A.vx a c) (B.vx b f 0) (B.vx b f 3) := by
      unfold cnt; congr 1; ext r
      simp only [mem_filter, mem_univ, true_and, OnArc, beg, fend, hp, ite_true]
      have : A.vx a c r = A.vx a c 0 ∨ A.vx a c r = A.vx a c 1 ∨ A.vx a c r = A.vx a c 2 ∨
        A.vx a c r = A.vx a c 3 := by fin_cases r <;> simp
      omega
    rw [this, sm.1]; simp only [hp, true_iff, Below]
  · have : (univ.filter fun r => OnArc B (B.beg b f) (B.fend b f) (A.vx a c r)).card
        + cnt (A.vx a c) (B.vx b f 0) (B.vx b f 3) = 4 := by
      have one : ∀ r, (if OnArc B (B.beg b f) (B.fend b f) (A.vx a c r) then 1 else 0)
          + (if B.vx b f 0 < A.vx a c r ∧ A.vx a c r < B.vx b f 3 then 1 else 0) = 1 := by
        intro r
        have h1 : A.vx a c r = A.vx a c 0 ∨ A.vx a c r = A.vx a c 1 ∨ A.vx a c r = A.vx a c 2 ∨
          A.vx a c r = A.vx a c 3 := by fin_cases r <;> simp
        have h2 := pc r
        simp only [OnArc, beg, fend, hp, ite_false]
        clear sm hi q0 q1 q2 q3 pc pf
        generalize A.vx a c r = p at *
        split_ifs <;> omega
      rw [cnt_eq, card_filter, Fin.sum_univ_four]
      have := one 0; have := one 1; have := one 2; have := one 3
      omega
    have e : (3 ≤ (univ.filter fun r => OnArc B (B.beg b f) (B.fend b f) (A.vx a c r)).card)
        ↔ cnt (A.vx a c) (B.vx b f 0) (B.vx b f 3) ≤ 1 := by omega
    rw [e, sm.2]; simp only [hp, false_iff, Below]

end TT

namespace RT
variable {V W : Type}

/-- transport of a rooted tree along a bijection of the letters -/
def map (P : RT W) (φ : W ≃ V) : RT V where
  r := φ P.r
  par v := φ (P.par (φ.symm v))
  le v f := P.le (φ.symm v) (φ.symm f)
  rk v := P.rk (φ.symm v)
  step := by
    intro e f he hf
    have := P.step (φ.symm e) (φ.symm f) (fun h => he (by rw [← h]; simp)) (fun h => hf (by rw [← h]; simp))
    simpa using this
  root := by
    intro f hf
    have := P.root (φ.symm f) (fun h => hf (by rw [← h]; simp))
    simpa using this
  npar := by
    intro f hf
    have := P.npar (φ.symm f) (fun h => hf (by rw [← h]; simp))
    simpa using this
  rk_lt := by
    intro e he
    have := P.rk_lt (φ.symm e) (fun h => he (by rw [← h]; simp))
    simpa using this

/-- the edges of the transported tree -/
def eqv (P : RT W) (φ : W ≃ V) : P.Edge ≃ (P.map φ).Edge :=
  φ.subtypeEquiv fun a => by simp [map]

theorem map_ind (P : RT W) (φ : W ≃ V) (f v : W) : (P.map φ).ind (φ f) (φ v) = P.ind f v := by
  classical
  have : (P.map φ).le (φ v) (φ f) = P.le v f := by
    change P.le (φ.symm (φ v)) (φ.symm (φ f)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  unfold ind; simp only [this]

theorem map_graph (P : RT W) (φ : W ≃ V) : (P.map φ).graph = P.graph.comap φ.symm := by
  have q : ∀ v w : V, φ (P.par (φ.symm v)) = w ↔ P.par (φ.symm v) = φ.symm w := fun v w => by
    rw [Equiv.eq_symm_apply]
  have q' : ∀ v : V, v ≠ φ P.r ↔ φ.symm v ≠ P.r := fun v => by
    rw [ne_eq, ne_eq, Equiv.symm_apply_eq]
  ext v w
  simp only [graph, map, SimpleGraph.comap_adj, q, q']

end RT

namespace TT

/-- the matrix of the question is the matrix of the two rooted trees, up to signs -/
theorem Gef_eq {A B : TT} {a b : ℤ} (hs : A.sz = B.sz) (hab : b = a + 1 ∨ a = b + 1)
    (hA : 0 < A.sz) (hB : 0 < B.sz) (φ : Cell B ≃ Cell A)
    (hφ : ∀ d, Interl (A.vx a (φ d)) (B.vx b d))
    (e : (A.rt hA a).Edge) (f : (B.rt hB b).Edge) :
    Gef A a B b e f = sg A a e * sg B b f *
      RT.G (A.rt hA a) ((B.rt hB b).map φ) e ((B.rt hB b).eqv φ f) := by
  classical
  have key : ∀ c : Cell A, (if InB B b f (A.vx a c) then (1 : ℤ) else 0) =
      if Pos B b f then ((B.rt hB b).map φ).ind ((B.rt hB b).eqv φ f) c
        else 1 - ((B.rt hB b).map φ).ind ((B.rt hB b).eqv φ f) c := by
    intro c
    have h1 := inB_iff (f := f.1) hs hab (hφ (φ.symm c))
    rw [Equiv.apply_symm_apply] at h1
    have h2 : ((B.rt hB b).map φ).ind ((B.rt hB b).eqv φ f) c
        = if Below B b (φ.symm c) f then 1 else 0 := by
      have := (B.rt hB b).map_ind φ f (φ.symm c)
      rw [Equiv.apply_symm_apply] at this
      exact this
    rw [h2]
    by_cases p : Pos B b f <;> by_cases q : Below B b (φ.symm c) f <;> simp [h1, p, q]
  unfold Gef RT.G
  rw [key, key]
  have hp : (A.rt hA a).par e = A.par e := rfl
  rw [hp]
  by_cases p : Pos A a e <;> by_cases q : Pos B b f <;> simp only [iC, jC, sg, p, q, ite_true, ite_false] <;> ring

end TT
end FUSSB

/-! ### part Cross -/

namespace FUSSB
open Finset
namespace TT

/-- the part of a dissection on the far side of the diagonal of a cell is a dissection -/
theorem subtree (t : TT) (a : ℤ) (e : Cell t) : ∃ (s : TT) (m : Cell s → Cell t),
    s.fin (t.vx a e 0) = t.vx a e 3 ∧ ∀ d, s.vx (t.vx a e 0) d = t.vx a (m d) := by
  refine cell_ind (P := fun t a e => ∃ (s : TT) (m : Cell s → Cell t),
    s.fin (t.vx a e 0) = t.vx a e 3 ∧ ∀ d, s.vx (t.vx a e 0) d = t.vx a (m d)) ?_ ?_ ?_ ?_ t a e
  · intro A B C a
    exact ⟨node A B C, id, fin_node A B C a, fun d => rfl⟩
  · rintro A B C a c ⟨s, m, h1, h2⟩
    exact ⟨s, fun d => some (Sum.inl (m d)), h1, h2⟩
  · rintro A B C a c ⟨s, m, h1, h2⟩
    exact ⟨s, fun d => some (Sum.inr (Sum.inl (m d))), h1, h2⟩
  · rintro A B C a c ⟨s, m, h1, h2⟩
    exact ⟨s, fun d => some (Sum.inr (Sum.inr (m d))), h1, h2⟩

/-- parity of a crossing, for the unoriented intervals -/
theorem cross_mod {A B : TT} {a b : ℤ} (h : Adapted A a B b) (hab : b = a + 1 ∨ a = b + 1)
    (e : Cell A) (f : Cell B) (hf : ¬ IsRoot B f) :
    (B.vx b f 0 < A.vx a e 0 → A.vx a e 0 < B.vx b f 3 → B.vx b f 3 < A.vx a e 3 →
      (B.vx b f 3 - A.vx a e 0) % 4 = 1) ∧
    (A.vx a e 0 < B.vx b f 0 → B.vx b f 0 < A.vx a e 3 → A.vx a e 3 < B.vx b f 3 →
      (B.vx b f 0 - A.vx a e 0) % 4 = 1) := by
  obtain ⟨s, m, h1, h2⟩ := subtree A a e
  have pe := par_mod A a e 0
  have p0 := par_mod B b f 0
  have p3 := par_mod B b f 3
  constructor
  · intro c1 c2 c3
    refine cut_parity _ s _ (by omega) c2 (by rw [h1]; exact c3) fun d hd => ?_
    have r := rng s (A.vx a e 0) d
    apply h f hf (m d)
    rw [← h2 d, ← hd]
    simp only [Rng] at r
    rw [cnt_eq, cnt_eq]
    split_ifs <;> omega
  · intro c1 c2 c3
    refine cut_parity _ s _ (by omega) c1 (by rw [h1]; exact c2) fun d hd => ?_
    have r := rng s (A.vx a e 0) d
    have pd := par_mod s (A.vx a e 0) d
    have := pd 0; have := pd 1; have := pd 2; have := pd 3
    apply h f hf (m d)
    rw [← h2 d]
    simp only [Rng] at r
    rw [h1] at r
    rw [cnt_eq] at hd ⊢
    split_ifs at hd <;> split_ifs <;> omega

/-- if the two cells of `e` are on different sides of `f`, then `e` and `f` cross -/
theorem cross_of_ne {A B : TT} {a b : ℤ} (h : Adapted A a B b) (hs : A.sz = B.sz)
    (hab : b = a + 1 ∨ a = b + 1) (e : Cell A) (f : Cell B) (he : ¬ IsRoot A e) (hf : ¬ IsRoot B f)
    (h0 : Gef A a B b e f ≠ 0) :
    (B.vx b f 0 < A.vx a e 0 ∧ A.vx a e 0 < B.vx b f 3 ∧ B.vx b f 3 < A.vx a e 3) ∨
    (A.vx a e 0 < B.vx b f 0 ∧ B.vx b f 0 < A.vx a e 3 ∧ A.vx a e 3 < B.vx b f 3) := by
  obtain ⟨φ, hφ⟩ := exists_phi h hs hab
  have key : ∀ c : Cell A, InB B b f (A.vx a c) ↔
      (Pos B b f ↔ 3 ≤ cnt (A.vx a c) (B.vx b f 0) (B.vx b f 3)) := by
    intro c
    have hi := (hφ (φ.symm c) c).2 (by simp)
    rw [inB_iff hs hab hi, (side_match hi).1]; rfl
  have ho : ¬ (3 ≤ cnt (A.vx a e) (B.vx b f 0) (B.vx b f 3) ↔
      3 ≤ cnt (A.vx a (A.par e)) (B.vx b f 0) (B.vx b f 3)) := by
    intro hh
    apply h0
    have : InB B b f (A.vx a e) ↔ InB B b f (A.vx a (A.par e)) := by rw [key, key, hh]
    unfold Gef iC jC
    split_ifs <;> first | rfl | tauto
  have a1 := h f hf e
  have a2 := h f hf (A.par e)
  have i1 := inc A a e; have i2 := inc A a (A.par e); have i3 := inc B b f
  have l1 := cnt_ge3 i1 (x := B.vx b f 0) (y := B.vx b f 3)
  have l2 := cnt_ge3 i2 (x := B.vx b f 0) (y := B.vx b f 3)
  have m1 := cnt_le1 i1 (x := B.vx b f 0) (y := B.vx b f 3)
  have m2 := cnt_le1 i2 (x := B.vx b f 0) (y := B.vx b f 3)
  have ps := par_side A a e he
  have p0 := par_mod B b f 0
  have p3 := par_mod B b f 3
  have q0 := par_mod A a e 0
  have q3 := par_mod A a e 3
  unfold Inc at i1 i2 i3
  unfold Side at ps
  generalize cnt (A.vx a e) (B.vx b f 0) (B.vx b f 3) = n1 at *
  generalize cnt (A.vx a (A.par e)) (B.vx b f 0) (B.vx b f 3) = n2 at *
  by_cases g1 : 3 ≤ n1
  · have g2 : n2 ≤ 1 := by
      by_contra g; exact ho ⟨fun _ => by omega, fun _ => g1⟩
    have g1' := l1.1 g1
    have g2' := m2.1 g2
    clear l1 l2 m1 m2 ho key
    omega
  · have g2 : 3 ≤ n2 := by
      by_contra g; exact ho ⟨fun h => absurd h g1, fun h => absurd h g⟩
    have g1' := m1.1 (by omega)
    have g2' := l2.1 g2
    clear l1 l2 m1 m2 ho key
    omega

/-- the lift `k` of the diagonal `f = (x, y)` crosses `e = (u, v)` as `u < x < v < y < u + L` -/
def Lift (A : TT) (a : ℤ) (B : TT) (b : ℤ) (e : Cell A) (f : Cell B) (k : ℤ) : Prop :=
  A.beg a e < B.beg b f + k * A.circ ∧ B.beg b f + k * A.circ < A.fend a e ∧
  A.fend a e < B.fend b f + k * A.circ ∧ B.fend b f + k * A.circ < A.beg a e + A.circ

theorem exists_lift {A B : TT} {a b : ℤ} (h : Adapted A a B b) (hs : A.sz = B.sz)
    (hab : b = a + 1) (e : Cell A) (f : Cell B) (he : ¬ IsRoot A e) (hf : ¬ IsRoot B f)
    (h0 : Gef A a B b e f ≠ 0) : ∃ k, Lift A a B b e f k := by
  have hc := cross_of_ne h hs (.inl hab) e f he hf h0
  have hm := cross_mod h (.inl hab) e f hf
  have r := rng A a e; have r' := rng B b f
  simp only [Rng, fin] at r r'
  have ec : A.circ = 4 * A.sz + 4 := rfl
  have ec' : B.circ = 4 * B.sz + 4 := rfl
  have : ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧ Lift A a B b e f k := by
    unfold Lift beg fend Pos
    rcases hc with hc | hc
    · have m := hm.1 hc.1 hc.2.1 hc.2.2
      by_cases p : (A.vx a e 0 - a) % 4 = 2
      · refine ⟨0, by simp, ?_⟩
        have p' : ¬ (B.vx b f 0 - b) % 4 = 2 := by omega
        simp only [p, p', ite_true, ite_false]; omega
      · refine ⟨1, by simp, ?_⟩
        have p' : (B.vx b f 0 - b) % 4 = 2 := by omega
        simp only [p, p', ite_true, ite_false]; omega
    · have m := hm.2 hc.1 hc.2.1 hc.2.2
      by_cases p : (A.vx a e 0 - a) % 4 = 2
      · refine ⟨0, by simp, ?_⟩
        have p' : (B.vx b f 0 - b) % 4 = 2 := by omega
        simp only [p, p', ite_true]; omega
      · refine ⟨0, by simp, ?_⟩
        have p' : ¬ (B.vx b f 0 - b) % 4 = 2 := by omega
        simp only [p, p', ite_false]; omega
  obtain ⟨k, _, hk⟩ := this
  exact ⟨k, hk⟩

theorem lift_unique {A B : TT} {a b : ℤ} {e : Cell A} {f : Cell B} {k k' : ℤ}
    (h : Lift A a B b e f k) (h' : Lift A a B b e f k') : k = k' := by
  unfold Lift at h h'
  have c0 : 0 < A.circ := by unfold circ; omega
  have h1 : (k - k') * A.circ < 1 * A.circ := by linarith [h.2.1, h'.1, h.2.2.1, h.2.2.2, h'.2.1, h'.2.2]
  have h2 : (k' - k) * A.circ < 1 * A.circ := by linarith [h.2.1, h'.1, h.2.2.1, h.2.2.2, h'.2.1, h'.2.2]
  have h1 := lt_of_mul_lt_mul_right h1 c0.le
  have h2 := lt_of_mul_lt_mul_right h2 c0.le
  omega

/-- the crossing never has the other orientation `u < y < v < x + L < u + L` -/
theorem no_other {A B : TT} {a b : ℤ} {e : Cell A} {f : Cell B} {k : ℤ}
    (h : Lift A a B b e f k) (k' : ℤ) :
    ¬ (A.beg a e < B.fend b f + k' * A.circ ∧ B.fend b f + k' * A.circ < A.fend a e ∧
      A.fend a e < B.beg b f + (k' + 1) * A.circ ∧
      B.beg b f + (k' + 1) * A.circ < A.beg a e + A.circ) := by
  intro h'
  unfold Lift at h
  have c0 : 0 < A.circ := by unfold circ; omega
  have h1 : (k - k') * A.circ < 1 * A.circ := by linarith [h.2.1, h'.1, h.2.2.1, h.2.2.2, h'.2.1, h'.2.2]
  have h2 : 0 * A.circ < (k - k') * A.circ := by linarith [h.2.1, h'.1, h.2.2.1, h.2.2.2, h'.2.1, h'.2.2]
  have h1 := lt_of_mul_lt_mul_right h1 c0.le
  have h2 := lt_of_mul_lt_mul_right h2 c0.le
  omega

/-- `2 E_ef = 2 (x + y - u - v)` for the lift `k` -/
def twoE (A : TT) (a : ℤ) (B : TT) (b : ℤ) (e : Cell A) (f : Cell B) (k : ℤ) : ℤ :=
  (B.beg b f + k * A.circ) + (B.fend b f + k * A.circ) - A.beg a e - A.fend a e

/-- `E_ef` is an odd integer from 1 to `2 N + 1` -/
theorem E_odd {A B : TT} {a b : ℤ} (hab : b = a + 1) {e : Cell A} {f : Cell B}
    (he : ¬ IsRoot A e) (hf : ¬ IsRoot B f) {k : ℤ} (h : Lift A a B b e f k) :
    ∃ m : ℕ, m ≤ A.sz ∧ twoE A a B b e f k = 2 * (2 * m + 1) := by
  have s1 := ij_spec A a e he
  have s2 := ij_spec B b f hf
  unfold Lift at h; unfold twoE
  have ec : A.circ = 4 * A.sz + 4 := rfl
  have q : k * A.circ = 4 * (k * (A.sz + 1)) := by rw [ec]; ring
  generalize k * (A.sz + 1 : ℤ) = z at q
  generalize k * A.circ = w at *
  obtain ⟨a1, a2, a3, a4, -, -⟩ := s1
  obtain ⟨b1, b2, b3, b4, -, -⟩ := s2
  refine ⟨((B.beg b f + w + (B.fend b f + w) - A.beg a e - A.fend a e - 2) / 4).toNat, ?_, ?_⟩ <;>
    omega

/-- the entries of a `1 × 1` block, and all nonzero entries. -/
theorem cos_pos {A B : TT} {a b : ℤ} (hab : b = a + 1) {e : Cell A} {f : Cell B}
    (he : ¬ IsRoot A e) (hf : ¬ IsRoot B f) {k : ℤ} (h : Lift A a B b e f k) (s : ℝ) (h0 : 0 ≤ s)
    (h1 : s < Real.pi / (2 * A.sz)) :
    0 < Real.cos (s * ((twoE A a B b e f k : ℝ) / 2 - A.sz - 1)) := by
  obtain ⟨m, hm, hE⟩ := E_odd hab he hf h
  have hN : (0 : ℝ) < A.sz := by
    have : 0 < A.sz := by
      rcases A with _ | _
      · exact nomatch e
      · simp [sz]
    exact_mod_cast this
  rw [hE]
  have hm' : (m : ℝ) ≤ A.sz := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by positivity
  rw [lt_div_iff₀ (by positivity)] at h1
  push_cast
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith

theorem sin_pos {A B : TT} {a b : ℤ} (hab : b = a + 1) {e : Cell A} {f : Cell B}
    (he : ¬ IsRoot A e) (hf : ¬ IsRoot B f) {k : ℤ} (h : Lift A a B b e f k) :
    0 < Real.sin (Real.pi * ((twoE A a B b e f k : ℝ) / 2) / (2 * A.sz + 2)) := by
  obtain ⟨m, hm, hE⟩ := E_odd hab he hf h
  rw [hE]
  have hm' : (m : ℝ) ≤ A.sz := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hp := Real.pi_pos
  push_cast
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end TT
end FUSSB

/-! ### part Proj -/

namespace FUSSB
open Finset
namespace TT

/-! ## Projection to the `(N + 2)`-gon -/

/-- two chords `{p, q}`, `{p', q'}` of the `M`-gon (vertices are integers modulo `M`) are equal -/
def SameChord (M p q p' q' : ℤ) : Prop :=
  (M ∣ p' - p ∧ M ∣ q' - q) ∨ (M ∣ p' - q ∧ M ∣ q' - p)

/-- the chord `{p', q'}` lies on one closed side of the chord `{p, q}`, where `p < q < p + M`:
it has representatives `s < t` with `p ≤ s < t ≤ q` or `q ≤ s < t ≤ p + M` -/
def NonCrossing (M p q p' q' : ℤ) : Prop :=
  ∃ s t, SameChord M s t p' q' ∧ ((p ≤ s ∧ s < t ∧ t ≤ q) ∨ (q ≤ s ∧ s < t ∧ t ≤ p + M))

theorem not_same {M p q p' q' s t : ℤ} (hq : p < q) (hM : q < p + M) (h : SameChord M s t p' q')
    (h' : (p ≤ s ∧ s < t ∧ t ≤ q ∧ (p < s ∨ t < q)) ∨ (q ≤ s ∧ s < t ∧ t ≤ p + M ∧ (q < s ∨ t < p + M))) :
    ¬ SameChord M p q p' q' := by
  intro hh
  have small : ∀ x y : ℤ, M ∣ x → y = x → -M < y → y < M → y = 0 := by
    intro x y h1 h2 h3 h4
    subst h2
    exact Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨h3, h4⟩)
  have two : ∀ x : ℤ, M ∣ x → 0 < x → x ≤ M → x = M := by
    intro x h1 h2 h3
    have := Int.le_of_dvd h2 h1; omega
  have hs : SameChord M p q s t := by
    unfold SameChord at *
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hh with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; constructor
      · have := dvd_sub h3 h1; rwa [show p' - p - (p' - s) = s - p by ring] at this
      · have := dvd_sub h4 h2; rwa [show q' - q - (q' - t) = t - q by ring] at this
    · right; constructor
      · have := dvd_sub h3 h1; rwa [show p' - q - (p' - s) = s - q by ring] at this
      · have := dvd_sub h4 h2; rwa [show q' - p - (q' - t) = t - p by ring] at this
    · right; constructor
      · have := dvd_sub h4 h2; rwa [show q' - q - (q' - s) = s - q by ring] at this
      · have := dvd_sub h3 h1; rwa [show p' - p - (p' - t) = t - p by ring] at this
    · left; constructor
      · have := dvd_sub h4 h2; rwa [show q' - p - (q' - s) = s - p by ring] at this
      · have := dvd_sub h3 h1; rwa [show p' - q - (p' - t) = t - q by ring] at this
  clear h hh
  unfold SameChord at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h' with h' | h'
    · have := small _ (s - p) h1 rfl (by omega) (by omega)
      have := small _ (t - q) h2 rfl (by omega) (by omega)
      omega
    · have := two _ h1 (by omega)
      have := two _ h2 (by omega)
      omega
  · rcases h' with h' | h'
    · have := small _ (s - q) h1 rfl (by omega) (by omega)
      have := two _ h2 (by omega)
      omega
    · have := small _ (s - q) h1 rfl (by omega) (by omega)
      have := two _ h2 (by omega) (by omega)
      omega

/-- the two projected vertices of the lift `k` of the diagonal `e`:
`(u - 1)/2` and `v/2` for `a = 0`; `(x - 3/2)/2` and `(y - 1/2)/2` for `a = 1` -/
def prA (t : TT) (a : ℤ) (e : Cell t) (k : ℤ) : ℤ := (t.beg a e + k * t.circ - a - 2) / 4
def prB (t : TT) (a : ℤ) (e : Cell t) (k : ℤ) : ℤ := (t.fend a e + k * t.circ - a) / 4

theorem chords {M A B A' B' : ℤ}
    (h : (A ≤ A' ∧ A' < B' ∧ B' ≤ B ∧ (A < A' ∨ B' < B)) ∨
      (B ≤ A' ∧ A' < B' ∧ B' ≤ A + M ∧ (B < A' ∨ B' < A + M)) ∨
      (A ≤ B' - M ∧ B' - M < A' ∧ A' ≤ B ∧ (A < B' - M ∨ A' < B)) ∨
      (B ≤ B' ∧ B' < A' + M ∧ A' + M ≤ A + M ∧ (B < B' ∨ A' + M < A + M)) ∨
      (B ≤ A' + M ∧ A' + M < B' + M ∧ B' + M ≤ A + M ∧ (B < A' + M ∨ B' + M < A + M)) ∨
      (A ≤ B' ∧ B' < A' + M ∧ A' + M ≤ B ∧ (A < B' ∨ A' + M < B))) :
    ∃ s u, SameChord M s u A' B' ∧
      ((A ≤ s ∧ s < u ∧ u ≤ B ∧ (A < s ∨ u < B)) ∨
       (B ≤ s ∧ s < u ∧ u ≤ A + M ∧ (B < s ∨ u < A + M))) := by
  have z : ∀ x : ℤ, M ∣ x - x := fun x => by simp
  have m : ∀ x : ℤ, M ∣ x - (x - M) := fun x => ⟨1, by ring⟩
  have m' : ∀ x : ℤ, M ∣ x - (x + M) := fun x => ⟨-1, by ring⟩
  rcases h with h | h | h | h | h | h
  · exact ⟨A', B', .inl ⟨z _, z _⟩, .inl h⟩
  · exact ⟨A', B', .inl ⟨z _, z _⟩, .inr h⟩
  · exact ⟨B' - M, A', .inr ⟨z _, m _⟩, .inl h⟩
  · exact ⟨B', A' + M, .inr ⟨m' _, z _⟩, .inr h⟩
  · exact ⟨A' + M, B' + M, .inl ⟨m' _, m' _⟩, .inr h⟩
  · exact ⟨B', A' + M, .inr ⟨m' _, z _⟩, .inl h⟩

theorem intv (t : TT) (a : ℤ) (e : Cell t) (he : ¬ IsRoot t e) : ∃ P Q : ℤ, 0 ≤ P ∧ Q ≤ t.sz ∧
    ((Pos t a e ∧ t.vx a e 0 = a + 4 * P + 2 ∧ t.vx a e 3 = a + 4 * Q ∧ P + 2 ≤ Q) ∨
     (¬ Pos t a e ∧ t.vx a e 0 = a + 4 * P ∧ t.vx a e 3 = a + 4 * Q + 2 ∧ P + 1 ≤ Q ∧
        (0 < P ∨ Q < t.sz))) := by
  have r := rng t a e
  rw [root_iff t a] at he
  simp only [Rng] at r
  unfold fin at r he
  by_cases o : Pos t a e
  · refine ⟨(t.vx a e 0 - a - 2) / 4, (t.vx a e 3 - a) / 4, ?_⟩
    have o' := o
    unfold Pos at o'
    refine ⟨by omega, by omega, .inl ⟨o, by omega, by omega, by omega⟩⟩
  · refine ⟨(t.vx a e 0 - a) / 4, (t.vx a e 3 - a - 2) / 4, ?_⟩
    have o' := o
    unfold Pos at o'
    refine ⟨by omega, by omega, .inr ⟨o, by omega, by omega, by omega, by omega⟩⟩

theorem ends4 (t : TT) (a : ℤ) (e : Cell t) (he : ¬ IsRoot t e) (k : ℤ) : ∃ A B : ℤ,
    prA t a e k = A + k * (t.sz + 1) ∧ prB t a e k = B + k * (t.sz + 1) ∧
    t.beg a e = a + 4 * A + 2 ∧ t.fend a e = a + 4 * B ∧
    ∃ P Q : ℤ, 0 ≤ P ∧ Q ≤ t.sz ∧
    ((t.vx a e 0 = a + 4 * P + 2 ∧ t.vx a e 3 = a + 4 * Q ∧ P + 2 ≤ Q ∧ A = P ∧ B = Q) ∨
     (t.vx a e 0 = a + 4 * P ∧ t.vx a e 3 = a + 4 * Q + 2 ∧ P + 1 ≤ Q ∧
        (0 < P ∨ Q < t.sz) ∧ A = Q ∧ B = P + t.sz + 1)) := by
  obtain ⟨P, Q, h1, h2, h⟩ := intv t a e he
  have ec : t.circ = 4 * t.sz + 4 := rfl
  have hz : k * t.circ = 4 * (k * (t.sz + 1)) := by rw [ec]; ring
  rcases h with ⟨o, h3, h4, h5⟩ | ⟨o, h3, h4, h5, h6⟩
  · refine ⟨P, Q, ?_, ?_, ?_, ?_, P, Q, h1, h2, .inl ⟨h3, h4, h5, rfl, rfl⟩⟩
    · unfold prA beg; rw [hz, ite_eq_left o, h3]; omega
    · unfold prB fend; rw [hz, ite_eq_left o, h4]; omega
    · unfold beg; rw [ite_eq_left o, h3]
    · unfold fend; rw [ite_eq_left o, h4]
  · refine ⟨Q, P + t.sz + 1, ?_, ?_, ?_, ?_, P, Q, h1, h2, .inr ⟨h3, h4, h5, h6, rfl, rfl⟩⟩
    · unfold prA beg; rw [hz, ite_eq_right o, h4]; omega
    · unfold prB fend; rw [hz, ite_eq_right o, h3, ec]; omega
    · unfold beg; rw [ite_eq_right o, h4]
    · unfold fend; rw [ite_eq_right o, h3, ec]; ring

theorem proj_two (t : TT) (a : ℤ) (e e' : Cell t) (he : ¬ IsRoot t e) (he' : ¬ IsRoot t e')
    (hne : e ≠ e') (k k' : ℤ)
    (h1 : (t.beg a e' + k' * t.circ + (t.fend a e' + k' * t.circ))
        - (t.beg a e + k * t.circ + (t.fend a e + k * t.circ)) ≤ t.circ)
    (h2 : (t.beg a e + k * t.circ + (t.fend a e + k * t.circ))
        - (t.beg a e' + k' * t.circ + (t.fend a e' + k' * t.circ)) ≤ t.circ) :
    NonCrossing (t.sz + 2) (prA t a e k) (prB t a e k) (prA t a e' k') (prB t a e' k') ∧
    ¬ SameChord (t.sz + 2) (prA t a e k) (prB t a e k) (prA t a e' k') (prB t a e' k') := by
  have n := non t a e e' hne
  have i := inc t a e; have i' := inc t a e'
  have ec : t.circ = 4 * t.sz + 4 := rfl
  unfold Non Ins at n; unfold Inc at i i'
  have rel : (t.vx a e 3 ≤ t.vx a e' 0) ∨ (t.vx a e' 3 ≤ t.vx a e 0) ∨
      (t.vx a e 0 ≤ t.vx a e' 0 ∧ t.vx a e' 3 ≤ t.vx a e 3 ∧
        (t.vx a e 0 < t.vx a e' 0 ∨ t.vx a e' 3 < t.vx a e 3)) ∨
      (t.vx a e' 0 ≤ t.vx a e 0 ∧ t.vx a e 3 ≤ t.vx a e' 3 ∧
        (t.vx a e' 0 < t.vx a e 0 ∨ t.vx a e 3 < t.vx a e' 3)) := by omega
  obtain ⟨w, hw⟩ : ∃ w, k' = k + w := ⟨k' - k, by ring⟩
  subst hw
  obtain ⟨A, B, a1, a2, a3, a4, P, Q, p1, p2, hp⟩ := ends4 t a e he k
  obtain ⟨A', B', b1, b2, b3, b4, P', Q', q1, q2, hq⟩ := ends4 t a e' he' (k + w)
  rw [a1, a2, b1, b2]
  rw [a3, a4, b3, b4] at h1 h2
  have hz : k * t.circ = 4 * (k * (t.sz + 1)) := by rw [ec]; ring
  have hz' : (k + w) * t.circ = 4 * (k * (t.sz + 1)) + 4 * (w * (t.sz + 1)) := by rw [ec]; ring
  have hz2 : (k + w) * ((t.sz : ℤ) + 1) = k * (t.sz + 1) + w * (t.sz + 1) := by ring
  rw [hz, hz', ec] at h1 h2
  rw [hz2]
  clear a1 a2 a3 a4 b1 b2 b3 b4 hz hz' hz2 n i i' ec
  generalize k * ((t.sz : ℤ) + 1) = y at *
  generalize t.vx a e 0 = p at *
  generalize t.vx a e 3 = q at *
  generalize t.vx a e' 0 = p' at *
  generalize t.vx a e' 3 = q' at *
  have hN : (0 : ℤ) ≤ t.sz := by positivity
  generalize (t.sz : ℤ) = N at *
  have hw2 : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by
    have r1 : 0 ≤ A + B ∧ A + B ≤ 3 * N + 1 := by omega
    have r2 : 0 ≤ A' + B' ∧ A' + B' ≤ 3 * N + 1 := by omega
    have e1 : w * (N + 1) < 3 * (N + 1) := by omega
    have e2 : (-3) * (N + 1) < w * (N + 1) := by omega
    have e1 := lt_of_mul_lt_mul_right e1 (by omega)
    have e2 := lt_of_mul_lt_mul_right e2 (by omega)
    omega
  have hAB : A + y < B + y ∧ B + y < A + y + (N + 2) := by omega
  have both : ∃ s u, SameChord (N + 2) s u (A' + (y + w * (N + 1))) (B' + (y + w * (N + 1))) ∧
      ((A + y ≤ s ∧ s < u ∧ u ≤ B + y ∧ (A + y < s ∨ u < B + y)) ∨
       (B + y ≤ s ∧ s < u ∧ u ≤ A + y + (N + 2) ∧ (B + y < s ∨ u < A + y + (N + 2)))) := by
    apply chords
    rcases hp with ⟨rfl, rfl, c1, rfl, rfl⟩ | ⟨rfl, rfl, c1, c2, rfl, rfl⟩ <;>
      rcases hq with ⟨rfl, rfl, d1, rfl, rfl⟩ | ⟨rfl, rfl, d1, d2, rfl, rfl⟩ <;>
      rcases hw2 with rfl | rfl | rfl | rfl | rfl <;>
      rcases rel with rel | rel | rel | rel <;> omega
  obtain ⟨s, u, hs, hr⟩ := both
  refine ⟨⟨s, u, hs, ?_⟩, not_same hAB.1 hAB.2 hs hr⟩
  rcases hr with hr | hr
  · exact .inl ⟨hr.1, hr.2.1, hr.2.2.1⟩
  · exact .inr ⟨hr.1, hr.2.1, hr.2.2.1⟩

end TT
end FUSSB

/-! ### part Main -/

namespace FUSSB
open Finset

/-! ## Zero patterns of a matrix -/
section Pattern
variable {ι κ : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- the columns that meet the rows `R` -/
noncomputable def cols (M : Matrix ι κ ℤ) (R : Finset ι) : Finset κ := by
  classical exact univ.filter fun f => ∃ e ∈ R, M e f ≠ 0

omit [DecidableEq ι] [DecidableEq κ] in
theorem mem_cols {M : Matrix ι κ ℤ} {R : Finset ι} {f : κ} :
    f ∈ cols M R ↔ ∃ e ∈ R, M e f ≠ 0 := by
  classical simp [cols]

/-- `R` meets exactly `|R|` columns -/
def TightM (M : Matrix ι κ ℤ) (R : Finset ι) : Prop := (cols M R).card = R.card

/-- An irreducible diagonal block of the block-triangular form: rows `R₂ \ R₁`, columns
`cols R₂ \ cols R₁`, for consecutive tight sets `R₁ ⊂ R₂`. Its size is `|R₂| - |R₁|`. -/
def BlockM (M : Matrix ι κ ℤ) (R₁ R₂ : Finset ι) : Prop :=
  TightM M R₁ ∧ TightM M R₂ ∧ R₁ ⊂ R₂ ∧ ∀ R, R₁ ⊆ R → R ⊆ R₂ → TightM M R → R = R₁ ∨ R = R₂

/-- fully indecomposable: no zero block with rows `R` and all columns outside `D`, `0 < |R| = |D| < n` -/
def FullyIndM [Fintype ι] (M : Matrix ι κ ℤ) : Prop :=
  ¬ ∃ (R : Finset ι) (D : Finset κ), 1 ≤ R.card ∧ R.card = D.card ∧
    R.card < Fintype.card ι ∧ ∀ e ∈ R, ∀ f, f ∉ D → M e f = 0

end Pattern

/-- An adapted pair with `N` cells: `Q` has the vertices `0, ..., 2N+1`, `T` the vertices
`1/2, ..., 2N + 3/2`; all coordinates are doubled, so `Q` starts at 0 and `T` at 1. -/
structure Pair (N : ℕ) where
  Q : TT
  T : TT
  hN : 0 < N
  hQ : Q.sz = N
  hT : T.sz = N
  ad : TT.Adapted Q 0 T 1

namespace Pair
open TT
variable {N : ℕ} (p : Pair N)

theorem pQ : 0 < p.Q.sz := by rw [p.hQ]; exact p.hN
theorem pT : 0 < p.T.sz := by rw [p.hT]; exact p.hN
theorem ab : (1 : ℤ) = 0 + 1 ∨ (0 : ℤ) = 1 + 1 := .inl (by norm_num)
theorem ba : (0 : ℤ) = 1 + 1 ∨ (1 : ℤ) = 0 + 1 := .inr (by norm_num)
theorem hs : p.Q.sz = p.T.sz := by rw [p.hQ, p.hT]

/-- the diagonals of `Q` and of `T`: one for each cell except the first one -/
abbrev DQ : Type := {e : Cell p.Q // e ≠ rootOf p.Q p.pQ}
abbrev DT : Type := {f : Cell p.T // f ≠ rootOf p.T p.pT}

theorem nQ (e : p.DQ) : ¬ IsRoot p.Q e := fun h => e.2 ((isRoot_iff p.Q p.pQ _).1 h)
theorem nT (f : p.DT) : ¬ IsRoot p.T f := fun h => f.2 ((isRoot_iff p.T p.pT _).1 h)

/-- the matrix `G(Q, T)` of the question -/
noncomputable def G : Matrix p.DQ p.DT ℤ := fun e f => Gef p.Q 0 p.T 1 e f

/-- the matrix of the pair with the two dissections in exchanged roles -/
noncomputable def G' : Matrix p.DT p.DQ ℤ := fun f e => Gef p.T 1 p.Q 0 f e

theorem B1_1 (d : Cell p.T) : ∃! c : Cell p.Q, Interl (p.Q.vx 0 c) (p.T.vx 1 d) := by
  obtain ⟨φ, h⟩ := exists_phi p.ad p.hs ab
  exact ⟨φ d, (h d _).2 rfl, fun c hc => (h d c).1 hc⟩

noncomputable def φ : Cell p.T ≃ Cell p.Q := (exists_phi p.ad p.hs ab).choose

theorem φ_iff (d : Cell p.T) (c : Cell p.Q) : Interl (p.Q.vx 0 c) (p.T.vx 1 d) ↔ c = p.φ d :=
  (exists_phi p.ad p.hs ab).choose_spec d c

theorem φ_int (d : Cell p.T) : Interl (p.Q.vx 0 (p.φ d)) (p.T.vx 1 d) := (p.φ_iff d _).2 rfl

/-- the point `v` lies on the closed arc from `x` to `y` -/
def OnClosed (L x y v : ℤ) : Prop := (x ≤ v ∧ v ≤ y) ∨ (x ≤ v + L ∧ v + L ≤ y)

theorem B1_2 (f : p.DT) (d : Cell p.T) : InB p.T 1 f (p.Q.vx 0 (p.φ d)) ↔
    ∀ r, OnClosed p.T.circ (p.T.beg 1 f) (p.T.fend 1 f) (p.T.vx 1 d r) := by
  rw [inB_iff p.hs ab (p.φ_int d)]
  have i := inc p.T 1 d; have i' := inc p.T 1 f
  have r := rng p.T 1 d; have r' := rng p.T 1 f
  have ps := par_side p.T 1 f (p.nT f)
  have rp := rng p.T 1 (p.T.par f)
  simp only [Rng, fin] at r r' rp
  unfold Side at ps
  have ec : p.T.circ = 4 * p.T.sz + 4 := rfl
  have n : d = f.1 ∨ Non (p.T.vx 1 d) (p.T.vx 1 f) := by
    by_cases h : d = f.1
    · exact .inl h
    · exact .inr (non p.T 1 d f h)
  have all : ∀ P : ℤ → Prop, (∀ r, P (p.T.vx 1 d r)) ↔
      P (p.T.vx 1 d 0) ∧ P (p.T.vx 1 d 1) ∧ P (p.T.vx 1 d 2) ∧ P (p.T.vx 1 d 3) := by
    intro P
    exact ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun h r => by
      fin_cases r
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2⟩
  rw [all]
  unfold OnClosed beg fend Below
  by_cases o : Pos p.T 1 f <;> simp only [o, ite_true, ite_false, true_iff, false_iff]
  · omega
  · rcases n with n | n
    · rw [n]; omega
    · unfold Non Ins at n; omega

/-- the pair with exchanged roles is adapted (one rigid turn of both
dissections by half a step puts it into the standard position) -/
theorem B1_2' : Adapted p.T 1 p.Q 0 := p.ad.symm p.hs ab

/-- the rooted trees behind `Q` and `T` -/
noncomputable abbrev PQ : RT (Cell p.Q) := p.Q.rt p.pQ 0
noncomputable abbrev PT : RT (Cell p.T) := p.T.rt p.pT 1
noncomputable abbrev PT' : RT (Cell p.Q) := p.PT.map p.φ
noncomputable abbrev σ : p.DT ≃ p.PT'.Edge := p.PT.eqv p.φ

theorem G_eq (e : p.DQ) (f : p.DT) :
    p.G e f = sg p.Q 0 e * sg p.T 1 f * RT.G p.PQ p.PT' e (p.σ f) :=
  Gef_eq p.hs ab p.pQ p.pT p.φ p.φ_int e f

theorem G'_eq (f : p.DT) (e : p.DQ) :
    p.G' f e = sg p.Q 0 e * sg p.T 1 f * RT.G p.PT' p.PQ (p.σ f) e := by
  have h := Gef_eq p.hs.symm ba p.pT p.pQ p.φ.symm
    (fun c => by have := p.φ_int (p.φ.symm c); rw [Equiv.apply_symm_apply] at this; exact this.symm) f e
  have q : RT.G p.PT (p.PQ.map p.φ.symm) f (p.PQ.eqv p.φ.symm e) = RT.G p.PT' p.PQ (p.σ f) e := by
    unfold RT.G
    have h1 := p.PQ.map_ind p.φ.symm e (p.φ f)
    have h2 := p.PQ.map_ind p.φ.symm e (p.φ (p.PT.par f))
    rw [Equiv.symm_apply_apply] at h1 h2
    have e1 : ((p.σ f : p.PT'.Edge) : Cell p.Q) = p.φ f := rfl
    have e2 : p.PT'.par (p.φ f) = p.φ (p.PT.par f) := by
      change p.φ (p.PT.par (p.φ.symm (p.φ f))) = _; rw [Equiv.symm_apply_apply]
    have e3 : ((p.PQ.eqv p.φ.symm e : (p.PQ.map p.φ.symm).Edge) : Cell p.T) = p.φ.symm e := rfl
    rw [e1, e2, e3, h1, h2]
  change Gef p.T 1 p.Q 0 f e = _
  refine h.trans ?_
  rw [q, mul_comm (sg p.T 1 f)]

/-- the inverse of `G(Q, T)` is the matrix of the pair with exchanged roles -/
theorem B1_3_inv : p.G * p.G' = 1 := by
  ext e e'
  rw [Matrix.mul_apply]
  have h1 : ∀ f, p.G e f * p.G' f e' =
      sg p.Q 0 e * sg p.Q 0 e' * (RT.G p.PQ p.PT' e (p.σ f) * RT.G p.PT' p.PQ (p.σ f) e') := by
    intro f
    rw [G_eq, G'_eq]
    linear_combination (sg p.Q 0 e * sg p.Q 0 e' * (RT.G p.PQ p.PT' e (p.σ f)
      * RT.G p.PT' p.PQ (p.σ f) e')) * sg_sq p.T 1 f
  have h2 : ∑ f, RT.G p.PQ p.PT' e f * RT.G p.PT' p.PQ f e' = if e = e' then 1 else 0 :=
    RT.G_mul_apply p.PQ p.PT' e e'
  have h3 := (Equiv.sum_comp p.σ (fun f => RT.G p.PQ p.PT' e f * RT.G p.PT' p.PQ f e')).trans h2
  rw [sum_congr rfl fun f _ => h1 f, ← mul_sum]
  refine (congrArg _ h3).trans ?_
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; rw [mul_one, sg_sq]
  · rw [mul_zero]

/-- `det G = 1` or `-1`, for every matching of the rows with the columns -/
theorem B1_3_det (τ : p.DQ ≃ p.DT) :
    (p.G.submatrix id τ).det = 1 ∨ (p.G.submatrix id τ).det = -1 := by
  have h : p.G.submatrix id τ * p.G'.submatrix τ id = 1 := by
    rw [Matrix.submatrix_mul_equiv, B1_3_inv]; simp
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ this)

theorem card_DQ : Fintype.card p.DQ = N - 1 := by
  rw [Fintype.card_subtype_compl]; simp [card_cell, p.hQ]

theorem card_DT : Fintype.card p.DT = N - 1 := by
  rw [Fintype.card_subtype_compl]; simp [card_cell, p.hT]

/-- the tree of `Q` on the letters -/
def treeQ : SimpleGraph (Cell p.Q) := p.Q.dual 0

/-- the tree of `T` on the letters: the cell `d` of `T` belongs to the letter `φ d` -/
noncomputable def treeT : SimpleGraph (Cell p.Q) := (p.T.dual 1).comap p.φ.symm

theorem treeQ_eq : p.treeQ = p.PQ.graph := dual_eq p.Q p.pQ 0

theorem treeT_eq : p.treeT = p.PT'.graph := by
  rw [treeT, dual_eq p.T p.pT 1, RT.map_graph]

theorem treeQ_isTree : p.treeQ.IsTree := by rw [treeQ_eq]; exact p.PQ.isTree
theorem treeT_isTree : p.treeT.IsTree := by rw [treeT_eq]; exact p.PT'.isTree

/-- the letters at the two ends of a diagonal of `Q` and of `T` -/
noncomputable def iQ (e : p.DQ) : Cell p.Q := p.Q.iC 0 e
noncomputable def jQ (e : p.DQ) : Cell p.Q := p.Q.jC 0 e
noncomputable def iT (f : p.DT) : Cell p.Q := p.φ (p.T.iC 1 f)
noncomputable def jT (f : p.DT) : Cell p.Q := p.φ (p.T.jC 1 f)

theorem par' (f : p.DT) : p.PT'.par (p.σ f) = p.φ (p.T.par f) := by
  change p.φ (p.T.par (p.φ.symm (p.φ f))) = _; rw [Equiv.symm_apply_apply]

theorem B2_1 (e : p.DQ) (f : p.DT) (w : p.treeT.Walk (p.jQ e) (p.iQ e)) (hw : w.IsPath) :
    (p.G e f = 1 ↔ ∃ d ∈ w.darts, d.fst = p.jT f ∧ d.snd = p.iT f) ∧
    (p.G e f = -1 ↔ ∃ d ∈ w.darts, d.fst = p.iT f ∧ d.snd = p.jT f) ∧
    (p.G e f = 0 ↔ s(p.iT f, p.jT f) ∉ w.edges) := by
  have gen : ∀ (H : SimpleGraph (Cell p.Q)), H = p.PT'.graph → ∀ (w : H.Walk (p.jQ e) (p.iQ e)),
      w.IsPath → (p.G e f = 1 ↔ ∃ d ∈ w.darts, d.fst = p.jT f ∧ d.snd = p.iT f) ∧
      (p.G e f = -1 ↔ ∃ d ∈ w.darts, d.fst = p.iT f ∧ d.snd = p.jT f) ∧
      (p.G e f = 0 ↔ s(p.iT f, p.jT f) ∉ w.edges) := by
    intro H hH w hw
    subst hH
    obtain ⟨h1, h2, h3⟩ := p.PT'.path_val (p.σ f) w hw
    rw [par'] at h1 h2
    have e1 : ((p.σ f : p.PT'.Edge) : Cell p.Q) = p.φ f := rfl
    have e2 : p.PT'.ed (p.σ f) = s(p.φ f, p.φ (p.T.par f)) := by unfold RT.ed; rw [par', e1]
    rw [e2] at h3
    rw [e1] at h1 h2
    have hG : p.G e f = sg p.T 1 f *
        (p.PT'.ind (p.φ f) (p.iQ e) - p.PT'.ind (p.φ f) (p.jQ e)) := by
      rw [G_eq]
      have hp : p.PQ.par e = p.Q.par e := rfl
      unfold RT.G iQ jQ iC jC sg
      rw [hp, e1]
      by_cases o : Pos p.Q 0 e <;> simp only [o, ite_true, ite_false] <;> ring
    rw [e1] at h3
    generalize p.PT'.ind (p.φ f) (p.iQ e) - p.PT'.ind (p.φ f) (p.jQ e) = z at *
    rw [hG]
    by_cases o : Pos p.T 1 f
    · have : sg p.T 1 f = 1 := by simp [sg, o]
      have a1 : p.iT f = p.φ f := by simp [iT, iC, o]
      have a2 : p.jT f = p.φ (p.T.par f) := by simp [jT, jC, o]
      rw [this, a1, a2, one_mul]; exact ⟨h1, h2, h3⟩
    · have : sg p.T 1 f = -1 := by simp [sg, o]
      have a1 : p.iT f = p.φ (p.T.par f) := by simp [iT, iC, o]
      have a2 : p.jT f = p.φ f := by simp [jT, jC, o]
      rw [this, a1, a2, Sym2.eq_swap]
      refine ⟨?_, ?_, ?_⟩
      · rw [← h2]; constructor <;> intro h <;> linarith
      · rw [← h1]; constructor <;> intro h <;> linarith
      · rw [← h3]; constructor <;> intro h <;> linarith
  exact gen _ p.treeT_eq w hw

theorem G_ne (e : p.DQ) (f : p.DT) : p.G e f ≠ 0 ↔ RT.G p.PQ p.PT' e (p.σ f) ≠ 0 := by
  rw [G_eq]
  have h1 : sg p.Q 0 e ≠ 0 := by unfold sg; split_ifs <;> norm_num
  have h2 : sg p.T 1 f ≠ 0 := by unfold sg; split_ifs <;> norm_num
  simp [h1, h2]

theorem cols_eq (R : Finset p.DQ) : (cols p.G R).map p.σ.toEmbedding = RT.C p.PQ p.PT' R := by
  ext f
  rw [mem_map_equiv, mem_cols]
  refine Iff.trans ?_ (RT.mem_C p.PQ p.PT' R f).symm
  constructor
  · rintro ⟨e, he, h⟩; refine ⟨e, he, ?_⟩; rw [G_ne, Equiv.apply_symm_apply] at h; exact h
  · rintro ⟨e, he, h⟩; exact ⟨e, he, (p.G_ne e (p.σ.symm f)).2 (by rw [Equiv.apply_symm_apply]; exact h)⟩

theorem cols_card (R : Finset p.DQ) : (cols p.G R).card = (RT.C p.PQ p.PT' R).card := by
  rw [← cols_eq, card_map]

/-- the forest on the letters with the edges of `Q` in `R` -/
noncomputable def forest (R : Finset p.DQ) : SimpleGraph (Cell p.Q) :=
  SimpleGraph.fromEdgeSet ((fun e => s(p.iQ e, p.jQ e)) '' R)

theorem forest_eq (R : Finset p.DQ) : p.forest R = p.PQ.F R := by
  unfold forest RT.F
  congr 1
  apply Set.image_congr
  intro e _
  have hp : p.PQ.par e = p.Q.par e := rfl
  unfold RT.ed iQ jQ iC jC
  rw [hp]
  by_cases o : Pos p.Q 0 e <;> simp only [o, ite_true, ite_false]
  exact Sym2.eq_swap

/-- the letters `S` form a connected subset of the graph `H` -/
abbrev Connected (H : SimpleGraph (Cell p.Q)) (S : Set (Cell p.Q)) : Prop := (H.induce S).Connected

theorem B2_2 (R : Finset p.DQ) :
    R.card ≤ (cols p.G R).card ∧
    ((cols p.G R).card = R.card ↔
      ∀ K : (p.forest R).ConnectedComponent, p.Connected p.treeT K.supp) ∧
    ((cols p.G R).card = R.card → ∀ f, f ∈ cols p.G R ↔
      ∃ K : (p.forest R).ConnectedComponent, p.iT f ∈ K.supp ∧ p.jT f ∈ K.supp) := by
  rw [cols_card, forest_eq, treeT_eq]
  refine ⟨RT.card_le_C p.PQ p.PT' R, RT.tight_iff p.PQ p.PT' R, fun h f => ?_⟩
  have h1 := RT.tight_C p.PQ p.PT' R h (p.σ f)
  rw [← cols_eq, mem_map_equiv, Equiv.symm_apply_apply, par'] at h1
  rw [h1]
  have e1 : ((p.σ f : p.PT'.Edge) : Cell p.Q) = p.φ f := rfl
  rw [e1]
  unfold iT jT iC jC
  by_cases o : Pos p.T 1 f <;> simp only [o, ite_true, ite_false]
  simp only [and_comm]

theorem B2_3 : FullyIndM p.G ↔ ¬ ∃ S : Finset (Cell p.Q), 2 ≤ S.card ∧ S.card ≤ N - 1 ∧
    p.Connected p.treeQ S ∧ p.Connected p.treeT S := by
  have h := RT.fullyInd_iff p.PQ p.PT'
  have hN := p.hN
  rw [card_cell, p.hQ] at h
  rw [treeQ_eq, treeT_eq]
  have h2 : FullyIndM p.G ↔ RT.FullyInd p.PQ p.PT' := by
    unfold FullyIndM RT.FullyInd
    rw [card_DQ, card_cell, p.hQ, not_iff_not]
    constructor
    · rintro ⟨R, D, a1, a2, a3, a4⟩
      have a3' : R.card + 2 ≤ N := by omega
      refine ⟨R, D.map p.σ.toEmbedding, a1, by rw [card_map]; exact a2, a3', fun e he f hf => ?_⟩
      by_contra h0
      rw [mem_map_equiv] at hf
      exact (p.G_ne e (p.σ.symm f)).2 (by rw [Equiv.apply_symm_apply]; exact h0) (a4 e he _ hf)
    · rintro ⟨R, D, a1, a2, a3, a4⟩
      have a3' : R.card < N - 1 := by
        have a5 : R.card + 2 ≤ N := a3
        exact Nat.lt_sub_of_add_lt a5
      refine ⟨R, D.map p.σ.symm.toEmbedding, a1, by rw [card_map]; exact a2, a3', fun e he f hf => ?_⟩
      by_contra h0
      rw [mem_map_equiv, Equiv.symm_symm] at hf
      exact (p.G_ne e f).1 h0 (a4 e he _ hf)
  rw [h2, h, not_iff_not]
  constructor
  · rintro ⟨S, a1, a2, a3, a4⟩; exact ⟨S, a1, by omega, a3, a4⟩
  · rintro ⟨S, a1, a2, a3, a4⟩; exact ⟨S, a1, by omega, a3, a4⟩

/-- no irreducible block has size 2 -/
theorem B2_4 (R₁ R₂ : Finset p.DQ) (h : BlockM p.G R₁ R₂) : R₂.card - R₁.card ≠ 2 := by
  have t : ∀ R, TightM p.G R ↔ RT.Tight p.PQ p.PT' R := fun R => by
    unfold TightM RT.Tight; rw [cols_card]; exact Iff.rfl
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := RT.no_two_block p.PQ p.PT' R₁ R₂ ⟨(t _).1 h1, (t _).1 h2, h3, fun R a b c => h4 R a b ((t _).2 c)⟩
  intro h5
  have h6 : R₂.card = R₁.card + 2 := by omega
  exact this h6

/-- a nonzero entry has exactly one crossing lift, in the
orientation `u < x < v < y < u + L`; the orientation `u < y < v < x + L < u + L` does not occur; and
`E_ef = x + y - u - v` is one of `1, 3, ..., 2N + 1`. -/
theorem B3_1 (e : p.DQ) (f : p.DT) (h : p.G e f ≠ 0) :
    ∃ k, Lift p.Q 0 p.T 1 e f k ∧ (∀ k', Lift p.Q 0 p.T 1 e f k' → k' = k) ∧
      (∀ k' : ℤ, ¬ (p.Q.beg 0 e < p.T.fend 1 f + k' * p.Q.circ ∧
        p.T.fend 1 f + k' * p.Q.circ < p.Q.fend 0 e ∧
        p.Q.fend 0 e < p.T.beg 1 f + (k' + 1) * p.Q.circ ∧
        p.T.beg 1 f + (k' + 1) * p.Q.circ < p.Q.beg 0 e + p.Q.circ)) ∧
      ∃ m : ℕ, m ≤ N ∧ twoE p.Q 0 p.T 1 e f k = 2 * (2 * m + 1) := by
  obtain ⟨k, hk⟩ := exists_lift p.ad p.hs rfl e f (p.nQ e) (p.nT f) h
  have := E_odd rfl (p.nQ e) (p.nT f) hk
  rw [p.hQ] at this
  exact ⟨k, hk, fun k' h' => lift_unique h' hk, no_other hk, this⟩

/-- with `E = E_ef`,
`cos (s (E - N - 1)) > 0` for `0 ≤ s < π/(2N)`, and `sin (π E / L) > 0`, `L = 2N + 2`. -/
theorem B2_4' (e : p.DQ) (f : p.DT) {k : ℤ} (hk : Lift p.Q 0 p.T 1 e f k) :
    (∀ s : ℝ, 0 ≤ s → s < Real.pi / (2 * N) →
      0 < Real.cos (s * ((twoE p.Q 0 p.T 1 e f k : ℝ) / 2 - N - 1))) ∧
    0 < Real.sin (Real.pi * ((twoE p.Q 0 p.T 1 e f k : ℝ) / 2) / (2 * N + 2)) := by
  have h1 := cos_pos rfl (p.nQ e) (p.nT f) hk
  have h2 := sin_pos rfl (p.nQ e) (p.nT f) hk
  rw [p.hQ] at h1 h2
  exact ⟨h1, h2⟩

/-- the diagonals in `R`, with the lifts `k`, project to pairwise different and pairwise non-crossing
diagonals of the `(N + 2)`-gon -/
def Projects (t : TT) (a : ℤ) (M : ℤ) (R : Set (Cell t)) (k : Cell t → ℤ) : Prop :=
  (∀ e ∈ R, 2 ≤ prB t a e (k e) - prA t a e (k e) ∧ prB t a e (k e) - prA t a e (k e) ≤ M - 2) ∧
  ∀ e ∈ R, ∀ e' ∈ R, e ≠ e' →
    NonCrossing M (prA t a e (k e)) (prB t a e (k e)) (prA t a e' (k e')) (prB t a e' (k e')) ∧
    ¬ SameChord M (prA t a e (k e)) (prB t a e (k e)) (prA t a e' (k e')) (prB t a e' (k e'))

/-- the sum of the two ends of the lift `k` of a diagonal: `2 (u + v)` -/
def ends (t : TT) (a : ℤ) (e : Cell t) (k : ℤ) : ℤ :=
  (t.beg a e + k * t.circ) + (t.fend a e + k * t.circ)

theorem projects (t : TT) (a : ℤ) (R : Set (Cell t)) (hR : ∀ e ∈ R, ¬ IsRoot t e) (k : Cell t → ℤ)
    (hspan : ∀ e ∈ R, ∀ e' ∈ R, ends t a e (k e) - ends t a e' (k e') ≤ t.circ) :
    Projects t a (t.sz + 2) R k := by
  constructor
  · intro e he
    obtain ⟨a1, a2, a3, a4, -, -⟩ := ij_spec t a e (hR e he)
    have r := rng t a e; have rp := rng t a (t.par e); have ps := par_side t a e (hR e he)
    simp only [Rng, fin] at r rp; unfold Side at ps
    have ec : t.circ = 4 * t.sz + 4 := rfl
    have hz : k e * t.circ = 4 * (k e * (t.sz + 1)) := by rw [ec]; ring
    have b : t.beg a e + 6 ≤ t.fend a e ∧ t.fend a e + 6 ≤ t.beg a e + t.circ := by
      unfold beg fend Pos; split_ifs <;> omega
    unfold prA prB
    rw [hz]
    generalize k e * (t.sz + 1 : ℤ) = z
    omega
  · intro e he e' he' hne
    exact proj_two t a e e' (hR e he) (hR e' he') hne (k e) (k e') (hspan e' he' e he) (hspan e he e' he')

/-- `R`, `C`: rows and columns; `k`, `l`: the chosen lifts. The span conditions are
`|t_e - t_e'| ≤ N + 1` and `|t'_f - t'_f'| ≤ N + 1` (four times these numbers are compared with
`4 N + 4 = circ`, for `4 t_e = ends - 2`). The formula for `E` holds for all pairs of lifts. -/
theorem B3_2 (R : Finset p.DQ) (C : Finset p.DT) (k : Cell p.Q → ℤ) (l : Cell p.T → ℤ)
    (hk : ∀ e ∈ R, ∀ e' ∈ R, ends p.Q 0 e (k e) - ends p.Q 0 e' (k e') ≤ 4 * N + 4)
    (hl : ∀ f ∈ C, ∀ f' ∈ C, ends p.T 1 f (l f) - ends p.T 1 f' (l f') ≤ 4 * N + 4) :
    Projects p.Q 0 (N + 2) {c | ∃ e ∈ R, e.1 = c} k ∧
    Projects p.T 1 (N + 2) {c | ∃ f ∈ C, f.1 = c} l ∧
    ∀ (e : p.DQ) (f : p.DT), ends p.T 1 f (l f) - ends p.Q 0 e (k e) =
      2 * (2 * ((prA p.T 1 f (l f) + prB p.T 1 f (l f)) - (prA p.Q 0 e (k e) + prB p.Q 0 e (k e))) + 1) := by
  have cQ : p.Q.circ = 4 * N + 4 := by unfold circ; rw [p.hQ]
  have cT : p.T.circ = 4 * N + 4 := by unfold circ; rw [p.hT]
  refine ⟨?_, ?_, ?_⟩
  · have := projects p.Q 0 {c | ∃ e ∈ R, e.1 = c} (by rintro _ ⟨e, _, rfl⟩; exact p.nQ e) k (by
      rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩; rw [cQ]; exact hk e he e' he')
    rwa [p.hQ] at this
  · have := projects p.T 1 {c | ∃ f ∈ C, f.1 = c} (by rintro _ ⟨e, _, rfl⟩; exact p.nT e) l (by
      rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩; rw [cT]; exact hl e he e' he')
    rwa [p.hT] at this
  · intro e f
    obtain ⟨a1, a2, -, -, -, -⟩ := ij_spec p.Q 0 e (p.nQ e)
    obtain ⟨b1, b2, -, -, -, -⟩ := ij_spec p.T 1 f (p.nT f)
    unfold ends prA prB
    rw [cQ, cT, show k e * (4 * (N : ℤ) + 4) = 4 * (k e * (N + 1)) by ring,
      show l f * (4 * (N : ℤ) + 4) = 4 * (l f * (N + 1)) by ring]
    generalize k e * ((N : ℤ) + 1) = z
    generalize l f * ((N : ℤ) + 1) = z'
    omega

end Pair

namespace TT

/-- `N = 2`: `Q` has the diagonal `0-3`, `T` the diagonal `5/2 - 11/2` of the hexagon -/
def wQ : TT := node (node leaf leaf leaf) leaf leaf
def wT : TT := node leaf leaf (node leaf leaf leaf)

instance decRoot : (t : TT) → (c : Cell t) → Decidable (IsRoot t c)
  | leaf, c => nomatch c
  | node _ _ _, none => isTrue rfl
  | node _ _ _, some _ => isFalse (fun h => nomatch h)

/-- `(Q, T)` is adapted, but `(T - 1/2, Q + 1/2)` is not, and its matrix `G` is 0. (`T - 1/2` is the
tree of `T` started at 0; `Q + 1/2` is the tree of `Q` started at 1.) -/
theorem printed_false : wQ.sz = 2 ∧ wT.sz = 2 ∧ Adapted wQ 0 wT 1 ∧ ¬ Adapted wT 0 wQ 1 ∧
    ∀ e f, ¬ IsRoot wT e → ¬ IsRoot wQ f → Gef wT 0 wQ 1 e f = 0 := by
  have h : ∀ f, ¬ IsRoot wQ f → ∀ c, ¬ InB wQ 1 f (wT.vx 0 c) := by decide
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · unfold Adapted; decide
  · unfold Adapted; decide
  · intro e f _ hf
    unfold Gef
    rw [ite_eq_right (h f hf _), ite_eq_right (h f hf _), sub_zero]

end TT
end FUSSB

/-! ### part Intr -/

namespace FUSSB
open Finset
namespace TT

/-- quadrangles on the vertices `a, a+2, ..., b` that do not overlap -/
def Val (a b : ℤ) (C : Finset (Fin 4 → ℤ)) : Prop :=
  (∀ x ∈ C, Inc x ∧ (∀ r, (x r - a) % 2 = 0) ∧ a ≤ x 0 ∧ x 3 ≤ b) ∧
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Non x y

/-- A dissection of the polygon with the `2 N + 2` vertices `a, a + 2, ..., a + 4 N + 2` into `N`
quadrangles: `N` quadrangles on these vertices, no two of which overlap. -/
def IsDissection (N : ℕ) (a : ℤ) (C : Finset (Fin 4 → ℤ)) : Prop :=
  C.card = N ∧ Val a (a + 4 * N + 2) C

theorem vx_inj (t : TT) (a : ℤ) : Function.Injective (t.vx a) := by
  intro c d h
  by_contra hne
  have n := non t a c d hne
  have i := inc t a c
  rw [← h] at n
  unfold Non Ins at n; unfold Inc at i; omega

theorem val_sub {a b p q : ℤ} {C D : Finset (Fin 4 → ℤ)} (h : Val a b C) (hD : D ⊆ C)
    (hp : (p - a) % 2 = 0) (hi : ∀ x ∈ D, p ≤ x 0 ∧ x 3 ≤ q) : Val p q D := by
  refine ⟨fun x hx => ?_, fun x hx y hy => h.2 x (hD hx) y (hD hy)⟩
  obtain ⟨h1, h2, _, _⟩ := h.1 x (hD hx)
  refine ⟨h1, fun r => ?_, hi x hx⟩
  have := h2 r; omega

theorem count (n : ℕ) : ∀ (C : Finset (Fin 4 → ℤ)), C.card = n → ∀ a b : ℤ, a < b →
    (b - a) % 2 = 0 → Val a b C → 4 * (n : ℤ) + 2 ≤ b - a ∧
      (4 * (n : ℤ) + 2 = b - a → ∃ t : TT, t.sz = n ∧ C = univ.image (t.vx a)) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hC a b hab hpar hv
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp only [card_empty] at hC
      subst hC
      refine ⟨by push_cast; omega, fun _ => ⟨leaf, rfl, ?_⟩⟩
      symm; rw [image_eq_empty, univ_eq_empty_iff]
      exact ⟨fun c => nomatch c⟩
    obtain ⟨c, hc, hmax⟩ := C.exists_max_image (fun x => x 3 - x 0) hne
    obtain ⟨ic, pc, ac, bc⟩ := hv.1 c hc
    have p0 := pc 0; have p1 := pc 1; have p2 := pc 2; have p3 := pc 3
    have ic' := ic
    unfold Inc at ic'
    -- the class of the quadrangles in an interval
    let K : ℤ → ℤ → Finset (Fin 4 → ℤ) := fun p q => C.filter fun y => p ≤ y 0 ∧ y 3 ≤ q
    have hK : ∀ p q, p < q → (p - a) % 2 = 0 → (q - a) % 2 = 0 → ¬ (p ≤ c 0 ∧ c 3 ≤ q) →
        4 * ((K p q).card : ℤ) + 2 ≤ q - p ∧ (4 * ((K p q).card : ℤ) + 2 = q - p →
          ∃ t : TT, t.sz = (K p q).card ∧ K p q = univ.image (t.vx p)) := by
      intro p q hpq h1 h2 h3
      have lt : (K p q).card < n := by
        rw [← hC]
        apply card_lt_card
        refine ⟨filter_subset _ _, fun h => ?_⟩
        have := h hc
        rw [mem_filter] at this; exact h3 this.2
      refine ih _ lt _ rfl p q hpq (by omega) (val_sub hv (filter_subset _ _) h1 ?_)
      intro x hx; rw [mem_filter] at hx; exact hx.2
    have hE : ∀ p, K p p = ∅ := by
      intro p
      rw [filter_eq_empty_iff]
      intro y hy h
      have := (hv.1 y hy).1; unfold Inc at this; omega
    have cov : C ⊆ insert c (K a (c 0) ∪ (K (c 0) (c 1) ∪ (K (c 1) (c 2) ∪ (K (c 2) (c 3) ∪ K (c 3) b)))) := by
      intro y hy
      rw [mem_insert]
      by_cases h : y = c
      · exact .inl h
      right
      have n1 := hv.2 c hc y hy (Ne.symm h)
      have m := hmax y hy
      obtain ⟨iy, _, ay, bY⟩ := hv.1 y hy
      unfold Inc at iy; unfold Non Ins at n1
      simp only [mem_union, K, mem_filter, hy, true_and]
      omega
    have k1 := hK (c 0) (c 1) (by omega) p0 p1 (by omega)
    have k2 := hK (c 1) (c 2) (by omega) p1 p2 (by omega)
    have k3 := hK (c 2) (c 3) (by omega) p2 p3 (by omega)
    have kL : 4 * ((K a (c 0)).card : ℤ) ≤ c 0 - a ∧ (a < c 0 → 4 * ((K a (c 0)).card : ℤ) + 2 ≤ c 0 - a) := by
      by_cases h : a < c 0
      · have := (hK a (c 0) h (by simp) p0 (by omega)).1; omega
      · have e : c 0 = a := by omega
        rw [e, hE]; simp
    have kR : 4 * ((K (c 3) b).card : ℤ) ≤ b - c 3 ∧ (c 3 < b → 4 * ((K (c 3) b).card : ℤ) + 2 ≤ b - c 3) := by
      by_cases h : c 3 < b
      · have := (hK (c 3) b h p3 (by omega) (by omega)).1; omega
      · have e : c 3 = b := by omega
        rw [e, hE]; simp
    have hcard : n ≤ (K a (c 0)).card + ((K (c 0) (c 1)).card + ((K (c 1) (c 2)).card +
        ((K (c 2) (c 3)).card + (K (c 3) b).card))) + 1 := by
      rw [← hC]
      refine (card_le_card cov).trans ((card_insert_le _ _).trans ?_)
      gcongr
      refine (card_union_le _ _).trans ?_
      gcongr
      refine (card_union_le _ _).trans ?_
      gcongr
      refine (card_union_le _ _).trans ?_
      gcongr
      exact card_union_le _ _
    refine ⟨by omega, fun heq => ?_⟩
    have e0 : c 0 = a := by omega
    have e3 : c 3 = b := by omega
    have z1 : (K a (c 0)) = ∅ := by rw [e0, hE]
    have z2 : (K (c 3) b) = ∅ := by rw [e3, hE]
    rw [z1, z2] at hcard cov
    simp only [card_empty] at hcard
    obtain ⟨A, a1, a2⟩ := k1.2 (by omega)
    obtain ⟨B, b1, b2⟩ := k2.2 (by omega)
    obtain ⟨D, d1, d2⟩ := k3.2 (by omega)
    have f1 : A.fin a = c 1 := by unfold fin; omega
    have f2 : B.fin (c 1) = c 2 := by unfold fin; omega
    have f3 : D.fin (c 2) = c 3 := by unfold fin; omega
    refine ⟨node A B D, by unfold sz; omega, ?_⟩
    have hroot : (node A B D).vx a none = c := by
      change ![a, A.fin a, B.fin (A.fin a), D.fin (B.fin (A.fin a))] = c
      rw [f1, f2, f3]
      funext r; fin_cases r
      · exact e0.symm
      · rfl
      · rfl
      · rfl
    rw [e0] at a2
    ext y
    rw [mem_image]
    constructor
    · intro hy
      have := cov hy
      rw [mem_insert, mem_union, mem_union, mem_union, mem_union, e0, a2, b2, d2] at this
      simp only [notMem_empty, false_or, or_false, mem_image, mem_univ, true_and] at this ⊢
      rcases this with rfl | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨none, hroot⟩
      · exact ⟨some (Sum.inl x), hx⟩
      · refine ⟨some (Sum.inr (Sum.inl x)), ?_⟩
        change B.vx (A.fin a) x = y; rw [f1]; exact hx
      · refine ⟨some (Sum.inr (Sum.inr x)), ?_⟩
        change D.vx (B.fin (A.fin a)) x = y; rw [f1, f2]; exact hx
    · rintro ⟨x, _, rfl⟩
      match x with
      | none => rw [hroot]; exact hc
      | some (Sum.inl x) =>
        have : A.vx a x ∈ K a (c 1) := by rw [a2]; exact mem_image_of_mem _ (mem_univ _)
        exact (mem_filter.1 this).1
      | some (Sum.inr (Sum.inl x)) =>
        have : B.vx (c 1) x ∈ K (c 1) (c 2) := by rw [b2]; exact mem_image_of_mem _ (mem_univ _)
        change B.vx (A.fin a) x ∈ C; rw [f1]
        exact (mem_filter.1 this).1
      | some (Sum.inr (Sum.inr x)) =>
        have : D.vx (c 2) x ∈ K (c 2) (c 3) := by rw [d2]; exact mem_image_of_mem _ (mem_univ _)
        change D.vx (B.fin (A.fin a)) x ∈ C; rw [f1, f2]
        exact (mem_filter.1 this).1

/-- The trees describe exactly the dissections into quadrangles. -/
theorem dissection_iff (N : ℕ) (a : ℤ) (C : Finset (Fin 4 → ℤ)) :
    IsDissection N a C ↔ ∃ t : TT, t.sz = N ∧ C = univ.image (t.vx a) := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    exact (count N C h1 a (a + 4 * N + 2) (by omega) (by omega) h2).2 (by ring)
  · rintro ⟨t, h1, rfl⟩
    refine ⟨by rw [card_image_of_injective _ (t.vx_inj a), card_univ, card_cell, h1], ?_, ?_⟩
    · intro x hx
      obtain ⟨c, _, rfl⟩ := mem_image.1 hx
      have r := rng t a c
      simp only [Rng, fin, h1] at r
      exact ⟨inc t a c, par_mod t a c, r.1, r.2.1⟩
    · intro x hx y hy hxy
      obtain ⟨c, _, rfl⟩ := mem_image.1 hx
      obtain ⟨d, _, rfl⟩ := mem_image.1 hy
      exact non t a c d (fun h => hxy (by rw [h]))

end TT
end FUSSB

/-! ### part Last -/

namespace FUSSB
open Finset
namespace Pair
open TT
variable {N : ℕ} (p : Pair N)

/-- the entry of a block of size 1 is not zero -/
theorem B2_4_one (R₁ R₂ : Finset p.DQ) (h : BlockM p.G R₁ R₂) (h1 : R₂.card = R₁.card + 1)
    (e : p.DQ) (he : e ∈ R₂) (he' : e ∉ R₁) (f : p.DT) (hf : f ∈ cols p.G R₂) (hf' : f ∉ cols p.G R₁) :
    p.G e f ≠ 0 := by
  have hR : insert e R₁ = R₂ := by
    apply eq_of_subset_of_card_le (insert_subset he h.2.2.1.1)
    rw [card_insert_of_notMem he', h1]
  rw [← hR] at hf
  obtain ⟨x, hx, h0⟩ := mem_cols.1 hf
  rcases mem_insert.1 hx with rfl | hx
  · exact h0
  · exact absurd (mem_cols.2 ⟨x, hx, h0⟩) hf'

/-- for lifts with `u < x < v < y < u + L` the difference of the sums of the
ends is `2 E_ef`. -/
theorem B3_2' (e : p.DQ) (f : p.DT) (k l : ℤ)
    (h1 : p.Q.beg 0 e + k * p.Q.circ < p.T.beg 1 f + l * p.T.circ)
    (h2 : p.T.beg 1 f + l * p.T.circ < p.Q.fend 0 e + k * p.Q.circ)
    (h3 : p.Q.fend 0 e + k * p.Q.circ < p.T.fend 1 f + l * p.T.circ)
    (h4 : p.T.fend 1 f + l * p.T.circ < p.Q.beg 0 e + k * p.Q.circ + p.Q.circ) :
    Lift p.Q 0 p.T 1 e f (l - k) ∧
      ends p.T 1 f l - ends p.Q 0 e k = twoE p.Q 0 p.T 1 e f (l - k) := by
  have c : p.T.circ = p.Q.circ := by unfold circ; rw [p.hQ, p.hT]
  rw [c] at h1 h2 h3 h4
  unfold Lift ends twoE
  rw [c, sub_mul]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by ring⟩

end Pair

namespace TT

/-- `(s, u)` is a diagonal of the dissection `C`: two different quadrangles have the vertices `s < u` -/
def IsDiag (C : Finset (Fin 4 → ℤ)) (s u : ℤ) : Prop :=
  s < u ∧ ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (∃ i, x i = s) ∧ (∃ i, x i = u) ∧ (∃ i, y i = s) ∧ ∃ i, y i = u

/-- adapted pair of two dissections, given as sets of quadrangles -/
def AdaptedSet (C D : Finset (Fin 4 → ℤ)) : Prop :=
  ∀ s u, IsDiag D s u → ∀ c ∈ C, cnt c s u ≠ 2

theorem lt_idx {x : Fin 4 → ℤ} (hx : Inc x) {i j : Fin 4} (h : x i < x j) : i < j := by
  by_contra hn
  rcases lt_or_eq_of_le (not_lt.1 hn) with h' | h'
  · have := (idx hx h').1; omega
  · rw [h'] at h; omega

theorem isDiag_iff (t : TT) (h : 0 < t.sz) (a : ℤ) (s u : ℤ) : IsDiag (univ.image (t.vx a)) s u ↔
    ∃ f : Cell t, ¬ IsRoot t f ∧ t.vx a f 0 = s ∧ t.vx a f 3 = u := by
  constructor
  · rintro ⟨hsu, x, hx, y, hy, hne, ⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩
    obtain ⟨c, _, rfl⟩ := mem_image.1 hx
    obtain ⟨d, _, rfl⟩ := mem_image.1 hy
    have hcd : c ≠ d := fun e => hne (by rw [e])
    have hij := lt_idx (inc t a c) (i := i) (j := j) (by omega)
    have hkl := lt_idx (inc t a d) (i := k) (j := l) (by omega)
    have adj : (t.dual a).Adj c d := ⟨hcd, i, j, k, l, hij, hkl, by omega, by omega⟩
    rw [dual_eq t h a] at adj
    have b1 := idx (inc t a c) hij
    have b2 := idx (inc t a d) hkl
    have i1 := inc t a c; have i2 := inc t a d
    unfold Inc at i1 i2
    rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hr : ¬ IsRoot t c := fun e => h1 ((isRoot_iff t h c).1 e)
      have ps := par_side t a c hr
      replace h2 : t.par c = d := h2
      rw [h2] at ps; unfold Side at ps
      exact ⟨c, hr, by omega, by omega⟩
    · have hr : ¬ IsRoot t d := fun e => h1 ((isRoot_iff t h d).1 e)
      have ps := par_side t a d hr
      replace h2 : t.par d = c := h2
      rw [h2] at ps; unfold Side at ps
      exact ⟨d, hr, by omega, by omega⟩
  · rintro ⟨f, hf, rfl, rfl⟩
    have i1 := inc t a f; have i2 := inc t a (t.par f)
    have ps := par_side t a f hf
    unfold Inc at i1 i2
    refine ⟨by omega, t.vx a f, mem_image_of_mem _ (mem_univ _), t.vx a (t.par f),
      mem_image_of_mem _ (mem_univ _), ?_, ⟨0, rfl⟩, ⟨3, rfl⟩, ?_, ?_⟩
    · intro e; rw [← e] at ps; unfold Side at ps; omega
    · rcases ps with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨0, h1.symm⟩
      · exact ⟨1, h1.symm⟩
      · exact ⟨2, h1.symm⟩
    · rcases ps with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
      · exact ⟨1, h1.symm⟩
      · exact ⟨2, h1.symm⟩
      · exact ⟨3, h1.symm⟩

/-- Every adapted pair of dissections in the sense of the question is a `Pair`, and conversely. -/
theorem pair_iff (N : ℕ) (hN : 0 < N) (C D : Finset (Fin 4 → ℤ)) :
    (IsDissection N 0 C ∧ IsDissection N 1 D ∧ AdaptedSet C D) ↔
    ∃ p : Pair N, C = univ.image (p.Q.vx 0) ∧ D = univ.image (p.T.vx 1) := by
  constructor
  · rintro ⟨hC, hD, had⟩
    obtain ⟨Q, q1, rfl⟩ := (dissection_iff N 0 C).1 hC
    obtain ⟨T, t1, rfl⟩ := (dissection_iff N 1 D).1 hD
    refine ⟨⟨Q, T, hN, q1, t1, fun f hf c => ?_⟩, rfl, rfl⟩
    exact had _ _ ((isDiag_iff T (by omega) 1 _ _).2 ⟨f, hf, rfl, rfl⟩) _
      (mem_image_of_mem _ (mem_univ _))
  · rintro ⟨p, rfl, rfl⟩
    refine ⟨(dissection_iff N 0 _).2 ⟨_, p.hQ, rfl⟩, (dissection_iff N 1 _).2 ⟨_, p.hT, rfl⟩, ?_⟩
    intro s u hsu c hc
    obtain ⟨f, hf, rfl, rfl⟩ := (isDiag_iff p.T p.pT 1 s u).1 hsu
    obtain ⟨x, _, rfl⟩ := mem_image.1 hc
    exact p.ad f hf x

/-- the example `N = 2` as a `Pair` -/
def wPair : Pair 2 := ⟨wQ, wT, by decide, rfl, rfl, printed_false.2.2.1⟩

end TT
end FUSSB

/-! ### part Red -/

namespace FUSSB
open Finset
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- the weighted matrix `(M_ef w_ef)` -/
def wt (M : Matrix ι κ ℤ) (w : ι → κ → ℝ) : Matrix ι κ ℝ := fun e f => M e f * w e f

/-- the real matrix with the entries of `M` -/
def re (M : Matrix ι κ ℤ) : Matrix ι κ ℝ := fun e f => M e f

/-- The weighted determinant and the determinant of the block with rows `R` and columns `S` have the
same sign and are not zero (for one, equivalently for each, numbering of rows and columns). -/
def SameSign (M : Matrix ι κ ℤ) (w : ι → κ → ℝ) (R : Finset ι) (S : Finset κ) : Prop :=
  ∀ (n : ℕ) (r : Fin n ≃ R) (c : Fin n ≃ S),
    0 < ((wt M w).submatrix (fun i => (r i : ι)) (fun j => (c j : κ))).det *
      ((re M).submatrix (fun i => (r i : ι)) (fun j => (c j : κ))).det

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- change of the numbering -/
theorem renum {m m' α β : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (A B : Matrix α β ℝ) (r : m ≃ α) (c : m ≃ β) (r' : m' ≃ α) (c' : m' ≃ β) :
    (A.submatrix r c).det * (B.submatrix r c).det = (A.submatrix r' c').det * (B.submatrix r' c').det := by
  have key : ∀ X : Matrix α β ℝ, (X.submatrix r' c').det =
      ((Equiv.Perm.sign ((r.trans r'.symm).trans (c'.trans c.symm)) : ℤˣ) : ℤ) * (X.submatrix r c).det := by
    intro X
    rw [← Matrix.det_permute', ← Matrix.det_submatrix_equiv_self (r.trans r'.symm)]
    congr 1
    ext i j
    simp
  rw [key A, key B]
  have : (((Equiv.Perm.sign ((r.trans r'.symm).trans (c'.trans c.symm)) : ℤˣ) : ℤ) : ℝ) *
      (((Equiv.Perm.sign ((r.trans r'.symm).trans (c'.trans c.symm)) : ℤˣ) : ℤ) : ℝ) = 1 := by
    exact_mod_cast Int.units_coe_mul_self _
  linear_combination (-(A.submatrix r c).det * (B.submatrix r c).det) * this

/-- two parts of a finite set, numbered separately -/
theorem glue {α : Type} [DecidableEq α] {R R₁ : Finset α} (h : R₁ ⊆ R) {m n : Type} (r₁ : m ≃ R₁)
    (r₂ : n ≃ (R \ R₁ : Finset α)) : ∃ r : m ⊕ n ≃ R,
      (∀ i, (r (.inl i) : α) = r₁ i) ∧ ∀ i, (r (.inr i) : α) = r₂ i := by
  let g : m ⊕ n → R := Sum.elim (fun i => ⟨r₁ i, h (r₁ i).2⟩) (fun i => ⟨r₂ i, (mem_sdiff.1 (r₂ i).2).1⟩)
  have hg : Function.Bijective g := by
    constructor
    · rintro (i | i) (j | j) hij <;> have hij := congrArg Subtype.val hij
      · exact congrArg _ (r₁.injective (Subtype.ext hij))
      · exact absurd (hij ▸ (r₁ i).2) (mem_sdiff.1 (r₂ j).2).2
      · exact absurd (hij.symm ▸ (r₁ j).2) (mem_sdiff.1 (r₂ i).2).2
      · exact congrArg _ (r₂.injective (Subtype.ext hij))
    · rintro ⟨x, hx⟩
      by_cases h1 : x ∈ R₁
      · exact ⟨.inl (r₁.symm ⟨x, h1⟩), Subtype.ext (by simp [g])⟩
      · exact ⟨.inr (r₂.symm ⟨x, mem_sdiff.2 ⟨hx, h1⟩⟩), Subtype.ext (by simp [g])⟩
  exact ⟨Equiv.ofBijective g hg, fun i => rfl, fun i => rfl⟩

omit [Fintype ι] [Fintype κ] in
theorem sameSign_glue {M : Matrix ι κ ℤ} {w : ι → κ → ℝ} {R R₁ : Finset ι} {S S₁ : Finset κ}
    (hR : R₁ ⊆ R) (hS : S₁ ⊆ S) (c1 : R₁.card = S₁.card) (hc : R.card = S.card)
    (h0 : ∀ e ∈ R₁, ∀ f ∈ S, f ∉ S₁ → M e f = 0)
    (h1 : SameSign M w R₁ S₁) (h2 : SameSign M w (R \ R₁) (S \ S₁)) : SameSign M w R S := by
  intro n r c
  let r₁ : Fin R₁.card ≃ R₁ := R₁.equivFin.symm
  let s₁ : Fin R₁.card ≃ S₁ := (finCongr c1).trans S₁.equivFin.symm
  have c2 : (R \ R₁).card = (S \ S₁).card := by
    rw [card_sdiff_of_subset hR, card_sdiff_of_subset hS, c1, hc]
  let r₂ : Fin (R \ R₁).card ≃ (R \ R₁ : Finset ι) := (R \ R₁).equivFin.symm
  let s₂ : Fin (R \ R₁).card ≃ (S \ S₁ : Finset κ) := (finCongr c2).trans (S \ S₁).equivFin.symm
  obtain ⟨ρ, a1, a2⟩ := glue hR r₁ r₂
  obtain ⟨γ, b1, b2⟩ := glue hS s₁ s₂
  have e := renum ((wt M w).submatrix (fun x : R => (x : ι)) (fun y : S => (y : κ)))
    ((re M).submatrix (fun x : R => (x : ι)) (fun y : S => (y : κ))) r c ρ γ
  have big : ∀ X : Matrix ι κ ℝ, (∀ e f, M e f = 0 → X e f = 0) →
      ((X.submatrix (fun x : R => (x : ι)) (fun y : S => (y : κ))).submatrix ρ γ).det =
      (X.submatrix (fun i => (r₁ i : ι)) (fun j => (s₁ j : κ))).det *
      (X.submatrix (fun i => (r₂ i : ι)) (fun j => (s₂ j : κ))).det := by
    intro X hX
    rw [← Matrix.det_fromBlocks_zero₁₂ _ (X.submatrix (fun i => (r₂ i : ι)) (fun j => (s₁ j : κ)))]
    congr 1
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, a1, a2, b1, b2, Matrix.zero_apply]
    have hs := mem_sdiff.1 (s₂ j).2
    exact hX _ _ (h0 _ (r₁ i).2 _ hs.1 hs.2)
  have p1 := h1 _ r₁ s₁
  have p2 := h2 _ r₂ s₂
  change 0 < (((wt M w).submatrix (fun x : R => (x : ι)) (fun y : S => (y : κ))).submatrix r c).det *
    (((re M).submatrix (fun x : R => (x : ι)) (fun y : S => (y : κ))).submatrix r c).det
  rw [e, big (wt M w) (fun e f h => by simp [wt, h]), big (re M) (fun e f h => by simp [re, h])]
  have := mul_pos p1 p2
  linarith

omit [Fintype ι] in
/-- If no irreducible block has size 2 and the blocks of size at least 3 have the right sign, then
every tight set of rows has the right sign. -/
theorem sameSign_tight (M : Matrix ι κ ℤ) (w : ι → κ → ℝ) (hw : ∀ e f, M e f ≠ 0 → 0 < w e f)
    (h2 : ∀ R₁ R₂, BlockM M R₁ R₂ → R₂.card - R₁.card ≠ 2)
    (h3 : ∀ R₁ R₂, BlockM M R₁ R₂ → 3 ≤ R₂.card - R₁.card →
      SameSign M w (R₂ \ R₁) (cols M R₂ \ cols M R₁)) :
    ∀ (k : ℕ) (R : Finset ι), R.card = k → TightM M R → SameSign M w R (cols M R) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro R hk ht
    have he : TightM M (∅ : Finset ι) := by
      unfold TightM
      rw [card_empty, card_eq_zero, eq_empty_iff_forall_notMem]
      intro f hf
      obtain ⟨e, he, _⟩ := mem_cols.1 hf
      exact absurd he (notMem_empty e)
    rcases R.eq_empty_or_nonempty with rfl | hne
    · intro n r c
      have : IsEmpty (Fin n) := ⟨fun i => absurd (r i).2 (notMem_empty _)⟩
      rw [Matrix.det_isEmpty, Matrix.det_isEmpty]; norm_num
    -- a largest tight proper subset
    obtain ⟨R₁, hR₁, hmax⟩ := (R.powerset.filter fun S => TightM M S ∧ S ≠ R).exists_max_image card
      ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), he, fun h => hne.ne_empty h.symm⟩⟩
    obtain ⟨m1, m2, m3⟩ := mem_filter.1 hR₁
    rw [mem_powerset] at m1
    have ss : R₁ ⊂ R := Finset.ssubset_iff_subset_ne.2 ⟨m1, m3⟩
    have lt := card_lt_card ss
    have hb : BlockM M R₁ R := by
      refine ⟨m2, ht, ss, fun S s1 s2 s3 => ?_⟩
      by_cases hS : S = R
      · exact .inr hS
      · left
        have := hmax S (mem_filter.2 ⟨mem_powerset.2 s2, s3, hS⟩)
        exact (eq_of_subset_of_card_le s1 this).symm
    have mono : cols M R₁ ⊆ cols M R := by
      intro f hf
      obtain ⟨e, he, h0⟩ := mem_cols.1 hf
      exact mem_cols.2 ⟨e, m1 he, h0⟩
    have zero : ∀ e ∈ R₁, ∀ f ∈ cols M R, f ∉ cols M R₁ → M e f = 0 := by
      intro e he f _ hf
      by_contra h0; exact hf (mem_cols.2 ⟨e, he, h0⟩)
    refine sameSign_glue m1 mono m2.symm ht.symm zero (ih _ (by omega) R₁ rfl m2) ?_
    have hn := h2 R₁ R hb
    by_cases h : 3 ≤ R.card - R₁.card
    · exact h3 R₁ R hb h
    -- a block of size 1
    have h1 : (R \ R₁).card = 1 := by rw [card_sdiff_of_subset m1]; omega
    intro n r c
    have hn1 : n = 1 := by
      have := Fintype.card_congr r
      rw [Fintype.card_fin, Fintype.card_coe, h1] at this; exact this
    subst hn1
    rw [Matrix.det_fin_one, Matrix.det_fin_one]
    have he := mem_sdiff.1 (r 0).2
    have hf := mem_sdiff.1 (c 0).2
    have h0 : M (r 0) (c 0) ≠ 0 := by
      obtain ⟨x, hx, hx0⟩ := mem_cols.1 hf.1
      have : x = r 0 := by
        by_cases hx1 : x ∈ R₁
        · exact absurd (mem_cols.2 ⟨x, hx1, hx0⟩) hf.2
        · exact card_le_one.1 h1.le x (mem_sdiff.2 ⟨hx, hx1⟩) _ (r 0).2
      rw [← this]; exact hx0
    have hp := hw _ _ h0
    simp only [Matrix.submatrix_apply, wt, re]
    have : (0 : ℝ) < (M (r 0) (c 0) : ℝ) ^ 2 := by
      have : (M (r 0) (c 0) : ℝ) ≠ 0 := by exact_mod_cast h0
      positivity
    nlinarith

end

namespace Pair
open TT
variable {N : ℕ} (p : Pair N)

/-- The sign of the weighted determinant follows from the irreducible blocks of size at least 3. -/
theorem reduction (w : p.DQ → p.DT → ℝ) (hw : ∀ e f, p.G e f ≠ 0 → 0 < w e f)
    (h3 : ∀ R₁ R₂, BlockM p.G R₁ R₂ → 3 ≤ R₂.card - R₁.card →
      SameSign p.G w (R₂ \ R₁) (cols p.G R₂ \ cols p.G R₁)) (τ : p.DQ ≃ p.DT) :
    0 < ((wt p.G w).submatrix id τ).det * ((re p.G).submatrix id τ).det := by
  classical
  have hle := (p.B2_2 univ).1
  have hu : (cols p.G univ).card = (univ : Finset p.DQ).card := by
    refine le_antisymm ?_ hle
    rw [card_univ, card_DQ, ← p.card_DT, ← card_univ]
    exact card_le_card (subset_univ _)
  have hall : cols p.G univ = univ := by
    apply eq_univ_of_card
    rw [hu, card_univ, card_DQ, card_DT]
  have h := sameSign_tight p.G w hw p.B2_4 h3 _ univ rfl hu
  rw [hall] at h
  let r : Fin (Fintype.card p.DQ) ≃ (univ : Finset p.DQ) :=
    (Fintype.equivFin p.DQ).symm.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)).symm
  let c : Fin (Fintype.card p.DQ) ≃ (univ : Finset p.DT) :=
    ((Fintype.equivFin p.DQ).symm.trans τ).trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)).symm
  have h' := h _ r c
  have q : ∀ X : Matrix p.DQ p.DT ℝ, (X.submatrix (fun i => (r i : p.DQ)) (fun j => (c j : p.DT))).det
      = (X.submatrix id τ).det := by
    intro X
    rw [← Matrix.det_submatrix_equiv_self (Fintype.equivFin p.DQ).symm (X.submatrix id τ)]
    rfl
  rwa [q, q] at h'

open Classical in
/-- the number `E_ef = x + y - u - v` for the crossing lift (0 if `G_ef = 0`) -/
noncomputable def E (e : p.DQ) (f : p.DT) : ℝ :=
  if h : p.G e f ≠ 0 then (twoE p.Q 0 p.T 1 e f (p.B3_1 e f h).choose : ℝ) / 2 else 0

theorem E_pos (e : p.DQ) (f : p.DT) (h : p.G e f ≠ 0) :
    (∀ s : ℝ, 0 ≤ s → s < Real.pi / (2 * N) → 0 < Real.cos (s * (p.E e f - N - 1))) ∧
    0 < Real.sin (Real.pi * p.E e f / (2 * N + 2)) := by
  have hk := (p.B3_1 e f h).choose_spec.1
  have := p.B2_4' e f hk
  unfold E
  rw [dite_eq_left h]; exact this

/-- for all rows: -/
theorem T3_of_blocks (s : ℝ) (h0 : 0 ≤ s) (h1 : s < Real.pi / (2 * N))
    (h3 : ∀ R₁ R₂, BlockM p.G R₁ R₂ → 3 ≤ R₂.card - R₁.card →
      SameSign p.G (fun e f => Real.cos (s * (p.E e f - N - 1))) (R₂ \ R₁) (cols p.G R₂ \ cols p.G R₁))
    (τ : p.DQ ≃ p.DT) :
    0 < ((wt p.G fun e f => Real.cos (s * (p.E e f - N - 1))).submatrix id τ).det *
      ((re p.G).submatrix id τ).det :=
  p.reduction _ (fun e f h => (p.E_pos e f h).1 s h0 h1) h3 τ

theorem TARGET_of_blocks
    (h3 : ∀ R₁ R₂, BlockM p.G R₁ R₂ → 3 ≤ R₂.card - R₁.card →
      SameSign p.G (fun e f => Real.sin (Real.pi * p.E e f / (2 * N + 2))) (R₂ \ R₁)
        (cols p.G R₂ \ cols p.G R₁)) (τ : p.DQ ≃ p.DT) :
    0 < ((wt p.G fun e f => Real.sin (Real.pi * p.E e f / (2 * N + 2))).submatrix id τ).det *
      ((re p.G).submatrix id τ).det :=
  p.reduction _ (fun e f h => (p.E_pos e f h).2) h3 τ

end Pair
end FUSSB
