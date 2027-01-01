/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace EarLimit

open scoped BigOperators

abbrev Edge := ℕ × ℕ

def edge (a b : ℕ) : Edge := (min a b, max a b)

/-- Crossing of two chords of the same polygon, whose endpoints are sorted. -/
def Cross (e f : Edge) : Prop :=
  (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨
  (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)

/-- The last vertex has index `m`. -/
def Side (m : ℕ) (e : Edge) : Prop :=
  e.2 ≤ m ∧ (e.2 = e.1 + 1 ∨ (e.1 = 0 ∧ e.2 = m))

def Internal (m : ℕ) (e : Edge) : Prop :=
  e.1 + 1 < e.2 ∧ e.2 ≤ m ∧ (e.1 ≠ 0 ∨ e.2 ≠ m)

/-- An enumeration of the n pairwise noncrossing diagonals of the (n+3)-gon. -/
structure Triangulation (n : ℕ) where
  diag : Fin n → Edge
  injective_diag : Function.Injective diag
  internal : ∀ r, Internal (n+2) (diag r)
  compatible : ∀ r s, ¬ Cross (diag r) (diag s)

def Triangulation.Has {n : ℕ} (T : Triangulation n) (e : Edge) : Prop :=
  Side (n+2) e ∨ ∃ r, T.diag r = e

/-- A triangle incident to the edge, specified by its third vertex. -/
def Triangulation.Third {n : ℕ} (T : Triangulation n) (e : Edge) (u : ℕ) : Prop :=
  u ≤ n+2 ∧ u ≠ e.1 ∧ u ≠ e.2 ∧ T.Has (edge e.1 u) ∧ T.Has (edge e.2 u)

def Arc (a b x : ℕ) : Prop :=
  (a ≤ x ∧ x < b) ∨ (b < a ∧ (a ≤ x ∨ x < b))

noncomputable def shearAt (a k b l x y : ℕ) : ℤ := by
  classical
  exact if (Arc a k x ∧ Arc b l y) ∨ (Arc a k y ∧ Arc b l x) then 1
    else if (Arc k b x ∧ Arc l a y) ∨ (Arc k b y ∧ Arc l a x) then -1 else 0

noncomputable def inside {n : ℕ} (T : Triangulation n) (e : Edge) : ℕ := by
  classical
  exact if h : ∃ u, e.1 < u ∧ u < e.2 ∧ T.Third e u then h.choose else 0

noncomputable def outside {n : ℕ} (T : Triangulation n) (e : Edge) : ℕ := by
  classical
  exact if h : ∃ u, (u < e.1 ∨ e.2 < u) ∧ T.Third e u then h.choose else 0

noncomputable def shearEdge {n : ℕ} (C : Triangulation n) (r : Fin n) (e : Edge) : ℤ :=
  let a := C.diag r
  shearAt a.1 (inside C a) a.2 (outside C a) e.1 e.2

noncomputable def shear {n : ℕ} (C D : Triangulation n) : Matrix (Fin n) (Fin n) ℤ :=
  fun r s => shearEdge C r (D.diag s)

noncomputable def distSum (p q : ℕ → ℝ) (a b : Edge) : ℝ :=
  |q b.1 + q b.2 - (p a.1 + p a.2)|

noncomputable def weighted {n : ℕ} (C D : Triangulation n) (p q : ℕ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun r s => (shear C D r s : ℝ) * distSum p q (C.diag r) (D.diag s)

noncomputable def DELTA {n : ℕ} (C D : Triangulation n) (p q : ℕ → ℝ) : ℝ :=
  (weighted C D p q).det

noncomputable def signedDELTA {n : ℕ} (C D : Triangulation n) (p q : ℕ → ℝ) : ℝ :=
  (SignType.sign (shear C D).det : ℝ) * DELTA C D p q

def earEdge (i : ℕ) : Edge := (i-1, i+1)

def Ear {n : ℕ} (C : Triangulation n) (i : ℕ) (a : Fin n) : Prop :=
  0 < i ∧ i < n+2 ∧ C.diag a = earEdge i

/-- Delete index i on the P side and identify i-1 with i on the Q side. -/
def collapse (i x : ℕ) : ℕ := if x < i then x else x-1

def lift (i x : ℕ) : ℕ := if x < i then x else x+1

def collapseEdge (i : ℕ) (e : Edge) : Edge := (collapse i e.1, collapse i e.2)

def Alternating (m : ℕ) (p q : ℕ → ℝ) : Prop :=
  (∀ j ≤ m, p j < q j) ∧ (∀ j < m, q j < p (j+1))

def EarConfig (n i : ℕ) (p q : ℕ → ℝ) : Prop :=
  q (i-1) = q i ∧ Alternating (n+2) (p ∘ lift i) (q ∘ lift i)

/-- The reduced enumerations retain the original order after omitting a and b.
The Q pivot is one of the two sides of the triangle at the contracting edge.
It is discarded exactly when its image is a side or is represented twice. -/
def Reduction {n : ℕ} (C D : Triangulation (n+1)) (i : ℕ) (a b : Fin (n+1))
    (u : ℕ) (C' D' : Triangulation n) : Prop :=
  (D.diag b = edge (i-1) u ∨ D.diag b = edge i u) ∧
  (Side (n+2) (collapseEdge i (D.diag b)) ∨
    ∃ s, s ≠ b ∧ collapseEdge i (D.diag s) = collapseEdge i (D.diag b)) ∧
  (∀ r, C'.diag r = collapseEdge i (C.diag (a.succAbove r))) ∧
  (∀ s, D'.diag s = collapseEdge i (D.diag (b.succAbove s)))

abbrev Gaps (n : ℕ) := Fin (2*n+5) → ℝ

noncomputable def pointPolynomial (n t : ℕ) : MvPolynomial (Fin (2*n+5)) ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (2*n+5) => r.val < t), MvPolynomial.X r

noncomputable def point {n : ℕ} (g : Gaps n) (t : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (2*n+5) => r.val < t), g r

noncomputable def pOf {n : ℕ} (g : Gaps n) (j : ℕ) : ℝ := point (n := n) g (2*j)

noncomputable def qOf {n : ℕ} (g : Gaps n) (j : ℕ) : ℝ := point (n := n) g (2*j+1)

/-- The coordinate p i is ignored. -/
def E1 : Prop :=
  ∀ (n : ℕ) (C D : Triangulation (n+1)) (i : ℕ) (a : Fin (n+1)), Ear C i a →
    let u := outside D (i-1,i)
    ∃ (b : Fin (n+1)) (C' D' : Triangulation n),
      Reduction C D i a b u C' D' ∧
      ∀ (p q : ℕ → ℝ), EarConfig n i p q →
        let d₀ := |q u + q i - (p (i-1) + p (i+1))|
        0 < d₀ ∧
        signedDELTA C D p q = d₀ * signedDELTA C' D' (p ∘ lift i) (q ∘ lift i)

def E2 : Prop :=
  ∀ (n : ℕ) (C D : Triangulation n), ∃ U : Set (Gaps n), IsOpen U ∧ U.Nonempty ∧
    ∀ g ∈ U, (∀ r, 0 < g r) ∧
      0 < signedDELTA C D (pOf (n := n) g) (qOf (n := n) g)

def E3 : Prop :=
  ∀ (n : ℕ) (C D : Triangulation n), (shear C D).det = 1 ∨ (shear C D).det = -1

/-- The first example uses the quad (0,1,2,3) and the side triangle (0,1,2). -/
theorem rankOneExample :
    (!![shearAt 0 1 2 3 0 2] : Matrix (Fin 1) (Fin 1) ℤ).det = 1 := by
  rw [Matrix.det_fin_one_of]
  norm_num [shearAt, Arc]

/-- The rank-two example has C = {(0,2),(0,3)}, D = {(0,3),(1,3)}. -/
theorem rankTwoExample :
    (!![shearAt 0 1 2 3 0 3, shearAt 0 1 2 3 1 3;
         shearAt 0 2 3 4 0 3, shearAt 0 2 3 4 1 3] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  rw [Matrix.det_fin_two_of]
  norm_num [shearAt, Arc]

section Polygon

variable {n m : ℕ}

theorem side_not_cross {e f : Edge} (he : Side m e) (hf : f.2 ≤ m) : ¬ Cross e f := by
  simp only [Side, Cross] at *
  omega

theorem cross_comm (e f : Edge) : Cross e f ↔ Cross f e := or_comm

theorem Triangulation.has_order (T : Triangulation n) {e : Edge} (h : T.Has e) :
    e.1 < e.2 ∧ e.2 ≤ n+2 := by
  rcases h with h | ⟨r, rfl⟩
  · unfold Side at h
    omega
  · have h := T.internal r
    unfold Internal at h
    omega

theorem Triangulation.has_compatible (T : Triangulation n) {e f : Edge}
    (he : T.Has e) (hf : T.Has f) : ¬ Cross e f := by
  have heb := (T.has_order he).2
  have hfb := (T.has_order hf).2
  rcases he with he | ⟨r, rfl⟩
  · exact side_not_cross he hfb
  rcases hf with hf | ⟨s, rfl⟩
  · exact fun h => side_not_cross hf heb ((cross_comm _ _).mp h)
  · exact T.compatible r s

theorem Triangulation.adj (T : Triangulation n) (a : ℕ) (h : a+1 ≤ n+2) :
    T.Has (a,a+1) := Or.inl ⟨h, Or.inl rfl⟩

theorem Triangulation.root (T : Triangulation n) : T.Has (0,n+2) :=
  Or.inl ⟨le_rfl, Or.inr ⟨rfl,rfl⟩⟩

/-- Assign to (a,b) the last neighbour of a strictly below b. -/
theorem interval_capacity {ι : Type*} [Fintype ι] (F : ι → Edge) (hF : Function.Injective F)
    (hvalid : ∀ r, (F r).1 + 1 < (F r).2 ∧ (F r).2 ≤ m)
    (H : Edge → Prop) (hmem : ∀ r, H (F r))
    (hadj : ∀ a, a+1 ≤ m → H (a,a+1))
    (hcompat : ∀ e f, H e → H f → ¬ Cross e f) : Fintype.card ι ≤ m-1 := by
  classical
  have existsSplit (r : ι) : ∃ k, (F r).1 < k ∧ k < (F r).2 ∧ H ((F r).1,k) ∧
      ∀ l, (F r).1 < l → l < (F r).2 → H ((F r).1,l) → l ≤ k := by
    let S := (Finset.range (F r).2).filter (fun k => (F r).1 < k ∧ H ((F r).1,k))
    have hr := hvalid r
    have hS : S.Nonempty := ⟨(F r).1+1, by
      have ha := hadj (F r).1 (by omega)
      simp [S, hr.1, ha]⟩
    obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S (fun k => k) hS
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk hmax
    exact ⟨k,hk.2.1,hk.1,hk.2.2,fun l hl hlt hlH => hmax l ⟨hlt,hl,hlH⟩⟩
  choose k hleft hright hk hmax using existsSplit
  let f : ι → Fin (m-1) := fun r => ⟨k r-1, by
    have hv := hvalid r
    have hl := hleft r
    have hr := hright r
    omega⟩
  rw [← Fintype.card_fin (m-1)]
  apply Fintype.card_le_of_injective f
  intro r s hrs
  have hval := congrArg Fin.val hrs
  change k r-1 = k s-1 at hval
  have hrl := hleft r
  have hsl := hleft s
  have hrr := hright r
  have hsr := hright s
  have hks : k r = k s := by omega
  have ha : (F r).1 = (F s).1 := by
    apply le_antisymm
    · have hnc := hcompat _ _ (hk s) (hmem r)
      unfold Cross at hnc
      simp only at hnc
      omega
    · have hnc := hcompat _ _ (hk r) (hmem s)
      unfold Cross at hnc
      simp only at hnc
      omega
  apply hF
  apply Prod.ext ha
  apply le_antisymm
  · by_contra! h
    have hb := (hvalid s).1
    have w := hmax r (F s).2 (by omega) h (by rw [ha]; exact hmem s)
    omega
  · by_contra! h
    have hb := (hvalid r).1
    have w := hmax s (F r).2 (by omega) h (by rw [←ha]; exact hmem r)
    omega

theorem Triangulation.maximal (T : Triangulation n) {e : Edge} (he : Internal (n+2) e)
    (hc : ∀ f, T.Has f → ¬ Cross e f) : T.Has e := by
  classical
  by_contra h
  let F : Option (Option (Fin n)) → Edge
    | none => (0,n+2)
    | some none => e
    | some (some r) => T.diag r
  have hne (r : Fin n) : T.diag r ≠ e := fun hr => h (Or.inr ⟨r,hr⟩)
  have hroot (r : Fin n) : T.diag r ≠ (0,n+2) := by
    have ht := T.internal r
    intro hh
    rw [hh] at ht
    simp [Internal] at ht
  have her : e ≠ (0,n+2) := by
    intro hh
    rw [hh] at he
    simp [Internal] at he
  have hinj : Function.Injective F := by
    intro x y hxy
    rcases x with _ | (_ | r) <;> rcases y with _ | (_ | s) <;>
      simp_all [F, T.injective_diag.eq_iff]
  have hvalid (r : Option (Option (Fin n))) : (F r).1+1 < (F r).2 ∧ (F r).2 ≤ n+2 := by
    rcases r with _ | (_ | r)
    · dsimp [F]; omega
    · exact ⟨he.1,he.2.1⟩
    · exact ⟨(T.internal r).1,(T.internal r).2.1⟩
  let H : Edge → Prop := fun f => T.Has f ∨ f = e
  have hmem (r : Option (Option (Fin n))) : H (F r) := by
    rcases r with _ | (_ | r)
    · exact Or.inl T.root
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨r,rfl⟩)
  have hcomp (f g : Edge) (hf : H f) (hg : H g) : ¬ Cross f g := by
    rcases hf with hf | rfl <;> rcases hg with hg | rfl
    · exact T.has_compatible hf hg
    · exact fun hfg => hc _ hf ((cross_comm _ _).mp hfg)
    · exact hc _ hg
    · simp [Cross]
  have hcap := interval_capacity F hinj hvalid H hmem (fun a ha => Or.inl (T.adj a ha)) hcomp
  simp at hcap

theorem Triangulation.has_of_compatible (T : Triangulation n) {e : Edge}
    (he : e.1 < e.2) (hb : e.2 ≤ n+2) (hc : ∀ f, T.Has f → ¬ Cross e f) : T.Has e := by
  by_cases hs : Side (n+2) e
  · exact Or.inl hs
  · apply T.maximal _ hc
    unfold Side at hs
    unfold Internal
    omega

theorem Triangulation.exists_inside (T : Triangulation n) {a b : ℕ}
    (hab : T.Has (a,b)) (hlong : a+1 < b) :
    ∃ k, a < k ∧ k < b ∧ T.Third (a,b) k := by
  classical
  have hb : b ≤ n+2 := (T.has_order hab).2
  let S := (Finset.range b).filter (fun k => a < k ∧ T.Has (a,k))
  have hS : S.Nonempty := ⟨a+1, by
    have ha := T.adj a (by omega)
    simp [S, hlong, ha]⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S (fun k => k) hS
  simp only [S, Finset.mem_range, Finset.mem_filter] at hk hmax
  obtain ⟨hkb,hak,hakE⟩ := hk
  have hkbE : T.Has (k,b) := by
    apply T.has_of_compatible hkb hb
    rintro ⟨c,d⟩ hcd hcross
    have hn1 := T.has_compatible hab hcd
    have hn2 := T.has_compatible hakE hcd
    simp only [Cross] at hcross hn1 hn2
    have hacd : c = a ∧ a < d ∧ d < b ∧ k < d := by omega
    obtain ⟨rfl,had,hdb,hkd⟩ := hacd
    exact (not_le_of_gt hkd) (hmax d ⟨hdb,had,hcd⟩)
  refine ⟨k,hak,hkb,by omega,ne_of_gt hak,ne_of_lt hkb,?_,?_⟩
  · simpa [edge, min_eq_left hak.le, max_eq_right hak.le] using hakE
  · simpa [edge, min_eq_right hkb.le, max_eq_left hkb.le] using hkbE

theorem Triangulation.exists_outside (T : Triangulation n) {a b : ℕ}
    (hab : T.Has (a,b)) (hroot : (a,b) ≠ (0,n+2)) :
    ∃ u, (u < a ∨ b < u) ∧ T.Third (a,b) u := by
  classical
  obtain ⟨hablt,hbm⟩ := T.has_order hab
  change a < b at hablt
  change b ≤ n+2 at hbm
  by_cases hright : ∃ u, b < u ∧ T.Has (a,u)
  · let u := Nat.find hright
    obtain ⟨hbu,hau⟩ : b < u ∧ T.Has (a,u) := Nat.find_spec hright
    have hua : a < u := by omega
    have hum : u ≤ n+2 := (T.has_order hau).2
    have hbuE : T.Has (b,u) := by
      apply T.has_of_compatible hbu hum
      rintro ⟨c,d⟩ hcd hcross
      have hn1 := T.has_compatible hab hcd
      have hn2 := T.has_compatible hau hcd
      simp only [Cross] at hcross hn1 hn2
      have hh : c = a ∧ b < d ∧ d < u := by omega
      obtain ⟨rfl,hbd,hdu⟩ := hh
      exact Nat.find_min hright hdu ⟨hbd,hcd⟩
    refine ⟨u,Or.inr hbu,hum,ne_of_gt hua,ne_of_gt hbu,?_,?_⟩
    · simpa [edge, min_eq_left hua.le, max_eq_right hua.le] using hau
    · simpa [edge, min_eq_left hbu.le, max_eq_right hbu.le] using hbuE
  · have ha : 0 < a := by
      by_contra! han
      have ha0 : a = 0 := by omega
      subst a
      apply hright
      refine ⟨n+2, ?_, T.root⟩
      have hne : b ≠ n+2 := fun hh => hroot (by rw [hh])
      omega
    have hleft : ∃ u, u < a ∧ T.Has (u,a) := by
      refine ⟨a-1,by omega,?_⟩
      have h := T.adj (a-1) (by omega)
      rwa [show a-1+1 = a by omega] at h
    let u := Nat.find hleft
    obtain ⟨hua,huaE⟩ : u < a ∧ T.Has (u,a) := Nat.find_spec hleft
    have hub : u < b := by omega
    have hubE : T.Has (u,b) := by
      apply T.has_of_compatible hub hbm
      rintro ⟨c,d⟩ hcd hcross
      have hn1 := T.has_compatible hab hcd
      have hn2 := T.has_compatible huaE hcd
      simp only [Cross] at hcross hn1 hn2
      have hh : (c = a ∧ b < d) ∨ (d = a ∧ c < u) := by omega
      rcases hh with ⟨rfl,hbd⟩ | ⟨rfl,hcu⟩
      · exact hright ⟨d,hbd,hcd⟩
      · exact Nat.find_min hleft hcu ⟨by omega,hcd⟩
    refine ⟨u,Or.inl hua,by omega,ne_of_lt hua,ne_of_lt hub,?_,?_⟩
    · simpa [edge, min_eq_right hua.le, max_eq_left hua.le] using huaE
    · simpa [edge, min_eq_right hub.le, max_eq_left hub.le] using hubE

theorem Triangulation.inner_unique (T : Triangulation n) {a b u v : ℕ}
    (hu : a < u ∧ u < b ∧ T.Third (a,b) u)
    (hv : a < v ∧ v < b ∧ T.Third (a,b) v) : u = v := by
  obtain ⟨hau,hub,_,_,_,hAu,hBu⟩ := hu
  obtain ⟨hav,hvb,_,_,_,hAv,hBv⟩ := hv
  have h₁ := T.has_compatible hAu hBv
  have h₂ := T.has_compatible hAv hBu
  simp only [Cross, edge] at h₁ h₂
  omega

theorem Triangulation.outer_unique (T : Triangulation n) {a b u v : ℕ} (hab : a < b)
    (hu : (u < a ∨ b < u) ∧ T.Third (a,b) u)
    (hv : (v < a ∨ b < v) ∧ T.Third (a,b) v) : u = v := by
  obtain ⟨hu,_,_,_,hua,hub⟩ := hu
  obtain ⟨hv,_,_,_,hva,hvb⟩ := hv
  have h₁ := T.has_compatible hua hvb
  have h₂ := T.has_compatible hva hub
  simp only [Cross, edge] at h₁ h₂
  omega

theorem inside_spec (T : Triangulation n) {e : Edge} (h : T.Has e)
    (hlen : e.1+1 < e.2) :
    e.1 < inside T e ∧ inside T e < e.2 ∧ T.Third e (inside T e) := by
  rcases e with ⟨a,b⟩
  have he := T.exists_inside h hlen
  simpa only [inside, dite_eq_left he] using Classical.choose_spec he

theorem outside_spec (T : Triangulation n) {e : Edge} (h : T.Has e)
    (hr : e ≠ (0,n+2)) :
    (outside T e < e.1 ∨ e.2 < outside T e) ∧ T.Third e (outside T e) := by
  rcases e with ⟨a,b⟩
  have he := T.exists_outside h hr
  simpa only [outside, dite_eq_left he] using Classical.choose_spec he

theorem Triangulation.exists_ear (C : Triangulation (n+1)) : ∃ i a, Ear C i a := by
  classical
  let P (k : ℕ) := ∃ a, (C.diag a).2 = (C.diag a).1+k
  have hP : ∃ k, P k := ⟨(C.diag 0).2-(C.diag 0).1, 0, by
    have h := (C.internal 0).1
    omega⟩
  obtain ⟨a,ha⟩ := Nat.find_spec hP
  have he := C.internal a
  let x := (C.diag a).1
  let y := (C.diag a).2
  change y = x + Nat.find hP at ha
  have hxy : C.diag a = (x,y) := rfl
  rw [hxy] at he
  obtain ⟨i,hxi,hiy,hi,_,_,hL,hR⟩ := C.exists_inside (Or.inr ⟨a,hxy⟩) he.1
  have hL' : C.Has (x,i) := by simpa [edge, min_eq_left hxi.le, max_eq_right hxi.le] using hL
  have hR' : C.Has (i,y) := by simpa [edge, min_eq_right hiy.le, max_eq_left hiy.le] using hR
  have hli : i = x+1 := by
    rcases hL' with h | ⟨r,hr⟩
    · simp only [Side] at h
      have hxyb : y ≤ n+3 := he.2.1
      omega
    · have h := Nat.find_min' hP (m := i-x) (show P (i-x) by
        exact ⟨r,by rw [hr]; change i = x + (i-x); omega⟩)
      omega
  have hry : y = i+1 := by
    rcases hR' with h | ⟨r,hr⟩
    · simp only [Side] at h
      omega
    · have h := Nat.find_min' hP (m := y-i) (show P (y-i) by
        exact ⟨r,by rw [hr]; change y = i + (y-i); omega⟩)
      omega
  have hy : y ≤ n+3 := he.2.1
  exact ⟨i,a,by omega,by omega,by rw [hxy]; simp [earEdge, hli, hry]⟩

theorem ear_endpoint {C : Triangulation (n+1)} {i : ℕ} {a : Fin (n+1)}
    (h : Ear C i a) {e : Edge} (he : C.Has e) :
    (e.1 = i → e.2 = i+1) ∧ (e.2 = i → e.1 = i-1) := by
  have hn := C.has_compatible (Or.inr ⟨a,h.2.2⟩ : C.Has (earEdge i)) he
  have het := (C.has_order he).1
  have hi := h.1
  simp only [Cross, earEdge] at hn
  omega

theorem ear_diagonal_avoids {C : Triangulation (n+1)} {i : ℕ} {a : Fin (n+1)}
    (h : Ear C i a) (r : Fin (n+1)) :
    (C.diag r).1 ≠ i ∧ (C.diag r).2 ≠ i := by
  have hs := ear_endpoint h (Or.inr ⟨r,rfl⟩ : C.Has (C.diag r))
  have hlen := (C.internal r).1
  omega

theorem ear_third_avoids {C : Triangulation (n+1)} {i u : ℕ} {a r : Fin (n+1)}
    (h : Ear C i a) (hra : r ≠ a) (ht : C.Third (C.diag r) u) : u ≠ i := by
  intro hui
  subst u
  rcases e : C.diag r with ⟨x,y⟩
  have hlt : x < y := by
    have hh := (C.internal r).1
    rw [e] at hh
    change x+1 < y at hh
    omega
  rw [e] at ht
  obtain ⟨_,hix,hiy,hx,hy⟩ := ht
  have hX := ear_endpoint h hx
  have hY := ear_endpoint h hy
  simp only [edge] at hX hY
  have hde : (x,y) = earEdge i := by
    simp only [earEdge, Prod.mk.injEq]
    omega
  exact hra (C.injective_diag (e.trans (hde.trans h.2.2.symm)))

end Polygon

section Contraction

variable {n m i : ℕ}

theorem edge_of_le {x y : ℕ} (h : x ≤ y) : edge x y = (x,y) := by
  simp [edge, min_eq_left h, max_eq_right h]

theorem edge_of_ge {x y : ℕ} (h : y ≤ x) : edge x y = (y,x) := by
  simp [edge, min_eq_right h, max_eq_left h]

theorem edge_comm (x y : ℕ) : edge x y = edge y x := by simp [edge, min_comm, max_comm]

theorem collapse_mono (i : ℕ) : Monotone (collapse i) := by
  intro x y h
  unfold collapse
  split_ifs <;> omega

theorem collapse_lt_reflect {x y : ℕ} (h : collapse i x < collapse i y) : x < y :=
  lt_of_not_ge fun hxy => (not_le_of_gt h) (collapse_mono i hxy)

theorem collapse_eq_iff (hi : 0 < i) {x y : ℕ} :
    collapse i x = collapse i y ↔
      x = y ∨ (x = i-1 ∧ y = i) ∨ (x = i ∧ y = i-1) := by
  unfold collapse
  split_ifs <;> omega

theorem collapse_le_iff (hi : 0 < i) {x y : ℕ} (hy : y ≠ i) :
    collapse i y ≤ collapse i x ↔ y ≤ x := by
  unfold collapse
  split_ifs <;> omega

theorem collapse_lt_iff (hi : 0 < i) {x y : ℕ} (hy : y ≠ i) :
    collapse i x < collapse i y ↔ x < y := by
  simpa only [not_le] using not_congr (collapse_le_iff hi (x := x) hy)

theorem arc_collapse (hi : 0 < i) {a b x : ℕ} (ha : a ≠ i) (hb : b ≠ i) :
    Arc (collapse i a) (collapse i b) (collapse i x) ↔ Arc a b x := by
  simp only [Arc, collapse_le_iff hi ha, collapse_lt_iff hi hb, collapse_lt_iff hi ha]

theorem collapse_edge (i x y : ℕ) :
    collapseEdge i (edge x y) = edge (collapse i x) (collapse i y) := by
  rcases le_total x y with h | h
  · rw [edge_of_le h, edge_of_le (collapse_mono i h)]
    rfl
  · rw [edge_of_ge h, edge_of_ge (collapse_mono i h)]
    rfl

theorem collapse_lift (i x : ℕ) : collapse i (lift i x) = x := by
  unfold lift collapse
  split_ifs <;> omega

theorem lift_collapse {x : ℕ} (hx : x ≠ i) : lift i (collapse i x) = x := by
  unfold lift collapse
  split_ifs <;> omega

theorem lift_pred (hi : 0 < i) : lift i (i-1) = i-1 := by
  unfold lift
  rw [ite_eq_left (by omega)]

theorem lift_at (i : ℕ) : lift i i = i+1 := by simp [lift]

theorem collapse_pair (hi : 0 < i) : collapse i (i-1) = collapse i i :=
  (collapse_eq_iff hi).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))

theorem collapse_bound (hi : i ≤ m+1) {x : ℕ} (hx : x ≤ m+1) : collapse i x ≤ m := by
  unfold collapse
  split_ifs <;> omega

theorem collapse_side (hi : 0 < i) (hm : i < m+1) {e : Edge}
    (he : Side (m+1) e) (hne : e ≠ (i-1,i)) : Side m (collapseEdge i e) := by
  rcases e with ⟨x,y⟩
  have hh : ¬(x = i-1 ∧ y = i) := by simpa only [ne_eq, Prod.mk.injEq] using hne
  simp only [Side, collapseEdge, collapse] at *
  split_ifs <;> omega

def contractTri (T : Triangulation (n+1)) (i : ℕ) (b : Fin (n+1))
    (hI : ∀ r, r ≠ b → Internal (n+2) (collapseEdge i (T.diag r)))
    (hN : ∀ r s, r ≠ b → s ≠ b →
      collapseEdge i (T.diag r) = collapseEdge i (T.diag s) → r = s) : Triangulation n where
  diag r := collapseEdge i (T.diag (b.succAbove r))
  injective_diag := fun r s h => b.succAbove_right_injective
    (hN _ _ (Fin.succAbove_ne b r) (Fin.succAbove_ne b s) h)
  internal := fun r => hI _ (Fin.succAbove_ne b r)
  compatible := by
    intro r s h
    apply T.compatible (b.succAbove r) (b.succAbove s)
    simp only [Cross, collapseEdge] at h ⊢
    rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · exact Or.inl ⟨collapse_lt_reflect h₁, collapse_lt_reflect h₂, collapse_lt_reflect h₃⟩
    · exact Or.inr ⟨collapse_lt_reflect h₁, collapse_lt_reflect h₂, collapse_lt_reflect h₃⟩

theorem clip_internal {C : Triangulation (n+1)} {a r : Fin (n+1)} (h : Ear C i a)
    (hra : r ≠ a) : Internal (n+2) (collapseEdge i (C.diag r)) := by
  have he := C.internal r
  have hsep : C.diag r ≠ earEdge i := fun hr => hra (C.injective_diag (hr.trans h.2.2.symm))
  have hav := ear_diagonal_avoids h r
  obtain ⟨hi,hiB,_⟩ := h
  rcases hr : C.diag r with ⟨x,y⟩
  rw [hr] at he hsep hav
  simp only [Internal, collapseEdge, collapse, earEdge, ne_eq, Prod.mk.injEq] at *
  split_ifs <;> omega

theorem clip_injective {C : Triangulation (n+1)} {a r s : Fin (n+1)}
    (h : Ear C i a) (he : collapseEdge i (C.diag r) = collapseEdge i (C.diag s)) : r = s := by
  have hv := ear_diagonal_avoids h r
  have hw := ear_diagonal_avoids h s
  simp only [collapseEdge, Prod.mk.injEq, collapse_eq_iff h.1] at he
  apply C.injective_diag
  exact Prod.ext (by omega) (by omega)

def clip {C : Triangulation (n+1)} {a : Fin (n+1)} (h : Ear C i a) : Triangulation n :=
  contractTri C i a (fun _ hr => clip_internal h hr) (fun _ _ _ _ => clip_injective h)

theorem clip_has {C : Triangulation (n+1)} {a : Fin (n+1)} (h : Ear C i a)
    {e : Edge} (he : C.Has e) (hn₁ : e.1 ≠ i) (hn₂ : e.2 ≠ i) :
    (clip h).Has (collapseEdge i e) := by
  rcases he with he | ⟨r,rfl⟩
  · apply Or.inl (collapse_side h.1 h.2.1 he ?_)
    intro hEq
    exact hn₂ (congrArg Prod.snd hEq)
  · by_cases hr : r = a
    · subst r
      rw [h.2.2]
      apply Or.inl
      have hi := h.1
      have hb := h.2.1
      simp [Side, collapseEdge, earEdge, collapse, show i-1 < i by omega]
      omega
    · obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq hr
      exact Or.inr ⟨s,by change collapseEdge i (C.diag (a.succAbove s)) = _
                         rw [hs]⟩

theorem clip_third {C : Triangulation (n+1)} {a : Fin (n+1)} (h : Ear C i a)
    (r : Fin n) {u : ℕ} (hu : C.Third (C.diag (a.succAbove r)) u) :
    (clip h).Third ((clip h).diag r) (collapse i u) := by
  let e := C.diag (a.succAbove r)
  change C.Third e u at hu
  change (clip h).Third (collapseEdge i e) (collapse i u)
  have hva := ear_diagonal_avoids h (a.succAbove r)
  have hvu := ear_third_avoids h (Fin.succAbove_ne a r) hu
  change e.1 ≠ i ∧ e.2 ≠ i at hva
  obtain ⟨hub,hu₁,hu₂,h₁,h₂⟩ := hu
  have hedge (x : ℕ) (hx : x ≠ i) : (edge x u).1 ≠ i ∧ (edge x u).2 ≠ i := by
    simp only [edge]
    omega
  have hk₁ := clip_has h h₁ (hedge e.1 hva.1).1 (hedge e.1 hva.1).2
  have hk₂ := clip_has h h₂ (hedge e.2 hva.2).1 (hedge e.2 hva.2).2
  rw [collapse_edge] at hk₁ hk₂
  refine ⟨collapse_bound h.2.1.le hub,?_,?_,hk₁,hk₂⟩
  · change collapse i u ≠ collapse i e.1
    rw [ne_eq, collapse_eq_iff h.1]
    omega
  · change collapse i u ≠ collapse i e.2
    rw [ne_eq, collapse_eq_iff h.1]
    omega

/-- The two vertices of the contracted Q edge belong to a unique triangle. -/
theorem boundary_third (D : Triangulation (n+1)) (hi : 0 < i) (hm : i < n+3) :
    (outside D (i-1,i) < i-1 ∨ i < outside D (i-1,i)) ∧
      D.Third (i-1,i) (outside D (i-1,i)) := by
  have h : D.Has (i-1,i) := Or.inl ⟨hm.le, Or.inl (by omega)⟩
  have hr : (i-1,i) ≠ (0,n+3) := fun he => by
    have := congrArg Prod.snd he
    simp only at this
    omega
  exact outside_spec D h hr

theorem sides_of_boundary_triangle {D : Triangulation (n+1)} {x y : ℕ}
    (hi : 0 < i) (hu : x < i-1 ∨ i < x) (hbounded : x ≤ n+3)
    (h₁ : D.Has (edge (i-1) x)) (h₂ : D.Has (edge i x))
    (hy : y < i-1 ∨ i < y) (ht : D.Third (i-1,i) y) : x = y :=
  D.outer_unique (by omega)
    ⟨hu,hbounded,by change x ≠ i-1; omega,by change x ≠ i; omega,h₁,h₂⟩ ⟨hy,ht⟩

theorem sides_not_both_boundary (hi : 0 < i) (him : i < n+3) {u : ℕ}
    (hu : u < i-1 ∨ i < u) :
    ¬ (Side (n+3) (edge (i-1) u) ∧ Side (n+3) (edge i u)) := by
  simp only [Side, edge]
  rcases hu with hu | hu <;> omega

theorem collapse_bad (hi : 0 < i) (him : i < m+1) {e : Edge}
    (he : Internal (m+1) e) (hb : ¬ Internal m (collapseEdge i e)) :
    ∃ u ≤ m+1, (u < i-1 ∨ i < u) ∧
      ((e = edge (i-1) u ∧ Side (m+1) (edge i u)) ∨
       (e = edge i u ∧ Side (m+1) (edge (i-1) u))) := by
  rcases e with ⟨x,y⟩
  simp only [Internal, collapseEdge, collapse] at he hb
  have hcases : (x+2 = y ∧ x < i ∧ i ≤ y) ∨ (i = 1 ∧ x = 1 ∧ y = m+1) := by
    split_ifs at hb <;> omega
  rcases hcases with ⟨hxy,hxi,hiy⟩ | ⟨hi1,hx1,hy⟩
  · by_cases hyi : y = i
    · refine ⟨x,by omega,Or.inl (by omega),Or.inr ⟨?_,?_⟩⟩
      · rw [edge_of_ge (by omega), hyi]
      · rw [edge_of_ge (by omega)]
        exact ⟨by omega, Or.inl (by omega)⟩
    · refine ⟨y,he.2.1,Or.inr (by omega),Or.inl ⟨?_,?_⟩⟩
      · rw [edge_of_le (by omega), show i-1 = x by omega]
      · rw [edge_of_le (by omega)]
        exact ⟨he.2.1,Or.inl (by omega)⟩
  · refine ⟨y,he.2.1,Or.inr (by omega),Or.inr ⟨?_,?_⟩⟩
    · rw [edge_of_le (by omega), show i = x by omega]
    · rw [edge_of_le (by omega)]
      exact ⟨he.2.1,Or.inr ⟨by omega,hy⟩⟩

theorem collapse_collision (hi : 0 < i) {e f : Edge}
    (he : Internal (m+1) e) (hf : Internal (m+1) f) (hne : e ≠ f)
    (hc : collapseEdge i e = collapseEdge i f) :
    ∃ u ≤ m+1, (u < i-1 ∨ i < u) ∧
      ((e = edge (i-1) u ∧ f = edge i u) ∨
       (e = edge i u ∧ f = edge (i-1) u)) := by
  rcases e with ⟨x,y⟩
  rcases f with ⟨z,w⟩
  simp only [Internal, collapseEdge, ne_eq, Prod.mk.injEq,
    collapse_eq_iff hi] at *
  have hcases :
      (x = i-1 ∧ z = i ∧ y = w ∧ i < y) ∨
      (x = i ∧ z = i-1 ∧ y = w ∧ i < y) ∨
      (y = i-1 ∧ w = i ∧ x = z ∧ x < i-1) ∨
      (y = i ∧ w = i-1 ∧ x = z ∧ x < i-1) := by omega
  rcases hcases with ⟨rfl,rfl,rfl,h⟩ | ⟨rfl,rfl,rfl,h⟩ |
    ⟨rfl,rfl,rfl,h⟩ | ⟨rfl,rfl,rfl,h⟩
  · exact ⟨y,he.2.1,Or.inr h,Or.inl ⟨(edge_of_le (by omega)).symm,(edge_of_le h.le).symm⟩⟩
  · exact ⟨y,he.2.1,Or.inr h,Or.inr ⟨(edge_of_le h.le).symm,(edge_of_le (by omega)).symm⟩⟩
  · exact ⟨x,by omega,Or.inl h,Or.inl ⟨(edge_of_ge h.le).symm,(edge_of_ge (by omega)).symm⟩⟩
  · exact ⟨x,by omega,Or.inl h,Or.inr ⟨(edge_of_ge (by omega)).symm,(edge_of_ge h.le).symm⟩⟩

structure Pivot (D : Triangulation (n+1)) (i u : ℕ) where
  col : Fin (n+1)
  other : Edge
  eps : ℤ
  orientation :
    (D.diag col = edge (i-1) u ∧ other = edge i u ∧ eps = 1) ∨
    (D.diag col = edge i u ∧ other = edge (i-1) u ∧ eps = -1)
  has_other : D.Has other

theorem internal_not_side {e : Edge} (he : Internal m e) (hs : Side m e) : False := by
  unfold Internal at he
  unfold Side at hs
  omega

theorem exists_pivot {D : Triangulation (n+1)} {u : ℕ} (hi : 0 < i) (him : i < n+3)
    (hu : u < i-1 ∨ i < u) (ht : D.Third (i-1,i) u) : Nonempty (Pivot D i u) := by
  rcases ht.2.2.2.1 with h₁ | ⟨b,hb⟩
  · rcases ht.2.2.2.2 with h₂ | ⟨b,hb⟩
    · exact (sides_not_both_boundary hi him hu ⟨h₁,h₂⟩).elim
    · exact ⟨⟨b,_, -1,Or.inr ⟨hb,rfl,rfl⟩,Or.inl h₁⟩⟩
  · exact ⟨⟨b,_, 1,Or.inl ⟨hb,rfl,rfl⟩,ht.2.2.2.2⟩⟩

theorem Pivot.internal_image {D : Triangulation (n+1)} {u : ℕ} (p : Pivot D i u)
    (hi : 0 < i) (him : i < n+3) (hu : u < i-1 ∨ i < u) (ht : D.Third (i-1,i) u)
    {r : Fin (n+1)} (hr : r ≠ p.col) :
    Internal (n+2) (collapseEdge i (D.diag r)) := by
  by_contra h
  obtain ⟨v,hv,hvout,hcase⟩ := collapse_bad hi him (D.internal r) h
  have h₁ : D.Has (edge (i-1) v) := by
    rcases hcase with ⟨he,_⟩ | ⟨_,hs⟩
    · exact Or.inr ⟨r,he⟩
    · exact Or.inl hs
  have h₂ : D.Has (edge i v) := by
    rcases hcase with ⟨_,hs⟩ | ⟨he,_⟩
    · exact Or.inl hs
    · exact Or.inr ⟨r,he⟩
  have hvu := sides_of_boundary_triangle hi hvout hv h₁ h₂ hu ht
  subst v
  rcases p.orientation with ⟨hp,_,_⟩ | ⟨hp,_,_⟩ <;>
    rcases hcase with ⟨he,hs⟩ | ⟨he,hs⟩
  · exact hr (D.injective_diag (he.trans hp.symm))
  · exact internal_not_side (D.internal p.col) (by rwa [hp])
  · exact internal_not_side (D.internal p.col) (by rwa [hp])
  · exact hr (D.injective_diag (he.trans hp.symm))

theorem Pivot.image_injective {D : Triangulation (n+1)} {u : ℕ} (p : Pivot D i u)
    (hi : 0 < i) (hu : u < i-1 ∨ i < u) (ht : D.Third (i-1,i) u)
    {r s : Fin (n+1)} (hr : r ≠ p.col) (hs : s ≠ p.col)
    (he : collapseEdge i (D.diag r) = collapseEdge i (D.diag s)) : r = s := by
  by_contra hne
  obtain ⟨v,hv,hvout,hcase⟩ :=
    collapse_collision hi (D.internal r) (D.internal s) (fun hh => hne (D.injective_diag hh)) he
  have h₁ : D.Has (edge (i-1) v) := by
    rcases hcase with ⟨he,_⟩ | ⟨_,he⟩
    · exact Or.inr ⟨r,he⟩
    · exact Or.inr ⟨s,he⟩
  have h₂ : D.Has (edge i v) := by
    rcases hcase with ⟨_,he⟩ | ⟨he,_⟩
    · exact Or.inr ⟨s,he⟩
    · exact Or.inr ⟨r,he⟩
  have hvu := sides_of_boundary_triangle hi hvout hv h₁ h₂ hu ht
  subst v
  rcases p.orientation with ⟨hp,_,_⟩ | ⟨hp,_,_⟩ <;>
    rcases hcase with ⟨he₁,he₂⟩ | ⟨he₁,he₂⟩
  · exact hr (D.injective_diag (he₁.trans hp.symm))
  · exact hs (D.injective_diag (he₂.trans hp.symm))
  · exact hs (D.injective_diag (he₂.trans hp.symm))
  · exact hr (D.injective_diag (he₁.trans hp.symm))

def Pivot.contract {D : Triangulation (n+1)} {u : ℕ} (p : Pivot D i u)
    (hi : 0 < i) (him : i < n+3) (hu : u < i-1 ∨ i < u)
    (ht : D.Third (i-1,i) u) : Triangulation n :=
  contractTri D i p.col (fun _ => p.internal_image hi him hu ht)
    (fun _ _ => p.image_injective hi hu ht)

theorem Pivot.other_ne {D : Triangulation (n+1)} {u : ℕ} (p : Pivot D i u)
    (hi : 0 < i) (hu : u < i-1 ∨ i < u) : p.other ≠ D.diag p.col := by
  have hn : edge (i-1) u ≠ edge i u := by
    simp only [edge, ne_eq, Prod.mk.injEq]
    rcases hu with hu | hu <;> omega
  rcases p.orientation with ⟨hp,ho,_⟩ | ⟨hp,ho,_⟩
  · rw [hp,ho]
    exact hn.symm
  · rwa [hp,ho]

theorem Pivot.dropped {D : Triangulation (n+1)} {u : ℕ} (p : Pivot D i u)
    (hi : 0 < i) (him : i < n+3) (hu : u < i-1 ∨ i < u) :
    Side (n+2) (collapseEdge i (D.diag p.col)) ∨
      ∃ s, s ≠ p.col ∧ collapseEdge i (D.diag s) = collapseEdge i (D.diag p.col) := by
  have he : collapseEdge i (edge (i-1) u) = collapseEdge i (edge i u) := by
    rw [collapse_edge,collapse_edge,collapse_pair hi]
  have he' : collapseEdge i p.other = collapseEdge i (D.diag p.col) := by
    rcases p.orientation with ⟨hp,ho,_⟩ | ⟨hp,ho,_⟩
    · rw [hp,ho,he]
    · rw [hp,ho,he]
  rcases p.has_other with hs | ⟨s,hs⟩
  · refine Or.inl (he' ▸ collapse_side hi him hs ?_)
    have h₁ : edge (i-1) u ≠ (i-1,i) := by
      simp only [edge, ne_eq, Prod.mk.injEq]
      rcases hu with hu | hu <;> omega
    have h₂ : edge i u ≠ (i-1,i) := by
      simp only [edge, ne_eq, Prod.mk.injEq]
      omega
    rcases p.orientation with ⟨_,ho,_⟩ | ⟨_,ho,_⟩
    · rwa [ho]
    · rwa [ho]
  · exact Or.inr ⟨s,fun h => p.other_ne hi hu (hs.symm.trans (congrArg D.diag h)),
      (congrArg (collapseEdge i) hs).trans he'⟩

theorem Pivot.reduction {C D : Triangulation (n+1)} {u : ℕ} (p : Pivot D i u)
    {a : Fin (n+1)} (h : Ear C i a) (hu : u < i-1 ∨ i < u) (ht : D.Third (i-1,i) u) :
    Reduction C D i a p.col u (clip h) (p.contract h.1 h.2.1 hu ht) := by
  refine ⟨p.orientation.imp (fun h => h.1) (fun h => h.1),p.dropped h.1 h.2.1 hu,?_,?_⟩
  · intro
    rfl
  · intro
    rfl

end Contraction

section Shears

variable {n m i : ℕ}

theorem shearAt_comm (a k b l x y : ℕ) :
    shearAt a k b l x y = shearAt a k b l y x := by
  classical
  unfold shearAt
  exact ite_congr (propext or_comm) (fun _ => rfl)
    (fun _ => ite_cond_congr (propext or_comm))

theorem shearAt_edge (a k b l x y : ℕ) :
    shearAt a k b l (edge x y).1 (edge x y).2 = shearAt a k b l x y := by
  rcases le_total x y with h | h
  · rw [edge_of_le h]
  · rw [edge_of_ge h]
    exact shearAt_comm _ _ _ _ _ _

theorem shearAt_side {a k b l : ℕ} {e : Edge} (hak : a < k) (hkb : k < b)
    (hl : l < a ∨ b < l) (hbm : b ≤ m) (hlm : l ≤ m) (hs : Side m e) :
    shearAt a k b l e.1 e.2 = 0 := by
  classical
  rcases e with ⟨x,y⟩
  unfold shearAt
  have hp : ¬ ((Arc a k x ∧ Arc b l y) ∨ (Arc a k y ∧ Arc b l x)) := by
    simp only [Arc, Side] at *
    omega
  have hn : ¬ ((Arc k b x ∧ Arc l a y) ∨ (Arc k b y ∧ Arc l a x)) := by
    simp only [Arc, Side] at *
    omega
  simp [hp,hn]

theorem inside_diag (C : Triangulation n) (r : Fin n) :
    let e := C.diag r
    e.1 < inside C e ∧ inside C e < e.2 ∧ C.Third e (inside C e) :=
  inside_spec C (Or.inr ⟨r,rfl⟩) (C.internal r).1

theorem outside_diag (C : Triangulation n) (r : Fin n) :
    let e := C.diag r
    (outside C e < e.1 ∨ e.2 < outside C e) ∧ C.Third e (outside C e) := by
  apply outside_spec C (Or.inr ⟨r,rfl⟩)
  intro h
  exact internal_not_side (C.internal r) (by rw [h]; exact ⟨le_rfl,Or.inr ⟨rfl,rfl⟩⟩)

theorem shearEdge_side (C : Triangulation n) (r : Fin n) {e : Edge} (he : Side (n+2) e) :
    shearEdge C r e = 0 := by
  have hI := inside_diag C r
  have hO := outside_diag C r
  exact shearAt_side hI.1 hI.2.1 hO.1 (C.internal r).2.1 hO.2.1 he

theorem shearAt_collapse {x k y l u v : ℕ} (hi : 0 < i)
    (hx : x ≠ i) (hk : k ≠ i) (hy : y ≠ i) (hl : l ≠ i) :
    shearAt (collapse i x) (collapse i k) (collapse i y) (collapse i l)
        (collapse i u) (collapse i v) = shearAt x k y l u v := by
  classical
  unfold shearAt
  refine ite_congr (propext ?_) (fun _ => rfl)
    (fun _ => ite_cond_congr (propext ?_))
  · simp only [arc_collapse hi hx hk, arc_collapse hi hy hl]
  · simp only [arc_collapse hi hk hy, arc_collapse hi hl hx]

theorem shearEdge_off_ear {C : Triangulation (n+1)} {a r : Fin (n+1)} (h : Ear C i a)
    (hr : r ≠ a) (u : ℕ) :
    shearEdge C r (edge (i-1) u) = shearEdge C r (edge i u) := by
  have havo := ear_diagonal_avoids h r
  have hk := ear_third_avoids h hr (inside_diag C r).2.2
  have hl := ear_third_avoids h hr (outside_diag C r).2
  simp only [shearEdge, shearAt_edge]
  rw [← shearAt_collapse h.1 havo.1 hk havo.2 hl (u := i-1) (v := u),
    ← shearAt_collapse h.1 havo.1 hk havo.2 hl (u := i) (v := u),
    collapse_pair h.1]

theorem shearAt_ear (hi : 0 < i) {l u : ℕ} (hl : l < i-1 ∨ i+1 < l)
    (hu : u < i-1 ∨ i < u) :
    shearAt (i-1) i (i+1) l (i-1) u - shearAt (i-1) i (i+1) l i u = 1 := by
  classical
  have h₁ (x : ℕ) : Arc (i-1) i x ↔ x = i-1 := by unfold Arc; omega
  have h₂ (x : ℕ) : Arc i (i+1) x ↔ x = i := by unfold Arc; omega
  have hne : i-1 ≠ i := by omega
  have hup : u ≠ i-1 := by omega
  have hui : u ≠ i := by omega
  by_cases h₃ : Arc (i+1) l u
  · have h₄ : ¬ Arc l (i-1) u := by unfold Arc at *; omega
    simp [shearAt, h₁, h₂, h₃, h₄, hne.symm, hup, hui]
  · have h₄ : Arc l (i-1) u := by unfold Arc at *; omega
    simp [shearAt, h₁, h₂, h₃, h₄, hne, hne.symm, hup, hui]

theorem shearEdge_ear {C : Triangulation (n+1)} {a : Fin (n+1)} (h : Ear C i a)
    {u : ℕ} (hu : u < i-1 ∨ i < u) :
    shearEdge C a (edge (i-1) u) - shearEdge C a (edge i u) = 1 := by
  have hi := h.1
  have hk := inside_diag C a
  have hl := outside_diag C a
  rw [h.2.2] at hk hl
  have hki : inside C (earEdge i) = i := by
    have h₁ := hk.1
    have h₂ := hk.2.1
    change i-1 < inside C (earEdge i) at h₁
    change inside C (earEdge i) < i+1 at h₂
    omega
  unfold shearEdge
  dsimp only
  rw [h.2.2,hki]
  simp only [earEdge, shearAt_edge]
  exact shearAt_ear hi hl.1 hu

theorem Pivot.shear_difference {C D : Triangulation (n+1)} {u : ℕ} (p : Pivot D i u)
    {a : Fin (n+1)} (h : Ear C i a) (hu : u < i-1 ∨ i < u) (r : Fin (n+1)) :
    shearEdge C r (D.diag p.col) - shearEdge C r p.other = if r = a then p.eps else 0 := by
  by_cases hr : r = a
  · subst r
    have hg := shearEdge_ear h hu
    rcases p.orientation with ⟨hp,ho,hs⟩ | ⟨hp,ho,hs⟩ <;>
      rw [hp,ho,hs,ite_eq_left rfl] <;> omega
  · have hg := shearEdge_off_ear h hr u
    rcases p.orientation with ⟨hp,ho,_⟩ | ⟨hp,ho,_⟩ <;>
      rw [hp,ho,ite_eq_right hr] <;> omega

theorem clip_shear {C : Triangulation (n+1)} {a : Fin (n+1)} (h : Ear C i a)
    (r : Fin n) (b : Edge) :
    shearEdge (clip h) r (collapseEdge i b) = shearEdge C (a.succAbove r) b := by
  let r₀ := a.succAbove r
  let e := C.diag r₀
  have hr := Fin.succAbove_ne a r
  have hEnd := ear_diagonal_avoids h r₀
  change e.1 ≠ i ∧ e.2 ≠ i at hEnd
  have hI : e.1 < inside C e ∧ inside C e < e.2 ∧ C.Third e (inside C e) := inside_diag C r₀
  have hO : (outside C e < e.1 ∨ e.2 < outside C e) ∧ C.Third e (outside C e) :=
    outside_diag C r₀
  have hk := ear_third_avoids h hr hI.2.2
  have hl := ear_third_avoids h hr hO.2
  have hnew : (clip h).diag r = (collapse i e.1, collapse i e.2) := rfl
  have hIk := inside_diag (clip h) r
  have hOl := outside_diag (clip h) r
  rw [hnew] at hIk hOl
  have hki : inside (clip h) ((clip h).diag r) = collapse i (inside C e) := by
    rw [hnew]
    refine (clip h).inner_unique hIk ⟨?_,?_,?_⟩
    · exact (collapse_lt_iff h.1 hk).2 hI.1
    · exact (collapse_lt_iff h.1 hEnd.2).2 hI.2.1
    · exact clip_third h r hI.2.2
  have hlo : outside (clip h) ((clip h).diag r) = collapse i (outside C e) := by
    rw [hnew]
    have hord := ((clip h).internal r).1
    rw [hnew] at hord
    have hord' : collapse i e.1 < collapse i e.2 := by
      change collapse i e.1 + 1 < collapse i e.2 at hord
      omega
    refine (clip h).outer_unique hord' hOl ⟨?_,clip_third h r hO.2⟩
    exact hO.1.imp ((collapse_lt_iff h.1 hEnd.1).2) ((collapse_lt_iff h.1 hl).2)
  unfold shearEdge
  dsimp only
  rw [hki, hlo, hnew]
  exact shearAt_collapse h.1 hEnd.1 hk hEnd.2 hl

end Shears

section Determinants

variable {n i : ℕ}

theorem det_subtract_column {R : Type*} [CommRing R]
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (b : Fin (n+1)) (v : Fin (n+1) → R)
    (hv : (∀ r, v r = 0) ∨ ∃ c, c ≠ b ∧ ∀ r, v r = A r c) :
    (A.updateCol b (fun r => A r b - v r)).det = A.det := by
  rcases hv with h | ⟨c,hcb,h⟩
  · simp only [h, sub_zero, Matrix.updateCol_eq_self]
  · have hv' : (fun r => A r b - v r) =
        (fun r => A r b) + (-1 : R) • (fun r => A r c) := by
      funext r
      simp [h, sub_eq_add_neg]
    rw [hv',Matrix.det_updateCol_add,Matrix.det_updateCol_smul]
    simp [Matrix.det_updateCol_eq_zero (M := A) hcb]

theorem det_from_pivot {R : Type*} [CommRing R]
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (a b : Fin (n+1))
    (v : Fin (n+1) → R) (z : R)
    (hv : (∀ r, v r = 0) ∨ ∃ c, c ≠ b ∧ ∀ r, v r = A r c)
    (ha : ∀ r, A r b - v r = if r = a then z else 0) :
    A.det = (-1) ^ (a.val+b.val) * z * (A.submatrix a.succAbove b.succAbove).det := by
  let B := A.updateCol b (fun r => A r b - v r)
  have hB (r : Fin (n+1)) : B r b = if r = a then z else 0 := by
    rw [show B r b = A r b - v r from Matrix.updateCol_self]
    exact ha r
  have hm : B.submatrix a.succAbove b.succAbove = A.submatrix a.succAbove b.succAbove := by
    ext r s
    change (A.updateCol b (fun t => A t b - v t)) (a.succAbove r) (b.succAbove s) =
      A (a.succAbove r) (b.succAbove s)
    exact Matrix.updateCol_ne (Fin.succAbove_ne b s)
  rw [← det_subtract_column A b v hv]
  change B.det = _
  rw [Matrix.det_succ_column B b, Finset.sum_eq_single a]
  · simp [hB, hm]
  · intro r _ hr
    simp [hB,hr]
  · simp

theorem distSum_edge (p q : ℕ → ℝ) (a : Edge) (u v : ℕ) :
    distSum p q a (edge u v) = |q u + q v - (p a.1 + p a.2)| := by
  rcases le_total u v with h | h
  · rw [edge_of_le h]
    rfl
  · rw [edge_of_ge h]
    exact congrArg (fun x : ℝ => |x - (p a.1 + p a.2)|) (add_comm (q v) (q u))

theorem q_lift_collapse {q : ℕ → ℝ} (hi : 0 < i) (h : q (i-1) = q i) (x : ℕ) :
    q (lift i (collapse i x)) = q x := by
  by_cases hx : x = i
  · subst x
    have he : collapse i i = i-1 := by simp [collapse]
    rw [he,lift_pred hi,h]
  · rw [lift_collapse hx]

theorem clip_distSum {C : Triangulation (n+1)} {a : Fin (n+1)} (h : Ear C i a)
    (p q : ℕ → ℝ) (hq : q (i-1) = q i) (r : Fin n) (b : Edge) :
    distSum (p ∘ lift i) (q ∘ lift i) ((clip h).diag r) (collapseEdge i b) =
      distSum p q (C.diag (a.succAbove r)) b := by
  have hv := ear_diagonal_avoids h (a.succAbove r)
  change |q (lift i (collapse i b.1)) + q (lift i (collapse i b.2)) -
    (p (lift i (collapse i (C.diag (a.succAbove r)).1)) +
      p (lift i (collapse i (C.diag (a.succAbove r)).2)))| = _
  rw [q_lift_collapse h.1 hq, q_lift_collapse h.1 hq, lift_collapse hv.1, lift_collapse hv.2]
  rfl

theorem Pivot.dist_same {D : Triangulation (n+1)} {u : ℕ} (v : Pivot D i u)
    (p q : ℕ → ℝ) (hq : q (i-1) = q i) (a : Edge) :
    distSum p q a (D.diag v.col) = distSum p q a v.other := by
  rcases v.orientation with ⟨he,ho,_⟩ | ⟨he,ho,_⟩ <;> rw [he,ho,distSum_edge,distSum_edge,hq]

theorem Pivot.ear_dist {C D : Triangulation (n+1)} {a : Fin (n+1)} {u : ℕ} (v : Pivot D i u)
    (h : Ear C i a) (p q : ℕ → ℝ) (hq : q (i-1) = q i) :
    distSum p q (C.diag a) (D.diag v.col) = |q u + q i - (p (i-1) + p (i+1))| := by
  rw [h.2.2]
  rcases v.orientation with ⟨he,_,_⟩ | ⟨he,_,_⟩
  · rw [he,distSum_edge,hq,add_comm (q i)]
    rfl
  · rw [he,distSum_edge,add_comm (q i)]
    rfl

theorem dot_sign_factor {c s : ℤ} (hc : c = 1 ∨ c = -1) (d t : ℝ) :
    (SignType.sign (c*s) : ℝ) * ((c : ℝ)*d*t) = d * ((SignType.sign s : ℝ)*t) := by
  have hone : (SignType.sign c : ℝ) * (c : ℝ) = 1 := by
    rcases hc with rfl | rfl <;> norm_num [sign_apply]
  rw [sign_mul, SignType.coe_mul]
  calc
    _ = ((SignType.sign c : ℝ) * (c : ℝ)) * (d * ((SignType.sign s : ℝ)*t)) := by ring
    _ = _ := by rw [hone, one_mul]

/-- The signed product is independent of the row and column enumerations used
for the integer matrix and its real weighting. -/
theorem signed_det_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r c : Equiv.Perm ι) (S : Matrix ι ι ℤ) (M : Matrix ι ι ℝ) :
    (SignType.sign (S.reindex r c).det : ℝ) * (M.reindex r c).det =
      (SignType.sign S.det : ℝ) * M.det := by
  let e := Equiv.Perm.sign (c.trans r.symm)
  have he : (e : ℤ) = 1 ∨ (e : ℤ) = -1 := by
    rcases Int.units_eq_one_or e with h | h <;> simp [h]
  simp only [Matrix.det_reindex]
  change (SignType.sign ((e : ℤ)*S.det) : ℝ) * (((e : ℤ) : ℝ)*M.det) =
    (SignType.sign S.det : ℝ) * M.det
  simpa only [mul_one,one_mul] using dot_sign_factor (s := S.det) he 1 M.det

/-- The same cofactor sign and pivot sign occur in both determinant identities. -/
theorem ear_factors {C D : Triangulation (n+1)} {a : Fin (n+1)} {u : ℕ} (v : Pivot D i u)
    (h : Ear C i a) (hu : u < i-1 ∨ i < u) (ht : D.Third (i-1,i) u) :
    let C' := clip h
    let D' := v.contract h.1 h.2.1 hu ht
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ (shear C D).det = c * (shear C' D').det ∧
      ∀ p q : ℕ → ℝ, q (i-1) = q i →
        DELTA C D p q = (c : ℝ) * |q u + q i - (p (i-1) + p (i+1))| *
          DELTA C' D' (p ∘ lift i) (q ∘ lift i) := by
  let C' := clip h
  let D' := v.contract h.1 h.2.1 hu ht
  change ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ (shear C D).det = c * (shear C' D').det ∧ _
  let c : ℤ := (-1)^(a.val+v.col.val) * v.eps
  have hve : v.eps = 1 ∨ v.eps = -1 := v.orientation.imp (fun h => h.2.2) (fun h => h.2.2)
  have hc : c = 1 ∨ c = -1 := by
    rcases neg_one_pow_eq_or (R := ℤ) (a.val+v.col.val) with h₁ | h₁ <;>
      rcases hve with h₂ | h₂ <;> simp [c,h₁,h₂]
  have hminor : (shear C D).submatrix a.succAbove v.col.succAbove = shear C' D' := by
    ext r s
    exact (clip_shear h r (D.diag (v.col.succAbove s))).symm
  have hoverZ : (∀ r, shearEdge C r v.other = 0) ∨
      ∃ c, c ≠ v.col ∧ ∀ r, shearEdge C r v.other = shear C D r c := by
    rcases v.has_other with hv | ⟨k,hk⟩
    · exact Or.inl (fun r => shearEdge_side C r hv)
    · exact Or.inr ⟨k,fun hh => v.other_ne h.1 hu (hk.symm.trans (congrArg D.diag hh)),
        fun r => congrArg (shearEdge C r) hk.symm⟩
  refine ⟨c,hc,?_,?_⟩
  · rw [det_from_pivot (shear C D) a v.col (fun r => shearEdge C r v.other) v.eps
      hoverZ (v.shear_difference h hu), hminor]
  · intro p q hq
    let d₀ : ℝ := |q u + q i - (p (i-1) + p (i+1))|
    let other (r : Fin (n+1)) : ℝ :=
      (shearEdge C r v.other : ℝ) * distSum p q (C.diag r) v.other
    have hover : (∀ r, other r = 0) ∨
        ∃ k, k ≠ v.col ∧ ∀ r, other r = weighted C D p q r k := by
      rcases v.has_other with hv | ⟨k,hk⟩
      · exact Or.inl (fun r => by simp [other,shearEdge_side C r hv])
      · refine Or.inr ⟨k,fun hh => v.other_ne h.1 hu (hk.symm.trans (congrArg D.diag hh)),?_⟩
        intro r
        simp only [other,weighted,shear,hk]
    have hdiff (r : Fin (n+1)) : weighted C D p q r v.col - other r =
        if r = a then (v.eps : ℝ) * d₀ else 0 := by
      unfold weighted other
      rw [← v.dist_same p q hq, ← sub_mul]
      change ((shearEdge C r (D.diag v.col) : ℝ) - (shearEdge C r v.other : ℝ)) * _ = _
      rw [← Int.cast_sub, v.shear_difference h hu]
      by_cases hr : r = a
      · subst r
        simp [v.ear_dist h p q hq, d₀]
      · simp [hr]
    have hm : (weighted C D p q).submatrix a.succAbove v.col.succAbove =
        weighted C' D' (p ∘ lift i) (q ∘ lift i) := by
      ext r s
      change (shearEdge C (a.succAbove r) (D.diag (v.col.succAbove s)) : ℝ) *
        distSum p q (C.diag (a.succAbove r)) (D.diag (v.col.succAbove s)) =
        (shearEdge C' r (collapseEdge i (D.diag (v.col.succAbove s))) : ℝ) *
        distSum (p ∘ lift i) (q ∘ lift i) (C'.diag r)
          (collapseEdge i (D.diag (v.col.succAbove s)))
      rw [clip_shear h, clip_distSum h p q hq]
    change (weighted C D p q).det =
      (c : ℝ) * d₀ * (weighted C' D' (p ∘ lift i) (q ∘ lift i)).det
    rw [det_from_pivot _ a v.col other _ hover hdiff, hm]
    push_cast [c]
    ring

theorem Alternating.q_lt_p {m j k : ℕ} {p q : ℕ → ℝ} (h : Alternating m p q)
    (hjk : j < k) (hkm : k ≤ m) : q j < p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hj : j = k
    · subst j
      exact h.2 k (by omega)
    · exact (ih (by omega) (by omega)).trans
        ((h.1 k (by omega)).trans (h.2 k (by omega)))

theorem Alternating.p_lt_q {m j k : ℕ} {p q : ℕ → ℝ} (h : Alternating m p q)
    (hjk : j ≤ k) (hkm : k ≤ m) : p j < q k := by
  rcases eq_or_lt_of_le hjk with he | hlt
  · subst j
    exact h.1 k hkm
  · exact (h.1 j (by omega)).trans ((h.q_lt_p hlt hkm).trans (h.1 k hkm))

theorem ear_dist_pos {p q : ℕ → ℝ} {u : ℕ} (hi : 0 < i) (him : i < n+3)
    (hu : u < i-1 ∨ i < u) (hub : u ≤ n+3) (h : EarConfig n i p q) :
    0 < |q u + q i - (p (i-1) + p (i+1))| := by
  obtain ⟨hq,ha⟩ := h
  have h₁ := ha.1 (i-1) (by omega)
  have h₂ := ha.2 (i-1) (by omega)
  have h₃ : i-1+1 = i := by omega
  simp only [Function.comp_apply, lift_pred hi, h₃, lift_at, hq] at h₁ h₂
  apply abs_pos.mpr
  rcases hu with hu | hu
  · have h₄ := ha.q_lt_p hu (by omega)
    have hlu : lift i u = u := by unfold lift; rw [ite_eq_left (by omega)]
    simp only [Function.comp_apply, lift_pred hi, hlu] at h₄
    exact ne_of_lt (by linarith)
  · have h₄ := ha.p_lt_q (j := i) (k := u-1) (by omega) (by omega)
    have hlu : lift i (u-1) = u := by unfold lift; rw [ite_eq_right (by omega)]; omega
    simp only [Function.comp_apply, lift_at, hlu] at h₄
    exact ne_of_gt (by linarith)

theorem ear_limit : E1 := by
  intro n C D i a h
  dsimp only
  let u := outside D (i-1,i)
  have hU := boundary_third D h.1 h.2.1
  change (u < i-1 ∨ i < u) ∧ D.Third (i-1,i) u at hU
  obtain ⟨v⟩ := exists_pivot h.1 h.2.1 hU.1 hU.2
  let C' := clip h
  let D' := v.contract h.1 h.2.1 hU.1 hU.2
  obtain ⟨c,hc,hS,hM⟩ := ear_factors v h hU.1 hU.2
  refine ⟨v.col,C',D',v.reduction h hU.1 hU.2,?_⟩
  intro p q hpq
  refine ⟨ear_dist_pos h.1 h.2.1 hU.1 hU.2.1 hpq,?_⟩
  unfold signedDELTA
  rw [hS, hM p q hpq.1]
  exact dot_sign_factor hc _ _

theorem shear_det_unit : E3 := by
  intro n
  induction n with
  | zero =>
    intro C D
    exact Or.inl Matrix.det_fin_zero
  | succ n ih =>
    intro C D
    obtain ⟨i,a,h⟩ := C.exists_ear
    have hu := boundary_third D h.1 h.2.1
    obtain ⟨v⟩ := exists_pivot h.1 h.2.1 hu.1 hu.2
    obtain ⟨c,hc,hS,_⟩ := ear_factors v h hu.1 hu.2
    rw [hS]
    rcases hc with hc | hc <;>
      rcases ih (clip h) (v.contract h.1 h.2.1 hu.1 hu.2) with hI | hI <;> simp [hc,hI]

end Determinants

section GapTopology

variable {n i : ℕ}

theorem pointPolynomial_eval (g : Gaps n) (t : ℕ) :
    MvPolynomial.eval g (pointPolynomial n t) = point (n := n) g t := by
  simp only [pointPolynomial, point, MvPolynomial.eval_sum, MvPolynomial.eval_X]

theorem continuous_point (t : ℕ) : Continuous (fun g : Gaps n => point (n := n) g t) := by
  simpa only [pointPolynomial_eval] using (pointPolynomial n t).continuous_eval

theorem point_zero (g : Gaps n) : point (n := n) g 0 = 0 := by simp [point]

theorem point_step (g : Gaps n) {t : ℕ} (ht : t < 2*n+5) :
    point (n := n) g (t+1) = point (n := n) g t + g ⟨t,ht⟩ := by
  let r : Fin (2*n+5) := ⟨t,ht⟩
  let S := Finset.univ.filter (fun s : Fin (2*n+5) => s.val < t)
  have hset : Finset.univ.filter (fun s : Fin (2*n+5) => s.val < t+1) = insert r S := by
    ext s
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    change s.val < t+1 ↔ s.val = t ∨ s.val < t
    omega
  have hn : r ∉ S := by simp [S,r]
  unfold point
  rw [hset,Finset.sum_insert hn,add_comm]

theorem positive_gaps_alternating (g : Gaps n) (hg : ∀ r, 0 < g r) :
    Alternating (n+2) (pOf (n := n) g) (qOf (n := n) g) := by
  have hs (t : ℕ) (ht : t < 2*n+5) :
      point (n := n) g t < point (n := n) g (t+1) := by
    rw [point_step g ht]
    exact lt_add_of_pos_right _ (hg ⟨t,ht⟩)
  refine ⟨fun j hj => hs (2*j) (by omega),?_⟩
  intro j hj
  unfold pOf qOf
  rw [show 2*(j+1) = (2*j+1)+1 by omega]
  exact hs _ (by omega)

def gapsFrom (n : ℕ) (z : ℕ → ℝ) : Gaps n := fun r => z (r.val+1) - z r.val

theorem point_from (z : ℕ → ℝ) {t : ℕ} (ht : t ≤ 2*n+5) :
    point (n := n) (gapsFrom n z) t = z t - z 0 := by
  induction t with
  | zero => simp [point_zero]
  | succ t ih =>
    rw [point_step (gapsFrom n z) (t := t) (by omega),ih (by omega)]
    change z t - z 0 + (z (t+1) - z t) = _
    ring

/-- Identify the consecutive positions Q_(i-1), P_i, Q_i on the list. -/
def collapsePoint (i t : ℕ) : ℕ :=
  if t < 2*i then t else if t ≤ 2*i+1 then 2*i-1 else t-2

theorem collapsePoint_step (hi : 0 < i) (t : ℕ) :
    collapsePoint i (t+1) = collapsePoint i t ∨
    collapsePoint i (t+1) = collapsePoint i t + 1 := by
  unfold collapsePoint
  split_ifs <;> omega

theorem collapsePoint_bound (hi : i < n+3) {t : ℕ} (ht : t ≤ 2*(n+1)+5) :
    collapsePoint i t ≤ 2*n+5 := by
  unfold collapsePoint
  split_ifs <;> omega

theorem collapsePoint_lift_P (i j : ℕ) : collapsePoint i (2*lift i j) = 2*j := by
  unfold collapsePoint lift
  split_ifs <;> omega

theorem collapsePoint_lift_Q (i j : ℕ) : collapsePoint i (2*lift i j+1) = 2*j+1 := by
  unfold collapsePoint lift
  split_ifs <;> omega

theorem collapsePoint_equal (hi : 0 < i) :
    collapsePoint i (2*(i-1)+1) = collapsePoint i (2*i+1) := by
  unfold collapsePoint
  split_ifs <;> omega

theorem insert_zero_gaps (g : Gaps n) (hg : ∀ r, 0 ≤ g r) (hi : 0 < i) (him : i < n+3) :
    ∃ g₀ : Gaps (n+1), (∀ r, 0 ≤ g₀ r) ∧
      qOf (n := n+1) g₀ (i-1) = qOf (n := n+1) g₀ i ∧
      (∀ j ≤ n+2, pOf (n := n+1) g₀ (lift i j) = pOf (n := n) g j) ∧
      (∀ j ≤ n+2, qOf (n := n+1) g₀ (lift i j) = qOf (n := n) g j) := by
  let z : ℕ → ℝ := fun t => point (n := n) g (collapsePoint i t)
  let g₀ : Gaps (n+1) := gapsFrom (n+1) z
  have hz₀ : z 0 = 0 := by
    have hpos : 0 < 2*i := by omega
    simp [z,collapsePoint,hpos,point_zero]
  have hz (t : ℕ) (ht : t ≤ 2*(n+1)+5) : point (n := n+1) g₀ t = z t := by
    rw [point_from z ht,hz₀,sub_zero]
  have hL (j : ℕ) (hj : j ≤ n+2) : lift i j ≤ n+3 := by
    unfold lift
    split_ifs <;> omega
  refine ⟨g₀,?_,?_,?_,?_⟩
  · intro r
    have hr := r.isLt
    have hB := collapsePoint_bound him (t := r.val+1) (by omega)
    change 0 ≤ point (n := n) g (collapsePoint i (r.val+1)) -
      point (n := n) g (collapsePoint i r.val)
    rcases collapsePoint_step hi r.val with h | h
    · rw [h,sub_self]
    · rw [h] at hB ⊢
      rw [point_step g (t := collapsePoint i r.val) (by omega),add_sub_cancel_left]
      exact hg _
  · unfold qOf
    rw [hz (2*(i-1)+1) (by omega), hz (2*i+1) (by omega)]
    unfold z
    rw [collapsePoint_equal hi]
  · intro j hj
    have hlj := hL j hj
    unfold pOf
    rw [hz (2*lift i j) (by omega)]
    unfold z
    rw [collapsePoint_lift_P]
  · intro j hj
    have hlj := hL j hj
    unfold qOf
    rw [hz (2*lift i j+1) (by omega)]
    unfold z
    rw [collapsePoint_lift_Q]

theorem signedDELTA_congr (C D : Triangulation n) {p q p' q' : ℕ → ℝ}
    (hp : ∀ j ≤ n+2, p j = p' j) (hq : ∀ j ≤ n+2, q j = q' j) :
    signedDELTA C D p q = signedDELTA C D p' q' := by
  have he : weighted C D p q = weighted C D p' q' := by
    ext r s
    have hr := C.internal r
    have hs := D.internal s
    unfold Internal at hr hs
    simp only [weighted,distSum,hp _ (by omega : (C.diag r).1 ≤ n+2),
      hp _ hr.2.1, hq _ (by omega : (D.diag s).1 ≤ n+2), hq _ hs.2.1]
  unfold signedDELTA DELTA
  rw [he]

theorem continuous_signedDELTA (C D : Triangulation n) :
    Continuous (fun g : Gaps n => signedDELTA C D (pOf (n := n) g) (qOf (n := n) g)) := by
  have hM : Continuous (fun g : Gaps n => weighted C D (pOf (n := n) g) (qOf (n := n) g)) := by
    apply continuous_matrix
    intro r s
    unfold weighted distSum pOf qOf
    exact continuous_const.mul
      ((((continuous_point (n := n) (2*(D.diag s).1+1)).add
        (continuous_point (2*(D.diag s).2+1))).sub
        ((continuous_point (2*(C.diag r).1)).add
          (continuous_point (2*(C.diag r).2)))).abs)
  exact continuous_const.mul hM.matrix_det

theorem positive_perturbation {ι : Type*} {F : (ι → ℝ) → ℝ} (hF : Continuous F)
    (g₀ : ι → ℝ) (hg : ∀ r, 0 ≤ g₀ r) (hpos : 0 < F g₀) :
    ∃ g, (∀ r, 0 < g r) ∧ 0 < F g := by
  let line (t : ℝ) (r : ι) := g₀ r + t
  have hl : Continuous line := continuous_pi (fun _ => continuous_const.add continuous_id)
  let V : Set ℝ := {t | 0 < F (line t)}
  have hV : IsOpen V := isOpen_lt continuous_const (hF.comp hl)
  have h₀ : (0 : ℝ) ∈ V := by
    change 0 < F (line 0)
    have he : line 0 = g₀ := funext (fun _ => add_zero _)
    rwa [he]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV 0 h₀
  have ht : 0 < ε/2 := by linarith
  have hmem : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_0_eq_abs,abs_of_pos ht]
    linarith
  exact ⟨line (ε/2),fun r => add_pos_of_nonneg_of_pos (hg r) ht,hball hmem⟩

theorem exists_positive_gaps (n : ℕ) (C D : Triangulation n) :
    ∃ g : Gaps n, (∀ r, 0 < g r) ∧
      0 < signedDELTA C D (pOf (n := n) g) (qOf (n := n) g) := by
  induction n with
  | zero =>
    exact ⟨fun _ => 1,fun _ => zero_lt_one,by simp [signedDELTA,DELTA]⟩
  | succ n ih =>
    obtain ⟨i,a,h⟩ := C.exists_ear
    obtain ⟨b,C',D',hR,hE⟩ := ear_limit n C D i a h
    obtain ⟨g,hg,hpos⟩ := ih C' D'
    obtain ⟨g₀,hg₀,heq,hp,hq⟩ := insert_zero_gaps g (fun r => (hg r).le) h.1 h.2.1
    let p₀ := pOf (n := n+1) g₀
    let q₀ := qOf (n := n+1) g₀
    have hAlt := positive_gaps_alternating g hg
    have hEar : EarConfig n i p₀ q₀ := by
      refine ⟨heq,?_,?_⟩
      · intro j hj
        change pOf (n := n+1) g₀ (lift i j) < qOf (n := n+1) g₀ (lift i j)
        rw [hp j hj,hq j hj]
        exact hAlt.1 j hj
      · intro j hj
        change qOf (n := n+1) g₀ (lift i j) < pOf (n := n+1) g₀ (lift i (j+1))
        rw [hq j hj.le,hp (j+1) (by omega)]
        exact hAlt.2 j hj
    obtain ⟨hd₀,hidentity⟩ := hE p₀ q₀ hEar
    have hsmall :
        signedDELTA C' D' (p₀ ∘ lift i) (q₀ ∘ lift i) =
          signedDELTA C' D' (pOf (n := n) g) (qOf (n := n) g) :=
      signedDELTA_congr C' D' hp hq
    have hlarge : 0 < signedDELTA C D p₀ q₀ := by
      rw [hidentity,hsmall]
      exact mul_pos hd₀ hpos
    exact positive_perturbation (continuous_signedDELTA C D) g₀ hg₀ hlarge

theorem open_positive_gaps : E2 := by
  intro n C D
  let V : Set (Gaps n) := ⋂ r : Fin (2*n+5), {g | 0 < g r}
  let W : Set (Gaps n) := {g | 0 < signedDELTA C D (pOf (n := n) g) (qOf (n := n) g)}
  have hV : IsOpen V :=
    isOpen_iInter_of_finite (fun r => isOpen_lt continuous_const (continuous_apply r))
  have hW : IsOpen W := isOpen_lt continuous_const (continuous_signedDELTA C D)
  obtain ⟨g,hg,hpos⟩ := exists_positive_gaps n C D
  refine ⟨V ∩ W,hV.inter hW,⟨g,Set.mem_iInter.mpr hg,hpos⟩,?_⟩
  intro g hg
  exact ⟨Set.mem_iInter.mp hg.1,hg.2⟩

end GapTopology

theorem ear_limit_all : E1 ∧ E2 ∧ E3 :=
  ⟨ear_limit,open_positive_gaps,shear_det_unit⟩

end EarLimit

-- ===== part A (new) =====
namespace EarLimit

open scoped BigOperators

/-- twice the signed area of the triangle p q r -/
def orient (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

noncomputable section

/-- the 2L points merged in the order P_0, Q_0, P_1, Q_1, ... -/
def merged (P Q : ℕ → ℝ × ℝ) (k : ℕ) : ℝ × ℝ := if k % 2 = 0 then P (k / 2) else Q (k / 2)

end

/-- strictly convex alternating position, L = n+3 -/
def StrictAltConvex (n : ℕ) (P Q : ℕ → ℝ × ℝ) : Prop :=
  ∀ i j k : ℕ, i < j → j < k → k < 2 * (n + 3) →
    0 < orient (merged P Q i) (merged P Q j) (merged P Q k)

/-- W(a,b) = |det(P_j - P_i, Q_v - Q_u)| for a = (i,j), b = (u,v) -/
def areaW (P Q : ℕ → ℝ × ℝ) (a b : Edge) : ℝ :=
  |((P a.2).1 - (P a.1).1) * ((Q b.2).2 - (Q b.1).2) - ((P a.2).2 - (P a.1).2) * ((Q b.2).1 - (Q b.1).1)|

/-- the 0/1 matrix |sh| -/
noncomputable def absShear {n : ℕ} (C D : Triangulation n) : Matrix (Fin n) (Fin n) ℤ :=
  fun r s => |shear C D r s|

/-- |sh| o w for a weight w on pairs of chords -/
noncomputable def absWeighted {n : ℕ} (C D : Triangulation n) (w : Edge → Edge → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun r s => (absShear C D r s : ℝ) * w (C.diag r) (D.diag s)

/-- sh o w -/
noncomputable def shWeighted {n : ℕ} (C D : Triangulation n) (w : Edge → Edge → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun r s => (shear C D r s : ℝ) * w (C.diag r) (D.diag s)

/-- the area form at every strictly convex alternating position. -/
def AREA : Prop :=
  ∀ (n : ℕ) (C D : Triangulation n) (P Q : ℕ → ℝ × ℝ), StrictAltConvex n P Q →
    0 < ((absShear C D).det : ℝ) * (absWeighted C D (areaW P Q)).det

def AREA_PAR : Prop :=
  ∀ (n : ℕ) (C D : Triangulation n) (p q : ℕ → ℝ), Alternating (n+2) p q →
    0 < signedDELTA C D p q

/-- the time difference u + v + 1 - i - j of a = (i,j), b = (u,v) -/
def stepE (a b : Edge) : ℤ := (b.1 + b.2 + 1 : ℤ) - (a.1 + a.2)

/-- the weight of the regular 2L-gon, sin(pi E / L) with E = (u+v+1-i-j) mod L -/
noncomputable def regW (n : ℕ) (a b : Edge) : ℝ :=
  Real.sin (Real.pi * ((stepE a b % ((n:ℤ)+3) : ℤ) : ℝ) / ((n:ℝ)+3))

def AREA_REG : Prop :=
  ∀ (n : ℕ) (C D : Triangulation n),
    0 < ((shear C D).det : ℝ) * (shWeighted C D (regW n)).det

/-! ## One sign per row -/

theorem shearAt_values (a k b l x y : ℕ) :
    shearAt a k b l x y = 1 ∨ shearAt a k b l x y = -1 ∨ shearAt a k b l x y = 0 := by
  unfold shearAt
  split_ifs <;> simp

theorem shear_values {n : ℕ} (C D : Triangulation n) (r s : Fin n) :
    shear C D r s = 1 ∨ shear C D r s = -1 ∨ shear C D r s = 0 := shearAt_values _ _ _ _ _ _

/-- a column with +1 and a column with -1 in one row are crossing chords -/
theorem opposite_signs_cross {a k b l x y u v : ℕ} (hak : a < k) (hkb : k < b)
    (hl : l < a ∨ b < l) (hxy : x < y) (huv : u < v)
    (h1 : shearAt a k b l x y = 1) (h2 : shearAt a k b l u v = -1) : Cross (x,y) (u,v) := by
  unfold shearAt at h1 h2
  split_ifs at h1 with hp hm
  · split_ifs at h2 with hp' hm'
    · simp only [Arc, Cross] at *
      omega
  · simp at h1

theorem row_one_sign {n : ℕ} (C D : Triangulation n) (r s t : Fin n)
    (h1 : shear C D r s = 1) (h2 : shear C D r t = -1) : False := by
  have hI := inside_diag C r
  have hO := outside_diag C r
  have hs : (D.diag s).1 < (D.diag s).2 := by have := (D.internal s).1; omega
  have ht : (D.diag t).1 < (D.diag t).2 := by have := (D.internal t).1; omega
  exact D.compatible s t (opposite_signs_cross hI.1 hI.2.1 hO.1 hs ht h1 h2)

theorem exists_row_signs {n : ℕ} (C D : Triangulation n) :
    ∃ e : Fin n → ℤ, (∀ r, e r = 1 ∨ e r = -1) ∧ ∀ r s, shear C D r s = e r * absShear C D r s := by
  classical
  refine ⟨fun r => if ∃ s, shear C D r s = -1 then -1 else 1, fun r => ?_, fun r s => ?_⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only [absShear]
    split_ifs with h
    · obtain ⟨t, ht⟩ := h
      rcases shear_values C D r s with h | h | h
      · exact (row_one_sign C D r s t h ht).elim
      · simp [h]
      · simp [h]
    · rcases shear_values C D r s with h' | h' | h'
      · simp [h']
      · exact (h ⟨s, h'⟩).elim
      · simp [h']

/-- the sign convention does not matter: sh and |sh| give the same product, for every weight -/
theorem signed_eq_unsigned {n : ℕ} (C D : Triangulation n) (w : Edge → Edge → ℝ) :
    ((shear C D).det : ℝ) * (shWeighted C D w).det =
      ((absShear C D).det : ℝ) * (absWeighted C D w).det := by
  obtain ⟨e, he, hs⟩ := exists_row_signs C D
  have h1 : (shear C D).det = (∏ r, e r) * (absShear C D).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    ext r s
    simpa using hs r s
  have h2 : (shWeighted C D w).det = (∏ r, (e r : ℝ)) * (absWeighted C D w).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    ext r s
    simp [shWeighted, absWeighted, hs r s, mul_assoc]
  have h3 : (∏ r, (e r : ℝ)) * (∏ r, (e r : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro r _
    rcases he r with h | h <;> simp [h]
  rw [h1, h2, Int.cast_mul, Int.cast_prod]
  linear_combination ((absShear C D).det : ℝ) * (absWeighted C D w).det * h3

/-- Claim 1 of the reply: -/
theorem absShear_det_unit {n : ℕ} (C D : Triangulation n) :
    (absShear C D).det = 1 ∨ (absShear C D).det = -1 := by
  obtain ⟨e, he, hs⟩ := exists_row_signs C D
  have h1 : (shear C D).det = (∏ r, e r) * (absShear C D).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    ext r s
    simpa using hs r s
  have hu : IsUnit (shear C D).det := by
    rw [Int.isUnit_iff]
    exact shear_det_unit n C D
  rw [h1] at hu
  exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right hu)

/-! ## The two positions -/

theorem det_scale {n : ℕ} (u v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.det (fun r s => u r * (v s * M r s) : Matrix (Fin n) (Fin n) ℝ) =
      (∏ r, u r) * ((∏ s, v s) * M.det) := by
  rw [← Matrix.det_mul_row, ← Matrix.det_mul_column]
  rfl

theorem scaled_pos {n : ℕ} (C D : Triangulation n) (w w' : Edge → Edge → ℝ)
    (u v : Fin n → ℝ) (hu : ∀ r, 0 < u r) (hv : ∀ s, 0 < v s)
    (h : ∀ r s, w (C.diag r) (D.diag s) = u r * (v s * w' (C.diag r) (D.diag s)))
    (hpos : 0 < ((absShear C D).det : ℝ) * (absWeighted C D w).det) :
    0 < ((absShear C D).det : ℝ) * (absWeighted C D w').det := by
  have h1 : (absWeighted C D w).det = (∏ r, u r) * ((∏ s, v s) * (absWeighted C D w').det) := by
    rw [← det_scale]
    congr 1
    ext r s
    simp only [absWeighted, h r s]
    ring
  have hU : 0 < ∏ r, u r := Finset.prod_pos fun r _ => hu r
  have hV : 0 < ∏ s, v s := Finset.prod_pos fun s _ => hv s
  rw [h1] at hpos
  have h2 : ((absShear C D).det : ℝ) * ((∏ r, u r) * ((∏ s, v s) * (absWeighted C D w').det)) =
      ((∏ r, u r) * (∏ s, v s)) * (((absShear C D).det : ℝ) * (absWeighted C D w').det) := by ring
  rw [h2] at hpos
  exact (pos_iff_pos_of_mul_pos hpos).mp (mul_pos hU hV)

theorem merged_lt {n : ℕ} {p q : ℕ → ℝ} (h : Alternating (n+2) p q) {i j : ℕ} (hij : i < j)
    (hj : j < 2 * (n+3)) :
    (if i % 2 = 0 then p (i/2) else q (i/2)) < (if j % 2 = 0 then p (j/2) else q (j/2)) := by
  split_ifs with h1 h2 h2
  · exact (h.p_lt_q (j := i/2) (k := j/2 - 1) (by omega) (by omega)).trans
      (h.q_lt_p (by omega) (by omega))
  · exact h.p_lt_q (by omega) (by omega)
  · exact h.q_lt_p (by omega) (by omega)
  · exact (h.q_lt_p (j := i/2) (k := j/2) (by omega) (by omega)).trans (h.1 _ (by omega))

theorem parabola_convex {n : ℕ} {p q : ℕ → ℝ} (h : Alternating (n+2) p q) :
    StrictAltConvex n (fun x => (p x, p x ^ 2)) (fun x => (q x, q x ^ 2)) := by
  intro i j k hij hjk hk
  have h1 := merged_lt h hij (by omega)
  have h2 := merged_lt h hjk hk
  have hm : ∀ t, merged (fun x => (p x, p x ^ 2)) (fun x => (q x, q x ^ 2)) t =
      ((if t % 2 = 0 then p (t/2) else q (t/2)), (if t % 2 = 0 then p (t/2) else q (t/2)) ^ 2) := by
    intro t
    unfold merged
    split_ifs <;> rfl
  rw [hm i, hm j, hm k]
  generalize (if i % 2 = 0 then p (i/2) else q (i/2)) = x at *
  generalize (if j % 2 = 0 then p (j/2) else q (j/2)) = y at *
  generalize (if k % 2 = 0 then p (k/2) else q (k/2)) = z at *
  have : orient (x, x^2) (y, y^2) (z, z^2) = (y - x) * ((z - x) * (z - y)) := by
    simp only [orient]; ring
  rw [this]
  exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))

theorem area_gives_parabola (H : AREA) : AREA_PAR := by
  intro n C D p q hpq
  have h0 := H n C D _ _ (parabola_convex hpq)
  have h1 := scaled_pos C D _ (distSum p q)
    (fun r => p (C.diag r).2 - p (C.diag r).1) (fun s => q (D.diag s).2 - q (D.diag s).1)
    (fun r => by
      have h := C.internal r
      unfold Internal at h
      exact sub_pos.mpr ((hpq.p_lt_q (j := (C.diag r).1) (k := (C.diag r).2 - 1) (by omega) (by omega)).trans
        (hpq.q_lt_p (by omega) (by omega))))
    (fun s => by
      have h := D.internal s
      unfold Internal at h
      exact sub_pos.mpr ((hpq.q_lt_p (j := (D.diag s).1) (k := (D.diag s).2) (by omega) (by omega)).trans
        (hpq.1 _ (by omega))))
    (fun r s => by
      have h := C.internal r
      have h' := D.internal s
      unfold Internal at h h'
      have hx : 0 < p (C.diag r).2 - p (C.diag r).1 :=
        sub_pos.mpr ((hpq.p_lt_q (j := (C.diag r).1) (k := (C.diag r).2 - 1) (by omega) (by omega)).trans
          (hpq.q_lt_p (by omega) (by omega)))
      have hy : 0 < q (D.diag s).2 - q (D.diag s).1 :=
        sub_pos.mpr ((hpq.q_lt_p (j := (D.diag s).1) (k := (D.diag s).2) (by omega) (by omega)).trans
          (hpq.1 _ (by omega)))
      simp only [areaW, distSum]
      rw [← abs_of_pos hx, ← abs_of_pos hy, ← abs_mul, ← abs_mul, abs_of_pos hx, abs_of_pos hy]
      congr 1
      ring) h0
  rw [← signed_eq_unsigned] at h1
  have hw : shWeighted C D (distSum p q) = weighted C D p q := rfl
  rw [hw] at h1
  unfold signedDELTA DELTA
  rcases shear_det_unit n C D with h | h <;> rw [h] at h1 ⊢ <;> simpa using h1

end EarLimit

-- ===== part B (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## The regular 2L-gon -/

noncomputable def circ (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)

theorem circ_orient (a b c : ℝ) :
    orient (circ (2*a)) (circ (2*b)) (circ (2*c)) =
      4 * (Real.sin (b-a) * (Real.sin (c-b) * Real.sin (c-a))) := by
  simp only [orient, circ, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  have hc := Real.sin_sq_add_cos_sq c
  have ha' : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by linarith
  have hb' : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by linarith
  have hc' : Real.sin c ^ 2 = 1 - Real.cos c ^ 2 := by linarith
  ring_nf
  simp only [ha', hb', hc']
  ring

theorem circ_cross (a b c d : ℝ) :
    ((circ (2*b)).1 - (circ (2*a)).1) * ((circ (2*d)).2 - (circ (2*c)).2)
      - ((circ (2*b)).2 - (circ (2*a)).2) * ((circ (2*d)).1 - (circ (2*c)).1) =
      4 * (Real.sin (b-a) * (Real.sin (d-c) * Real.sin (c+d-a-b))) := by
  have h1 : Real.cos (2*b) - Real.cos (2*a) = -2 * Real.sin (a+b) * Real.sin (b-a) := by
    rw [Real.cos_sub_cos]; ring_nf
  have h2 : Real.sin (2*b) - Real.sin (2*a) = 2 * Real.sin (b-a) * Real.cos (a+b) := by
    rw [Real.sin_sub_sin]; ring_nf
  have h3 : Real.cos (2*d) - Real.cos (2*c) = -2 * Real.sin (c+d) * Real.sin (d-c) := by
    rw [Real.cos_sub_cos]; ring_nf
  have h4 : Real.sin (2*d) - Real.sin (2*c) = 2 * Real.sin (d-c) * Real.cos (c+d) := by
    rw [Real.sin_sub_sin]; ring_nf
  have h5 : Real.sin (c+d-a-b) = Real.sin (c+d) * Real.cos (a+b) - Real.cos (c+d) * Real.sin (a+b) := by
    rw [show c+d-a-b = (c+d) - (a+b) by ring, Real.sin_sub]
  simp only [circ]
  rw [h1, h2, h3, h4, h5]
  ring

/-- the half angle pi m / (2L) of the m-th point -/
noncomputable def hang (n m : ℕ) : ℝ := Real.pi * m / (2 * ((n:ℝ)+3))

noncomputable def regP (n x : ℕ) : ℝ × ℝ := circ (2 * hang n (2*x))
noncomputable def regQ (n x : ℕ) : ℝ × ℝ := circ (2 * hang n (2*x+1))

theorem merged_reg (n k : ℕ) : merged (regP n) (regQ n) k = circ (2 * hang n k) := by
  unfold merged regP regQ
  split_ifs with h
  · rw [show 2 * (k/2) = k by omega]
  · rw [show 2 * (k/2) + 1 = k by omega]

theorem hang_sin_pos {n i j : ℕ} (hij : i < j) (hj : j < 2*(n+3)) :
    0 < Real.sin (hang n j - hang n i) := by
  have hL : (0:ℝ) < 2 * ((n:ℝ)+3) := by positivity
  have h1 : (i:ℝ) < j := by exact_mod_cast hij
  have h2 : (j:ℝ) < 2 * ((n:ℝ)+3) := by exact_mod_cast hj
  have h3 : hang n j - hang n i = Real.pi * (((j:ℝ) - i) / (2 * ((n:ℝ)+3))) := by
    unfold hang; ring
  have h4 : 0 < ((j:ℝ) - i) / (2 * ((n:ℝ)+3)) := div_pos (by linarith) hL
  have h5 : ((j:ℝ) - i) / (2 * ((n:ℝ)+3)) < 1 := by
    rw [div_lt_one hL]
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  rw [h3]
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos Real.pi_pos h4
  · nlinarith [Real.pi_pos]

theorem regular_convex (n : ℕ) : StrictAltConvex n (regP n) (regQ n) := by
  intro i j k hij hjk hk
  rw [merged_reg, merged_reg, merged_reg, circ_orient]
  exact mul_pos (by norm_num) (mul_pos (hang_sin_pos hij (by omega))
    (mul_pos (hang_sin_pos hjk hk) (hang_sin_pos (by omega) hk)))

/-- |sin(pi k / L)| = sin(pi (k mod L) / L) -/
theorem abs_sin_emod (n : ℕ) (k : ℤ) :
    |Real.sin (Real.pi * (k:ℝ) / ((n:ℝ)+3))| =
      Real.sin (Real.pi * ((k % ((n:ℤ)+3) : ℤ) : ℝ) / ((n:ℝ)+3)) := by
  have hL : (0:ℝ) < (n:ℝ)+3 := by positivity
  have hLz : (0:ℤ) < (n:ℤ)+3 := by positivity
  have h0 := Int.emod_nonneg k (ne_of_gt hLz)
  have h1 := Int.emod_lt_of_pos k hLz
  have hk : (k:ℝ) = ((k % ((n:ℤ)+3) : ℤ) : ℝ) + ((n:ℝ)+3) * ((k / ((n:ℤ)+3) : ℤ) : ℝ) := by
    have := Int.emod_add_mul_ediv k ((n:ℤ)+3)
    exact_mod_cast this.symm
  set r := k % ((n:ℤ)+3) with hr
  set m := k / ((n:ℤ)+3) with hm
  have h2 : Real.pi * (k:ℝ) / ((n:ℝ)+3) = Real.pi * (r:ℝ) / ((n:ℝ)+3) + m * Real.pi := by
    rw [hk]; field_simp
  have h3 : 0 ≤ Real.sin (Real.pi * (r:ℝ) / ((n:ℝ)+3)) := by
    have hr0 : (0:ℝ) ≤ r := by exact_mod_cast h0
    have hr1 : (r:ℝ) ≤ (n:ℝ)+3 := by exact_mod_cast h1.le
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ hL]
      exact mul_le_mul_of_nonneg_left hr1 Real.pi_pos.le
  rw [h2, Real.sin_add_int_mul_pi, abs_mul, abs_of_nonneg h3]
  rcases Int.even_or_odd m with he | ho
  · simp [he.neg_one_zpow]
  · simp [ho.neg_one_zpow]

theorem area_gives_regular (H : AREA) : AREA_REG := by
  intro n C D
  have hC : ∀ r, 0 < Real.sin (hang n (2*(C.diag r).2) - hang n (2*(C.diag r).1)) := fun r => by
    have h := C.internal r
    unfold Internal at h
    exact hang_sin_pos (by omega) (by omega)
  have hD : ∀ s, 0 < Real.sin (hang n (2*(D.diag s).2+1) - hang n (2*(D.diag s).1+1)) := fun s => by
    have h := D.internal s
    unfold Internal at h
    exact hang_sin_pos (by omega) (by omega)
  have h1 := scaled_pos C D _ (regW n)
    (fun r => 4 * Real.sin (hang n (2*(C.diag r).2) - hang n (2*(C.diag r).1)))
    (fun s => Real.sin (hang n (2*(D.diag s).2+1) - hang n (2*(D.diag s).1+1)))
    (fun r => mul_pos (by norm_num) (hC r)) hD
    (fun r s => by
      have hE : hang n (2*(D.diag s).1+1) + hang n (2*(D.diag s).2+1) - hang n (2*(C.diag r).1)
          - hang n (2*(C.diag r).2) = Real.pi * ((stepE (C.diag r) (D.diag s) : ℤ):ℝ) / ((n:ℝ)+3) := by
        have hL : ((n:ℝ)+3) ≠ 0 := by positivity
        unfold hang stepE
        push_cast
        field_simp
        ring
      simp only [areaW, regP, regQ]
      rw [circ_cross, hE, abs_mul, abs_mul, abs_mul, abs_sin_emod, abs_of_pos (hC r), abs_of_pos (hD s)]
      simp only [regW]
      norm_num
      ring) (H n C D _ _ (regular_convex n))
  rwa [← signed_eq_unsigned] at h1

end EarLimit

-- ===== part C (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## Step 1 of the reply: interlaced triangles give a bijection -/

/-- a < b < c are the vertices of a triangle of T -/
def Triangulation.Tri {n : ℕ} (T : Triangulation n) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ T.Has (t.1, t.2.1) ∧ T.Has (t.2.1, t.2.2) ∧ T.Has (t.1, t.2.2)

/-- the P triangle s and the Q triangle t alternate on the circle P_0, Q_0, P_1, Q_1, ... -/
def Interlaced (s t : ℕ × ℕ × ℕ) : Prop :=
  (s.1 ≤ t.1 ∧ t.1 < s.2.1 ∧ s.2.1 ≤ t.2.1 ∧ t.2.1 < s.2.2 ∧ s.2.2 ≤ t.2.2) ∨
  (t.1 < s.1 ∧ s.1 ≤ t.2.1 ∧ t.2.1 < s.2.1 ∧ s.2.1 ≤ t.2.2 ∧ t.2.2 < s.2.2)

theorem has_edge_of_le {n : ℕ} {T : Triangulation n} {a b : ℕ} (h : a ≤ b) (hE : T.Has (edge a b)) :
    T.Has (a,b) := by rwa [edge_of_le h] at hE

theorem has_edge_of_ge {n : ℕ} {T : Triangulation n} {a b : ℕ} (h : b ≤ a) (hE : T.Has (edge a b)) :
    T.Has (b,a) := by rwa [edge_of_ge h] at hE

/-- a minimal edge with a property that needs length 2 and holds for the root has an inner triangle whose
two short sides do not have the property -/
theorem exists_split {n : ℕ} (T : Triangulation n) (F : ℕ → ℕ → Prop) (hroot : F 0 (n+2))
    (hlong : ∀ a b, F a b → a + 1 < b) :
    ∃ a u b, a < u ∧ u < b ∧ T.Has (a,u) ∧ T.Has (u,b) ∧ T.Has (a,b) ∧ F a b ∧ ¬ F a u ∧ ¬ F u b := by
  classical
  have hex : ∃ d, ∃ a b, b = a + d ∧ T.Has (a,b) ∧ F a b := ⟨n+2, 0, n+2, by omega, T.root, hroot⟩
  obtain ⟨a, b, hd, hab, hF⟩ := Nat.find_spec hex
  have hmin : ∀ x y, T.Has (x,y) → F x y → b ≤ a + (y - x) := by
    intro x y hxy hxF
    have hlt := (T.has_order hxy).1
    have : Nat.find hex ≤ y - x := Nat.find_min' hex ⟨x, y, by simp only at hlt; omega, hxy, hxF⟩
    omega
  obtain ⟨u, hau, hub, _, _, _, h1, h2⟩ := T.exists_inside hab (hlong a b hF)
  have h1' := has_edge_of_le hau.le h1
  have h2' := has_edge_of_ge hub.le h2
  refine ⟨a, u, b, hau, hub, h1', h2', hab, hF, fun h => ?_, fun h => ?_⟩
  · have := hmin _ _ h1' h; omega
  · have := hmin _ _ h2' h; omega

theorem exists_interlaced_Q {n : ℕ} (D : Triangulation n) {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hk : k ≤ n+2) : ∃ t, D.Tri t ∧ Interlaced (i,j,k) t := by
  obtain ⟨a, u, b, hau, hub, h1, h2, h3, hF, hn1, hn2⟩ :=
    exists_split D (fun a b => (a < i ∧ j ≤ b) ∨ (a < j ∧ k ≤ b)) (by omega) (by intro a b h; omega)
  refine ⟨(a,u,b), ⟨hau, hub, h1, h2, h3⟩, ?_⟩
  simp only [Interlaced]
  omega

theorem exists_interlaced_P {n : ℕ} (C : Triangulation n) {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hc : c ≤ n+2) : ∃ s, C.Tri s ∧ Interlaced s (a,b,c) := by
  obtain ⟨x, z, y, hxz, hzy, h1, h2, h3, hF, hn1, hn2⟩ :=
    exists_split C (fun x y => (x ≤ a ∧ b < y) ∨ (x ≤ b ∧ c < y)) (by omega) (by intro a b h; omega)
  refine ⟨(x,z,y), ⟨hxz, hzy, h1, h2, h3⟩, ?_⟩
  simp only [Interlaced]
  omega

theorem interlaced_unique_Q {n : ℕ} (D : Triangulation n) {s t t' : ℕ × ℕ × ℕ}
    (ht : D.Tri t) (ht' : D.Tri t') (h : Interlaced s t) (h' : Interlaced s t') : t = t' := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := t'
  obtain ⟨i, j, k⟩ := s
  obtain ⟨h1, h2, hab, hbc, hac⟩ := ht
  obtain ⟨h1', h2', hab', hbc', hac'⟩ := ht'
  have c1 := D.has_compatible hab hac'
  have c2 := D.has_compatible hab' hac
  have c3 := D.has_compatible hbc hab'
  have c4 := D.has_compatible hbc' hab
  have c5 := D.has_compatible hac hbc'
  have c6 := D.has_compatible hac' hbc
  have c7 := D.has_compatible hac hac'
  simp only [Cross, Interlaced] at *
  have ha : a = a' := by omega
  have hb : b = b' := by omega
  have hc : c = c' := by omega
  rw [ha, hb, hc]

theorem interlaced_unique_P {n : ℕ} (C : Triangulation n) {s s' t : ℕ × ℕ × ℕ}
    (ht : C.Tri s) (ht' : C.Tri s') (h : Interlaced s t) (h' : Interlaced s' t) : s = s' := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := s'
  obtain ⟨i, j, k⟩ := t
  obtain ⟨h1, h2, hab, hbc, hac⟩ := ht
  obtain ⟨h1', h2', hab', hbc', hac'⟩ := ht'
  have c1 := C.has_compatible hab hac'
  have c2 := C.has_compatible hab' hac
  have c3 := C.has_compatible hbc hab'
  have c4 := C.has_compatible hbc' hab
  have c5 := C.has_compatible hac hbc'
  have c6 := C.has_compatible hac' hbc
  have c7 := C.has_compatible hac hac'
  simp only [Cross, Interlaced] at *
  have ha : a = a' := by omega
  have hb : b = b' := by omega
  have hc : c = c' := by omega
  rw [ha, hb, hc]

theorem Triangulation.Tri.le {n : ℕ} {T : Triangulation n} {t : ℕ × ℕ × ℕ} (h : T.Tri t) :
    t.2.2 ≤ n+2 := (T.has_order h.2.2.2.1).2

/-- Step 1 of the reply: for every pair of triangulations, interlacing is a bijection between the triangles
of C and the triangles of D. -/
theorem interlaced_bijection {n : ℕ} (C D : Triangulation n) :
    ∃ f : {s // C.Tri s} ≃ {t // D.Tri t},
      ∀ (s : {s // C.Tri s}) (t : {t // D.Tri t}), Interlaced s.1 t.1 ↔ f s = t := by
  classical
  have hQ : ∀ s : {s // C.Tri s}, ∃ t : {t // D.Tri t}, Interlaced s.1 t.1 := fun s => by
    obtain ⟨t, ht, h⟩ := exists_interlaced_Q D s.2.1 s.2.2.1 s.2.le
    exact ⟨⟨t, ht⟩, h⟩
  have hP : ∀ t : {t // D.Tri t}, ∃ s : {s // C.Tri s}, Interlaced s.1 t.1 := fun t => by
    obtain ⟨s, hs, h⟩ := exists_interlaced_P C t.2.1 t.2.2.1 t.2.le
    exact ⟨⟨s, hs⟩, h⟩
  choose f hf using hQ
  choose g hg using hP
  refine ⟨⟨f, g, fun s => ?_, fun t => ?_⟩, fun s t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Subtype.ext (interlaced_unique_P C (g (f s)).2 s.2 (hg (f s)) (hf s))
  · exact Subtype.ext (interlaced_unique_Q D (f (g t)).2 t.2 (hf (g t)) (hg t))
  · exact Subtype.ext (interlaced_unique_Q D (f s).2 t.2 (hf s) h)
  · have h' : f s = t := h
    rw [← h']; exact hf s

/-! ## Step 8: the local contraction on a quadrilateral cell -/

theorem quad_contraction {x y N₁ N₂ : ℝ} (hx : 1 < x) (hy : 1 < y) :
    |N₁| + |N₂| ≤ |x * N₁ + (y-1) * N₂| + |(x-1) * N₁ + y * N₂| := by
  set F₁ := x * N₁ + (y-1) * N₂ with h1
  set F₂ := (x-1) * N₁ + y * N₂ with h2
  have hd : 0 < x + y - 1 := by linarith
  have e1 : (x+y-1) * N₁ = y * F₁ - (y-1) * F₂ := by rw [h1, h2]; ring
  have e2 : (x+y-1) * N₂ = x * F₂ - (x-1) * F₁ := by rw [h1, h2]; ring
  have b1 : (x+y-1) * |N₁| ≤ y * |F₁| + (y-1) * |F₂| := by
    rw [← abs_of_pos hd, ← abs_mul, e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < y), abs_of_pos (by linarith : (0:ℝ) < y-1)]
  have b2 : (x+y-1) * |N₂| ≤ x * |F₂| + (x-1) * |F₁| := by
    rw [← abs_of_pos hd, ← abs_mul, e2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < x), abs_of_pos (by linarith : (0:ℝ) < x-1)]
  have : (x+y-1) * (|N₁| + |N₂|) ≤ (x+y-1) * (|F₁| + |F₂|) := by nlinarith
  exact le_of_mul_le_mul_left this hd

/-! ## Step 17: the determinant identity modulo 4 -/

theorem prod_one_add_mod4 {ι : Type*} (S : Finset ι) (g : ι → ℤ) (hg : ∀ i ∈ S, (2:ℤ) ∣ g i) :
    (4:ℤ) ∣ (∏ i ∈ S, (1 + g i)) - (1 + ∑ i ∈ S, g i) ∧ (2:ℤ) ∣ ∑ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    obtain ⟨w, hw⟩ := hg a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨⟨u + 2*w*u + w*v, ?_⟩, ⟨w + v, by rw [hw, hv]; ring⟩⟩
    have : ∏ i ∈ S, (1 + g i) = 1 + 2*v + 4*u := by rw [← hv]; linarith
    rw [this, hv, hw]; ring

theorem unit_eq_of_mod4 {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (h : (4:ℤ) ∣ x - y) :
    x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | (exfalso; revert h; decide)

/-- Step 17: U and V = U o chi integral with determinant 1 or -1, U' the inverse of U, every product
U_ab U'_ba in {0,1,-1}, chi a sign: det V = det U * product of chi_ab over the mutual pairs. -/
theorem det_sign_change {n : ℕ} (U U' χ : Matrix (Fin n) (Fin n) ℤ) (hinv : U * U' = 1)
    (hU : U.det = 1 ∨ U.det = -1)
    (hV : (Matrix.of fun a b => U a b * χ a b).det = 1 ∨ (Matrix.of fun a b => U a b * χ a b).det = -1)
    (hχ : ∀ a b, χ a b = 1 ∨ χ a b = -1)
    (hc : ∀ a b, U a b * U' b a = 0 ∨ U a b * U' b a = 1 ∨ U a b * U' b a = -1) :
    (Matrix.of fun a b => U a b * χ a b).det =
      U.det * ∏ p : Fin n × Fin n, (if U p.1 p.2 * U' p.2 p.1 = 0 then 1 else χ p.1 p.2) := by
  classical
  set V : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => U a b * χ a b with hVd
  set H : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => if χ a b = -1 then U a b else 0 with hH
  have hinv' : U' * U = 1 := mul_eq_one_comm.mp hinv
  have hV2 : V = U * (1 + (-2:ℤ) • (U' * H)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    ext a b
    rcases hχ a b with h | h <;> simp [hVd, hH, h]
    ring
  have htr : Matrix.trace (U' * H) =
      ∑ p : Fin n × Fin n, (if χ p.1 p.2 = -1 then U p.1 p.2 * U' p.2 p.1 else 0) := by
    rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hH, Matrix.of_apply]
    split_ifs <;> ring
  set P := ∏ p : Fin n × Fin n, (if U p.1 p.2 * U' p.2 p.1 = 0 then 1 else χ p.1 p.2) with hP
  have hPu : P = 1 ∨ P = -1 := by
    rw [← Int.isUnit_iff, hP]
    apply IsUnit.prod_univ_iff.mpr
    intro p
    split_ifs
    · exact isUnit_one
    · exact Int.isUnit_iff.mpr (hχ _ _)
  let g : Fin n × Fin n → ℤ := fun p => (if U p.1 p.2 * U' p.2 p.1 = 0 then 1 else χ p.1 p.2) - 1
  have hg2 : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (2:ℤ) ∣ g p := by
    intro p _
    simp only [g]
    split_ifs
    · simp
    · rcases hχ p.1 p.2 with h | h <;> rw [h] <;> norm_num
  have h1 := (prod_one_add_mod4 Finset.univ g hg2).1
  have h1' : (∏ i, (1 + g i)) = P := by
    rw [hP]; refine Finset.prod_congr rfl fun p _ => ?_
    simp only [g]; ring
  rw [h1'] at h1
  have h2 : (4:ℤ) ∣ (1 + (-2:ℤ) • (U' * H)).det - (1 + Matrix.trace (U' * H) * (-2)) := by
    rw [Matrix.det_one_add_smul]
    have key : ∀ t E : ℤ, (4:ℤ) ∣ 1 + t * (-2) + E * (-2)^2 - (1 + t * (-2)) := fun t E => ⟨E, by ring⟩
    exact key _ _
  have h3 : (4:ℤ) ∣ (∑ p, g p) - Matrix.trace (U' * H) * (-2) := by
    rw [htr, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun p _ => ?_
    simp only [g]
    rcases hχ p.1 p.2 with h | h <;> rcases hc p.1 p.2 with h' | h' | h' <;> rw [h, h'] <;> norm_num
  have h4 : (4:ℤ) ∣ (1 + (-2:ℤ) • (U' * H)).det - P := by
    have := dvd_sub (dvd_sub h2 h1) h3
    have h5 := dvd_add h2 (dvd_neg.mpr (dvd_add h1 h3))
    convert h5 using 1
    ring
  have hdet : V.det = U.det * (1 + (-2:ℤ) • (U' * H)).det := by rw [hV2, Matrix.det_mul]
  have hWu : (1 + (-2:ℤ) • (U' * H)).det = 1 ∨ (1 + (-2:ℤ) • (U' * H)).det = -1 := by
    rw [← Int.isUnit_iff]
    apply isUnit_of_mul_isUnit_right (x := U.det)
    rw [← hdet]
    exact Int.isUnit_iff.mpr hV
  rw [hdet, unit_eq_of_mod4 hWu hPu h4]

end EarLimit

-- ===== part D (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## Plane geometry of one quadrilateral cell -/

/-- cross product -/
def cr (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- |v x e| times the part of the chord e = (a,b) that lies between the lines gh and gk
(absolute form, symmetric in a,b and in h,k) -/
noncomputable def seg (v a b g h k : ℝ × ℝ) : ℝ :=
  |cr v (b - a)| * (|orient a b g| * |orient g h k| / (|cr (b - a) (h - g)| * |cr (b - a) (k - g)|))

theorem seg_nonneg (v a b g h k : ℝ × ℝ) : 0 ≤ seg v a b g h k := by
  unfold seg; positivity

theorem seg_swap_e (v a b g h k : ℝ × ℝ) : seg v a b g h k = seg v b a g h k := by
  have h1 : cr v (b - a) = - cr v (a - b) := by simp [cr]; ring
  have h2 : orient a b g = - orient b a g := by simp [orient]; ring
  have h3 : ∀ w, cr (b - a) w = - cr (a - b) w := by intro w; simp [cr]; ring
  unfold seg
  rw [h1, h2, h3, h3, abs_neg, abs_neg, abs_neg, abs_neg]

theorem seg_swap_h (v a b g h k : ℝ × ℝ) : seg v a b g h k = seg v a b g k h := by
  have h1 : orient g h k = - orient g k h := by simp [orient]; ring
  unfold seg
  rw [h1, abs_neg, mul_comm |cr (b - a) (h - g)|]

theorem cell_abstract {p p' p'' q q' q'' v : ℝ × ℝ} {t1 t2 s1 s2 α1 α2 β1 β2 : ℝ}
    (hO : p + t1 • (p' - p) = q + α1 • (q' - q)) (hX : p + t2 • (p' - p) = q + β1 • (q'' - q))
    (hY : p + s1 • (p'' - p) = q + α2 • (q' - q)) (hZ : p + s2 • (p'' - p) = q + β2 • (q'' - q))
    (ht1 : 0 < t1) (ht : t1 < t2) (hs1 : 0 < s1) (hs : s1 < s2)
    (hb1 : 0 < β1) (hb : β1 < β2)
    (hne : cr (q' - q) (p' - p) ≠ 0) :
    |(t2 - t1) * cr v (p' - p)| + |(α2 - α1) * cr v (q' - q)| ≤
      |(s2 - s1) * cr v (p'' - p)| + |(β2 - β1) * cr v (q'' - q)| := by
  have key : ∀ w : ℝ × ℝ, s1 * cr w (p'' - p) = t1 * cr w (p' - p) + (α2 - α1) * cr w (q' - q) ∧
      (β2 - β1) * cr w (q'' - q) = (s2 - s1) * cr w (p'' - p) + (α2 - α1) * cr w (q' - q)
        - (t2 - t1) * cr w (p' - p) ∧
      β1 * cr w (q'' - q) = (t2 - t1) * cr w (p' - p) + α1 * cr w (q' - q) := by
    intro w
    have o1 := congrArg Prod.fst hO
    have o2 := congrArg Prod.snd hO
    have x1 := congrArg Prod.fst hX
    have x2 := congrArg Prod.snd hX
    have y1 := congrArg Prod.fst hY
    have y2 := congrArg Prod.snd hY
    have z1 := congrArg Prod.fst hZ
    have z2 := congrArg Prod.snd hZ
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul] at o1 o2 x1 x2 y1 y2 z1 z2
    simp only [cr, Prod.fst_sub, Prod.snd_sub]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination w.1 * (y2 - o2) - w.2 * (y1 - o1)
    · linear_combination w.1 * (y2 - o2 + x2 - z2) - w.2 * (y1 - o1 + x1 - z1)
    · linear_combination w.1 * (o2 - x2) - w.2 * (o1 - x1)
  set r := t1 / (t2 - t1) with hr
  set ρ := s1 / (s2 - s1) with hρ
  have hdt : 0 < t2 - t1 := by linarith
  have hds : 0 < s2 - s1 := by linarith
  have hdb : 0 < β2 - β1 := by linarith
  have hρ0 : 0 < ρ := div_pos hs1 hds
  have ey : ∀ w : ℝ × ℝ, (s2 - s1) * cr w (p'' - p) =
      (r / ρ) * ((t2 - t1) * cr w (p' - p)) + ((1 + 1/ρ) - 1) * ((α2 - α1) * cr w (q' - q)) := by
    intro w
    have h := (key w).1
    have h1 : r * (t2 - t1) = t1 := by rw [hr]; field_simp
    have h2 : ρ * (s2 - s1) = s1 := by rw [hρ]; field_simp
    have h3 : ρ * ((s2 - s1) * cr w (p'' - p)) =
        r * ((t2 - t1) * cr w (p' - p)) + (α2 - α1) * cr w (q' - q) := by
      rw [← mul_assoc, h2, h, ← mul_assoc, h1]
    have h4 : (s2 - s1) * cr w (p'' - p) =
        (ρ * ((s2 - s1) * cr w (p'' - p))) / ρ := by field_simp
    rw [h4, h3]; field_simp; ring
  have hx : 1 < r / ρ := by
    have h1 := ey (q' - q)
    have h2 := (key (q' - q)).2.1
    have h3 := (key (q' - q)).2.2
    have h0 : cr (q' - q) (q' - q) = 0 := by simp [cr]; ring
    rw [h0] at h1 h2 h3
    set K := cr (q' - q) (p' - p)
    have h5 : β1 * ((r / ρ - 1) * ((t2 - t1) * K)) = (β2 - β1) * ((t2 - t1) * K) := by
      have : (r / ρ - 1) * ((t2 - t1) * K) = (β2 - β1) * cr (q' - q) (q'' - q) := by
        rw [h2, h1]; ring
      rw [this]
      have h3' : (t2 - t1) * K = β1 * cr (q' - q) (q'' - q) := by rw [h3]; ring
      rw [h3']; ring
    have hK : (t2 - t1) * K ≠ 0 := mul_ne_zero hdt.ne' hne
    have h6 : β1 * (r / ρ - 1) = β2 - β1 := by
      apply mul_right_cancel₀ hK
      rw [← h5]; ring
    have h7 : 0 < β1 * (r / ρ - 1) := by rw [h6]; exact hdb
    have h8 : 0 < r / ρ - 1 := (pos_iff_pos_of_mul_pos h7).mp hb1
    linarith
  have hy : 1 < 1 + 1/ρ := by
    have : 0 < 1/ρ := by positivity
    linarith
  have hfin := quad_contraction (N₁ := (t2 - t1) * cr v (p' - p)) (N₂ := (α2 - α1) * cr v (q' - q)) hx hy
  have e1 := ey v
  have e2 : (β2 - β1) * cr v (q'' - q) =
      (r / ρ - 1) * ((t2 - t1) * cr v (p' - p)) + (1 + 1/ρ) * ((α2 - α1) * cr v (q' - q)) := by
    rw [(key v).2.1, e1]; ring
  rw [e1, e2]
  exact hfin

/-- parameter on the chord (a,b) of its crossing with the line gh -/
noncomputable def tau (a b g h : ℝ × ℝ) : ℝ := cr (g - a) (h - g) / cr (b - a) (h - g)

theorem tau_point {a b g h : ℝ × ℝ} (hne : cr (b - a) (h - g) ≠ 0) :
    a + tau a b g h • (b - a) = g + tau g h a b • (h - g) := by
  have e2 : tau g h a b = cr (g - a) (b - a) / cr (b - a) (h - g) := by
    unfold tau
    have h1 : cr (a - g) (b - a) = - cr (g - a) (b - a) := by simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
    have h2 : cr (h - g) (b - a) = - cr (b - a) (h - g) := by simp only [cr]; ring
    rw [h1, h2, neg_div_neg_eq]
  rw [e2]
  unfold tau
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = cr (b - a) (h - g) := ⟨_, rfl⟩
  rw [← hΔ] at hne ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    rw [hΔ]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    rw [hΔ]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring

theorem tau_sub {a b g h k : ℝ × ℝ} (h1 : cr (b - a) (h - g) ≠ 0) (h2 : cr (b - a) (k - g) ≠ 0) :
    tau a b g k - tau a b g h =
      orient a b g * orient g h k / (cr (b - a) (h - g) * cr (b - a) (k - g)) := by
  unfold tau
  rw [div_sub_div _ _ h2 h1]
  congr 1
  · simp only [cr, orient, Prod.fst_sub, Prod.snd_sub]
    ring
  · ring

theorem seg_eq_tau {v a b g h k : ℝ × ℝ} (h1 : cr (b - a) (h - g) ≠ 0) (h2 : cr (b - a) (k - g) ≠ 0) :
    seg v a b g h k = |(tau a b g k - tau a b g h) * cr v (b - a)| := by
  rw [tau_sub h1 h2, abs_mul, abs_div, abs_mul, abs_mul]
  unfold seg
  ring

/-- the cell inequality: p, q, p', p'', q'', q' in counterclockwise convex position -/
theorem cell_ineq {p q p' p'' q'' q' v : ℝ × ℝ}
    (o1 : 0 < orient p q p') (o2 : 0 < orient p q p'') (o3 : 0 < orient p q q'') (o4 : 0 < orient p q q')
    (o5 : 0 < orient p p' p'') (o6 : 0 < orient p p' q'') (o7 : 0 < orient p p' q')
    (o8 : 0 < orient p p'' q'') (o9 : 0 < orient p p'' q')
    (o11 : 0 < orient q q'' q') :
    seg v p p' q q' q'' + seg v q q' p p' p'' ≤ seg v p p'' q q' q'' + seg v q q'' p p' p'' := by
  have dA : ∀ x y : ℝ × ℝ, cr (x - p) (y - q) = orient p q x + orient p x y := by
    intro x y; simp only [cr, orient, Prod.fst_sub, Prod.snd_sub]; ring
  have dB : ∀ x y : ℝ × ℝ, cr (y - q) (x - p) = - (orient p q x + orient p x y) := by
    intro x y; simp only [cr, orient, Prod.fst_sub, Prod.snd_sub]; ring
  have d1 : 0 < cr (p' - p) (q' - q) := by rw [dA]; linarith
  have d2 : 0 < cr (p' - p) (q'' - q) := by rw [dA]; linarith
  have d3 : 0 < cr (p'' - p) (q' - q) := by rw [dA]; linarith
  have d4 : 0 < cr (p'' - p) (q'' - q) := by rw [dA]; linarith
  have e1 : cr (q' - q) (p' - p) < 0 := by rw [dB]; linarith
  have e2 : cr (q'' - q) (p' - p) < 0 := by rw [dB]; linarith
  have e3 : cr (q' - q) (p'' - p) < 0 := by rw [dB]; linarith
  have e4 : cr (q'' - q) (p'' - p) < 0 := by rw [dB]; linarith
  have n1 : ∀ x : ℝ × ℝ, cr (q - p) (x - q) = orient p q x := by
    intro x; simp only [cr, orient, Prod.fst_sub, Prod.snd_sub]; ring
  have n2 : ∀ x : ℝ × ℝ, cr (p - q) (x - p) = - orient p q x := by
    intro x; simp only [cr, orient, Prod.fst_sub, Prod.snd_sub]; ring
  have m1 : ∀ x : ℝ × ℝ, orient p x q = - orient p q x := by
    intro x; simp only [orient]; ring
  have m2 : ∀ x : ℝ × ℝ, orient q x p = orient p q x := by
    intro x; simp only [orient]; ring
  have m3 : orient q q' q'' = - orient q q'' q' := by simp only [orient]; ring
  rw [seg_eq_tau d1.ne' d2.ne', seg_eq_tau e1.ne e3.ne, seg_eq_tau d3.ne' d4.ne', seg_eq_tau e2.ne e4.ne]
  apply cell_abstract (tau_point d1.ne') (tau_point d2.ne') (tau_point d3.ne') (tau_point d4.ne')
  · unfold tau; rw [n1]; exact div_pos o4 d1
  · rw [← sub_pos, tau_sub d1.ne' d2.ne', m1, m3]
    exact div_pos (by nlinarith) (mul_pos d1 d2)
  · unfold tau; rw [n1]; exact div_pos o4 d3
  · rw [← sub_pos, tau_sub d3.ne' d4.ne', m1, m3]
    exact div_pos (by nlinarith) (mul_pos d3 d4)
  · unfold tau; rw [n2]; exact div_pos_of_neg_of_neg (by linarith) e2
  · rw [← sub_pos, tau_sub e2.ne e4.ne, m2]
    exact div_pos (mul_pos o3 o5) (mul_pos_of_neg_of_neg e2 e4)
  · exact e1.ne

end EarLimit

-- ===== part E (new) =====
namespace EarLimit

/-! ## Cells: a pair of triangles at positions of one convex point sequence -/

/-- signed length term of the chord (a,b) for the triangle t: + if exactly one vertex of t lies between a and b,
- if exactly two, 0 otherwise -/
noncomputable def oc (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) (a b : ℕ) (t : ℕ × ℕ × ℕ) : ℝ :=
  if a < t.1 ∧ t.1 < b then
    (if a < t.2.1 ∧ t.2.1 < b then
      (if a < t.2.2 ∧ t.2.2 < b then 0 else - seg v (X a) (X b) (X t.2.2) (X t.1) (X t.2.1))
    else
      (if a < t.2.2 ∧ t.2.2 < b then - seg v (X a) (X b) (X t.2.1) (X t.1) (X t.2.2)
        else seg v (X a) (X b) (X t.1) (X t.2.1) (X t.2.2)))
  else
    (if a < t.2.1 ∧ t.2.1 < b then
      (if a < t.2.2 ∧ t.2.2 < b then - seg v (X a) (X b) (X t.1) (X t.2.1) (X t.2.2)
        else seg v (X a) (X b) (X t.2.1) (X t.1) (X t.2.2))
    else
      (if a < t.2.2 ∧ t.2.2 < b then seg v (X a) (X b) (X t.2.2) (X t.1) (X t.2.1) else 0))

/-- the three sides of s against t; the long side counts from inside -/
noncomputable def EE (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) (s t : ℕ × ℕ × ℕ) : ℝ :=
  oc X v s.1 s.2.1 t + oc X v s.2.1 s.2.2 t - oc X v s.1 s.2.2 t

/-- the point sequence is strictly convex (counterclockwise) up to N -/
def Convex6 (X : ℕ → ℝ × ℝ) (N : ℕ) : Prop :=
  ∀ i j k : ℕ, i < j → j < k → k < N → 0 < orient (X i) (X j) (X k)

theorem cyc_pos {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) {i j k : ℕ}
    (hi : i < N) (hj : j < N) (hk : k < N)
    (h : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)) :
    0 < orient (X i) (X j) (X k) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hX i j k h1 h2 hk
  · have h := hX j k i h1 h2 hi
    have e : orient (X i) (X j) (X k) = orient (X j) (X k) (X i) := by simp only [orient]; ring
    rwa [e]
  · have h := hX k i j h1 h2 hj
    have e : orient (X i) (X j) (X k) = orient (X k) (X i) (X j) := by simp only [orient]; ring
    rwa [e]

theorem oc_111 (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) {a b x y z : ℕ} (hx : (a < x ∧ x < b)) (hy : (a < y ∧ y < b)) (hz : (a < z ∧ z < b)) :
    oc X v a b (x,y,z) = 0 := by
  dsimp only [oc]
  rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left hz]

theorem oc_110 (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) {a b x y z : ℕ} (hx : (a < x ∧ x < b)) (hy : (a < y ∧ y < b)) (hz : ¬ (a < z ∧ z < b)) :
    oc X v a b (x,y,z) = - seg v (X a) (X b) (X z) (X x) (X y) := by
  dsimp only [oc]
  rw [ite_eq_left hx, ite_eq_left hy, ite_eq_right hz]

theorem oc_101 (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) {a b x y z : ℕ} (hx : (a < x ∧ x < b)) (hy : ¬ (a < y ∧ y < b)) (hz : (a < z ∧ z < b)) :
    oc X v a b (x,y,z) = - seg v (X a) (X b) (X y) (X x) (X z) := by
  dsimp only [oc]
  rw [ite_eq_left hx, ite_eq_right hy, ite_eq_left hz]

theorem oc_100 (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) {a b x y z : ℕ} (hx : (a < x ∧ x < b)) (hy : ¬ (a < y ∧ y < b)) (hz : ¬ (a < z ∧ z < b)) :
    oc X v a b (x,y,z) = seg v (X a) (X b) (X x) (X y) (X z) := by
  dsimp only [oc]
  rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right hz]

theorem oc_011 (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) {a b x y z : ℕ} (hx : ¬ (a < x ∧ x < b)) (hy : (a < y ∧ y < b)) (hz : (a < z ∧ z < b)) :
    oc X v a b (x,y,z) = - seg v (X a) (X b) (X x) (X y) (X z) := by
  dsimp only [oc]
  rw [ite_eq_right hx, ite_eq_left hy, ite_eq_left hz]

theorem oc_010 (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) {a b x y z : ℕ} (hx : ¬ (a < x ∧ x < b)) (hy : (a < y ∧ y < b)) (hz : ¬ (a < z ∧ z < b)) :
    oc X v a b (x,y,z) = seg v (X a) (X b) (X y) (X x) (X z) := by
  dsimp only [oc]
  rw [ite_eq_right hx, ite_eq_left hy, ite_eq_right hz]

theorem oc_001 (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) {a b x y z : ℕ} (hx : ¬ (a < x ∧ x < b)) (hy : ¬ (a < y ∧ y < b)) (hz : (a < z ∧ z < b)) :
    oc X v a b (x,y,z) = seg v (X a) (X b) (X z) (X x) (X y) := by
  dsimp only [oc]
  rw [ite_eq_right hx, ite_eq_right hy, ite_eq_left hz]

theorem oc_000 (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) {a b x y z : ℕ} (hx : ¬ (a < x ∧ x < b)) (hy : ¬ (a < y ∧ y < b)) (hz : ¬ (a < z ∧ z < b)) :
    oc X v a b (x,y,z) = 0 := by
  dsimp only [oc]
  rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hz]

theorem cell_SSSTTT {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : s1 < s2) (h1 : s2 < s3) (h2 : s3 < t1) (h3 : t1 < t2) (h4 : t2 < t3) (hN : t3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h : (0:ℝ) ≤ 0 := le_refl _
  simp only [EE]
  rw [oc_000 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_SSTSTT {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : s1 < s2) (h1 : s2 < t1) (h2 : t1 < s3) (h3 : s3 < t2) (h4 : t2 < t3) (hN : t3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := t1) (j := s3) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := s3) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := s3) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := s3) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t3) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t3) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s1) (k := s2) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_h v (X t1) (X t2) (X s3) (X s2) (X s1)] at h
  rw [seg_swap_e v (X s3) (X s2) (X t1) (X t2) (X t3)] at h
  rw [seg_swap_h v (X t1) (X t3) (X s3) (X s2) (X s1)] at h
  rw [seg_swap_e v (X s3) (X s1) (X t1) (X t2) (X t3)] at h
  simp only [EE]
  rw [oc_000 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_100 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_100 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_001 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_001 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_SSTTST {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : s1 < s2) (h1 : s2 < t1) (h2 : t1 < t2) (h3 : t2 < s3) (h4 : s3 < t3) (hN : t3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := s3) (j := t3) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := t3) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := t3) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := t3) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s1) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s1) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s1) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s2) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s2) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t1) (k := t2) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_e v (X s3) (X s1) (X t3) (X t2) (X t1), seg_swap_h v (X s1) (X s3) (X t3) (X t2) (X t1)] at h
  rw [seg_swap_e v (X t3) (X t2) (X s3) (X s1) (X s2)] at h
  rw [seg_swap_e v (X s3) (X s2) (X t3) (X t2) (X t1), seg_swap_h v (X s2) (X s3) (X t3) (X t2) (X t1)] at h
  rw [seg_swap_e v (X t3) (X t1) (X s3) (X s1) (X s2)] at h
  simp only [EE]
  rw [oc_000 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_110 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_110 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_001 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_001 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_SSTTTS {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : s1 < s2) (h1 : s2 < t1) (h2 : t1 < t2) (h3 : t2 < t3) (h4 : t3 < s3) (hN : s3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h : (0:ℝ) ≤ 0 := le_refl _
  simp only [EE]
  rw [oc_000 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_111 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_111 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_STSSTT {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : s1 < t1) (h1 : t1 < s2) (h2 : s2 < s3) (h3 : s3 < t2) (h4 : t2 < t3) (hN : t3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := s1) (j := t1) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := t1) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := t1) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := t1) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s3) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s3) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := t3) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_h v (X s1) (X s2) (X t1) (X t3) (X t2)] at h
  rw [seg_swap_h v (X s1) (X s3) (X t1) (X t3) (X t2)] at h
  simp only [EE]
  rw [oc_100 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_100 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_011 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_011 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_STSTTS {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : s1 < t1) (h1 : t1 < s2) (h2 : s2 < t2) (h3 : t2 < t3) (h4 : t3 < s3) (hN : s3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := t1) (j := s2) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := s2) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := s2) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := s2) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t3) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t3) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s2) (j := s3) (k := s1) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_e v (X s2) (X s1) (X t1) (X t2) (X t3)] at h
  simp only [EE]
  rw [oc_100 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_011 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_111 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_010 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_010 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_STTSST {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : s1 < t1) (h1 : t1 < t2) (h2 : t2 < s2) (h3 : s2 < s3) (h4 : s3 < t3) (hN : t3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := t3) (j := s1) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := s1) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := s1) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := s1) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t1) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t1) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t1) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t2) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t2) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := s3) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_e v (X t3) (X t1) (X s1) (X s3) (X s2), seg_swap_h v (X t1) (X t3) (X s1) (X s3) (X s2)] at h
  rw [seg_swap_e v (X t3) (X t2) (X s1) (X s3) (X s2), seg_swap_h v (X t2) (X t3) (X s1) (X s3) (X s2)] at h
  simp only [EE]
  rw [oc_110 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_110 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_011 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_011 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_STTSTS {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : s1 < t1) (h1 : t1 < t2) (h2 : t2 < s2) (h3 : s2 < t3) (h4 : t3 < s3) (hN : s3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := s2) (j := t3) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s2) (j := t3) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s2) (j := t3) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s2) (j := t3) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s2) (j := s3) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s2) (j := s3) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s2) (j := s3) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s2) (j := s1) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s2) (j := s1) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t1) (k := t2) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_h v (X s2) (X s3) (X t3) (X t2) (X t1)] at h
  rw [seg_swap_e v (X t3) (X t2) (X s2) (X s3) (X s1), seg_swap_h v (X t2) (X t3) (X s2) (X s3) (X s1)] at h
  rw [seg_swap_e v (X s2) (X s1) (X t3) (X t2) (X t1), seg_swap_h v (X s1) (X s2) (X t3) (X t2) (X t1)] at h
  rw [seg_swap_e v (X t3) (X t1) (X s2) (X s3) (X s1), seg_swap_h v (X t1) (X t3) (X s2) (X s3) (X s1)] at h
  simp only [EE]
  rw [oc_110 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_001 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_111 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_010 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_010 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_STTTSS {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : s1 < t1) (h1 : t1 < t2) (h2 : t2 < t3) (h3 : t3 < s2) (h4 : s2 < s3) (hN : s3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h : (0:ℝ) ≤ 0 := le_refl _
  simp only [EE]
  rw [oc_111 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_111 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_TSSSTT {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : t1 < s1) (h1 : s1 < s2) (h2 : s2 < s3) (h3 : s3 < t2) (h4 : t2 < t3) (hN : t3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h : (0:ℝ) ≤ 0 := le_refl _
  simp only [EE]
  rw [oc_000 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_111 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_111 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_TSSTST {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : t1 < s1) (h1 : s1 < s2) (h2 : s2 < t2) (h3 : t2 < s3) (h4 : s3 < t3) (hN : t3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := t2) (j := s3) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t2) (j := s3) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t2) (j := s3) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t2) (j := s3) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t2) (j := t3) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t2) (j := t3) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t2) (j := t3) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t2) (j := t1) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t2) (j := t1) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s1) (k := s2) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_h v (X t2) (X t3) (X s3) (X s2) (X s1)] at h
  rw [seg_swap_e v (X s3) (X s2) (X t2) (X t3) (X t1), seg_swap_h v (X s2) (X s3) (X t2) (X t3) (X t1)] at h
  rw [seg_swap_e v (X t2) (X t1) (X s3) (X s2) (X s1), seg_swap_h v (X t1) (X t2) (X s3) (X s2) (X s1)] at h
  rw [seg_swap_e v (X s3) (X s1) (X t2) (X t3) (X t1), seg_swap_h v (X s1) (X s3) (X t2) (X t3) (X t1)] at h
  simp only [EE]
  rw [oc_000 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_010 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_010 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_110 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_001 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_111 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_TSSTTS {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : t1 < s1) (h1 : s1 < s2) (h2 : s2 < t2) (h3 : t2 < t3) (h4 : t3 < s3) (hN : s3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := s3) (j := t1) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := t1) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := t1) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := t1) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s1) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s1) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s1) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s2) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s2) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := t3) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_e v (X s3) (X s1) (X t1) (X t3) (X t2), seg_swap_h v (X s1) (X s3) (X t1) (X t3) (X t2)] at h
  rw [seg_swap_e v (X s3) (X s2) (X t1) (X t3) (X t2), seg_swap_h v (X s2) (X s3) (X t1) (X t3) (X t2)] at h
  simp only [EE]
  rw [oc_000 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_011 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_011 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_110 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_110 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_TSTSST {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : t1 < s1) (h1 : s1 < t2) (h2 : t2 < s2) (h3 : s2 < s3) (h4 : s3 < t3) (hN : t3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := s1) (j := t2) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := t2) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := t2) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := t2) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s3) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s3) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t2) (j := t3) (k := t1) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_e v (X t2) (X t1) (X s1) (X s2) (X s3)] at h
  simp only [EE]
  rw [oc_010 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_010 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_100 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_011 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_111 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_TSTTSS {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : t1 < s1) (h1 : s1 < t2) (h2 : t2 < t3) (h3 : t3 < s2) (h4 : s2 < s3) (hN : s3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := t1) (j := s1) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := s1) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := s1) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := s1) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := t3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t2) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t3) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t1) (j := t3) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := s3) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_h v (X t1) (X t2) (X s1) (X s3) (X s2)] at h
  rw [seg_swap_h v (X t1) (X t3) (X s1) (X s3) (X s2)] at h
  simp only [EE]
  rw [oc_011 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_011 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_100 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_100 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_TTSSST {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : t1 < t2) (h1 : t2 < s1) (h2 : s1 < s2) (h3 : s2 < s3) (h4 : s3 < t3) (hN : t3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h : (0:ℝ) ≤ 0 := le_refl _
  simp only [EE]
  rw [oc_000 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_111 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_111 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_TTSSTS {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : t1 < t2) (h1 : t2 < s1) (h2 : s1 < s2) (h3 : s2 < t3) (h4 : t3 < s3) (hN : s3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := t3) (j := s3) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := s3) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := s3) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := s3) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t1) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t1) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t1) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t2) (k := s1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t2) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s3) (j := s1) (k := s2) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_e v (X t3) (X t1) (X s3) (X s2) (X s1), seg_swap_h v (X t1) (X t3) (X s3) (X s2) (X s1)] at h
  rw [seg_swap_e v (X s3) (X s2) (X t3) (X t1) (X t2)] at h
  rw [seg_swap_e v (X t3) (X t2) (X s3) (X s2) (X s1), seg_swap_h v (X t2) (X t3) (X s3) (X s2) (X s1)] at h
  rw [seg_swap_e v (X s3) (X s1) (X t3) (X t1) (X t2)] at h
  simp only [EE]
  rw [oc_000 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_001 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_001 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_110 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_110 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_TTSTSS {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : t1 < t2) (h1 : t2 < s1) (h2 : s1 < t3) (h3 : t3 < s2) (h4 : s2 < s3) (hN : s3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h := cell_ineq (v := v)
    (cyc_pos hX (i := s1) (j := t3) (k := s2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := t3) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := t3) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := t3) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := s3) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s2) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s3) (k := t1) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := s1) (j := s3) (k := t2) (by omega) (by omega) (by omega) (by omega))
    (cyc_pos hX (i := t3) (j := t1) (k := t2) (by omega) (by omega) (by omega) (by omega))
  rw [seg_swap_h v (X s1) (X s2) (X t3) (X t2) (X t1)] at h
  rw [seg_swap_e v (X t3) (X t2) (X s1) (X s2) (X s3)] at h
  rw [seg_swap_h v (X s1) (X s3) (X t3) (X t2) (X t1)] at h
  rw [seg_swap_e v (X t3) (X t1) (X s1) (X s2) (X s3)] at h
  simp only [EE]
  rw [oc_001 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_001 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_100 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_100 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

theorem cell_TTTSSS {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (h0 : t1 < t2) (h1 : t2 < t3) (h2 : t3 < s1) (h3 : s1 < s2) (h4 : s2 < s3) (hN : s3 < N) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have h : (0:ℝ) ≤ 0 := le_refl _
  simp only [EE]
  rw [oc_000 X v (a := s1) (b := s2) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s2) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := s1) (b := s3) (x := t1) (y := t2) (z := t3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t2) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t2) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega),
    oc_000 X v (a := t1) (b := t3) (x := s1) (y := s2) (z := s3) (by omega) (by omega) (by omega)]
  linarith

/-- the cell inequality for every pair of triangles that is not interlaced -/
theorem cell_le {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) (v : ℝ × ℝ) {s1 s2 s3 t1 t2 t3 : ℕ}
    (hs1 : s1 < s2) (hs2 : s2 < s3) (hs3 : s3 < N) (ht1 : t1 < t2) (ht2 : t2 < t3) (ht3 : t3 < N)
    (hne : (s1 ≠ t1 ∧ s1 ≠ t2 ∧ s1 ≠ t3) ∧ (s2 ≠ t1 ∧ s2 ≠ t2 ∧ s2 ≠ t3) ∧ (s3 ≠ t1 ∧ s3 ≠ t2 ∧ s3 ≠ t3))
    (hi1 : ¬ (s1 < t1 ∧ t1 < s2 ∧ s2 < t2 ∧ t2 < s3 ∧ s3 < t3))
    (hi2 : ¬ (t1 < s1 ∧ s1 < t2 ∧ t2 < s2 ∧ s2 < t3 ∧ t3 < s3)) :
    EE X v (s1,s2,s3) (t1,t2,t3) + EE X v (t1,t2,t3) (s1,s2,s3) ≤ 0 := by
  have k1 : t1 < s1 ∨ (s1 < t1 ∧ t1 < s2) ∨ (s2 < t1 ∧ t1 < s3) ∨ s3 < t1 := by omega
  have k2 : t2 < s1 ∨ (s1 < t2 ∧ t2 < s2) ∨ (s2 < t2 ∧ t2 < s3) ∨ s3 < t2 := by omega
  have k3 : t3 < s1 ∨ (s1 < t3 ∧ t3 < s2) ∨ (s2 < t3 ∧ t3 < s3) ∨ s3 < t3 := by omega
  rcases k1 with k1 | k1 | k1 | k1 <;> rcases k2 with k2 | k2 | k2 | k2 <;> rcases k3 with k3 | k3 | k3 | k3
  · exact cell_TTTSSS hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact cell_TTSTSS hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact cell_TTSSTS hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact cell_TTSSST hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exfalso; omega
  · exact cell_TSTTSS hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exfalso; omega
  · exact cell_TSTSST hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exfalso; omega
  · exfalso; omega
  · exact cell_TSSTTS hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact cell_TSSTST hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact cell_TSSSTT hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact cell_STTTSS hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact cell_STTSTS hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact cell_STTSST hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exfalso; omega
  · exfalso; omega
  · exact cell_STSTTS hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact cell_STSSTT hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact cell_SSTTTS hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact cell_SSTTST hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact cell_SSTSTT hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact cell_SSSTTT hX v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end EarLimit

-- ===== part F (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## Telescoping over the triangles of a triangulation -/

noncomputable def tris {n : ℕ} (T : Triangulation n) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.range (n+3)) ×ˢ (Finset.range (n+3)) ×ˢ (Finset.range (n+3))).filter T.Tri

theorem mem_tris {n : ℕ} {T : Triangulation n} {t : ℕ × ℕ × ℕ} : t ∈ tris T ↔ T.Tri t := by
  classical
  unfold tris
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h3 := h.le
  have h1 := h.1
  have h2 := h.2.1
  omega

noncomputable def trisIn {n : ℕ} (T : Triangulation n) (a b : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (tris T).filter fun t => a ≤ t.1 ∧ t.2.2 ≤ b

theorem mem_trisIn {n : ℕ} {T : Triangulation n} {a b : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ trisIn T a b ↔ T.Tri t ∧ a ≤ t.1 ∧ t.2.2 ≤ b := by
  classical
  unfold trisIn
  rw [Finset.mem_filter, mem_tris]

theorem telescope_in {n : ℕ} (T : Triangulation n) (h : ℕ → ℕ → ℝ) :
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
      ring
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

theorem telescope {n : ℕ} (T : Triangulation n) (h : ℕ → ℕ → ℝ) :
    ∑ t ∈ tris T, (h t.1 t.2.1 + h t.2.1 t.2.2 - h t.1 t.2.2) =
      (∑ m ∈ Finset.range (n+2), h m (m+1)) - h 0 (n+2) := by
  have h1 := telescope_in T h (n+2) 0 (n+2) (by omega) T.root
  have h2 : trisIn T 0 (n+2) = tris T := by
    ext t
    rw [mem_trisIn, mem_tris]
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_le _, h.le⟩⟩
  rw [h2] at h1
  rw [h1, Finset.range_eq_Ico]

/-! ## Uniqueness of the triangle on each side of an edge -/

/-- the edge (a,b) is a side of the triangle t: inner type (long side) -/
def InSide (t : ℕ × ℕ × ℕ) (a b : ℕ) : Prop := t.1 = a ∧ t.2.2 = b

/-- outer type (one of the two short sides) -/
def OutSide (t : ℕ × ℕ × ℕ) (a b : ℕ) : Prop := (t.1 = a ∧ t.2.1 = b) ∨ (t.2.1 = a ∧ t.2.2 = b)

theorem in_unique {n : ℕ} {T : Triangulation n} {t t' : ℕ × ℕ × ℕ} {a b : ℕ} (ht : T.Tri t)
    (ht' : T.Tri t') (h : InSide t a b) (h' : InSide t' a b) : t = t' := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨x', y', z'⟩ := t'
  obtain ⟨h1, h2, e1, e2, e3⟩ := ht
  obtain ⟨h1', h2', e1', e2', e3'⟩ := ht'
  have c1 := T.has_compatible e1 e2'
  have c2 := T.has_compatible e1' e2
  simp only [InSide, Cross] at *
  have : x = x' ∧ y = y' ∧ z = z' := by omega
  rw [this.1, this.2.1, this.2.2]

theorem out_unique {n : ℕ} {T : Triangulation n} {t t' : ℕ × ℕ × ℕ} {a b : ℕ} (ht : T.Tri t)
    (ht' : T.Tri t') (h : OutSide t a b) (h' : OutSide t' a b) : t = t' := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨x', y', z'⟩ := t'
  obtain ⟨h1, h2, e1, e2, e3⟩ := ht
  obtain ⟨h1', h2', e1', e2', e3'⟩ := ht'
  simp only [OutSide] at h h'
  simp only at h1 h2 h1' h2' e1 e2 e3 e1' e2' e3'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> subst h3 <;> subst h4
  · have c1 := T.has_compatible e3 e2'
    have c2 := T.has_compatible e3' e2
    simp only [Cross] at c1 c2
    have : z = z' := by omega
    rw [this]
  · have c1 := T.has_compatible e3 e3'
    simp only [Cross] at c1
    omega
  · have c1 := T.has_compatible e3 e3'
    simp only [Cross] at c1
    omega
  · have c1 := T.has_compatible e1 e3'
    have c2 := T.has_compatible e1' e3
    simp only [Cross] at c1 c2
    have : x = x' := by omega
    rw [this]

theorem exists_out {n : ℕ} (T : Triangulation n) {a b : ℕ} (h : T.Has (a,b)) (hr : (a,b) ≠ (0,n+2)) :
    ∃ t, T.Tri t ∧ OutSide t a b := by
  have hlt := (T.has_order h).1
  simp only at hlt
  obtain ⟨u, hu, _, _, _, h1, h2⟩ := T.exists_outside h hr
  rcases hu with hu | hu
  · exact ⟨(u,a,b), ⟨hu, hlt, has_edge_of_ge hu.le h1, h, has_edge_of_ge (by simp only; omega) h2⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨(a,b,u), ⟨hlt, hu, h, has_edge_of_le hu.le h2, has_edge_of_le (by simp only; omega) h1⟩, Or.inl ⟨rfl, rfl⟩⟩

theorem exists_in {n : ℕ} (T : Triangulation n) {a b : ℕ} (h : T.Has (a,b)) (hl : a + 1 < b) :
    ∃ t, T.Tri t ∧ InSide t a b := by
  obtain ⟨u, hau, hub, _, _, _, h1, h2⟩ := T.exists_inside h hl
  exact ⟨(a,u,b), ⟨hau, hub, has_edge_of_le hau.le h1, has_edge_of_ge hub.le h2, h⟩, rfl, rfl⟩

/-- an edge with a triangle on each side is a diagonal -/
theorem diag_of_two {n : ℕ} {T : Triangulation n} {t t' : ℕ × ℕ × ℕ} {a b : ℕ} (ht : T.Tri t)
    (ht' : T.Tri t') (h : InSide t a b) (h' : OutSide t' a b) : ∃ r, T.diag r = (a,b) := by
  have h3 := ht'.le
  obtain ⟨x, y, z⟩ := t
  obtain ⟨x', y', z'⟩ := t'
  obtain ⟨h1, h2, e1, e2, e3⟩ := ht
  obtain ⟨h1', h2', e1', e2', e3'⟩ := ht'
  simp only [InSide, OutSide] at *
  obtain ⟨rfl, rfl⟩ := h
  rcases e3 with e | e
  · exfalso
    simp only [Side] at e
    omega
  · exact e

end EarLimit

-- ===== part G (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## Signs and crossings for the merged sequence -/

theorem merged_even (P Q : ℕ → ℝ × ℝ) (x : ℕ) : merged P Q (2*x) = P x := by
  unfold merged
  rw [ite_eq_left (by omega), show 2*x/2 = x by omega]

theorem merged_odd (P Q : ℕ → ℝ × ℝ) (x : ℕ) : merged P Q (2*x+1) = Q x := by
  unfold merged
  rw [ite_eq_right (by omega), show (2*x+1)/2 = x by omega]

/-- chords (a,b) and (g,h) with a, g, b, h in counterclockwise order have a positive cross product -/
theorem cross_pos {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) {a g b h : ℕ}
    (ha : a < N) (hg : g < N) (hb : b < N) (hh : h < N)
    (h1 : (a < g ∧ g < b) ∨ (g < b ∧ b < a) ∨ (b < a ∧ a < g))
    (h2 : (a < b ∧ b < h) ∨ (b < h ∧ h < a) ∨ (h < a ∧ a < b)) :
    0 < cr (X b - X a) (X h - X g) := by
  have e : cr (X b - X a) (X h - X g) = orient (X a) (X g) (X b) + orient (X a) (X b) (X h) := by
    simp only [cr, orient, Prod.fst_sub, Prod.snd_sub]; ring
  rw [e]
  exact add_pos (cyc_pos hX ha hg hb h1) (cyc_pos hX ha hb hh h2)

theorem cross_ne {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) {a b g h : ℕ} (hab : a < b)
    (hb : b < N) (hg : a < g ∧ g < b) (hh : h < N) (hout : h < a ∨ b < h) :
    cr (X b - X a) (X h - X g) ≠ 0 :=
  (cross_pos hX (by omega) (by omega) hb hh (Or.inl hg) (by omega)).ne'

theorem orient_ne {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) {i j k : ℕ} (hi : i < N) (hj : j < N)
    (hk : k < N) (h1 : i ≠ j) (h2 : j ≠ k) (h3 : i ≠ k) : orient (X i) (X j) (X k) ≠ 0 := by
  have e : orient (X i) (X j) (X k) = - orient (X i) (X k) (X j) := by simp only [orient]; ring
  by_cases h : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)
  · exact (cyc_pos hX hi hj hk h).ne'
  · rw [e]
    exact neg_ne_zero.mpr (cyc_pos hX hi hk hj (by omega)).ne'

/-! ## Properties of the signed term oc -/

theorem seg_congr {v v' a b : ℝ × ℝ} (h : cr v (b - a) = cr v' (b - a)) (g k l : ℝ × ℝ) :
    seg v a b g k l = seg v' a b g k l := by unfold seg; rw [h]

theorem oc_congr {X : ℕ → ℝ × ℝ} {v v' : ℝ × ℝ} {a b : ℕ} (h : cr v (X b - X a) = cr v' (X b - X a))
    (t : ℕ × ℕ × ℕ) : oc X v a b t = oc X v' a b t := by
  unfold oc
  simp only [seg_congr h]

theorem oc_zero (X : ℕ → ℝ × ℝ) (a b : ℕ) (t : ℕ × ℕ × ℕ) : oc X 0 a b t = 0 := by
  have h : ∀ x y g k l : ℝ × ℝ, seg 0 x y g k l = 0 := by
    intro x y g k l; unfold seg; simp [cr]
  unfold oc
  simp only [h]
  split_ifs <;> simp

theorem oc_nonneg (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) (a b : ℕ) (t : ℕ × ℕ × ℕ)
    (h12 : ¬ ((a < t.1 ∧ t.1 < b) ∧ (a < t.2.1 ∧ t.2.1 < b)))
    (h13 : ¬ ((a < t.1 ∧ t.1 < b) ∧ (a < t.2.2 ∧ t.2.2 < b)))
    (h23 : ¬ ((a < t.2.1 ∧ t.2.1 < b) ∧ (a < t.2.2 ∧ t.2.2 < b))) : 0 ≤ oc X v a b t := by
  unfold oc
  split_ifs with h1 h2 h3 h3 h2 h3 h3
  · exact le_rfl
  · exact (h12 ⟨h1, h2⟩).elim
  · exact (h13 ⟨h1, h3⟩).elim
  · exact seg_nonneg _ _ _ _ _ _
  · exact (h23 ⟨h2, h3⟩).elim
  · exact seg_nonneg _ _ _ _ _ _
  · exact seg_nonneg _ _ _ _ _ _
  · exact le_rfl

theorem oc_nonpos (X : ℕ → ℝ × ℝ) (v : ℝ × ℝ) (a b : ℕ) (t : ℕ × ℕ × ℕ)
    (h : ((a < t.1 ∧ t.1 < b) ∧ (a < t.2.1 ∧ t.2.1 < b)) ∨
      ((a < t.2.1 ∧ t.2.1 < b) ∧ (a < t.2.2 ∧ t.2.2 < b))) : oc X v a b t ≤ 0 := by
  unfold oc
  split_ifs with h1 h2 h3 h3 h2 h3 h3
  · exact le_rfl
  · exact neg_nonpos.mpr (seg_nonneg _ _ _ _ _ _)
  · exact neg_nonpos.mpr (seg_nonneg _ _ _ _ _ _)
  · rcases h with h | h
    · exact (h2 h.2).elim
    · exact (h2 h.1).elim
  · exact neg_nonpos.mpr (seg_nonneg _ _ _ _ _ _)
  · rcases h with h | h
    · exact (h1 h.1).elim
    · exact (h3 h.2).elim
  · rcases h with h | h
    · exact (h1 h.1).elim
    · exact (h2 h.1).elim
  · exact le_rfl

theorem seg_eq_zero {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) {v : ℝ × ℝ} {a b g h k : ℕ}
    (hab : a < b) (hb : b < N) (hg : a < g ∧ g < b) (hh : h < N) (hk : k < N) (hhk : h ≠ k)
    (h1 : h < a ∨ b < h) (h2 : k < a ∨ b < k)
    (h0 : seg v (X a) (X b) (X g) (X h) (X k) = 0) : cr v (X b - X a) = 0 := by
  unfold seg at h0
  have e1 := orient_ne hX (i := a) (j := b) (k := g) (by omega) hb (by omega) (by omega) (by omega) (by omega)
  have e2 := orient_ne hX (i := g) (j := h) (k := k) (by omega) hh hk (by omega) (by omega) (by omega)
  have e3 := cross_ne hX hab hb hg hh h1
  have e4 := cross_ne hX hab hb hg hk h2
  rcases mul_eq_zero.mp h0 with h | h
  · exact abs_eq_zero.mp h
  · exact absurd h (div_ne_zero (mul_ne_zero (abs_ne_zero.mpr e1) (abs_ne_zero.mpr e2))
      (mul_ne_zero (abs_ne_zero.mpr e3) (abs_ne_zero.mpr e4)))

/-- a vanishing term with exactly one vertex g of t between a and b -/
theorem oc_eq_zero {X : ℕ → ℝ × ℝ} {N : ℕ} (hX : Convex6 X N) {v : ℝ × ℝ} {a b g : ℕ}
    {x y z : ℕ} (hab : a < b) (hb : b < N) (hxy : x < y) (hyz : y < z) (hz : z < N)
    (hg : a < g ∧ g < b) (hgt : g = x ∨ g = y ∨ g = z)
    (honly : ∀ m, m = x ∨ m = y ∨ m = z → m ≠ g → m < a ∨ b < m)
    (h0 : oc X v a b (x,y,z) = 0) : cr v (X b - X a) = 0 := by
  rcases hgt with rfl | rfl | rfl
  · have h2 := honly y (by simp) (by omega)
    have h3 := honly z (by simp) (by omega)
    rw [oc_100 X v hg (by omega) (by omega)] at h0
    exact seg_eq_zero hX hab hb hg (by omega) (by omega) (by omega) h2 h3 h0
  · have h2 := honly x (by simp) (by omega)
    have h3 := honly z (by simp) (by omega)
    rw [oc_010 X v (by omega) hg (by omega)] at h0
    exact seg_eq_zero hX hab hb hg (by omega) (by omega) (by omega) h2 h3 h0
  · have h2 := honly x (by simp) (by omega)
    have h3 := honly y (by simp) (by omega)
    rw [oc_001 X v (by omega) (by omega) hg] at h0
    exact seg_eq_zero hX hab hb hg (by omega) (by omega) (by omega) h2 h3 h0

/-! ## The abstract double sum -/

def posP (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (2*s.1, 2*s.2.1, 2*s.2.2)
def posQ (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (2*t.1+1, 2*t.2.1+1, 2*t.2.2+1)

/-- the edge (a,b) is a side of t -/
def IsSide (t : ℕ × ℕ × ℕ) (a b : ℕ) : Prop := InSide t a b ∨ OutSide t a b

/-- Fields F on the triangles of C and G on the triangles of D whose jumps are parallel to the common chord and
which agree on interlaced pairs: then every term at a boundary side of the P polygon vanishes. -/
theorem boundary_terms_zero {n : ℕ} (C D : Triangulation n) (X : ℕ → ℝ × ℝ) (hX : Convex6 X (2*(n+3)))
    (F G : ℕ × ℕ × ℕ → ℝ × ℝ)
    (hF : ∀ s s' a b, C.Tri s → C.Tri s' → IsSide s a b → IsSide s' a b →
      cr (F s) (X (2*b) - X (2*a)) = cr (F s') (X (2*b) - X (2*a)))
    (hG : ∀ t t' a b, D.Tri t → D.Tri t' → IsSide t a b → IsSide t' a b →
      cr (G t) (X (2*b+1) - X (2*a+1)) = cr (G t') (X (2*b+1) - X (2*a+1)))
    (hFG : ∀ s t, C.Tri s → D.Tri t → Interlaced s t → G t = F s)
    {s t : ℕ × ℕ × ℕ} {m : ℕ} (hm : m < n+2) (hs : C.Tri s) (hst : IsSide s m (m+1)) (ht : D.Tri t) :
    oc X (G t - F s) (2*m) (2*(m+1)) (posQ t) = 0 := by
  classical
  have crsub : ∀ u w e : ℝ × ℝ, cr (u - w) e = cr u e - cr w e := by
    intro u w e; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  -- common value on a side
  let hC : ℕ × ℕ × ℕ → ℕ → ℕ → ℝ := fun t a b =>
    if h : ∃ s, C.Tri s ∧ IsSide s a b then oc X (G t - F h.choose) (2*a) (2*b) (posQ t) else 0
  let hD : ℕ × ℕ × ℕ → ℕ → ℕ → ℝ := fun s a b =>
    if h : ∃ t, D.Tri t ∧ IsSide t a b then oc X (G h.choose - F s) (2*a+1) (2*b+1) (posP s) else 0
  have hCe : ∀ t s a b, C.Tri s → IsSide s a b → oc X (G t - F s) (2*a) (2*b) (posQ t) = hC t a b := by
    intro t s a b h1 h2
    have h : ∃ s, C.Tri s ∧ IsSide s a b := ⟨s, h1, h2⟩
    simp only [hC, dite_eq_left h]
    apply oc_congr
    rw [crsub, crsub, hF s h.choose a b h1 h.choose_spec.1 h2 h.choose_spec.2]
  have hDe : ∀ s t a b, D.Tri t → IsSide t a b → oc X (G t - F s) (2*a+1) (2*b+1) (posP s) = hD s a b := by
    intro s t a b h1 h2
    have h : ∃ t, D.Tri t ∧ IsSide t a b := ⟨t, h1, h2⟩
    simp only [hD, dite_eq_left h]
    apply oc_congr
    rw [crsub, crsub, hG t h.choose a b h1 h.choose_spec.1 h2 h.choose_spec.2]
  have sumC : ∀ t, ∑ s ∈ tris C, EE X (G t - F s) (posP s) (posQ t) =
      (∑ m ∈ Finset.range (n+2), hC t m (m+1)) - hC t 0 (n+2) := by
    intro t
    rw [← telescope C (hC t)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h := mem_tris.mp hs
    rw [← hCe t s _ _ h (Or.inr (Or.inl ⟨rfl, rfl⟩)), ← hCe t s _ _ h (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      ← hCe t s _ _ h (Or.inl ⟨rfl, rfl⟩)]
    rfl
  have sumD : ∀ s, ∑ t ∈ tris D, EE X (G t - F s) (posQ t) (posP s) =
      (∑ m ∈ Finset.range (n+2), hD s m (m+1)) - hD s 0 (n+2) := by
    intro s
    rw [← telescope D (hD s)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := mem_tris.mp ht
    rw [← hDe s t _ _ h (Or.inr (Or.inl ⟨rfl, rfl⟩)), ← hDe s t _ _ h (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      ← hDe s t _ _ h (Or.inl ⟨rfl, rfl⟩)]
    rfl
  -- signs of the boundary terms
  have posC : ∀ t, D.Tri t → ∀ m, 0 ≤ hC t m (m+1) := by
    intro t ht m
    simp only [hC]
    split_ifs with h
    · have h1 := ht.1
      have h2 := ht.2.1
      apply oc_nonneg <;> simp only [posQ] <;> omega
    · exact le_rfl
  have posD : ∀ s, C.Tri s → ∀ m, 0 ≤ hD s m (m+1) := by
    intro s hs m
    simp only [hD]
    split_ifs with h
    · have h1 := hs.1
      have h2 := hs.2.1
      apply oc_nonneg <;> simp only [posP] <;> omega
    · exact le_rfl
  have negC : ∀ t, D.Tri t → hC t 0 (n+2) ≤ 0 := by
    intro t ht
    simp only [hC]
    split_ifs with h
    · have h1 := ht.1
      have h2 := ht.2.1
      have h3 := ht.le
      apply oc_nonpos
      left
      simp only [posQ]
      omega
    · exact le_rfl
  have negD : ∀ s, C.Tri s → hD s 0 (n+2) ≤ 0 := by
    intro s hs
    simp only [hD]
    split_ifs with h
    · have h1 := hs.1
      have h2 := hs.2.1
      have h3 := hs.le
      apply oc_nonpos
      right
      simp only [posP]
      omega
    · exact le_rfl
  -- the cells
  have cells : ∀ s t, C.Tri s → D.Tri t →
      EE X (G t - F s) (posP s) (posQ t) + EE X (G t - F s) (posQ t) (posP s) ≤ 0 := by
    intro s t hs ht
    by_cases hi : Interlaced s t
    · rw [hFG s t hs ht hi, sub_self]
      simp only [EE, oc_zero]
      norm_num
    · have h1 := hs.1
      have h2 := hs.2.1
      have h3 := hs.le
      have h4 := ht.1
      have h5 := ht.2.1
      have h6 := ht.le
      unfold Interlaced at hi
      exact cell_le hX _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
        (by omega) (by omega)
  have total : (∑ t ∈ tris D, ((∑ m ∈ Finset.range (n+2), hC t m (m+1)) - hC t 0 (n+2))) +
      (∑ s ∈ tris C, ((∑ m ∈ Finset.range (n+2), hD s m (m+1)) - hD s 0 (n+2))) ≤ 0 := by
    simp only [← sumC, ← sumD]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun s hs => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun t ht => cells s t (mem_tris.mp hs) (mem_tris.mp ht)
  have partD : 0 ≤ ∑ s ∈ tris C, ((∑ m ∈ Finset.range (n+2), hD s m (m+1)) - hD s 0 (n+2)) :=
    Finset.sum_nonneg fun s hs => by
      have h1 := negD s (mem_tris.mp hs)
      have h2 := Finset.sum_nonneg fun m (_ : m ∈ Finset.range (n+2)) => posD s (mem_tris.mp hs) m
      linarith
  have partC : (∑ m ∈ Finset.range (n+2), hC t m (m+1)) - hC t 0 (n+2) ≤
      ∑ t ∈ tris D, ((∑ m ∈ Finset.range (n+2), hC t m (m+1)) - hC t 0 (n+2)) :=
    Finset.single_le_sum (f := fun t => (∑ m ∈ Finset.range (n+2), hC t m (m+1)) - hC t 0 (n+2))
      (fun t ht => by
        have h1 := negC t (mem_tris.mp ht)
        have h2 := Finset.sum_nonneg fun m (_ : m ∈ Finset.range (n+2)) => posC t (mem_tris.mp ht) m
        linarith) (mem_tris.mpr ht)
  have partm : hC t m (m+1) ≤ ∑ m ∈ Finset.range (n+2), hC t m (m+1) :=
    Finset.single_le_sum (f := fun m => hC t m (m+1)) (fun m _ => posC t ht m) (Finset.mem_range.mpr hm)
  rw [hCe t s m (m+1) hs hst]
  have h1 := negC t ht
  have h2 := posC t ht m
  linarith

end EarLimit

-- ===== part H (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## The field of a coefficient vector on the triangles of D -/

/-- field on the triangles: lam_b times the chord vector, summed over the diagonals b whose inside holds t -/
noncomputable def field {n : ℕ} (D : Triangulation n) (Q : ℕ → ℝ × ℝ) (lam : Fin n → ℝ)
    (t : ℕ × ℕ × ℕ) : ℝ × ℝ :=
  ∑ b, (if (D.diag b).1 ≤ t.1 ∧ t.2.2 ≤ (D.diag b).2 then lam b else 0) •
    (Q (D.diag b).2 - Q (D.diag b).1)

theorem field_jump {n : ℕ} (D : Triangulation n) (Q : ℕ → ℝ × ℝ) (lam : Fin n → ℝ)
    {t t' : ℕ × ℕ × ℕ} {b : Fin n} (ht : D.Tri t) (ht' : D.Tri t')
    (h : InSide t (D.diag b).1 (D.diag b).2) (h' : OutSide t' (D.diag b).1 (D.diag b).2) :
    field D Q lam t - field D Q lam t' = lam b • (Q (D.diag b).2 - Q (D.diag b).1) := by
  classical
  unfold field
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b]
  · have h1 : (D.diag b).1 ≤ t.1 ∧ t.2.2 ≤ (D.diag b).2 := by
      unfold InSide at h; omega
    have h2 : ¬ ((D.diag b).1 ≤ t'.1 ∧ t'.2.2 ≤ (D.diag b).2) := by
      have a1 := ht'.1
      have a2 := ht'.2.1
      unfold OutSide at h'; omega
    rw [ite_eq_left h1, ite_eq_right h2, zero_smul, sub_zero]
  · intro s _ hs
    have hne : D.diag s ≠ D.diag b := fun e => hs (D.injective_diag e)
    have hsb : D.Has (D.diag s) := Or.inr ⟨s, rfl⟩
    have hbb : D.Has (D.diag b) := Or.inr ⟨b, rfl⟩
    have hiff : ((D.diag s).1 ≤ t.1 ∧ t.2.2 ≤ (D.diag s).2) ↔
        ((D.diag s).1 ≤ t'.1 ∧ t'.2.2 ≤ (D.diag s).2) := by
      have o1 := (D.has_order hsb).1
      have o2 := (D.has_order hbb).1
      generalize D.diag s = e at *
      generalize D.diag b = g at *
      obtain ⟨x, y⟩ := e
      obtain ⟨u, v⟩ := g
      obtain ⟨t1, t2, t3⟩ := t
      obtain ⟨t1', t2', t3'⟩ := t'
      have a1 := ht'.1
      have a2 := ht'.2.1
      have c1 := D.has_compatible hsb hbb
      have c2 := D.has_compatible hsb ht'.2.2.1
      have c3 := D.has_compatible hsb ht'.2.2.2.1
      have c4 := D.has_compatible hsb ht'.2.2.2.2
      have hne' : ¬ (x = u ∧ y = v) := fun e => hne (by rw [e.1, e.2])
      simp only [InSide, OutSide, Cross] at h h' c1 c2 c3 c4 a1 a2 o1 o2 ⊢
      obtain ⟨rfl, rfl⟩ := h
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    simp only [hiff, sub_self]
  · intro h; exact absurd (Finset.mem_univ b) h

theorem cr_sub_left (u w e : ℝ × ℝ) : cr (u - w) e = cr u e - cr w e := by
  simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring

theorem cr_smul_left (c : ℝ) (u e : ℝ × ℝ) : cr (c • u) e = c * cr u e := by
  simp only [cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem cr_self (e : ℝ × ℝ) : cr e e = 0 := by simp only [cr]; ring

theorem cr_sum_left {ι : Type*} (S : Finset ι) (f : ι → ℝ × ℝ) (e : ℝ × ℝ) :
    cr (∑ i ∈ S, f i) e = ∑ i ∈ S, cr (f i) e := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cr]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [cr, Prod.fst_add, Prod.snd_add]; ring

/-- the jump of the field across a common side is parallel to the side -/
theorem field_side {n : ℕ} (D : Triangulation n) (Q : ℕ → ℝ × ℝ) (lam : Fin n → ℝ)
    {t t' : ℕ × ℕ × ℕ} {a b : ℕ} (ht : D.Tri t) (ht' : D.Tri t') (h : IsSide t a b) (h' : IsSide t' a b) :
    cr (field D Q lam t) (Q b - Q a) = cr (field D Q lam t') (Q b - Q a) := by
  have aux : ∀ {t t' : ℕ × ℕ × ℕ}, D.Tri t → D.Tri t' → InSide t a b → OutSide t' a b →
      cr (field D Q lam t) (Q b - Q a) = cr (field D Q lam t') (Q b - Q a) := by
    intro t t' ht ht' h h'
    obtain ⟨r, hr⟩ := diag_of_two ht ht' h h'
    have hj := field_jump D Q lam (b := r) ht ht' (by rw [hr]; exact h) (by rw [hr]; exact h')
    rw [hr] at hj
    have : cr (field D Q lam t - field D Q lam t') (Q b - Q a) = 0 := by
      rw [hj, cr_smul_left, cr_self, mul_zero]
    rw [cr_sub_left] at this
    linarith
  rcases h with h | h <;> rcases h' with h' | h'
  · rw [in_unique ht ht' h h']
  · exact aux ht ht' h h'
  · exact (aux ht' ht h' h).symm
  · rw [out_unique ht ht' h h']

/-! ## Row equations -/

/-- P_m lies between Q_x and Q_y (inside of the chord (x,y)) -/
def Ins (x y m : ℕ) : Prop := x < m ∧ m ≤ y

theorem shearAt_one_iff {a k b l x y : ℕ} (hxy : x < y) (hak : a < k) (hkb : k < b)
    (hl : l < a ∨ b < l) :
    shearAt a k b l x y = 1 ↔ (Ins x y b ∧ ¬ Ins x y a ∧ Ins x y k ∧ ¬ Ins x y l) ∨
      (Ins x y a ∧ ¬ Ins x y b ∧ Ins x y l ∧ ¬ Ins x y k) := by
  unfold shearAt
  split_ifs with h1 h2
  · simp only [Arc, Ins] at *; constructor
    · intro _; omega
    · intro _; trivial
  · simp only [Arc, Ins] at *; constructor
    · intro h; exact absurd h (by norm_num)
    · intro h; exfalso; omega
  · simp only [Arc, Ins] at *; constructor
    · intro h; exact absurd h (by norm_num)
    · intro h; exfalso; omega

theorem shearAt_neg_iff {a k b l x y : ℕ} (hxy : x < y) (hak : a < k) (hkb : k < b)
    (hl : l < a ∨ b < l) :
    shearAt a k b l x y = -1 ↔ (Ins x y b ∧ ¬ Ins x y a ∧ ¬ Ins x y k ∧ Ins x y l) ∨
      (Ins x y a ∧ ¬ Ins x y b ∧ ¬ Ins x y l ∧ Ins x y k) := by
  unfold shearAt
  split_ifs with h1 h2
  · simp only [Arc, Ins] at *; constructor
    · intro h; exact absurd h (by norm_num)
    · intro h; exfalso; omega
  · simp only [Arc, Ins] at *; constructor
    · intro _; omega
    · intro _; trivial
  · simp only [Arc, Ins] at *; constructor
    · intro h; exact absurd h (by norm_num)
    · intro h; exfalso; omega

/-- the triangle interlaced with s lies inside b iff b has two of the vertices of s inside -/
theorem inside_iff {n : ℕ} {D : Triangulation n} {s t : ℕ × ℕ × ℕ} {x y : ℕ} (hb : D.Has (x,y))
    (ht : D.Tri t) (hs1 : s.1 < s.2.1) (hs2 : s.2.1 < s.2.2) (hi : Interlaced s t) :
    (x ≤ t.1 ∧ t.2.2 ≤ y) ↔ (Ins x y s.1 ∧ Ins x y s.2.1) ∨ (Ins x y s.2.1 ∧ Ins x y s.2.2) := by
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨s1, s2, s3⟩ := s
  have a1 := ht.1
  have a2 := ht.2.1
  have o1 := (D.has_order hb).1
  have c2 := D.has_compatible hb ht.2.2.1
  have c3 := D.has_compatible hb ht.2.2.2.1
  have c4 := D.has_compatible hb ht.2.2.2.2
  simp only [Interlaced, Ins, Cross] at *
  rcases hi with hi | hi
  · constructor
    · intro h; omega
    · rintro (h | h) <;> omega
  · constructor
    · intro h; omega
    · rintro (h | h) <;> omega

/-- the entry identity: difference of insides times the cross product = - sh * W -/
theorem entry_identity {n : ℕ} (C D : Triangulation n) {P Q : ℕ → ℝ × ℝ} (hX : StrictAltConvex n P Q)
    {r b : Fin n} {s s' t t' : ℕ × ℕ × ℕ} (hs : C.Tri s) (hs' : C.Tri s') (ht : D.Tri t) (ht' : D.Tri t')
    (h : InSide s (C.diag r).1 (C.diag r).2) (h' : OutSide s' (C.diag r).1 (C.diag r).2)
    (hi : Interlaced s t) (hi' : Interlaced s' t') :
    ((if (D.diag b).1 ≤ t.1 ∧ t.2.2 ≤ (D.diag b).2 then (1:ℝ) else 0) -
      (if (D.diag b).1 ≤ t'.1 ∧ t'.2.2 ≤ (D.diag b).2 then (1:ℝ) else 0)) *
      cr (Q (D.diag b).2 - Q (D.diag b).1) (P (C.diag r).2 - P (C.diag r).1) =
    - ((shear C D r b : ℝ) * areaW P Q (C.diag r) (D.diag b)) := by
  have hbb : D.Has (D.diag b) := Or.inr ⟨b, rfl⟩
  have hrr : C.Has (C.diag r) := Or.inr ⟨r, rfl⟩
  have hI := inside_diag C r
  have hO := outside_diag C r
  -- the third vertices
  have hk : s.2.1 = inside C (C.diag r) := by
    have e := in_unique (T := C) (t := s) (t' := ((C.diag r).1, inside C (C.diag r), (C.diag r).2)) hs
      ⟨hI.1, hI.2.1, has_edge_of_le hI.1.le hI.2.2.2.2.2.1, has_edge_of_ge hI.2.1.le hI.2.2.2.2.2.2, hrr⟩ h ⟨rfl, rfl⟩
    rw [e]
  have hor := (C.has_order hrr)
  have hob := (D.has_order hbb)
  have hl : (s'.1 = (C.diag r).1 ∧ s'.2.1 = (C.diag r).2 ∧ s'.2.2 = outside C (C.diag r)) ∨
      (s'.1 = outside C (C.diag r) ∧ s'.2.1 = (C.diag r).1 ∧ s'.2.2 = (C.diag r).2) := by
    rcases hO.1 with hu | hu
    · have e := out_unique (T := C) (t := s') (t' := (outside C (C.diag r), (C.diag r).1, (C.diag r).2)) hs'
        ⟨hu, hor.1, has_edge_of_ge hu.le hO.2.2.2.2.1, hrr, has_edge_of_ge (hu.trans hor.1).le hO.2.2.2.2.2⟩ h'
        (Or.inr ⟨rfl, rfl⟩)
      right; rw [e]; exact ⟨rfl, rfl, rfl⟩
    · have e := out_unique (T := C) (t := s') (t' := ((C.diag r).1, (C.diag r).2, outside C (C.diag r))) hs'
        ⟨hor.1, hu, hrr, has_edge_of_le hu.le hO.2.2.2.2.2, has_edge_of_le (hor.1.trans hu).le hO.2.2.2.2.1⟩ h'
        (Or.inl ⟨rfl, rfl⟩)
      left; rw [e]; exact ⟨rfl, rfl, rfl⟩
  have i1 := inside_iff (x := (D.diag b).1) (y := (D.diag b).2) hbb ht hs.1 hs.2.1 hi
  have i2 := inside_iff (x := (D.diag b).1) (y := (D.diag b).2) hbb ht' hs'.1 hs'.2.1 hi'
  have hin1 := h.1
  have hin2 := h.2
  rw [hin1, hin2, hk] at i1
  have hsh1 := shearAt_one_iff (a := (C.diag r).1) (k := inside C (C.diag r)) (b := (C.diag r).2)
    (l := outside C (C.diag r)) (x := (D.diag b).1) (y := (D.diag b).2) hob.1 hI.1 hI.2.1 hO.1
  have hsh2 := shearAt_neg_iff (a := (C.diag r).1) (k := inside C (C.diag r)) (b := (C.diag r).2)
    (l := outside C (C.diag r)) (x := (D.diag b).1) (y := (D.diag b).2) hob.1 hI.1 hI.2.1 hO.1
  have hshe : shear C D r b = shearAt (C.diag r).1 (inside C (C.diag r)) (C.diag r).2
      (outside C (C.diag r)) (D.diag b).1 (D.diag b).2 := rfl
  have hval := shear_values C D r b
  rw [hshe] at hval ⊢
  have hW : areaW P Q (C.diag r) (D.diag b) =
      |cr (P (C.diag r).2 - P (C.diag r).1) (Q (D.diag b).2 - Q (D.diag b).1)| := rfl
  have hanti : cr (Q (D.diag b).2 - Q (D.diag b).1) (P (C.diag r).2 - P (C.diag r).1) =
      - cr (P (C.diag r).2 - P (C.diag r).1) (Q (D.diag b).2 - Q (D.diag b).1) := by
    simp only [cr]; ring
  have hc1 : (D.diag b).1 < (C.diag r).2 → (C.diag r).2 ≤ (D.diag b).2 → (C.diag r).1 ≤ (D.diag b).1 →
      0 < cr (P (C.diag r).2 - P (C.diag r).1) (Q (D.diag b).2 - Q (D.diag b).1) := by
    intro q1 q2 q3
    have := cross_pos (N := 2*(n+3)) hX (a := 2*(C.diag r).1) (g := 2*(D.diag b).1+1) (b := 2*(C.diag r).2)
      (h := 2*(D.diag b).2+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [merged_even, merged_even, merged_odd, merged_odd] at this
  have hc2 : (D.diag b).1 < (C.diag r).1 → (C.diag r).1 ≤ (D.diag b).2 → (D.diag b).2 < (C.diag r).2 →
      0 < cr (Q (D.diag b).2 - Q (D.diag b).1) (P (C.diag r).2 - P (C.diag r).1) := by
    intro q1 q2 q3
    have := cross_pos (N := 2*(n+3)) hX (a := 2*(D.diag b).1+1) (g := 2*(C.diag r).1) (b := 2*(D.diag b).2+1)
      (h := 2*(C.diag r).2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [merged_even, merged_even, merged_odd, merged_odd] at this
  rw [hW]
  have hor1 := hor.1
  have hob1 := hob.1
  have hO1 := hO.1
  have hS1 := hs'.1
  have hS2 := hs'.2.1
  have hI1 := hI.1
  have hI2 := hI.2.1
  simp only [Ins] at i1 i2 hsh1 hsh2
  generalize (C.diag r).1 = a at *
  generalize (C.diag r).2 = c at *
  generalize inside C (C.diag r) = k at *
  generalize outside C (C.diag r) = l at *
  generalize (D.diag b).1 = x at *
  generalize (D.diag b).2 = y at *
  have i2' : (x ≤ t'.1 ∧ t'.2.2 ≤ y) ↔ ((x < a ∧ a ≤ y) ∧ (x < c ∧ c ≤ y)) ∨
      ((x < a ∧ a ≤ y) ∧ (x < l ∧ l ≤ y)) ∨ ((x < c ∧ c ≤ y) ∧ (x < l ∧ l ≤ y)) := by
    rw [i2]
    rcases hl with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> rw [e1, e2, e3] <;> omega
  rcases hval with hv | hv | hv
  · rw [hv]
    rcases hsh1.mp hv with hh | hh
    · rw [ite_eq_left (i1.mpr (by omega)), ite_eq_right (fun h => by have := i2'.mp h; omega)]
      rw [hanti, abs_of_pos (hc1 (by omega) (by omega) (by omega))]
      push_cast; ring
    · rw [ite_eq_right (fun h => by have := i1.mp h; omega), ite_eq_left (i2'.mpr (by omega))]
      have hp := hc2 (by omega) (by omega) (by omega)
      rw [hanti] at hp ⊢
      rw [abs_of_neg (by linarith)]
      push_cast; ring
  · rw [hv]
    rcases hsh2.mp hv with hh | hh
    · rw [ite_eq_right (fun h => by have := i1.mp h; omega), ite_eq_left (i2'.mpr (by omega))]
      rw [hanti, abs_of_pos (hc1 (by omega) (by omega) (by omega))]
      push_cast; ring
    · rw [ite_eq_left (i1.mpr (by omega)), ite_eq_right (fun h => by have := i2'.mp h; omega)]
      have hp := hc2 (by omega) (by omega) (by omega)
      rw [hanti] at hp ⊢
      rw [abs_of_neg (by linarith)]
      push_cast; ring
  · have n1 := mt hsh1.mpr (by rw [hv]; norm_num)
    have n2 := mt hsh2.mpr (by rw [hv]; norm_num)
    rw [hv]
    by_cases hca : (x < a ∧ a ≤ y) ↔ (x < c ∧ c ≤ y)
    · have : (x ≤ t.1 ∧ t.2.2 ≤ y) ↔ (x ≤ t'.1 ∧ t'.2.2 ≤ y) := by
        rw [i1, i2']; omega
      simp only [this]
      simp
    · have : (x ≤ t.1 ∧ t.2.2 ≤ y) ↔ (x ≤ t'.1 ∧ t'.2.2 ≤ y) := by
        rw [i1, i2']; omega
      simp only [this]
      simp

/-! ## Nonsingularity -/

/-- the weighted shear matrix is nonsingular at every strictly convex alternating position -/
theorem area_nonsingular {n : ℕ} (C D : Triangulation n) {P Q : ℕ → ℝ × ℝ} (hX : StrictAltConvex n P Q) :
    (shWeighted C D (areaW P Q)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨lam, hne, hlam⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hne
  have hrow : ∀ r, ∑ b, (shear C D r b : ℝ) * areaW P Q (C.diag r) (D.diag b) * lam b = 0 := by
    intro r
    have := congrFun hlam r
    simpa [Matrix.mulVec, dotProduct, shWeighted] using this
  have hP : ∀ s, ∃ t, C.Tri s → D.Tri t ∧ Interlaced s t := by
    intro s
    by_cases hs : C.Tri s
    · obtain ⟨t, h1, h2⟩ := exists_interlaced_Q D hs.1 hs.2.1 hs.le
      exact ⟨t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(0,0,0), fun h => absurd h hs⟩
  choose f hf using hP
  let G := field D Q lam
  let F : ℕ × ℕ × ℕ → ℝ × ℝ := fun s => G (f s)
  have hFaux : ∀ s s' a b, C.Tri s → C.Tri s' → InSide s a b → OutSide s' a b →
      cr (F s) (P b - P a) = cr (F s') (P b - P a) := by
    intro s s' a b hs hs' h h'
    obtain ⟨r, hr⟩ := diag_of_two hs hs' h h'
    have ha : a = (C.diag r).1 := by rw [hr]
    have hb : b = (C.diag r).2 := by rw [hr]
    subst ha hb
    have h0 : cr (F s - F s') (P (C.diag r).2 - P (C.diag r).1) = 0 := by
      simp only [F, G, field]
      rw [← Finset.sum_sub_distrib, cr_sum_left]
      have e : ∀ b ∈ (Finset.univ : Finset (Fin n)), cr
          ((if (D.diag b).1 ≤ (f s).1 ∧ (f s).2.2 ≤ (D.diag b).2 then lam b else 0) •
              (Q (D.diag b).2 - Q (D.diag b).1) -
            (if (D.diag b).1 ≤ (f s').1 ∧ (f s').2.2 ≤ (D.diag b).2 then lam b else 0) •
              (Q (D.diag b).2 - Q (D.diag b).1)) (P (C.diag r).2 - P (C.diag r).1) =
          - ((shear C D r b : ℝ) * areaW P Q (C.diag r) (D.diag b) * lam b) := by
        intro b _
        have hid := entry_identity C D hX (b := b) hs hs' (hf s hs).1 (hf s' hs').1 h h' (hf s hs).2 (hf s' hs').2
        rw [← sub_smul, cr_smul_left]
        have e1 : ∀ p : Prop, ∀ [Decidable p], (if p then lam b else 0) = (if p then (1:ℝ) else 0) * lam b := by
          intro p _; split_ifs <;> simp
        rw [e1, e1, ← sub_mul]
        linear_combination lam b * hid
      rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib, hrow r, neg_zero]
    rw [cr_sub_left] at h0
    linarith
  have hb := fun (s t : ℕ × ℕ × ℕ) (m : ℕ) => boundary_terms_zero (s := s) (t := t) (m := m) C D (merged P Q) hX F G
    (by
      intro s s' a b hs hs' h h'
      rw [merged_even, merged_even]
      rcases h with h | h <;> rcases h' with h' | h'
      · rw [in_unique hs hs' h h']
      · exact hFaux s s' a b hs hs' h h'
      · exact (hFaux s' s a b hs' hs h' h).symm
      · rw [out_unique hs hs' h h'])
    (by
      intro t t' a b ht ht' h h'
      rw [merged_odd, merged_odd]
      exact field_side D Q lam ht ht' h h')
    (by
      intro s t hs ht hi
      have := interlaced_unique_Q D ht (hf s hs).1 hi (hf s hs).2
      rw [this])
  funext b
  have hbb : D.Has (D.diag b) := Or.inr ⟨b, rfl⟩
  have hint := D.internal b
  unfold Internal at hint
  obtain ⟨t, ht, hts⟩ := exists_in D (a := (D.diag b).1) (b := (D.diag b).2) hbb hint.1
  obtain ⟨t', ht', hts'⟩ := exists_out D (a := (D.diag b).1) (b := (D.diag b).2) hbb (by
    intro e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only at e1 e2
    omega)
  obtain ⟨s, hs, hss⟩ := exists_out C (a := (D.diag b).1) (b := (D.diag b).1 + 1)
    (C.adj _ (by omega)) (by
      intro e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      omega)
  have hz : ∀ t, D.Tri t → (t.1 = (D.diag b).1 ∨ t.2.1 = (D.diag b).1 ∨ t.2.2 = (D.diag b).1) →
      cr (G t - F s) (P ((D.diag b).1 + 1) - P (D.diag b).1) = 0 := by
    intro t ht hv
    have h0 := hb s t (D.diag b).1 (by omega) hs (Or.inr hss) ht
    have h1 := ht.1
    have h2 := ht.2.1
    have h3 := ht.le
    have h4 := oc_eq_zero (N := 2*(n+3)) hX (g := 2*(D.diag b).1+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by intro m hm hmg; omega) h0
    rwa [merged_even, merged_even] at h4
  have z1 := hz t ht (Or.inl hts.1)
  have z2 := hz t' ht' (by
    rcases hts' with h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1))
  have hj := field_jump D Q lam (b := b) ht ht' hts hts'
  have h5 : lam b * cr (Q (D.diag b).2 - Q (D.diag b).1) (P ((D.diag b).1 + 1) - P (D.diag b).1) = 0 := by
    rw [← cr_smul_left, ← hj, cr_sub_left]
    rw [cr_sub_left] at z1 z2
    simp only [G] at z1 z2
    linarith
  have h6 : cr (P ((D.diag b).1 + 1) - P (D.diag b).1) (Q (D.diag b).2 - Q (D.diag b).1) ≠ 0 := by
    have := cross_ne (N := 2*(n+3)) hX (a := 2*(D.diag b).1) (b := 2*((D.diag b).1+1)) (g := 2*(D.diag b).1+1)
      (h := 2*(D.diag b).2+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [merged_even, merged_even, merged_odd, merged_odd] at this
  rcases mul_eq_zero.mp h5 with h | h
  · simpa using h
  · exact absurd (by simp only [cr] at h ⊢; linarith) h6

end EarLimit

-- ===== part I (new) =====
namespace EarLimit

open scoped BigOperators

/-! ## From nonsingularity to the sign -/

/-- a continuous function without a zero on [0,1] that is positive at one end is positive at the other -/
theorem pos_of_path {φ : ℝ → ℝ} (hc : Continuous φ) (hne : ∀ t, 0 ≤ t → t ≤ 1 → φ t ≠ 0) :
    (0 < φ 0 → 0 < φ 1) ∧ (0 < φ 1 → 0 < φ 0) := by
  constructor
  · intro h0
    by_contra h1
    push Not at h1
    have := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn (show (0:ℝ) ∈ Set.Icc (φ 1) (φ 0) from ⟨h1, h0.le⟩)
    obtain ⟨t, ht, h⟩ := this
    exact hne t ht.1 ht.2 h
  · intro h1
    by_contra h0
    push Not at h0
    have := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn (show (0:ℝ) ∈ Set.Icc (φ 0) (φ 1) from ⟨h0, h1.le⟩)
    obtain ⟨t, ht, h⟩ := this
    exact hne t ht.1 ht.2 h

theorem scaled_ne {n : ℕ} (C D : Triangulation n) (w w' : Edge → Edge → ℝ) (u v : Fin n → ℝ)
    (h : ∀ r s, w (C.diag r) (D.diag s) = u r * (v s * w' (C.diag r) (D.diag s)))
    (hne : (shWeighted C D w).det ≠ 0) : (shWeighted C D w').det ≠ 0 := by
  have h1 : (shWeighted C D w).det = (∏ r, u r) * ((∏ s, v s) * (shWeighted C D w').det) := by
    rw [← det_scale]
    congr 1
    ext r s
    simp only [shWeighted, h r s]
    ring
  intro h0
  apply hne
  rw [h1, h0, mul_zero, mul_zero]

theorem parabola_nonsingular {n : ℕ} (C D : Triangulation n) {p q : ℕ → ℝ} (hpq : Alternating (n+2) p q) :
    (shWeighted C D (distSum p q)).det ≠ 0 := by
  have h0 := area_nonsingular C D (parabola_convex hpq)
  refine scaled_ne C D _ (distSum p q)
    (fun r => |p (C.diag r).2 - p (C.diag r).1|) (fun s => |q (D.diag s).2 - q (D.diag s).1|)
    (fun r s => ?_) h0
  simp only [areaW, distSum]
  rw [← abs_mul, ← abs_mul]
  congr 1
  ring

theorem signedDELTA_eq {n : ℕ} (C D : Triangulation n) (p q : ℕ → ℝ) :
    signedDELTA C D p q = ((shear C D).det : ℝ) * (shWeighted C D (distSum p q)).det := by
  have hw : shWeighted C D (distSum p q) = weighted C D p q := rfl
  rw [hw]
  unfold signedDELTA DELTA
  rcases shear_det_unit n C D with h | h <;> rw [h] <;> simp

theorem shear_det_ne {n : ℕ} (C D : Triangulation n) : ((shear C D).det : ℝ) ≠ 0 := by
  rcases shear_det_unit n C D with h | h <;> rw [h] <;> norm_num

theorem Alternating.combo {m : ℕ} {p q p' q' : ℕ → ℝ} (h : Alternating m p q) (h' : Alternating m p' q')
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Alternating m (fun x => (1-t) * p x + t * p' x) (fun x => (1-t) * q x + t * q' x) := by
  have key : ∀ a b a' b' : ℝ, a < b → a' < b' → (1-t) * a + t * a' < (1-t) * b + t * b' := by
    intro a b a' b' hab hab'
    rcases eq_or_lt_of_le h0 with e | e
    · rw [← e]; linarith
    · have h2 := mul_lt_mul_of_pos_left hab' e
      have h3 := mul_le_mul_of_nonneg_left hab.le (by linarith : (0:ℝ) ≤ 1 - t)
      linarith
  exact ⟨fun j hj => key _ _ _ _ (h.1 j hj) (h'.1 j hj), fun j hj => key _ _ _ _ (h.2 j hj) (h'.2 j hj)⟩

/-- signedDELTA > 0 for every n, every pair of triangulations and every
alternating line order. -/
theorem area_parabola : AREA_PAR := by
  intro n C D p q hpq
  obtain ⟨U, _, ⟨g, hg⟩, hU⟩ := open_positive_gaps n C D
  obtain ⟨hgp, hgs⟩ := hU g hg
  have ha := positive_gaps_alternating g hgp
  let φ : ℝ → ℝ := fun t => signedDELTA C D (fun x => (1-t) * p x + t * pOf (n := n) g x)
    (fun x => (1-t) * q x + t * qOf (n := n) g x)
  have hφ : ∀ t, φ t = ((shear C D).det : ℝ) * (shWeighted C D (distSum
      (fun x => (1-t) * p x + t * pOf (n := n) g x) (fun x => (1-t) * q x + t * qOf (n := n) g x))).det :=
    fun t => signedDELTA_eq C D _ _
  have hc : Continuous φ := by
    have : φ = fun t => ((shear C D).det : ℝ) * (shWeighted C D (distSum
      (fun x => (1-t) * p x + t * pOf (n := n) g x) (fun x => (1-t) * q x + t * qOf (n := n) g x))).det := funext hφ
    rw [this]
    refine continuous_const.mul (Continuous.matrix_det ?_)
    refine continuous_matrix fun r s => ?_
    simp only [shWeighted, distSum]
    fun_prop
  have h := (pos_of_path hc (fun t h0 h1 => by
    rw [hφ]
    exact mul_ne_zero (shear_det_ne C D) (parabola_nonsingular C D (hpq.combo ha h0 h1)))).2
  have e1 : φ 1 = signedDELTA C D (pOf (n := n) g) (qOf (n := n) g) := by simp [φ]
  have e0 : φ 0 = signedDELTA C D p q := by simp [φ]
  rw [e1, e0] at h
  exact h hgs

/-! ## The circle arc -/

theorem hang_lt {n i j : ℕ} (h : i < j) : hang n i < hang n j := by
  have hL : (0:ℝ) < 2 * ((n:ℝ)+3) := by positivity
  have h1 : (i:ℝ) < j := by exact_mod_cast h
  unfold hang
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 Real.pi_pos) hL

theorem hang_diff_lt {n i j : ℕ} (hj : j < 2*(n+3)) : hang n j - hang n i < Real.pi := by
  have hL : (0:ℝ) < 2 * ((n:ℝ)+3) := by positivity
  have h2 : (j:ℝ) < 2 * ((n:ℝ)+3) := by exact_mod_cast hj
  have h3 : hang n j < Real.pi := by
    unfold hang
    rw [div_lt_iff₀ hL]
    exact mul_lt_mul_of_pos_left h2 Real.pi_pos
  have h4 : 0 ≤ hang n i := by unfold hang; positivity
  linarith

/-- the points of the regular 2L-gon with all angles multiplied by s -/
noncomputable def arcP (n : ℕ) (s : ℝ) (x : ℕ) : ℝ × ℝ := circ (2 * (s * hang n (2*x)))
noncomputable def arcQ (n : ℕ) (s : ℝ) (x : ℕ) : ℝ × ℝ := circ (2 * (s * hang n (2*x+1)))

theorem merged_arc (n : ℕ) (s : ℝ) (k : ℕ) : merged (arcP n s) (arcQ n s) k = circ (2 * (s * hang n k)) := by
  unfold merged arcP arcQ
  split_ifs with h
  · rw [show 2 * (k/2) = k by omega]
  · rw [show 2 * (k/2) + 1 = k by omega]

theorem arc_convex (n : ℕ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : StrictAltConvex n (arcP n s) (arcQ n s) := by
  have key : ∀ i j : ℕ, i < j → j < 2*(n+3) → 0 < Real.sin (s * hang n j - s * hang n i) := by
    intro i j hij hj
    have a1 : 0 < hang n j - hang n i := sub_pos.mpr (hang_lt hij)
    have a2 := hang_diff_lt (n := n) (i := i) hj
    rw [← mul_sub]
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos h0 a1)
    calc s * (hang n j - hang n i) ≤ 1 * (hang n j - hang n i) := mul_le_mul_of_nonneg_right h1 a1.le
      _ < Real.pi := by rw [one_mul]; exact a2
  intro i j k hij hjk hk
  rw [merged_arc, merged_arc, merged_arc, circ_orient]
  exact mul_pos (by norm_num) (mul_pos (key i j hij (by omega)) (mul_pos (key j k hjk hk) (key i k (by omega) hk)))

/-- the angle difference of a pair of chords -/
noncomputable def theta (n : ℕ) (a b : Edge) : ℝ :=
  hang n (2*b.1+1) + hang n (2*b.2+1) - (hang n (2*a.1) + hang n (2*a.2))

/-- the interpolating weight: |sin(s theta)| / s for s > 0 and |theta| for s = 0 -/
noncomputable def arcW (n : ℕ) (s : ℝ) (a b : Edge) : ℝ := |theta n a b * Real.sinc (s * theta n a b)|

theorem arc_nonsingular {n : ℕ} (C D : Triangulation n) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    (shWeighted C D (arcW n s)).det ≠ 0 := by
  refine scaled_ne C D _ (arcW n s)
    (fun r => 4 * |Real.sin (s * hang n (2*(C.diag r).2) - s * hang n (2*(C.diag r).1))|)
    (fun t => s * |Real.sin (s * hang n (2*(D.diag t).2+1) - s * hang n (2*(D.diag t).1+1))|)
    (fun r t => ?_) (area_nonsingular C D (arc_convex n h0 h1))
  simp only [areaW, arcP, arcQ]
  rw [circ_cross, abs_mul, abs_mul, abs_mul]
  have e : s * hang n (2*(D.diag t).1+1) + s * hang n (2*(D.diag t).2+1) - s * hang n (2*(C.diag r).1)
      - s * hang n (2*(C.diag r).2) = s * theta n (C.diag r) (D.diag t) := by
    unfold theta; ring
  rw [e]
  have e2 : |Real.sin (s * theta n (C.diag r) (D.diag t))| = s * arcW n s (C.diag r) (D.diag t) := by
    unfold arcW
    by_cases hz : s * theta n (C.diag r) (D.diag t) = 0
    · have : theta n (C.diag r) (D.diag t) = 0 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact absurd h h0.ne'
        · exact h
      rw [this]; simp
    · rw [Real.sinc_of_ne_zero hz]
      rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0]
      congr 1
      have : theta n (C.diag r) (D.diag t) ≠ 0 := fun h => hz (by rw [h, mul_zero])
      field_simp
  rw [e2, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  ring

/-- for every n and every pair of
triangulations det sh * det[sh(a,b) sin(pi E(a,b) / L)] > 0 with E = (u+v+1-i-j) mod L, L = n+3. -/
theorem area_regular : AREA_REG := by
  intro n C D
  let φ : ℝ → ℝ := fun s => ((shear C D).det : ℝ) * (shWeighted C D (arcW n s)).det
  have hc : Continuous φ := by
    refine continuous_const.mul (Continuous.matrix_det ?_)
    refine continuous_matrix fun r s => ?_
    simp only [shWeighted, arcW]
    refine continuous_const.mul (continuous_abs.comp (continuous_const.mul ?_))
    exact Real.continuous_sinc.comp (continuous_id.mul continuous_const)
  have halt : Alternating (n+2) (fun x => hang n (2*x)) (fun x => hang n (2*x+1)) :=
    ⟨fun j _ => hang_lt (by omega), fun j _ => hang_lt (by omega)⟩
  have h0 : 0 < φ 0 := by
    have h := area_parabola n C D _ _ halt
    rw [signedDELTA_eq] at h
    have e : shWeighted C D (arcW n 0) =
        shWeighted C D (distSum (fun x => hang n (2*x)) (fun x => hang n (2*x+1))) := by
      ext r s
      simp [shWeighted, arcW, distSum, theta]
    simp only [φ]
    rw [e]
    exact h
  have h1 := (pos_of_path hc (fun s hs0 hs1 => by
    rcases eq_or_lt_of_le hs0 with e | e
    · rw [← e]; exact h0.ne'
    · exact mul_ne_zero (shear_det_ne C D) (arc_nonsingular C D e hs1))).1 h0
  have e : shWeighted C D (arcW n 1) = shWeighted C D (regW n) := by
    ext r s
    simp only [shWeighted]
    congr 1
    have hE : theta n (C.diag r) (D.diag s) =
        Real.pi * ((stepE (C.diag r) (D.diag s) : ℤ):ℝ) / ((n:ℝ)+3) := by
      have hL : ((n:ℝ)+3) ≠ 0 := by positivity
      unfold theta hang stepE
      push_cast
      field_simp
      ring
    unfold regW arcW
    rw [← abs_sin_emod, one_mul, ← hE]
    by_cases hz : theta n (C.diag r) (D.diag s) = 0
    · rw [hz]; simp
    · rw [Real.sinc_of_ne_zero hz]
      congr 1
      field_simp
  simp only [φ] at h1
  rw [e] at h1
  exact h1

theorem area_regular_unsigned (n : ℕ) (C D : Triangulation n) :
    0 < ((absShear C D).det : ℝ) * (absWeighted C D (regW n)).det := by
  rw [← signed_eq_unsigned]
  exact area_regular n C D

end EarLimit

-- ===== part J (new) =====
namespace EarLimit

open scoped BigOperators
open Filter Topology

/-! ## The area form at every strictly convex alternating position -/

theorem pos_of_preconnected {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] {φ : S → ℝ}
    (hc : Continuous φ) (hne : ∀ t, φ t ≠ 0) {a b : S} (h : 0 < φ a) : 0 < φ b := by
  by_contra hb
  push Not at hb
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨b, hb⟩ ⟨a, h.le⟩
  exact hne t ht

theorem merged_split (X : ℕ → ℝ × ℝ) (k : ℕ) :
    merged (fun x => X (2*x)) (fun x => X (2*x+1)) k = X k := by
  unfold merged
  split_ifs with h
  · simp only; rw [show 2 * (k/2) = k by omega]
  · simp only; rw [show 2 * (k/2) + 1 = k by omega]

/-- the area form of a merged sequence -/
noncomputable def AF {n : ℕ} (C D : Triangulation n) (X : ℕ → ℝ × ℝ) : ℝ :=
  ((shear C D).det : ℝ) * (shWeighted C D (areaW (fun x => X (2*x)) (fun x => X (2*x+1)))).det

theorem AF_ne {n : ℕ} (C D : Triangulation n) {X : ℕ → ℝ × ℝ} (hX : Convex6 X (2*(n+3))) : AF C D X ≠ 0 := by
  refine mul_ne_zero (shear_det_ne C D) (area_nonsingular C D ?_)
  intro i j k h1 h2 h3
  rw [merged_split, merged_split, merged_split]
  exact hX i j k h1 h2 h3

theorem AF_continuous {n : ℕ} (C D : Triangulation n) {S : Type*} [TopologicalSpace S]
    (X : S → ℕ → ℝ × ℝ) (h : ∀ m, m < 2*(n+3) → Continuous fun t => X t m) :
    Continuous fun t => AF C D (X t) := by
  unfold AF
  refine continuous_const.mul (Continuous.matrix_det ?_)
  refine continuous_matrix fun r s => ?_
  have h1 := C.internal r
  have h2 := D.internal s
  unfold Internal at h1 h2
  have c1 := h (2*(C.diag r).1) (by omega)
  have c2 := h (2*(C.diag r).2) (by omega)
  have c3 := h (2*(D.diag s).1+1) (by omega)
  have c4 := h (2*(D.diag s).2+1) (by omega)
  simp only [shWeighted, areaW]
  exact continuous_const.mul (continuous_abs.comp
    (((c2.fst.sub c1.fst).mul (c4.snd.sub c3.snd)).sub ((c2.snd.sub c1.snd).mul (c4.fst.sub c3.fst))))

/-- a point V outside the edge X_0 X_(N-1) that sees the points in counterclockwise order -/
theorem exists_view {X : ℕ → ℝ × ℝ} {N : ℕ} (hN : 3 ≤ N) (hX : Convex6 X N) :
    ∃ V : ℝ × ℝ, ∀ i j, i < j → j < N → 0 < orient V (X i) (X j) := by
  let V : ℝ → ℝ × ℝ := fun ε =>
    ((1+ε) * (((X 0).1 + (X (N-1)).1) / 2) - ε * (X 1).1, (1+ε) * (((X 0).2 + (X (N-1)).2) / 2) - ε * (X 1).2)
  have hV : ∀ ε i j, orient (V ε) (X i) (X j) =
      (1+ε) * ((orient (X 0) (X i) (X j) + orient (X (N-1)) (X i) (X j)) / 2) - ε * orient (X 1) (X i) (X j) := by
    intro ε i j
    simp only [V, orient]; ring
  have hev : ∀ i j, i < j → j < N → ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < orient (V ε) (X i) (X j) := by
    intro i j hij hj
    by_cases hc : i = 0 ∧ j = N-1
    · obtain ⟨rfl, rfl⟩ := hc
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0:ℝ) < ε := hε
      rw [hV]
      have e1 : orient (X 0) (X 0) (X (N-1)) = 0 := by simp only [orient]; ring
      have e2 : orient (X (N-1)) (X 0) (X (N-1)) = 0 := by simp only [orient]; ring
      have e3 : orient (X 1) (X 0) (X (N-1)) = - orient (X 0) (X 1) (X (N-1)) := by simp only [orient]; ring
      have e4 := hX 0 1 (N-1) (by omega) (by omega) (by omega)
      rw [e1, e2, e3]
      have := mul_pos hε' e4
      linarith
    · have h0 : 0 < orient (V 0) (X i) (X j) := by
        rw [hV]
        have a1 : 0 ≤ orient (X 0) (X i) (X j) := by
          rcases Nat.eq_zero_or_pos i with rfl | hi
          · have : orient (X 0) (X 0) (X j) = 0 := by simp only [orient]; ring
            rw [this]
          · exact (hX 0 i j hi hij hj).le
        have a2 : 0 ≤ orient (X (N-1)) (X i) (X j) := by
          by_cases hj' : j = N-1
          · have : orient (X (N-1)) (X i) (X j) = 0 := by rw [hj']; simp only [orient]; ring
            rw [this]
          · exact (cyc_pos hX (i := N-1) (j := i) (k := j) (by omega) (by omega) hj (by omega)).le
        have a3 : 0 < orient (X 0) (X i) (X j) + orient (X (N-1)) (X i) (X j) := by
          by_cases hi : i = 0
          · have hj' : j ≠ N-1 := fun h => hc ⟨hi, h⟩
            have := cyc_pos hX (i := N-1) (j := i) (k := j) (by omega) (by omega) hj (by omega)
            linarith
          · have := hX 0 i j (by omega) hij hj
            linarith
        linarith
      have hcont : Continuous fun ε => orient (V ε) (X i) (X j) := by
        simp only [hV]; fun_prop
      have := (hcont.tendsto 0).eventually (lt_mem_nhds h0)
      exact this.filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i < j → 0 < orient (V ε) (X i) (X j) := by
    rw [Filter.eventually_all_finset]
    intro i _
    rw [Filter.eventually_all_finset]
    intro j hj
    by_cases hij : i < j
    · filter_upwards [hev i j hij (Finset.mem_range.mp hj)] with ε h _ using h
    · exact Filter.Eventually.of_forall fun ε h => absurd h hij
  obtain ⟨ε, hε⟩ := hall.exists
  exact ⟨V ε, fun i j hij hj => hε i (Finset.mem_range.mpr (by omega)) j (Finset.mem_range.mpr hj) hij⟩

/-- the area form is positive when the points are a_m a + b_m b + O with increasing a_m and convex b_m -/
theorem AF_graph {n : ℕ} (C D : Triangulation n) (O a b : ℝ × ℝ) (hab : cr a b = 1) (α β : ℕ → ℝ)
    (hα : ∀ i j, i < j → j < 2*(n+3) → α i < α j)
    (hc : Convex6 (fun m => O + (α m • a + β m • b)) (2*(n+3))) :
    0 < AF C D (fun m => O + (α m • a + β m • b)) := by
  let Z : unitInterval → ℕ → ℝ × ℝ := fun s m => O + (α m • a + ((1 - (s:ℝ)) * β m + s * (α m)^2) • b)
  have hdet : ∀ x y z x' y' z' : ℝ, orient (O + (x • a + x' • b)) (O + (y • a + y' • b)) (O + (z • a + z' • b)) =
      ((y - x) * (z' - x') - (y' - x') * (z - x)) * cr a b := by
    intro x y z x' y' z'
    simp only [orient, cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hZ : ∀ s, Convex6 (Z s) (2*(n+3)) := by
    intro s i j k hij hjk hk
    have h1 := hc i j k hij hjk hk
    simp only [hdet, hab, mul_one] at h1
    simp only [Z, hdet, hab, mul_one]
    have h2 := hα i j hij (by omega)
    have h3 := hα j k hjk hk
    have h4 : 0 < (α j - α i) * ((α k - α i) * (α k - α j)) :=
      mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
    have e : (α j - α i) * ((1 - (s:ℝ)) * β k + s * α k ^ 2 - ((1 - (s:ℝ)) * β i + s * α i ^ 2)) -
        ((1 - (s:ℝ)) * β j + s * α j ^ 2 - ((1 - (s:ℝ)) * β i + s * α i ^ 2)) * (α k - α i) =
        (1 - (s:ℝ)) * ((α j - α i) * (β k - β i) - (β j - β i) * (α k - α i)) +
          s * ((α j - α i) * ((α k - α i) * (α k - α j))) := by ring
    rw [e]
    have s0 := s.2.1
    have s1 := s.2.2
    rcases eq_or_lt_of_le s0 with e0 | e0
    · rw [← e0]; linarith
    · have := mul_pos e0 h4
      have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (s:ℝ)) h1.le
      linarith
  have hcont : Continuous fun s => AF C D (Z s) := by
    apply AF_continuous
    intro m _
    simp only [Z]
    fun_prop
  have hend : 0 < AF C D (Z 1) := by
    have halt : Alternating (n+2) (fun x => α (2*x)) (fun x => α (2*x+1)) :=
      ⟨fun j hj => hα _ _ (by omega) (by omega), fun j hj => hα _ _ (by omega) (by omega)⟩
    have h := area_parabola n C D _ _ halt
    rw [signedDELTA_eq, signed_eq_unsigned] at h
    unfold AF
    rw [signed_eq_unsigned]
    -- the weights agree up to positive row and column factors
    have hw : ∀ r s, areaW (fun x => Z 1 (2*x)) (fun x => Z 1 (2*x+1)) (C.diag r) (D.diag s) =
        (α (2*(C.diag r).2) - α (2*(C.diag r).1)) * ((α (2*(D.diag s).2+1) - α (2*(D.diag s).1+1)) *
          distSum (fun x => α (2*x)) (fun x => α (2*x+1)) (C.diag r) (D.diag s)) := by
      intro r s
      have h1 := C.internal r
      have h2 := D.internal s
      unfold Internal at h1 h2
      have p1 := hα (2*(C.diag r).1) (2*(C.diag r).2) (by omega) (by omega)
      have p2 := hα (2*(D.diag s).1+1) (2*(D.diag s).2+1) (by omega) (by omega)
      have e : areaW (fun x => Z 1 (2*x)) (fun x => Z 1 (2*x+1)) (C.diag r) (D.diag s) =
          |((α (2*(C.diag r).2) - α (2*(C.diag r).1)) * ((α (2*(D.diag s).2+1) - α (2*(D.diag s).1+1)) *
            (α (2*(D.diag s).1+1) + α (2*(D.diag s).2+1) - (α (2*(C.diag r).1) + α (2*(C.diag r).2))))) * cr a b| := by
        simp only [areaW, Z]
        congr 1
        simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Set.Icc.coe_one]
        ring
      rw [e, hab, mul_one, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr p1), abs_of_pos (sub_pos.mpr p2)]
      rfl
    have hu : ∀ r, 0 < (α (2*(C.diag r).2) - α (2*(C.diag r).1))⁻¹ := fun r => by
      have h1 := C.internal r
      unfold Internal at h1
      exact inv_pos.mpr (sub_pos.mpr (hα _ _ (by omega) (by omega)))
    have hv : ∀ s, 0 < (α (2*(D.diag s).2+1) - α (2*(D.diag s).1+1))⁻¹ := fun s => by
      have h2 := D.internal s
      unfold Internal at h2
      exact inv_pos.mpr (sub_pos.mpr (hα _ _ (by omega) (by omega)))
    refine scaled_pos C D _ _ _ _ hu hv (fun r s => ?_) h
    rw [hw r s]
    have := (inv_pos.mp (hu r)).ne'
    have := (inv_pos.mp (hv s)).ne'
    field_simp
  have h0 := pos_of_preconnected hcont (fun s => AF_ne C D (hZ s)) (b := 0) hend
  have e0 : Z 0 = fun m => O + (α m • a + β m • b) := by
    funext m
    simp [Z]
  rwa [e0] at h0

theorem area_form : AREA := by
  intro n C D P Q hPQ
  rw [← signed_eq_unsigned]
  let X := merged P Q
  have hX : Convex6 X (2*(n+3)) := hPQ
  have hAF : ((shear C D).det : ℝ) * (shWeighted C D (areaW P Q)).det = AF C D X := by
    unfold AF
    have e1 : (fun x => X (2*x)) = P := by funext x; exact merged_even P Q x
    have e2 : (fun x => X (2*x+1)) = Q := by funext x; exact merged_odd P Q x
    rw [e1, e2]
  rw [hAF]
  obtain ⟨V, hV⟩ := exists_view (by omega) hX
  -- the affine function that is positive on all points and vanishes at V
  let l : ℕ → ℝ := fun m => cr (X 0 - X (2*(n+3)-1)) (X m - V)
  have hl : ∀ m, m < 2*(n+3) → 0 < l m := by
    intro m hm
    have e : l m = orient V (X 0) (X m) + orient V (X m) (X (2*(n+3)-1)) := by
      simp only [l, cr, orient, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e]
    have z : ∀ p : ℝ × ℝ, orient V p p = 0 := by intro p; simp only [orient]; ring
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · rw [z, zero_add]; exact hV 0 _ (by omega) (by omega)
    · have h1 := hV 0 m h0 hm
      by_cases h2 : m = 2*(n+3)-1
      · rw [← h2, z, add_zero]; exact h1
      · exact add_pos h1 (hV m _ (by omega) (by omega))
  let b : ℝ × ℝ := V - X 0
  have hb : 0 < b.1^2 + b.2^2 := by
    have h1 := hV 0 1 (by omega) (by omega)
    by_contra h
    push Not at h
    have b1 : b.1 = 0 := by nlinarith [sq_nonneg b.1, sq_nonneg b.2]
    have b2 : b.2 = 0 := by nlinarith [sq_nonneg b.1, sq_nonneg b.2]
    simp only [b, Prod.fst_sub, Prod.snd_sub] at b1 b2
    have : orient V (X 0) (X 1) = 0 := by
      simp only [orient]
      rw [show (X 0).1 - V.1 = 0 by linarith, show (X 0).2 - V.2 = 0 by linarith]; ring
    linarith
  let a : ℝ × ℝ := (b.2 / (b.1^2+b.2^2), - b.1 / (b.1^2+b.2^2))
  have hab : cr a b = 1 := by
    simp only [cr, a]
    field_simp
    ring
  -- the projective path
  let w : unitInterval → ℕ → ℝ := fun t m => (1 - (t:ℝ)) + t * l m
  have hw : ∀ t m, m < 2*(n+3) → 0 < w t m := by
    intro t m hm
    have t0 := t.2.1
    have t1 := t.2.2
    have h := hl m hm
    simp only [w]
    rcases eq_or_lt_of_le t0 with e | e
    · rw [← e]; norm_num
    · have := mul_pos e h
      linarith
  let Y : unitInterval → ℕ → ℝ × ℝ := fun t m => X 0 + (w t m)⁻¹ • (X m - X 0)
  have hY : ∀ t, Convex6 (Y t) (2*(n+3)) := by
    intro t i j k hij hjk hk
    have h1 := hX i j k hij hjk hk
    have wi := hw t i (by omega)
    have wj := hw t j (by omega)
    have wk := hw t k hk
    have w0 := hw t 0 (by omega)
    have e : orient (Y t i) (Y t j) (Y t k) =
        (w t 0 * orient (X i) (X j) (X k)) / (w t i * w t j * w t k) := by
      have ei : w t i = w t 0 + t * cr (X 0 - X (2*(n+3)-1)) (X i - X 0) := by
        simp only [w, l, cr, Prod.fst_sub, Prod.snd_sub]; ring
      have ej : w t j = w t 0 + t * cr (X 0 - X (2*(n+3)-1)) (X j - X 0) := by
        simp only [w, l, cr, Prod.fst_sub, Prod.snd_sub]; ring
      have ek : w t k = w t 0 + t * cr (X 0 - X (2*(n+3)-1)) (X k - X 0) := by
        simp only [w, l, cr, Prod.fst_sub, Prod.snd_sub]; ring
      simp only [Y, orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul]
      rw [eq_div_iff (by positivity)]
      have hi := wi.ne'
      have hj := wj.ne'
      have hk' := wk.ne'
      generalize w t i = p at *
      generalize w t j = q at *
      generalize w t k = r at *
      generalize w t 0 = z at *
      field_simp
      rw [ei, ej, ek]
      simp only [cr, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e]
    exact div_pos (mul_pos w0 h1) (mul_pos (mul_pos wi wj) wk)
  have hcont : Continuous fun t => AF C D (Y t) := by
    apply AF_continuous
    intro m hm
    simp only [Y]
    refine continuous_const.add (Continuous.smul (Continuous.inv₀ ?_ fun t => (hw t m hm).ne') continuous_const)
    simp only [w]
    fun_prop
  -- the end point is a graph over the direction b
  let α : ℕ → ℝ := fun m => (l m)⁻¹ * cr (X m - X 0) b
  let β : ℕ → ℝ := fun m => (l m)⁻¹ * cr a (X m - X 0)
  have hY1 : Y 1 = fun m => X 0 + (α m • a + β m • b) := by
    funext m
    have key : ∀ u : ℝ × ℝ, u = cr u b • a + cr a u • b := by
      intro u
      have h := hab
      simp only [cr] at h
      ext
      · simp only [cr, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (-u.1) * h
      · simp only [cr, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination (-u.2) * h
    have e : w 1 m = l m := by simp [w]
    simp only [Y, α, β, e]
    rw [mul_smul, mul_smul, ← smul_add, ← key]
  have hα : ∀ i j, i < j → j < 2*(n+3) → α i < α j := by
    intro i j hij hj
    have li := hl i (by omega)
    have lj := hl j hj
    have l0 := hl 0 (by omega)
    have h1 := hV i j hij hj
    have e : cr (X j - X 0) b * l i - cr (X i - X 0) b * l j = l 0 * orient V (X i) (X j) := by
      simp only [l, b, cr, orient, Prod.fst_sub, Prod.snd_sub]; ring
    have h2 : 0 < cr (X j - X 0) b * l i - cr (X i - X 0) b * l j := by rw [e]; exact mul_pos l0 h1
    simp only [α]
    rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ li lj]
    linarith
  have hend : 0 < AF C D (Y 1) := by
    have hc := hY 1
    rw [hY1] at hc ⊢
    exact AF_graph C D (X 0) a b hab α β hα hc
  have h0 := pos_of_preconnected hcont (fun t => AF_ne C D (hY t)) (b := 0) hend
  have e0 : Y 0 = X := by
    funext m
    simp [Y, w]
  rwa [e0] at h0

end EarLimit

-- ===== part K (new) =====
namespace EarLimit

/-! ## Fidelity lemmas -/

/-- absShear is the matrix A of the hand claim: 1 if b = (Q_u,Q_v) separates P_i from P_j and P_k from P_l
(k, l the third vertices of the triangles of C at a = (P_i,P_j)), else 0. `Ins u v m` is u < m <= v. -/
theorem absShear_eq {n : ℕ} (C D : Triangulation n) (r s : Fin n) :
    (absShear C D r s = 1 ∧
      ((Ins (D.diag s).1 (D.diag s).2 (C.diag r).1 ↔ ¬ Ins (D.diag s).1 (D.diag s).2 (C.diag r).2) ∧
       (Ins (D.diag s).1 (D.diag s).2 (inside C (C.diag r)) ↔
          ¬ Ins (D.diag s).1 (D.diag s).2 (outside C (C.diag r))))) ∨
    (absShear C D r s = 0 ∧
      ¬ ((Ins (D.diag s).1 (D.diag s).2 (C.diag r).1 ↔ ¬ Ins (D.diag s).1 (D.diag s).2 (C.diag r).2) ∧
       (Ins (D.diag s).1 (D.diag s).2 (inside C (C.diag r)) ↔
          ¬ Ins (D.diag s).1 (D.diag s).2 (outside C (C.diag r))))) := by
  have hI := inside_diag C r
  have hO := outside_diag C r
  have hob := (D.has_order (Or.inr ⟨s, rfl⟩ : D.Has (D.diag s))).1
  have h1 := shearAt_one_iff (a := (C.diag r).1) (k := inside C (C.diag r)) (b := (C.diag r).2)
    (l := outside C (C.diag r)) (x := (D.diag s).1) (y := (D.diag s).2) hob hI.1 hI.2.1 hO.1
  have h2 := shearAt_neg_iff (a := (C.diag r).1) (k := inside C (C.diag r)) (b := (C.diag r).2)
    (l := outside C (C.diag r)) (x := (D.diag s).1) (y := (D.diag s).2) hob hI.1 hI.2.1 hO.1
  have he : shear C D r s = shearAt (C.diag r).1 (inside C (C.diag r)) (C.diag r).2
      (outside C (C.diag r)) (D.diag s).1 (D.diag s).2 := rfl
  have hO1 := hO.1
  have hI1 := hI.1
  have hI2 := hI.2.1
  rcases shear_values C D r s with h | h | h
  · left
    refine ⟨by simp [absShear, h], ?_⟩
    have := h1.mp (he ▸ h)
    tauto
  · left
    refine ⟨by simp [absShear, h], ?_⟩
    have := h2.mp (he ▸ h)
    tauto
  · right
    refine ⟨by simp [absShear, h], ?_⟩
    have n1 := mt h1.mpr (by rw [← he, h]; norm_num)
    have n2 := mt h2.mpr (by rw [← he, h]; norm_num)
    simp only [Ins] at *
    omega

/-- there is a triangulation and a strictly convex alternating position -/
theorem area_not_vacuous : Nonempty (Triangulation 1) ∧ ∃ P Q, StrictAltConvex 1 P Q := by
  refine ⟨⟨⟨fun _ => (0,2), fun a b _ => Subsingleton.elim a b, fun _ => ?_, fun _ _ => ?_⟩⟩, _, _, regular_convex 1⟩
  · simp [Internal]
  · simp [Cross]

end EarLimit
