/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic
public import Library.StepsL1l.M034

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM4AAux

open DNM1 DNM2 DNM4A DNM1Aux

theorem faceOrb (hb : BIJ) {n : ℕ} (hn : 4 ≤ n) {f : Finset PE}
    (hf : f ⊆ polyElems n) (hc : IsCompat n f) (y : PE → Vec n) :
    IsFace n (cfg n f y) ↔ ∃ u : SPerm n, IsEven u ∧ ∀ E ∈ f, y E = spAct u (xtwo n E) := by
  classical
  constructor
  · rintro ⟨t, ht, _, u, hu, he⟩
    refine ⟨u, hu, ?_⟩
    intro E hE
    have h : (Theta n E, y E) ∈ cfg n f y := Finset.mem_image_of_mem _ hE
    rw [he] at h
    obtain ⟨F, hF, eq⟩ := Finset.mem_image.mp h
    have e : F = E := (hb n hn).2.1 (ht hF) (hf hE) (congrArg Prod.fst eq)
    subst F
    exact (congrArg Prod.snd eq).symm
  · rintro ⟨u, hu, hy⟩
    exact ⟨f, hf, hc, u, hu, Finset.image_congr fun E hE => by rw [hy E hE]⟩

def short (n : ℕ) (E : PE) := 2 ≤ plen n E ∧ plen n E ≤ n-1

theorem short_of {n : ℕ} {E : PE} (he : E ∈ polyElems n) (hp : isChord E = true) :
    short n E := by
  cases E with
  | P v L => exact (p_mem.mp he).2
  | D v c => contradiction

def pos (n : ℕ) (E : PE) (k : ℕ) := wrep n E - 1 + (k : ℤ)

theorem coord {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : short n E)
    {k : ℕ} (hk : k < plen n E - 1) :
    ∃ i s, i ≤ n-2 ∧ loc n (pos n E k) i s ∧ uvec n (pos n E k) = one n i s := by
  have h := rep_bounds hn E
  unfold short at he
  exact locate hn (by dsimp [lo,pos]; omega) (by dsimp [hi,m,pos]; omega)

theorem loc_unique {n i j : ℕ} {p s t : ℤ} (hi' : i ≤ n-2) (hj : j ≤ n-2)
    (hn : 4 ≤ n) (hs : loc n p i s) (ht : loc n p j t) : i = j ∧ s = t := by
  dsimp [loc,K,m] at hs ht
  omega

private theorem pos_unique {n : ℕ} {E : PE} (he : short n E) {a b i : ℕ}
    {s t : ℤ} (ha : a < plen n E-1) (hb : b < plen n E-1)
    (hs : loc n (pos n E a) i s) (ht : loc n (pos n E b) i t) : a = b := by
  dsimp [loc,K,m,pos] at hs ht
  unfold short at he
  omega

def occ (n : ℕ) (E : PE) (i : Fin n) (t : ℤ) : Prop :=
  i.val ≤ n-2 ∧ ∃ k < plen n E-1, loc n (pos n E k) i.val t

private theorem sum_occ {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : short n E) {i : Fin n} {t : ℤ}
    (h : occ n E i t) : usum n E i = t := by
  obtain ⟨hi',a,ha,hs⟩ := h
  change (∑ k ∈ Finset.range (plen n E-1), uvec n (pos n E k)) i = t
  rw [Finset.sum_apply, Finset.sum_eq_single a]
  · obtain ⟨j,b,hj,ht,hu⟩ := coord hn he ha
    obtain ⟨rfl,rfl⟩ := loc_unique hi' hj hn hs ht
    simp [hu,one]
  · intro b hb hba
    obtain ⟨j,t',hj,ht,hu⟩ := coord hn he (Finset.mem_range.mp hb)
    have hij : i.val ≠ j := by
      rintro rfl
      exact hba (pos_unique he (Finset.mem_range.mp hb) ha ht hs)
    simp [hu,one,hij]
  · simp [ha]

theorem occ_of_sum {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : short n E) (i : Fin n)
    (h : usum n E i ≠ 0) : occ n E i (usum n E i) := by
  classical
  have hh : ∃ k < plen n E-1, uvec n (pos n E k) i ≠ 0 := by
    by_contra! no
    apply h
    unfold usum
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun k hk => no k (Finset.mem_range.mp hk)
  obtain ⟨k,hk,hv⟩ := hh
  obtain ⟨j,t,hj,ht,hu⟩ := coord hn he hk
  have hij : i.val = j := by by_contra hne; simp [hu,one,hne] at hv
  subst j
  have ho : occ n E i t := ⟨hj,k,hk,ht⟩
  rwa [sum_occ hn he ho]

theorem frame_scale {n : ℕ} {E : PE} (hp : isChord E = true) (i : Fin n) :
    xtwo n E i = 2 * usum n E i := by cases E <;> first | rfl | contradiction

def sgn (s : Bool) : ℤ := if s then -1 else 1

theorem frame_lab {n : ℕ} {E : PE} (hp : isChord E = true) (s : Bool) (i : Fin n) :
    lab (xtwo n E) s i = sgn s * usum n E i := by simp [lab,sgn,frame_scale hp]

theorem frame_shape {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : short n E)
    (hp : isChord E = true) :
    (∀ i, xtwo n E i = 0 ∨ xtwo n E i = 2 ∨ xtwo n E i = -2) ∧
    (Finset.univ.filter fun i => xtwo n E i ≠ 0).card = plen n E-1 := by
  classical
  let r := plen n E-1
  choose I T hI ht hu using fun k : Fin r => coord hn he k.isLt
  let j (k : Fin r) : Fin n := ⟨I k, by have := hI k; omega⟩
  have ho (k : Fin r) : occ n E (j k) (T k) := ⟨hI k,k,k.isLt,ht k⟩
  constructor
  · intro i
    rw [frame_scale hp]
    by_cases hz : usum n E i = 0
    · simp [hz]
    · obtain ⟨_,k,_,h⟩ := occ_of_sum hn he i hz
      rcases loc_sign h with h | h <;> simp [h]
  · have eq : (Finset.univ.filter fun i => xtwo n E i ≠ 0) = Finset.univ.image j := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · intro h
        rw [frame_scale hp] at h
        obtain ⟨hi',k,hk,hs⟩ := occ_of_sum hn he i (by omega)
        let a : Fin r := ⟨k,hk⟩
        exact ⟨a,Fin.ext (loc_unique (hI a) hi' hn (ht a) hs).1⟩
      · rintro ⟨k,rfl⟩
        rw [frame_scale hp,sum_occ hn he (ho k)]
        rcases loc_sign (ht k) with h | h <;> simp [h]
    rw [eq,Finset.card_image_of_injective]
    · simp [r]
    · intro a b hab
      have hh : I a = I b := congrArg Fin.val hab
      exact Fin.ext (pos_unique he a.isLt b.isLt (hh ▸ ht a) (ht b))

theorem frame_zero {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : short n E)
    (hp : isChord E = true) : xtwo n E ⟨n-1,by omega⟩ = 0 := by
  rw [frame_scale hp]
  by_contra h
  have hh := (occ_of_sum hn he ⟨n-1,by omega⟩ (by omega)).1
  dsimp at hh
  omega

theorem transport {n : ℕ} {f : Finset PE} {v y : PE → Vec n} (u : SPerm n)
    (eq : ∀ E ∈ f, y E = spAct u (v E)) (h₁ : L1 n f v) (h₂ : L2 n f v) :
    L1 n f y ∧ L2 n f y := by
  classical
  have act (E) (hE : E ∈ f) (j : Fin n) : y E j = sgn (u.2 j) * v E (u.1.symm j) := by
    rw [eq E hE]; rfl
  have labs (E) (hE : E ∈ f) (s : Bool) (j : Fin n) :
      lab (y E) s j = sgn (u.2 j) * lab (v E) s (u.1.symm j) := by
    simp only [lab,act E hE]
    rcases (h₁ E hE).1 (u.1.symm j) with h|h|h <;>
      rw [h] <;> cases s <;> cases u.2 j <;> decide
  constructor
  · intro E hE
    constructor
    · intro j
      rw [act E hE]
      rcases (h₁ E hE).1 (u.1.symm j) with h|h|h <;> rw [h] <;> cases u.2 j <;> decide
    · have e : (Finset.univ.filter fun i => y E i ≠ 0) =
          (Finset.univ.filter fun i => v E i ≠ 0).map u.1.toEmbedding := by
        ext j
        simp [act E hE,sgn,Finset.mem_map_equiv,ite_mul]
        split <;> simp
      rw [e,Finset.card_map,(h₁ E hE).2]
  · intro E hE F hF s t
    have old := h₂ E hE F hF s t
    constructor
    · intro rel j hj
      rw [labs F hF] at hj
      rw [labs E hE,labs F hF,old.1 rel _ (right_ne_zero_of_mul hj)]
    · intro rel j hj
      rw [labs F hF] at hj
      have h := old.2 rel _ (right_ne_zero_of_mul hj)
      rw [labs E hE,labs F hF]
      cases u.2 j <;> simpa [sgn] using h

theorem parity {n : ℕ} {f : Finset PE} {v y : PE → Vec n}
    (z : Fin n) (hz : ∀ E ∈ f, v E z = 0) (u : SPerm n)
    (hy : ∀ E ∈ f, y E = spAct u (v E)) :
    ∃ w : SPerm n, IsEven w ∧ ∀ E ∈ f, y E = spAct w (v E) := by
  classical
  by_cases h : IsEven u
  · exact ⟨u,h,hy⟩
  let j := u.1 z
  let w : SPerm n := (u.1,fun i => if i = j then !u.2 i else u.2 i)
  refine ⟨w,?_,?_⟩
  · let A := Finset.univ.filter (fun i => u.2 i = true)
    change A.card % 2 ≠ 0 at h
    change (Finset.univ.filter (fun i => (if i=j then !u.2 i else u.2 i) = true)).card % 2 = 0
    cases hj : u.2 j with
    | false =>
      have e : (Finset.univ.filter (fun i => (if i=j then !u.2 i else u.2 i) = true)) =
          insert j A := by ext i; by_cases hi : i=j <;> simp [A,hi,hj]
      rw [e,Finset.card_insert_of_notMem (by simp [A,hj])]
      omega
    | true =>
      have e : (Finset.univ.filter (fun i => (if i=j then !u.2 i else u.2 i) = true)) =
          A.erase j := by ext i; by_cases hi : i=j <;> simp [A,hi,hj]
      rw [e,Finset.card_erase_of_mem (by simp [A,hj])]
      omega
  · intro E hE
    rw [hy E hE]
    funext i
    by_cases hi : i = j
    · subst i; simp [spAct,w,j,hz E hE]
    · simp [spAct,w,hi]

def edge (n : ℕ) (a : ℤ) := (a % (2*(n : ℤ))).toNat
def arc (n : ℕ) (a : ℤ) (L : ℕ) := (Finset.range L).image fun k : ℕ => edge n (a+k)

theorem mem_arc {n L : ℕ} {a z : ℤ} (ha : a ≤ z) (hb : z < a+L) :
    edge n z ∈ arc n a L := by
  exact Finset.mem_image.mpr ⟨(z-a).toNat, Finset.mem_range.mpr (by omega),
    congrArg (edge n) (by omega)⟩

theorem small_edge {n : ℕ} (hn : 4 ≤ n) {a b : ℤ}
    (hl : -(2*(n : ℤ)) < a-b) (hr : a-b < 2*(n : ℤ)) (h : edge n a = edge n b) : a=b := by
  have ha := Int.emod_nonneg a (show 2*(n : ℤ) ≠ 0 by omega)
  have hb := Int.emod_nonneg b (show 2*(n : ℤ) ≠ 0 by omega)
  unfold edge at h
  have hab : a % (2*(n : ℤ)) = b % (2*(n : ℤ)) := by omega
  have modz : ∀ (x y : ℤ), x % (2*(n : ℤ)) = y % (2*(n : ℤ)) → (x-y) % (2*(n : ℤ)) = 0 := by
    intro x y hh
    rw [Int.sub_emod,hh,sub_self,Int.zero_emod]
  by_cases hh : b ≤ a
  · have hh' := modz a b hab
    rw [Int.emod_eq_of_lt (by omega) hr] at hh'
    omega
  · have hh' := modz b a hab.symm
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hh'
    omega

theorem arc_shift (n L : ℕ) (a b : ℤ) (h : a ≡ b [ZMOD 2*(n : ℤ)]) :
    arc n a L = arc n b L := by
  apply Finset.image_congr
  intro k _
  exact congrArg Int.toNat (h.add_right (k : ℤ))

def offset (s t : Bool) (A B : ℤ) : ℤ :=
  if s=t then 0 else if B≤A then 1 else -1

private theorem offset_bounds {n : ℕ} (s t : Bool) {A B : ℤ}
    (hA : 3 ≤ A ∧ A ≤ 2*n+2) (hB : 3 ≤ B ∧ B ≤ 2*n+2) :
    let d := offset s t A B
    (-(2*(n : ℤ)) ≤ B + 2*(d*n) - A ∧ B + 2*(d*n) - A ≤ 2*n) := by
  simp only [offset]
  split_ifs <;> simp <;> omega

theorem far_align (n : ℕ) (E : PE) (s t : Bool) (A B : ℤ) :
    far n E t = arc n (wrep n E + (if s then (n : ℤ) else 0) + offset s t A B*n) (plen n E) := by
  change arc n _ _ = _
  apply arc_shift
  apply Int.modEq_iff_dvd.mpr
  refine ⟨if s=t then 0 else if s then (if B ≤ A then 1 else 0) else (if B ≤ A then 0 else -1), ?_⟩
  cases s <;> cases t <;> by_cases hab : B ≤ A <;> simp [offset,hab] <;> ring

private theorem aligned_sub {n L M : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L ≤ n-1)
    (hM : 2 ≤ M ∧ M ≤ n-1) {a b : ℤ}
    (hd : -(2*(n : ℤ)) ≤ (2*b+M)-(2*a+L) ∧ (2*b+M)-(2*a+L) ≤ 2*n) :
    arc n b M ⊆ arc n a L ↔ a ≤ b ∧ b+M ≤ a+L := by
  constructor
  · intro h
    have get (z : ℤ) (hz : b ≤ z) (hz' : z < b+M) : a ≤ z ∧ z < a+L := by
      obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp (h (mem_arc hz hz'))
      have := Finset.mem_range.mp hk
      have := small_edge hn (a := a+k) (b := z) (by omega) (by omega) eq
      omega
    have := get b (by omega) (by omega)
    have := get (b+M-1) (by omega) (by omega)
    omega
  · rintro ⟨h₁,h₂⟩ z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    have := Finset.mem_range.mp hk
    exact mem_arc (by omega) (by omega)

private theorem aligned_disj {n L M : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L ≤ n-1)
    (hM : 2 ≤ M ∧ M ≤ n-1) {a b : ℤ}
    (hd : -(2*(n : ℤ)) ≤ (2*b+M)-(2*a+L) ∧ (2*b+M)-(2*a+L) ≤ 2*n) :
    Disjoint (arc n b M) (arc n a L) ↔ b+M ≤ a ∨ a+L ≤ b := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    by_contra! no
    exact h (mem_arc (z := max a b) (by omega) (by omega)) (mem_arc (by omega) (by omega))
  · intro he z hb ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp ha
    have := Finset.mem_range.mp hk
    have := Finset.mem_range.mp hj
    have := small_edge hn (a := a+j) (b := b+k) (by omega) (by omega) eq
    omega

def center (n : ℕ) (E : PE) : ℤ := 2*wrep n E+plen n E
def off (n : ℕ) (E F : PE) (s t : Bool) := offset s t (center n E) (center n F)
def sideStart (n : ℕ) (E : PE) (s : Bool) := wrep n E + if s then (n : ℤ) else 0
def aligned (n : ℕ) (E F : PE) (s t : Bool) :=
  sideStart n F s + off n E F s t*n

theorem placement {n : ℕ} (hn : 4 ≤ n) (E F : PE) (s t : Bool) :
    -(2*(n : ℤ)) ≤ (2*aligned n E F s t+plen n F)-(2*sideStart n E s+plen n E) ∧
    (2*aligned n E F s t+plen n F)-(2*sideStart n E s+plen n E) ≤ 2*n := by
  have h := offset_bounds (n := n) s t (rep_bounds hn E) (rep_bounds hn F)
  change _ ≤ center n F + 2*(off n E F s t*n) - center n E ∧ _ at h
  dsimp [off,center,aligned,sideStart] at *
  omega

theorem boxes {n : ℕ} (hn : 4 ≤ n) {E F : PE} (he : short n E) (hf : short n F)
    (s t : Bool) :
    let a := sideStart n E s
    let b := aligned n E F s t
    (far n F t ⊆ far n E s ↔ a ≤ b ∧ b+plen n F ≤ a+plen n E) ∧
    (Disjoint (far n F t) (far n E s) ↔ b+plen n F ≤ a ∨ a+plen n E ≤ b) ∧
    (far n E s ⊆ far n F t ↔ b ≤ a ∧ a+plen n E ≤ b+plen n F) := by
  change (_ ↔ _) ∧ (_ ↔ _) ∧ (_ ↔ _)
  have h := placement hn E F s t
  have e : far n E s = arc n (sideStart n E s) (plen n E) := rfl
  have f' : far n F t = arc n (aligned n E F s t) (plen n F) :=
    far_align n F s t (center n E) (center n F)
  rw [e,f']
  exact ⟨aligned_sub hn he hf h,aligned_disj hn he hf h,aligned_sub hn hf he (by omega)⟩

private theorem shifted_letter {n i j : ℕ} (hn : 4 ≤ n) (hi' : i ≤ n-2) (hj : j ≤ n-2)
    {p d b c : ℤ} {s t : Bool} (h : (s=t ∧ d=0) ∨ (s≠t ∧ (d=1 ∨ d= -1)))
    (hx : loc n (p+d*m n) j b) (hy : loc n p i c) : j=i ∧ sgn s*b=sgn t*c := by
  rcases h with ⟨rfl,rfl⟩|⟨hst,hd|hd⟩
  · simp only [zero_mul,add_zero] at hx
    obtain ⟨rfl,rfl⟩ := loc_unique hj hi' hn hx hy
    exact ⟨rfl,rfl⟩
  all_goals
    simp only [loc,K,hd,m,one_mul,neg_one_mul] at hx hy
    cases s <;> cases t <;> simp [sgn] at hst ⊢ <;> omega

theorem gap_inside {n L M : ℕ} {x y c d : ℤ} {k : ℕ}
    (klt : k < M-1) (hL : 2 ≤ L) (hM : 2 ≤ M)
    (h : x+c ≤ y+c+d*n ∧ y+c+d*n+M ≤ x+c+L)
    (hd : d=0 ∨ (2*y+M ≤ 2*x+L ∧ d=1) ∨ (2*x+L < 2*y+M ∧ d= -1))
    (hx : 3 ≤ 2*x+L ∧ 2*x+L ≤ 2*n+2) (hy : 3 ≤ 2*y+M ∧ 2*y+M ≤ 2*n+2) :
    0 ≤ y+k+d*m n-x ∧ y+k+d*m n-x < (L : ℤ)-1 := by
  rcases hd with rfl|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp only [m,zero_mul,one_mul,neg_one_mul] at * <;> omega

private theorem gap_disjoint {n L M i j k : ℕ} {x y c d b e : ℤ} {s t : Bool}
    (hL : 2 ≤ L ∧ L ≤ n-1) (hM : 2 ≤ M ∧ M ≤ n-1)
    (hj : j < L-1) (hk : k < M-1)
    (h : y+c+d*n+M ≤ x+c ∨ x+c+L ≤ y+c+d*n)
    (hd : (s=t ∧ d=0) ∨ (s≠t ∧ 2*y+M ≤ 2*x+L ∧ d=1) ∨ (s≠t ∧ 2*x+L < 2*y+M ∧ d= -1))
    (hp : loc n (x-1+j) i b) (hq : loc n (y-1+k) i e) (eq : sgn s*b=sgn t*e) : False := by
  dsimp [loc,K,m] at hp hq
  rcases hd with ⟨rfl,rfl⟩|⟨hne,hm,rfl⟩|⟨hne,hm,rfl⟩
  · simp only [zero_mul,add_zero] at h
    cases s <;> simp [sgn] at eq <;> omega
  all_goals
    simp only [one_mul,neg_one_mul] at h
    cases s <;> cases t <;> simp [sgn] at hne eq <;> omega

theorem frame_L2 {n : ℕ} (hn : 4 ≤ n) {f : Finset PE}
    (hf : f ⊆ polyElems n) (hp : ∀ E ∈ f, isChord E = true) : L2 n f (xtwo n) := by
  intro E hE F hF s t
  have he := short_of (hf hE) (hp E hE)
  have hq := short_of (hf hF) (hp F hF)
  have rel := boxes hn he hq s t
  have ce := rep_bounds hn E
  have cf := rep_bounds hn F
  let d := off n E F s t
  have dd : (s=t ∧ d=0) ∨ (s≠t ∧ center n F ≤ center n E ∧ d=1) ∨
      (s≠t ∧ center n E < center n F ∧ d= -1) := by
    dsimp [d,off,offset]; split_ifs <;> simp_all
  have start : aligned n E F s t = wrep n F + (if s then (n:ℤ) else 0) + d*n := rfl
  constructor
  · intro h i hnon
    have hbox := rel.1.mp h
    rw [start] at hbox
    dsimp [sideStart] at hbox
    rw [frame_lab (hp F hF)] at hnon
    obtain ⟨hi',k,hk,ht⟩ := occ_of_sum hn hq i (right_ne_zero_of_mul hnon)
    let a := wrep n F + k + d*m n - wrep n E
    have ha : 0 ≤ a ∧ a < (plen n E : ℤ)-1 := by
      apply gap_inside hk he.1 hq.1 hbox _ ce cf
      rcases dd with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have ha' : a.toNat < plen n E-1 := by omega
    obtain ⟨j,b,hj,hs,_⟩ := coord hn he ha'
    have eqpos : pos n E a.toNat = pos n F k + d*m n := by
      dsimp [pos]; have hcast : (a.toNat : ℤ) = a := by omega
      rw [hcast]; dsimp [a]; ring
    rw [eqpos] at hs
    have hh : j = i.val ∧ sgn s*b = sgn t*usum n F i := by
      apply shifted_letter hn hi' hj _ hs ht
      rcases dd with h|⟨h,_,hd⟩|⟨h,_,hd⟩
      · exact Or.inl h
      · exact Or.inr ⟨h,Or.inl hd⟩
      · exact Or.inr ⟨h,Or.inr hd⟩
    have Ho : occ n E i b := ⟨hi',a.toNat,ha',by simpa [eqpos,hh.1] using hs⟩
    rw [frame_lab (hp F hF),frame_lab (hp E hE),sum_occ hn he Ho]
    exact hh.2
  · intro h i hnon heq
    have hbox := rel.2.1.mp h
    rw [start] at hbox
    dsimp [sideStart] at hbox
    rw [frame_lab (hp F hF)] at hnon
    rw [frame_lab (hp F hF),frame_lab (hp E hE)] at heq
    have hnE : usum n E i ≠ 0 := by intro hz; rw [hz,mul_zero] at heq; exact hnon heq.symm
    obtain ⟨_,k,hk,ht⟩ := occ_of_sum hn hq i (right_ne_zero_of_mul hnon)
    obtain ⟨_,j,hj,hs⟩ := occ_of_sum hn he i hnE
    exact gap_disjoint he hq hj hk hbox dd hs ht heq

theorem raw_side {n v L : ℕ} {a : ℤ} (ha : a ≡ v [ZMOD (n : ℤ)]) :
    ∃ b : ℤ, (b,b+L) ∈ chords n (.P v L) ∧ a ≡ b [ZMOD 2*(n : ℤ)] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ha
  by_cases h : k%2=0
  · refine ⟨v,by simp [chords],Int.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
    calc
      _ = (n : ℤ)*k := hk
      _ = _ := by nth_rw 1 [show k=2*(k/2) by omega]; ring
  · refine ⟨v+n,by simp [chords],Int.modEq_iff_dvd.mpr ⟨k/2+1,?_⟩⟩
    calc
      _ = ((v : ℤ)-a)+n := by ring
      _ = (n : ℤ)*(k+1) := by rw [hk]; ring
      _ = _ := by rw [show k+1=2*(k/2+1) by omega]; ring

theorem cross_congr {n L M : ℕ} {a b A B : ℤ}
    (ha : a ≡ A [ZMOD 2*(n : ℤ)]) (hb : b ≡ B [ZMOD 2*(n : ℤ)]) :
    cross n (a,a+L) (b,b+M) = cross n (A,A+L) (B,B+M) := by
  have h₁ := hb.sub ha
  have h₂ := (hb.add_right (M : ℤ)).sub ha
  simp only [cross,inArc,outArc,add_sub_cancel_left]
  change Int.emod (b-a) (2*(n:ℤ)) = Int.emod (B-A) (2*(n:ℤ)) at h₁
  change Int.emod (b+M-a) (2*(n:ℤ)) = Int.emod (B+M-A) (2*(n:ℤ)) at h₂
  rw [h₁,h₂]

theorem partial_cross {n L M : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L ≤ n-1)
    (hM : 2 ≤ M ∧ M ≤ n-1) {a b : ℤ}
    (h : (a < b ∧ b < a+L ∧ a+L < b+M) ∨ (b < a ∧ a < b+M ∧ b+M < a+L)) :
    cross n (a,a+L) (b,b+M) = true := by
  have mod_form (a b : ℤ) : Int.emod a b = a%b := rfl
  rcases h with h|h
  · simp [cross,inArc,outArc,mod_form,Int.emod_eq_of_lt (a := (L:ℤ)) (by omega) (by omega : (L:ℤ)<2*n),
      Int.emod_eq_of_lt (a := b-a) (by omega) (by omega : b-a<2*n),
      Int.emod_eq_of_lt (a := b+M-a) (by omega) (by omega : b+M-a<2*n)] <;> omega
  · have hh : (b-a)%(2*(n:ℤ)) = b-a+2*n := by
      calc
        _ = (b-a+2*n)%(2*(n:ℤ)) := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    simp [cross,inArc,outArc,mod_form,hh,Int.emod_eq_of_lt (a := (L:ℤ)) (by omega) (by omega : (L:ℤ)<2*n),
      Int.emod_eq_of_lt (a := b+M-a) (by omega) (by omega : b+M-a<2*n)] <;> omega

theorem laminar (fz : FZD) {n : ℕ} (hn : 4 ≤ n) {f : Finset PE}
    (hf : f ⊆ polyElems n) (hp : ∀ E ∈ f, isChord E = true) (hc : IsCompat n f)
    {E F : PE} (hE : E ∈ f) (hF : F ∈ f) (s t : Bool) :
    far n F t ⊆ far n E s ∨ far n E s ⊆ far n F t ∨ Disjoint (far n F t) (far n E s) := by
  have he := short_of (hf hE) (hp E hE)
  have hq := short_of (hf hF) (hp F hF)
  obtain ⟨R,D,S⟩ := boxes hn he hq s t
  rw [R,D,S]
  by_contra! no
  have pc := partial_cross hn he hq (a := sideStart n E s) (b := aligned n E F s t) (by omega)
  by_cases eq : E=F
  · subst F
    dsimp [aligned,off,offset,sideStart] at no
    dsimp [short] at he
    split_ifs at no <;> simp_all <;> omega
  · have ok := (fz n hn E (hf hE) F (hf hF) eq).mp (hc E hE F hF eq)
    cases E with
    | D v c => exact Bool.noConfusion (hp _ hE)
    | P v L =>
      cases F with
      | D w c => exact Bool.noConfusion (hp _ hF)
      | P w M =>
        let E := PE.P v L
        let F := PE.P w M
        have mode (G : PE) (r : Bool) : sideStart n G r ≡ ppos G [ZMOD (n:ℤ)] := by
          cases r <;> simpa [sideStart,Int.ModEq] using rep_mod n G
        have modf : aligned n E F s t ≡ w [ZMOD (n:ℤ)] := by
          simpa [aligned,Int.ModEq,F,ppos] using mode F s
        obtain ⟨a,ha,ea⟩ := raw_side (L := L) (v := v) (mode E s)
        obtain ⟨b,hb,eb⟩ := raw_side (L := M) modf
        have hcross := cross_congr (L := L) (M := M) ea eb
        simp only [polyCompat,List.all_eq_true,Bool.not_eq_true'] at ok
        exact Bool.noConfusion ((ok _ ha _ hb).symm.trans (hcross ▸ pc))

abbrev Side (f : Finset PE) := {E // E ∈ f} × Bool
abbrev Letter (n : ℕ) := Fin n × Bool
def letters {n : ℕ} {f : Finset PE} (v : PE → Vec n) (q : Side f) : Finset (Letter n) :=
  Finset.univ.filter fun l => lab (v q.1.val) q.2 l.1 = sgn l.2

private theorem letter_card {n : ℕ} {f : Finset PE} {v : PE → Vec n} (h : L1 n f v)
    (q : Side f) : (letters v q).card = plen n q.1.val - 1 := by
  classical
  have hl := h q.1.val q.1.property
  have eq : (letters v q).image Prod.fst = Finset.univ.filter (fun i => v q.1.val i ≠ 0) := by
    ext i
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,b⟩,hb,rfl⟩ hz
      cases b <;> simpa [letters,lab,hz,sgn] using hb
    · intro hn
      rcases hl.1 i with h|h|h
      · contradiction
      · exact ⟨(i,q.2),by cases hh : q.2 <;> simp [letters,lab,sgn,h,hh],rfl⟩
      · exact ⟨(i,!q.2),by cases hh : q.2 <;> simp [letters,lab,sgn,h,hh],rfl⟩
  rw [← hl.2,← eq,Finset.card_image_of_injOn]
  rintro ⟨i,b⟩ hb ⟨j,c⟩ hc eq
  change i=j at eq
  subst j
  simp only [letters,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hb hc
  cases b <;> cases c <;> simp_all [sgn]

def geom {n : ℕ} {f : Finset PE} (q : Side f) := far n q.1.val q.2

private theorem letter_sub {n : ℕ} {f : Finset PE} {v : PE → Vec n} (h : L2 n f v)
    (p q : Side f) (hr : geom (n := n) p ⊆ geom (n := n) q) : letters v p ⊆ letters v q := by
  intro l hl
  simp only [letters,Finset.mem_filter,Finset.mem_univ,true_and] at *
  have hh := (h q.1.val q.1.property p.1.val p.1.property q.2 p.2).1 hr l.1
  exact (hh (by rw [hl]; cases l.2 <;> decide)).trans hl

private theorem letter_disj {n : ℕ} {f : Finset PE} {v : PE → Vec n} (h : L2 n f v)
    (p q : Side f) (hr : Disjoint (geom (n := n) p) (geom (n := n) q)) : Disjoint (letters v p) (letters v q) := by
  apply Finset.disjoint_left.mpr
  intro l hl hq
  simp only [letters,Finset.mem_filter,Finset.mem_univ,true_and] at hl hq
  exact (h q.1.val q.1.property p.1.val p.1.property q.2 p.2).2 hr l.1
    (by rw [hl]; cases l.2 <;> decide) (hq.trans hl.symm)

def common {n : ℕ} {f : Finset PE} (v : PE → Vec n) (P : Finset (Side f)) :
    Finset (Letter n) := Finset.univ.filter fun l => ∀ q ∈ P, l ∈ letters v q

theorem common_eq {n : ℕ} {f : Finset PE} {v w : PE → Vec n}
    (v₁ : L1 n f v) (v₂ : L2 n f v) (w₁ : L1 n f w) (w₂ : L2 n f w)
    (order : ∀ p q : Side f, geom (n := n) p ⊆ geom (n := n) q ∨ geom (n := n) q ⊆ geom (n := n) p ∨ Disjoint (geom (n := n) p) (geom (n := n) q))
    (P : Finset (Side f)) : (common v P).card = (common w P).card := by
  classical
  by_cases empty : P.Nonempty
  · obtain ⟨p,hp,hmin⟩ := P.exists_min_image (fun q => (geom (n := n) q).card) empty
    by_cases all : ∀ q ∈ P, geom (n := n) p ⊆ geom (n := n) q
    · have smallest (y : PE → Vec n) (hy : L2 n f y) : common y P = letters y p := by
        ext l
        simp only [common,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun h => h p hp, fun h q hq => letter_sub hy p q (all q hq) h⟩
      rw [smallest v v₂,smallest w w₂,letter_card v₁,letter_card w₁]
    · push_neg at all
      obtain ⟨q,hq,hbad⟩ := all
      have hd : Disjoint (geom (n := n) p) (geom (n := n) q) := by
        rcases order p q with h|h|h
        · contradiction
        · exact (hbad (Finset.eq_of_subset_of_card_le h (hmin q hq)).ge).elim
        · exact h
      have none (y : PE → Vec n) (hy : L2 n f y) : common y P = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        have both := (Finset.mem_filter.mp hl).2
        exact Finset.disjoint_left.mp (letter_disj hy p q hd) (both p hp) (both q hq)
      rw [none v v₂,none w w₂]
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty,common]

noncomputable def mass {α β : Type*} [Fintype α] (A : β → Finset α) (P N : Finset β) :
    Finset α := by classical exact Finset.univ.filter fun l => (∀ q ∈ P, l ∈ A q) ∧ (∀ q ∈ N, l ∉ A q)

theorem mass_eq {α β : Type*} [Fintype α] (A B : β → Finset α)
    (h : ∀ P, (mass A P ∅).card = (mass B P ∅).card) (N P : Finset β) :
    (mass A P N).card = (mass B P N).card := by
  classical
  induction N using Finset.induction_on generalizing P with
  | empty => exact h P
  | @insert q N hq ih =>
    have splitMass (C : β → Finset α) :
        (mass C P (insert q N)).card + (mass C (insert q P) N).card = (mass C P N).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext l
        simp [mass]
        by_cases hh : l ∈ C q <;> simp [hh] <;> tauto
      · rw [Finset.disjoint_left]
        intro l h₁ h₂
        simp [mass] at h₁ h₂
        tauto
    have a := splitMass A
    have b := splitMass B
    have := ih P
    have := ih (insert q P)
    omega

def pattern {n : ℕ} {f : Finset PE} (v : PE → Vec n) (l : Letter n) : Finset (Side f) :=
  Finset.univ.filter fun q => l ∈ letters v q

theorem pattern_counts {n : ℕ} {f : Finset PE} {v w : PE → Vec n}
    (h : ∀ P : Finset (Side f), (common v P).card = (common w P).card) (P : Finset (Side f)) :
    (Finset.univ.filter fun l => pattern v l = P).card =
      (Finset.univ.filter fun l => pattern w l = P).card := by
  classical
  have base (y : PE → Vec n) (T : Finset (Side f)) : mass (letters y) T ∅ = common y T := by
    ext; simp [common,mass]
  have exactPattern (y : PE → Vec n) :
      (Finset.univ.filter fun l => pattern y l = P) = mass (letters y) P (Finset.univ \ P) := by
    ext l
    simp only [mass,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    constructor
    · intro eq
      have mem (q : Side f) : q ∈ P ↔ l ∈ letters y q := by rw [← eq]; simp [pattern]
      exact ⟨fun q hq => (mem q).mp hq,fun q hn hl => hn ((mem q).mpr hl)⟩
    · rintro ⟨pos,neg⟩
      ext q
      simp only [pattern,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun hl => by by_contra hq; exact neg q hq hl, pos q⟩
  rw [exactPattern,exactPattern]
  exact mass_eq _ _ (fun T => by rw [base,base]; exact h T) _ _

theorem matchFibers {α β : Type*} [Fintype α] [DecidableEq β] (a b : α → β)
    (h : ∀ k, (Finset.univ.filter fun i => a i = k).card = (Finset.univ.filter fun i => b i = k).card) :
    ∃ e : Equiv.Perm α, ∀ i, b (e i) = a i := by
  classical
  have hc (k : β) : Fintype.card {i // a i = k} = Fintype.card {i // b i = k} := by
    simpa only [Fintype.card_subtype] using h k
  let g (k : β) := Fintype.equivOfCardEq (hc k)
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.trans ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv b)),?_⟩
  intro i
  exact (g (a i) ⟨i,rfl⟩).property

def flip {f : Finset PE} (P : Finset (Side f)) : Finset (Side f) :=
  Finset.univ.filter fun q => (q.1,!q.2) ∈ P

private theorem pat_flip {n : ℕ} {f : Finset PE} (v : PE → Vec n) (i : Fin n) (b : Bool) :
    pattern (f := f) v (i,!b) = flip (pattern v (i,b)) := by
  ext ⟨q,s⟩
  cases b <;> cases s <;> simp [pattern,flip,letters,lab,sgn] <;> omega

def key {n : ℕ} {f : Finset PE} (v : PE → Vec n) (i : Fin n) :
    Finset (Finset (Side f)) := {pattern v (i,false),pattern v (i,true)}

theorem key_letter {n : ℕ} {f : Finset PE} (v : PE → Vec n) (l : Letter n) :
    key (f := f) v l.1 = {pattern v l, flip (pattern v l)} := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp only [key,← pat_flip,Bool.not_false,Bool.not_true] <;> ext <;> simp [or_comm]

private theorem unsigned_orbit {n : ℕ} {f : Finset PE} {v w : PE → Vec n}
    (v₁ : L1 n f v) (w₁ : L1 n f w)
    (h : ∀ P : Finset (Side f), (common v P).card = (common w P).card) :
    ∃ u : SPerm n, ∀ E ∈ f, w E = spAct u (v E) := by
  classical
  obtain ⟨e,he⟩ := matchFibers (pattern (f := f) v) (pattern w) (pattern_counts h)
  have keys (l : Letter n) : key (f := f) w (e l).1 = key v l.1 := by
    rw [key_letter w (e l),key_letter v l,he]
  have two (y : PE → Vec n) (k : Finset (Finset (Side f))) :
      (Finset.univ.filter (fun l : Letter n => key y l.1 = k)).card =
      (Finset.univ.filter (fun i => key y i = k)).card * 2 := by
    have eq : (Finset.univ.filter (fun l : Letter n => key y l.1 = k)) =
        (Finset.univ.filter (fun i => key y i = k)) ×ˢ (Finset.univ : Finset Bool) := by ext; simp
    rw [eq,Finset.card_product]; simp
  have counts (k : Finset (Finset (Side f))) :
      (Finset.univ.filter fun i => key v i = k).card = (Finset.univ.filter fun i => key w i = k).card := by
    have eq : (Finset.univ.filter (fun l : Letter n => key w l.1 = k)) =
        (Finset.univ.filter (fun l : Letter n => key v l.1 = k)).map e.toEmbedding := by
      ext l
      have hh := keys (e.symm l)
      simp only [Equiv.apply_symm_apply] at hh
      simp [Finset.mem_map_equiv,hh]
    have hh := congrArg Finset.card eq
    rw [Finset.card_map,two,two] at hh
    omega
  obtain ⟨π,hπ⟩ := matchFibers (key (f := f) v) (key w) counts
  have signs (j : Fin n) : ∃ b : Bool, pattern (f := f) w (j,false) = pattern v (π.symm j,b) := by
    have hm : pattern w (j,false) ∈ key (f := f) w j := by simp [key]
    have hh := hπ (π.symm j)
    rw [Equiv.apply_symm_apply] at hh
    rw [hh] at hm
    simp only [key,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  choose b hb using signs
  refine ⟨(π,b),?_⟩
  intro E hE
  funext j
  have side (s : Bool) :
      sgn s * (w E j / 2) = 1 ↔ sgn s * (v E (π.symm j) / 2) = sgn (b j) := by
    simpa [pattern,letters,lab,sgn] using Finset.ext_iff.mp (hb j) ((⟨E,hE⟩,s) : Side f)
  have hpos := side false
  have hneg := side true
  change w E j = sgn (b j) * v E (π.symm j)
  rcases (v₁ E hE).1 (π.symm j) with hv|hv|hv <;>
    rcases (w₁ E hE).1 j with hw|hw|hw <;>
    cases hh : b j <;> simp [sgn,hv,hw,hh] at hpos hneg ⊢

end DNM4AAux

open DNM1 DNM2 DNM4A DNM4AAux in
theorem unitProof_VECC : DNM4A.VECC := by
  classical
  intro bij _ fz n hn f hf hp hc y
  have shortE (E) (hE : E ∈ f) := short_of (hf hE) (hp E hE)
  have h₁ : L1 n f (xtwo n) := fun E hE => frame_shape hn (shortE E hE) (hp E hE)
  have h₂ := frame_L2 hn hf hp
  rw [faceOrb bij hn hf hc]
  constructor
  · rintro ⟨u,_,hu⟩
    exact transport u hu h₁ h₂
  · rintro ⟨y₁,y₂⟩
    have ord (p q : Side f) := laminar fz hn hf hp hc q.1.property p.1.property q.2 p.2
    obtain ⟨u,hu⟩ := unsigned_orbit h₁ y₁ (common_eq h₁ h₂ y₁ y₂ ord)
    exact parity ⟨n-1,by omega⟩ (fun E hE => frame_zero hn (shortE E hE) (hp E hE)) u hu
