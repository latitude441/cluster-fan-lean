/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Dneb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXDNEAux

open LCDNE Finset

variable {n : ℕ}

abbrev axis (i : Fin n) : Vec n := Pi.single i (1 : ℝ)

theorem dot_axis (i : Fin n) (x : Vec n) : dot (axis i) x = x i := by
  classical
  simp [dot, axis, Pi.single_apply]

theorem dot_add_left (x y z : Vec n) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_smul_left (t : ℝ) (x y : Vec n) : dot (t • x) y = t * dot x y := by
  simp [dot, mul_assoc, mul_sum]

theorem act_axis (w : SPerm n) (i : Fin n) :
    act w (axis i) = (w.ε i : ℝ) • axis (w.σ i) := by
  classical
  ext j
  by_cases h : j = w.σ i
  · subst j
    simp [act, axis]
  · have h' : w.σ.symm j ≠ i := fun e => h (w.σ.symm_apply_eq.mp e)
    simp [act, axis, h, h']

theorem act_add (w : SPerm n) (x y : Vec n) :
    act w (x + y) = act w x + act w y := by ext; simp [act, mul_add]

theorem act_smul (w : SPerm n) (t : ℝ) (x : Vec n) :
    act w (t • x) = t • act w x := by ext; simp [act, mul_left_comm]

theorem dot_act (w : SPerm n) (x y : Vec n) : dot (act w x) (act w y) = dot x y := by
  unfold dot
  refine Eq.trans ?_ (Equiv.sum_comp w.σ.symm (fun i => x i * y i))
  apply sum_congr rfl
  intro i _
  rcases w.hε (w.σ.symm i) with h | h <;> simp [act, h]

theorem act_mem_roots (w : SPerm n) {r : Vec n} (hr : r ∈ Roots n) :
    act w r ∈ Roots n := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := hr
  refine ⟨w.σ i, w.σ j, w.σ.injective.ne hij, s * w.ε i, t * w.ε j, ?_, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases w.hε i with h | h <;> simp [h]
  · rcases ht with rfl | rfl <;> rcases w.hε j with h | h <;> simp [h]
  · change act w (s • axis i + t • axis j) = _
    rw [act_add, act_smul, act_smul, act_axis, act_axis, smul_smul, smul_smul]

open Classical in
noncomputable def orbit (w : SPerm n) (i : Fin n) : Finset (Fin n) :=
  univ.filter (w.σ.SameCycle i)

@[simp] theorem mem_orbit (w : SPerm n) (i j : Fin n) :
    j ∈ orbit w i ↔ w.σ.SameCycle i j := by classical simp [orbit]

theorem orbit_eq_of_mem (w : SPerm n) {i j : Fin n} (h : j ∈ orbit w i) :
    orbit w j = orbit w i := by
  have hij := (mem_orbit ..).mp h
  ext k
  simpa only [mem_orbit] using
    (show w.σ.SameCycle j k ↔ w.σ.SameCycle i k from
      ⟨hij.trans, hij.symm.trans⟩)

theorem orbit_mem_cycles (w : SPerm n) (i : Fin n) : orbit w i ∈ cycles w := by
  classical exact mem_image.mpr ⟨i, mem_univ _, rfl⟩

theorem orbit_eq_cycle (w : SPerm n) {O : Finset (Fin n)}
    (hO : O ∈ cycles w) {i : Fin n} (hi : i ∈ O) : orbit w i = O := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hO
  exact orbit_eq_of_mem w hi

open Classical in
noncomputable def negEvenCycles (w : SPerm n) : Finset (Finset (Fin n)) :=
  (cycles w).filter fun O => Even O.card ∧ ∏ j ∈ O, w.ε j = -1

noncomputable def negEvenCoords (w : SPerm n) := (negEvenCycles w).biUnion id

theorem cycles_disjoint (w : SPerm n) {O P : Finset (Fin n)}
    (hO : O ∈ cycles w) (hP : P ∈ cycles w) (hne : O ≠ P) : Disjoint O P := by
  apply disjoint_left.mpr
  intro i hi hj
  exact hne ((orbit_eq_cycle w hO hi).symm.trans (orbit_eq_cycle w hP hj))

theorem mem_negEvenCoords (w : SPerm n) (i : Fin n) :
    i ∈ negEvenCoords w ↔ orbit w i ∈ negEvenCycles w := by
  classical
  constructor
  · intro h
    obtain ⟨O, hO, hi⟩ := mem_biUnion.mp h
    rwa [orbit_eq_cycle w (mem_filter.mp hO).1 hi]
  · intro h
    exact mem_biUnion.mpr ⟨orbit w i, h, (mem_orbit ..).mpr (Equiv.Perm.SameCycle.refl ..)⟩

theorem sign_prod (w : SPerm n) (O : Finset (Fin n)) :
    ∏ i ∈ O, w.ε i = (-1 : ℤ) ^ (O.filter (fun i => w.ε i = -1)).card := by
  classical
  induction O using Finset.induction_on with
  | empty => simp
  | @insert i O hi ih =>
    rcases w.hε i with h | h <;> simp [filter_insert, hi, h, ih, pow_succ]

theorem negEvenCoords_prod (w : SPerm n) :
    ∏ i ∈ negEvenCoords w, w.ε i = (-1 : ℤ) ^ qneg w := by
  classical
  unfold negEvenCoords
  rw [prod_biUnion]
  · change (∏ O ∈ negEvenCycles w, ∏ i ∈ O, w.ε i) = _
    calc
      _ = ∏ _O ∈ negEvenCycles w, (-1 : ℤ) :=
        prod_congr rfl (fun O hO => (mem_filter.mp hO).2.2)
      _ = _ := by simp [qneg, negEvenCycles]
  · intro O hO P hP hne
    exact cycles_disjoint w (mem_filter.mp hO).1 (mem_filter.mp hP).1 hne

theorem card_cycle_pos (w : SPerm n) {O : Finset (Fin n)} (hO : O ∈ cycles w) :
    0 < O.card := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hO
  exact card_pos.mpr ⟨i, (mem_orbit ..).mpr (Equiv.Perm.SameCycle.refl ..)⟩

theorem negEvenCoords_card (w : SPerm n) :
    (negEvenCoords w).card = ∑ O ∈ negEvenCycles w, O.card := by
  apply card_biUnion
  intro O hO P hP hne
  exact cycles_disjoint w (mem_filter.mp hO).1 (mem_filter.mp hP).1 hne

theorem negEvenCoords_even (w : SPerm n) : Even (negEvenCoords w).card := by
  rw [negEvenCoords_card]
  exact Finset.even_sum _ (fun O hO => (mem_filter.mp hO).2.1)

theorem negEvenCoords_size (w : SPerm n) (he : Even (qneg w)) :
    4 ≤ (negEvenCoords w).card ↔ 0 < qneg w := by
  classical
  change Even (negEvenCycles w).card at he
  change _ ↔ 0 < (negEvenCycles w).card
  rw [negEvenCoords_card]
  constructor
  · contrapose!
    intro h
    have hz : negEvenCycles w = ∅ := card_eq_zero.mp (by omega)
    simp [hz]
  · intro h
    have hmin : ∀ O ∈ negEvenCycles w, 2 ≤ O.card := by
      intro O hO
      have hp := card_cycle_pos w (mem_filter.mp hO).1
      obtain ⟨k, hk⟩ := (mem_filter.mp hO).2.1
      omega
    have hsum := sum_le_sum hmin
    simp only [sum_const, smul_eq_mul] at hsum
    obtain ⟨k, hk⟩ := he
    omega

theorem mem_orbit_self (w : SPerm n) (i : Fin n) : i ∈ orbit w i :=
  (mem_orbit ..).mpr (.refl ..)

theorem cycleOn_orbit (w : SPerm n) (i : Fin n) : w.σ.IsCycleOn (orbit w i) := by
  refine ⟨w.σ.bijOn (fun j => ?_), fun j hj k hk => ?_⟩
  · simp only [Finset.mem_coe, mem_orbit, Equiv.Perm.sameCycle_apply_right]
  · exact ((mem_orbit ..).mp hj).symm.trans ((mem_orbit ..).mp hk)

def prefixProd (w : SPerm n) (i : Fin n) (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, a ((w.σ ^ j) i)

theorem prefix_full (w : SPerm n) (i : Fin n) (a : Fin n → ℝ) :
    prefixProd w i a (orbit w i).card = ∏ j ∈ orbit w i, a j := by
  classical
  have hc := cycleOn_orbit w i
  have hi := mem_orbit_self w i
  apply prod_bij (fun j _ => (w.σ ^ j) i)
  · intro j _
    exact (mem_orbit ..).mpr ((Equiv.Perm.SameCycle.refl ..).pow_right)
  · intro j hj k hk h
    exact hc.injOn_pow_apply hi (mem_range.mp hj) (mem_range.mp hk) h
  · intro j hj
    obtain ⟨k, hk, he⟩ := hc.exists_pow_eq hi hj
    exact ⟨k, mem_range.mpr hk, he⟩
  · intros; rfl

theorem propagate (w : SPerm n) (a : Fin n → ℝ) (x : Vec n)
    (h : ∀ j, x (w.σ j) = a j * x j) (i : Fin n) (k : ℕ) :
    x ((w.σ ^ k) i) = prefixProd w i a k * x i := by
  induction k with
  | zero => simp [prefixProd]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
    simp only [prefixProd, prod_range_succ]
    ring

theorem cycle_section (w : SPerm n) (i : Fin n) (a : Fin n → ℝ)
    (hprod : ∏ j ∈ orbit w i, a j = 1) :
    ∃ x : Vec n, x i = 1 ∧ (∀ j ∉ orbit w i, x j = 0) ∧
      ∀ j, x (w.σ j) = a j * x j := by
  classical
  let O := orbit w i
  have hi : i ∈ O := mem_orbit_self w i
  have hc := cycleOn_orbit w i
  have hpos := card_pos.mpr ⟨i, hi⟩
  have hex (j : Fin n) (hj : j ∈ O) := hc.exists_pow_eq hi hj
  let x : Vec n := fun j => if h : j ∈ O then prefixProd w i a (hex j h).choose else 0
  have hxp (k : ℕ) (hk : k < O.card) : x ((w.σ ^ k) i) = prefixProd w i a k := by
    have hj : (w.σ ^ k) i ∈ O := (mem_orbit ..).mpr ((Equiv.Perm.SameCycle.refl ..).pow_right)
    have he := (hex _ hj).choose_spec
    have heq := hc.injOn_pow_apply hi he.1 hk he.2
    simp [x, hj, heq]
  have hxi : x i = 1 := by simpa [prefixProd] using hxp 0 hpos
  refine ⟨x, hxi, fun j hj => by change j ∉ O at hj; simp [x, hj], fun j => ?_⟩
  by_cases hj : j ∈ O
  · obtain ⟨k, hk, rfl⟩ := hex j hj
    rw [hxp k hk, ← Equiv.Perm.mul_apply, ← pow_succ']
    have hs : x ((w.σ ^ (k+1)) i) = prefixProd w i a (k+1) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with h | h
      · exact hxp _ h
      · change k + 1 = (orbit w i).card at h
        rw [h, hc.pow_card_apply hi, hxi, prefix_full, hprod]
    rw [hs]
    simp [prefixProd, prod_range_succ, mul_comm]
  · have hn : w.σ j ∉ O := fun h => hj (hc.apply_mem_iff.mp h)
    simp [x, hj, hn]

theorem eigen_step (w : SPerm n) (l : ℝ) (hl : l = 1 ∨ l = -1) (x : Vec n) :
    act w x = l • x ↔ ∀ j, x (w.σ j) = (l * w.ε j) * x j := by
  constructor
  · intro h j
    have he := congrFun h (w.σ j)
    rcases hl with rfl | rfl <;> simp [act] at he ⊢ <;> linarith
  · intro h
    ext j
    have he := h (w.σ.symm j)
    rcases hl with rfl | rfl <;> simp [act] at he ⊢ <;> linarith

theorem orbit_weight_prod (w : SPerm n) (i : Fin n) (l : ℝ) :
    ∏ j ∈ orbit w i, (l * (w.ε j : ℝ)) =
      l ^ (orbit w i).card * ((∏ j ∈ orbit w i, w.ε j : ℤ) : ℝ) := by
  simp [Finset.prod_mul_distrib]

theorem eigen_vanish (w : SPerm n) {i : Fin n} (hi : i ∈ negEvenCoords w)
    {x : Vec n} (hx : act w x = x ∨ act w x = -x) : x i = 0 := by
  obtain ⟨hev, hneg⟩ := (mem_filter.mp ((mem_negEvenCoords ..).mp hi)).2
  obtain ⟨l, hl, he⟩ : ∃ l : ℝ, (l = 1 ∨ l = -1) ∧ act w x = l • x := by
    rcases hx with h | h
    · exact ⟨1, Or.inl rfl, by simpa⟩
    · exact ⟨-1, Or.inr rfl, by simpa⟩
  have h := propagate w _ x ((eigen_step w l hl x).mp he) i (orbit w i).card
  rw [(cycleOn_orbit w i).pow_card_apply (mem_orbit_self ..), prefix_full,
    orbit_weight_prod, hneg] at h
  rcases hl with rfl | rfl <;> simp [hev.neg_one_pow] at h <;> linarith

theorem eigen_nonzero (w : SPerm n) {i : Fin n} (hi : i ∉ negEvenCoords w) :
    ∃ x : Vec n, x i = 1 ∧ (∀ j ∉ orbit w i, x j = 0) ∧
      (act w x = x ∨ act w x = -x) := by
  classical
  have hn : ¬(Even (orbit w i).card ∧ ∏ j ∈ orbit w i, w.ε j = -1) := by
    intro h
    exact hi ((mem_negEvenCoords ..).mpr (mem_filter.mpr ⟨orbit_mem_cycles .., h⟩))
  have hs : (∏ j ∈ orbit w i, w.ε j) = 1 ∨ (∏ j ∈ orbit w i, w.ε j) = -1 := by
    rw [sign_prod]
    exact neg_one_pow_eq_or ..
  obtain ⟨l, hl, hp⟩ : ∃ l : ℝ, (l = 1 ∨ l = -1) ∧
      ∏ j ∈ orbit w i, (l * (w.ε j : ℝ)) = 1 := by
    rcases hs with h | h
    · exact ⟨1, Or.inl rfl, by rw [orbit_weight_prod, h]; simp⟩
    · have ho := Nat.not_even_iff_odd.mp (fun he => hn ⟨he, h⟩)
      exact ⟨-1, Or.inr rfl, by rw [orbit_weight_prod, h, ho.neg_one_pow]; norm_num⟩
  obtain ⟨x, hxi, hx0, hstep⟩ := cycle_section w i _ hp
  have he := (eigen_step w l hl x).mpr hstep
  refine ⟨x, hxi, hx0, ?_⟩
  rcases hl with rfl | rfl <;> simp_all

abbrev positive (w : SPerm n) := Zr w ∩ PosRoots n
abbrev nodes (w : SPerm n) := Smp (positive w)
def Sign (a : ℝ) : Prop := a = 1 ∨ a = -1
def root (i j : Fin n) (a b : ℝ) : Vec n := a • axis i + b • axis j

theorem Sign.ne_zero {a : ℝ} (h : Sign a) : a ≠ 0 := by rcases h with rfl | rfl <;> norm_num

theorem root_apply (i j k : Fin n) (a b : ℝ) :
    root i j a b k = (if k = i then a else 0) + (if k = j then b else 0) := by
  classical simp [root, axis, Pi.single_apply, eq_comm, mul_ite]

theorem root_dot (i j : Fin n) (a b : ℝ) (x : Vec n) :
    dot (root i j a b) x = a * x i + b * x j := by
  simp [root, dot_add_left, dot_smul_left, dot_axis]

theorem root_swap (i j : Fin n) (a b : ℝ) : root i j a b = root j i b a := add_comm ..

theorem neg_root (i j : Fin n) (a b : ℝ) : -root i j a b = root i j (-a) (-b) := by
  simp [root, add_comm]

theorem root_pos {i j : Fin n} (hij : i < j) {b : ℝ} (hb : Sign b) :
    root i j 1 b ∈ PosRoots n := ⟨i,j,hij,b,hb,by simp [root]⟩

theorem root_or_neg_pos {i j : Fin n} (hij : i ≠ j) {a b : ℝ} (ha : Sign a) (hb : Sign b) :
    root i j a b ∈ PosRoots n ∨ -root i j a b ∈ PosRoots n := by
  have aux {p q : Fin n} (hpq : p < q) {s t : ℝ} (hs : Sign s) (ht : Sign t) :
      root p q s t ∈ PosRoots n ∨ -root p q s t ∈ PosRoots n := by
    rcases hs with rfl | rfl
    · exact Or.inl (root_pos hpq ht)
    · right
      rw [neg_root, neg_neg]
      apply root_pos hpq
      rcases ht with rfl | rfl <;> simp [Sign]
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux h ha hb
  · rw [root_swap]
    exact aux h hb ha

theorem node_not_sum {w : SPerm n} {u v : Vec n} (hu : u ∈ positive w) (hv : v ∈ positive w)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) : u + v ∉ nodes w := by
  intro h
  apply h.2
  apply Submodule.add_mem <;> apply Submodule.subset_span
  · exact ⟨hu, by simpa using hv0⟩
  · exact ⟨hv, by simpa using hu0⟩

theorem root_ne_zero {i j : Fin n} (hij : i ≠ j) {a b : ℝ} (ha : Sign a) :
    root i j a b ≠ 0 := by
  intro h
  have he := congrFun h i
  simp [root_apply, hij, ha.ne_zero] at he

theorem mem_E_iff (w : SPerm n) (i : Fin n) :
    i ∈ negEvenCoords w ↔ ∀ x : Vec n, (act w x = x ∨ act w x = -x) → x i = 0 := by
  refine ⟨fun hi _ hx => eigen_vanish w hi hx, fun h => ?_⟩
  by_contra hn
  obtain ⟨x, hx, _, he⟩ := eigen_nonzero w hn
  linarith [h x he]

theorem root_E_iff {w : SPerm n} {i j : Fin n} {a b : ℝ} (ha : Sign a) (hb : Sign b)
    (hz : root i j a b ∈ Zr w) : i ∈ negEvenCoords w ↔ j ∈ negEvenCoords w := by
  rw [mem_E_iff, mem_E_iff]
  constructor <;> intro h x hx <;> have he := hz.2 x hx <;>
    rw [root_dot] at he <;> specialize h x hx <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith

theorem root_mem_Zr_of_E {w : SPerm n} {i j : Fin n} (hi : i ∈ negEvenCoords w)
    (hj : j ∈ negEvenCoords w) (hij : i ≠ j) {a b : ℝ} (ha : Sign a) (hb : Sign b) :
    root i j a b ∈ Zr w := by
  refine ⟨⟨i,j,hij,a,b,ha,hb,rfl⟩, fun x hx => ?_⟩
  simp [root_dot, eigen_vanish w hi hx, eigen_vanish w hj hx]

theorem node_same_end {w : SPerm n} {p j k : Fin n} (hpj : p ≠ j) (hpk : p ≠ k)
    {a b d : ℝ} (ha : Sign a) (hb : Sign b) (hd : Sign d)
    (hu : root p j a b ∈ nodes w) (hv : root p k a d ∈ nodes w) : j = k := by
  by_contra hjk
  have hnd : Sign (-d) := by rcases hd with rfl | rfl <;> simp [Sign]
  let z := root j k b (-d)
  have heq : z + root p k a d = root p j a b := by dsimp [z, root]; module
  have hz : z ∈ Zr w := by
    refine ⟨⟨j,k,hjk,b,-d,hb,hnd,rfl⟩, fun x hx => ?_⟩
    have h1 := hu.1.1.2 x hx
    have h2 := hv.1.1.2 x hx
    simp only [z, root_dot] at *
    linarith
  rcases root_or_neg_pos hjk hb hnd with hp | hp
  · exact node_not_sum ⟨hz,hp⟩ hv.1 (root_ne_zero hjk hb) (root_ne_zero hpk ha) (heq ▸ hu)
  · have hzn : -z ∈ Zr w := by
      refine ⟨?_, fun x hx => ?_⟩
      · change -root j k b (-d) ∈ Roots n
        rw [neg_root, neg_neg]
        refine ⟨j,k,hjk,-b,d,?_,hd,rfl⟩
        rcases hb with rfl | rfl <;> simp
      · change dot (-root j k b (-d)) x = 0
        rw [neg_root, root_dot]
        have hh := hz.2 x hx
        simp only [z, root_dot] at hh
        linarith
    have eq' : -z + root p j a b = root p k a d := by rw [← heq]; abel
    apply node_not_sum ⟨hzn,hp⟩ hu.1 (neg_ne_zero.mpr (root_ne_zero hjk hb))
      (root_ne_zero hpj ha)
    rwa [eq']

theorem node_eq_at_nonzero_end {w : SPerm n} {p : Fin n} (hp : p ∉ negEvenCoords w)
    {u v : Vec n} (hu : u ∈ nodes w) (hv : v ∈ nodes w) (he : u p = v p) (hne : u p ≠ 0) :
    u = v := by
  have repr (r : Vec n) (hr : r ∈ nodes w) (hrp : r p ≠ 0) :
      ∃ j, p ≠ j ∧ ∃ b, Sign b ∧ r = root p j (r p) b ∧ Sign (r p) := by
    obtain ⟨i,j,hij,a,b,ha,hb,hr'⟩ := hr.1.1.1
    change r = root i j a b at hr'
    subst r
    by_cases hi : p = i
    · subst p
      exact ⟨j,hij,b,hb,by simp [root_apply,hij],by simpa [Sign,root_apply,hij] using ha⟩
    by_cases hj : p = j
    · subst p
      exact ⟨i,hij.symm,a,ha,by simp [root_apply,hi,← root_swap i j],by simpa [Sign,root_apply,hi] using hb⟩
    exact False.elim (hrp (by simp [root_apply,hi,hj]))
  obtain ⟨j,hpj,b,hb,hu',ha⟩ := repr u hu hne
  obtain ⟨k,hpk,d,hd,hv',_⟩ := repr v hv (he ▸ hne)
  rw [← he] at hv'
  have hjk := node_same_end hpj hpk ha hb hd (hu' ▸ hu) (hv' ▸ hv)
  subst k
  obtain ⟨x,hx,_,heig⟩ := eigen_nonzero w hp
  have eu := hu.1.1.2 x heig
  have ev := hv.1.1.2 x heig
  rw [hu',root_dot,hx,mul_one] at eu
  rw [hv',root_dot,hx,mul_one] at ev
  have hbd : b = d := by
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> first | rfl | exfalso; apply hne; linarith
  exact hu'.trans (hbd ▸ hv'.symm)

theorem positive_repr {w : SPerm n} {v : Vec n} (hv : v ∈ positive w) :
    ∃ i j : Fin n, i < j ∧ ∃ b : ℝ, Sign b ∧ v = root i j 1 b := by
  obtain ⟨i,j,hij,b,hb,h⟩ := hv.2
  exact ⟨i,j,hij,b,hb,by simpa [root] using h⟩

theorem sign_at {w : SPerm n} {v : Vec n} (hv : v ∈ positive w) {i : Fin n} (hi : v i ≠ 0) :
    Sign (v i) := by
  obtain ⟨j,k,hjk,b,hb,rfl⟩ := positive_repr hv
  by_cases hj : i = j <;> by_cases hk : i = k <;> simp_all [Sign,root_apply]

def onE (w : SPerm n) (v : Vec n) := ∀ k ∉ negEvenCoords w, v k = 0
def dNodes (w : SPerm n) := {v ∈ nodes w | onE w v}

theorem root_onE {w : SPerm n} {i j : Fin n} {a b : ℝ}
    (hi : i ∈ negEvenCoords w) (hj : j ∈ negEvenCoords w) : onE w (root i j a b) := by
  intro k hk
  have h1 : k ≠ i := fun h => hk (h ▸ hi)
  have h2 : k ≠ j := fun h => hk (h ▸ hj)
  simp [root_apply,h1,h2]

theorem positive_dichotomy {w : SPerm n} {v : Vec n} (hv : v ∈ positive w) :
    onE w v ∨ ∀ k ∈ negEvenCoords w, v k = 0 := by
  obtain ⟨i,j,hij,b,hb,rfl⟩ := positive_repr hv
  have he := root_E_iff (Or.inl rfl) hb hv.1
  by_cases hi : i ∈ negEvenCoords w
  · exact Or.inl (root_onE hi (he.mp hi))
  · right
    intro k hk
    have h1 : k ≠ i := fun h => hi (h ▸ hk)
    have h2 : k ≠ j := fun h => hi (he.mpr (h ▸ hk))
    simp [root_apply,h1,h2]

theorem dNodes_closed {w : SPerm n} {u v : Vec n} (hu : u ∈ dNodes w) (hv : v ∈ nodes w)
    (h : Jn u v) : v ∈ dNodes w := by
  refine ⟨hv, (positive_dichotomy hv.1).resolve_right (fun hz => h.2 ?_)⟩
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ negEvenCoords w
  · simp [hz i hi]
  · simp [hu.2 i hi]

theorem branch_onE {w : SPerm n} {C : Set (Vec n)} {b : Vec n}
    (h : OddShape (nodes w) C b) : b ∈ dNodes w := by
  have hb := h.1.1 h.2.1
  obtain ⟨i,j,hij,t,ht,rfl⟩ := positive_repr hb.1
  refine ⟨hb, ?_⟩
  have he := root_E_iff (Or.inl rfl) ht hb.1.1
  by_contra hn
  have hni : i ∉ negEvenCoords w := fun hi => hn (root_onE hi (he.mp hi))
  have hnj : j ∉ negEvenCoords w := fun hj => hni (he.mpr hj)
  let B := root i j 1 t
  let N := {v | v ∈ C ∧ Jn B v}
  obtain ⟨x,y,z,hxy,hxz,hyz,hN⟩ := Set.ncard_eq_three.mp h.2.2.1
  have hx : x ∈ N := by change x ∈ {v | _}; rw [hN]; simp
  have hy : y ∈ N := by change y ∈ {v | _}; rw [hN]; simp
  have hz : z ∈ N := by change z ∈ {v | _}; rw [hN]; simp
  have incident {v : Vec n} (hv : v ∈ N) : v i ≠ 0 ∨ v j ≠ 0 := by
    by_contra! hc
    exact hv.2.2 (by simp [B,root_dot,hc.1,hc.2])
  have unique {p : Fin n} (hp : p ∉ negEvenCoords w) (hs : Sign (B p))
      {u v : Vec n} (hu : u ∈ N) (hv : v ∈ N) (hu0 : u p ≠ 0) (hv0 : v p ≠ 0) : u = v := by
    have opp {r : Vec n} (hr : r ∈ N) (hr0 : r p ≠ 0) : r p = -(B p) := by
      have hrn := h.1.1 hr.1
      have hne : B p ≠ r p := fun eq => hr.2.1 (node_eq_at_nonzero_end hp hb hrn eq hs.ne_zero)
      rcases sign_at hrn.1 hr0 with h' | h' <;> rcases hs with hs | hs <;> simp_all
    exact node_eq_at_nonzero_end hp (h.1.1 hu.1) (h.1.1 hv.1) ((opp hu hu0).trans (opp hv hv0).symm) hu0
  have hsi : Sign (B i) := by simp [B,Sign,root_apply,hij.ne]
  have hsj : Sign (B j) := by simpa [B,root_apply,hij.ne'] using ht
  have ui := @unique i hni hsi
  have uj := @unique j hnj hsj
  rcases incident hx with hi | hi <;> rcases incident hy with hj | hj <;> rcases incident hz with hk | hk <;>
    first | exact hxy (ui hx hy hi hj) | exact hxz (ui hx hz hi hk) | exact hyz (ui hy hz hj hk)
          | exact hxy (uj hx hy hi hj) | exact hxz (uj hx hz hi hk) | exact hyz (uj hy hz hj hk)

theorem comp_contained {Z C D : Set (Vec n)} (hC : IsCompS Z C)
    (hD : ∀ x ∈ D, ∀ y ∈ Z, Jn x y → y ∈ D) (hne : (C ∩ D).Nonempty) : C ⊆ D := by
  have h := hC.2.2.2 (C ∩ D) Set.inter_subset_left hne
    (fun x hx y hy hxy => ⟨hy,hD x hx.2 y (hC.1 hy) hxy⟩)
  exact fun x hx => (show x ∈ C ∩ D by rwa [h]).2

theorem oddShape_subset {w : SPerm n} {C : Set (Vec n)} {b : Vec n} (h : OddShape (nodes w) C b) :
    C ⊆ dNodes w := comp_contained h.1 (fun _ hu _ hv => dNodes_closed hu hv)
      ⟨b,h.2.1,branch_onE h⟩

def allowed (E : Finset (Fin n)) (i j : Fin n) (b : ℝ) : Prop :=
  (b = -1 ∧ ∀ k ∈ E, i < k → k < j → False) ∨
  (b = 1 ∧ ∀ k ∈ E, i < k → k = j)

theorem positive_E {w : SPerm n} {i j : Fin n} (hi : i ∈ negEvenCoords w)
    (hj : j ∈ negEvenCoords w) (hij : i < j) {b : ℝ} (hb : Sign b) :
    root i j 1 b ∈ positive w :=
  ⟨root_mem_Zr_of_E hi hj hij.ne (Or.inl rfl) hb, root_pos hij hb⟩

theorem allowed_of_simple {w : SPerm n} {i j : Fin n} (hi : i ∈ negEvenCoords w)
    (hj : j ∈ negEvenCoords w) (_hij : i < j) {b : ℝ} (hb : Sign b)
    (hv : root i j 1 b ∈ nodes w) : allowed (negEvenCoords w) i j b := by
  rcases hb with rfl | rfl
  · refine Or.inr ⟨rfl, fun k hk hik => ?_⟩
    by_contra hkj
    have hp : root k j 1 1 ∈ positive w := by
      rcases lt_or_gt_of_ne hkj with h | h
      · exact positive_E hk hj h (Or.inl rfl)
      · rw [root_swap]; exact positive_E hj hk h (Or.inl rfl)
    apply node_not_sum (positive_E hi hk hik (Or.inr rfl)) hp
      (root_ne_zero hik.ne (Or.inl rfl)) (root_ne_zero hkj (Or.inl rfl))
    convert hv using 1; unfold root; module
  · refine Or.inl ⟨rfl, fun k hk hik hkj => ?_⟩
    apply node_not_sum (positive_E hi hk hik (Or.inr rfl)) (positive_E hk hj hkj (Or.inr rfl))
      (root_ne_zero hik.ne (Or.inl rfl)) (root_ne_zero hkj.ne (Or.inl rfl))
    convert hv using 1; unfold root; module

theorem simple_of_witness {P : Set (Vec n)} {v y : Vec n} (hv : v ∈ P)
    (hy : dot v y < 0) (h : ∀ u ∈ P, u ≠ v → 0 ≤ dot u y) : v ∈ Smp P := by
  refine ⟨hv, fun hm => hy.not_ge ?_⟩
  apply Submodule.span_induction (p := fun x _ => 0 ≤ dot x y) _ _ _ _ hm
  · exact fun x hx => h x hx.1 hx.2
  · simp [dot]
  · exact fun x z _ _ hx hz => by simpa [dot_add_left] using add_nonneg hx hz
  · intro a x _ hx
    change 0 ≤ dot ((a : ℝ) • x) y
    rw [dot_smul_left]
    exact mul_nonneg a.2 hx

theorem simple_of_allowed {w : SPerm n} {i j : Fin n} (hi : i ∈ negEvenCoords w)
    (hj : j ∈ negEvenCoords w) (hij : i < j) {b : ℝ}
    (ha : allowed (negEvenCoords w) i j b) : root i j 1 b ∈ nodes w := by
  classical
  let y : Vec n := fun k => if k ∈ negEvenCoords w then
      if k < i then 1 else if k = j then -b else 0 else 0
  have hb : Sign b := ha.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)
  apply simple_of_witness (y := y) (positive_E hi hj hij hb)
  · rcases hb with h | h <;> simp [root_dot,y,hi,hj,hij.ne,hij.not_gt,h]
  intro u hu hne
  obtain ⟨k,l,hkl,d,hd,rfl⟩ := positive_repr hu
  have hiff := root_E_iff (Or.inl rfl) hd hu.1
  by_cases hk : k ∈ negEvenCoords w
  · have hl := hiff.mp hk
    have he : ¬ (k = i ∧ l = j ∧ d = b) := by rintro ⟨rfl,rfl,rfl⟩; exact hne rfl
    simp only [root_dot,y,ite_eq_left hk,ite_eq_left hl,one_mul]
    rcases ha with ⟨rfl,hh⟩ | ⟨rfl,hh⟩ <;> rcases hd with rfl | rfl <;>
      have h1 := hh k hk <;> have h2 := hh l hl <;>
      split_ifs <;> norm_num at he ⊢ <;> try omega
    subst l
    exact h1 (lt_of_le_of_ne (by omega) (by rintro rfl; exact he rfl rfl)) hkl
  · have hl : l ∉ negEvenCoords w := fun h => hk (hiff.mpr h)
    simp [root_dot,y,hk,hl]

theorem mem_dNodes_iff {w : SPerm n} {v : Vec n} : v ∈ dNodes w ↔
    ∃ i ∈ negEvenCoords w, ∃ j ∈ negEvenCoords w, i < j ∧
      ∃ b, allowed (negEvenCoords w) i j b ∧ v = root i j 1 b := by
  constructor
  · intro hv
    obtain ⟨i,j,hij,b,hb,rfl⟩ := positive_repr hv.1.1
    have hi : i ∈ negEvenCoords w := by
      by_contra hn
      have h := hv.2 i hn
      simp [root_apply,hij.ne] at h
    have hj := (root_E_iff (Or.inl rfl) hb hv.1.1.1).mp hi
    exact ⟨i,hi,j,hj,hij,b,allowed_of_simple hi hj hij hb hv.1,rfl⟩
  · rintro ⟨i,hi,j,hj,hij,b,ha,rfl⟩
    exact ⟨simple_of_allowed hi hj hij ha,root_onE hi hj⟩

theorem root_eq_params {i j k l : Fin n} (hij : i < j) (hkl : k < l) {s t : ℝ}
    (hs : Sign s) (ht : Sign t) (eq : root i j 1 s = root k l 1 t) :
    i = k ∧ j = l ∧ s = t := by
  have supp {a b : Fin n} (hab : a < b) {r : ℝ} (hr : Sign r) (p : Fin n) :
      root a b 1 r p ≠ 0 ↔ p = a ∨ p = b := by
    rcases hr with rfl | rfl <;> simp only [root_apply] <;> split_ifs <;> simp_all
  have he (p : Fin n) : (p = i ∨ p = j) ↔ (p = k ∨ p = l) := by
    rw [← supp hij hs,eq,supp hkl ht]
  have hi := he i
  have hj := he j
  have hk := he k
  have hl := he l
  obtain ⟨rfl,rfl⟩ : i = k ∧ j = l := by omega
  exact ⟨rfl,rfl,by simpa [root_apply,hij.ne'] using congrFun eq j⟩

variable {m : ℕ}

def leftIx (_h : 2 ≤ m) (a : Fin m) : Fin m := ⟨min a.val (m-2), by omega⟩
def rightIx (h : 2 ≤ m) (a : Fin m) : Fin m := ⟨(leftIx h a).val + 1, by simp [leftIx]; omega⟩
def endSign (a : Fin m) : ℝ := if a.val + 1 = m then 1 else -1
def vertex (f : Fin m ↪o Fin n) (h : 2 ≤ m) (a : Fin m) : Vec n :=
  root (f (leftIx h a)) (f (rightIx h a)) 1 (endSign a)

theorem vertex_inj (f : Fin m ↪o Fin n) (h : 2 ≤ m) : Function.Injective (vertex f h) := by
  have hi (a : Fin m) : f (leftIx h a) < f (rightIx h a) := f.strictMono (by
    change _ < (⟨_,_⟩ : Fin m); exact Nat.lt_succ_self _)
  have hs (a : Fin m) : Sign (endSign a) := by unfold endSign; split_ifs <;> simp [Sign]
  intro a b he
  obtain ⟨hi,_,hs⟩ := root_eq_params (hi a) (hi b) (hs a) (hs b) he
  have e := congrArg Fin.val (f.injective hi)
  simp only [leftIx] at e
  apply Fin.ext
  unfold endSign at hs
  split_ifs at hs <;> first | omega | norm_num at hs

theorem dNodes_range (w : SPerm n) (hm : (negEvenCoords w).card = m) (h : 2 ≤ m) :
    dNodes w = Set.range (vertex ((negEvenCoords w).orderEmbOfFin hm) h) := by
  let E := negEvenCoords w
  let f := E.orderEmbOfFin hm
  have hf (a : Fin m) : f a ∈ E := E.orderEmbOfFin_mem hm a
  have surj {i : Fin n} (hi : i ∈ E) : ∃ a, f a = i := by
    change i ∈ Set.range (E.orderEmbOfFin hm)
    rwa [range_orderEmbOfFin]
  ext v
  rw [mem_dNodes_iff]
  constructor
  · rintro ⟨i,hi,j,hj,hij,b,ha,rfl⟩
    obtain ⟨a,rfl⟩ := surj hi
    obtain ⟨c,rfl⟩ := surj hj
    have hac : a < c := f.lt_iff_lt.mp hij
    let d : Fin m := ⟨a.val+1,by omega⟩
    have had : f a < f d := f.strictMono (Nat.lt_succ_self _)
    rcases ha with ⟨rfl,hh⟩ | ⟨rfl,hh⟩
    · have hd := hh _ (hf d) had
      have he : d = c := Fin.ext (by
        have hn : ¬ d < c := fun ht => hd (f.strictMono ht)
        change a.val+1 = c.val
        change ¬ a.val+1 < c.val at hn
        omega)
      refine ⟨a,?_⟩
      change vertex f h a = _
      have hl : leftIx h a = a := Fin.ext (by dsimp [leftIx]; omega)
      have hr : rightIx h a = c := (show rightIx h a = d by apply Fin.ext; dsimp [rightIx,leftIx,d]; omega).trans he
      simp [vertex,hl,hr,endSign,show a.val+1 ≠ m by omega]
    · let last : Fin m := ⟨m-1,by omega⟩
      have hal : f a < f last := f.strictMono (by change a.val < m-1; omega)
      have hd := congrArg Fin.val (f.injective (hh _ (hf d) had))
      have hl := congrArg Fin.val (f.injective (hh _ (hf last) hal))
      change a.val + 1 = c.val at hd
      change m-1 = c.val at hl
      refine ⟨last,?_⟩
      change vertex f h last = _
      have h1 : leftIx h last = a := Fin.ext (by dsimp [leftIx,last]; omega)
      have h2 : rightIx h last = c := Fin.ext (by dsimp [rightIx,leftIx,last]; omega)
      simp [vertex,h1,h2,endSign,last,show m-1+1=m by omega]
  · rintro ⟨a,rfl⟩
    let l := leftIx h a
    let r := rightIx h a
    refine ⟨f l,hf l,f r,hf r,f.strictMono (Nat.lt_succ_self _),endSign a,?_,rfl⟩
    by_cases he : a.val+1=m
    · refine Or.inr ⟨by simp [endSign,he],fun k hk hlt => ?_⟩
      obtain ⟨u,rfl⟩ := surj hk
      apply congrArg f
      have hu := f.lt_iff_lt.mp hlt
      apply Fin.ext
      change min a.val (m-2) < u.val at hu
      change u.val = min a.val (m-2)+1
      omega
    · refine Or.inl ⟨by simp [endSign,he],fun k hk hlt hgt => ?_⟩
      obtain ⟨u,rfl⟩ := surj hk
      have h1 := f.lt_iff_lt.mp hlt
      have h2 := f.lt_iff_lt.mp hgt
      change l.val < u.val at h1
      change u.val < l.val+1 at h2
      omega

def adjacent (a b : Fin m) : Prop :=
  (a.val + 1 = b.val ∧ b.val + 1 < m) ∨ (b.val + 1 = a.val ∧ a.val + 1 < m) ∨
  (a.val + 3 = m ∧ b.val + 1 = m) ∨ (b.val + 3 = m ∧ a.val + 1 = m)

set_option maxHeartbeats 1000000 in
theorem vertex_join (f : Fin m ↪o Fin n) (h : 2 ≤ m) (a b : Fin m) :
    Jn (vertex f h a) (vertex f h b) ↔ adjacent a b := by
  unfold Jn
  simp only [ne_eq, (vertex_inj f h).eq_iff]
  simp only [vertex, root_dot,root_apply, f.injective.eq_iff,
    Fin.ext_iff,leftIx,rightIx,endSign,adjacent]
  split_ifs <;> norm_num <;> omega

theorem prefix_connected {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (P : Fin m → Prop)
    (step : ∀ a b : Fin m, a.val + 1 = b.val → b.val < k → (P a ↔ P b))
    (a : Fin m) (ha : a.val < k) : P a ↔ P ⟨0,hk.trans_le hkm⟩ := by
  obtain ⟨a,hm⟩ := a
  induction a with
  | zero => rfl
  | succ a ih =>
    change a+1 < k at ha
    have ham : a < m := by omega
    have hak : (⟨a,ham⟩ : Fin m).val < k := Nat.lt_of_succ_lt ha
    exact (step ⟨a,ham⟩ ⟨a+1,hm⟩ rfl ha).symm.trans (ih ham hak)

theorem diagram_connected (hm : 4 ≤ m) (P : Fin m → Prop)
    (hP : ∀ a b, adjacent a b → (P a ↔ P b)) (a b : Fin m) : P a ↔ P b := by
  let z : Fin m := ⟨0,by omega⟩
  have init (a : Fin m) (ha : a.val < m-1) : P a ↔ P z :=
    prefix_connected (by omega : 0 < m-1) (by omega) P
      (fun i j hij hj => hP i j (Or.inl ⟨hij,by omega⟩)) a ha
  have allv (a : Fin m) : P a ↔ P z := by
    by_cases ha : a.val < m-1
    · exact init a ha
    let c : Fin m := ⟨m-3,by omega⟩
    have hc : c.val + 3 = m := by dsimp [c]; omega
    exact (hP a c (Or.inr (Or.inr (Or.inr ⟨hc,by omega⟩)))).trans (init c (by omega))
  exact (allv a).trans (allv b).symm

theorem adj_symm {a b : Fin m} (h : adjacent a b) : adjacent b a := by
  unfold adjacent at *; tauto

theorem dNodes_comp (w : SPerm n) (hm : 4 ≤ (negEvenCoords w).card) :
    IsCompS (nodes w) (dNodes w) := by
  let m := (negEvenCoords w).card
  let f := (negEvenCoords w).orderEmbOfFin (k := m) rfl
  let h : 2 ≤ m := by dsimp [m]; omega
  let V := vertex f h
  have hR : dNodes w = Set.range V := dNodes_range w rfl h
  have hv (a) : V a ∈ dNodes w := hR.symm ▸ Set.mem_range_self a
  let z : Fin m := ⟨0,by omega⟩
  refine ⟨fun _ hx => hx.1, ⟨V z,hv z⟩, fun _ hx _ hy => dNodes_closed hx hy, ?_⟩
  intro D hD hne hc
  refine Set.Subset.antisymm hD ?_
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,rfl⟩ := hR ▸ hD hx
  intro y hy
  obtain ⟨b,rfl⟩ := hR ▸ hy
  apply (diagram_connected hm (fun t => V t ∈ D) _ a b).mp hx
  intro i j he
  exact ⟨fun hi => hc _ hi _ (hv j) ((vertex_join f h i j).mpr he),
    fun hj => hc _ hj _ (hv i) ((vertex_join f h j i).mpr (adj_symm he))⟩

theorem oddShape_large {w : SPerm n} {C : Set (Vec n)} {b : Vec n}
    (h : OddShape (nodes w) C b) : 4 ≤ (negEvenCoords w).card := by
  have hsub := oddShape_subset h
  obtain ⟨i,hi,j,hj,hij,_⟩ := mem_dNodes_iff.mp (hsub h.2.1)
  have h2 : 2 ≤ (negEvenCoords w).card := Finset.one_lt_card.mpr ⟨i,hi,j,hj,hij.ne⟩
  have hR := dNodes_range w rfl h2
  let N := {v | v ∈ C ∧ Jn b v}
  have hN : N ⊆ dNodes w := fun v hv => hsub hv.1
  rw [hR] at hN
  have hc := Set.ncard_le_ncard hN (Set.finite_range _)
  rw [Set.ncard_range_of_injective (vertex_inj ..),Nat.card_fin] at hc
  have he := negEvenCoords_even w
  have h3 : N.ncard = 3 := h.2.2.1
  obtain ⟨k,hk⟩ := he
  omega

theorem oddShape_eq {w : SPerm n} {C : Set (Vec n)} {b : Vec n}
    (h : OddShape (nodes w) C b) : C = dNodes w := by
  have hd := dNodes_comp w (oddShape_large h)
  exact hd.2.2.2 C (oddShape_subset h) h.1.2.1 (fun x hx y hy hxy => h.1.2.2.1 x hx y hy.1 hxy)

theorem oddShape_exists (w : SPerm n) (hm : 4 ≤ (negEvenCoords w).card) :
    ∃ b, OddShape (nodes w) (dNodes w) b := by
  classical
  let m := (negEvenCoords w).card
  let f := (negEvenCoords w).orderEmbOfFin (k := m) rfl
  have hm' : 4 ≤ m := hm
  have h : 2 ≤ m := by omega
  let V := vertex f h
  have hinj : Function.Injective V := vertex_inj f h
  have hR : dNodes w = Set.range V := dNodes_range w rfl h
  have hv (a) : V a ∈ dNodes w := hR.symm ▸ Set.mem_range_self a
  let c : Fin m := ⟨m-3,by omega⟩
  let p : Fin m := ⟨m-4,by omega⟩
  let u : Fin m := ⟨m-2,by omega⟩
  let v : Fin m := ⟨m-1,by omega⟩
  have hc : c.val = m-3 := rfl
  have hp : p.val = m-4 := rfl
  have hu : u.val = m-2 := rfl
  have hv' : v.val = m-1 := rfl
  have hadj (a b : Fin m) : Jn (V a) (V b) ↔ adjacent a b := vertex_join f h a b
  refine ⟨V c,dNodes_comp w hm,hv c,?_,?_⟩
  · apply Set.ncard_eq_three.mpr
    refine ⟨V p,V u,V v,hinj.ne (by omega),hinj.ne (by omega),hinj.ne (by omega),?_⟩
    ext x
    constructor
    · rintro ⟨hx,hcx⟩
      obtain ⟨a,rfl⟩ := hR ▸ hx
      have he := (hadj c a).mp hcx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,hinj.eq_iff]
      unfold adjacent at he
      omega
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl) <;> refine ⟨hv _,(hadj _ _).mpr ?_⟩ <;> unfold adjacent <;> omega
  intro D hD
  have singleton_leaf (a : Fin m) (ha : a = u ∨ a = v) (haD : V a ∈ D) : D = {V a} := by
    symm
    apply hD.2.2.2 _ (Set.singleton_subset_iff.mpr haD) (Set.singleton_nonempty _)
    rintro _ rfl x hx hxj
    have hx' := hD.1 hx
    obtain ⟨b,rfl⟩ := hR ▸ hx'.1
    have hbc : b ≠ c := fun e => hx'.2 (congrArg V e)
    have he := (hadj a b).mp hxj
    unfold adjacent at he
    rcases ha with rfl | rfl <;> exfalso <;> omega
  by_cases huD : V u ∈ D
  · simp [singleton_leaf u (Or.inl rfl) huD]
  by_cases hvD : V v ∈ D
  · simp [singleton_leaf v (Or.inr rfl) hvD]
  let g : Fin (m-3) → Vec n := fun i => V ⟨i.val,by omega⟩
  have hsub : D ⊆ Set.range g := by
    intro x hx
    have hx' := hD.1 hx
    obtain ⟨a,rfl⟩ := hR ▸ hx'.1
    have hac : a ≠ c := fun e => hx'.2 (congrArg V e)
    have hau : a ≠ u := fun e => huD (e ▸ hx)
    have hav : a ≠ v := fun e => hvD (e ▸ hx)
    exact ⟨⟨a.val,by omega⟩,rfl⟩
  have hinit (a : Fin m) (ha : a.val < m-3) : V a ∈ dNodes w \ {V c} :=
    ⟨hv a,fun e => (show a ≠ c by omega) (hinj e)⟩
  have conn (a : Fin m) (ha : a.val < m-3) : V a ∈ D ↔ V ⟨0,by omega⟩ ∈ D := by
    apply prefix_connected (by omega : 0 < m-3) (by omega) (fun i => V i ∈ D) _ a ha
    intro i j he hj
    have e : adjacent i j := Or.inl ⟨he,by omega⟩
    exact ⟨fun hi => hD.2.2.1 _ hi _ (hinit j hj) ((hadj i j).mpr e),
      fun hh => hD.2.2.1 _ hh _ (hinit i (by omega)) ((hadj j i).mpr (adj_symm e))⟩
  obtain ⟨x,hx⟩ := hD.2.1
  obtain ⟨a,rfl⟩ := hsub hx
  have hzero := (conn ⟨a.val,by omega⟩ a.isLt).mp hx
  have heq : D = Set.range g := Set.Subset.antisymm hsub (by
    rintro _ ⟨i,rfl⟩
    exact (conn ⟨i.val,by omega⟩ i.isLt).mpr hzero)
  have hginj : Function.Injective g := fun i j e => Fin.ext (congrArg (fun a : Fin m => a.val) (hinj e))
  rw [heq,Set.ncard_range_of_injective hginj,Nat.card_fin]
  obtain ⟨k,hk⟩ := negEvenCoords_even w
  change m = k+k at hk
  exact ⟨k-2,by omega⟩

theorem orthogonal_dNodes {w : SPerm n} (hm : 2 ≤ (negEvenCoords w).card)
    {x : Vec n} (hx : ∀ c ∈ dNodes w, dot c x = 0) :
    ∀ i ∈ negEvenCoords w, x i = 0 := by
  let m := (negEvenCoords w).card
  let f := (negEvenCoords w).orderEmbOfFin (k := m) rfl
  let z : Fin m := ⟨0,by dsimp [m]; omega⟩
  have hm' : 2 ≤ m := hm
  have hR := dNodes_range w rfl hm
  have he (a : Fin m) : x (f (leftIx hm a)) + endSign a * x (f (rightIx hm a)) = 0 := by
    have hc : vertex f hm a ∈ dNodes w := hR.symm ▸ Set.mem_range_self a
    simpa [vertex,root_dot] using hx _ hc
  have hconst (a : Fin m) : x (f a) = x (f z) := by
    apply (prefix_connected (by omega : 0 < m) le_rfl (fun i => x (f i) = x (f z)) _ a a.isLt).mpr rfl
    intro i j hij _
    have h1 : leftIx hm i = i := Fin.ext (by dsimp [leftIx]; omega)
    have h2 : rightIx hm i = j := Fin.ext (by dsimp [rightIx,leftIx]; omega)
    have hs : endSign i = -1 := by simp [endSign,show i.val + 1 ≠ m by omega]
    have hval := he i
    rw [h1,h2,hs] at hval
    rw [show x (f i) = x (f j) by linarith]
  let last : Fin m := ⟨m-1,by omega⟩
  have hs : endSign last = 1 := by simp [endSign,last,show m-1+1=m by omega]
  have ht := he last
  rw [hs,hconst (leftIx hm last),hconst (rightIx hm last)] at ht
  intro i hi
  have hr : i ∈ Set.range f := by rwa [Finset.range_orderEmbOfFin]
  obtain ⟨a,rfl⟩ := hr
  linarith [hconst a]

theorem E_invariant (w : SPerm n) (i : Fin n) :
    w.σ i ∈ negEvenCoords w ↔ i ∈ negEvenCoords w := by
  rw [mem_negEvenCoords,mem_negEvenCoords,orbit_eq_of_mem w ((mem_orbit ..).mpr
    ((Equiv.Perm.SameCycle.refl w.σ i).apply_right))]

theorem E_inv_invariant (w : SPerm n) (i : Fin n) :
    w.σ.symm i ∈ negEvenCoords w ↔ i ∈ negEvenCoords w := by
  simpa using (E_invariant w (w.σ.symm i)).symm

noncomputable def restricted (w : SPerm n) : SPerm n where
  σ := {
    toFun := fun i => if i ∈ negEvenCoords w then w.σ i else i
    invFun := fun i => if i ∈ negEvenCoords w then w.σ.symm i else i
    left_inv := by
      intro i
      by_cases hi : i ∈ negEvenCoords w <;> simp [hi,E_invariant]
    right_inv := by
      intro i
      by_cases hi : i ∈ negEvenCoords w <;> simp [hi,E_inv_invariant] }
  ε := fun i => if i ∈ negEvenCoords w then w.ε i else 1
  hε := by intro i; split_ifs; exact w.hε i; exact Or.inl rfl

theorem act_restricted (w : SPerm n) (x : Vec n) (i : Fin n) :
    act (restricted w) x i = if i ∈ negEvenCoords w then act w x i else x i := by
  by_cases hi : i ∈ negEvenCoords w <;> simp [act,restricted,hi,E_inv_invariant]

theorem restricted_agrees (w : SPerm n) {c : Vec n} (hc : c ∈ dNodes w) :
    act w c = act (restricted w) c := by
  ext i
  rw [act_restricted]
  split_ifs with hi
  · rfl
  · simp [act,hc.2 i hi,hc.2 _ (mt (E_inv_invariant w i).mp hi)]

theorem inD_iff_prod (w : SPerm n) : InD w ↔ ∏ i, w.ε i = 1 := by
  rw [sign_prod,neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)]
  rfl

theorem restricted_inD_iff (w : SPerm n) : InD (restricted w) ↔ Even (qneg w) := by
  rw [inD_iff_prod]
  change (∏ i, if i ∈ negEvenCoords w then w.ε i else 1) = 1 ↔ _
  rw [Finset.prod_ite_mem_eq,negEvenCoords_prod,neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)]

theorem dot_right_axis (x : Vec n) (i : Fin n) : dot x (axis i) = x i := by
  classical
  simp [dot,axis,Pi.single_apply,mul_ite]

theorem agree_axis {w v : SPerm n} (hm : 2 ≤ (negEvenCoords w).card)
    (ha : ∀ c ∈ dNodes w, act w c = act v c) {i : Fin n} (hi : i ∈ negEvenCoords w) :
    act w (axis i) = act v (axis i) := by
  ext k
  let x : Vec n := fun j => act w (axis j) k - act v (axis j) k
  apply sub_eq_zero.mp (orthogonal_dNodes hm (x := x) _ i hi)
  intro c hc
  obtain ⟨p,j,hpj,t,ht,rfl⟩ := positive_repr hc.1.1
  have he := congrFun (ha _ hc) k
  simp only [root, act_add, act_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] at he
  simp only [root_dot,x,one_mul]
  linarith

theorem axis_sum (w : SPerm n) (i : Fin n) : ∑ k, act w (axis i) k = (w.ε i : ℝ) := by
  classical
  simp [act_axis,axis,Pi.single_apply,mul_ite]

theorem dNodes_parity {w v : SPerm n} (hm : 2 ≤ (negEvenCoords w).card) (hv : InD v)
    (hfix : ∀ x : Vec n, (∀ c ∈ dNodes w, dot c x = 0) → act v x = x)
    (ha : ∀ c ∈ dNodes w, act w c = act v c) : Even (qneg w) := by
  have hsign (i : Fin n) : v.ε i = (restricted w).ε i := by
    have heq : act v (axis i) = act (restricted w) (axis i) := by
      by_cases hi : i ∈ negEvenCoords w
      · exact (agree_axis hm ha hi).symm.trans (agree_axis hm (fun _ => restricted_agrees w) hi)
      · rw [hfix _ (fun c hc => (dot_right_axis c i).trans (hc.2 i hi))]
        ext k
        rw [act_restricted]
        split_ifs with hk
        · have h1 : k ≠ i := fun e => hi (e ▸ hk)
          have h2 : w.σ.symm k ≠ i := fun e => hi (e ▸ (E_inv_invariant w k).mpr hk)
          simp [act,axis,h1,h2]
        · rfl
    have hcast : (v.ε i : ℝ) = ((restricted w).ε i : ℝ) := by rw [← axis_sum,heq,axis_sum]
    exact_mod_cast hcast
  apply (restricted_inD_iff w).mp
  rw [inD_iff_prod, ← funext hsign]
  exact (inD_iff_prod v).mp hv

theorem oddComps_iff (w : SPerm n) (C : Set (Vec n)) :
    C ∈ OddComps w ↔ C = dNodes w ∧ 0 < qneg w ∧ Even (qneg w) := by
  constructor
  · rintro ⟨b,hshape,v,hv,hfix,ha⟩
    have hlarge := oddShape_large hshape
    obtain rfl := oddShape_eq hshape
    have he := dNodes_parity (by omega) hv hfix ha
    exact ⟨rfl,(negEvenCoords_size w he).mp hlarge,he⟩
  · rintro ⟨rfl,hpos,he⟩
    have hm := (negEvenCoords_size w he).mpr hpos
    obtain ⟨b,hb⟩ := oddShape_exists w hm
    refine ⟨b,hb,restricted w,(restricted_inD_iff w).mpr he,?_,fun _ hc => restricted_agrees w hc⟩
    intro x hx
    have hz := orthogonal_dNodes (by omega) hx
    ext i
    rw [act_restricted]
    split_ifs with hi
    · simp [act,hz i hi,hz _ ((E_inv_invariant w i).mpr hi)]
    · rfl

theorem dNodes_ncard (w : SPerm n) (h : 2 ≤ (negEvenCoords w).card) :
    (dNodes w).ncard = (negEvenCoords w).card := by
  rw [dNodes_range w rfl h, Set.ncard_range_of_injective (vertex_inj ..), Nat.card_fin]

end HXDNEAux

theorem LCDNE.unitProof_DNE : LCDNE.UNIT_DNE := by
  intro n w _ _
  have h (C : Set (LCDNE.Vec n)) := HXDNEAux.oddComps_iff w C
  refine ⟨fun C hC D hD => ((h C).mp hC).1.trans ((h D).mp hD).1.symm, ?_, ?_⟩
  · constructor
    · intro hc
      obtain ⟨C,hC⟩ := Set.ncard_eq_one.mp hc
      exact ((h C).mp (hC ▸ Set.mem_singleton C)).2
    · intro he
      apply Set.ncard_eq_one.mpr
      exact ⟨HXDNEAux.dNodes w, Set.ext fun C => by simp [h C, he.1, he.2]⟩
  · intro C hC
    obtain ⟨rfl, hpos, heven⟩ := (h C).mp hC
    have hm := (HXDNEAux.negEvenCoords_size w heven).mpr hpos
    exact ⟨hm, HXDNEAux.dNodes_ncard w (by omega), rfl⟩
