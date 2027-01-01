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
public import Library.Base016.Basic
public import Mathlib.Tactic
public import Library.Base016.Glue
public import Library.StepsL1l.M073

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace COXPD

open DNM1 DNM4A DNM9

def neg (n : ℕ) : Equiv.Perm (Fin n × Bool) :=
  Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.swap false true)

/-- `g` is an even signed permutation: it commutes with the negation, and the number of coordinates `i` with
`g e_i = -e_j` for some `j` is even. -/
def IsEvenSigned (n : ℕ) (g : Equiv.Perm (Fin n × Bool)) : Prop :=
  (∀ p : Fin n × Bool, g (neg n p) = neg n (g p)) ∧
    (Finset.univ.filter fun i : Fin n => (g (i, false)).2 = true).card % 2 = 0

/-- The type-D generator `s_i`: for `i + 2 ≤ n` the exchange of the coordinates `i` and `i + 1`; for `i = n - 1` the
map `± e_(n-2) ↦ ∓ e_(n-1)`, `± e_(n-1) ↦ ∓ e_(n-2)` (the points of `i - 1 = n - 2` and `i = n - 1`). -/
def genD (n : ℕ) (i : Fin n) : Equiv.Perm (Fin n × Bool) :=
  if h : i.val + 2 ≤ n then
    Equiv.prodCongr (Equiv.swap i ⟨i.val + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self (i.val + 1)) h⟩)
      (Equiv.refl Bool)
  else
    Equiv.swap (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩, false) (i, true) *
      Equiv.swap (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩, true) (i, false)

def PRESD : Prop :=
  ∀ n : ℕ, 4 ≤ n → (∃ M : CoxeterMatrix (Fin n), IsTypeD n M) ∧
    ∀ (W : Type) [Group W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W), IsTypeD n M →
      ∃ φ : W →* Equiv.Perm (Fin n × Bool), (∀ i : Fin n, φ (cs.simple i) = genD n i) ∧ Function.Injective φ ∧
        ∀ g : Equiv.Perm (Fin n × Bool), (∃ w : W, φ w = g) ↔ IsEvenSigned n g

def UNITD : Prop :=
  PRESD ∧ DNM9.COXD ∧ DNM9.EBASIS

end COXPD

namespace COXPDAux

open COXPD DNM9 DNM1 DNM4A

/-! ### 1. The Coxeter matrix of type `D_n` -/

theorem dM_symm (n : ℕ) (i j : Fin n) : dM n i j = dM n j i := by
  simp only [dM, Fin.ext_iff]
  split_ifs <;> omega

def matD (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of (dM n)
  isSymm := Matrix.IsSymm.ext fun i j => dM_symm n j i
  diagonal i := by simp [dM]
  off_diagonal i j h := by
    simp only [Matrix.of_apply, dM, if_neg h]
    split_ifs <;> decide

theorem matrixD (n : ℕ) : ∃ M : CoxeterMatrix (Fin n), IsTypeD n M :=
  ⟨matD n, fun _ _ => rfl⟩

/-! ### 2. Signed permutations as permutations of the points `± e_i` -/

abbrev Pt (n : ℕ) := Fin n × Bool

def axis {n : ℕ} (q : Equiv.Perm (Fin n)) : Equiv.Perm (Pt n) :=
  q.prodCongr (Equiv.refl Bool)

def mask {n : ℕ} (s : Fin n → Bool) : Equiv.Perm (Pt n) where
  toFun p := (p.1, p.2 ^^ s p.1)
  invFun p := (p.1, p.2 ^^ s p.1)
  left_inv := by rintro ⟨j, b⟩; cases b <;> cases h : s j <;> simp [h]
  right_inv := by rintro ⟨j, b⟩; cases b <;> cases h : s j <;> simp [h]

@[simp] theorem mask_apply {n : ℕ} (s : Fin n → Bool) (j : Fin n) (b : Bool) :
    mask s (j, b) = (j, b ^^ s j) := rfl

@[simp] theorem axis_apply {n : ℕ} (q : Equiv.Perm (Fin n)) (j : Fin n) (b : Bool) :
    axis q (j, b) = (q j, b) := rfl

def encode {n : ℕ} (u : SPerm n) : Equiv.Perm (Pt n) := mask u.2 * axis u.1

@[simp] theorem encode_apply {n : ℕ} (u : SPerm n) (j : Fin n) (b : Bool) :
    encode u (j, b) = (u.1 j, b ^^ u.2 (u.1 j)) := rfl

theorem encode_inj {n : ℕ} : Function.Injective (@encode n) := by
  intro u v h
  have hp (j : Fin n) := DFunLike.congr_fun (f := encode u) (g := encode v) h (j, false)
  have he : u.1 = v.1 := Equiv.ext (fun j => congrArg Prod.fst (hp j))
  apply Prod.ext he
  funext j
  simpa [he] using congrArg Prod.snd (hp (v.1.symm j))

@[simp] theorem neg_apply {n : ℕ} (j : Fin n) (b : Bool) :
    COXPD.neg n (j, b) = (j, !b) := by cases b <;> simp [COXPD.neg]

def CommNeg {n : ℕ} (g : Equiv.Perm (Pt n)) : Prop :=
  ∀ p, g (COXPD.neg n p) = COXPD.neg n (g p)

theorem comm_symm {n : ℕ} {g : Equiv.Perm (Pt n)} (hg : CommNeg g) : CommNeg g.symm := by
  intro p
  apply g.injective
  simp [hg (g.symm p)]

theorem action_at {n : ℕ} {g : Equiv.Perm (Pt n)} (hg : CommNeg g) (j : Fin n) (b : Bool) :
    g (j, b) = ((g (j, false)).1, b ^^ (g (j, false)).2) := by
  cases b
  · simp
  · have h := hg (j, false)
    rw [neg_apply, Bool.not_false] at h
    rw [h]
    generalize g (j, false) = p
    cases p
    simp

def coord {n : ℕ} (g : Equiv.Perm (Pt n)) (hg : CommNeg g) : Equiv.Perm (Fin n) where
  toFun j := (g (j, false)).1
  invFun j := (g.symm (j, false)).1
  left_inv j := by
    have h := action_at (comm_symm hg) (g (j, false)).1 (g (j, false)).2
    simpa using (congrArg Prod.fst h).symm
  right_inv j := by
    have h := action_at hg (g.symm (j, false)).1 (g.symm (j, false)).2
    simpa using (congrArg Prod.fst h).symm

def decode {n : ℕ} (g : Equiv.Perm (Pt n)) (hg : CommNeg g) : SPerm n :=
  (coord g hg, fun j => (g ((coord g hg).symm j, false)).2)

theorem encode_decode {n : ℕ} (g : Equiv.Perm (Pt n)) (hg : CommNeg g) :
    encode (decode g hg) = g := by
  apply Equiv.ext
  rintro ⟨j, b⟩
  rw [encode_apply, action_at hg j b]
  simp [decode]
  rfl

theorem encode_comm {n : ℕ} (u : SPerm n) : CommNeg (encode u) := by
  rintro ⟨j, b⟩
  simp only [neg_apply, encode_apply]
  cases b <;> cases u.2 (u.1 j) <;> rfl

theorem encode_even {n : ℕ} (u : SPerm n) : IsEvenSigned n (encode u) ↔ IsEven u := by
  have hc : (Finset.univ.filter fun i : Fin n => (encode u (i, false)).2 = true).card =
      (Finset.univ.filter fun j : Fin n => u.2 j = true).card := by
    apply Finset.card_bij (fun i _ => u.1 i)
    · simp
    · intros
      exact u.1.injective ‹_›
    · intro j hj
      refine ⟨u.1.symm j, ?_, by simp⟩
      simpa using hj
  simp only [IsEvenSigned, IsEven, hc]
  exact ⟨fun h => h.2, fun h => ⟨encode_comm u, h⟩⟩

/-- The composite pair: `compPair u v` acts as `u` after `v`. -/
def compPair {n : ℕ} (u v : SPerm n) : SPerm n :=
  (v.1.trans u.1, fun j => v.2 (u.1.symm j) ^^ u.2 j)

theorem encode_comp {n : ℕ} (u v : SPerm n) :
    encode (compPair u v) = encode u * encode v := by
  apply Equiv.ext
  rintro ⟨j, b⟩
  simp [Equiv.Perm.mul_apply, compPair, Bool.xor_assoc]

theorem act_comp {n : ℕ} (u v : SPerm n) (x : Vec n) :
    spAct (compPair u v) x = spAct u (spAct v x) := by
  funext j
  simp only [spAct, compPair, Equiv.symm_trans_apply]
  rcases Bool.eq_false_or_eq_true (v.2 (u.1.symm j)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (u.2 j) with h2 | h2 <;> simp [h1, h2]

theorem real_comp {n : ℕ} (u v : SPerm n) (x : Fin n → ℝ) :
    spActR (compPair u v) x = spActR u (spActR v x) := by
  funext j
  simp only [spActR, compPair, Equiv.symm_trans_apply]
  rcases Bool.eq_false_or_eq_true (v.2 (u.1.symm j)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (u.2 j) with h2 | h2 <;> simp [h1, h2]

def idPair (n : ℕ) : SPerm n := (Equiv.refl (Fin n), fun _ => false)

theorem encode_id (n : ℕ) : encode (idPair n) = 1 := by
  apply Equiv.ext
  rintro ⟨j, b⟩
  simp [idPair]

theorem spAct_id {n : ℕ} (x : Vec n) : spAct (idPair n) x = x := by
  funext j
  simp [spAct, idPair]

theorem spActR_id {n : ℕ} (x : Fin n → ℝ) : spActR (idPair n) x = x := by
  funext j
  simp [spActR, idPair]

/-- A signed permutation is determined by its action on `ℤ^n`. -/
theorem spAct_faithful {n : ℕ} {u v : SPerm n} (h : ∀ x : Vec n, spAct u x = spAct v x) : u = v := by
  have hs : ∀ j, u.2 j = v.2 j := by
    intro j
    have h1 := congrFun (h (fun _ => 1)) j
    rcases Bool.eq_false_or_eq_true (u.2 j) with hu | hu <;>
      rcases Bool.eq_false_or_eq_true (v.2 j) with hv | hv <;>
      simp [spAct, hu, hv] at h1 ⊢ <;> omega
  have hp : ∀ k, u.1 k = v.1 k := by
    intro k
    by_contra hne
    have hne' : v.1.symm (u.1 k) ≠ k := by
      intro he
      apply hne
      have h2 := congrArg v.1 he
      rw [Equiv.apply_symm_apply] at h2
      exact h2
    have h1 := congrFun (h (fun i => if i = k then 1 else 0)) (u.1 k)
    simp [spAct, hne, hne'] at h1 <;> split_ifs at h1 <;> omega
  exact Prod.ext (Equiv.ext hp) (funext hs)

/-- Powers of a pair under `compPair`. -/
def cpow {n : ℕ} (c : SPerm n) : ℕ → SPerm n
  | 0 => idPair n
  | m + 1 => compPair c (cpow c m)

theorem encode_cpow {n : ℕ} (c : SPerm n) (m : ℕ) : encode (cpow c m) = encode c ^ m := by
  induction m with
  | zero => rw [pow_zero]; exact encode_id n
  | succ m ih => rw [cpow, encode_comp, ih, pow_succ']

theorem spAct_cpow {n : ℕ} (c : SPerm n) (m : ℕ) (x : Vec n) :
    spAct (cpow c m) x = (spAct c)^[m] x := by
  induction m generalizing x with
  | zero => exact spAct_id x
  | succ m ih =>
    rw [cpow, act_comp, ih]
    exact (Function.iterate_succ_apply' _ m x).symm

/-- A relation `(a b)^m = 1` among encoded pairs follows from the relation of their actions on `ℤ^n`. -/
theorem rel_of_act {n : ℕ} (a b : SPerm n) (m : ℕ)
    (h : ∀ x : Vec n, (fun y => spAct a (spAct b y))^[m] x = x) :
    (encode a * encode b) ^ m = 1 := by
  rw [← encode_comp, ← encode_cpow, ← encode_id n]
  congr 1
  apply spAct_faithful
  intro x
  rw [spAct_cpow, spAct_id]
  have hf : spAct (compPair a b) = fun y => spAct a (spAct b y) := funext (act_comp a b)
  rw [hf]
  exact h x

/-! ### 3. Reflections of `ℤ^n` -/

theorem refl_apply {n : ℕ} (a x : Vec n) (j : Fin n) : refl a x j = x j - dot a x * a j := rfl

theorem dot_refl {n : ℕ} (c a x : Vec n) : dot c (refl a x) = dot c x - dot a x * dot c a := by
  calc dot c (refl a x) = ∑ j, (c j * x j - dot a x * (c j * a j)) := by
        show ∑ j, c j * refl a x j = _
        apply Finset.sum_congr rfl
        intro j _
        rw [refl_apply]
        ring
    _ = dot c x - dot a x * dot c a := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl

theorem dot_comm' {n : ℕ} (a b : Vec n) : dot a b = dot b a := by
  unfold dot
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem refl_refl {n : ℕ} (a x : Vec n) (ha : dot a a = 2) : refl a (refl a x) = x := by
  funext j
  simp only [refl_apply, dot_refl, ha]
  ring

theorem refl_comm {n : ℕ} (a b x : Vec n) (ha : dot a a = 2) (hb : dot b b = 2) (hab : dot a b = 0) :
    refl a (refl b (refl a (refl b x))) = x := by
  have hba : dot b a = 0 := by rw [dot_comm']; exact hab
  funext j
  simp only [refl_apply, dot_refl, ha, hb, hab, hba]
  ring

theorem refl_braid {n : ℕ} (a b x : Vec n) (ha : dot a a = 2) (hb : dot b b = 2) (hab : dot a b = -1) :
    refl a (refl b (refl a (refl b (refl a (refl b x))))) = x := by
  have hba : dot b a = -1 := by rw [dot_comm']; exact hab
  funext j
  simp only [refl_apply, dot_refl, ha, hb, hab, hba]
  ring

/-! ### 4. The generators as pairs -/

def leftEnd {n : ℕ} (i : Fin n) : Fin n :=
  if i.val + 2 ≤ n then i else ⟨i.val - 1, by have := i.isLt; omega⟩

def rightEnd {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 2 ≤ n then ⟨i.val + 1, by omega⟩ else i

def twist {n : ℕ} (i : Fin n) : Bool := decide (¬ i.val + 2 ≤ n)

def coeff {n : ℕ} (i : Fin n) : ℤ := if twist i then 1 else -1

theorem leftEnd_val {n : ℕ} (i : Fin n) :
    (leftEnd i).val = if i.val + 2 ≤ n then i.val else i.val - 1 := by
  unfold leftEnd
  split_ifs <;> simp

theorem rightEnd_val {n : ℕ} (i : Fin n) :
    (rightEnd i).val = if i.val + 2 ≤ n then i.val + 1 else i.val := by
  unfold rightEnd
  split_ifs <;> simp

theorem coeff_eq {n : ℕ} (i : Fin n) : coeff i = if i.val + 2 ≤ n then -1 else 1 := by
  unfold coeff twist
  by_cases h : i.val + 2 ≤ n <;> simp [h]

theorem ends_ne {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : leftEnd i ≠ rightEnd i := by
  intro h
  have he := congrArg Fin.val h
  rw [leftEnd_val, rightEnd_val] at he
  have := i.isLt
  split_ifs at he <;> omega

def gs {n : ℕ} (i : Fin n) : SPerm n :=
  (Equiv.swap (leftEnd i) (rightEnd i),
   fun j => if j = leftEnd i ∨ j = rightEnd i then twist i else false)

theorem gen_encode {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : encode (gs i) = genD n i := by
  have hi := i.isLt
  apply Equiv.ext
  rintro ⟨j, b⟩
  rw [encode_apply]
  unfold genD
  by_cases h : i.val + 2 ≤ n
  · have hl : leftEnd i = i := by simp [leftEnd, h]
    have hr : rightEnd i = ⟨i.val + 1, by omega⟩ := by simp [rightEnd, h]
    have ht : twist i = false := by simp [twist, h]
    rw [dif_pos h]
    simp only [gs, hl, hr, ht, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
    simp
  · have hl : leftEnd i = ⟨i.val - 1, by omega⟩ := by simp [leftEnd, h]
    have hr : rightEnd i = i := by simp [rightEnd, h]
    have ht : twist i = true := by simp [twist, h]
    have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ i := by
      intro he
      have h2 := congrArg Fin.val he
      simp only [Fin.val_mk] at h2
      omega
    rw [dif_neg h]
    simp only [gs, hl, hr, ht]
    rcases b with _ | _ <;> by_cases h₁ : j = (⟨i.val - 1, by omega⟩ : Fin n) <;>
      by_cases h₂ : j = i <;>
      simp_all [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Prod.ext_iff, Ne.symm hne]

theorem alpha_entry {n : ℕ} (i j : Fin n) :
    alpha n i.val j = (if j = leftEnd i then 1 else 0) + (if j = rightEnd i then coeff i else 0) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val + 2 ≤ n
  · have e1 : leftEnd i = i := by simp [leftEnd, h]
    have e2 : rightEnd i = ⟨i.val + 1, by omega⟩ := by simp [rightEnd, h]
    have e3 : coeff i = -1 := by simp [coeff, twist, h]
    rw [e1, e2, e3]
    simp only [alpha, ev, if_pos h, Pi.sub_apply, Fin.ext_iff, Fin.val_mk]
    split_ifs <;> omega
  · have e1 : leftEnd i = ⟨i.val - 1, by omega⟩ := by simp [leftEnd, h]
    have e2 : rightEnd i = i := by simp [rightEnd, h]
    have e3 : coeff i = 1 := by simp [coeff, twist, h]
    rw [e1, e2, e3]
    simp only [alpha, ev, if_neg h, Pi.add_apply, Fin.ext_iff, Fin.val_mk]
    split_ifs <;> omega

theorem dot_alpha {n : ℕ} (i : Fin n) (v : Vec n) :
    dot (alpha n i.val) v = v (leftEnd i) + coeff i * v (rightEnd i) := by
  simp [dot, alpha_entry, add_mul, ite_mul, Finset.sum_add_distrib]

theorem refl_gs {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (v : Vec n) :
    spAct (gs i) v = refl (alpha n i.val) v := by
  funext j
  have h := ends_ne hn i
  rw [refl_apply, dot_alpha, alpha_entry]
  simp only [spAct, gs, Equiv.symm_swap]
  by_cases h₁ : j = leftEnd i
  · subst h₁
    rw [Equiv.swap_apply_left]
    rcases Bool.eq_false_or_eq_true (twist i) with ht | ht <;> simp [ht, h, coeff] <;> ring
  · by_cases h₂ : j = rightEnd i
    · subst h₂
      rw [Equiv.swap_apply_right]
      rcases Bool.eq_false_or_eq_true (twist i) with ht | ht <;> simp [ht, h, h₁, coeff] <;> ring
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      simp [h₁, h₂]

theorem refl_gsR {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (v : Fin n → ℝ) (j : Fin n) :
    spActR (gs i) v j = v j - (v (leftEnd i) + (coeff i : ℝ) * v (rightEnd i)) *
      (alpha n i.val j : ℝ) := by
  have h := ends_ne hn i
  rw [alpha_entry]
  simp only [spActR, gs, Equiv.symm_swap]
  by_cases h₁ : j = leftEnd i
  · subst h₁
    rw [Equiv.swap_apply_left]
    rcases Bool.eq_false_or_eq_true (twist i) with ht | ht <;> simp [ht, h, coeff] <;> ring
  · by_cases h₂ : j = rightEnd i
    · subst h₂
      rw [Equiv.swap_apply_right]
      rcases Bool.eq_false_or_eq_true (twist i) with ht | ht <;> simp [ht, h, h₁, coeff] <;> ring
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      simp [h₁, h₂]

/-- The Gram matrix of the simple roots `alpha n i` of `D_n` (in values). -/
theorem gramD {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    dot (alpha n i.val) (alpha n j.val) =
      if i.val = j.val then 2 else
      if (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨ (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨
         (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n) then -1 else 0 := by
  rw [dot_alpha]
  simp only [alpha_entry, Fin.ext_iff, leftEnd_val, rightEnd_val, coeff_eq]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h1 : i.val + 2 ≤ n <;> by_cases h2 : j.val + 2 ≤ n <;>
    simp only [h1, h2, ↓reduceIte, and_true, true_and, and_false, false_and, or_false, false_or] <;>
    split_ifs <;> omega

theorem gramD' {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    dot (alpha n i.val) (alpha n j.val) = if i = j then 2 else if dM n i j = 3 then -1 else 0 := by
  rw [gramD hn]
  by_cases h : i = j
  · subst h
    simp
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    rw [if_neg hv, if_neg h]
    unfold dM
    rw [if_neg h]
    split_ifs <;> simp_all

/-! ### 5. The relations: `genD` lifts to every Coxeter system of type `D_n` -/

theorem liftableD {n : ℕ} (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (hM : IsTypeD n M) :
    M.IsLiftable (genD n) := by
  intro i j
  rw [hM i j, ← gen_encode hn i, ← gen_encode hn j]
  apply rel_of_act
  intro x
  simp only [refl_gs hn]
  have haa : dot (alpha n i.val) (alpha n i.val) = 2 := by rw [gramD hn]; simp
  have hbb : dot (alpha n j.val) (alpha n j.val) = 2 := by rw [gramD hn]; simp
  by_cases h : i = j
  · subst h
    simp only [dM, eq_self_iff_true, ite_true, Function.iterate_one]
    exact refl_refl _ _ haa
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    by_cases hc : (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨ (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨
         (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)
    · have hd : dM n i j = 3 := by unfold dM; rw [if_neg h, if_pos hc]
      have hab : dot (alpha n i.val) (alpha n j.val) = -1 := by rw [gramD hn, if_neg hv, if_pos hc]
      rw [hd]
      exact refl_braid _ _ _ haa hbb hab
    · have hd : dM n i j = 2 := by unfold dM; rw [if_neg h, if_neg hc]
      have hab : dot (alpha n i.val) (alpha n j.val) = 0 := by rw [gramD hn, if_neg hv, if_neg hc]
      rw [hd]
      exact refl_comm _ _ _ haa hbb hab

/-! ### 6. Parity of the sign changes; the image is the even signed permutations -/

def tally {n : ℕ} (s : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => s i = true).card

theorem tally_comp {n : ℕ} (s : Fin n → Bool) (q : Equiv.Perm (Fin n)) :
    tally (s ∘ q) = tally s := by
  unfold tally
  apply Finset.card_bij (fun i _ => q i)
  · simp
  · intro a ha b hb h
    exact q.injective h
  · intro b hb
    refine ⟨q.symm b, ?_, by simp⟩
    simpa using hb

theorem tally_xor {n : ℕ} (s t : Fin n → Bool) :
    tally (fun i => s i ^^ t i) + 2 * tally (fun i => s i && t i) = tally s + tally t := by
  classical
  simp only [tally, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases s j <;> cases t j <;> decide

theorem even_mul {n : ℕ} {g h : Equiv.Perm (Pt n)} (hg : IsEvenSigned n g) (hh : IsEvenSigned n h) :
    IsEvenSigned n (g * h) := by
  let u := decode g hg.1
  let v := decode h hh.1
  have hu : encode u = g := encode_decode _ _
  have hv : encode v = h := encode_decode _ _
  have pu := (encode_even u).mp (by rwa [hu])
  have pv := (encode_even v).mp (by rwa [hv])
  rw [← hu, ← hv, ← encode_comp, encode_even]
  change tally (fun j => v.2 (u.1.symm j) ^^ u.2 j) % 2 = 0
  change tally u.2 % 2 = 0 at pu
  change tally v.2 % 2 = 0 at pv
  have ht := tally_xor (v.2 ∘ u.1.symm) u.2
  rw [tally_comp] at ht
  change tally (fun j => v.2 (u.1.symm j) ^^ u.2 j) + _ = _ at ht
  omega

theorem one_even (n : ℕ) : IsEvenSigned n 1 := by
  rw [← encode_id n, encode_even]
  simp [IsEven, idPair]

def pairSign {n : ℕ} (a b : Fin n) : Fin n → Bool := fun j => decide (j = a ∨ j = b)

theorem tally_pair {n : ℕ} {a b : Fin n} (h : a ≠ b) : tally (pairSign a b) = 2 := by
  have he : (Finset.univ.filter fun j => pairSign a b j = true) = {a, b} := by
    ext j
    simp [pairSign]
  simp [tally, he, h]

theorem gs_even {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : IsEvenSigned n (genD n i) := by
  rw [← gen_encode hn i, encode_even]
  show tally (gs i).2 % 2 = 0
  rcases Bool.eq_false_or_eq_true (twist i) with ht | ht
  · have he : (gs i).2 = pairSign (leftEnd i) (rightEnd i) := by
      funext j
      simp [gs, pairSign, ht]
    rw [he, tally_pair (ends_ne hn i)]
  · have he : (gs i).2 = fun _ => false := by
      funext j
      simp [gs, ht]
    rw [he]
    simp [tally]

def axisHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Pt n) where
  toFun := axis
  map_one' := rfl
  map_mul' _ _ := rfl

theorem axis_all {n : ℕ} (hn : 4 ≤ n) (H : Subgroup (Equiv.Perm (Pt n))) (hH : ∀ i, genD n i ∈ H)
    (q : Equiv.Perm (Fin n)) : axis q ∈ H := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs : Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) ≤
      H.toSubmonoid.comap (axisHom (m + 1)) := by
    rw [Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    have hi' := i.isLt
    have hi : (Fin.castSucc i).val + 2 ≤ m + 1 := by simp only [Fin.coe_castSucc]; omega
    have hg := hH i.castSucc
    rw [genD, dif_pos hi] at hg
    exact hg
  have hq : q ∈ (⊤ : Submonoid (Equiv.Perm (Fin (m + 1)))) := Submonoid.mem_top q
  rw [← Equiv.Perm.mclosure_swap_castSucc_succ m] at hq
  exact hs hq

theorem axis_mask {n : ℕ} (q : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    axis q * mask s * (axis q)⁻¹ = mask (s ∘ q.symm) := by
  apply Equiv.ext
  rintro ⟨j, b⟩
  change (q (q.symm j), b ^^ s (q.symm j)) = _
  simp [mask]

theorem mask_mul {n : ℕ} (s t : Fin n → Bool) :
    mask s * mask t = mask (fun j => t j ^^ s j) := by
  apply Equiv.ext
  rintro ⟨j, b⟩
  simp [Equiv.Perm.mul_apply, Bool.xor_assoc]

theorem mask_pair_mem {n : ℕ} (hn : 4 ≤ n) (H : Subgroup (Equiv.Perm (Pt n)))
    (hH : ∀ i, genD n i ∈ H) (a b : Fin n) (hab : a ≠ b) : mask (pairSign a b) ∈ H := by
  let i : Fin n := ⟨n - 1, by omega⟩
  let l := leftEnd i
  let r := rightEnd i
  have hlr : l ≠ r := ends_ne hn i
  have htw : twist i = true := by simp [twist, i]; omega
  have he : encode (gs i) = mask (pairSign l r) * axis (Equiv.swap l r) := by
    unfold encode gs
    congr 2
    funext j
    simp [pairSign, l, r, htw]
  have hmask : mask (pairSign l r) ∈ H := by
    have hx := hH i
    rw [← gen_encode hn, he] at hx
    simpa using H.mul_mem hx (H.inv_mem (axis_all hn H hH (Equiv.swap l r)))
  let q₁ := Equiv.swap l a
  have hla : q₁ l = a := Equiv.swap_apply_left _ _
  have hbr : q₁ r ≠ a := fun h => hlr (q₁.injective (hla.trans h.symm))
  let q := q₁.trans (Equiv.swap (q₁ r) b)
  have hqa : q l = a := by simp [q, hla, Equiv.swap_apply_of_ne_of_ne hbr.symm hab]
  have hqb : q r = b := by simp [q]
  have hconj := H.mul_mem (H.mul_mem (axis_all hn H hH q) hmask) (H.inv_mem (axis_all hn H hH q))
  rw [axis_mask] at hconj
  suffices (pairSign l r ∘ q.symm) = pairSign a b by rwa [this] at hconj
  funext j
  simp [pairSign, Equiv.symm_apply_eq, hqa, hqb]

theorem mask_even_set {n : ℕ} (hn : 4 ≤ n) (H : Subgroup (Equiv.Perm (Pt n)))
    (hH : ∀ i, genD n i ∈ H) (S : Finset (Fin n)) (hS : S.card % 2 = 0) :
    mask (fun j => decide (j ∈ S)) ∈ H := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hem : S = ∅
    · subst hem
      have he : mask (fun j : Fin n => decide (j ∈ (∅ : Finset (Fin n)))) = 1 := by
        apply Equiv.ext
        rintro ⟨j, b⟩
        simp
      rw [he]
      exact H.one_mem
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    have hca := Finset.card_erase_of_mem ha
    have hpos := Finset.card_pos.mpr ⟨a, ha⟩
    have hne : (S.erase a).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne
    have hcb := Finset.card_erase_of_mem hb
    have hba := (Finset.mem_erase.mp hb).1
    have hbs := (Finset.mem_erase.mp hb).2
    have ht := ih ((S.erase a).erase b)
      (ssubset_trans (Finset.erase_ssubset hb) (Finset.erase_ssubset ha)) (by omega)
    have hp := H.mul_mem ht (mask_pair_mem hn H hH a b hba.symm)
    rw [mask_mul] at hp
    convert hp using 2
    funext j
    clear ih ht hp
    by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [pairSign]

theorem even_mem {n : ℕ} (hn : 4 ≤ n) (H : Subgroup (Equiv.Perm (Pt n)))
    (hH : ∀ i, genD n i ∈ H) (g : Equiv.Perm (Pt n)) (hg : IsEvenSigned n g) : g ∈ H := by
  let u := decode g hg.1
  have he : encode u = g := encode_decode _ _
  have hu := (encode_even u).mp (by rwa [he])
  have hs := mask_even_set hn H hH (Finset.univ.filter fun j => u.2 j = true) hu
  have hb : (fun j => decide (j ∈ Finset.univ.filter fun j => u.2 j = true)) = u.2 := by
    funext j
    simp
  rw [hb] at hs
  rw [← he]
  exact H.mul_mem hs (axis_all hn H hH _)

theorem signed_image {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    (cs : CoxeterSystem M W) (f : W →* Equiv.Perm (Pt n)) (hf : ∀ i, f (cs.simple i) = genD n i)
    (w : W) : IsEvenSigned n (f w) := by
  induction w using cs.simple_induction with
  | simple i => rw [hf]; exact gs_even hn i
  | one => rw [map_one]; exact one_even n
  | mul w w' hw hw' => rw [map_mul]; exact even_mul hw hw'

/-! ### 7. Realisations: `IsSP` pairs -/

theorem pair_mul {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W}
    {φ : W → SPerm n} (h : IsSP n cs φ) (u v : W) : φ (u * v) = compPair (φ u) (φ v) :=
  spAct_faithful fun x => (h.2 u v x).trans (act_comp _ _ _).symm

theorem pair_simple {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} {φ : W → SPerm n} (h : IsSP n cs φ) (i : Fin n) :
    φ (cs.simple i) = gs i := spAct_faithful fun v => (h.1 i v).trans (refl_gs hn i v).symm

theorem phi_one {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W}
    {φ : W → SPerm n} (h : IsSP n cs φ) : φ 1 = idPair n := by
  have h1 : encode (φ 1) * 1 = encode (φ 1) * encode (φ 1) := by
    rw [mul_one, ← encode_comp, ← pair_mul h, mul_one]
  exact encode_inj ((mul_left_cancel h1).symm.trans (encode_id n).symm)

theorem realization {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    (cs : CoxeterSystem M W) (f : W →* Equiv.Perm (Pt n)) (hf : ∀ i, f (cs.simple i) = genD n i) :
    ∃ φ : W → SPerm n, IsSP n cs φ ∧ ∀ w, encode (φ w) = f w := by
  let φ w := decode (f w) (signed_image hn cs f hf w).1
  have he w : encode (φ w) = f w := encode_decode _ _
  refine ⟨φ, ⟨?_, ?_⟩, he⟩
  · intro i v
    have hs : φ (cs.simple i) = gs i :=
      encode_inj ((he _).trans ((hf i).trans (gen_encode hn i).symm))
    rw [hs, refl_gs hn]
  · intro u v x
    have hm : φ (u * v) = compPair (φ u) (φ v) := by
      apply encode_inj
      rw [he, map_mul, encode_comp, he, he]
    rw [hm, act_comp]

/-! ### 8. The e-coordinates: injectivity and the simple reflections -/

def dualD {n : ℕ} (k j : Fin n) : ℤ :=
  if k.val + 2 < n then if j.val ≤ k.val then 2 else 0
  else if k.val + 2 = n ∧ j.val + 1 = n then -1 else 1

theorem dualD_spec {n : ℕ} (hn : 4 ≤ n) (i k : Fin n) :
    dot (alpha n i.val) (dualD k) = if i = k then 2 else 0 := by
  rw [dot_alpha]
  have := i.isLt
  have := k.isLt
  unfold leftEnd rightEnd coeff twist dualD
  simp only [Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

theorem recover {n : ℕ} (hn : 4 ≤ n) (k : Fin n) (v : Fin n →₀ ℝ) :
    ∑ j, eR n v j * (dualD k j : ℝ) = 2 * v k := by
  have h (i : Fin n) : ∑ j, (alpha n i.val j : ℝ) * (dualD k j : ℝ) = if i = k then 2 else 0 := by
    have h0 := dualD_spec hn i k
    unfold dot at h0
    by_cases hik : i = k
    · rw [if_pos hik] at h0 ⊢
      exact_mod_cast h0
    · rw [if_neg hik] at h0 ⊢
      exact_mod_cast h0
  calc ∑ j, eR n v j * (dualD k j : ℝ)
      = ∑ j, ∑ i, v i * ((alpha n i.val j : ℝ) * (dualD k j : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [eR, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ∑ i, v i * ∑ j, (alpha n i.val j : ℝ) * (dualD k j : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    _ = 2 * v k := by
        simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring

theorem eR_inj {n : ℕ} (hn : 4 ≤ n) : Function.Injective (eR n) := by
  intro u v h
  ext k
  have H := (recover hn k u).symm
  rw [h, recover hn] at H
  linarith

noncomputable def eLin (n : ℕ) : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := eR n
  map_add' v w := by ext k; simp [eR, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by ext k; simp [eR, mul_assoc, Finset.mul_sum]

noncomputable def spLin {n : ℕ} (u : SPerm n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := spActR u
  map_add' v w := by ext k; simp [spActR, mul_add]
  map_smul' a v := by ext k; simp [spActR, mul_left_comm]

theorem e_single {n : ℕ} (i : Fin n) (a : ℝ) (k : Fin n) :
    eR n (Finsupp.single i a) k = a * (alpha n i.val k : ℝ) := by
  simp [eR, Finsupp.single_apply, ite_mul, eq_comm]

theorem gram_cos {n : ℕ} (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (hM : IsTypeD n M) (i j : Fin n) :
    ((dot (alpha n i.val) (alpha n j.val) : ℤ) : ℝ) = 2 * (- Real.cos (Real.pi / M.M i j)) := by
  rw [gramD' hn, hM]
  by_cases h : i = j
  · simp [dM, h]
  · simp only [dM, if_neg h]
    split <;> norm_num [Real.cos_pi_div_three, Real.cos_pi_div_two]

theorem generator_basis {n : ℕ} (hn : 4 ≤ n) {M : CoxeterMatrix (Fin n)} (hM : IsTypeD n M)
    (i j : Fin n) (c : ℝ) (hc : ((dot (alpha n i.val) (alpha n j.val) : ℤ) : ℝ) = 2 * c) :
    eR n (Finsupp.single j (1 : ℝ) - (2 * c) • Finsupp.single i 1) =
      spActR (gs i) (eR n (Finsupp.single j 1)) := by
  change eLin n (_ - _) = _
  rw [map_sub, map_smul]
  funext k
  change eR n (Finsupp.single j 1) k - 2 * c * eR n (Finsupp.single i 1) k = _
  rw [refl_gsR hn]
  simp only [e_single, one_mul]
  rw [dot_alpha] at hc
  push_cast at hc
  rw [← hc]

theorem intertwine_of_basis {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    (cs : CoxeterSystem M W) (i : Fin n) (h : ∀ j,
      eR n (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (Finsupp.single j 1)) =
        spActR (gs i) (eR n (Finsupp.single j 1))) (v : Fin n →₀ ℝ) :
    eR n (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = spActR (gs i) (eR n v) := by
  have key : (eLin n).comp (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i)) =
      (spLin (gs i)).comp (eLin n) := by
    apply Finsupp.lhom_ext'
    intro j
    apply LinearMap.ext_ring
    exact h j
  exact LinearMap.congr_fun key v

theorem ebasis_of_simple
    (hs : ∀ {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
      (cs : CoxeterSystem M W) (hM : IsTypeD n M) (i j : Fin n),
      eR n (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (Finsupp.single j 1)) =
        spActR (gs i) (eR n (Finsupp.single j 1))) : EBASIS := by
  intro n hn W _ M cs hM φ hφ w
  induction w using cs.simple_induction with
  | simple i =>
    intro v
    rw [pair_simple hn hφ i]
    exact intertwine_of_basis cs i (hs hn cs hM i) v
  | one =>
    intro v
    rw [map_one, Module.End.one_apply, phi_one hφ, spActR_id]
  | mul w w' hw hw' =>
    intro v
    rw [map_mul, Module.End.mul_apply, hw, hw', pair_mul hφ, real_comp]

theorem eBasisD : EBASIS := by
  apply ebasis_of_simple
  intro n hn W inst M cs hM i j
  apply Eq.trans _ (generator_basis hn hM i j _ (gram_cos hn hM i j))
  apply congrArg (eR n)
  simp [F16.CoxeterSystem.geometricRepresentation, CoxeterSystem.lift_apply_simple,
    F16.CoxeterMatrix.geometricReflection, F16.CoxeterMatrix.geometricForm, F16.simpleRoot]

theorem buildD (eb : EBASIS) : PRESD ∧ COXD := by
  have both (n : ℕ) (hn : 4 ≤ n) (W : Type) [Group W] (M : CoxeterMatrix (Fin n))
      (cs : CoxeterSystem M W) (hM : IsTypeD n M) :
      ∃ (f : W →* Equiv.Perm (Pt n)) (φ : W → SPerm n),
        (∀ i, f (cs.simple i) = genD n i) ∧ (∀ w, encode (φ w) = f w) ∧
        IsSP n cs φ ∧ Function.Injective f ∧
        ∀ g, (∃ w, f w = g) ↔ IsEvenSigned n g := by
    let f := cs.lift ⟨genD n, liftableD hn hM⟩
    have hf i : f (cs.simple i) = genD n i := cs.lift_apply_simple _ _
    obtain ⟨φ, hφ, he⟩ := realization hn cs f hf
    refine ⟨f, φ, hf, he, hφ, ?_, ?_⟩
    · intro u v huv
      have hp := encode_inj ((he u).trans (huv.trans (he v).symm))
      apply F16.Glue.geometricRepresentation_injective cs
      apply LinearMap.ext
      intro x
      apply eR_inj hn
      rw [eb n hn W M cs hM φ hφ u x, eb n hn W M cs hM φ hφ v x, hp]
    · intro g
      constructor
      · rintro ⟨w, rfl⟩
        exact signed_image hn cs f hf w
      · exact even_mem hn f.range (fun i => ⟨cs.simple i, hf i⟩) g
  constructor
  · intro n hn
    refine ⟨matrixD n, ?_⟩
    intro W inst M cs hM
    obtain ⟨f, φ, hf, he, hφ, hinj, hr⟩ := both n hn W M cs hM
    exact ⟨f, hf, hinj, hr⟩
  · intro n hn W inst M cs hM
    obtain ⟨f, φ, hf, he, hφ, hinj, hr⟩ := both n hn W M cs hM
    refine ⟨φ, hφ, fun a b h => hinj (by rw [← he, ← he, h]), ?_⟩
    intro u
    rw [← encode_even, ← hr]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, encode_inj ((he w).trans hw)⟩,
      fun ⟨w, hw⟩ => ⟨w, (he w).symm.trans (congrArg encode hw)⟩⟩

end COXPDAux

theorem unitProof_UNITD : COXPD.UNITD := by
  obtain ⟨hp, hc⟩ := COXPDAux.buildD COXPDAux.eBasisD
  exact ⟨hp, hc, COXPDAux.eBasisD⟩
