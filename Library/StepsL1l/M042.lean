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
public import Library.StepsL1l.M035
public import Library.StepsL1l.M041

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM4BAux

open DNM1 DNM2 DNM4A DNM4B DNM1Aux DNM4AAux

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option maxHeartbeats 2000000

abbrev start (n : ℕ) := lower n
def base (n r : ℕ) : ℤ := start n - 1 + r
def canon (n r : ℕ) : ℤ :=
  if base n r < lo n then base n r + m n else base n r
def index (n r : ℕ) : ℕ := if r = n-1 then n-1 else kap (canon n r)
def signAt (n c r : ℕ) : ℤ :=
  if r = n-1 then colorSign c else if base n r < lo n then -1 else 1

private theorem canon_bounds {n r : ℕ} (hn : 4 ≤ n) (hr : r < n-1) :
    lo n ≤ canon n r ∧ canon n r ≤ hi n := by
  dsimp [canon,base,start,lower,hi,lo,m]; split_ifs <;> omega

theorem index_small {n r : ℕ} (hn : 4 ≤ n) (hr : r < n-1) :
    index n r ≤ n-2 := by
  rw [index,if_neg (by omega)]
  exact kap_le (canon_bounds hn hr).1 (canon_bounds hn hr).2 hn

private theorem index_inj {n r t : ℕ} (hn : 4 ≤ n) (hr : r < n) (ht : t < n)
    (eq : index n r = index n t) : r = t := by
  by_cases ha : r = n-1
  · by_cases hb : t = n-1
    · omega
    · have := index_small hn (r := t) (by omega)
      rw [show index n r = n-1 by simp [index,ha]] at eq
      omega
  by_cases hb : t = n-1
  · have := index_small hn (r := r) (by omega)
    rw [show index n t = n-1 by simp [index,hb]] at eq
    omega
  simp [index,ha,hb] at eq
  have h := kap_spec (canon n r)
  have k := kap_spec (canon n t)
  have e : canon n r = canon n t := by unfold K at h k; omega
  dsimp [canon,base,m] at e
  split_ifs at e <;> omega

def idx {n : ℕ} (hn : 4 ≤ n) (r : Fin n) : Fin n :=
  ⟨index n r,by
    by_cases h : r.val = n-1
    · simp [index,h]; omega
    · have := index_small hn (r := r.val) (by omega); omega⟩

private theorem finite_bij {α : Type*} [Fintype α] {g : α → α} (h : Function.Injective g) :
    Function.Bijective g := Finite.injective_iff_bijective.mp h

noncomputable def idxPerm {n : ℕ} (hn : 4 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (idx hn) (finite_bij
    (fun a b h => Fin.ext (index_inj hn a.isLt b.isLt (congrArg Fin.val h))))

private theorem base_vec {n r : ℕ} (hn : 4 ≤ n) (hr : r < n-1) (c : ℕ) :
    uvec n (base n r) = one n (index n r) (signAt n c r) := by
  have hu := u_base hn (canon_bounds hn hr).1 (canon_bounds hn hr).2
  have ne : r ≠ n-1 := by omega
  by_cases h : base n r < lo n
  · simp only [canon,if_pos h] at hu
    rw [u_anti hn] at hu
    simpa [index,signAt,ne,canon,h,← one_pos,one_neg] using (congrArg Neg.neg hu)
  · simpa [index,signAt,ne,canon,h,one_pos] using hu

def delta (n v : ℕ) : ℕ := (((v : ℤ)-start n) % (n : ℤ)).toNat

theorem drep {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) :
    wrep n (.D v c) = start n + delta n v := by
  change start n + _ = start n + _
  congr 1
  exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (n:ℤ) ≠ 0))).symm

theorem delta_lt {n : ℕ} (hn : 4 ≤ n) (v : ℕ) : delta n v < n := by
  have h := Int.emod_lt_of_pos ((v:ℤ)-start n) (by omega : 0 < (n:ℤ))
  dsimp [delta]; omega

private theorem diameter_term {n v c k : ℕ} (hn : 4 ≤ n) (hk : k < n-1) :
    ∃ r < n-1, (r = delta n v+k ∨ r+(n-1) = delta n v+k) ∧
      uvec n (pos n (.D v c) k) =
        one n (index n r) (if r < delta n v then -signAt n c r else signAt n c r) := by
  have hd := delta_lt hn v
  dsimp [pos]; rw [drep hn]
  by_cases h : delta n v+k < n-1
  · refine ⟨_,h,Or.inl rfl,?_⟩
    rw [if_neg (by omega)]
    convert base_vec hn h c using 2 <;> simp [base] <;> ring
  · let r := delta n v+k-(n-1)
    have hr : r < n-1 := by dsimp [r]; omega
    have eq : r+(n-1) = delta n v+k := by dsimp [r]; omega
    refine ⟨r,hr,Or.inr eq,?_⟩
    rw [if_pos (by omega),show start n + (delta n v : ℤ) - 1 + k = base n r + m n by
      dsimp [base,m]; omega, u_anti hn, base_vec hn hr c, one_neg]

private theorem diameter_sum {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) (r : Fin n) :
    usum n (.D v c) (idx hn r) =
      if r.val = n-1 then 0 else if r.val < delta n v then -signAt n c r else signAt n c r := by
  change (∑ k ∈ Finset.range (n-1), uvec n (pos n (.D v c) k)) (idx hn r) = _
  rw [Finset.sum_apply]
  have hd := delta_lt hn v
  have term (k : ℕ) (hk : k ∈ Finset.range (n-1)) := diameter_term (v := v) (c := c) hn (Finset.mem_range.mp hk)
  by_cases last : r.val = n-1
  · rw [if_pos last]; apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨t,ht,_,eq⟩ := term k hk
    have hne : index n r ≠ index n t := fun e => by have := index_inj hn r.isLt (by omega) e; omega
    simp [eq,one,idx,hne]
  · rw [if_neg last]
    let j := if r.val < delta n v then r.val+(n-1)-delta n v else r.val-delta n v
    have hj : j < n-1 := by dsimp [j]; split <;> omega
    rw [Finset.sum_eq_single j]
    · obtain ⟨t,ht,alt,eq⟩ := term j (Finset.mem_range.mpr hj)
      have e : t = r.val := by dsimp [j] at alt; split at alt <;> omega
      simp [eq,e,one,idx]
    · intro k hk hne
      obtain ⟨t,ht,alt,eq⟩ := term k hk
      have hk' := Finset.mem_range.mp hk
      have hne' : index n r ≠ index n t := by
        intro he
        have := index_inj hn r.isLt (by omega) he
        dsimp [j] at hne; split at hne <;> omega
      simp [eq,one,idx,hne']
    · simp [hj]

theorem diameter_coord {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) (r : Fin n) :
    xtwo n (.D v c) (idx hn r) = (if r.val < delta n v then -1 else 1) * signAt n c r := by
  change usum n (.D v c) (idx hn r) + _ = _
  rw [diameter_sum hn]
  by_cases h : r.val = n-1
  · have hd := delta_lt hn v
    have no : ¬n-1 < delta n v := by omega
    by_cases hc : c=0 <;> simp [h,no,hc,idx,index,ev,signAt,colorSign]
  · have hi := index_small hn (r := r.val) (by omega)
    have ne : index n r ≠ n-1 := by omega
    by_cases hc : c=0 <;> by_cases hr : r.val < delta n v <;> simp [h,idx,ne,ev,hc,hr]

theorem diameter_full {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) (i : Fin n) :
    xtwo n (.D v c) i = 1 ∨ xtwo n (.D v c) i = -1 := by
  obtain ⟨r,rfl⟩ := (idxPerm hn).surjective i
  change xtwo n (.D v c) (idx hn r) = 1 ∨ xtwo n (.D v c) (idx hn r) = -1
  rw [diameter_coord hn]
  dsimp [signAt,colorSign]; split_ifs <;> decide

theorem far_mod {n : ℕ} (hn : 4 ≤ n) (E : PE) (s : Bool) (z : ℤ)
    (hlen : plen n E ≤ n) :
    edge n z ∈ far n E s ↔ (z-sideStart n E s) % (2*(n:ℤ)) < plen n E := by
  let a := sideStart n E s
  change edge n z ∈ arc n a (plen n E) ↔ (z-a) % _ < _
  have nz : 2*(n:ℤ) ≠ 0 := by omega
  constructor
  · rintro h
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp h
    have hk' := Finset.mem_range.mp hk
    have hz := Int.emod_nonneg z nz
    have ha := Int.emod_nonneg (a+k) nz
    unfold edge at eq
    have eq' : z ≡ a+k [ZMOD 2*(n:ℤ)] := by unfold Int.ModEq; omega
    have e := eq'.sub_right a
    change (z-a)%_ = (a+(k:ℤ)-a)%_ at e
    rw [e,show a+(k:ℤ)-a = k by ring,Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · intro h
    let d := (z-a) % (2*(n:ℤ))
    have hd : 0 ≤ d := Int.emod_nonneg _ nz
    refine Finset.mem_image.mpr ⟨d.toNat,Finset.mem_range.mpr (by dsimp [d] at *; omega),?_⟩
    apply congrArg Int.toNat
    change (a+(d.toNat:ℤ))%_ = z%_
    rw [Int.toNat_of_nonneg hd,show a+d = d+a by ring]
    dsimp [d]
    rw [Int.emod_add_emod,sub_add_cancel]

private theorem red_half {n : ℕ} (hn : 4 ≤ n) {z : ℤ} (hz : -(2*(n:ℤ)) < z ∧ z < 2*n) :
    z % (2*(n:ℤ)) < n ↔ (0 ≤ z ∧ z < n) ∨ z < -(n:ℤ) := by
  by_cases h : 0 ≤ z
  · rw [Int.emod_eq_of_lt h hz.2]; omega
  · have e : z % (2*(n:ℤ)) = z+2*n := by
      calc
        _ = (z+2*n)%(2*(n:ℤ)) := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    rw [e]; omega

def ed {n : ℕ} (hn : 4 ≤ n) (l : Letter n) : Fin (2*n) :=
  ⟨edge n (start n + l.1.val + if l.2 then (n:ℤ) else 0),by
    unfold edge
    have := Int.emod_lt_of_pos (start n + l.1.val + if l.2 then (n:ℤ) else 0) (by omega : 0 < 2*(n:ℤ))
    omega⟩

private theorem ed_inj {n : ℕ} (hn : 4 ≤ n) : Function.Injective (ed hn) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  have e := congrArg Fin.val eq
  change edge n (start n+i.val+_) = edge n (start n+j.val+_) at e
  cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true] at e <;>
    have h := small_edge hn (by omega) (by omega) e <;> simp_all [Fin.ext_iff] <;> omega

private noncomputable def edgeEquiv {n : ℕ} (hn : 4 ≤ n) : Letter n ≃ Fin (2*n) :=
  Equiv.ofBijective (ed hn) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ed_inj hn,by simp [Fintype.card_prod,Nat.mul_comm]⟩)

private theorem ed_side {n : ℕ} (hn : 4 ≤ n) (r : Fin n) (b s : Bool) (v c : ℕ) :
    (ed hn (r,b)).val ∈ far n (.D v c) s ↔
      (if r.val < delta n v then b ≠ s else b = s) := by
  have hd := delta_lt hn v
  let z := (start n+r.val+(if b then (n:ℤ) else 0))-(start n+delta n v+(if s then (n:ℤ) else 0))
  have hz : -(2*(n:ℤ)) < z ∧ z < 2*n := by cases b <;> cases s <;> dsimp [z] <;> omega
  change edge n (start n+r.val+(if b then (n:ℤ) else 0)) ∈ _ ↔ _
  rw [far_mod hn (.D v c) s _ (le_refl n)]
  simp only [sideStart,drep hn,plen]
  rw [red_half hn hz]
  dsimp [z]
  cases b <;> cases s <;> split_ifs <;> simp_all <;> omega

def pol {n : ℕ} (hn : 4 ≤ n) (c : ℕ) (l : Letter n) : Letter n :=
  (idx hn l.1, if signAt n c l.1 = 1 then l.2 else !l.2)

private theorem pol_inj {n : ℕ} (hn : 4 ≤ n) (c : ℕ) : Function.Injective (pol hn c) := by
  rintro ⟨i,b⟩ ⟨j,d⟩ eq
  have e : i=j := (idxPerm hn).injective (congrArg Prod.fst eq)
  subst j
  have ee := congrArg Prod.snd eq
  by_cases h : signAt n c i = 1 <;> simpa [pol,h] using ee

private noncomputable def polPerm {n : ℕ} (hn : 4 ≤ n) (c : ℕ) : Equiv.Perm (Letter n) :=
  Equiv.ofBijective (pol hn c) (finite_bij (pol_inj hn c))

private theorem pol_side {n : ℕ} (hn : 4 ≤ n) (l : Letter n) (s : Bool) (v c : ℕ) :
    (ed hn l).val ∈ far n (.D v c) s ↔
    labD (xtwo n (.D v c)) s (pol hn c l).1 = sgn (pol hn c l).2 := by
  obtain ⟨r,b⟩ := l
  rw [ed_side hn]
  simp only [pol,labD,diameter_coord hn]
  have hs : signAt n c r = 1 ∨ signAt n c r = -1 := by dsimp [signAt,colorSign]; split_ifs <;> decide
  rcases hs with hs|hs <;> rw [hs] <;> cases s <;> cases b <;>
    by_cases hr : r.val < delta n v <;> simp [hr,sgn]

theorem side_partition {n : ℕ} (hn : 4 ≤ n) (j : Fin (2*n)) (v c : ℕ) :
    ∀ s : Bool, (j.val ∈ far n (.D v c) (!s) ↔ j.val ∉ far n (.D v c) s) := by
  obtain ⟨⟨r,b⟩,rfl⟩ := (edgeEquiv hn).surjective j
  intro s
  change (ed hn (r,b)).val ∈ _ ↔ (ed hn (r,b)).val ∉ _
  rw [ed_side hn,ed_side hn]
  cases b <;> cases s <;> split_ifs <;> decide

private theorem frame_S {n : ℕ} (hn : 4 ≤ n) (f : Finset PE) : condS n f (xtwo n) := by
  classical
  rintro ⟨⟨E,hE,hd⟩,same⟩ j hj
  let e := (edgeEquiv hn).symm.trans (polPerm hn (dcol E))
  let j0 : Fin (2*n) := ⟨j,hj⟩
  have mem (z : Fin (2*n)) : z.val ∈ sector n f j ↔ e z ∈ secLab n f (xtwo n) j := by
    obtain ⟨l,rfl⟩ := (edgeEquiv hn).surjective z
    change (ed hn l).val ∈ sector n f j ↔
      polPerm hn (dcol E) ((edgeEquiv hn).symm (edgeEquiv hn l)) ∈ secLab n f (xtwo n) j
    rw [Equiv.symm_apply_apply]
    change (ed hn l).val ∈ sector n f j ↔ pol hn (dcol E) l ∈ secLab n f (xtwo n) j
    simp only [sector,secLab,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_range,(ed hn l).isLt,true_and]
    constructor
    · intro h F hF hD s hs
      cases F with
      | P => contradiction
      | D v c =>
        have ec : dcol E = c := same E hE _ hF hd hD
        rw [ec]; exact (pol_side hn l s v c).mp ((h _ hF hD s).mp hs)
    · intro h F hF hD s
      cases F with
      | P => contradiction
      | D v c =>
        have ec : dcol E = c := same E hE _ hF hd hD
        rw [ec] at h
        have get (t : Bool) (ht : j ∈ far n (.D v c) t) :=
          (pol_side hn l t v c).mpr (h (.D v c) hF hD t ht)
        constructor
        · exact get s
        · intro hs; by_contra hj'
          exact (side_partition hn (ed hn l) v c s).mp
            (get (!s) ((side_partition hn j0 v c s).mpr hj')) hs
  symm
  apply Finset.card_bij (fun k hk => e ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩)
  · intro k hk; exact (mem _).mp hk
  · intro a ha b hb h; exact congrArg Fin.val (e.injective h)
  · intro l hl
    exact ⟨(e.symm l).val,(mem _).mpr (by simpa using hl), e.apply_symm_apply l⟩

theorem d_includes {n v c : ℕ} (hn : 4 ≤ n) {F : PE} (hF : short n F)
    (s t : Bool) (sub : far n F t ⊆ far n (.D v c) s) :
    let a := sideStart n (.D v c) s
    let b := aligned n (.D v c) F s t
    a ≤ b ∧ b+plen n F ≤ a+n := by
  let E := PE.D v c
  let a := sideStart n E s
  let b := aligned n E F s t
  have pa := placement hn E F s t
  change -(2*(n:ℤ)) ≤ (2*b+plen n F)-(2*a+n) ∧ (2*b+plen n F)-(2*a+n) ≤ 2*n at pa
  have eq := far_align n F s t (center n E) (center n F)
  change far n F t = arc n b (plen n F) at eq
  change far n F t ⊆ arc n a n at sub
  rw [eq] at sub
  obtain ⟨hlo,hhi⟩ := hF
  have get (z : ℤ) (hz : b ≤ z) (hz' : z < b+plen n F) : a ≤ z ∧ z < a+n := by
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp (sub (mem_arc hz hz'))
    have := Finset.mem_range.mp hk
    have := small_edge hn (a := a+k) (b := z) (by omega) (by omega) e
    omega
  have := get b (by omega) (by omega)
  have := get (b+plen n F-1) (by omega) (by omega)
  change a ≤ b ∧ b+plen n F ≤ a+n
  omega

theorem frame_sub_diam {n v c : ℕ} (hn : 4 ≤ n) {F : PE} (hf : short n F)
    (hc : isChord F = true) (s t : Bool) (sub : far n F t ⊆ far n (.D v c) s)
    (i : Fin n) (hi : lab (xtwo n F) t i ≠ 0) :
    i.val ≠ n-1 ∧ lab (xtwo n F) t i = labD (xtwo n (.D v c)) s i := by
  let E := PE.D v c
  let d := off n E F s t
  have dd : (s=t ∧ d=0) ∨ (s≠t ∧ center n F ≤ center n E ∧ d=1) ∨
      (s≠t ∧ center n E < center n F ∧ d= -1) := by
    dsimp [d,off,offset]; split_ifs <;> simp_all
  rw [frame_lab hc] at hi ⊢
  obtain ⟨hi',k,hk,ht⟩ := occ_of_sum hn hf i (right_ne_zero_of_mul hi)
  refine ⟨by omega,?_⟩
  have hbox := d_includes hn hf s t sub
  let a := wrep n F+k+d*m n-wrep n E
  have ha : 0 ≤ a ∧ a < (n:ℤ)-1 := by
    apply gap_inside hk (by omega : 2 ≤ n) hf.1 hbox _ (rep_bounds hn E) (rep_bounds hn F)
    rcases dd with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have ep : pos n E a.toNat = pos n F k + d*m n := by
    dsimp [pos]; rw [Int.toNat_of_nonneg ha.1]; dsimp [a]; ring
  have hs : sgn s * uvec n (pos n E a.toNat) i = sgn t * usum n F i := by
    obtain ⟨j,b,hj,hh,eq⟩ := coord hn hf hk
    obtain ⟨ej,eb⟩ := loc_unique hi' hj hn ht hh
    have ee : uvec n (pos n F k) i = usum n F i := by simp [eq,one,ej,eb]
    rw [ep]
    rcases dd with ⟨rfl,hd⟩|⟨hst,_,hd⟩|⟨hst,_,hd⟩
    · simp [hd,ee]
    · simp only [hd,one_mul,u_anti hn,Pi.neg_apply,ee]
      cases s <;> cases t <;> simp_all [sgn]
    · have eu := u_anti hn (pos n F k-m n)
      rw [sub_add_cancel] at eu
      have back := congrArg Neg.neg eu
      rw [neg_neg] at back
      rw [hd,neg_one_mul,← sub_eq_add_neg,← back,Pi.neg_apply,ee]
      cases s <;> cases t <;> simp_all [sgn]
  obtain ⟨r,hr,_,eq⟩ := diameter_term (v := v) (c := c) hn (k := a.toNat) (by omega)
  change uvec n (pos n E a.toNat) = _ at eq
  have ei : i.val = index n r := by
    by_contra no
    have hz : uvec n (pos n E a.toNat) i = 0 := by simp [eq,one,no]
    exact hi (hs.symm.trans (by rw [hz,mul_zero]))
  let R : Fin n := ⟨r,by omega⟩
  have ii : i = idx hn R := Fin.ext ei
  change _ = sgn s * xtwo n (.D v c) i
  rw [← hs,eq]
  congr 1
  simp only [one,if_pos ei]
  rw [ii,diameter_coord hn]
  change _ = (if r < delta n v then (-1:ℤ) else 1) * signAt n c r
  split <;> simp

private theorem frame_C {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} (hf : f ⊆ polyElems n) :
    condC n f (xtwo n) := by
  intro _ j _ F hF hc t sub i hi E hE hd s hj
  cases E with
  | P => contradiction
  | D v c =>
    have inc : far n F t ⊆ far n (.D v c) s := fun _ hz =>
      ((Finset.mem_filter.mp (sub hz)).2 _ hE hd s).mp hj
    exact (frame_sub_diam hn (short_of (hf hF) hc) hc s t inc i hi).2.symm

theorem frame_B {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} (hf : f ⊆ polyElems n) :
    condB n f (xtwo n) := by
  intro v _ _
  let last : Fin n := ⟨n-1,by omega⟩
  refine ⟨false,last,?_,?_,?_⟩
  · have eq : last = idx hn last := Fin.ext (by simp [idx,index,last])
    rw [eq]
    simp [labD,diameter_coord hn,last,signAt,colorSign]
  · intro i hi
    obtain ⟨r,rfl⟩ := (idxPerm hn).surjective i
    have hr : r.val ≠ n-1 := by
      intro e; apply hi; apply Fin.ext
      change index n r = n-1; simp [index,e]
    change labD _ false (idx hn r) = labD _ false (idx hn r)
    simp [labD,diameter_coord hn,signAt,hr]
  · intro F hF hc t s sub i hi
    obtain ⟨ne,eq⟩ := frame_sub_diam hn (short_of (hf hF) hc) hc s t sub i hi
    exact ⟨fun h => ne (congrArg Fin.val h),eq⟩

theorem parity_iff {n : ℕ} (u : SPerm n) (v : Vec n) (hv : ∀ i, v i = 1 ∨ v i = -1) :
    nneg (spAct u v) % 2 = nneg v % 2 ↔ IsEven u := by
  classical
  have h (A : Finset (Fin n)) :
      (A.filter (fun i => spAct u v i < 0)).card % 2 =
        ((A.filter (fun i => v (u.1.symm i) < 0)).card +
         (A.filter (fun i => u.2 i = true)).card) % 2 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      have neg (p : Fin n → Prop) [DecidablePred p] : i ∉ A.filter p := fun hm => hi (Finset.mem_filter.mp hm).1
      rcases hv (u.1.symm i) with e|e <;> cases hb : u.2 i <;>
        simp only [Finset.filter_insert] <;> simp [spAct,hb,e,Finset.card_insert_of_notMem,neg] at * <;> omega
  have eq : (Finset.univ.filter fun i => v (u.1.symm i) < 0) =
      (Finset.univ.filter fun i => v i < 0).map u.1.toEmbedding := by ext i; simp [Finset.mem_map_equiv]
  have hp := h Finset.univ
  rw [eq,Finset.card_map] at hp
  unfold nneg IsEven
  rw [hp]; omega

def cf (f : Finset PE) := f.filter fun E => isChord E = true

abbrev Good (n : ℕ) (f : Finset PE) (v : PE → Vec n) :=
  L1D n f v ∧ L2 n (cf f) v ∧ condS n f v ∧ condC n f v ∧ condB n f v

theorem frame_good {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} (hf : f ⊆ polyElems n) :
    Good n f (xtwo n) := by
  have hsub : cf f ⊆ f := Finset.filter_subset _ _
  have hch (E) (h : E ∈ cf f) := (Finset.mem_filter.mp h).2
  refine ⟨⟨fun E h => frame_shape hn (short_of (hf (hsub h)) (hch E h)) (hch E h),?_⟩,
    frame_L2 hn (hsub.trans hf) hch,frame_S hn f,frame_C hn hf,frame_B hn hf⟩
  intro E _ hd
  cases E with
  | P => contradiction
  | D v c => exact diameter_full hn v c

private def moveLetter {n : ℕ} (u : SPerm n) (l : Letter n) : Letter n :=
  (u.1 l.1,if u.2 (u.1 l.1) then !l.2 else l.2)

private theorem move_bij {n : ℕ} (u : SPerm n) : Function.Bijective (moveLetter u) := by
  apply finite_bij
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  have e : i=j := u.1.injective (congrArg Prod.fst eq)
  subst j
  have hh := congrArg Prod.snd eq
  cases h : u.2 (u.1 i) <;> simpa [moveLetter,h] using hh

theorem transport_good {n : ℕ} {f : Finset PE} {v y : PE → Vec n} (u : SPerm n)
    (hy : ∀ E ∈ f, y E = spAct u (v E)) (hv : Good n f v) : Good n f y := by
  classical
  obtain ⟨⟨v1,vd⟩,v2,vs,vc,vb⟩ := hv
  have act (E) (h : E ∈ f) (i : Fin n) : y E i = sgn (u.2 i) * v E (u.1.symm i) := by rw [hy E h]; rfl
  have D (E) (h : E ∈ f) (s : Bool) (i : Fin n) :
      labD (y E) s i = sgn (u.2 i) * labD (v E) s (u.1.symm i) := by
    simp only [labD,act E h]; ring
  have P (E) (h : E ∈ f) (hc : isChord E = true) (s : Bool) (i : Fin n) :
      lab (y E) s i = sgn (u.2 i) * lab (v E) s (u.1.symm i) := by
    simp only [lab,act E h]
    rcases (v1 E (Finset.mem_filter.mpr ⟨h,hc⟩)).1 (u.1.symm i) with e|e|e <;>
      rw [e] <;> cases s <;> cases u.2 i <;> decide
  obtain ⟨y1,y2⟩ := transport u (fun E (h : E ∈ cf f) => hy E (Finset.mem_filter.mp h).1) v1 v2
  refine ⟨⟨y1,?_⟩,y2,?_,?_,?_⟩
  · intro E hE hD i; rw [act E hE]
    rcases vd E hE hD (u.1.symm i) with h|h <;> rw [h] <;> cases u.2 i <;> decide
  · intro hc j hj
    rw [← vs hc j hj]
    have mem (l : Letter n) : moveLetter u l ∈ secLab n f y j ↔ l ∈ secLab n f v j := by
      obtain ⟨i,b⟩ := l
      simp only [secLab,Finset.mem_filter,Finset.mem_univ,true_and,moveLetter]
      apply forall_congr'; intro E
      apply forall_congr'; intro hE
      apply forall_congr'; intro hd
      apply forall_congr'; intro s
      apply forall_congr'; intro hs
      rw [D E hE,Equiv.symm_apply_apply]
      cases u.2 (u.1 i) <;> cases b <;> simp [sgn] <;> omega
    symm
    apply Finset.card_bij (fun l _ => moveLetter u l)
    · exact fun l hl => (mem l).mpr hl
    · exact fun _ _ _ _ eq => (move_bij u).injective eq
    · intro l hl; obtain ⟨p,rfl⟩ := (move_bij u).surjective l
      exact ⟨p,(mem p).mp hl,rfl⟩
  · intro hc j hj E hE ch s sub i hi F hF hd t ht
    rw [P E hE ch] at hi
    rw [D F hF,P E hE ch,vc hc j hj E hE ch s sub _ (right_ne_zero_of_mul hi) F hF hd t ht]
  · intro w h₀ h₁
    obtain ⟨s,k,diff,agree,inside⟩ := vb w h₀ h₁
    refine ⟨s,u.1 k,?_,?_,?_⟩
    · rw [D _ h₀,D _ h₁,Equiv.symm_apply_apply,diff]; ring
    · intro i hi
      rw [D _ h₀,D _ h₁,agree _ (fun e => hi (u.1.symm_apply_eq.mp e))]
    · intro E hE ch t a sub i hi
      rw [P E hE ch] at hi
      obtain ⟨ne,he⟩ := inside E hE ch t a sub _ (right_ne_zero_of_mul hi)
      exact ⟨fun e => ne (u.1.symm_apply_eq.mpr e), by rw [P E hE ch,D _ h₀,he]⟩

theorem chord_side {n v c w L : ℕ} (hn : 4 ≤ n) (hw : PE.P w L ∈ polyElems n)
    (ok : polyCompat n (.D v c) (.P w L) = true) (t : Bool) :
    ∃ s : Bool, far n (.P w L) t ⊆ far n (.D v c) s := by
  let a := sideStart n (.P w L) t
  let x := wrep n (.D v c)
  let z := (a-x) % (2*(n:ℤ))
  have hz : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have hz' : z < 2*n := Int.emod_lt_of_pos _ (by omega)
  let b := if z < n then z else z-n
  have hb : 0 ≤ b ∧ b < n := by dsimp [b]; split <;> omega
  have hx : x ≡ v [ZMOD (n:ℤ)] := rep_mod n (.D v c)
  have ha : a ≡ w [ZMOD (n:ℤ)] := by
    cases t <;> simpa [a,sideStart,Int.ModEq,ppos] using rep_mod n (.P w L)
  have az : a ≡ x+z [ZMOD 2*(n:ℤ)] := by
    unfold Int.ModEq; dsimp [z]
    rw [Int.add_emod x,Int.emod_emod,← Int.add_emod,show x+(a-x)=a by ring]
  have bn : b ≡ z [ZMOD (n:ℤ)] := by
    dsimp [b]; split <;> simp [Int.ModEq]
  have small : a ≡ x+z [ZMOD (n:ℤ)] := Int.modEq_iff_dvd.mpr
    (dvd_trans (show (n:ℤ) ∣ 2*n from ⟨2,by ring⟩) (Int.modEq_iff_dvd.mp az))
  have absB : (v:ℤ)+b ≡ w [ZMOD (n:ℤ)] := ((hx.symm.add bn).trans small.symm).trans ha
  obtain ⟨g,hg,eg⟩ := raw_side (L := L) absB
  have hL := (p_mem.mp hw).2
  have bound : b+L ≤ n := by
    by_contra! h
    have cross' : cross n ((v:ℤ),v+n) (v+b,v+b+L) = true := by
      have mod_form (a b : ℤ) : Int.emod a b = a%b := rfl
      have red (a : ℤ) (h₁ : 0 ≤ a) (h₂ : a < 2*n) : a%(2*(n:ℤ)) = a := Int.emod_eq_of_lt h₁ h₂
      simp [cross,inArc,outArc,mod_form,show (v:ℤ)+b+L-v=b+L by ring,
        red n (by omega) (by omega),red b hb.1 (by omega),red (b+L) (by omega) (by omega)] <;> omega
    have e := cross_congr (n := n) (L := n) (M := L) (a := v) (A := v) (Int.ModEq.refl _) eg
    simp only [polyCompat,List.all_eq_true,Bool.not_eq_true'] at ok
    exact Bool.noConfusion ((ok _ (by simp [chords]) _ hg).symm.trans (e ▸ cross'))
  change ∃ s : Bool, arc n a L ⊆ far n (.D v c) s
  rw [arc_shift n L a (x+z) az]
  by_cases h : z < n
  · refine ⟨false,?_⟩
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    change edge n (x+z+k) ∈ arc n (x+0) n
    have := Finset.mem_range.mp hk; simp [b,h] at bound
    exact mem_arc (by omega) (by omega)
  · refine ⟨true,?_⟩
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    change edge n (x+z+k) ∈ arc n (x+n) n
    have := Finset.mem_range.mp hk; simp [b,h] at bound
    exact mem_arc (by omega) (by omega)

theorem far_edge {n : ℕ} (hn : 4 ≤ n) {E : PE} (t : Bool) (j : ℕ)
    (he : j ∈ far n E t) : j < 2*n := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
  have := Int.emod_lt_of_pos (sideStart n E t+k) (by omega : 0 < 2*(n:ℤ))
  change ((sideStart n E t+k) % (2*(n:ℤ))).toNat < 2*n
  omega

private theorem chord_sector {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} (hf : f ⊆ polyElems n)
    (hc : IsCompat n f) (fz : FZD) {F : PE} (hF : F ∈ f) (ch : isChord F = true) (t : Bool) :
    ∃ j : Fin (2*n), j.val ∈ far n F t ∧ far n F t ⊆ sector n f j.val := by
  cases F with
  | D => contradiction
  | P w L =>
    have hw := hf hF
    have hL := (p_mem.mp hw).2
    let j := edge n (sideStart n (.P w L) t)
    have hj : j ∈ far n (.P w L) t := by
      let a := sideStart n (.P w L) t
      change edge n a ∈ arc n a L
      exact mem_arc (a := a) (z := a) (le_refl a) (by omega)
    refine ⟨⟨j,far_edge hn t _ hj⟩,hj,?_⟩
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (far_edge hn t _ hz),?_⟩
    intro E hE hd s
    cases E with
    | P => contradiction
    | D v c =>
      have ne : PE.D v c ≠ .P w L := by intro e; cases e
      have ok := (fz n hn _ (hf hE) _ hw ne).mp (hc _ hE _ hF ne)
      obtain ⟨b,sub⟩ := chord_side hn hw ok t
      by_cases eq : s=b
      · subst s; exact iff_of_true (sub hj) (sub hz)
      · have eq' : s= !b := by cases s <;> cases b <;> simp_all
        rw [eq',side_partition hn ⟨j,far_edge hn t _ hj⟩,side_partition hn ⟨z,far_edge hn t _ hz⟩]
        exact iff_of_false (fun no => no (sub hj)) (fun no => no (sub hz))

private def eprofile (n : ℕ) (f : Finset PE) (j : ℕ) :=
  f.filter fun E => isChord E = false ∧ j ∈ far n E false
def profile {n : ℕ} (f : Finset PE) (y : PE → Vec n) (l : Letter n) :=
  f.filter fun E => isChord E = false ∧ y E l.1 = sgn l.2

private theorem profile_mem {n : ℕ} (f : Finset PE) (y : PE → Vec n) (l : Letter n)
    {E : PE} (h : E ∈ f) (hd : isChord E = false) :
    E ∈ profile f y l ↔ y E l.1 = sgn l.2 := by simp [profile,h,hd]

private theorem side_test {n : ℕ} (hn : 4 ≤ n) (j : Fin (2*n)) (v c : ℕ)
    (y : Vec n) (i : Fin n) (b : Bool) (hi : y i = 1 ∨ y i = -1) :
    (∀ s : Bool, j.val ∈ far n (.D v c) s → labD y s i = sgn b) ↔
      (j.val ∈ far n (.D v c) false ↔ y i = sgn b) := by
  have sides := side_partition hn j v c false
  simp only [Bool.not_false] at sides
  have two (p : Bool → Prop) : (∀ s, p s) ↔ p false ∧ p true :=
    ⟨fun h => ⟨h false,h true⟩, fun h s => by cases s; exact h.1; exact h.2⟩
  rw [two]
  cases b <;> rcases hi with hi|hi <;> simp [labD,sgn,hi,sides]

private theorem sec_profile {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} {y : PE → Vec n}
    (h₁ : L1D n f y) (j : Fin (2*n)) (l : Letter n) :
    l ∈ secLab n f y j.val ↔ profile f y l = eprofile n f j.val := by
  simp only [secLab,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h; ext E
    by_cases hE : E ∈ f <;> by_cases hd : isChord E = false <;>
      simp [profile,eprofile,hE,hd]
    cases E with
    | P => contradiction
    | D v c => exact ((side_test hn j v c _ _ _ (h₁.2 _ hE hd l.1)).mp (h _ hE hd)).symm
  · intro eq E hE hd
    have e := Finset.ext_iff.mp eq E
    simp [profile,eprofile,hE,hd] at e
    cases E with
    | P => contradiction
    | D v c => exact (side_test hn j v c _ _ _ (h₁.2 _ hE hd l.1)).mpr e.symm

private theorem frame_profile {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} (hc : oneCol f)
    (l : Letter n) : ∃ j : Fin (2*n), profile f (xtwo n) l = eprofile n f j := by
  obtain ⟨⟨E,hE,hd⟩,same⟩ := hc
  obtain ⟨p,rfl⟩ := (polPerm hn (dcol E)).surjective l
  refine ⟨ed hn p,?_⟩
  ext F
  by_cases hF : F ∈ f <;> by_cases hD : isChord F = false <;>
    simp [profile,eprofile,hF,hD]
  cases F with
  | P => contradiction
  | D v c =>
    have eq : dcol E = c := same E hE _ hF hd hD
    rw [eq]
    exact (by simpa [labD,sgn,polPerm] using (pol_side hn p false v c).symm)

private theorem dominate {α β : Type*} [Fintype α] [DecidableEq β] (a b : α → β)
    (h : ∀ k, (Finset.univ.filter fun l => a l=k).card ≤ (Finset.univ.filter fun l => b l=k).card) :
    ∃ e : Equiv.Perm α, ∀ i, b (e i) = a i := by
  classical
  have hh (k : β) : Fintype.card {l // a l=k} ≤ Fintype.card {l // b l=k} := by
    simpa only [Fintype.card_subtype] using h k
  have emb (k : β) : Nonempty ({l // a l=k} ↪ {l // b l=k}) := by
    first | exact Function.Embedding.nonempty_of_card_le (hh k) | exact Fintype.card_le_iff.mp (hh k) | exact?
  let g (k : β) := (emb k).some
  let map (i : α) : α := (g (a i) ⟨i,rfl⟩).val
  have prop (i : α) : b (map i)=a i := (g (a i) ⟨i,rfl⟩).property
  have inj : Function.Injective map := by
    intro i j eq
    have e : a i=a j := (prop i).symm.trans ((congrArg b eq).trans (prop j))
    generalize ha : a i = k at e
    have atK (i : α) (h : a i=k) : map i = (g k ⟨i,h⟩).val := by cases h; rfl
    rw [atK i ha,atK j e.symm] at eq
    exact congrArg Subtype.val ((g k).injective (Subtype.ext eq))
  exact ⟨Equiv.ofBijective map (finite_bij inj),prop⟩

private theorem mono_profiles {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} (hf : f ⊆ polyElems n)
    (hc : oneCol f) {y : PE → Vec n} (hy : Good n f y) :
    ∃ e : Equiv.Perm (Letter n), ∀ l, profile f y (e l) = profile f (xtwo n) l := by
  classical
  apply dominate
  intro T
  by_cases ex : ∃ l, profile f (xtwo n) l = T
  · obtain ⟨l,rfl⟩ := ex
    obtain ⟨j,hj⟩ := frame_profile hn hc l
    rw [hj]
    have sets (v : PE → Vec n) (hv : L1D n f v) :
        (Finset.univ.filter fun p => profile f v p = eprofile n f j.val) = secLab n f v j := by
      ext p; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact (sec_profile hn hv j p).symm
    rw [sets _ (frame_good hn hf).1,sets _ hy.1, frame_S hn f hc j j.isLt, hy.2.2.1 hc j j.isLt]
  · have empty : (Finset.univ.filter fun l => profile f (xtwo n) l = T) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun l hl => ex ⟨l,(Finset.mem_filter.mp hl).2⟩)
    simp [empty]

private def PairOnly (f : Finset PE) (v : ℕ) : Prop :=
  PE.D v 0 ∈ f ∧ PE.D v 1 ∈ f ∧ ∀ w c, PE.D w c ∈ f → w=v ∧ (c=0 ∨ c=1)

theorem diam_cases {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} (hf : f ⊆ polyElems n)
    (hc : IsCompat n f) (fz : FZD) :
    (∀ E ∈ f, isChord E = true) ∨ oneCol f ∨ ∃ v, PairOnly f v := by
  classical
  by_cases all : ∀ E ∈ f, isChord E = true
  · exact Or.inl all
  right
  by_cases same : oneCol f
  · exact Or.inl same
  right
  have has : ∃ E ∈ f, isChord E = false := by
    push_neg at all
    obtain ⟨E,hE,h⟩ := all
    exact ⟨E,hE,by cases e : isChord E <;> simp_all⟩
  have mix : ¬∀ E ∈ f, ∀ F ∈ f, isChord E=false → isChord F=false → dcol E=dcol F :=
    fun h => same ⟨has,h⟩
  push_neg at mix
  obtain ⟨E,hE,F,hF,h₀,h₁,ne⟩ := mix
  have law {v w c d : ℕ} (h : PE.D v c ∈ f) (k : PE.D w d ∈ f) (neq : c ≠ d) : v=w := by
    have off : PE.D v c ≠ .D w d := by intro e; cases e; exact neq rfl
    have ok := (fz n hn _ (hf h) _ (hf k) off).mp (hc _ h _ k off)
    simpa [polyCompat,neq] using ok
  cases E with
  | P => contradiction
  | D v c =>
    cases F with
    | P => contradiction
    | D w d =>
      change c≠d at ne
      have vw := law hE hF ne
      subst w
      have hcl := (d_mem.mp (hf hE)).2
      have hdl := (d_mem.mp (hf hF)).2
      have colors : (c=0 ∧ d=1) ∨ (c=1 ∧ d=0) := by omega
      have pair : PE.D v 0 ∈ f ∧ PE.D v 1 ∈ f := by
        rcases colors with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hE,hF]
      refine ⟨v,pair.1,pair.2,?_⟩
      intro w e h
      have he := (d_mem.mp (hf h)).2
      by_cases zero : e=0
      · exact ⟨law h pair.2 (by omega),Or.inl zero⟩
      · exact ⟨law h pair.1 zero,Or.inr (by omega)⟩

private theorem Bsign {n : ℕ} {f : Finset PE} {y : PE → Vec n} {v : ℕ}
    (hB : condB n f y) (hp : PairOnly f v) :
    ∃ k : Fin n, (∀ i, y (.D v 1) i = if i=k then -y (.D v 0) i else y (.D v 0) i) ∧
      ∀ E ∈ f, isChord E = true → ∀ s t, far n E s ⊆ far n (.D v 0) t →
        ∀ i, lab (y E) s i ≠ 0 → i ≠ k ∧ lab (y E) s i = labD (y (.D v 0)) t i := by
  obtain ⟨s,k,d,a,h⟩ := hB v hp.1 hp.2.1
  refine ⟨k,?_,h⟩
  intro i; split_ifs with hi
  · subst i; cases s <;> simp [labD] at d <;> omega
  · have := a i hi; cases s <;> simpa [labD,eq_comm] using this

private theorem profile_orbit {n : ℕ} {f : Finset PE} {v y : PE → Vec n} (u : SPerm n)
    (h : ∀ E ∈ f, isChord E=false → y E = spAct u (v E)) (l : Letter n) :
    profile f y (moveLetter u l) = profile f v l := by
  ext E
  by_cases hE : E ∈ f <;> by_cases hd : isChord E=false <;> simp [profile,hE,hd]
  rw [h E hE hd]; obtain ⟨i,b⟩ := l
  simp only [moveLetter,spAct,Equiv.symm_apply_apply]
  cases u.2 (u.1 i) <;> cases b <;> simp [sgn] <;> omega

private theorem pair_profiles {n : ℕ} {f : Finset PE} {x y : PE → Vec n}
    (hx : Good n f x) (hy : Good n f y) {v : ℕ} (pair : PairOnly f v) :
    ∃ e : Equiv.Perm (Letter n), ∀ l, profile f y (e l) = profile f x l := by
  classical
  obtain ⟨k,hk,_⟩ := Bsign hx.2.2.2.2 pair
  obtain ⟨j,hj,_⟩ := Bsign hy.2.2.2.2 pair
  let π := Equiv.swap k j
  let u : SPerm n := (π,fun i => decide (y (.D v 0) i ≠ x (.D v 0) (π.symm i)))
  have h₀ (i : Fin n) : y (.D v 0) i = sgn (u.2 i)*x (.D v 0) (π.symm i) := by
    rcases hx.1.2 _ pair.1 rfl (π.symm i) with ex|ex <;>
      rcases hy.1.2 _ pair.1 rfl i with ey|ey <;> simp [u,sgn,ex,ey]
  refine ⟨Equiv.ofBijective _ (move_bij u), fun l => profile_orbit u ?_ l⟩
  intro E hE hd
  cases E with
  | P => contradiction
  | D w c =>
    obtain ⟨vw,col⟩ := pair.2.2 w c hE
    subst w
    rcases col with rfl|rfl
    · exact funext h₀
    · funext i
      change y (.D _ 1) i = sgn (u.2 i)*x (.D _ 1) (π.symm i)
      rw [hj,hk,h₀]
      have eq : π.symm i = k ↔ i=j := by rw [Equiv.symm_apply_eq]; simp [π]
      by_cases h : i=j
      · rw [if_pos h,if_pos (eq.mpr h)]; ring
      · rw [if_neg h,if_neg (fun e => h (eq.mp e))]

private theorem chord_profile {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} {y : PE → Vec n}
    (hy : Good n f y) (casesD : oneCol f ∨ ∃ v, PairOnly f v)
    {F : PE} (hF : F ∈ f) (ch : isChord F=true) (t : Bool) {j : Fin (2*n)}
    (hsec : far n F t ⊆ sector n f j.val) (l : Letter n) (mem : lab (y F) t l.1 = sgn l.2) :
    profile f y l = eprofile n f j.val := by
  apply (sec_profile hn hy.1 j l).mp
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have nz : lab (y F) t l.1 ≠ 0 := by rw [mem]; cases l.2 <;> decide
  rcases casesD with hc|⟨v,pair⟩
  · intro E hE hd s hs
    exact (hy.2.2.2.1 hc j j.isLt F hF ch t hsec l.1 nz E hE hd s hs).trans mem
  · obtain ⟨k,hk,inside⟩ := Bsign hy.2.2.2.2 pair
    intro E hE hd s hs
    cases E with
    | P => contradiction
    | D w c =>
      obtain ⟨vw,col⟩ := pair.2.2 w c hE
      subst v
      have red : far n (.D w c) s = far n (.D w 0) s := rfl
      rw [red] at hs
      have sub : far n F t ⊆ far n (.D w 0) s :=
        fun _ hz => ((Finset.mem_filter.mp (hsec hz)).2 _ pair.1 rfl s).mp hs
      obtain ⟨ne,e⟩ := inside F hF ch t s sub _ nz
      rcases col with rfl|rfl
      · exact e.symm.trans mem
      · change (if s then (-1:ℤ) else 1)*y (.D w 1) l.1 = _
        rw [hk,if_neg ne]; exact e.symm.trans mem

def liftV {n : ℕ} (y : PE → Vec n) (E : PE) : Vec n :=
  if isChord E then y E else (2:ℤ) • y E

private theorem lift_shape {n : ℕ} {f : Finset PE} {y : PE → Vec n} (h : L1D n f y) :
    ∀ E ∈ f, ∀ i, liftV y E i = 0 ∨ liftV y E i = 2 ∨ liftV y E i = -2 := by
  intro E hE i
  cases ch : isChord E
  · rcases h.2 E hE ch i with e|e <;> simp [liftV,ch,Pi.smul_apply,e]
  · simpa [liftV,ch] using (h.1 E (Finset.mem_filter.mpr ⟨hE,ch⟩)).1 i

private def incSide {f : Finset PE} (p : Side (cf f)) : Side f :=
  (⟨p.1.val,(Finset.mem_filter.mp p.1.property).1⟩,p.2)

private def chordTests {f : Finset PE} (P : Finset (Side f)) : Finset (Side (cf f)) :=
  Finset.univ.filter fun p => incSide p ∈ P

def adm {f : Finset PE} (P : Finset (Side f)) (T : Finset PE) : Prop :=
  ∀ q ∈ P, isChord q.1.val = false → (q.1.val ∈ T ↔ q.2=false)

private theorem common_split {n : ℕ} {f : Finset PE} {y : PE → Vec n}
    (hy : L1D n f y) (P : Finset (Side f)) (l : Letter n) :
    l ∈ common (liftV y) P ↔ l ∈ common y (chordTests P) ∧ adm P (profile f y l) := by
  have ch (q : Side (cf f)) : l ∈ letters (liftV y) (incSide q) ↔ l ∈ letters y q := by
    simp [incSide,letters,liftV,(Finset.mem_filter.mp q.1.property).2]
  have di (q : Side f) (hd : isChord q.1.val = false) :
      l ∈ letters (liftV y) q ↔ (q.1.val ∈ profile f y l ↔ q.2=false) := by
    rw [profile_mem _ _ _ q.1.property hd]
    rcases hy.2 _ q.1.property hd l.1 with e|e <;>
      cases hs : q.2 <;> cases hb : l.2 <;> simp [letters,liftV,hd,lab,hs,hb,sgn,Pi.smul_apply,e]
  simp only [common,Finset.mem_filter,Finset.mem_univ,true_and,chordTests]
  constructor
  · intro all
    exact ⟨fun q hq => (ch q).mp (all _ hq),fun q hq hd => (di q hd).mp (all q hq)⟩
  · rintro ⟨cs,ds⟩ q hq
    cases hc : isChord q.1.val with
    | false => exact (di q hc).mpr (ds q hq hc)
    | true =>
      let p : Side (cf f) := (⟨q.1.val,Finset.mem_filter.mpr ⟨q.1.property,hc⟩⟩,q.2)
      exact (ch p).mpr (cs p hq)

private theorem mixed_common {n : ℕ} (hn : 4 ≤ n) {f : Finset PE}
    (hf : f ⊆ polyElems n) (hc : IsCompat n f) (fz : FZD) {y : PE → Vec n}
    (hy : Good n f y) (casesD : oneCol f ∨ ∃ v, PairOnly f v) (P : Finset (Side f)) :
    (common (liftV (xtwo n)) P).card = (common (liftV y) P).card := by
  classical
  let x := xtwo n
  have hx : Good n f x := frame_good hn hf
  let Q := chordTests P
  by_cases existsCh : Q.Nonempty
  · obtain ⟨p,hp⟩ := existsCh
    have ⟨hF,ch⟩ := Finset.mem_filter.mp p.1.property
    obtain ⟨j,_,hsec⟩ := chord_sector hn hf hc fz hF ch p.2
    let T := eprofile n f j
    have splitSet (v : PE → Vec n) (hv : Good n f v) :
        common (liftV v) P = if adm P T then common v Q else ∅ := by
      ext l
      rw [common_split hv.1]
      change (l ∈ common v Q ∧ adm P (profile f v l)) ↔ _
      have fixed (h : l ∈ common v Q) : profile f v l = T := by
        have hm := (Finset.mem_filter.mp h).2 p hp
        exact chord_profile hn hv casesD hF ch p.2 hsec l (Finset.mem_filter.mp hm).2
      by_cases h : l ∈ common v Q
      · rw [fixed h]; split_ifs <;> simp_all
      · split_ifs <;> simp_all
    change (common (liftV x) P).card = _
    rw [splitSet x hx,splitSet y hy]
    split_ifs
    · have sub : cf f ⊆ f := Finset.filter_subset _ _
      have only (E) (h : E ∈ cf f) := (Finset.mem_filter.mp h).2
      have comp : IsCompat n (cf f) := fun E h F h' ne => hc E (sub h) F (sub h') ne
      exact common_eq hx.1.1 hx.2.1 hy.1.1 hy.2.1 (fun p q =>
        laminar fz hn (sub.trans hf) only comp q.1.property p.1.property q.2 p.2) Q
    · rfl
  · have empty : chordTests P = ∅ := Finset.not_nonempty_iff_eq_empty.mp existsCh
    have ex : ∃ e : Equiv.Perm (Letter n), ∀ l, profile f y (e l) = profile f x l := by
      rcases casesD with one|⟨v,pair⟩
      · exact mono_profiles hn hf one hy
      · exact pair_profiles hx hy pair
    obtain ⟨e,he⟩ := ex
    have eq (l : Letter n) : e l ∈ common (liftV y) P ↔ l ∈ common (liftV x) P := by
      rw [common_split hy.1,common_split hx.1,he l,empty]
      simp [common]
    apply Finset.card_bij (fun l _ => e l)
    · exact fun l h => (eq l).mpr h
    · exact fun _ _ _ _ h => e.injective h
    · intro l hl; exact ⟨e.symm l,(eq _).mp (by simpa using hl),e.apply_symm_apply l⟩

private theorem shapeOrbit {n : ℕ} {f : Finset PE} {v w : PE → Vec n}
    (v₁ : ∀ E ∈ f, ∀ i, v E i=0 ∨ v E i=2 ∨ v E i= -2)
    (w₁ : ∀ E ∈ f, ∀ i, w E i=0 ∨ w E i=2 ∨ w E i= -2)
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
  rcases v₁ E hE (π.symm j) with hv|hv|hv <;>
    rcases w₁ E hE j with hw|hw|hw <;>
    cases hh : b j <;> simp [sgn,hv,hw,hh] at hpos hneg ⊢

theorem proof : VECD := by
  classical
  intro bij polys fz n hn f hf hc y
  have hx := frame_good hn hf
  have casesD := diam_cases hn hf hc fz
  rcases casesD with only|casesD
  · have eq : cf f = f := by
      ext E
      exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h => Finset.mem_filter.mpr ⟨h,only E h⟩⟩
    have no (E) (h : E ∈ f) (hd : isChord E=false) : False := by rw [only E h] at hd; contradiction
    have nc : ¬oneCol f := by rintro ⟨⟨E,h,hd⟩,_⟩; exact no E h hd
    rw [unitProof_VECC bij polys fz n hn f hf only hc y]
    change _ ↔ (L1 n (cf f) y ∧ _) ∧ L2 n (cf f) y ∧ _
    rw [eq]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨⟨h₁,fun E h hd => (no E h hd).elim⟩,h₂,fun h => (nc h).elim,
      fun h => (nc h).elim,fun v h => (no (.D v 0) h rfl).elim,fun E h hd => (no E h hd).elim⟩,
      fun h => ⟨h.1.1,h.2.1⟩⟩
  · rw [faceOrb bij hn hf hc]
    constructor
    · rintro ⟨u,even,hu⟩
      obtain ⟨h₁,h₂,hs,hc',hb⟩ := transport_good u hu hx
      refine ⟨h₁,h₂,hs,hc',hb,?_⟩
      intro E hE hd
      rw [hu E hE]
      exact (parity_iff u _ (hx.1.2 E hE hd)).mpr even
    · rintro ⟨h₁,h₂,hs,hc',hb,h₃⟩
      have hy : Good n f y := ⟨h₁,h₂,hs,hc',hb⟩
      obtain ⟨u,hu⟩ := shapeOrbit (lift_shape hx.1) (lift_shape h₁)
        (mixed_common hn hf hc fz hy casesD)
      have act (E) (h : E ∈ f) : y E = spAct u (xtwo n E) := by
        funext i
        have e := congrFun (hu E h) i
        cases ch : isChord E <;> cases s : u.2 i <;>
          simp [liftV,ch,spAct,s,Pi.smul_apply] at e ⊢ <;> omega
      have ex : ∃ E ∈ f, isChord E=false := by
        rcases casesD with hc|⟨v,pair⟩
        · exact hc.1
        · exact ⟨_,pair.1,rfl⟩
      obtain ⟨E,hE,hd⟩ := ex
      have h := h₃ E hE hd
      rw [act E hE] at h
      exact ⟨u,(parity_iff u _ (hx.1.2 E hE hd)).mp h,act⟩

end DNM4BAux

theorem unitProof_VECD : DNM4B.VECD := by
  exact DNM4BAux.proof
