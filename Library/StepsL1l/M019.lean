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
public import Library.StepsL1l.M018

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM2Aux

open DNM1 DNM2 DNM1Aux

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
set_option linter.deprecated false

private def additive {n : ℕ} (f : Vec n → Vec n)
    (h : ∀ a b, f (a+b) = f a + f b) : Vec n →+ Vec n where
  toFun := f
  map_add' := h
  map_zero' := by
    have hz : f 0 + 0 = f 0 + f 0 := by simpa using h 0 0
    exact (add_left_cancel hz).symm

def C (n : ℕ) := additive (cox n) (cox_add n)
def B (n : ℕ) := additive (cCol n 0) (partial_add n 0 n)

private theorem telescope {n : ℕ} (hn : 4 ≤ n) (p : ℤ) (l : ℕ) :
    let v := ∑ k ∈ Finset.range l, uvec n (p+k)
    v - C n v = uvec n p - uvec n (p+l) := by
  dsimp only
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, map_add, show C n (uvec n (p+l)) = _ from cox_u hn (p+l)]
    push_cast
    rw [← add_assoc]
    linear_combination (norm := abel) ih

private theorem last_sign (n c : ℕ) :
    (if c=0 then ev n (n-1) else -ev n (n-1)) = one n (n-1) (colorSign c) := by
  unfold colorSign
  split <;> simp [← one_pos,one_neg]

theorem frame {n : ℕ} (hn : 4 ≤ n) (E : PE) (he : E ∈ polyElems n) :
    xtwo n E - cox n (xtwo n E) = (2 : ℤ) • Theta n E := by
  have h := telescope hn (wrep n E-1) (plen n E-1)
  change usum n E - C n (usum n E) = _ at h
  cases E with
  | P v L =>
    have hL := p_mem.mp he
    simp only [plen] at h
    rw [show wrep n (.P v L)-1+((L-1 : ℕ) : ℤ) = wrep n (.P v L)+L-2 by omega] at h
    change (2 : ℤ) • _ - C n ((2 : ℤ) • _) = (2 : ℤ) • _
    rw [map_zsmul, ← smul_sub, h]
    rfl
  | D v c =>
    simp only [plen] at h
    rw [show wrep n (.D v c)-1+((n-1 : ℕ) : ℤ) = (wrep n (.D v c)-1)+m n by
      dsimp [m]; omega, u_anti hn] at h
    simp only [xtwo, Theta, last_sign, cox_add, cox_last hn, ← one_neg]
    change usum n (.D v c) + _ - (C n (usum n (.D v c)) + _) = _
    rw [show (2 : ℤ) = 1+1 by decide, add_smul, one_smul]
    abel_nf at h ⊢
    linear_combination (norm := abel) h

private theorem basis_spans {n : ℕ} (v : Vec n) :
    v = ∑ j : Fin n, v j • ev n j.val := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, ev, smul_eq_mul, ← Fin.ext_iff]
  simp

private theorem kap_onto {n i : ℕ} (hn : 4 ≤ n) (hi' : i ≤ n-2) :
    ∃ p : ℤ, lo n ≤ p ∧ p ≤ hi n ∧ kap p = i := by
  refine ⟨if i%2=0 then -((i/2 : ℕ) : ℤ) else (((i+1)/2 : ℕ) : ℤ), ?_⟩
  unfold lo hi kap
  split_ifs <;> omega

private def iterC (n : ℕ) : ℕ → (Vec n →+ Vec n)
  | 0 => AddMonoidHom.id _
  | k+1 => (C n).comp (iterC n k)

private theorem iter_u {n : ℕ} (hn : 4 ≤ n) (p : ℤ) (k : ℕ) :
    iterC n k (uvec n p) = uvec n (p+k) := by
  induction k with
  | zero => simp [iterC]
  | succ k ih =>
    change cox n (iterC n k (uvec n p)) = _
    rw [ih,cox_u hn]; push_cast; congr 1; ring

private theorem kernel {n : ℕ} (hn : 4 ≤ n) (v : Vec n) (hv : cox n v = v) : v=0 := by
  let I : Vec n →+ Vec n := AddMonoidHom.id _
  let T := (I + iterC n (n-1)).comp (I + C n)
  have hT (j : Fin n) : T (ev n j.val) = 0 := by
    by_cases hj : j.val ≤ n-2
    · obtain ⟨p,hp,hq,hk⟩ := kap_onto hn hj
      rw [← hk, ← u_base hn hp hq]
      change uvec n p + cox n (uvec n p) + iterC n (n-1) (uvec n p + cox n (uvec n p)) = _
      rw [cox_u hn, map_add, iter_u hn, iter_u hn, show ((n-1 : ℕ) : ℤ)=m n by dsimp [m]; omega,
        u_anti hn, u_anti hn]
      abel
    · have he : j.val = n-1 := by omega
      rw [he, ← one_pos]
      have hc := cox_last hn 1
      change cox n (one n (n-1) 1) = _ at hc
      change (I + iterC n (n-1)) (one n (n-1) 1 + cox n (one n (n-1) 1)) = 0
      rw [hc, ← one_neg,add_neg_cancel,map_zero]
  have hz : T v = 0 := by
    rw [basis_spans v,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_zsmul,hT,smul_zero]
  have fixed (k : ℕ) : iterC n k v = v := by
    induction k with
    | zero => rfl
    | succ k ih => change cox n (iterC n k v) = v; rwa [ih]
  change v + cox n v + iterC n (n-1) (v + cox n v) = 0 at hz
  rw [hv,map_add,fixed] at hz
  funext i
  have h := congrFun hz i
  simp only [Pi.add_apply,Pi.zero_apply] at *
  omega

private theorem black_base {n : ℕ} (hn : 4 ≤ n) {p : ℤ} (hp : lo n ≤ p) (hq : p ≤ hi n) :
    B n (uvec n p) = uvec n (1-p) := by
  have hk := kap_le hp hq hn
  have hs := kap_spec p
  have ht := kap_spec (1-p)
  have hl := kap_spec (lo n)
  rw [u_base hn hp hq, ← one_pos]
  change cCol n 0 (one n (kap p) 1) = _
  rw [color_basis hn 0 _ (by omega)]
  by_cases h : 1-p ≤ hi n
  · rw [u_base hn (by dsimp [lo,hi] at *; omega) h, ← one_pos]
    unfold moved
    split_ifs <;> congr 1 <;> dsimp [lo,hi,K] at * <;> omega
  · have he : 1-p = lo n + m n := by dsimp [lo,hi,m] at *; omega
    rw [he,u_upper hn (le_refl _) (by dsimp [lo,hi]; omega), ← one_pos,one_neg]
    unfold moved
    split_ifs <;> congr 1 <;> dsimp [lo,hi,K] at * <;> omega

private theorem black_step {n : ℕ} (hn : 4 ≤ n) (p : ℤ) :
    (B n (uvec n (p+m n)) = uvec n (1-(p+m n))) ↔
      B n (uvec n p) = uvec n (1-p) := by
  rw [u_anti hn,map_neg,show 1-(p+m n) = (1-p)+1-n by unfold m; ring, u_back hn,neg_inj]

private theorem black_u {n : ℕ} (hn : 4 ≤ n) (q : ℤ) :
    B n (uvec n q) = uvec n (1-q) := by
  let p := lo n + (q-lo n) % m n
  have h₁ := Int.emod_nonneg (q-lo n) (show m n ≠ 0 by dsimp [m]; omega)
  have h₂ := Int.emod_lt_of_pos (q-lo n) (show 0 < m n by dsimp [m]; omega)
  have hr : p ≤ hi n := by change lo n + _ ≤ hi n; have := spanQ hn; omega
  have hb := black_base hn (p := p) (by change lo n ≤ lo n + _; omega) hr
  have allk (k : ℤ) : B n (uvec n (p+k*m n)) = uvec n (1-(p+k*m n)) := by
    induction k using Int.induction_on with
    | zero => simpa using hb
    | succ i ih =>
      convert (black_step hn (p+(i:ℤ)*m n)).2 ih using 2 <;> push_cast <;> ring
    | pred i ih =>
      apply (black_step hn _).1
      convert ih using 2 <;> push_cast <;> ring
  have h := Int.emod_add_mul_ediv (q-lo n) (m n)
  rw [show q = p+((q-lo n)/m n)*m n by change q = lo n + _ + _; rw [mul_comm _ (m n)]; omega]
  exact allk _

private theorem white_test (n : ℕ) (a : Vec n) :
    negWhite n a = true ↔ ∃ k < n, col n k = 1 ∧ a = -alpha n k := by
  simp [negWhite,List.any_eq_true]

private theorem white_chord {n v L : ℕ} (hn : 4 ≤ n) (hE : PE.P v L ∈ polyElems n) :
    negWhite n (Theta n (.P v L)) = true ↔ 2*wrep n (.P v L)+L=3 := by
  obtain ⟨i,s,j,t,hi',hj,hd,hs,ht,he⟩ := chord_data hn hE
  have hc := chord_coords hn hE
  have hL := p_mem.mp hE
  have h₁ := loc_sign hs
  have h₂ := loc_sign ht
  rw [white_test,he]
  constructor
  · rintro ⟨k,hk,hcol,h⟩
    by_cases hk' : k+2 ≤ n
    · rw [chain_alpha hk',two_neg] at h
      have hh := two_eq (by omega) (by omega) hd (by omega) (by omega) (by omega) h
      simp only [col,if_pos hk'] at hcol
      dsimp [Ch,loc,K,m] at *
      omega
    · have heq : k=n-1 := by omega
      rw [heq,fork_alpha hn,two_neg] at h
      have hh := two_eq (by omega) (by omega) hd (by omega) (by omega) (by omega) h
      omega
  · intro hx
    have hh : j=L-2 ∧ i=L-2+1 ∧ s=1 ∧ t=1 ∧ (L-2)%2=1 := by
      dsimp [Ch,loc,K,m] at *
      omega
    obtain ⟨rfl',hi'',rfl,rfl,hcol⟩ := hh
    refine ⟨L-2,by omega,by simp [col,show L-2+2 ≤ n by omega,hcol],?_⟩
    rw [chain_alpha (by omega),two_neg,two_swap,rfl',hi'']
    norm_num

private theorem white_diam {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) :
    negWhite n (Theta n (.D v c)) = true ↔ 2*wrep n (.D v c)+n=3 := by
  obtain ⟨i,s,hi',hs,he⟩ := diameter_data hn v c
  have hp := d_bounds hn v c
  dsimp only at hp
  have h₁ := dl_sign hs
  have h₂ : colorSign c = 1 ∨ colorSign c = -1 := by unfold colorSign; split <;> simp
  rw [white_test,he]
  constructor
  · rintro ⟨k,hk,hcol,h⟩
    by_cases hk' : k+2 ≤ n
    · rw [chain_alpha hk',two_neg] at h
      have hh := two_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
      simp only [col,if_pos hk'] at hcol
      dsimp [Dl,loc,K,m] at hs
      omega
    · have heq : k=n-1 := by omega
      rw [heq,fork_alpha hn,two_neg] at h
      have hh := two_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
      simp only [col,if_neg hk'] at hcol
      dsimp [Dl,loc,K,m] at hs
      omega
  · intro hx
    have hh : i=n-2 ∧ s= -1 ∧ (n-2)%2=1 := by dsimp [Dl,loc,K,m] at hs; omega
    rw [hh.1,hh.2.1]
    rcases h₂ with h|h
    · refine ⟨n-2,by omega,by simp [col,show n-2+2 ≤ n by omega,hh.2.2],?_⟩
      simp [chain_alpha (show n-2+2 ≤ n by omega),two_neg,h,show n-2+1=n-1 by omega]
    · refine ⟨n-1,by omega,by simp [col,show ¬n-1+2 ≤ n by omega,hh.2.2],?_⟩
      simp [fork_alpha hn,two_neg,h]

theorem white {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : E ∈ polyElems n) :
    negWhite n (Theta n E) = true ↔ 2*wrep n E+plen n E=3 := by
  cases E with
  | P v L => exact white_chord hn he
  | D v c => exact white_diam hn v c

private theorem ref_len (n : ℕ) (F : Fold) (E : PE) : plen n (Ref n F E) = plen n E := by
  cases E <;> rfl

private theorem mod_nat {n : ℕ} (hn : 4 ≤ n) (a : ℤ) :
    (((a % n).toNat : ℕ) : ℤ) = a % n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem ref_mem {n : ℕ} (hn : 4 ≤ n) (F : Fold) {E : PE} (he : E ∈ polyElems n) :
    Ref n F E ∈ polyElems n := by
  have bound (a : ℤ) : (a % n).toNat < n := by
    have := Int.emod_lt_of_pos a (show 0 < (n : ℤ) by omega)
    omega
  cases E with
  | P v L => exact p_mem.mpr ⟨bound _,(p_mem.mp he).2⟩
  | D v c =>
    have hc := (d_mem.mp he).2
    exact d_mem.mpr ⟨bound _,by split <;> omega⟩

private theorem sub_mod {n a b c d : ℤ} (ha : a%n=b%n) (hc : c%n=d%n) :
    (a-c)%n = (b-d)%n := by rw [Int.sub_emod,Int.sub_emod b,ha,hc]

private theorem ref_pos {n : ℕ} (hn : 4 ≤ n) (F : Fold) (E : PE) :
    (ppos (Ref n F E) : ℤ) % n = (cen F - wrep n E - plen n E) % n := by
  have hs := sub_mod (n := (n : ℤ)) (a := cen F) rfl (rep_mod n E).symm
  cases E with
  | P v L =>
    change (((((cen F-v-L)%n).toNat) : ℤ)%n) = _
    rw [mod_nat hn, Int.emod_emod]
    simp only [ppos,plen] at hs ⊢
    exact sub_mod hs rfl
  | D v c =>
    change (((((cen F-v)%n).toNat) : ℤ)%n) = _
    rw [mod_nat hn, Int.emod_emod]
    simp only [ppos,plen] at hs ⊢
    simpa using hs

private theorem rep_unique {n : ℕ} (_hn : 4 ≤ n) (E : PE) (y : ℤ)
    (hpos : (ppos E : ℤ)%n = y%n)
    (hlo : 3 ≤ 2*y+plen n E) (hhi : 2*y+plen n E ≤ 2*n+2) : wrep n E = y := by
  change lower (plen n E) + (((ppos E : ℤ) - lower (plen n E))%n) = y
  rw [sub_mod (c := lower (plen n E)) hpos rfl, Int.emod_eq_of_lt
    (by unfold lower; omega) (by unfold lower; omega)]
  ring

private theorem ref_window {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    wrep n (Ref n .S E) = 3 - wrep n E - plen n E +
      (if 2*wrep n E + plen n E=3 then 0 else (n : ℤ)) := by
  have hb := rep_bounds hn E
  have hp := ref_pos hn .S E
  simp only [cen] at hp
  split <;> apply rep_unique hn <;>
    first | simpa using hp | (rw [ref_len]; omega)

private theorem ref_fixed {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : E ∈ polyElems n)
    (h : 2*wrep n E+plen n E=3) : Ref n .S E = E := by
  have hr := ref_window hn E
  have hx : wrep n (Ref n .S E) = wrep n E := by rw [hr,if_pos h]; omega
  have hm := ref_mem hn .S he
  cases E with
  | P v L =>
    apply congrArg (fun w => PE.P w L)
    exact same_pos (E := Ref n .S (.P v L)) (F := .P v L) (p_mem.mp hm).1 (p_mem.mp he).1 hx
  | D v c =>
    have hv := same_pos (E := Ref n .S (.D v c)) (F := .D v c) (d_mem.mp hm).1 (d_mem.mp he).1 hx
    simp only [plen] at h
    change PE.D _ _ = PE.D v c
    apply congrArg₂ PE.D hv
    simp [swapCol,show n%2≠0 by omega]

private theorem black_last {n c : ℕ} (hn : 4 ≤ n) (hc : c<2) :
    B n (one n (n-1) (colorSign c)) =
      one n (n-1) (colorSign (if swapCol n .S then 1-c else c)) := by
  change cCol n 0 _ = _
  rw [color_basis hn 0 _ (by omega)]
  unfold moved colorSign
  simp only [swapCol,decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem black_ref {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : E ∈ polyElems n)
    (h : ¬ 2*wrep n E+plen n E=3) : B n (Theta n E) = Theta n (Ref n .S E) := by
  have hr := ref_window hn E
  rw [if_neg h] at hr
  cases E with
  | P v L =>
    let x := wrep n (.P v L)
    change wrep n (Ref n .S (.P v L)) = 3-x-L+n at hr
    change B n (uvec n (x-1) - uvec n (x+L-2)) = uvec n (_-1) - uvec n (_+L-2)
    rw [hr,map_sub,black_u hn,black_u hn,
      show 3-x-L+n-1 = (1-(x+L-2))+m n by dsimp [m]; ring,
      show 3-x-L+n+L-2 = (1-(x-1))+m n by dsimp [m]; ring,u_anti hn,u_anti hn]
    abel
  | D v c =>
    let x := wrep n (.D v c)
    change wrep n (.D _ _) = 3-x-n+n at hr
    simp only [Ref,Theta,last_sign,map_add,black_u hn,black_last hn (d_mem.mp he).2]
    rw [hr]
    change uvec n (1-(x-1)) + _ = uvec n (3-x-n+n-1) + _
    rw [show 3-x-n+n-1 = 1-(x-1) by ring]

private theorem anti_mod {n : ℕ} (hn : 4 ≤ n) : (-(n : ℤ)) % (2*n) ≠ 0 := by
  have h : (-(n : ℤ)) % (2*n) = (n : ℤ) % (2*n) := by
    calc
      _ = (-(n : ℤ) + 2*n) % (2*n) := by simp
      _ = _ := by congr 1; ring
  rw [h,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem eps_S {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    eps n .S E = if 2*wrep n E+plen n E=3 then 1 else -1 := by
  simp only [eps,cen,ref_window hn]
  split_ifs <;> simp_all [anti_mod hn]
  · exact ‹¬Int.emod 0 (2*(n : ℤ)) = 0› (show (0 : ℤ) % (2*n) = 0 by simp)
  · exact anti_mod hn ‹_›

private theorem fold_S {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : E ∈ polyElems n) :
    Smap n (Theta n E) = Theta n (Ref n .S E) ∧ sS n (Theta n E) = eps n .S E := by
  rw [eps_S hn]
  by_cases h : 2*wrep n E+plen n E=3
  · simp [Smap,sS,(white hn he).2 h,h,ref_fixed hn he h]
  · simp only [Smap,sS,if_neg (mt (white hn he).1 h),if_neg h,and_true]
    exact black_ref hn he h

private theorem rho_mem {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : E ∈ polyElems n) :
    rho n E ∈ polyElems n := by
  cases E with
  | P v L => exact p_mem.mpr ⟨Nat.mod_lt _ (by omega),(p_mem.mp he).2⟩
  | D v c => exact d_mem.mpr ⟨Nat.mod_lt _ (by omega),by omega⟩

private theorem ref_comp {n : ℕ} {E : PE} (he : E ∈ polyElems n) :
    Ref n .S (rho n E) = Ref n .SR E := by
  have hpos (v : ℕ) : (3-(((v+1)%n : ℕ) : ℤ)) % n = (2-(v : ℤ))%n := by
    rw [Int.natCast_emod,Nat.cast_add,Nat.cast_one]
    calc
      _ = (3-((v : ℤ)+1))%n := sub_mod rfl (Int.emod_emod ..)
      _ = _ := by congr 1; ring
  cases E with
  | P v L =>
    simp only [rho,Ref,cen]
    exact congrArg (fun z : ℤ => PE.P z.toNat L) (sub_mod (hpos v) rfl)
  | D v c =>
    have hc := (d_mem.mp he).2
    simp only [rho,Ref,cen]
    apply congrArg₂ PE.D (congrArg Int.toNat (hpos v))
    simp only [swapCol,decide_eq_true_eq]
    split_ifs <;> omega

private theorem top_test {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : E ∈ polyElems n) :
    special n (Theta n E) = true ↔ 2*(n : ℤ)<2*wrep n E+plen n E := by
  cases E with
  | P v L => exact marked_chord hn he
  | D v c => exact marked_diam hn v c

private theorem eps_comp {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : E ∈ polyElems n) :
    sR n (Theta n E) * eps n .S (rho n E) = eps n .SR E := by
  rw [eps_S hn,eps,cen,← ref_comp he,ref_window hn]
  simp only [rho_len,sR,top_test hn he]
  let x := wrep n E
  let l : ℤ := plen n E
  have h2 : (-(2*(n : ℤ))) % (2*n) = 0 := by simp
  by_cases hw : 2*wrep n (rho n E)+(plen n E : ℤ)=3
  · rw [if_pos hw,if_pos hw]
    by_cases ht : 2*(n : ℤ) < 2*wrep n E+plen n E
    · rw [if_pos ht,shift_top hn E ht]
      change (-1 : ℤ)*1 = if (2-x-l-(3-(x+1-n)-l+0))%(2*n)=0 then 1 else -1
      rw [show 2-x-l-(3-(x+1-n)-l+0) = -n by ring,if_neg (anti_mod hn)] <;> decide
    · rw [if_neg ht,shift_inside hn E ht]
      change (1 : ℤ)*1 = if (2-x-l-(3-(x+1)-l+0))%(2*n)=0 then 1 else -1
      rw [show 2-x-l-(3-(x+1)-l+0) = 0 by ring] <;> simp
  · rw [if_neg hw,if_neg hw]
    by_cases ht : 2*(n : ℤ) < 2*wrep n E+plen n E
    · rw [if_pos ht,shift_top hn E ht]
      change (-1 : ℤ)*(-1) = if (2-x-l-(3-(x+1-n)-l+n))%(2*n)=0 then 1 else -1
      rw [show 2-x-l-(3-(x+1-n)-l+n) = -(2*(n:ℤ)) by ring,if_pos h2] <;> decide
    · rw [if_neg ht,shift_inside hn E ht]
      change (1 : ℤ)*(-1) = if (2-x-l-(3-(x+1)-l+n))%(2*n)=0 then 1 else -1
      rw [show 2-x-l-(3-(x+1)-l+n) = -n by ring,if_neg (anti_mod hn)] <;> decide

theorem folds (bij : BIJ) {n : ℕ} (hn : 4 ≤ n) (F : Fold) (E : PE) (he : E ∈ polyElems n) :
    Ref n F E ∈ polyElems n ∧ Fmap n F (Theta n E) = Theta n (Ref n F E) ∧
      sF n F (Theta n E) = eps n F E := by
  refine ⟨ref_mem hn F he,?_⟩
  cases F with
  | S => exact fold_S hn he
  | SR =>
    have hs := fold_S hn (rho_mem hn he)
    simp only [Fmap,sF,(bij n hn).2.2 E he,hs.1,hs.2,ref_comp he,eps_comp hn he,and_self]

end DNM2Aux

theorem unitProof_POLYS : DNM2.POLYS := by
  intro _ n hn
  exact ⟨DNM2Aux.folds unitProof_BIJ hn,DNM2Aux.frame hn,DNM2Aux.kernel hn⟩
