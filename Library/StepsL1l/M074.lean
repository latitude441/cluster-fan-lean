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
public import Library.Base016.OrbitApi
public import Library.Base016.CpfApi
public import Library.StepsL1l.M042
public import Library.StepsL1l.M073

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM9Aux

open DNM1 DNM2 DNM4A DNM5 DNM9

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder DNM9.AtomC.linearOrder

private theorem spAct_inj {n : ℕ} (u : SPerm n) : Function.Injective (spAct u) := by
  intro x y e
  funext i
  have h := congrFun e (u.1 i)
  cases s : u.2 (u.1 i) <;> simpa [spAct, s] using h

theorem spAct_faithful {n : ℕ} {u v : SPerm n}
    (h : ∀ x, spAct u x = spAct v x) : u = v := by
  have hs (i : Fin n) : u.2 i = v.2 i := by
    have e := congrFun (h (fun _ => 1)) i
    cases a : u.2 i <;> cases b : v.2 i <;> simp_all [spAct]
  have hp (i : Fin n) : u.1.symm i = v.1.symm i := by
    have e := congrFun (h (fun j => (j.val : ℤ))) i
    cases s : v.2 i <;> simp [spAct, hs, s] at e <;> exact Fin.ext e
  apply Prod.ext _ (funext hs)
  apply Equiv.ext
  intro i
  apply v.1.symm.injective
  simpa using (hp (u.1 i)).symm

private theorem action_one {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} {φ : W → SPerm n} (hφ : IsSP n cs φ) (x : Vec n) :
    spAct (φ 1) x = x := by
  apply spAct_inj (φ 1)
  simpa using (hφ.2 1 1 x).symm

private theorem realisation_unique {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} {φ ψ : W → SPerm n} (a : IsSP n cs φ) (b : IsSP n cs ψ) : φ = ψ := by
  let P := fun w : W => ∀ x : Vec n, spAct (φ w) x = spAct (ψ w) x
  have one : P 1 := fun x => (action_one a x).trans (action_one b x).symm
  have gen (i : Fin n) : P (cs.simple i) := fun x => (a.1 i x).trans (b.1 i x).symm
  have mul (u v : W) (hu : P u) (hv : P v) : P (u*v) := by
    intro x
    rw [a.2, b.2, hv, hu]
  funext w
  apply spAct_faithful
  change P w
  exact cs.simple_induction (p := P) w gen one mul

private theorem image_realisation {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ)
    (hcox : COXD) : Function.Injective φ ∧ ∀ u, IsEven u ↔ ∃ w, φ w = u := by
  obtain ⟨ψ, hψ, hi, he⟩ := hcox n hn W M cs hd
  rw [realisation_unique hφ hψ]
  exact ⟨hi,he⟩

private theorem even_realisation {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ)
    (hcox : COXD) (w : W) : IsEven (φ w) :=
  ((image_realisation hn hd hφ hcox).2 _).mpr ⟨w,rfl⟩

theorem act_word {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} {φ : W → SPerm n} (hφ : IsSP n cs φ) (l : List (Fin n)) (x : Vec n) :
    spAct (φ (l.map cs.simple).prod) x =
      (l.map Fin.val).foldr (fun i y => refl (alpha n i) y) x := by
  induction l with
  | nil => exact action_one hφ x
  | cons i l ih => simp [hφ.2, hφ.1, ih]

private theorem word_colour {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} {φ : W → SPerm n} (hφ : IsSP n cs φ)
    (k : ℕ) (l : List (Fin n)) (hl : l.map Fin.val = (List.range n).filter (fun i => decide (col n i = k)))
    (x : Vec n) : spAct (φ (l.map cs.simple).prod) x = cCol n k x := by
  rw [act_word hφ, hl, cCol]
  generalize List.range n = t
  induction t with
  | nil => rfl
  | cons i t ih => by_cases h : col n i = k <;> simp [h, ih]

private def dualWeight (n i : ℕ) (j : Fin n) : ℤ :=
  if i+3 ≤ n then (if j.val ≤ i then 2 else 0)
  else if i+2 = n ∧ j.val+1 = n then -1 else 1

private theorem dual_ev {n : ℕ} (i : ℕ) (k : Fin n) :
    (∑ j : Fin n, dualWeight n i j * ev n k.val j) = dualWeight n i k := by
  simp [ev, Fin.val_inj, mul_ite]

private theorem dual_alpha {n : ℕ} (hn : 4 ≤ n) (i k : Fin n) :
    (∑ j : Fin n, dualWeight n i.val j * alpha n k.val j) = if k = i then 2 else 0 := by
  by_cases hk : k.val+2 ≤ n
  · let l : Fin n := ⟨k.val+1, by omega⟩
    change (∑ j, dualWeight n i.val j * alpha n k.val j) = _
    simp only [alpha, if_pos hk, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [dual_ev i.val k, show k.val+1 = l.val from rfl, dual_ev i.val l]
    simp only [dualWeight, l, ← Fin.val_inj]
    split_ifs <;> omega
  · let a : Fin n := ⟨n-2, by omega⟩
    let b : Fin n := ⟨n-1, by omega⟩
    simp only [alpha, if_neg hk, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [show n-2 = a.val from rfl, show n-1 = b.val from rfl, dual_ev i.val a, dual_ev i.val b]
    simp only [dualWeight, a, b, ← Fin.val_inj]
    split_ifs <;> omega

private theorem dual_eR {n : ℕ} (hn : 4 ≤ n) (v : Fin n →₀ ℝ) (i : Fin n) :
    (∑ j : Fin n, (dualWeight n i.val j : ℝ) * eR n v j) = 2 * v i := by
  simp only [eR, Finset.mul_sum]
  rw [Finset.sum_comm]
  have evl (k : Fin n) : (∑ j : Fin n, (dualWeight n i.val j : ℝ) * (alpha n k.val j : ℝ)) =
      if k = i then 2 else 0 := by exact_mod_cast dual_alpha hn i k
  calc
    _ = ∑ k : Fin n, v k * ∑ j : Fin n, (dualWeight n i.val j : ℝ) * (alpha n k.val j : ℝ) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp only [evl]; simp [mul_ite,mul_comm]

theorem eR_inj {n : ℕ} (hn : 4 ≤ n) : Function.Injective (eR n) := by
  intro v w h
  ext i
  have e := dual_eR hn v i
  rw [h, dual_eR hn] at e
  linarith

private theorem eR_smul {n : ℕ} (r : ℝ) (v : Fin n →₀ ℝ) :
    eR n (r • v) = r • eR n v := by
  funext i
  simp [eR, Finset.mul_sum, mul_assoc]

private theorem eR_add {n : ℕ} (v w : Fin n →₀ ℝ) :
    eR n (v+w) = eR n v + eR n w := by
  funext i
  simp [eR, add_mul, Finset.sum_add_distrib]

private theorem ref_comm {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} {φ : W → SPerm n} (hφ : IsSP n cs φ) {i j : Fin n}
    (h : Commute (cs.simple i) (cs.simple j)) (x : Vec n) :
    refl (alpha n i.val) (refl (alpha n j.val) x) =
      refl (alpha n j.val) (refl (alpha n i.val) x) := by
  simpa only [hφ.2, hφ.1] using congrArg (fun w => spAct (φ w) x) h.eq

private theorem path_noncomm {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} {φ : W → SPerm n} (hφ : IsSP n cs φ) (i : ℕ) (hi : i+3 ≤ n) :
    ¬ Commute (cs.simple ⟨i, by omega⟩) (cs.simple ⟨i+1, by omega⟩) := by
  intro comm
  have bad := ref_comm hφ comm (DNM1Aux.one n i 1)
  simp only at bad
  simp only [DNM1Aux.swap_one (n := n) (i := i+1) (by omega) (j := i) (by omega),
    DNM1Aux.swap_one (n := n) (i := i) (by omega) (j := i) (by omega), ite_true, eq_self,
    if_neg (show i ≠ i+1 by omega), if_neg (show i ≠ i+1+1 by omega),
    DNM1Aux.swap_one (n := n) (i := i+1) (by omega) (j := i+1) (by omega)] at bad
  have := congrFun bad (⟨i+1, by omega⟩ : Fin n)
  simp [DNM1Aux.one] at this

private theorem fork_noncomm {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} {φ : W → SPerm n} (hφ : IsSP n cs φ) :
    ¬ Commute (cs.simple ⟨n-3, by omega⟩) (cs.simple ⟨n-1, by omega⟩) := by
  intro comm
  have bad := ref_comm hφ comm (DNM1Aux.one n (n-3) 1)
  simp only at bad
  simp only [DNM1Aux.fork_one hn (j := n-3) (by omega), if_neg (show n-3 ≠ n-2 by omega),
    if_neg (show n-3 ≠ n-1 by omega), DNM1Aux.swap_one (n := n) (i := n-3) (by omega)
    (j := n-3) (by omega), ite_true, eq_self, show n-3+1 = n-2 by omega,
    DNM1Aux.fork_one hn (j := n-2) (by omega)] at bad
  have := congrFun bad (⟨n-2, by omega⟩ : Fin n)
  simp [DNM1Aux.one, show n-2 ≠ n-1 by omega] at this

private def realVec {n : ℕ} (x : Vec n) : Fin n → ℝ := fun i => (x i : ℝ)

private theorem path_colours {n : ℕ} (hn : 4 ≤ n) (b : Fin n → Bool)
    (path : ∀ (i : ℕ) (hi : i+3 ≤ n), b ⟨i,by omega⟩ ≠ b ⟨i+1,by omega⟩)
    (fork : b ⟨n-3,by omega⟩ ≠ b ⟨n-1,by omega⟩) :
    (∀ i, b i = decide (col n i.val = 0)) ∨ ∀ i, b i = decide (col n i.val = 1) := by
  let k : ℕ := if b ⟨0,by omega⟩ then 0 else 1
  have hk : k ≤ 1 := by simp only [k]; split <;> omega
  have alternate (q r : Bool) (i : ℕ) (he : q = decide (i%2=k)) (hne : q ≠ r) :
      r = decide ((i+1)%2=k) := by
    by_cases hp : i%2=k
    · have hp' : (i+1)%2≠k := by omega
      cases r <;> simp_all
    · have hp' : (i+1)%2=k := by omega
      cases r <;> simp_all
  have chain (t : ℕ) (ht : t+2 ≤ n) : b ⟨t,by omega⟩ = decide (t%2 = k) := by
    induction t with
    | zero => cases e : b ⟨0,by omega⟩ <;> simp [k,e]
    | succ t ih =>
      exact alternate _ _ t (ih (by omega)) (path t (by omega))
  have all_nodes (i : Fin n) : b i = decide (col n i.val = k) := by
    by_cases hi : i.val+2 ≤ n
    · simpa [col,hi] using chain i.val hi
    · have fi : i = ⟨n-1,by omega⟩ := Fin.ext (by change i.val = n-1; omega)
      have prev := chain (n-3) (by omega)
      rw [fi]
      simp only [col, show ¬ n-1+2 ≤ n by omega, if_false]
      simpa only [show n-3+1=n-2 by omega] using alternate _ _ (n-3) prev fork
  rcases (show k=0 ∨ k=1 by omega) with h|h
  · exact Or.inl (h ▸ all_nodes)
  · exact Or.inr (h ▸ all_nodes)

theorem colouring {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} {φ : W → SPerm n} (hφ : IsSP n cs φ) (χ : F16.Bicolouring cs) :
    (∀ i, χ.colour i = decide (col n i.val = 0)) ∨ ∀ i, χ.colour i = decide (col n i.val = 1) := by
  rcases χ with ⟨b,hc⟩
  apply path_colours hn b
  · intro i hi eq
    apply path_noncomm hφ i hi
    solve_by_elim
  · intro eq
    apply fork_noncomm hn hφ
    solve_by_elim

private theorem realVec_inj {n : ℕ} : Function.Injective (@realVec n) := by
  intro x y h
  funext i
  have e : (x i : ℝ) = (y i : ℝ) := congrFun h i
  exact_mod_cast e

private theorem eR_simple {n : ℕ} (i : Fin n) :
    eR n (F16.simpleRoot i) = realVec (alpha n i.val) := by
  funext j
  classical
  simp [eR, F16.simpleRoot, Finsupp.single_apply, ite_mul, realVec]

private theorem eR_neg {n : ℕ} (v : Fin n →₀ ℝ) : eR n (-v) = -eR n v := by
  simpa using eR_smul (-1) v

private theorem eR_sub {n : ℕ} (v w : Fin n →₀ ℝ) : eR n (v-w) = eR n v - eR n w := by
  simp [sub_eq_add_neg, eR_add, eR_neg]

private theorem rho_closed {n : ℕ} (hn : 4 ≤ n) {E : PE} (h : E ∈ polyElems n) :
    rho n E ∈ polyElems n := by
  cases E with
  | P v l =>
    exact DNM1Aux.p_mem.mpr ⟨Nat.mod_lt _ (by omega), (DNM1Aux.p_mem.mp h).2⟩
  | D v c =>
    exact DNM1Aux.d_mem.mpr ⟨Nat.mod_lt _ (by omega), by omega⟩

private theorem rho_inj {n : ℕ} (hn : 4 ≤ n) :
    Set.InjOn (rho n) ↑(polyElems n) := by
  have shift {a b : ℕ} (ha : a < n) (hb : b < n)
      (he : (a+1)%n = (b+1)%n) : a=b := by
    by_cases a1 : a+1=n
    · rw [a1,Nat.mod_self] at he
      by_contra ne
      rw [Nat.mod_eq_of_lt (by omega)] at he
      omega
    · rw [Nat.mod_eq_of_lt (by omega : a+1<n)] at he
      by_cases b1 : b+1=n
      · rw [b1,Nat.mod_self] at he; omega
      · rw [Nat.mod_eq_of_lt (by omega : b+1<n)] at he; omega
  intro E h F k eq
  cases E <;> cases F <;> simp only [rho,PE.P.injEq, PE.D.injEq, reduceCtorEq] at eq ⊢ <;> try contradiction
  · exact ⟨shift (DNM1Aux.p_mem.mp h).1 (DNM1Aux.p_mem.mp k).1 eq.1,eq.2⟩
  · obtain ⟨_,hc⟩ := DNM1Aux.d_mem.mp h
    obtain ⟨_,hd⟩ := DNM1Aux.d_mem.mp k
    exact ⟨shift (DNM1Aux.d_mem.mp h).1 (DNM1Aux.d_mem.mp k).1 eq.1,by omega⟩

private theorem root_rotation {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) :
    Set.MapsTo (Rmap n) ↑(aPos n) ↑(aPos n) ∧ Set.InjOn (Rmap n) ↑(aPos n) := by
  obtain ⟨onto,inj,rot⟩ := bij n hn
  constructor
  · intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (onto.symm ▸ hx : x ∈ (polyElems n).image (Theta n))
    rw [rot _ he]
    exact onto ▸ Finset.mem_image_of_mem _ (rho_closed hn he)
  · intro x hx y hy eq
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (onto.symm ▸ hx : x ∈ (polyElems n).image (Theta n))
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp (onto.symm ▸ hy : y ∈ (polyElems n).image (Theta n))
    rw [rot _ he, rot _ hf] at eq
    exact congrArg _ (rho_inj hn he hf (inj (rho_closed hn he) (rho_closed hn hf) eq))

private theorem col_le_one (n i : ℕ) : col n i ≤ 1 := by
  unfold col
  split <;> omega

private theorem col_add (n k : ℕ) (x y : Vec n) :
    cCol n k (x+y) = cCol n k x + cCol n k y := DNM1Aux.partial_add n k n _ _

private theorem col_neg (n k : ℕ) (x : Vec n) : cCol n k (-x) = -cCol n k x := by
  funext j
  have h := congrFun (col_add n k x (-x)) j
  have hz := congrFun (col_add n k (0 : Vec n) 0) j
  simp only [add_neg_cancel, add_zero, Pi.add_apply, Pi.neg_apply] at h hz ⊢
  omega

private theorem colour_flips_simple {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    cCol n (col n i.val) (alpha n i.val) = -alpha n i.val := by
  by_cases hi : i.val+2 ≤ n
  · rw [DNM1Aux.chain_alpha hi, DNM1Aux.two_neg]
    simp only [DNM1Aux.two, col_add, col, if_pos hi, DNM1Aux.color_basis hn _ i.val i.isLt,
      DNM1Aux.color_basis hn _ (i.val+1) (by omega : i.val+1<n)]
    by_cases edge : i.val = n-2
    · have ha : DNM1Aux.moved (i.val%2) (n-2) i.val = i.val := by unfold DNM1Aux.moved; split_ifs <;> omega
      have hb : DNM1Aux.moved (i.val%2) (n-2) (i.val+1) = i.val+1 := by unfold DNM1Aux.moved; split_ifs <;> omega
      rw [ha,hb]
      simp [edge]
    · have ha : DNM1Aux.moved (i.val%2) (n-2) i.val = i.val+1 := by unfold DNM1Aux.moved; split_ifs <;> omega
      have hb : DNM1Aux.moved (i.val%2) (n-2) (i.val+1) = i.val := by unfold DNM1Aux.moved; split_ifs <;> omega
      rw [ha,hb, if_neg (by omega), if_neg (by omega)]
      simp [add_comm]
  · have hi' : i.val = n-1 := by omega
    rw [hi', DNM1Aux.fork_alpha hn, DNM1Aux.two_neg]
    simp only [col, if_neg (show ¬ n-1+2 ≤ n by omega), DNM1Aux.two, col_add,
      DNM1Aux.color_basis hn _ (n-2) (by omega), DNM1Aux.color_basis hn _ (n-1) (by omega)]
    have ha : DNM1Aux.moved ((n-2)%2) (n-2) (n-2) = n-2 := by unfold DNM1Aux.moved; split_ifs <;> omega
    have hb : DNM1Aux.moved ((n-2)%2) (n-2) (n-1) = n-1 := by unfold DNM1Aux.moved; split_ifs <;> omega
    simp [ha,hb,show n-2 ≤ n-1 by omega]

private theorem col_invol {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (x : Vec n) :
    cCol n k (cCol n k x) = x := by
  classical
  let step : Vec n →+ Vec n := AddMonoidHom.mk' (cCol n k) (col_add n k)
  have basis (j : Fin n) (s : ℤ) : step (step (DNM1Aux.one n j.val s)) = DNM1Aux.one n j.val s := by
    change cCol n k (cCol n k _) = _
    rw [DNM1Aux.color_basis hn _ _ j.isLt, DNM1Aux.color_basis hn _ _ (DNM1Aux.moved_lt hn j.isLt _)]
    have inv : DNM1Aux.moved k (n-2) (DNM1Aux.moved k (n-2) j.val) = j.val := by
      unfold DNM1Aux.moved
      split_ifs <;> omega
    have tail_iff : (k=(n-2)%2 ∧ n-2 ≤ DNM1Aux.moved k (n-2) j.val) ↔ (k=(n-2)%2 ∧ n-2 ≤ j.val) := by
      unfold DNM1Aux.moved
      split_ifs <;> omega
    simp only [inv,tail_iff]
    split_ifs <;> simp
  have decomp : (∑ j : Fin n, DNM1Aux.one n j.val (x j)) = x := by
    funext t
    simp [Finset.sum_apply,DNM1Aux.one, Fin.val_inj]
  change step (step x) = x
  conv_lhs => rw [← decomp, map_sum, map_sum]
  simpa only [basis] using decomp

private theorem special_iff' {n : ℕ} (x : Vec n) :
    special n x = true ↔ (∃ i : Fin n, col n i.val = 1 ∧ x = alpha n i.val) ∨
      ∃ i : Fin n, col n i.val = 0 ∧ x = -alpha n i.val := by
  simp only [special, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,hw|hb⟩
    · exact Or.inl ⟨⟨i,hi⟩,hw⟩
    · exact Or.inr ⟨⟨i,hi⟩,hb⟩
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨i.val,i.isLt,Or.inl hi⟩
    · exact ⟨i.val,i.isLt,Or.inr hi⟩

private theorem negWhite_iff' {n : ℕ} (x : Vec n) :
    negWhite n x = true ↔ ∃ i : Fin n, col n i.val = 1 ∧ x = -alpha n i.val := by
  simp only [negWhite, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨i,h,q⟩ => ⟨⟨i,h⟩,q⟩, fun ⟨i,q⟩ => ⟨i.val,i.isLt,q⟩⟩

private theorem simple_inj {n : ℕ} (hn : 4 ≤ n) {i j : Fin n}
    (he : alpha n i.val = alpha n j.val) : i = j := by
  by_contra h
  have a := dual_alpha hn i i
  conv at a => lhs; rw [he]
  simp [dual_alpha hn,Ne.symm h] at a

private theorem simple_ne_neg {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    alpha n i.val ≠ -alpha n j.val := by
  intro he
  have a := dual_alpha hn i i
  conv at a => lhs; rw [he]
  simp [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, dual_alpha hn] at a
  split_ifs at a <;> omega

private theorem simple_mem {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : alpha n i.val ∈ aPos n := by
  by_cases h : i.val+2 ≤ n
  · rw [DNM1Aux.chain_alpha h]
    exact DNM1Aux.pos_two (by omega) (by omega) (Or.inr rfl)
  · rw [show i.val=n-1 by omega, DNM1Aux.fork_alpha hn]
    exact DNM1Aux.pos_two (by omega) (by omega) (Or.inl rfl)

private theorem special_mem {n : ℕ} (hn : 4 ≤ n) {x : Vec n} (hx : special n x = true) : x ∈ aPos n := by
  rcases (special_iff' x).mp hx with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
  · exact simple_mem hn i
  · exact DNM1Aux.neg_simple i.isLt

private theorem rot_special {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) {x : Vec n} (hx : x ∈ aPos n) :
    special n (-Rmap n x) = special n x := by
  by_cases h : special n x = true
  · simp [Rmap, h]
  · have hf : special n x = false := Bool.eq_false_iff.mpr h
    rw [hf]
    apply Bool.eq_false_iff.mpr
    intro hy
    have rot : Rmap n (-Rmap n x) = Rmap n x := by
      conv_lhs => rw [Rmap, if_pos hy, neg_neg]
    have e := (root_rotation hn bij).2 (special_mem hn hy) hx rot
    rw [e,hf] at hy
    contradiction

private def reverseRot (n : ℕ) (x : Vec n) : Vec n :=
  if special n (-x) then -x else cCol n 1 (cCol n 0 x)

private theorem reverse_left {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) {x : Vec n} (hx : x ∈ aPos n) :
    reverseRot n (Rmap n x) = x := by
  rw [reverseRot, rot_special hn bij hx]
  cases h : special n x <;> simp [Rmap,h,cox,col_invol hn]

private def negativeBlack (n : ℕ) (x : Vec n) : Bool :=
  (List.range n).any fun i => decide (col n i = 0) && decide (x = -alpha n i)

private theorem negBlack_iff {n : ℕ} (x : Vec n) :
    negativeBlack n x = true ↔ ∃ i : Fin n, col n i.val = 0 ∧ x = -alpha n i.val := by
  simp only [negativeBlack, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨i,h,q⟩ => ⟨⟨i,h⟩,q⟩, fun ⟨i,q⟩ => ⟨i.val,i.isLt,q⟩⟩

private theorem white_after_rot {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) {x : Vec n} (hx : x ∈ aPos n) :
    negWhite n (Rmap n x) = true ↔ ∃ i : Fin n, col n i.val = 1 ∧ x = alpha n i.val := by
  rw [negWhite_iff']
  constructor
  · rintro ⟨i,hi,he⟩
    have hs := (special_iff' (alpha n i.val)).mpr (Or.inl ⟨i,hi,rfl⟩)
    refine ⟨i,hi,(root_rotation hn bij).2 hx (simple_mem hn i) ?_⟩
    simpa only [Rmap, if_pos hs] using he
  · rintro ⟨i,hi,rfl⟩
    have hs := (special_iff' (alpha n i.val)).mpr (Or.inl ⟨i,hi,rfl⟩)
    exact ⟨i,hi,by simp [Rmap,hs]⟩

private def whiteFold (n : ℕ) (x : Vec n) : Vec n :=
  if negativeBlack n x then x else cCol n 1 x

private theorem exchanged_fold {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) {x : Vec n} (hx : x ∈ aPos n) :
    Fmap n .SR x = whiteFold n x ∧ sF n .SR x = (if negativeBlack n x then 1 else -1) := by
  let Wp := ∃ i : Fin n, col n i.val = 1 ∧ x = alpha n i.val
  have hw := white_after_rot hn bij hx
  by_cases w : Wp
  · obtain ⟨i,hi,rfl⟩ := w
    have hs := (special_iff' (alpha n i.val)).mpr (Or.inl ⟨i,hi,rfl⟩)
    have blk : negativeBlack n (alpha n i.val) = false := by
      apply Bool.eq_false_iff.mpr
      rintro h
      obtain ⟨j,_,e⟩ := (negBlack_iff _).mp h
      exact simple_ne_neg hn i j e
    have nw := hw.mpr ⟨i,hi,rfl⟩
    have lin := colour_flips_simple hn i
    rw [hi] at lin
    simp [Rmap,hs] at nw
    simp [Fmap,sF,Smap,sS,sR,whiteFold,blk,nw,Rmap,hs,lin]
  · have nw := Bool.eq_false_iff.mpr (fun e => w (hw.mp e))
    by_cases b : negativeBlack n x = true
    · obtain ⟨i,hi,rfl⟩ := (negBlack_iff _).mp b
      have hs := (special_iff' (-alpha n i.val)).mpr (Or.inr ⟨i,hi,rfl⟩)
      have lin := colour_flips_simple hn i
      rw [hi] at lin
      simp [Rmap,hs] at nw
      simp [Fmap,sF,Smap,sS,sR,whiteFold,b,nw,Rmap,hs,lin]
    · have hs : special n x = false := Bool.eq_false_iff.mpr (fun e => by
        rcases (special_iff' _).mp e with t|t
        · exact w t
        · exact b ((negBlack_iff _).mpr t))
      simp [Rmap,hs,cox] at nw
      simp [Fmap,sF,Smap,sS,sR,whiteFold,b,nw,Rmap,hs,cox,col_invol hn]

private theorem reverse_spec {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) {x : Vec n} (hx : x ∈ aPos n) :
    reverseRot n x ∈ aPos n ∧ Rmap n (reverseRot n x) = x := by
  classical
  obtain ⟨maps,inj⟩ := root_rotation hn bij
  let rot (a : ↥(aPos n)) : ↥(aPos n) := ⟨Rmap n a, maps a.property⟩
  have hi : Function.Injective rot := fun a b e => Subtype.ext (inj a.property b.property (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective.mp hi) ⟨x,hx⟩
  have e : Rmap n y.val = x := congrArg Subtype.val hy
  rw [← e, reverse_left hn bij y.property]
  exact ⟨y.property,rfl⟩

private theorem exchanged_composite {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) {x : Vec n} (hx : x ∈ aPos n) :
    whiteFold n (reverseRot n x) = Fmap n .S x ∧
    (if special n (-x) then (-1 : ℤ) else 1) * (if negativeBlack n (reverseRot n x) then 1 else -1) =
      sF n .S x := by
  obtain ⟨hy,eq⟩ := reverse_spec hn bij hx
  obtain ⟨hF,hs⟩ := exchanged_fold hn bij hy
  obtain hspecial := rot_special hn bij hy
  rw [eq] at hspecial
  constructor
  · simpa only [← hF,Fmap,eq]
  · rw [hspecial,← hs]
    simp only [sF,sR,eq]
    split <;> simp

private noncomputable def rotPerm {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) : Equiv.Perm ↥(aPos n) where
  toFun x := ⟨Rmap n x.val, (root_rotation hn bij).1 x.property⟩
  invFun x := ⟨reverseRot n x.val, (reverse_spec hn bij x.property).1⟩
  left_inv x := Subtype.ext (reverse_left hn bij x.property)
  right_inv x := Subtype.ext (reverse_spec hn bij x.property).2

private theorem perm_inverse_power {A : Type*} [Finite A] (p : Equiv.Perm A) (k : ℕ) :
    ∃ m : ℕ, (p⁻¹)^k = p^m := by
  have hpos : 0 < orderOf p := orderOf_pos p
  have e : p⁻¹ = p^(orderOf p-1) := by
    apply mul_left_cancel (a := p)
    rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  exact ⟨(orderOf p-1)*k,by rw [e,pow_mul]⟩

private theorem iter_rot {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) (k : ℕ) (x : ↥(aPos n)) :
    ((rotPerm hn bij ^ k) x).val = (Rmap n)^[k] x.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Function.iterate_succ_apply',← ih]; rfl

private theorem iter_reverse {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) (k : ℕ) (x : ↥(aPos n)) :
    (((rotPerm hn bij)⁻¹ ^ k) x).val = (reverseRot n)^[k] x.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Function.iterate_succ_apply',← ih]; rfl

private theorem exchange_iterates {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) :
    (∀ k, ∃ m, ∀ x ∈ aPos n, (reverseRot n)^[k] x = (Rmap n)^[m] x) ∧
    (∀ k, ∃ m, ∀ x ∈ aPos n, (Rmap n)^[k] x = (reverseRot n)^[m] x) := by
  constructor
  · intro k
    obtain ⟨m,he⟩ := perm_inverse_power (rotPerm hn bij) k
    exact ⟨m,fun x hx => by rw [← iter_reverse hn bij k ⟨x,hx⟩,he,iter_rot]⟩
  · intro k
    obtain ⟨m,he⟩ := perm_inverse_power (rotPerm hn bij)⁻¹ k
    rw [inv_inv] at he
    exact ⟨m,fun x hx => by rw [← iter_rot hn bij k ⟨x,hx⟩,he,iter_reverse]⟩

private theorem spAct_realVec {n : ℕ} (u : SPerm n) (x : Vec n) :
    spActR u (realVec x) = realVec (spAct u x) := by
  funext i
  cases s : u.2 i <;> simp [spActR, realVec, spAct, s]

private noncomputable def intSign (r : ℝ) : ℤ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

private theorem intSign_neg (r : ℝ) : intSign (-r) = -intSign r := by
  rcases lt_trichotomy r 0 with hr|rfl|hr <;> simp [intSign, *, not_lt_of_ge, le_of_lt]

private theorem intSign_eq_zero (r : ℝ) : intSign r = 0 ↔ r = 0 := by
  rcases lt_trichotomy r 0 with hr|rfl|hr <;> simp [intSign, *, ne_of_lt, ne_of_gt, not_lt_of_ge, le_of_lt]

private theorem no_fixed_real {n : ℕ} (u : SPerm n)
    (hz : ∀ v : Vec n, spAct u v = v → v = 0) (x : Fin n → ℝ) (hx : spActR u x = x) :
    x = 0 := by
  let v : Vec n := fun i => intSign (x i)
  have hv := hz v (by
    funext i
    have h := congrArg intSign (congrFun hx i)
    cases s : u.2 i <;> simpa [v, spActR, spAct, s, intSign_neg] using h)
  funext i
  exact (intSign_eq_zero _).mp (congrFun hv i)

private theorem spActR_sub {n : ℕ} (u : SPerm n) (x y : Fin n → ℝ) :
    spActR u (x-y) = spActR u x - spActR u y := by
  funext i
  simp [spActR, mul_sub]

theorem frame_unique {n : ℕ} (u : SPerm n)
    (hz : ∀ v : Vec n, spAct u v = v → v = 0) {x y : Fin n → ℝ}
    (h : x - spActR u x = y - spActR u y) : x = y := by
  apply sub_eq_zero.mp
  apply no_fixed_real u hz
  rw [spActR_sub]
  funext i
  have := congrFun h i
  simp only [Pi.sub_apply] at *
  linarith

private theorem spActR_smul {n : ℕ} (u : SPerm n) (t : ℝ) (x : Fin n → ℝ) :
    spActR u (t • x) = t • spActR u x := by
  funext i
  simp only [spActR,Pi.smul_apply,smul_eq_mul]
  ring

private theorem int_frame_solution {n : ℕ} (u : SPerm n) (t : ℝ) (x a : Vec n)
    (sg : ℤ) (ht : t * (sg : ℝ) = 1) (he : x - spAct u x = sg • a) :
    t • realVec x - spActR u (t • realVec x) = realVec a := by
  rw [spActR_smul, spAct_realVec]
  funext j
  have h : (x j : ℝ) - (spAct u x j : ℝ) = (sg : ℝ) * (a j : ℝ) := by
    exact_mod_cast congrFun he j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, realVec]
  rw [← mul_sub,h,← mul_assoc,ht,one_mul]

private theorem two_frame_solutions {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) (polys : POLYS)
    {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W} {φ : W → SPerm n}
    (hφ : IsSP n cs φ) (c : W) (hcox : ∀ x, spAct (φ c) x = cox n x)
    (E : PE) (hE : E ∈ polyElems n) :
    let a := realVec (Theta n E)
    let x := (1/2 : ℝ) • realVec (xtwo n E)
    let y := (-1/2 : ℝ) • realVec (cox n (xtwo n E))
    (x - spActR (φ c) x = a ∧ ∀ z, z-spActR (φ c) z = a → z=x) ∧
    (y - spActR (φ c⁻¹) y = a ∧ ∀ z, z-spActR (φ c⁻¹) z = a → z=y) := by
  dsimp only
  have e := (polys bij n hn).2.1 E hE
  have inv (x : Vec n) : spAct (φ c⁻¹) (cox n x) = x := by
    rw [← hcox, ← hφ.2,inv_mul_cancel,action_one hφ]
  have hinv (x : Vec n) : cox n (spAct (φ c⁻¹) x) = x := by
    rw [← hcox, ← hφ.2,mul_inv_cancel,action_one hφ]
  have hz : ∀ v, spAct (φ c) v = v → v = 0 := fun v h => (polys bij n hn).2.2 v ((hcox v).symm.trans h)
  have hzi : ∀ v, spAct (φ c⁻¹) v = v → v = 0 := by
    intro v hv
    apply (polys bij n hn).2.2 v
    simpa only [hv] using hinv v
  have a := int_frame_solution (φ c) (1/2) _ _ 2 (by norm_num) ((hcox _).symm ▸ e)
  have b := int_frame_solution (φ c⁻¹) (-1/2) (cox n (xtwo n E)) (Theta n E) (-2) (by norm_num) (by
    rw [inv, ← neg_sub, e, neg_smul])
  exact ⟨⟨a,fun _ h => frame_unique _ hz (h.trans a.symm)⟩,
         ⟨b,fun _ h => frame_unique _ hzi (h.trans b.symm)⟩⟩

private noncomputable def coordLinear (n : ℕ) : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := eR n
  map_add' := eR_add
  map_smul' := eR_smul

private theorem eR_bij {n : ℕ} (hn : 4 ≤ n) : Function.Bijective (eR n) := by
  let e := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n))
  have h : Function.Injective ((coordLinear n).comp e.symm.toLinearMap) :=
    (eR_inj hn).comp e.symm.injective
  have surj := (LinearMap.injective_iff_surjective (f := (coordLinear n).comp e.symm.toLinearMap)).mp h
  exact ⟨eR_inj hn, fun y => by obtain ⟨x, hx⟩ := surj y; exact ⟨e.symm x,hx⟩⟩

private noncomputable def eEquiv {n : ℕ} (hn : 4 ≤ n) : (Fin n →₀ ℝ) ≃ (Fin n → ℝ) :=
  Equiv.ofBijective (eR n) (eR_bij hn)

private noncomputable def liftVec {n : ℕ} (hn : 4 ≤ n) (x : Vec n) : Fin n →₀ ℝ :=
  (eEquiv hn).symm (realVec x)

private theorem eR_lift {n : ℕ} (hn : 4 ≤ n) (x : Vec n) : eR n (liftVec hn x) = realVec x :=
  (eEquiv hn).apply_symm_apply _

theorem lift_inj {n : ℕ} (hn : 4 ≤ n) : Function.Injective (liftVec hn) :=
  (eEquiv hn).symm.injective.comp realVec_inj

private theorem lift_simple {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : liftVec hn (alpha n i.val) = F16.simpleRoot i :=
  eR_inj hn ((eR_lift hn _).trans (eR_simple i).symm)

private theorem lift_neg {n : ℕ} (hn : 4 ≤ n) (x : Vec n) : liftVec hn (-x) = -liftVec hn x := by
  apply eR_inj hn
  rw [eR_neg, eR_lift, eR_lift]
  funext i
  simp [realVec]

private theorem representation_lift {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ)
    (hb : EBASIS) (w : W) (x : Vec n) :
    F16.CoxeterSystem.geometricRepresentation cs w (liftVec hn x) = liftVec hn (spAct (φ w) x) := by
  apply eR_inj hn
  rw [hb n hn W M cs hd φ hφ, eR_lift, spAct_realVec, eR_lift]

private noncomputable def vertexLift {n : ℕ} (hn : 4 ≤ n) (t : ℝ) (p : Vec n × Vec n) : F16.CPFVtx (Fin n) :=
  ⟨liftVec hn p.1,t • liftVec hn p.2⟩

private theorem vertexLift_inj {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (vertexLift hn t) := by
  intro x y h
  apply Prod.ext (lift_inj hn (congrArg F16.CPFVtx.root h))
  apply lift_inj hn
  have e : t • liftVec hn x.2 = t • liftVec hn y.2 := congrArg F16.CPFVtx.pt h
  simpa [smul_smul,ht] using congrArg (fun z : Fin n →₀ ℝ => t⁻¹ • z) e

private theorem lift_zsmul {n : ℕ} (hn : 4 ≤ n) (s : ℤ) (x : Vec n) :
    liftVec hn (s • x) = (s : ℝ) • liftVec hn x := by
  apply eR_inj hn
  rw [eR_lift,eR_smul,eR_lift]
  funext i
  simp [realVec,Pi.smul_apply,zsmul_eq_mul]

private theorem representation_scaled {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ)
    (hb : EBASIS) (w : W) (t : ℝ) (x : Vec n) :
    F16.CoxeterSystem.geometricRepresentation cs w (t • liftVec hn x) = t • liftVec hn (spAct (φ w) x) := by
  apply eR_inj hn
  rw [hb n hn W M cs hd φ hφ,eR_smul,eR_lift,spActR_smul,spAct_realVec,eR_smul,eR_lift]

private theorem frame_equation {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ) (hb : EBASIS)
    (c : W) (a x : Vec n) (t : ℝ) (v : Fin n →₀ ℝ)
    (sol : t • realVec x - spActR (φ c) (t • realVec x) = realVec a)
    (uniq : ∀ z, z-spActR (φ c) z = realVec a → z=t • realVec x) :
    v - F16.CoxeterSystem.geometricRepresentation cs c v = liftVec hn a ↔ v = t • liftVec hn x := by
  constructor
  · intro hv
    have he := congrArg (eR n) hv
    rw [eR_sub,hb n hn W M cs hd φ hφ,eR_lift] at he
    apply eR_inj hn
    rw [eR_smul,eR_lift]
    exact uniq _ he
  · rintro rfl
    apply eR_inj hn
    rw [eR_sub,hb n hn W M cs hd φ hφ,eR_smul,eR_lift,eR_lift]
    exact sol

private theorem product_orientation {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ) (hc : COXD)
    (b d : W) (hb : ∀ x, spAct (φ b) x = cCol n 0 x) (hd' : ∀ x, spAct (φ d) x = cCol n 1 x) :
    (∀ x, spAct (φ (b*d)) x = cox n x) ∧ d*b = (b*d)⁻¹ := by
  constructor
  · intro x; simp only [hφ.2, hb, hd', cox]
  · apply (image_realisation hn hd hφ hc).1
    apply spAct_faithful
    intro x
    apply spAct_inj (φ (b*d))
    conv_rhs => rw [← hφ.2,mul_inv_cancel,action_one hφ]
    simp only [hφ.2, hb, hd', col_invol hn]

private theorem point_transport {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ)
    (hb : EBASIS) (χ : F16.Bicolouring cs) (F : F16.Refl) (f : Fold) (w : W) (t : ℝ)
    (p : Vec n × Vec n) (hr : mapF χ F (liftVec hn p.1) = liftVec hn (Fmap n f p.1))
    (hs : signF χ F (liftVec hn p.1) = (sF n f p.1 : ℝ)) :
    (⟨mapF χ F (liftVec hn p.1), signF χ F (liftVec hn p.1) •
      F16.CoxeterSystem.geometricRepresentation cs w (t • liftVec hn p.2)⟩ : F16.CPFVtx (Fin n)) =
        vertexLift hn t (gAct n f (φ w) p) := by
  simp only [vertexLift,gAct,hr,hs,representation_scaled hn hd hφ hb,lift_zsmul]
  rw [smul_comm]

private theorem boundary_tests {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (rev : Bool)
    (hχ : ∀ i, χ.colour i = decide (col n i.val = (if rev then 1 else 0))) (x : Vec n) :
    ((∃ i, χ.colour i = false ∧ liftVec hn x = -F16.simpleRoot i) ↔
      (if rev then negativeBlack n x else negWhite n x) = true) ∧
    (((∃ i, χ.colour i = false ∧ liftVec hn x = F16.simpleRoot i) ∨
      ∃ i, χ.colour i = true ∧ liftVec hn x = -F16.simpleRoot i) ↔
        (if rev then special n (-x) else special n x) = true) := by
  have neg (i : Fin n) : liftVec hn x = -F16.simpleRoot i ↔ x = -alpha n i.val := by
    rw [← lift_simple hn,← lift_neg,(lift_inj hn).eq_iff]
  have pos (i : Fin n) : liftVec hn x = F16.simpleRoot i ↔ x = alpha n i.val := by
    rw [← lift_simple hn,(lift_inj hn).eq_iff]
  have c0 (i : Fin n) : col n i.val ≠ 0 ↔ col n i.val = 1 := by have := col_le_one n i.val; omega
  have c1 (i : Fin n) : col n i.val ≠ 1 ↔ col n i.val = 0 := by have := col_le_one n i.val; omega
  cases rev <;> simp [hχ,pos,neg,negWhite_iff',negBlack_iff,special_iff',c0,c1,
    neg_eq_iff_eq_neg,or_comm]

private theorem boundary_signs {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (rev : Bool)
    (hχ : ∀ i, χ.colour i = decide (col n i.val = (if rev then 1 else 0))) (x : Vec n) :
    sgS χ (liftVec hn x) = (if (if rev then negativeBlack n x else negWhite n x) then 1 else -1) ∧
    sgR χ (liftVec hn x) = (if (if rev then special n (-x) else special n x) then -1 else 1) := by
  obtain ⟨hw,hr⟩ := boundary_tests hn χ rev hχ x
  simp [sgS,sgR,hw,hr]

private theorem folding_lift {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) {W : Type} [Group W]
    {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (rev : Bool)
    (hχ : ∀ i, χ.colour i = decide (col n i.val = (if rev then 1 else 0)))
    (hr : ∀ x ∈ aPos n, F16.Rphi χ (liftVec hn x) = liftVec hn ((if rev then reverseRot n else Rmap n) x))
    (hs : ∀ x ∈ aPos n, F16.Sphi χ (liftVec hn x) = liftVec hn ((if rev then whiteFold n else Smap n) x))
    (F : F16.Refl) {x : Vec n} (hx : x ∈ aPos n) :
    let f := if rev then swapF F else toFold F
    mapF χ F (liftVec hn x) = liftVec hn (Fmap n f x) ∧ signF χ F (liftVec hn x) = (sF n f x : ℝ) := by
  have sgn := boundary_signs hn χ rev hχ
  cases rev
  · cases F
    · refine ⟨hs _ hx,?_⟩
      simpa [signF,toFold,sF,sS,Int.cast_ite] using (sgn x).1
    · have hy := (root_rotation hn bij).1 hx
      refine ⟨?_,?_⟩
      · simpa [mapF,toFold,Fmap,hr x hx,hs _ hy]
      · simp [signF,toFold,sF,sR,sS,hr x hx,(sgn x).2,(sgn (Rmap n x)).1,Int.cast_ite]
  · cases F
    · obtain ⟨ef,es⟩ := exchanged_fold hn bij hx
      refine ⟨?_,?_⟩
      · simpa [mapF,swapF,ef] using hs x hx
      · simpa [signF,swapF,es,Int.cast_ite] using (sgn x).1
    · have hy := (reverse_spec hn bij hx).1
      obtain ⟨ef,es⟩ := exchanged_composite hn bij hx
      refine ⟨?_,?_⟩
      · simpa [mapF,swapF,hr _ hx,hs _ hy,ef]
      · dsimp only [if_true,signF,swapF]
        rw [hr _ hx,(sgn x).2,(sgn _).1]
        exact_mod_cast es

private theorem dual_coef2 {n : ℕ} (i : Fin n) (x : Vec n) :
    (∑ j : Fin n, dualWeight n i.val j * x j) = coef2 n i.val x := by
  by_cases h : i.val+3 ≤ n
  · simp [dualWeight, coef2, h, Finset.mul_sum, ite_mul, mul_ite]
  · by_cases h' : i.val+2 = n
    · simp only [dualWeight, coef2, if_neg h, if_pos h', h', true_and,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> first | omega | ring
    · simp [dualWeight, coef2, h, h']

theorem coeff_eq {n : ℕ} (hn : 4 ≤ n) {v : Fin n →₀ ℝ} {x : Vec n}
    (h : eR n v = realVec x) (i : Fin n) : (coef2 n i.val x : ℝ) = 2 * v i := by
  rw [← dual_coef2, ← dual_eR hn v, h]
  push_cast
  rfl

private theorem coef2_pos {n : ℕ} {x : Vec n} (hx : x ∈ posRoots n) (i : Fin n) :
    0 ≤ coef2 n i.val x := by
  obtain ⟨⟨p,q,b⟩,hm,rfl⟩ := Finset.mem_image.mp hx
  have hpq : p.val < q.val := (Finset.mem_filter.mp hm).2
  rw [← dual_coef2]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Pi.add_apply, Pi.neg_apply,
    mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, dual_ev]
    <;> unfold dualWeight <;> split_ifs <;> omega

private theorem coeff_nonneg {n : ℕ} (hn : 4 ≤ n) {v : Fin n →₀ ℝ} {x : Vec n}
    (h : eR n v = realVec x) (hx : x ∈ posRoots n) (i : Fin n) : 0 ≤ v i := by
  have hi : (0 : ℝ) ≤ coef2 n i.val x := by exact_mod_cast coef2_pos hx i
  rw [coeff_eq hn h] at hi
  linarith

private theorem perm_pair {α : Type*} [DecidableEq α] {a b i j : α} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ p : Equiv.Perm α, p a = i ∧ p b = j := by
  let e := Equiv.swap a i
  have ha : e a = i := Equiv.swap_apply_left _ _
  have hb : e b ≠ i := fun h => hab (e.injective (ha.trans h.symm))
  refine ⟨e.trans (Equiv.swap (e b) j), ?_, ?_⟩
  · simp [ha, Equiv.swap_apply_of_ne_of_ne hb.symm hij]
  · simp

def unsigned {n : ℕ} (p : Equiv.Perm (Fin n)) : SPerm n := (p, fun _ => false)

private theorem even_unsigned {n : ℕ} (p : Equiv.Perm (Fin n)) : IsEven (unsigned p) := by
  simp [unsigned, IsEven]

private theorem act_unsigned {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Vec n) (j : Fin n) :
    spAct (unsigned p) x j = x (p.symm j) := by simp [unsigned, spAct]

private theorem ev_perm {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    ev n i.val (p.symm j) = ev n (p i).val j := by
  simp [ev, Fin.val_inj, Equiv.symm_apply_eq]

private theorem pos_is_simple_orbit {n : ℕ} (hn : 4 ≤ n) {x : Vec n} (hx : x ∈ posRoots n) :
    ∃ (k : Fin n) (p : Equiv.Perm (Fin n)), spAct (unsigned p) (alpha n k.val) = x := by
  obtain ⟨⟨i,j,b⟩,hm,rfl⟩ := Finset.mem_image.mp hx
  have hij : i < j := (Finset.mem_filter.mp hm).2
  let a : Fin n := ⟨n-2,by omega⟩
  let c : Fin n := ⟨n-1,by omega⟩
  obtain ⟨p, ha, hc⟩ := perm_pair (a := a) (b := c) (fun he => by
    have := congrArg Fin.val he; simp [a,c] at this; omega) hij.ne
  cases b
  · refine ⟨a, p, ?_⟩
    funext t
    rw [act_unsigned, alpha, if_pos (by dsimp [a]; omega)]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Bool.false_eq_true, if_false]
    change ev n a.val (p.symm t) - ev n (a.val+1) (p.symm t) = _
    rw [show a.val+1 = c.val by dsimp [a,c]; omega, ev_perm, ev_perm, ha, hc, sub_eq_add_neg] <;> rfl
  · refine ⟨c, p, ?_⟩
    funext t
    rw [act_unsigned, alpha, if_neg (by dsimp [c]; omega)]
    change ev n a.val (p.symm t) + ev n c.val (p.symm t) = _
    rw [ev_perm, ev_perm, ha, hc] <;> rfl

private theorem pos_two' {n : ℕ} (i j : Fin n) (hij : i < j) {t : ℤ} (ht : t = 1 ∨ t = -1) :
    DNM1Aux.two n i.val 1 j.val t ∈ posRoots n := by
  rcases ht with rfl|rfl
  · exact Finset.mem_image.mpr ⟨(i,j,true), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩, rfl⟩
  · refine Finset.mem_image.mpr ⟨(i,j,false), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,?_⟩
    simp [DNM1Aux.two, ← DNM1Aux.one_pos, DNM1Aux.one_neg]

private theorem two_polarity {n : ℕ} (i j : Fin n) (hij : i ≠ j) {s t : ℤ}
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    let x := DNM1Aux.two n i.val s j.val t
    x ∈ posRoots n ∨ -x ∈ posRoots n := by
  have ordered (p q : Fin n) (hpq : p < q) (a b : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
      DNM1Aux.two n p.val a q.val b ∈ posRoots n ∨ -DNM1Aux.two n p.val a q.val b ∈ posRoots n := by
    rcases ha with rfl|rfl
    · exact Or.inl (pos_two' p q hpq hb)
    · right
      rw [DNM1Aux.two_neg]
      apply pos_two' p q hpq
      omega
  dsimp only
  rcases lt_or_gt_of_ne hij with h|h
  · exact ordered i j h s t hs ht
  · rw [DNM1Aux.two_swap]
    exact ordered j i h t s ht hs

private theorem act_one {n : ℕ} (u : SPerm n) (i : Fin n) (s : ℤ) :
    spAct u (DNM1Aux.one n i.val s) =
      DNM1Aux.one n (u.1 i).val (if u.2 (u.1 i) then -s else s) := by
  funext j
  by_cases h : j = u.1 i
  · subst j
    cases ht : u.2 (u.1 i) <;> simp [spAct, DNM1Aux.one, ht]
  · simp [spAct, DNM1Aux.one, Fin.val_inj, Equiv.symm_apply_eq, h]

private theorem act_two_polarity {n : ℕ} (u : SPerm n) (i j : Fin n) (hij : i ≠ j) {s t : ℤ}
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) :
    let x := spAct u (DNM1Aux.two n i.val s j.val t)
    x ∈ posRoots n ∨ -x ∈ posRoots n := by
  have ha (a b : Vec n) : spAct u (a+b) = spAct u a + spAct u b := by
    funext k; simp [spAct, mul_add]
  simp only [DNM1Aux.two, ha, act_one]
  apply two_polarity (u.1 i) (u.1 j) (fun h => hij (u.1.injective h))
  all_goals split <;> omega

private theorem simple_polarity {n : ℕ} (hn : 4 ≤ n) (u : SPerm n) (k : Fin n) :
    let x := spAct u (alpha n k.val)
    x ∈ posRoots n ∨ -x ∈ posRoots n := by
  by_cases h : k.val+2 ≤ n
  · rw [DNM1Aux.chain_alpha h]
    apply act_two_polarity u k ⟨k.val+1,by omega⟩ _ (Or.inl rfl) (Or.inr rfl)
    exact fun he => by have := congrArg Fin.val he; simp at this
  · rw [show k.val=n-1 by omega, DNM1Aux.fork_alpha hn]
    apply act_two_polarity u ⟨n-2,by omega⟩ ⟨n-1,by omega⟩ _ (Or.inl rfl) (Or.inl rfl)
    exact fun he => by have := congrArg Fin.val he; dsimp at this; omega

private theorem pos_ne_zero {n : ℕ} {x : Vec n} (hx : x ∈ posRoots n) : x ≠ 0 := by
  obtain ⟨⟨i,j,b⟩,hm,rfl⟩ := Finset.mem_image.mp hx
  have hij : i ≠ j := ((Finset.mem_filter.mp hm).2 : i < j).ne
  intro h
  have := congrFun h i
  cases b <;> simp [ev,Fin.val_inj,hij] at this

private theorem lifted_pos_iff {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ)
    (hc : COXD) (hb : EBASIS) (v : Fin n →₀ ℝ) :
    ((∃ (w : W) (i : Fin n), v = F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) ∧
      (∀ i, 0 ≤ v i)) ↔ ∃ x ∈ posRoots n, v = liftVec hn x := by
  constructor
  · rintro ⟨⟨w,i,rfl⟩,hv⟩
    let x := spAct (φ w) (alpha n i.val)
    have he : F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i) = liftVec hn x := by
      rw [← lift_simple hn,representation_lift hn hd hφ hb]
    refine ⟨x,?_,he⟩
    rcases simple_polarity hn (φ w) i with h|h
    · exact h
    · rw [he] at hv
      have hneg : ∀ j, 0 ≤ (-liftVec hn x) j := by
        rw [← lift_neg]
        exact coeff_nonneg hn (eR_lift hn (-x)) h
      have hz : liftVec hn (-x) = 0 := by
        rw [lift_neg]
        ext j
        have hn' := hneg j
        change 0 ≤ -(liftVec hn x) j at hn'
        change -(liftVec hn x) j = 0
        linarith [hv j]
      exact False.elim (pos_ne_zero h (realVec_inj (by
        rw [← eR_lift hn (-x),hz]
        funext j
        simp [eR,realVec])))
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,p,he⟩ := pos_is_simple_orbit hn hx
    obtain ⟨w,hw⟩ := ((image_realisation hn hd hφ hc).2 _).mp (even_unsigned p)
    refine ⟨⟨w,i,?_⟩,coeff_nonneg hn (eR_lift hn _) hx⟩
    rw [← lift_simple hn,representation_lift hn hd hφ hb,hw,he]

private noncomputable def rootVertex {n : ℕ} (hn : 4 ≤ n) (E : PE) := liftVec hn (Theta n E)

private theorem gamma_transport {n : ℕ} (hn : 4 ≤ n) (bij : BIJ)
    (roots : Finset (Fin n →₀ ℝ)) (compat : (Fin n →₀ ℝ) → (Fin n →₀ ℝ) → Prop)
    (hr : ∀ v, v ∈ roots ↔ ∃ x ∈ aPos n, v = liftVec hn x)
    (hc : ∀ x ∈ aPos n, ∀ y ∈ aPos n, compat (liftVec hn x) (liftVec hn y) ↔ fzCompat n x y)
    (s : Finset (Fin n →₀ ℝ)) :
    (s ⊆ roots ∧ (∀ a ∈ s, ∀ b ∈ s, a ≠ b → compat a b)) ↔
      ∃ f : Finset PE, f ⊆ polyElems n ∧ IsCompat n f ∧ s = f.image (rootVertex hn) := by
  classical
  obtain ⟨onto,inj,_⟩ := bij n hn
  have root {e : PE} (he : e ∈ polyElems n) : Theta n e ∈ aPos n := by
    rw [← onto]; exact Finset.mem_image_of_mem _ he
  have injv : Set.InjOn (rootVertex hn) ↑(polyElems n) :=
    fun _ ha _ hb e => inj ha hb (lift_inj hn e)
  constructor
  · rintro ⟨hsub,hpair⟩
    let f := (polyElems n).filter fun E => rootVertex hn E ∈ s
    refine ⟨f,Finset.filter_subset _ _,?_,?_⟩
    · intro e he d hd hne
      obtain ⟨ep,es⟩ := Finset.mem_filter.mp he
      obtain ⟨dp,ds⟩ := Finset.mem_filter.mp hd
      exact (hc _ (root ep) _ (root dp)).mp (hpair _ es _ ds (fun eq => hne (injv ep dp eq)))
    · ext v
      constructor
      · intro hv
        obtain ⟨x,hx,rfl⟩ := (hr v).mp (hsub hv)
        rw [← onto] at hx
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,hv⟩)
      · rintro h
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp he).2
  · rintro ⟨f,hf,cf,rfl⟩
    constructor
    · intro a ha
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      exact (hr _).mpr ⟨_,root (hf he),rfl⟩
    · intro a ha b hb hab
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
      exact (hc _ (root (hf he)) _ (root (hf hd))).mpr (cf _ he _ hd (fun eq => hab (congrArg _ eq)))

private theorem iter_lift {n : ℕ} (hn : 4 ≤ n) (R : Vec n → Vec n)
    (r : (Fin n →₀ ℝ) → (Fin n →₀ ℝ)) (maps : ∀ x ∈ aPos n, R x ∈ aPos n)
    (h : ∀ x ∈ aPos n, r (liftVec hn x) = liftVec hn (R x)) (k : ℕ) {x : Vec n} (hx : x ∈ aPos n) :
    r^[k] (liftVec hn x) = liftVec hn (R^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h x hx,ih (maps x hx)]

private theorem compatibility_lift {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) (rev : Bool)
    (r : (Fin n →₀ ℝ) → (Fin n →₀ ℝ))
    (h : ∀ x ∈ aPos n, r (liftVec hn x) = liftVec hn ((if rev then reverseRot n else Rmap n) x))
    {x y : Vec n} (hx : x ∈ aPos n) (hy : y ∈ aPos n) :
    (∃ k : ℕ, ∃ i : Fin n, r^[k] (liftVec hn x) = -F16.simpleRoot i ∧
      (r^[k] (liftVec hn y)) i = 0) ↔ fzCompat n x y := by
  let R := if rev then reverseRot n else Rmap n
  have maps (z : Vec n) (hz : z ∈ aPos n) : R z ∈ aPos n := by
    cases rev
    · exact (root_rotation hn bij).1 hz
    · exact (reverse_spec hn bij hz).1
  have step (z : Vec n) (hz : z ∈ aPos n) (k : ℕ) :
      r^[k] (liftVec hn z) = liftVec hn (R^[k] z) := iter_lift hn R r maps h k hz
  have neg (v : Vec n) (i : Fin n) : liftVec hn v = -F16.simpleRoot i ↔ v = -alpha n i.val := by
    rw [← lift_simple hn,← lift_neg,(lift_inj hn).eq_iff]
  have zero (v : Vec n) (i : Fin n) : (liftVec hn v) i = 0 ↔ coef2 n i.val v = 0 := by
    have e := coeff_eq hn (eR_lift hn v) i
    constructor
    · intro q
      rw [q,mul_zero] at e
      exact_mod_cast e
    · intro q
      rw [q] at e
      push_cast at e
      linarith
  have steps :
      (∀ k, ∃ m, ∀ z ∈ aPos n, R^[k] z = (Rmap n)^[m] z) ∧
      (∀ k, ∃ m, ∀ z ∈ aPos n, (Rmap n)^[k] z = R^[m] z) := by
    cases rev
    · exact ⟨fun k => ⟨k,fun _ _ => rfl⟩,fun k => ⟨k,fun _ _ => rfl⟩⟩
    · exact exchange_iterates hn bij
  simp only [step x hx,step y hy,neg,zero]
  constructor
  · rintro ⟨k,i,a,b⟩
    obtain ⟨m,e⟩ := steps.1 k
    exact ⟨m,i.val,i.isLt,(e x hx).symm.trans a,by rwa [← e y hy]⟩
  · rintro ⟨k,i,hi,a,b⟩
    obtain ⟨m,e⟩ := steps.2 k
    exact ⟨m,⟨i,hi⟩,(e x hx).symm.trans a,by rwa [← e y hy]⟩

private theorem face_image_iff {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ) (hc : COXD)
    (t : ℝ) (shift : W) (gamma : Finset (Finset (Fin n →₀ ℝ)))
    (hgamma : ∀ s, s ∈ gamma ↔ ∃ f, f ⊆ polyElems n ∧ IsCompat n f ∧ s = f.image (rootVertex hn))
    (vtx : W → (Fin n →₀ ℝ) → F16.CPFVtx (Fin n))
    (hframe : ∀ w E, E ∈ polyElems n → vtx w (rootVertex hn E) =
      vertexLift hn t (Theta n E,spAct (φ (w*shift)) (xtwo n E)))
    (s : Finset (F16.CPFVtx (Fin n))) :
    (∃ (w : W) (p : Finset (Fin n →₀ ℝ)), p ∈ gamma ∧ s = p.image (vtx w)) ↔
      ∃ p, IsFace n p ∧ p.image (vertexLift hn t) = s := by
  classical
  have he (w : W) (f : Finset PE) (hf : f ⊆ polyElems n) :
      (f.image (rootVertex hn)).image (vtx w) = (sigma n f (φ (w*shift))).image (vertexLift hn t) := by
    simp only [sigma, Finset.image_image]
    exact Finset.image_congr (fun E he => hframe w E (hf he))
  constructor
  · rintro ⟨w,p,hp,rfl⟩
    obtain ⟨f,hf,cf,rfl⟩ := (hgamma p).mp hp
    exact ⟨_,⟨f,hf,cf,_,even_realisation hn hd hφ hc _,rfl⟩,(he w f hf).symm⟩
  · rintro ⟨_,⟨f,hf,cf,u,hu,rfl⟩,rfl⟩
    obtain ⟨w,rfl⟩ := ((image_realisation hn hd hφ hc).2 u).mp hu
    refine ⟨w*shift⁻¹,_,(hgamma _).mpr ⟨f,hf,cf,rfl⟩,?_⟩
    rw [he _ _ hf]
    simp

private theorem subset_image_iff {V U : Type*} [DecidableEq V] [DecidableEq U]
    {f : V → U} (hi : Function.Injective f) (s t : Finset V) :
    s.image f ⊆ t.image f ↔ s ⊆ t := by
  constructor
  · intro h x hx
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem f hx))
    simpa only [hi e] using hz
  · exact fun h => Finset.image_mono f h

private theorem image_finset_inj {V U : Type*} [DecidableEq V] [DecidableEq U]
    {f : V → U} (hi : Function.Injective f) : Function.Injective (Finset.image f) := by
  intro s t h
  exact Finset.Subset.antisymm ((subset_image_iff hi s t).mp h.le) ((subset_image_iff hi t s).mp h.ge)

private theorem fixed_image_iff {V U : Type*} [DecidableEq V] [DecidableEq U]
    {f : V → U} (hi : Function.Injective f) (T : V → V) (T' : U → U) (s : Finset V)
    (hc : ∀ x ∈ s, T' (f x) = f (T x)) :
    (s.image f).image T' = s.image f ↔ s.image T = s := by
  have h : (s.image f).image T' = (s.image T).image f := by
    simp only [Finset.image_image]
    exact Finset.image_congr hc
  rw [h, (image_finset_inj hi).eq_iff]

private def MinimalFixed {V : Type*} [DecidableEq V] (Y : Finset (Finset V)) (T : V → V)
    (s : Finset V) : Prop :=
  s ∈ Y ∧ s.Nonempty ∧ s.image T = s ∧ ∀ t ∈ Y, t ⊆ s → t.Nonempty → t.image T = t → t = s

private theorem minimalFixed_image {V U : Type*} [DecidableEq V] [DecidableEq U]
    {Y : Finset (Finset V)} {f : V → U} (hi : Function.Injective f) (T : V → V) (T' : U → U)
    (hc : ∀ s ∈ Y, ∀ x ∈ s, T' (f x) = f (T x)) (s : Finset V) :
    MinimalFixed (Y.image (Finset.image f)) T' (s.image f) ↔ MinimalFixed Y T s := by
  have mem (t : Finset V) : t.image f ∈ Y.image (Finset.image f) ↔ t ∈ Y := by
    simp [(image_finset_inj hi).eq_iff]
  constructor
  · rintro ⟨hs,hn,hfix,hmin⟩
    have hsy := (mem s).mp hs
    refine ⟨hsy, Finset.image_nonempty.mp hn, (fixed_image_iff hi T T' s (hc s hsy)).mp hfix, ?_⟩
    intro t ht hts hne htf
    exact image_finset_inj hi (hmin _ ((mem t).mpr ht) (Finset.image_mono f hts)
      (Finset.image_nonempty.mpr hne) ((fixed_image_iff hi T T' t (hc t ht)).mpr htf))
  · rintro ⟨hs,hn,hfix,hmin⟩
    refine ⟨(mem s).mpr hs, Finset.image_nonempty.mpr hn, (fixed_image_iff hi T T' s (hc s hs)).mpr hfix, ?_⟩
    intro t ht hts hne htf
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    exact congrArg (Finset.image f) (hmin r hr ((subset_image_iff hi r s).mp hts)
      (Finset.image_nonempty.mp hne) ((fixed_image_iff hi T T' r (hc r hr)).mp htf))

private theorem powerset_filter_image {V U : Type*} [DecidableEq V] [DecidableEq U]
    (f : V → U) (s : Finset V) (P : Finset V → Prop) (Q : Finset U → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ t, Q (t.image f) ↔ P t) :
    (s.image f).powerset.filter Q = (s.powerset.filter P).image (Finset.image f) := by
  classical
  ext u
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hu,hq⟩
    let t := s.filter fun x => f x ∈ u
    have he : t.image f = u := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter,t]
      constructor
      · rintro ⟨x,⟨_, hx⟩,rfl⟩
        exact hx
      · intro hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hu hy)
        exact ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨t,⟨Finset.filter_subset _ _,(h t).mp (he.symm ▸ hq)⟩,he⟩
  · rintro ⟨t,⟨ht,hp⟩,rfl⟩
    exact ⟨Finset.image_mono f ht,(h t).mpr hp⟩

private theorem biUnion_mapped {A B V U : Type*} [DecidableEq B] [DecidableEq V] [DecidableEq U]
    (f : V → U) (g : A → B) (a : A → Finset V) (b : B → Finset U)
    (h : ∀ i, b (g i) = (a i).image f) (s : Finset A) :
    (s.image g).biUnion b = (s.biUnion a).image f := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,hy⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (h i ▸ hy)
    exact ⟨x,⟨i,hi,hx⟩,rfl⟩
  · rintro ⟨x,⟨i,hi,hx⟩,rfl⟩
    exact ⟨g i,⟨i,hi,rfl⟩,(h i).symm ▸ Finset.mem_image_of_mem f hx⟩

private theorem mem_atoms_fixed {A : Type*} [LinearOrder A] (K : Finset (Finset A)) (g : A → A) (s : Finset A) :
    s ∈ F16.atoms K g ↔ MinimalFixed K g s := by simp [F16.atoms,MinimalFixed]

private theorem atoms_image {V U : Type*} [DecidableEq V] [LinearOrder U]
    {Y A : Finset (Finset V)} {f : V → U} (hi : Function.Injective f) (T : V → V) (T' : U → U)
    (hc : ∀ s ∈ Y, ∀ x ∈ s, T' (f x) = f (T x))
    (ha : ∀ s, s ∈ A ↔ MinimalFixed Y T s) :
    F16.atoms (Y.image (Finset.image f)) T' = A.image (Finset.image f) := by
  ext u
  rw [mem_atoms_fixed]
  constructor
  · intro hmin
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hmin.1
    exact Finset.mem_image_of_mem _ ((ha s).mpr ((minimalFixed_image hi T T' hc s).mp hmin))
  · intro hu
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    exact (minimalFixed_image hi T T' hc s).mpr ((ha s).mp hs)

private def atomEmbed {n : ℕ} {V : Type*} [LinearOrder V] (f : Vec n × Vec n → V) (s : AtomC n) :
    F16.AtomOf V := ⟨s.val.image f⟩

private theorem atomEmbed_inj {n : ℕ} {V : Type*} [LinearOrder V] {f : Vec n × Vec n → V}
    (hf : Function.Injective f) : Function.Injective (atomEmbed f) := by
  rintro ⟨a⟩ ⟨b⟩ eq
  exact congrArg AtomC.mk (image_finset_inj hf (congrArg F16.AtomOf.val eq))

private theorem orbitC_image {n : ℕ} {V : Type} [LinearOrder V] {f : Vec n × Vec n → V}
    (hf : Function.Injective f) (F : Fold) (w : SPerm n) (T : V → V)
    (hc : ∀ s ∈ cpfC n, ∀ x ∈ s, T (f x) = f (gAct n F w x)) :
    F16.orbitC ((cpfC n).image (Finset.image f)) T = (Kc n F w).image (Finset.image (atomEmbed f)) := by
  classical
  let A := (gAtoms n F w).map ⟨AtomC.mk, fun _ _ h => AtomC.mk.inj h⟩
  have eqAtoms : F16.atoms ((cpfC n).image (Finset.image f)) T = (gAtoms n F w).image (Finset.image f) :=
    atoms_image hf _ _ hc (fun s => Finset.mem_filter)
  have wrap :
      ((gAtoms n F w).image (Finset.image f)).map (F16.AtomOf.emb V) =
        A.image (atomEmbed f) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨AtomC.mk s,Finset.mem_map.mpr ⟨s,hs,rfl⟩,rfl⟩
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_map.mpr ⟨_,Finset.mem_image_of_mem _ hs,rfl⟩
  unfold F16.orbitC
  rw [eqAtoms,wrap]
  apply powerset_filter_image
  intro t
  rw [biUnion_mapped f (atomEmbed f) AtomC.val F16.AtomOf.val (fun _ => rfl)]
  simp [(image_finset_inj hf).eq_iff]

private theorem verts_image {A B : Type*} [LinearOrder A] [LinearOrder B] (Y : Finset (Finset A)) (f : A → B)
    (hf : Function.Injective f) : F16.verts (Y.image (Finset.image f)) = (F16.verts Y).image f := by
  classical
  have single (x : A) : ({f x} : Finset B) ∈ Y.image (Finset.image f) ↔ ({x} : Finset A) ∈ Y := by
    rw [show ({f x} : Finset B) = ({x} : Finset A).image f by simp]
    exact (image_finset_inj hf).mem_finset_image
  ext b
  have hunion := biUnion_mapped f (Finset.image f) id id (fun _ => rfl) Y
  constructor
  · intro hb
    obtain ⟨hu,hs⟩ := Finset.mem_filter.mp hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hunion ▸ hu : b ∈ (Y.biUnion id).image f)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,(single x).mp hs⟩)
  · intro hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hu,hs⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hunion.symm ▸ Finset.mem_image_of_mem f hu,(single x).mpr hs⟩

private noncomputable def vertsEquiv {A B : Type*} [LinearOrder A] [LinearOrder B] (Y : Finset (Finset A))
    (f : A → B) (hf : Function.Injective f) : ↥(F16.verts Y) ≃ ↥(F16.verts (Y.image (Finset.image f))) :=
  Equiv.ofBijective (fun a => ⟨f a.val,by rw [verts_image Y f hf]; exact Finset.mem_image_of_mem _ a.property⟩)
    ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)),fun b => by
      have hb : b.val ∈ (F16.verts Y).image f := (verts_image Y f hf) ▸ b.property
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hb
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩

private theorem vertsEquiv_inverse {A B : Type*} [LinearOrder A] [LinearOrder B] (Y : Finset (Finset A))
    (f : A → B) (hf : Function.Injective f) (b : ↥(F16.verts (Y.image (Finset.image f)))) :
    f (((vertsEquiv Y f hf).symm b).val) = b.val :=
  congrArg Subtype.val ((vertsEquiv Y f hf).apply_symm_apply b)

private theorem image_faces_correspond {A B : Type*} [LinearOrder A] [LinearOrder B] (Y : Finset (Finset A))
    (f : A → B) (hf : Function.Injective f) (s : Finset ↥(F16.verts (Y.image (Finset.image f)))) :
    s.image Subtype.val ∈ Y.image (Finset.image f) ↔
      s.image (fun b => ((vertsEquiv Y f hf).symm b).val) ∈ Y := by
  classical
  let q := fun b : ↥(F16.verts (Y.image (Finset.image f))) => ((vertsEquiv Y f hf).symm b).val
  have eq : (s.image q).image f = s.image Subtype.val := by
    rw [Finset.image_image]
    exact Finset.image_congr fun b _ => vertsEquiv_inverse Y f hf b
  rw [← eq]
  simp [(image_finset_inj hf).eq_iff,q]

private theorem image_simpIso {A B : Type} [LinearOrder A] [LinearOrder B] (Y : Finset (Finset A))
    (f : A → B) (hf : Function.Injective f) (hY : ∀ t ∈ Y, t ⊆ F16.verts Y) :
    F16.SimpIso (Y.image (Finset.image f)) Y := by
  let e := (vertsEquiv Y f hf).symm
  refine ⟨e, ?_, hY, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [verts_image Y f hf]
    exact Finset.image_subset_image (hY t ht)
  · intro s
    have key1 : s.map (Function.Embedding.subtype (· ∈ F16.verts (Y.image (Finset.image f)))) =
        s.image Subtype.val := by
      rw [Finset.map_eq_image]
      rfl
    have key2 : (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ F16.verts Y)) =
        s.image (fun b => ((vertsEquiv Y f hf).symm b).val) := by
      rw [Finset.map_map, Finset.map_eq_image]
      rfl
    rw [key1, key2]
    exact image_faces_correspond Y f hf s

private theorem Kc_faces_in_verts {n : ℕ} (F : Fold) (w : SPerm n) :
    ∀ t ∈ Kc n F w, t ⊆ F16.verts (Kc n F w) := by
  intro t ht a ha
  have hsub : t ⊆ (gAtoms n F w).map ⟨AtomC.mk, fun _ _ h => AtomC.mk.inj h⟩ :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have hatom : a ∈ (gAtoms n F w).map ⟨AtomC.mk, fun _ _ h => AtomC.mk.inj h⟩ := hsub ha
  have hsingle : ({a} : Finset (AtomC n)) ∈ Kc n F w := by
    unfold Kc
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff, Finset.singleton_biUnion]
    refine ⟨hatom, ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hatom
    exact (Finset.mem_filter.mp hs).1
  unfold F16.verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨t, ht, ha⟩, hsingle⟩

private theorem model_iso {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] [Finite W]
    {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (F : F16.Refl) (f : Fold) (w : W) (u : SPerm n) {t : ℝ} (ht : t ≠ 0)
    (faces : F16.cpf cs χ = (cpfC n).image (Finset.image (vertexLift hn t)))
    (maps : ∀ s ∈ cpfC n, ∀ p ∈ s,
      F16.Tmap χ F w (vertexLift hn t p) = vertexLift hn t (gAct n f u p)) :
    F16.SimpIso (F16.Kfw cs χ F w) (Kc n f u) := by
  rw [F16.Kfw,faces,orbitC_image (vertexLift_inj hn ht) f u _ maps]
  exact image_simpIso _ _ (atomEmbed_inj (vertexLift_inj hn ht)) (Kc_faces_in_verts f u)

private theorem maps_of_faces {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] [Finite W]
    {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W} (hd : IsTypeD n M)
    {φ : W → SPerm n} (hφ : IsSP n cs φ) (hc : COXD) (hb : EBASIS) (hv : VEC)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (f : Fold) (w : W) (t : ℝ)
    (hbox : ∀ s, s ∈ cpfC n ↔ IsFace n s)
    (faces : F16.cpf cs χ = (cpfC n).image (Finset.image (vertexLift hn t)))
    (folds : ∀ E ∈ polyElems n, mapF χ F (rootVertex hn E) = liftVec hn (Fmap n f (Theta n E)) ∧
      signF χ F (rootVertex hn E) = (sF n f (Theta n E) : ℝ))
    (s : Finset (Vec n × Vec n)) (hs : s ∈ cpfC n) (p : Vec n × Vec n) (hp : p ∈ s) :
    F16.Tmap χ F w (vertexLift hn t p) = vertexLift hn t (gAct n f (φ w) p) := by
  obtain ⟨d,hde,cd,u,eu,rfl⟩ := (hbox s).mp hs
  obtain ⟨z,rfl⟩ := ((image_realisation hn hd hφ hc).2 u).mp eu
  obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨ef,es⟩ := folds E (hde he)
  let s' := sigma n d (φ (w*z))
  have hs' : s' ∈ cpfC n := (hbox s').mpr ⟨d,hde,cd,_,even_realisation hn hd hφ hc _,rfl⟩
  have hs'' : s'.image (vertexLift hn t) ∈ F16.cpf cs χ := faces.symm ▸ Finset.mem_image_of_mem _ hs'
  let x := spAct (φ z) (xtwo n E)
  let v : F16.CPFVtx (Fin n) := ⟨rootVertex hn E,F16.CoxeterSystem.geometricRepresentation cs w (t • liftVec hn x)⟩
  have mem : v ∈ s'.image (vertexLift hn t) := by
    have eq : vertexLift hn t (Theta n E,spAct (φ (w*z)) (xtwo n E)) = v := by
      simp [vertexLift,v,x,rootVertex,hφ.2,representation_scaled hn hd hφ hb]
    exact eq ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ he)
  change F16.Fx χ F v = _
  rw [hv n hn W M cs hd χ F _ hs'' v mem]
  exact point_transport hn hd hφ hb χ F f w t (Theta n E,x) ef es

private theorem iso_colour_of_data {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] [Finite W]
    {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W} (hd : IsTypeD n M)
    {φ : W → SPerm n} (hφ : IsSP n cs φ) (bij : BIJ) (pol : POLYS) (td : TRANSDIM)
    (hc : COXD) (hb : EBASIS) (hv : VEC) (χ : F16.Bicolouring cs) (rev : Bool)
    (hχ : ∀ i, χ.colour i = decide (col n i.val = (if rev then 1 else 0)))
    (hr : ∀ x ∈ aPos n, F16.Rphi χ (liftVec hn x) = liftVec hn ((if rev then reverseRot n else Rmap n) x))
    (hs : ∀ x ∈ aPos n, F16.Sphi χ (liftVec hn x) = liftVec hn ((if rev then whiteFold n else Smap n) x))
    (faces : F16.cpf cs χ =
      (cpfC n).image (Finset.image (vertexLift hn (if rev then (-1/2 : ℝ) else 1/2))))
    (F : F16.Refl) (w : W) :
    F16.SimpIso (F16.Kfw cs χ F w) (Kc n (if rev then swapF F else toFold F) (φ w)) := by
  let f := if rev then swapF F else toFold F
  let t : ℝ := if rev then -1/2 else 1/2
  have ht : t ≠ 0 := by cases rev <;> norm_num [t]
  have hbox := (td bij pol n hn f (φ w) (even_realisation hn hd hφ hc w)).1
  apply model_iso hn χ F f w (φ w) ht faces
  apply maps_of_faces hn hd hφ hc hb hv χ F f w t hbox faces
  intro E hE
  have he : Theta n E ∈ aPos n := (bij n hn).1 ▸ Finset.mem_image_of_mem _ hE
  exact folding_lift hn bij χ rev hχ hr hs F he

private theorem noncomm_word {A G : Type} [DecidableEq A] [Group G] (g : A → G) (l : List A)
    (hl : l.Nodup) (comm : Set.Pairwise (↑l.toFinset) (fun a b => Commute (g a) (g b))) :
    l.toFinset.noncommProd g comm = (l.map g).prod :=
  Finset.noncommProd_toFinset l g comm hl

theorem colour_product {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} {φ : W → SPerm n} (hφ : IsSP n cs φ) (χ : F16.Bicolouring cs)
    (b : Bool) (k : ℕ) (h : ∀ i : Fin n, χ.colour i = b ↔ col n i.val = k) (x : Vec n) :
    spAct (φ (χ.prod b)) x = cCol n k x := by
  classical
  let nodes : List (Fin n) := (List.range n).attach.map fun i => ⟨i.val,List.mem_range.mp i.property⟩
  have allval : nodes.map Fin.val = List.range n := by simp [nodes,List.map_map,Function.comp_def]
  let word := nodes.filter fun i => decide (col n i.val=k)
  have hmap (l : List (Fin n)) :
      (l.filter (fun i => decide (col n i.val=k))).map Fin.val =
        (l.map Fin.val).filter (fun i => decide (col n i=k)) := by
    induction l with
    | nil => rfl
    | cons i l ih => by_cases eq : col n i.val=k <;> simp [eq,ih]
  have vals : word.map Fin.val = (List.range n).filter (fun i => decide (col n i=k)) := by
    change (nodes.filter _).map Fin.val = _
    rw [hmap,allval]
  have nodup : word.Nodup := by
    have nr : (List.range n).Nodup := List.nodup_range
    have q : (word.map Fin.val).Nodup := by rw [vals]; exact nr.filter _
    exact List.Nodup.of_map _ q
  have ns (i : Fin n) : i ∈ nodes := by
    have q : i.val ∈ nodes.map Fin.val := allval ▸ List.mem_range.mpr i.isLt
    obtain ⟨j,hj,e⟩ := List.mem_map.mp q
    exact (Fin.ext e : j=i) ▸ hj
  have members (i : Fin n) : i ∈ word.toFinset ↔ χ.colour i = b := by simp [word,ns,h i]
  have setEq : (Finset.univ.filter fun i => χ.colour i = b) = word.toFinset := by ext i; simp [members]
  have comm : Set.Pairwise (↑word.toFinset) (fun i j => Commute (cs.simple i) (cs.simple j)) :=
    fun i hi j hj _ => χ.comm i j (((members i).mp hi).trans ((members j).mp hj).symm)
  have eq : χ.prod b = (word.map cs.simple).prod := by
    unfold F16.Bicolouring.prod
    simpa only [setEq] using noncomm_word cs.simple word nodup comm
  rw [eq,word_colour hφ k word vals]

private theorem root_maps {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ)
    (hb : EBASIS) (χ : F16.Bicolouring cs) (rev : Bool)
    (hχ : ∀ i, χ.colour i = decide (col n i.val = (if rev then 1 else 0)))
    (hB : ∀ x, spAct (φ (χ.prod true)) x = cCol n (if rev then 1 else 0) x)
    (hW : ∀ x, spAct (φ (χ.prod false)) x = cCol n (if rev then 0 else 1) x)
    (x : Vec n) :
    F16.Rphi χ (liftVec hn x) = liftVec hn ((if rev then reverseRot n else Rmap n) x) ∧
    F16.Sphi χ (liftVec hn x) = liftVec hn ((if rev then whiteFold n else Smap n) x) := by
  classical
  obtain ⟨white,specialTest⟩ := boundary_tests hn χ rev hχ x
  constructor
  · have hgeom := representation_lift hn hd hφ hb (χ.prod true * χ.prod false) x
    rw [hφ.2,hB,hW] at hgeom
    have eq : F16.Rphi χ (liftVec hn x) =
        (if (if rev then special n (-x) else special n x) then -liftVec hn x else
          liftVec hn (cCol n (if rev then 1 else 0) (cCol n (if rev then 0 else 1) x))) := by
      unfold F16.Rphi
      rw [hgeom]
      by_cases hA : ∃ i, χ.colour i = false ∧ liftVec hn x = F16.simpleRoot i
      · rw [if_pos hA, if_pos (specialTest.mp (Or.inl hA))]
      · rw [if_neg hA]
        by_cases hB' : ∃ i, χ.colour i = true ∧ liftVec hn x = -F16.simpleRoot i
        · rw [if_pos hB', if_pos (specialTest.mp (Or.inr hB'))]
        · rw [if_neg hB', if_neg (fun h => (specialTest.mpr h).elim hA hB')]
    rw [eq]
    cases rev
    · rcases Bool.eq_false_or_eq_true (special n x) with h | h
      · simp [h, Rmap, cox, lift_neg]
      · simp [h, Rmap, cox]
    · rcases Bool.eq_false_or_eq_true (special n (-x)) with h | h
      · simp [h, reverseRot, lift_neg]
      · simp [h, reverseRot]
  · have flip (i : Fin n) (hi : χ.colour i = true)
        (he : liftVec hn x = F16.simpleRoot i ∨ liftVec hn x = -F16.simpleRoot i) :
        cCol n (if rev then 1 else 0) x = -x := by
      have hc : col n i.val = (if rev then 1 else 0) := by simpa only [hχ,decide_eq_true_eq] using hi
      have lin := colour_flips_simple hn i
      rw [hc] at lin
      rw [← lift_simple hn i,← lift_neg] at he
      rcases he with e|e <;> have ex := lift_inj hn e <;> rw [ex] <;> simp only [col_neg,lin]
    have eq : F16.Sphi χ (liftVec hn x) =
        (if (if rev then negativeBlack n x else negWhite n x) then liftVec hn x else
          liftVec hn (cCol n (if rev then 1 else 0) x)) := by
      unfold F16.Sphi
      simp only [← white, representation_lift hn hd hφ hb, hB]
      by_cases a : ∃ i, χ.colour i = false ∧ liftVec hn x = -F16.simpleRoot i
      · simp only [if_pos a]
      · simp only [if_neg a]
        split
        · rename_i he
          obtain ⟨i,hi,e⟩ := he
          simp [flip i hi e,lift_neg]
        · rfl
    rw [eq]
    cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,whiteFold,Smap]
      <;> split <;> rfl

private theorem apos_lift {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] [Finite W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ)
    (hc : COXD) (hb : EBASIS) (v : Fin n →₀ ℝ) :
    v ∈ F16.aPos cs ↔ ∃ x ∈ aPos n, v = liftVec hn x := by
  classical
  simp only [F16.aPos,Finset.mem_union,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,Prod.exists]
  constructor
  · rintro (⟨⟨w,i,e⟩,hp⟩|⟨i,rfl⟩)
    · obtain ⟨x,hx,he⟩ := (lifted_pos_iff hn hd hφ hc hb v).mp ⟨⟨w,i,e.symm⟩,hp⟩
      exact ⟨x,Finset.mem_union_left _ hx,he⟩
    · exact ⟨_,DNM1Aux.neg_simple i.isLt,by rw [lift_neg,lift_simple]⟩
  · rintro ⟨x,hx,rfl⟩
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨⟨w,i,eq⟩,hp⟩ := (lifted_pos_iff hn hd hφ hc hb _).mpr ⟨x,h,rfl⟩
      exact Or.inl ⟨⟨w,i,eq.symm⟩,hp⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨⟨i,Finset.mem_range.mp hi⟩,by rw [lift_neg,lift_simple hn ⟨i,Finset.mem_range.mp hi⟩]⟩

private theorem cpf_from_frames {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] [Finite W]
    {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W} (hd : IsTypeD n M)
    {φ : W → SPerm n} (hφ : IsSP n cs φ) (bij : BIJ) (hc : COXD) (hb : EBASIS)
    (χ : F16.Bicolouring cs) (rev : Bool)
    (hr : ∀ x ∈ aPos n, F16.Rphi χ (liftVec hn x) = liftVec hn ((if rev then reverseRot n else Rmap n) x))
    (hbox : ∀ p, p ∈ cpfC n ↔ IsFace n p) (t : ℝ) (shift : W)
    (frames : ∀ E ∈ polyElems n, F16.xv χ (rootVertex hn E) = t • liftVec hn (spAct (φ shift) (xtwo n E))) :
    F16.cpf cs χ = (cpfC n).image (Finset.image (vertexLift hn t)) := by
  classical
  have hg (s : Finset (Fin n →₀ ℝ)) : s ∈ F16.gammaC χ ↔
      ∃ f, f ⊆ polyElems n ∧ IsCompat n f ∧ s = f.image (rootVertex hn) := by
    simpa only [F16.gammaC,Finset.mem_filter,Finset.mem_powerset] using
      gamma_transport hn bij (F16.aPos cs) (F16.Compat χ) (apos_lift hn hd hφ hc hb)
        (fun x hx y hy => compatibility_lift hn bij rev (F16.Rphi χ) hr hx hy) s
  let vtx (w : W) (a : Fin n →₀ ℝ) : F16.CPFVtx (Fin n) :=
    ⟨a,F16.CoxeterSystem.geometricRepresentation cs w (F16.xv χ a)⟩
  have hv (w : W) (E : PE) (hE : E ∈ polyElems n) : vtx w (rootVertex hn E) =
      vertexLift hn t (Theta n E,spAct (φ (w*shift)) (xtwo n E)) := by
    simp only [vtx]
    rw [frames E hE, representation_scaled hn hd hφ hb]
    simp only [vertexLift, hφ.2, rootVertex]
  ext s
  have src : s ∈ F16.cpf cs χ ↔ ∃ w p, p ∈ F16.gammaC χ ∧ s = p.image (vtx w) := by
    simp only [F16.cpf,Finset.mem_image,Finset.mem_product,Finset.mem_univ,and_true,Prod.exists,vtx]
    constructor
    · rintro ⟨p,w,hp,e⟩
      exact ⟨w,p,hp,e.symm⟩
    · rintro ⟨w,p,hp,e⟩
      exact ⟨p,w,hp,e.symm⟩
  have dst : s ∈ (cpfC n).image (Finset.image (vertexLift hn t)) ↔
      ∃ p, IsFace n p ∧ p.image (vertexLift hn t) = s := by
    simp only [Finset.mem_image,hbox]
  exact src.trans ((face_image_iff hn hd hφ hc t shift (F16.gammaC χ) hg vtx hv s).trans dst.symm)

private theorem chosen_frame {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}
    {cs : CoxeterSystem M W} (hd : IsTypeD n M) {φ : W → SPerm n} (hφ : IsSP n cs φ) (hb : EBASIS)
    (χ : F16.Bicolouring cs) (c : W) (orient : χ.prod true * χ.prod false = c) (E : PE) (x : Vec n) (t : ℝ)
    (sol : t • realVec x - spActR (φ c) (t • realVec x) = realVec (Theta n E))
    (uniq : ∀ z, z-spActR (φ c) z = realVec (Theta n E) → z=t • realVec x) :
    F16.xv χ (rootVertex hn E) = t • liftVec hn x := by
  let P (v : Fin n →₀ ℝ) := v - F16.CoxeterSystem.geometricRepresentation cs c v = rootVertex hn E
  have eqn (v : Fin n →₀ ℝ) : P v ↔ v=t • liftVec hn x :=
    frame_equation hn hd hφ hb c (Theta n E) x t v sol uniq
  unfold F16.xv
  rw [orient]
  exact (eqn _).mp (Classical.epsilon_spec (p := P) ⟨_,(eqn _).mpr rfl⟩)

theorem bridge : DNM9.BRIDGE := by
  classical
  intro bij polys fzd transdim coxd ebasis vec n hn W _ _ M cs hD φ hφ
  refine ⟨DNM9Aux.colouring hn hφ, ?_⟩
  intro χ F w
  refine ⟨DNM9Aux.even_realisation hn hD hφ coxd w, ?_⟩
  suffices data : ∀ rev : Bool, (∀ i, χ.colour i = decide (DNM1.col n i.val = (if rev then 1 else 0))) →
      (∀ x ∈ DNM1.aPos n, F16.Rphi χ (DNM9Aux.liftVec hn x) =
        DNM9Aux.liftVec hn ((if rev then DNM9Aux.reverseRot n else DNM1.Rmap n) x)) ∧
      (∀ x ∈ DNM1.aPos n, F16.Sphi χ (DNM9Aux.liftVec hn x) =
        DNM9Aux.liftVec hn ((if rev then DNM9Aux.whiteFold n else DNM2.Smap n) x)) ∧
      F16.cpf cs χ = (DNM5.cpfC n).image
        (Finset.image (DNM9Aux.vertexLift hn (if rev then (-1/2 : ℝ) else 1/2))) by
    constructor
    · intro h
      obtain ⟨hr,hs,hf⟩ := data false h
      exact DNM9Aux.iso_colour_of_data hn hD hφ bij polys transdim coxd ebasis vec χ false h hr hs hf F w
    · intro h
      obtain ⟨hr,hs,hf⟩ := data true h
      exact DNM9Aux.iso_colour_of_data hn hD hφ bij polys transdim coxd ebasis vec χ true h hr hs hf F w
  intro rev hχ
  have hB : ∀ x, spAct (φ (χ.prod true)) x = cCol n (if rev then 1 else 0) x :=
    colour_product hφ χ true _ (fun i => by simp [hχ])
  have hW : ∀ x, spAct (φ (χ.prod false)) x = cCol n (if rev then 0 else 1) x := by
    refine colour_product hφ χ false _ ?_
    intro i
    have hi := col_le_one n i.val
    cases rev <;> simp [hχ] <;> omega
  have hr := fun x (_ : x ∈ aPos n) => (root_maps hn hD hφ ebasis χ rev hχ hB hW x).1
  have hs := fun x (_ : x ∈ aPos n) => (root_maps hn hD hφ ebasis χ rev hχ hB hW x).2
  refine ⟨hr,hs,?_⟩
  have hbox := (transdim bij polys n hn .S (φ w) (even_realisation hn hD hφ coxd w)).1
  cases rev
  · let c := χ.prod true * χ.prod false
    have co := (product_orientation hn hD hφ coxd (χ.prod true) (χ.prod false) hB hW).1
    apply cpf_from_frames hn hD hφ bij coxd ebasis χ false hr hbox (1/2) 1
    intro E hE
    obtain ⟨s,u⟩ := (two_frame_solutions hn bij polys hφ c co E hE).1
    rw [action_one hφ]
    exact chosen_frame hn hD hφ ebasis χ c rfl E _ _ s u
  · let c := χ.prod false * χ.prod true
    obtain ⟨co,orient⟩ := product_orientation hn hD hφ coxd (χ.prod false) (χ.prod true) hW hB
    apply cpf_from_frames hn hD hφ bij coxd ebasis χ true hr hbox (-1/2) c
    intro E hE
    obtain ⟨s,u⟩ := (two_frame_solutions hn bij polys hφ c co E hE).2
    rw [co]
    exact chosen_frame hn hD hφ ebasis χ c⁻¹ orient E _ _ s u

end DNM9Aux

theorem unitProof_BRIDGE : DNM9.BRIDGE := DNM9Aux.bridge
