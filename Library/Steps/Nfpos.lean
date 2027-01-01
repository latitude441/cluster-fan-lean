/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4nzero
public import Library.Steps.D8
public import Library.Steps.P4dmex
public import Library.Steps.P6p23
public import Library.Steps.P4nfodd
public import Library.StepsL1l.M102
public import Library.Steps.Groupiso

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ## Part 1. OddPath: the zero restriction with no classification -/

namespace OddPath
open Finset F1 F16 F18 HXRF DIMC RHOP UCore
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1600000
variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

private theorem noExtension {G : SimpleGraph B} (ht : G.IsTree)
    {a b x : B} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v, G.dist u v ≤ p.length) (ha : G.Adj a x)
    (hx : x ∉ p.support) : False := by
  have hq : (SimpleGraph.Walk.cons ha.symm p).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hp, hx⟩
  obtain ⟨q, hpath, hlen, _⟩ := D1Aux.path_data ht.connected x b
  have h := (ht.isAcyclic.subsingleton_path x b).elim ⟨_, hq⟩ ⟨q, hpath⟩
  have he := congrArg (fun r : G.Path x b => r.1.length) h
  change (SimpleGraph.Walk.cons ha.symm p).length = q.length at he
  rw [SimpleGraph.Walk.length_cons] at he
  have := hm x b
  omega

theorem enumerate (ht : (F26.coxeterGraph M).IsTree)
    (hb : ∀ x, ¬ D1.IsBranch M x) :
    ∃ (N : ℕ) (f : ℕ → B),
      (∀ i j, i ≤ N → j ≤ N → f i = f j → i = j) ∧
      (∀ x, ∃ i, i ≤ N ∧ f i = x) ∧
      (∀ i, i ≤ N → (F26.coxeterGraph M).dist (f 0) (f i) = i) ∧
      (∀ i, i ≤ N → (F26.coxeterGraph M).dist (f i) (f N) = N - i) ∧
      (∀ i, i < N → (F26.coxeterGraph M).Adj (f i) (f (i+1))) := by
  classical
  let G := F26.coxeterGraph M
  have hc : G.Connected := ht.connected
  let _ : Nonempty B := hc.nonempty
  obtain ⟨⟨a,b⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (B × B))
    (fun z => G.dist z.1 z.2) Finset.univ_nonempty
  obtain ⟨p,hp,hlen,hinj,hadj,hd⟩ := D1Aux.path_data hc a b
  have hm (u v : B) : G.dist u v ≤ p.length := by
    rw [hlen]
    exact hmax (u,v) (Finset.mem_univ _)
  refine ⟨p.length,p.getVert,hinj,?_,?_,?_,hadj⟩
  · intro x
    have hx : x ∈ p.support := by
      by_contra hx
      obtain ⟨u,hu,v,hv,huv⟩ := D1Aux.boundary G (S := {z | z ∈ p.support})
        (SimpleGraph.Walk.start_mem_support p) hx (hc a x)
      change u ∈ p.support at hu
      change v ∉ p.support at hv
      obtain ⟨i,rfl,hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
      by_cases h0 : i = 0
      · rw [h0, p.getVert_zero] at huv
        exact noExtension ht p hp hm huv hv
      by_cases hN : i = p.length
      · rw [hN, p.getVert_length] at huv
        exact noExtension ht p.reverse hp.reverse
          (fun u v => by simpa using hm u v) huv (by simpa [SimpleGraph.Walk.support_reverse] using hv)
      have hprev := (hadj (i-1) (by omega)).symm
      rw [show i-1+1 = i by omega] at hprev
      have hnext := hadj i (by omega)
      have neq (j : ℕ) : p.getVert j ≠ v := by
        intro he
        exact hv (he ▸ p.getVert_mem_support j)
      exact hb _ (D8Aux.branch_of_three M hprev hnext huv
        (fun eq => by have := hinj _ _ (by omega) (by omega) eq; omega)
        (neq _) (neq _))
    obtain ⟨i,e,h⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact ⟨i,h,e⟩
  · intro i hi
    rw [p.getVert_zero]
    exact (hd i hi).1
  · intro i hi
    rw [p.getVert_length]
    exact (hd i hi).2

theorem reflection (_ht : (F26.coxeterGraph M).IsTree)
    (κ : Equiv.Perm B) (hm : ∀ i j, M (κ i) (κ j) = M i j)
    (hne : ∀ x, κ x ≠ x) (N : ℕ) (f : ℕ → B)
    (hs : ∀ x, ∃ i, i ≤ N ∧ f i = x)
    (dl : ∀ i, i ≤ N → (F26.coxeterGraph M).dist (f 0) (f i) = i)
    (dr : ∀ i, i ≤ N → (F26.coxeterGraph M).dist (f i) (f N) = N-i)
    (ha : ∀ i, i < N → (F26.coxeterGraph M).Adj (f i) (f (i+1))) :
    ∀ i, i ≤ N → κ (f i) = f (N-i) := by
  let G := F26.coxeterGraph M
  let g : G ≃g G := ⟨κ, fun {i j} => D8Aux.adj_perm M κ hm i j⟩
  have he (i j : B) : G.dist (κ i) (κ j) = G.dist i j := g.dist_eq i j
  have h0 : κ (f 0) = f N := by
    obtain ⟨j,hj,ej⟩ := hs (κ (f 0))
    have hj0 : j ≠ 0 := fun eq => hne _ (ej.symm.trans (congrArg f eq))
    by_cases hjN : j = N
    · exact ej.symm.trans (congrArg f hjN)
    have hn (u : B) (hu : G.Adj (κ (f 0)) u) : u = κ (f 1) := by
      obtain ⟨i,hi,ei⟩ := hs (κ.symm u)
      have h := D8Aux.adj_perm M κ hm (f 0) (f i)
      have e : κ (f i) = u := by rw [ei, Equiv.apply_symm_apply]
      rw [e] at h
      have d := SimpleGraph.dist_eq_one_iff_adj.mpr (h.mp hu)
      rw [dl i hi] at d
      exact e.symm.trans (congrArg (fun t => κ (f t)) d)
    have hl := (ha (j-1) (by omega)).symm
    rw [show j-1+1 = j by omega, ej] at hl
    have hr := ha j (by omega)
    rw [ej] at hr
    have hbad := (hn _ hl).trans (hn _ hr).symm
    have eq := congrArg (fun x => G.dist (f 0) x) hbad
    change G.dist (f 0) (f (j-1)) = G.dist (f 0) (f (j+1)) at eq
    have hl' : G.dist (f 0) (f (j-1)) = j-1 := dl _ (by omega)
    have hr' : G.dist (f 0) (f (j+1)) = j+1 := dl _ (by omega)
    omega
  intro i hi
  obtain ⟨j,hj,ej⟩ := hs (κ (f i))
  have e := he (f 0) (f i)
  rw [h0, ← ej, SimpleGraph.dist_comm] at e
  have h1 : G.dist (f j) (f N) = N-j := dr _ hj
  have h2 : G.dist (f 0) (f i) = i := dl _ hi
  have eq : j = N-i := by omega
  exact ej.symm.trans (congrArg f eq)

variable {W : Type} [Group W] [Finite W]

theorem paired (cs : CoxeterSystem M W) (n : ℕ) (f : ℕ → B)
    (hf : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j)
    (ha : ∀ i, i < n → (F26.coxeterGraph M).Adj (f i) (f (i+1)))
    {i j : ℕ} (hij : i < j) (hj : j < n)
    (hi4 : 4 ≤ M (f i) (f (i+1))) (hj4 : 4 ≤ M (f j) (f (j+1))) : False := by
  let r := j-i-1
  let a (k : ℕ) := f (i+1+k)
  let u : Fin 2 → B := ![f i,f (j+1)]
  let pos : Fin 2 → Fin (r+1) := ![0,Fin.last r]
  have ha' : ∀ s t, s ≤ r → t ≤ r → a s = a t → s = t := by
    intro s t hs ht he
    have := hf (i+1+s) (i+1+t) (by omega) (by omega) he
    omega
  have had : ∀ t, t < r → (F26.coxeterGraph M).Adj (a t) (a (t+1)) := by
    intro t ht
    exact ha (i+1+t) (by omega)
  have hu : Function.Injective u := by
    intro k l e
    have h : f i ≠ f (j+1) := fun he => by
      have := hf i (j+1) (by omega) (by omega) he
      omega
    fin_cases k <;> fin_cases l <;> simp [u,h,h.symm] at e ⊢
  have hout (k : Fin 2) (t : ℕ) (ht : t ≤ r) : u k ≠ a t := by
    intro he
    fin_cases k
    · have := hf i (i+1+t) (by omega) (by omega) he
      omega
    · have := hf (j+1) (i+1+t) (by omega) (by omega) he
      omega
  have hw (k : Fin 2) :
      Real.sqrt 2 ≤ 2 * Real.cos (Real.pi / (M (a (pos k).val) (u k) : ℝ)) := by
    have hv : 4 ≤ M (a (pos k).val) (u k) := by
      fin_cases k
      · change 4 ≤ M (f (i+1)) (f i)
        rw [M.symmetric]
        exact hi4
      · change 4 ≤ M (f (i+1+r)) (f (j+1))
        rw [show i+1+r=j by omega]
        exact hj4
    linarith [D1Aux.cos_ge_sqrt hv]
  have hh := D1Aux.path_pend cs r a ha' had u (fun _ => Real.sqrt 2)
    (fun _ => Real.sqrt 2) pos hu hout (fun _ => Real.sqrt_nonneg _) hw
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hh
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

theorem outside (cs : CoxeterSystem M W) (n : ℕ) (f : ℕ → B)
    (hf : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j)
    (ha : ∀ i, i < n → (F26.coxeterGraph M).Adj (f i) (f (i+1)))
    (κ : Equiv.Perm B) (hm : ∀ i j, M (κ i) (κ j) = M i j)
    (hr : ∀ i, i ≤ n → κ (f i) = f (n-i))
    (i : ℕ) (hi : i < n) (hh : 4 ≤ M (f i) (f (i+1))) :
    n = i+i+1 := by
  let j := n-(i+1)
  have h1 : j < n := by omega
  have h2 : 4 ≤ M (f j) (f (j+1)) := by
    have e := hm (f i) (f (i+1))
    rw [hr i (by omega), hr (i+1) (by omega), show n-i=j+1 by omega] at e
    rw [M.symmetric, e]
    exact hh
  rcases lt_trichotomy i j with h | h | h
  · exact (paired cs n f hf ha h h1 hh h2).elim
  · omega
  · exact (paired cs n f hf ha h hi h2 hh).elim

theorem large {m : ℕ} (h : 5 ≤ m) : (8:ℝ)/5 ≤ 2 * Real.cos (Real.pi / (m : ℝ)) := by
  have hm : (5 : ℝ) ≤ m := by exact_mod_cast h
  have hpi := Real.pi_pos
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi
    (div_nonneg hpi.le (by linarith : (0 : ℝ) ≤ m))
    (div_le_self hpi.le (by norm_num : (1 : ℝ) ≤ 5))
    (div_le_div_of_nonneg_left hpi.le (by norm_num : (0 : ℝ) < 5) hm)
  rw [Real.cos_pi_div_five] at hh
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hlo : (11 / 5 : ℝ) ≤ Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  linarith

theorem middle (cs : CoxeterSystem M W) (n : ℕ) (f : ℕ → B)
    (hf : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j)
    (ha : ∀ i, i < n → (F26.coxeterGraph M).Adj (f i) (f (i+1)))
    (i : ℕ) (h0 : 0 < i) (hn : i+1 < n) (h : 5 ≤ M (f i) (f (i+1))) : False := by
  let v (j : Fin 4) := f (i-1+j.val)
  have hv : Function.Injective v := by
    intro s t he
    have := hf (i-1+s.val) (i-1+t.val) (by omega) (by omega) he
    exact Fin.ext (by omega)
  have he (j : Fin 3) :
      (![1,(8:ℝ)/5,1] : Fin 3 → ℝ) j ≤
        2 * Real.cos (Real.pi / (M (v j.castSucc) (v j.succ) : ℝ)) := by
    fin_cases j
    · change 1 ≤ 2 * Real.cos (Real.pi / (M (f (i-1)) (f (i-1+1)) : ℝ))
      exact D1Aux.E_one_le cs (ha (i-1) (by omega))
    · change (8:ℝ)/5 ≤ 2 * Real.cos (Real.pi / (M (f (i-1+1)) (f (i-1+2)) : ℝ))
      rw [show i-1+1=i by omega, show i-1+2=i+1 by omega]
      exact large h
    · change 1 ≤ 2 * Real.cos (Real.pi / (M (f (i-1+2)) (f (i-1+3)) : ℝ))
      exact D1Aux.E_one_le cs (ha (i-1+2) (by omega))
  have ht := D1Aux.test_edges cs v hv (![1,2,2,1] : Fin 4 → ℝ)
    (by intro k; fin_cases k <;> norm_num) ⟨0, by norm_num⟩
    (fun j : Fin 3 => j.castSucc) (fun j => j.succ) ![1,(8:ℝ)/5,1]
    (fun j => by simp [Fin.ext_iff])
    (by intro j k h₁ _; exact Fin.ext (congrArg (fun x : Fin 4 => x.val) h₁))
    (by intro j k h₁ h₂; simp [Fin.ext_iff] at h₁ h₂; omega) he
  norm_num [Fin.sum_univ_succ] at ht

theorem character (Q : CoxFactor) (p : Q.B → Bool)
    (hp : ∀ i j, Odd (Q.M i j) → p i = p j) (i : Q.B) :
    p (F9.opp Q.cs Set.univ i) = p i := by
  let f (i : Q.B) : ℤˣ := if p i then -1 else 1
  have hf : Q.M.IsLiftable f := by
    intro i j
    rcases Nat.even_or_odd (Q.M i j) with he | ho
    · obtain ⟨k, hk⟩ := he
      rw [hk, ← two_mul, pow_mul]
      cases hi : p i <;> cases hj : p j <;> simp [f, hi, hj]
    · have h := hp i j ho
      cases hi : p i <;> simp [f, hi, ← h]
  let χ : Q.G →* ℤˣ := Q.cs.lift ⟨f, hf⟩
  have hs (j : Q.B) : χ (Q.cs.simple j) = f j := Q.cs.lift_apply_simple hf j
  let l : Q.G := F9.longest Q.cs Set.univ
  have hsq : l * l = 1 := F9.Glue.longest_mul_self Q.cs
  have h : f (F9.opp Q.cs Set.univ i) = f i := by
    rw [← hs, ← (F9.Glue.opp_univ_spec Q.cs).2.1, ← hs]
    change χ (l * Q.cs.simple i * l) = _
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, hsq, map_one, one_mul]
  cases he : p (F9.opp Q.cs Set.univ i) <;> cases hi : p i <;>
    simp [f, he, hi] at h ⊢

theorem middleOdd (Q : CoxFactor) (ht : (F26.coxeterGraph Q.M).IsTree)
    (n : ℕ) (f : ℕ → Q.B)
    (hs : ∀ x, ∃ i, i ≤ n ∧ f i = x)
    (dl : ∀ i, i ≤ n → (F26.coxeterGraph Q.M).dist (f 0) (f i) = i)
    (hr : ∀ i, i ≤ n → F9.opp Q.cs Set.univ (f i) = f (n-i))
    (i : ℕ) (hi : n = i+i+1) : Odd (Q.M (f i) (f (i+1))) := by
  let G := F26.coxeterGraph Q.M
  let p (x : Q.B) := if G.dist (f 0) x ≤ i then true else false
  have hp (k : ℕ) (hk : k ≤ n) : p (f k) = if k ≤ i then true else false := by
    have hd : G.dist (f 0) (f k) = k := dl k hk
    simp only [p,hd]
  by_contra hbad
  have ho (x y : Q.B) (h : Odd (Q.M x y)) : p x = p y := by
    by_cases hxy : x = y
    · rw [hxy]
    have had : G.Adj x y := (D1Aux.adj_iff Q.M x y).mpr
      ⟨hxy, fun he => by rw [he] at h; obtain ⟨k,hk⟩ := h; omega⟩
    obtain ⟨s,hs',rfl⟩ := hs x
    obtain ⟨t,ht',rfl⟩ := hs y
    have hn := ht.dist_eq_dist_add_one_of_adj (f 0) had
    rw [dl s hs',dl t ht'] at hn
    rw [hp s hs',hp t ht']
    split_ifs
    · rfl
    · have he : s=i := by omega
      have he' : t=i+1 := by omega
      exact (hbad (by simpa only [he,he'] using h)).elim
    · have he : t=i := by omega
      have he' : s=i+1 := by omega
      rw [Q.M.symmetric] at h
      exact (hbad (by simpa only [he,he'] using h)).elim
    · rfl
  have h := character Q p ho (f i)
  rw [hr i (by omega),hp (n-i) (by omega),hp i (by omega),
      ite_eq_right (show ¬n-i ≤ i by omega),ite_eq_left le_rfl] at h
  contradiction

theorem allThree (Q : CoxFactor) (ht : (F26.coxeterGraph Q.M).IsTree)
    (n : ℕ) (f : ℕ → Q.B)
    (hf : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j)
    (hs : ∀ x, ∃ i, i ≤ n ∧ f i = x)
    (dl : ∀ i, i ≤ n → (F26.coxeterGraph Q.M).dist (f 0) (f i) = i)
    (ha : ∀ i, i < n → (F26.coxeterGraph Q.M).Adj (f i) (f (i+1)))
    (hr : ∀ i, i ≤ n → F9.opp Q.cs Set.univ (f i) = f (n-i))
    (hn : 3 ≤ n) (i : ℕ) (hi : i < n) : Q.M (f i) (f (i+1)) = 3 := by
  have h3 := D1Aux.three_le Q.cs (ha i hi)
  by_contra h
  have h4 : 4 ≤ Q.M (f i) (f (i+1)) := by omega
  have hop := F9.Glue.opp_univ_spec Q.cs
  let κ : Equiv.Perm Q.B := hop.1.toPerm _
  have hmid := outside Q.cs n f hf ha κ hop.2.2 hr i hi h4
  obtain ⟨k,hk⟩ := middleOdd Q ht n f hs dl hr i hmid
  exact middle Q.cs n f hf ha i (by omega) (by omega) (by omega)

theorem entries (ht : (F26.coxeterGraph M).IsTree)
    (n : ℕ) (f : ℕ → B)
    (e : B ≃ Fin (n+1)) (he : ∀ i, e.symm i = f i.val)
    (dl : ∀ i, i ≤ n → (F26.coxeterGraph M).dist (f 0) (f i) = i)
    (h3 : ∀ i, i < n → M (f i) (f (i+1)) = 3) :
    HasEntries (.A (n+1)) (CoxeterMatrix.reindex e M) := by
  change ∀ i j : Fin (n+1), M (e.symm i) (e.symm j) = CoxeterMatrix.A (n+1) i j
  intro i j
  rw [he i, he j]
  change M (f i.val) (f j.val) =
    if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2
  split_ifs with h h'
  · subst j
    exact M.diagonal _
  · rcases h' with h'|h'
    · rw [← h', M.symmetric]
      exact h3 _ (by omega)
    · rw [← h']
      exact h3 _ (by omega)
  · by_contra h2
    have hne : f i.val ≠ f j.val := by
      rw [← he i,← he j]
      exact e.symm.injective.ne h
    have ha := (D1Aux.adj_iff M _ _).mpr ⟨hne,h2⟩
    have hn := ht.dist_eq_dist_add_one_of_adj (f 0) ha
    rw [dl i.val (by omega), dl j.val (by omega)] at hn
    omega
private theorem noOddOrderOfBranch (Q : CoxFactor) (hodd : Odd Q.chi.order)
    {b : Q.B} (hb : D1.IsBranch Q.M b) : False := by
  have hop := F9.Glue.opp_univ_spec Q.cs
  let e : Q.B ≃ Q.B := hop.1.toPerm _
  have hm : CoxeterMatrix.reindex e Q.M = Q.M := by
    ext i j
    simp only [CoxeterMatrix.reindex_apply]
    have he (x : Q.B) : F9.opp Q.cs Set.univ (e.symm x) = x := e.apply_symm_apply x
    simpa only [he] using (hop.2.2 (e.symm i) (e.symm j)).symm
  have hb' := (HXP4L7Aux.isBranch_reindex_iff Q.M e b).mpr hb
  rw [hm] at hb'
  have heq := (D1.unitProof_D1 Q.B Q.G Q.M Q.cs Q.irr).1.2.1 (e b) b hb' hb
  exact (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.2.1 hodd b heq

theorem zeroRestriction :
    ∀ (Q : CoxFactor) (F : Refl) (w : Q.G), SG3N.NF Q F w = 0 →
      ¬ Even (orderOf (Q.chi.prod true * Q.chi.prod false)) ∧
      (∃ (μ : ℝ) (x : Q.B →₀ ℝ), x ≠ 0 ∧ grp Q w x = μ • x) ∧
      w ≠ 1 ∧
      ∃ (n : ℕ) (e : Q.B ≃ Fin (TypeName.A n).rank),
        (TypeName.A n).Valid ∧ HasEntries (TypeName.A n) (CoxeterMatrix.reindex e Q.M) ∧ Even n ∧ 4 ≤ n ∧
        ∀ ψ : Q.G ≃* Equiv.Perm (Fin (n + 1)), SG4BR.IsSymModel Q (n + 1) ψ →
          ¬ ((ψ w).IsCycle ∧ (ψ w).support = Finset.univ) := by
  intro Q F w hz
  obtain ⟨ho, hreal⟩ := HXP4NZEROAux.oddAndRealOfZero Q F w hz
  refine ⟨ho,hreal,?_,?_⟩
  · rintro rfl
    have h := HXP4NZEROAux.positiveAtOne Q F
    rw [hz] at h
    norm_num at h
  have hodd : Odd Q.chi.order := Nat.not_even_iff_odd.mp ho
  have ht := (D1.unitProof_D1 Q.B Q.G Q.M Q.cs Q.irr).1.1
  obtain ⟨n,f,hf,hs,dl,dr,ha⟩ := enumerate ht (fun _ h => noOddOrderOfBranch Q hodd h)
  have hop := F9.Glue.opp_univ_spec Q.cs
  let κ : Equiv.Perm Q.B := hop.1.toPerm _
  have cc := (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.2
  have hr : ∀ i, i ≤ n → F9.opp Q.cs Set.univ (f i) = f (n-i) :=
    reflection ht κ hop.2.2 (cc.1 hodd) n f hs dl dr ha
  let u : Fin (n+1) → Q.B := fun i => f i.val
  have hu : Function.Bijective u := by
    constructor
    · intro i j he
      exact Fin.ext (hf i.val j.val (by omega) (by omega) he)
    · intro x
      obtain ⟨i,hi,he⟩ := hs x
      exact ⟨⟨i,by omega⟩,he⟩
  let e : Q.B ≃ Fin (n+1) := (Equiv.ofBijective u hu).symm
  have he (i : Fin (n+1)) : e.symm i = f i.val := rfl
  have hcard : Fintype.card Q.B = n+1 :=
    (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hEven : Even (n+1) := hcard ▸ cc.2 hodd
  have hn : 3 ≤ n := by
    by_contra hsmall
    have hn1 : n = 1 := by
      have h2 := Nat.even_iff.mp hEven
      omega
    have hk := middleOdd Q ht n f hs dl hr 0 hn1
    have h3 := D1Aux.three_le Q.cs (ha 0 (by omega))
    have hm (x y : Q.B) (hxy : x ≠ y) : Q.M x y = Q.M (f 0) (f 1) := by
      obtain ⟨i,hi,rfl⟩ := hs x
      obtain ⟨j,hj,rfl⟩ := hs y
      have hij : i ≠ j := fun heq => hxy (congrArg f heq)
      rcases (show (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · rw [Q.M.symmetric]
    have hpos := (P4P47.unitProof_P4P47 Q (Q.M (f 0) (f 1))
      ⟨by omega, h3, hk, hm⟩ F).2.2.2.2 w
    rw [hz] at hpos
    exact (lt_irrefl _) hpos
  have hE := entries ht n f e he dl (allThree Q ht n f hf hs dl ha hr hn)
  refine ⟨n+1,e,show 1 ≤ n+1 by omega,hE,hEven,by omega,fun ψ hψ ⟨hc,hfull⟩ => ?_⟩
  obtain ⟨μ,x,hx0,hx⟩ := hreal
  exact hx0 (HXP4NZEROAux.oddFullCycleNoReal Q hcard hEven w ψ hψ hc hfull μ x hx)

end OddPath

namespace NFPOSAux

open F1 F16 UCore GROUPISOAux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- The product of two adjacent transpositions has the order that the matrix of type A prescribes. -/
theorem order_adjacent {n : ℕ} (i j : Fin n) :
    orderOf (Equiv.swap i.castSucc i.succ * Equiv.swap j.castSucc j.succ) = CoxeterMatrix.A n i j := by
  have hentry : CoxeterMatrix.A n i j = if i = j then 1 else
      if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 := rfl
  have hv {a b : Fin (n + 1)} (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg Fin.val e)
  rw [hentry]
  split_ifs with h h'
  · subst h
    rw [Equiv.swap_mul_self, orderOf_one]
  · rcases h' with h' | h'
    · have e : j.succ = i.castSucc := Fin.ext (by simpa using h')
      rw [e, Equiv.swap_comm j.castSucc i.castSucc]
      exact (Equiv.Perm.isThreeCycle_swap_mul_swap_same (hv (by simp)) (hv (by simp; omega)) (hv (by simp; omega))).orderOf
    · have e : j.castSucc = i.succ := Fin.ext (by simpa using h'.symm)
      rw [e, Equiv.swap_comm i.castSucc i.succ]
      exact (Equiv.Perm.isThreeCycle_swap_mul_swap_same (hv (by simp)) (hv (by simp; omega)) (hv (by simp; omega))).orderOf
  · have hij : i.val ≠ j.val := fun e => h (Fin.ext e)
    have hc : Commute (Equiv.swap i.castSucc i.succ) (Equiv.swap j.castSucc j.succ) := by
      apply Equiv.Perm.Disjoint.commute
      intro x
      by_cases hx : x = i.castSucc ∨ x = i.succ
      · right
        apply Equiv.swap_apply_of_ne_of_ne <;>
          · apply hv
            rcases hx with rfl | rfl <;> simp <;> omega
      · left
        push Not at hx
        exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
    apply orderOf_eq_prime
    · rw [hc.mul_pow, pow_two, pow_two, Equiv.swap_mul_self, Equiv.swap_mul_self, one_mul]
    · intro h1
      have h2 := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => (p j.castSucc).val) h1
      have h3 : Equiv.swap i.castSucc i.succ j.succ = j.succ := by
        apply Equiv.swap_apply_of_ne_of_ne <;> apply hv <;> simp <;> omega
      simp [h3] at h2

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The permutations of `n + 1` letters with the adjacent transpositions are a Coxeter system with the matrix `A_n`. -/
theorem typeASystem {n : ℕ} (hn : 1 ≤ n) :
    ∃ cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))),
      ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ := by
  obtain ⟨Q, ψ, e, _, hs, _⟩ := P4DMEX.unitProof_P4DMEX.2.1 n hn true
  have hM : CoxeterMatrix.reindex e.symm Q.M = CoxeterMatrix.A n := by
    ext i j
    rw [CoxeterMatrix.reindex_apply, Equiv.symm_symm, ← F16.Glue.orderOf_simple_mul_simple Q.cs, ← order_adjacent i j,
      ← hs i, ← hs j, ← map_mul]
    exact (MulEquiv.orderOf_eq ψ _).symm
  have key : ∀ M' : CoxeterMatrix (Fin n), M' = CoxeterMatrix.A n →
      (∃ cs : CoxeterSystem M' (Equiv.Perm (Fin (n + 1))), ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) →
      ∃ cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))),
        ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ := by
    rintro _ rfl h
    exact h
  refine key _ hM ⟨(Q.cs.reindex e.symm).map ψ, fun i => ?_⟩
  rw [CoxeterSystem.map_simple, CoxeterSystem.reindex_simple, Equiv.symm_symm]
  exact hs i

theorem rchi_eq {V W : Type} [LinearOrder V] [LinearOrder W]
    (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : F16.SimpIso X Y) :
    LCTRE.rchi X = LCTRE.rchi Y := by
  change F11.SimpIso X Y at h
  obtain ⟨e, he⟩ := h
  obtain ⟨hface, honto⟩ := F11.isSimpIsoMap_faces X Y e he
  unfold LCTRE.rchi
  refine Finset.sum_bij (fun A _ => F11.imageFace X Y e A)
    (fun A hA => (hface A hA).1) ?_ ?_ ?_
  · intro A hA B hB hab
    simp only [F11.imageFace, Finset.map_inj] at hab
    simpa only [F11.Iso.map_subtype_of_subset (he.1 A hA),
      F11.Iso.map_subtype_of_subset (he.1 B hB)] using
      congrArg (Finset.map (Function.Embedding.subtype (· ∈ F11.verts X))) hab
  · intro B hB
    obtain ⟨A, hA, hab⟩ := honto B hB
    exact ⟨A, hA, hab⟩
  · intro A hA
    rw [(hface A hA).2]

/-- Every system with the matrix `A_n`, `n` even: the Euler sum of `K(F, w)` is not zero. -/
theorem rchi_ne_zero_typeA {n : ℕ} (hn : 0 < n) (hev : Even n) {M : CoxeterMatrix (Fin n)} (hM : M = CoxeterMatrix.A n)
    {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl)
    (w : W) : LCTRE.rchi (Kfw cs χ F w) ≠ 0 := by
  subst hM
  obtain ⟨cs0, h0⟩ := typeASystem hn
  let ι := cs.mulEquiv.trans cs0.mulEquiv.symm
  have hι : ∀ i, ι (cs.simple i) = cs0.simple i := canonIso_simple cs cs0
  rw [rchi_eq _ _ (groupIso cs cs0 ι hι hirr χ F w)]
  have hp := P4TR.NF_pos_typeA_even hn hev cs0 h0 (mapCol χ ι hι) F (ι w)
  intro h
  change 0 < LTJ.sg _ * ((LCTRE.rchi (Kfw cs0 (mapCol χ ι hι) F (ι w)) : ℤ) : ℚ) at hp
  rw [h, Int.cast_zero, mul_zero] at hp
  exact lt_irrefl _ hp

end NFPOSAux

namespace NFPOS

open F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Positivity.** For every finite irreducible bicoloured Coxeter system, both reflections and every group element,
`N_F(w) > 0`. No hypothesis, no classification. -/
def UNIT_NFPOS : Prop := ∀ (Q : CoxFactor) (F : Refl) (w : Q.G), 0 < SG3N.NF Q F w

theorem unitProof_NFPOS : UNIT_NFPOS := by
  intro Q F w
  refine lt_of_le_of_ne (SG3N.unitProof_SG3N.2 Q F w) fun hz => ?_
  obtain ⟨_, _, _, n, e, hn, hE, hev, h4, _⟩ := OddPath.zeroRestriction Q F w hz.symm
  change Q.B ≃ Fin n at e
  have hM : CoxeterMatrix.reindex e Q.M = CoxeterMatrix.A n := by
    ext i j
    exact hE i j
  have hirr := UCore.irr_reindex Q.M e Q.irr
  have hk := NFPOSAux.rchi_ne_zero_typeA (by omega) hev hM (Q.cs.reindex e) hirr (UCore.reindexCol Q.chi e) F w
  apply hk
  rw [← NFPOSAux.rchi_eq _ _ (unitProof_RELABEL Q.B (Fin n) Q.G Q.M Q.cs e Q.irr Q.chi F w)]
  have hz' : LTJ.sg (SG3N.rJ Q F w - 1) * ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ) = 0 := hz.symm
  rcases mul_eq_zero.mp hz' with h | h
  · have hs := HXLTJAux.sg_sq (SG3N.rJ Q F w - 1)
    rw [h] at hs
    norm_num at hs
  · exact_mod_cast h

end NFPOS
