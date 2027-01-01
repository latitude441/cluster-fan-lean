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
public import Mathlib.GroupTheory.OrderOfElement
public import Library.StepsL1l.M042
public import Library.StepsL1l.M065

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM8Aux

open DNM1 DNM2 DNM4A DNM4B DNM5 DNM8
open scoped BigOperators
variable {n : ℕ}

theorem act_mul (v w : SPerm n) (y : Vec n) :
    spAct (spMul v w) y = spAct v (spAct w y) := by
  funext j
  cases h : v.2 j <;> cases h' : w.2 (v.1.symm j) <;> simp [spMul,spAct,h,h']

private theorem inv_act (v : SPerm n) (y : Vec n) : spAct (spInv v) (spAct v y) = y := by
  funext j
  cases h : v.2 (v.1 j) <;> simp [spInv,spAct,h]

private theorem act_inv (v : SPerm n) (y : Vec n) : spAct v (spAct (spInv v) y) = y := by
  funext j
  cases h : v.2 j <;> simp [spInv,spAct,h]

private theorem act_smul (v : SPerm n) (c : ℤ) (y : Vec n) :
    spAct v (c • y) = c • spAct v y := by
  funext j
  cases h : v.2 j <;> simp [spAct,h,Pi.smul_apply]

private theorem act_add (v : SPerm n) (x y : Vec n) :
    spAct v (x+y) = spAct v x + spAct v y := by
  funext j; simp [spAct,mul_add]

def count (v : SPerm n) := (Finset.univ.filter fun j => v.2 j = true).card

private theorem count_mul (v w : SPerm n) :
    count (spMul v w) % 2 = (count v + count w) % 2 := by
  classical
  have h (A : Finset (Fin n)) :
      (A.filter (fun i => (spMul v w).2 i = true)).card % 2 =
        ((A.filter (fun i => v.2 i = true)).card +
         (A.filter (fun i => w.2 (v.1.symm i) = true)).card) % 2 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      have no (p : Fin n → Prop) [DecidablePred p] : i ∉ A.filter p :=
        fun hm => hi (Finset.mem_filter.mp hm).1
      cases hv : v.2 i <;> cases hw : w.2 (v.1.symm i) <;>
        simp only [Finset.filter_insert] <;>
        simp [spMul,hv,hw,Finset.card_insert_of_notMem,no] at * <;> omega
  have eq : (Finset.univ.filter fun i => w.2 (v.1.symm i) = true) =
      (Finset.univ.filter fun i => w.2 i = true).map v.1.toEmbedding := by
    ext i; simp [Finset.mem_map_equiv]
  simpa only [eq,Finset.card_map,count] using h Finset.univ

private theorem count_inv (v : SPerm n) : count (spInv v) = count v := by
  unfold count
  apply Finset.card_bij (fun i _ => v.1 i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ eq
    exact v.1.injective eq
  · intro j hj
    refine ⟨v.1.symm j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,v.1.apply_symm_apply j⟩
    change v.2 (v.1 (v.1.symm j)) = true
    rw [Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hj).2

theorem even_mul {v w : SPerm n} (hv : IsEven v) (hw : IsEven w) : IsEven (spMul v w) := by
  change count v % 2 = 0 at hv
  change count w % 2 = 0 at hw
  change count _ % 2 = 0
  rw [count_mul]; omega

private theorem even_inv {v : SPerm n} (hv : IsEven v) : IsEven (spInv v) := by
  change count _ % 2 = 0
  rwa [count_inv]

private theorem even_conj (v : SPerm n) {w : SPerm n} (hw : IsEven w) : IsEven (conj v w) := by
  change count w % 2 = 0 at hw
  change count (spMul _ _) % 2 = 0
  rw [count_mul,count_inv]
  have := count_mul v w
  omega

private theorem act_conj (v w : SPerm n) (y : Vec n) :
    spAct (conj v w) (spAct v y) = spAct v (spAct w y) := by
  simp [conj,act_mul,inv_act]

private theorem img_inv {α β : Type*} [DecidableEq α] [DecidableEq β] {h : α → β} {j : β → α}
    (hj : Function.LeftInverse j h) (s : Finset α) : (s.image h).image j = s := by
  have e : j ∘ h = id := funext hj
  simp [Finset.image_image,e]

private theorem transport_iso (F : Fold) (w w' : SPerm n) (h j : Vec n × Vec n → Vec n × Vec n)
    (jh : Function.LeftInverse j h) (hj : Function.LeftInverse h j)
    (box : ∀ p, p ∈ vbox n ↔ h p ∈ vbox n)
    (face : ∀ s, IsFace n s ↔ IsFace n (s.image h))
    (act : ∀ p, gAct n F w' (h p) = h (gAct n F w p)) :
    IsoKc (Kc n F w) (Kc n F w') (atomMap h) (atomMap j) := by
  classical
  have cpf (s : Finset _) : s ∈ cpfC n ↔ s.image h ∈ cpfC n := by
    simp only [cpfC,Finset.mem_filter,Finset.mem_powerset]
    refine and_congr ⟨?_,?_⟩ (face s)
    · intro hs q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact (box p).mp (hs hp)
    · intro hs p hp
      exact (box p).mpr (hs (Finset.mem_image_of_mem h hp))
  have inv (s : Finset _) : gImg n F w s = s ↔ gImg n F w' (s.image h) = s.image h := by
    have e : gImg n F w' (s.image h) = (gImg n F w s).image h := by
      simp [gImg,Finset.image_image,Function.comp_def,act]
    rw [e]
    constructor
    · intro heq; rw [heq]
    · intro he; simpa only [img_inv jh] using congrArg (Finset.image j) he
  have atoms (s : Finset _) : s ∈ gAtoms n F w ↔ s.image h ∈ gAtoms n F w' := by
    simp only [gAtoms,Finset.mem_filter,Finset.image_nonempty]
    rw [← cpf,← inv]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro m t tc ts tn ti
      let u := t.image j
      have e : u.image h = t := img_inv hj t
      have us : u ⊆ s := by
        simpa only [img_inv jh] using Finset.image_mono (f := j) ts
      have eq := m u ((cpf u).mpr (by rwa [e])) us (tn.image j) ((inv u).mpr (by rwa [e]))
      exact e.symm.trans (congrArg (Finset.image h) eq)
    · intro m t tc ts tn ti
      have eq := m (t.image h) ((cpf t).mp tc) (Finset.image_mono h ts) (tn.image h) ((inv t).mp ti)
      simpa only [img_inv jh] using congrArg (Finset.image j) eq
  have memK (u : SPerm n) (A : Finset (AtomC n)) :
      A ∈ Kc n F u ↔ (∀ a ∈ A, a.val ∈ gAtoms n F u) ∧ A.biUnion AtomC.val ∈ cpfC n := by
    simp only [Kc,Finset.mem_filter,Finset.mem_powerset]
    apply and_congr_left
    intro _
    constructor
    · intro ss a ha; obtain ⟨s,hs,eq⟩ := Finset.mem_map.mp (ss ha)
      subst a; exact hs
    · intro m a ha; exact Finset.mem_map.mpr ⟨a.val,m a ha,rfl⟩
  refine ⟨fun a => congrArg AtomC.mk (img_inv jh a.val),fun a => congrArg AtomC.mk (img_inv hj a.val),?_⟩
  intro A
  rw [memK,memK]
  have bu : (A.image (atomMap h)).biUnion AtomC.val = (A.biUnion AtomC.val).image h := by
    ext q
    constructor
    · intro hq
      obtain ⟨b,hb,hq⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a,ha,hp⟩)
    · intro hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨a,ha,hp⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem (atomMap h) ha,Finset.mem_image_of_mem h hp⟩
  rw [bu,← cpf]
  apply and_congr_left
  intro _
  constructor
  · intro allA b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact (atoms a.val).mp (allA a ha)
  · intro allB a ha
    exact (atoms a.val).mpr (allB _ (Finset.mem_image_of_mem _ ha))

private theorem box_sign (v : SPerm n) (y : Vec n) (hy : ∀ j, y j ∈ ({-2,-1,0,1,2} : Finset ℤ)) :
    ∀ j, spAct v y j ∈ ({-2,-1,0,1,2} : Finset ℤ) := by
  intro j
  have hy' := hy (v.1.symm j)
  cases h : v.2 j <;> simp [spAct,h] at * <;> omega

private theorem v_left (v : SPerm n) : Function.LeftInverse (vMap (spInv v)) (vMap v) :=
  fun p => Prod.ext rfl (inv_act _ _)

private theorem v_right (v : SPerm n) : Function.LeftInverse (vMap v) (vMap (spInv v)) :=
  fun p => Prod.ext rfl (act_inv _ _)

private theorem vbox_fw (v : SPerm n) (p : Vec n × Vec n) (hp : p ∈ vbox n) :
    vMap v p ∈ vbox n := by
  simp only [vbox,Finset.mem_product,Fintype.mem_piFinset] at *
  exact ⟨hp.1,box_sign _ _ hp.2⟩

private theorem vface_fw {v : SPerm n} (hv : IsEven v) {s} (hs : IsFace n s) :
    IsFace n (s.image (vMap v)) := by
  obtain ⟨f,hf,hc,u,hu,rfl⟩ := hs
  refine ⟨f,hf,hc,spMul v u,even_mul hv hu,?_⟩
  simp [sigma,Finset.image_image,Function.comp_def,vMap,act_mul]

private theorem vface {v : SPerm n} (hv : IsEven v) (s) :
    IsFace n s ↔ IsFace n (s.image (vMap v)) :=
  ⟨vface_fw hv,fun hh => by simpa only [img_inv (v_left v)] using vface_fw (even_inv hv) hh⟩

private theorem wpart (F : Fold) (v : SPerm n) (hv : IsEven v) (w : SPerm n) :
    (∀ p, gAct n F (conj v w) (vMap v p) = vMap v (gAct n F w p)) ∧
    IsoKc (Kc n F w) (Kc n F (conj v w)) (atomMap (vMap v)) (atomMap (vMap (spInv v))) := by
  have act (p) : gAct n F (conj v w) (vMap v p) = vMap v (gAct n F w p) := by
    exact Prod.ext rfl (by
      change sF n F p.1 • spAct (conj v w) (spAct v p.2) = spAct v (sF n F p.1 • spAct w p.2)
      rw [act_conj,act_smul])
  refine ⟨act,transport_iso _ _ _ _ _ (v_left v) (v_right v) ?_ (vface hv) act⟩
  intro p
  exact ⟨vbox_fw v p,fun h => by simpa only [v_left v p] using vbox_fw (spInv v) _ h⟩

private abbrev flipV (x : Vec n) := spAct (epsL n) x

private theorem flip_at (x : Vec n) (j : Fin n) :
    flipV x j = if j.val + 1 = n then -x j else x j := by
  by_cases h : j.val+1=n <;> simp [flipV,spAct,epsL,h]

theorem flip_twice (x : Vec n) : flipV (flipV x) = x := by
  funext j; by_cases e : j.val+1=n <;> simp [flip_at,e]

private theorem flip_neg (x : Vec n) : flipV (-x) = -flipV x := by
  funext j; by_cases e : j.val+1=n <;> simp [flip_at,e]

private theorem flip_add (x y : Vec n) : flipV (x+y) = flipV x + flipV y := act_add _ _ _

private theorem flip_sub (x y : Vec n) : flipV (x-y) = flipV x - flipV y := by
  simp [sub_eq_add_neg,act_add,flip_neg]

private theorem flip_ev {i : ℕ} (hi : i<n) :
    flipV (ev n i) = if i+1=n then -ev n i else ev n i := by
  funext j
  by_cases e : j.val=i
  · simp [flip_at,ev,e,ite_apply]
  · simp [flip_at,ev,e,ite_apply]

private def forkIdx (n i : ℕ) := if i+2=n then n-1 else if i+1=n then n-2 else i

private theorem fork_spec (hn : 4 ≤ n) {i : ℕ} (hi : i<n) :
    forkIdx n i < n ∧ forkIdx n (forkIdx n i) = i ∧ col n (forkIdx n i) = col n i ∧
    flipV (alpha n i) = alpha n (forkIdx n i) := by
  refine ⟨by unfold forkIdx; split_ifs <;> omega,by unfold forkIdx; split_ifs <;> omega,
    by unfold forkIdx col; split_ifs <;> congr 1 <;> omega,?_⟩
  have chain (j : ℕ) (hj : j+2≤n) : alpha n j = ev n j - ev n (j+1) := if_pos hj
  have endRoot (j : ℕ) (hj : ¬j+2≤n) : alpha n j = ev n (n-2) + ev n (n-1) := if_neg hj
  by_cases pen : i+2=n
  · rw [show forkIdx n i = n-1 by simp [forkIdx,pen],chain i (by omega),endRoot (n-1) (by omega),
      flip_sub,flip_ev hi,flip_ev (show i+1<n by omega),if_neg (show i+1≠n by omega),
      if_pos (show i+1+1=n by omega),sub_neg_eq_add,show n-2=i by omega,show n-1=i+1 by omega]
  · by_cases last : i+1=n
    · rw [show forkIdx n i = n-2 by simp [forkIdx,pen,last],endRoot i (by omega),
        chain (n-2) (by omega),flip_add,flip_ev (show n-2<n by omega),flip_ev (show n-1<n by omega),
        if_neg (show n-2+1≠n by omega),if_pos (show n-1+1=n by omega),show n-2+1=n-1 by omega,
        sub_eq_add_neg]
    · rw [show forkIdx n i = i by simp [forkIdx,pen,last],chain i (by omega),flip_sub,
        flip_ev hi,flip_ev (show i+1<n by omega),if_neg last,if_neg (show i+1+1≠n by omega)]

private theorem signed_neg_comm (P Q : Prop) [Decidable P] [Decidable Q] (z : ℤ) :
    (if P then -(if Q then -z else z) else (if Q then -z else z)) =
      (if Q then -(if P then -z else z) else (if P then -z else z)) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

/-- Each colour product preserves the last coordinate line and its coordinate complement. -/
private theorem flip_color (hn : 4 ≤ n) (k : ℕ) (x : Vec n) :
    cCol n k (flipV x) = flipV (cCol n k x) := by
  let one := DNM1Aux.one n
  have fo (j : ℕ) (s : ℤ) : flipV (one j s) = one j (if j+1=n then -s else s) := by
    funext i
    simp only [flip_at,one,DNM1Aux.one]
    split_ifs <;> simp_all
  have basis (i : Fin n) : cCol n k (flipV (one i (x i))) = flipV (cCol n k (one i (x i))) := by
    rw [fo,DNM1Aux.color_basis hn k i i.isLt,DNM1Aux.color_basis hn k i i.isLt,fo]
    have eq : DNM1Aux.moved k (n-2) i + 1 = n ↔ i.val + 1 = n := by
      unfold DNM1Aux.moved; split_ifs <;> omega
    simp only [eq]
    exact congrArg (one (DNM1Aux.moved k (n-2) i))
      (signed_neg_comm (k = (n - 2) % 2 ∧ n - 2 ≤ i.val) (i.val + 1 = n) (x i))
  have addc (a b : Vec n) : cCol n k (a+b) = cCol n k a + cCol n k b := DNM1Aux.partial_add n k n a b
  have zeroC : cCol n k 0 = 0 := by
    have h := addc (0 : Vec n) 0
    simp only [zero_add] at h
    calc
      cCol n k 0 = (cCol n k 0 + cCol n k 0) - cCol n k 0 := by abel
      _ = 0 := by rw [← h,sub_self]
  have zeroF : flipV (0 : Vec n) = 0 := by funext j; simp [flip_at]
  have sums (s : Finset (Fin n)) : cCol n k (flipV (∑ i ∈ s, one i (x i))) =
      flipV (cCol n k (∑ i ∈ s, one i (x i))) := by
    induction s using Finset.induction_on with
    | empty => simp [zeroC,zeroF]
    | insert i s hi ih => simp only [Finset.sum_insert hi,flip_add,addc,basis,ih]
  have decomp : ∑ i : Fin n, one i (x i) = x := by
    funext j; simp [one,DNM1Aux.one,Finset.sum_apply,Fin.val_inj]
  simpa only [decomp] using sums Finset.univ

private theorem flip_marks (hn : 4 ≤ n) (a : Vec n) :
    special n (flipV a) = special n a ∧ negWhite n (flipV a) = negWhite n a := by
  have pos (i : ℕ) (hi : i<n) : flipV a = alpha n i ↔ a = alpha n (forkIdx n i) := by
    have e := (fork_spec hn hi).2.2.2
    constructor
    · intro h; simpa only [flip_twice,e] using congrArg flipV h
    · intro h; rw [h,← e,flip_twice]
  have neg (i : ℕ) (hi : i<n) : flipV a = -alpha n i ↔ a = -alpha n (forkIdx n i) := by
    have e := (fork_spec hn hi).2.2.2
    constructor
    · intro h; simpa only [flip_twice,flip_neg,e] using congrArg flipV h
    · intro h; rw [h,flip_neg,← e,flip_twice]
  have reindex (P Q : ℕ → Prop) (pq : ∀ i, i<n → (P i ↔ Q (forkIdx n i))) :
      (∃ i<n, P i) ↔ ∃ i<n, Q i := by
    constructor
    · rintro ⟨i,hi,h⟩; exact ⟨_,(fork_spec hn hi).1,(pq i hi).mp h⟩
    · rintro ⟨i,hi,h⟩
      obtain ⟨hb,he,_⟩ := fork_spec hn hi
      exact ⟨_,hb,(pq _ hb).mpr (he.symm ▸ h)⟩
  have boolExt (p q : Bool) (e : (p=true ↔ q=true)) : p=q := by
    cases p <;> cases q <;> simp_all
  constructor <;> apply boolExt <;>
    simp only [special,negWhite,List.any_eq_true,List.mem_range,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] <;>
    apply reindex <;> intro i hi <;> simp only [(fork_spec hn hi).2.2.1,pos i hi,neg i hi]

private theorem flip_R (hn : 4 ≤ n) (a : Vec n) : Rmap n (flipV a) = flipV (Rmap n a) := by
  cases hs : special n a <;> simp [Rmap,cox,(flip_marks hn a).1,hs,flip_neg,flip_color hn]

private theorem flip_F (hn : 4 ≤ n) (F : Fold) (a : Vec n) :
    Fmap n F (flipV a) = flipV (Fmap n F a) ∧ sF n F (flipV a) = sF n F a := by
  have s (b : Vec n) : Smap n (flipV b) = flipV (Smap n b) := by
    cases hs : negWhite n b <;> simp [Smap,(flip_marks hn b).2,hs,flip_color hn]
  cases F <;> simp [Fmap,sF,s,sS,sR,flip_R hn,(flip_marks hn _).1,(flip_marks hn _).2]

private theorem flip_coef (hn : 4 ≤ n) {i : ℕ} (hi : i<n) (x : Vec n) :
    coef2 n (forkIdx n i) (flipV x) = coef2 n i x := by
  have total (y : Vec n) : ∑ j, y j = (∑ j : Fin n, if j.val+2≤n then y j else 0) +
      (∑ j : Fin n, if j.val+1=n then y j else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have bound := j.isLt
    split_ifs <;> simp_all <;> omega
  have pre (t : ℕ) (ht : t+2 ≤ n) :
      (∑ j : Fin n, if j.val ≤ t then flipV x j else 0) = ∑ j : Fin n, if j.val≤t then x j else 0 := by
    apply Finset.sum_congr rfl; intro j _
    simp only [flip_at]; split_ifs <;> simp_all <;> omega
  have lower : (∑ j : Fin n, if j.val+2≤n then flipV x j else 0) =
      ∑ j : Fin n, if j.val+2≤n then x j else 0 := by
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : j.val+2≤n
    · simp [flip_at,hj,show j.val+1≠n by omega]
    · simp [hj]
  have last : (∑ j : Fin n, if j.val+1=n then flipV x j else 0) =
      -(∑ j : Fin n, if j.val+1=n then x j else 0) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val+1=n <;> simp [flip_at,hj]
  by_cases small : i+3≤n
  · simp [forkIdx,show i+1≠n by omega,show i+2≠n by omega,coef2,small,pre i (by omega)]
  · by_cases pen : i+2=n
    · simp only [forkIdx,if_pos pen,coef2,if_neg small,if_pos pen,
        if_neg (show ¬ n-1+3≤n by omega),if_neg (show n-1+2≠n by omega)]
      rw [total (flipV x),lower,last]; abel
    · simp only [forkIdx,if_neg pen,if_pos (show i+1=n by omega),coef2,if_neg small,
        if_neg (show ¬ n-2+3≤n by omega),if_pos (show n-2+2=n by omega)]
      rw [total x,lower,last]; abel

private theorem flip_compat (hn : 4 ≤ n) {a b : Vec n} (h : fzCompat n a b) :
    fzCompat n (flipV a) (flipV b) := by
  obtain ⟨k,i,hi,ha,hb⟩ := h
  have c : Function.Commute (Rmap n) (flipV (n := n)) := flip_R hn
  refine ⟨k,forkIdx n i,(fork_spec hn hi).1,?_,?_⟩
  · rw [c.iterate_left k a,ha,flip_neg,(fork_spec hn hi).2.2.2]
  · rw [c.iterate_left k b,flip_coef hn hi,hb]

private theorem flip_apos (hn : 4 ≤ n) {a : Vec n} (ha : a ∈ aPos n) : flipV a ∈ aPos n := by
  rw [aPos,Finset.mem_union] at ha ⊢
  rcases ha with hp | hm
  · left
    obtain ⟨⟨i,j,b⟩,hij,rfl⟩ := Finset.mem_image.mp hp
    have lt : i<j := (Finset.mem_filter.mp hij).2
    refine Finset.mem_image.mpr ⟨(i,j,if j.val+1=n then !b else b),by simpa using hij,?_⟩
    have il : i.val+1≠n := by have := j.isLt; change i.val < j.val at lt; omega
    cases b <;> by_cases jl : j.val+1=n <;>
      simp [act_add,flip_neg,flip_ev i.isLt,flip_ev j.isLt,il,jl]
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hb,_,_,he⟩ := fork_spec hn (Finset.mem_range.mp hi)
    exact Or.inr (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr hb,by rw [flip_neg,he]⟩)

private theorem eface_fw (bij : BIJ) (poly : POLYS) (hn : 4 ≤ n) {s} (hs : IsFace n s) :
    IsFace n (s.image (eMap n)) := by
  classical
  obtain ⟨f,hf,hc,u,hu,rfl⟩ := hs
  have onto := (bij n hn).1
  have chooseE (E : PE) (h : E ∈ f) : ∃ D ∈ polyElems n, Theta n D = flipV (Theta n E) := by
    have hT : Theta n E ∈ aPos n := onto ▸ Finset.mem_image_of_mem _ (hf h)
    have hD := flip_apos hn hT
    rwa [← onto,Finset.mem_image] at hD
  let d (E : PE) := if he : E ∈ f then (chooseE E he).choose else E
  have de (E : PE) (he : E ∈ f) : d E ∈ polyElems n ∧ Theta n (d E) = flipV (Theta n E) := by
    simpa [d,he] using (chooseE E he).choose_spec
  obtain ⟨_,xr,inj⟩ := poly bij n hn
  have frames (E : PE) (he : E ∈ f) : xtwo n (d E) = flipV (xtwo n E) := by
    let x := xtwo n (d E)
    let y := flipV (xtwo n E)
    have eq : x - cox n x = y - cox n y := by
      calc
        x - cox n x = (2 : ℤ) • Theta n (d E) := xr _ (de E he).1
        _ = flipV ((2 : ℤ) • Theta n E) := by
          rw [(de E he).2]
          exact (act_smul (epsL n) 2 (Theta n E)).symm
        _ = flipV (xtwo n E - cox n (xtwo n E)) := congrArg flipV (xr E (hf he)).symm
        _ = y - cox n y := by simp only [y,flip_sub,cox,flip_color hn]
    have z := inj (x-y) (by
      rw [DNM1Aux.cox_sub]
      funext j
      have heq := congrFun eq j
      simp only [Pi.sub_apply] at heq ⊢
      omega)
    exact sub_eq_zero.mp z
  refine ⟨f.image d,?_,?_,conj (epsL n) u,even_conj _ hu,?_⟩
  · intro D hD; obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hD; exact (de E hE).1
  · intro D hD Q hQ ne
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hQ
    rw [(de E hE).2,(de B hB).2]
    exact flip_compat hn (hc E hE B hB (fun eq => ne (congrArg d eq)))
  · simp only [sigma,Finset.image_image,Function.comp_apply]
    apply Finset.image_congr
    intro E he
    simp [Function.comp_def,eMap,(de E he).2,frames E he,act_conj]

private theorem e_left : Function.LeftInverse (eMap n) (eMap n) :=
  fun p => Prod.ext (flip_twice p.1) (flip_twice p.2)

private theorem eface (bij : BIJ) (poly : POLYS) (hn : 4 ≤ n) (s) :
    IsFace n s ↔ IsFace n (s.image (eMap n)) :=
  ⟨eface_fw bij poly hn,fun h => by simpa only [img_inv e_left] using eface_fw bij poly hn h⟩

private theorem epart (bij : BIJ) (poly : POLYS) (hn : 4 ≤ n) (F : Fold) (w : SPerm n) :
    (∀ p, gAct n F (conj (epsL n) w) (eMap n p) = eMap n (gAct n F w p)) ∧
    IsoKc (Kc n F w) (Kc n F (conj (epsL n) w)) (atomMap (eMap n)) (atomMap (eMap n)) := by
  have act (p) : gAct n F (conj (epsL n) w) (eMap n p) = eMap n (gAct n F w p) := by
    apply Prod.ext (flip_F hn F p.1).1
    change sF n F (flipV p.1) • spAct (conj (epsL n) w) (spAct (epsL n) p.2) =
      spAct (epsL n) (sF n F p.1 • spAct w p.2)
    rw [(flip_F hn F p.1).2,act_conj,act_smul]
  have box (p : Vec n × Vec n) (hp : p ∈ vbox n) : eMap n p ∈ vbox n := by
    simp only [vbox,Finset.mem_product,Fintype.mem_piFinset] at *
    exact ⟨flip_apos hn hp.1,box_sign _ _ hp.2⟩
  exact ⟨act,transport_iso _ _ _ _ _ e_left e_left (fun p => ⟨box p,fun h => by
    simpa only [e_left p] using box _ h⟩) (eface bij poly hn) act⟩

private theorem compose_iso {K L M : Finset (Finset (AtomC n))} {f j g k}
    (a : IsoKc K L f j) (b : IsoKc L M g k) : IsoKc K M (g ∘ f) (j ∘ k) := by
  classical
  refine ⟨fun s => by simp [a.1,b.1],fun s => by simp [a.2.1,b.2.1],fun A => ?_⟩
  simpa only [Finset.image_image] using (a.2.2 A).trans (b.2.2 (A.image f))

private def atStep (u : SPerm n) (a : Fin n) (k : ℕ) := (u.1 ^ k) a

private theorem step_add (u : SPerm n) (a : Fin n) (i j : ℕ) :
    atStep u a (i+j) = atStep u (atStep u a j) i := by simp [atStep,pow_add,Equiv.Perm.mul_apply]

private theorem step_succ (u : SPerm n) (a : Fin n) (i : ℕ) :
    atStep u a (i+1) = u.1 (atStep u a i) := by simp [atStep,pow_succ',Equiv.Perm.mul_apply]

private theorem has_period (u : SPerm n) (a : Fin n) : ∃ k, 0 < k ∧ atStep u a k = a :=
  ⟨orderOf u.1,orderOf_pos _,by simp [atStep,pow_orderOf_eq_one]⟩

noncomputable def period (u : SPerm n) (a : Fin n) := Nat.find (has_period u a)

private theorem period_spec (u : SPerm n) (a : Fin n) :
    0 < period u a ∧ atStep u a (period u a) = a := Nat.find_spec (has_period u a)

private theorem step_mod (u : SPerm n) (a : Fin n) (k : ℕ) :
    atStep u a (k % period u a) = atStep u a k := by
  have mult (t : ℕ) : atStep u a (t * period u a) = a := by
    induction t with
    | zero => simp [atStep]
    | succ t ih => rw [Nat.succ_mul,step_add,(period_spec u a).2,ih]
  conv_rhs => rw [← Nat.mod_add_div k (period u a)]
  rw [Nat.mul_comm (period u a),step_add,mult]

private theorem tour_inj (u : SPerm n) (a : Fin n) :
    Function.Injective (fun k : Fin (period u a) => atStep u a k) := by
  have block {k l : ℕ} (lt : k < l) (hl : l < period u a) (eq : atStep u a k = atStep u a l) : False := by
    rw [show l=k+(l-k) by omega,step_add] at eq
    have ret := (u.1 ^ k).injective eq
    have low : period u a ≤ l-k := Nat.find_min' (has_period u a) ⟨by omega,ret.symm⟩
    omega
  intro i j e
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (block h j.isLt e).elim
  · exact h
  · exact (block h i.isLt e.symm).elim

private theorem period_le (u : SPerm n) (a : Fin n) : period u a ≤ n := by
  simpa using Fintype.card_le_of_injective _ (tour_inj u a)

private theorem mem_cyc (u : SPerm n) (a b : Fin n) :
    b ∈ cyc u a ↔ ∃ k, atStep u a k = b := by
  constructor
  · intro h; obtain ⟨k,_,eq⟩ := Finset.mem_image.mp h; exact ⟨k,eq⟩
  · rintro ⟨k,rfl⟩
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (lt_of_lt_of_le
      (Nat.mod_lt _ (period_spec u a).1) (period_le u a)),step_mod u a k⟩

private theorem self_mem (u : SPerm n) (a : Fin n) : a ∈ cyc u a :=
  (mem_cyc u a a).mpr ⟨0,by simp [atStep]⟩

private theorem cyc_step (u : SPerm n) (a : Fin n) (k : ℕ) : cyc u (atStep u a k) = cyc u a := by
  ext b
  rw [mem_cyc,mem_cyc]
  constructor
  · rintro ⟨j,rfl⟩; exact ⟨_,step_add u a j k⟩
  · rintro ⟨j,rfl⟩
    let r := k % period u a
    have hr : r ≤ period u a := (Nat.mod_lt _ (period_spec u a).1).le
    refine ⟨j + (period u a - r),?_⟩
    rw [← step_mod u a k,← step_add, Nat.add_assoc, Nat.sub_add_cancel hr,step_add,(period_spec u a).2]

private theorem cyc_card (u : SPerm n) (a : Fin n) : (cyc u a).card = period u a := by
  have e : cyc u a = Finset.univ.map ⟨_,tour_inj u a⟩ := by
    ext b
    rw [mem_cyc]
    simp only [Finset.mem_map,Finset.mem_univ,true_and,Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨⟨_,Nat.mod_lt _ (period_spec u a).1⟩,step_mod u a k⟩
    · rintro ⟨k,rfl⟩; exact ⟨k.val,rfl⟩
  simp [e]

private abbrev Cycles (u : SPerm n) := {C : Finset (Fin n) // C ∈ Finset.univ.image (cyc u)}

noncomputable def base {u : SPerm n} (C : Cycles u) : Fin n :=
  Classical.choose (Finset.mem_image.mp C.property)

private theorem base_spec {u : SPerm n} (C : Cycles u) : cyc u (base C) = C.val :=
  (Classical.choose_spec (Finset.mem_image.mp C.property)).2

private def orbitOf (u : SPerm n) (i : Fin n) : Cycles u :=
  ⟨cyc u i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private def keyC {u : SPerm n} (C : Cycles u) := (C.val.card,decide ((C.val.filter (fun j => u.2 j = true)).card % 2 = 1))

private theorem period_base {u : SPerm n} (C : Cycles u) : period u (base C) = C.val.card := by
  rw [← cyc_card,base_spec]

abbrev Positions (u : SPerm n) := (C : Cycles u) × Fin C.val.card
noncomputable def place (u : SPerm n) (p : Positions u) := atStep u (base p.1) p.2

private theorem orbit_place (u : SPerm n) (C : Cycles u) (k : ℕ) :
    orbitOf u (atStep u (base C) k) = C := Subtype.ext ((cyc_step _ _ _).trans (base_spec C))

noncomputable def coords (u : SPerm n) : Positions u ≃ Fin n := by
  classical
  apply Equiv.ofBijective (place u)
  constructor
  · rintro ⟨C,i⟩ ⟨D,j⟩ h
    have eq : C=D := (orbit_place u C i).symm.trans ((congrArg (orbitOf u) h).trans (orbit_place u D j))
    subst D
    have h' := @tour_inj n u (base C) ⟨i.val,by rw [period_base]; exact i.isLt⟩
      ⟨j.val,by rw [period_base]; exact j.isLt⟩ h
    exact congrArg (Sigma.mk C) (Fin.ext (congrArg (fun q : Fin (period u (base C)) => q.val) h'))
  · intro i
    let C := orbitOf u i
    have hi : i ∈ cyc u (base C) := by rw [base_spec]; exact self_mem u i
    obtain ⟨k,heq⟩ := (mem_cyc _ _ _).mp hi
    refine ⟨⟨C,⟨k % period u (base C),?_⟩⟩,(step_mod u (base C) k).trans heq⟩
    rw [← period_base C]; exact Nat.mod_lt _ (period_spec _ _).1

private theorem coords_mk (u : SPerm n) (C : Cycles u) (k : Fin C.val.card) :
    coords u ⟨C,k⟩ = atStep u (base C) k := rfl

private abbrev CycleKey := ℕ × Bool
private abbrev FiberC (u : SPerm n) (t : CycleKey) := {C : Cycles u // keyC C = t}
private abbrev FiberI (u : SPerm n) (t : CycleKey) := {i : Fin n // keyC (orbitOf u i) = t}

private noncomputable def splitFiber (u : SPerm n) (t : CycleKey) :
    FiberC u t × Fin t.1 ≃ FiberI u t := by
  let f (p : FiberC u t × Fin t.1) : FiberI u t :=
    ⟨atStep u (base p.1.val) p.2,by rw [orbit_place]; exact p.1.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨⟨C,hC⟩,i⟩ ⟨⟨D,hD⟩,j⟩ h
    have e : atStep u (base C) i = atStep u (base D) j := congrArg Subtype.val h
    have cd : C=D := (orbit_place u C i).symm.trans ((congrArg (orbitOf u) e).trans (orbit_place u D j))
    subst D
    have len : C.val.card = t.1 := congrArg Prod.fst hC
    have ij := @tour_inj n u (base C) ⟨i.val,by rw [period_base,len]; exact i.isLt⟩
      ⟨j.val,by rw [period_base,len]; exact j.isLt⟩ e
    exact Prod.ext rfl (Fin.ext (congrArg (fun q : Fin (period u (base C)) => q.val) ij))
  · rintro ⟨i,hi⟩
    obtain ⟨⟨C,k⟩,rfl⟩ := (coords u).surjective i
    rw [coords_mk,orbit_place] at hi
    have len : C.val.card = t.1 := congrArg Prod.fst hi
    exact ⟨(⟨C,hi⟩,Fin.cast len k),Subtype.ext rfl⟩

private theorem fiber_count (u : SPerm n) (t : CycleKey) :
    Fintype.card (FiberI u t) = ((sctype u).filter (· = t)).card := by
  classical
  change Fintype.card {i : Fin n // keyC (orbitOf u i) = t} = _
  rw [Fintype.card_subtype]
  let f := fun i : Fin n => keyC (orbitOf u i)
  have counts (s : Multiset (Fin n)) :
      ((s.map f).filter (· = t)).card = (s.filter (fun i => f i = t)).card := by
    induction s using Multiset.induction_on
    · simp
    · rename_i a s ih
      by_cases e : f a = t <;> simp [e,ih]
  exact (counts Finset.univ.val).symm

private noncomputable def matchCycles {u v : SPerm n} (h : sctype u = sctype v) (t : CycleKey) :
    FiberC u t ≃ FiberC v t := by
  classical
  apply Fintype.equivOfCardEq
  have hi : Fintype.card (FiberI u t) = Fintype.card (FiberI v t) := by rw [fiber_count,h,fiber_count]
  have hu := Fintype.card_congr (splitFiber u t)
  have hv := Fintype.card_congr (splitFiber v t)
  simp only [Fintype.card_prod,Fintype.card_fin] at hu hv
  by_cases ht : 0 < t.1
  · exact Nat.eq_of_mul_eq_mul_right ht (hu.trans (hi.trans hv.symm))
  · have empty (w : SPerm n) : IsEmpty (FiberC w t) :=
      ⟨fun C => by
        have pos := (period_spec w (base C.val)).1
        have len : C.val.val.card = t.1 := congrArg Prod.fst C.property
        rw [period_base,len] at pos; exact ht pos⟩
    haveI := empty u
    haveI := empty v
    simp

private noncomputable def pairCycles {u v : SPerm n} (h : sctype u = sctype v) : Cycles u ≃ Cycles v :=
  (Equiv.sigmaFiberEquiv (keyC (u := u))).symm.trans
    ((Equiv.sigmaCongrRight (matchCycles h)).trans (Equiv.sigmaFiberEquiv (keyC (u := v))))

private theorem pair_key {u v : SPerm n} (h : sctype u = sctype v) (C : Cycles u) :
    keyC (pairCycles h C) = keyC C := ((matchCycles h (keyC C)) ⟨C,rfl⟩).property

private noncomputable def renamePos {u v : SPerm n} (h : sctype u = sctype v) : Positions u ≃ Positions v := by
  let f (p : Positions u) : Positions v :=
    ⟨pairCycles h p.1,Fin.cast (congrArg Prod.fst (pair_key h p.1)).symm p.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨C,i⟩ ⟨D,j⟩ e
    have cd : C = D := (pairCycles h).injective (congrArg Sigma.fst e)
    subst D
    have ij : i.val = j.val := congrArg (fun p : Positions v => p.2.val) e
    exact congrArg (Sigma.mk C) (Fin.ext ij)
  · rintro ⟨D,j⟩
    obtain ⟨C,rfl⟩ := (pairCycles h).surjective D
    exact ⟨⟨C,Fin.cast (congrArg Prod.fst (pair_key h C)) j⟩,rfl⟩

private noncomputable def rename {u v : SPerm n} (h : sctype u = sctype v) : Fin n ≃ Fin n :=
  (coords u).symm.trans ((renamePos h).trans (coords v))

private theorem rename_step {u v : SPerm n} (h : sctype u = sctype v) (C : Cycles u) (k : ℕ) :
    rename h (atStep u (base C) k) = atStep v (base (pairCycles h C)) k := by
  let i : Fin C.val.card := ⟨k % C.val.card,Nat.mod_lt _ (period_base C ▸ (period_spec u (base C)).1)⟩
  have key : (pairCycles h C).val.card = C.val.card := congrArg Prod.fst (pair_key h C)
  have src : coords u ⟨C,i⟩ = atStep u (base C) k := by
    change atStep u _ (k % C.val.card) = _; rw [← period_base,step_mod]
  rw [← src]
  simp only [rename,Equiv.trans_apply,Equiv.symm_apply_apply]
  change atStep v (base (pairCycles h C)) (k % C.val.card) = _
  rw [← key,← period_base,step_mod]

private theorem rename_next {u v : SPerm n} (h : sctype u = sctype v) (i : Fin n) :
    rename h (u.1 i) = v.1 (rename h i) := by
  obtain ⟨⟨C,k⟩,rfl⟩ := (coords u).surjective i
  rw [coords_mk,← step_succ,rename_step,rename_step,step_succ]

noncomputable def tally (u : SPerm n) (C : Cycles u) (k : ℕ) :=
  ((Finset.range k).filter fun r => u.2 (atStep u (base C) r) = true).card

private theorem tally_succ (u : SPerm n) (C : Cycles u) (k : ℕ) : tally u C (k+1) =
    tally u C k + if u.2 (atStep u (base C) k) then 1 else 0 := by
  have no : k ∉ (Finset.range k).filter (fun r => u.2 (atStep u (base C) r) = true) :=
    fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have rangeEq : Finset.range (k+1) = insert k (Finset.range k) := by
    ext j; simp only [Finset.mem_range,Finset.mem_insert]; omega
  cases e : u.2 (atStep u (base C) k) <;>
    simp [tally,rangeEq,Finset.filter_insert,e,Finset.card_insert_of_notMem,no]

private theorem tally_full (u : SPerm n) (C : Cycles u) :
    tally u C C.val.card = (C.val.filter (fun j => u.2 j = true)).card := by
  apply Finset.card_bij (fun k _ => atStep u (base C) k)
  · intro k hk
    refine Finset.mem_filter.mpr ⟨?_,(Finset.mem_filter.mp hk).2⟩
    rw [← base_spec C,mem_cyc]; exact ⟨k,rfl⟩
  · intro k hk l hl eq
    have bound (r) (hr : r ∈ (Finset.range C.val.card).filter (fun i => u.2 (atStep u (base C) i) = true)) :
        r < period u (base C) := by rw [period_base]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    exact congrArg Fin.val (@tour_inj n u (base C) ⟨k,bound k hk⟩ ⟨l,bound l hl⟩ eq)
  · intro j hj
    obtain ⟨hm,hj⟩ := Finset.mem_filter.mp hj
    rw [← base_spec C,mem_cyc] at hm
    obtain ⟨k,rfl⟩ := hm
    let r := k % period u (base C)
    have eq : atStep u (base C) r = atStep u (base C) k := step_mod _ _ _
    refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,by rwa [eq]⟩,eq⟩
    rw [← period_base]; exact Nat.mod_lt _ (period_spec _ _).1

noncomputable def bit {u v : SPerm n} (h : sctype u = sctype v) (C : Cycles u) (k : ℕ) : Bool :=
  decide ((tally u C k + tally v (pairCycles h C) k) % 2 = 1)

private theorem bit_full {u v : SPerm n} (h : sctype u = sctype v) (C : Cycles u) :
    bit h C C.val.card = bit h C 0 := by
  let D := pairCycles h C
  let a := (C.val.filter (fun j => u.2 j = true)).card
  let b := (D.val.filter (fun j => v.2 j = true)).card
  have e : decide (b % 2 = 1) = decide (a % 2 = 1) := congrArg Prod.snd (pair_key h C)
  have sum : (a+b) % 2 ≠ 1 := by
    by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> simp_all <;> omega
  have len : D.val.card = C.val.card := congrArg Prod.fst (pair_key h C)
  have hu : tally u C C.val.card = a := tally_full u C
  have hv : tally v D C.val.card = b := len ▸ tally_full v D
  change decide ((tally u C C.val.card + tally v D C.val.card) % 2 = 1) =
    decide ((tally u C 0 + tally v D 0) % 2 = 1)
  rw [hu,hv]
  simp [sum,tally]

private noncomputable def positionBit {u v : SPerm n} (h : sctype u = sctype v) (p : Positions u) :=
  bit h p.1 p.2

/-- Parity of the sign discrepancies strictly before this position on the two matched cycles. -/
noncomputable def phase {u v : SPerm n} (h : sctype u = sctype v) (i : Fin n) :=
  positionBit h ((coords u).symm i)

private theorem phase_coord {u v : SPerm n} (h : sctype u = sctype v) (q : Positions u) :
    phase h (coords u q) = positionBit h q := by
  unfold phase
  rw [Equiv.symm_apply_apply]

private theorem phase_at {u v : SPerm n} (h : sctype u = sctype v) (C : Cycles u) (k : ℕ) (hk : k ≤ C.val.card) :
    phase h (atStep u (base C) k) = bit h C k := by
  have small (j : ℕ) (hj : j<C.val.card) : phase h (atStep u (base C) j) = bit h C j := by
    let r : Fin C.val.card := ⟨j,hj⟩
    calc
      phase h (atStep u (base C) j) = phase h (coords u ⟨C,r⟩) :=
        congrArg (phase h) (coords_mk u C r).symm
      _ = positionBit h ⟨C,r⟩ := phase_coord h ⟨C,r⟩
      _ = bit h C j := rfl
  rcases hk.lt_or_eq with hl|rfl
  · exact small k hl
  · rw [bit_full,← period_base C,(period_spec u (base C)).2]
    simpa [atStep] using small 0 (period_base C ▸ (period_spec u (base C)).1)

private theorem phase_next {u v : SPerm n} (h : sctype u = sctype v) (i : Fin n) :
    phase h (u.1 i) = ((phase h i != u.2 i) != v.2 (rename h i)) := by
  obtain ⟨⟨C,k⟩,rfl⟩ := (coords u).surjective i
  rw [coords_mk,← step_succ,phase_at h C (k.val+1) k.isLt,phase_at h C k.val k.isLt.le,rename_step]
  simp only [bit,tally_succ]
  cases a : u.2 (atStep u (base C) k) <;> cases b : v.2 (atStep v (base (pairCycles h C)) k) <;>
    by_cases e : (tally u C k + tally v (pairCycles h C) k) % 2 = 1 <;>
      simp [a,b,e] <;> omega

private theorem mul_conj_of {b u v : SPerm n} (e : spMul b u = spMul v b) : conj b u = v := by
  rw [conj,e]
  apply Prod.ext
  · ext j; simp [spMul,spInv]
  · funext j
    change ((v.2 j != b.2 (v.1.symm j)) != b.2 (b.1 (b.1.symm (v.1.symm j)))) = v.2 j
    rw [Equiv.apply_symm_apply]
    cases v.2 j <;> cases b.2 (v.1.symm j) <;> rfl

private theorem signed_conjugator {u v : SPerm n} (h : sctype u = sctype v) : ∃ b, conj b u = v := by
  let τ := rename h
  let b : SPerm n := (τ,fun j => phase h (u.1 (τ.symm j)))
  refine ⟨b,mul_conj_of ?_⟩
  apply Prod.ext
  · apply Equiv.ext; intro i; exact rename_next h i
  · funext j
    let i := τ.symm j
    have back : τ.symm (v.1.symm j) = u.1.symm i := by
      apply τ.injective
      apply v.1.injective
      simpa [τ,i] using rename_next h (u.1.symm i)
    have eq := phase_next h i
    have ij : rename h i = j := τ.apply_symm_apply _
    rw [ij] at eq
    change (phase h (u.1 i) != u.2 i) = (v.2 j != phase h (u.1 (τ.symm (v.1.symm j))))
    rw [back,Equiv.apply_symm_apply,eq]
    cases phase h i <;> cases u.2 i <;> cases v.2 j <;> rfl

private theorem odd_mul_eps {b : SPerm n} (hn : 4 ≤ n) (h : ¬ IsEven b) : IsEven (spMul b (epsL n)) := by
  have cnt : count (epsL n) = 1 := by
    let j : Fin n := ⟨n-1,by omega⟩
    have he : (Finset.univ.filter (fun i => (epsL n).2 i = true)) = {j} := by
      ext i
      simp only [epsL,decide_eq_true_eq,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      rw [Fin.ext_iff]; dsimp [j]; omega
    simp [count,he]
  change ¬ count b % 2 = 0 at h
  change count _ % 2 = 0
  rw [count_mul,cnt]; omega

private theorem mul_assoc' (a b c : SPerm n) : spMul (spMul a b) c = spMul a (spMul b c) := by
  apply Prod.ext
  · rfl
  · funext j
    change (((a.2 j != b.2 (a.1.symm j)) != c.2 (b.1.symm (a.1.symm j)))) =
      (a.2 j != (b.2 (a.1.symm j) != c.2 (b.1.symm (a.1.symm j))))
    cases a.2 j <;> cases b.2 (a.1.symm j) <;> cases c.2 (b.1.symm (a.1.symm j)) <;> rfl

private theorem eps_cancel (b : SPerm n) : spMul (spMul b (epsL n)) (epsL n) = b := by
  apply Prod.ext
  · ext i; rfl
  · funext j
    let s := decide ((b.1.symm j).val + 1=n)
    change ((b.2 j != s) != s) = b.2 j
    cases b.2 j <;> cases s <;> rfl

private theorem conj_swap (b w : SPerm n) :
    conj (spMul b (epsL n)) (conj (epsL n) w) = conj b w := by
  apply mul_conj_of
  have cancel (a v : SPerm n) : spMul (spMul a (spInv v)) v = a := by
    apply Prod.ext
    · ext i; simp [spMul,spInv]
    · funext j
      let s := v.2 (v.1 (a.1.symm j))
      change ((a.2 j != s) != s) = a.2 j
      cases a.2 j <;> cases s <;> rfl
  have invε : spInv (epsL n) = epsL n := rfl
  simp only [conj,invε,← mul_assoc',eps_cancel,cancel]

theorem proof : CONJ := by
  classical
  intro bij poly n hn F
  refine ⟨fun v hv => ⟨vface hv,fun w hw => ⟨even_conj _ hw,wpart F v hv w⟩⟩,
    eface bij poly hn,fun w hw => ⟨even_conj _ hw,epart bij poly hn F w⟩,?_⟩
  intro w w' hw _ eq
  obtain ⟨b,rfl⟩ := signed_conjugator eq
  by_cases hb : IsEven b
  · exact ⟨_,_,(wpart F b hb w).2⟩
  · have iso := compose_iso (epart bij poly hn F w).2
      ((wpart F (spMul b (epsL n)) (odd_mul_eps hn hb) (conj (epsL n) w)).2)
    rw [conj_swap] at iso
    exact ⟨_,_,iso⟩

end DNM8Aux

theorem unitProof_CONJ : DNM8.CONJ := by
  exact DNM8Aux.proof
