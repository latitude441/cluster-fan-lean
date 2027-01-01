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
public import Library.Base002.JoinLinks
public import Library.Base011.Main
public import Library.Base010.Glueing
public import Library.Base010.PureConn
public import Library.Base010.Main
public import Library.Base010.Links
public import Library.StepsL1l.M048
public import Library.StepsL1l.M134

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace ZVV1Aux

open L40MS L40VVQ

abbrev V (p n e : List ℕ) := VVx p.length n.length e.length (rk p n e + 1)
private abbrev Items (e : List ℕ) := Fin e.length → Option (Bool × Bool)

private theorem swapRank (p n e : List ℕ) : rk n p e = rk p n e := by
  simp only [rk, Nat.add_comm n.sum p.sum]

def item : Option (Bool × Bool) → Option (Bool × Bool) := Option.map Prod.swap
def items {k : ℕ} (I : Fin k → Option (Bool × Bool)) := fun i => item (I i)

@[simp] private theorem item_none (x) : item x = none ↔ x = none := by
  cases x <;> simp [item]

@[simp] private theorem item_twice (x) : item (item x) = x := by
  cases x <;> rfl

@[simp] private theorem item_inj (x y) : item x = item y ↔ x = y :=
  ⟨fun h => by simpa using congrArg item h, congrArg item⟩

@[simp] private theorem items_twice {k} (I : Fin k → Option (Bool × Bool)) :
    items (items I) = I := funext fun i => item_twice (I i)

private theorem fst_item (x) : (item x).map Prod.fst = x.map Prod.snd := by cases x <;> rfl
private theorem snd_item (x) : (item x).map Prod.snd = x.map Prod.fst := by cases x <;> rfl

@[simp] private theorem capU_items (e) (I : Items e) : capU e (items I) = capU e I := by
  unfold capU
  apply Finset.sum_congr rfl
  intro i _
  cases hi : I i <;> simp [items, hi, item]

@[simp] private theorem orient_items {k} (I : Fin k → Option (Bool × Bool)) (s) :
    orientIn (items I) s = halfIn I s := by simp [orientIn, halfIn, items, fst_item]
@[simp] private theorem half_items {k} (I : Fin k → Option (Bool × Bool)) (s) :
    halfIn (items I) s = orientIn I s := by simp [orientIn, halfIn, items, snd_item]
@[simp] private theorem avoids_items {k} (I : Fin k → Option (Bool × Bool)) (s) :
    avoids (items I) s = avoids I s := by simp [avoids, items]
@[simp] private theorem incl_items {k} (I J : Fin k → Option (Bool × Bool)) :
    inclI (items I) (items J) = inclI I J := by simp [inclI, items]
@[simp] private theorem disj_items {k} (I J : Fin k → Option (Bool × Bool)) :
    disjI (items I) (items J) = disjI I J := by simp [disjI, items]

private def flipN {a b c} : MVx a b c → MVx b a c
  | .F s u => .T s u
  | .T s u => .F s u
  | .D s u t v => .D t v s u

private def rho (p n e : List ℕ) : V p n e → V n p e
  | .N v => .N (flipN v)
  | .C al I => .C ⟨rk p n e - beta e al.val I, by
      rw [swapRank p n e]; exact Nat.lt_succ_of_le (Nat.sub_le ..)⟩ (items I)

private theorem mirror_beta {e} {N a : ℕ} {I : Items e} (h : beta e a I ≤ N) :
    beta e (N - beta e a I) (items I) = N - a := by
  simp only [beta, capU_items] at *
  omega

private theorem cutFBound {p n e : List ℕ} {s u}
    (h : L40VVQ.isVx p n e (.N (.F s u)) = true) : levF p e s u + 1 ≤ rk p n e := by
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)

private theorem cutTBound {p n e : List ℕ} {t v}
    (h : L40VVQ.isVx p n e (.N (.T t v)) = true) : levT n e t v + 1 ≤ rk p n e := by
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)

private theorem capBound {p n e : List ℕ} {a I}
    (h : L40VVQ.isVx p n e (.C a I) = true) : beta e a.val I ≤ rk p n e := by
  simp only [L40VVQ.isVx, L40VVQ.qv, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.2

private theorem part_size (e : List ℕ) (u v : Fin e.length → Option Bool)
    (hs : ∀ i, (u i).isSome ≠ (v i).isSome) : lsize e u + lsize e v = e.sum := by
  induction e with
  | nil => simp [lsize]
  | cons x e ih =>
    have ht := ih (fun i => u i.succ) (fun i => v i.succ) (fun i => hs i.succ)
    rw [BASEMSAux.size_cons, BASEMSAux.size_cons, List.sum_cons, ← ht]
    have h0 := hs 0
    cases hu : (u 0).isSome <;> cases hv : (v 0).isSome <;>
      simp only [hu, hv, ne_eq, not_true_eq_false, Bool.false_eq_true, ite_true, ite_false] at h0 ⊢ <;> omega

private theorem taus {p n e : List ℕ} {s u t v}
    (h : L40VVQ.isVx p n e (.N (.D s u t v)) = true) :
    tau p e s u + tau n e t v = rk p n e := by
  simp only [L40VVQ.isVx, Bool.and_eq_true, decide_eq_true_eq] at h
  have ht := part_size _ _ _ h.1.2
  simp only [tau, BASEMSAux.total_size p s h.1.1.1, BASEMSAux.total_size n t h.1.1.2, rk]
  omega

private theorem evenSub {N L : ℕ} (hn : N % 2 = 0) (hl : L ≤ N) :
    (N-L) % 2 = 0 ↔ L % 2 = 0 := by omega

theorem valid {p n e : List ℕ} (even : rk p n e % 2 = 0) (x : V p n e)
    (h : L40VVQ.isVx p n e x = true) : L40VVQ.isVx n p e (rho p n e x) = true := by
  cases x with
  | N x =>
    cases x with
    | F s u =>
      change L40VVQ.isVx n p e (.N (.T s u)) = true
      simp only [L40VVQ.isVx, L40VVQ.qv, Bool.and_eq_true, decide_eq_true_eq, swapRank p n e] at h ⊢
      exact ⟨⟨⟨(evenSub even h.1.1.2).mpr h.1.1.1, Nat.sub_le ..⟩, h.1.2⟩, h.2⟩
    | T t v =>
      change L40VVQ.isVx n p e (.N (.F t v)) = true
      simp only [L40VVQ.isVx, L40VVQ.qv, Bool.and_eq_true, decide_eq_true_eq, swapRank p n e] at h ⊢
      have hl : levT n e t v ≤ rk p n e := Nat.le_of_succ_le h.2
      exact ⟨⟨⟨(evenSub even hl).mp h.1.1.1, hl⟩, h.1.2⟩, h.2⟩
    | D s u t v =>
      have total := taus h
      change L40VVQ.isVx n p e (.N (.D t v s u)) = true
      simp only [L40VVQ.isVx, L40VVQ.qv, Bool.and_eq_true, decide_eq_true_eq, swapRank p n e] at h ⊢
      exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, fun i => Ne.symm (h.1.2 i)⟩, by omega⟩
  | C a I =>
    have hb := capBound h
    simp only [rho, L40VVQ.isVx, L40VVQ.qv, Bool.and_eq_true, decide_eq_true_eq, swapRank p n e,
      mirror_beta hb] at h ⊢
    omega

private theorem twice {p n e : List ℕ} (x : V p n e) (h : L40VVQ.isVx p n e x = true) :
    rho n p e (rho p n e x) = x := by
  cases x with
  | N x => cases x <;> rfl
  | C a I =>
    have hb := capBound h
    simp only [rho, mirror_beta hb, items_twice]
    congr 1
    apply Fin.ext
    change rk n p e - (rk p n e - a.val) = a.val
    rw [swapRank p n e]
    have := a.isLt
    omega

private abbrev okN (p n e : List ℕ) (x : MVx p.length n.length e.length) :=
  L40VVQ.isVx p n e (.N x) = true

private abbrev nn (p n e : List ℕ) (x y : MVx p.length n.length e.length) :=
  qadj p n e (.N x) (.N y)

private theorem nnComm {p n e} (x y) : nn p n e x y = nn p n e y x :=
  Bool.or_comm ..

private theorem disjComm {k} (s t : Fin k → Option Bool) : disj t s = disj s t := by
  simp [disj, or_comm]

private theorem edgeFT {p n e : List ℕ} (s u t v) :
    nn n p e (.T s u) (.F t v) = nn p n e (.F s u) (.T t v) := by
  have cmp : levF n e t v + levT p e s u ≤ rk n p e ↔
      levF p e s u + levT n e t v ≤ rk p n e := by
    change levT n e t v + levF p e s u ≤ rk n p e ↔ _
    rw [swapRank p n e, Nat.add_comm (levT n e t v) (levF p e s u)]
  have same {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : decide P = decide Q :=
    Bool.eq_iff_iff.mpr ⟨fun hp => decide_eq_true (h.mp (of_decide_eq_true hp)),
      fun hq => decide_eq_true (h.mpr (of_decide_eq_true hq))⟩
  simp only [nn, qadj, L40VVQ.rule, Bool.false_or, Bool.or_false]
  exact congrArg₂ Bool.and (same cmp) (disjComm u v)

private theorem edgeDF {p n e : List ℕ} {s u t v a z}
    (hd : okN p n e (.D s u t v)) (hf : okN p n e (.F a z)) :
    nn n p e (.D t v s u) (.T a z) = nn p n e (.D s u t v) (.F a z) := by
  have ht := taus hd
  have hl := cutFBound hf
  have cmp : tau n e t v ≤ rk p n e - levT p e a z ↔ levF p e a z ≤ tau p e s u := by
    change tau n e t v ≤ rk p n e - levF p e a z ↔ _
    omega
  simp only [nn, qadj, L40VVQ.rule, Bool.or_false, swapRank p n e, cmp]

private theorem edgeDT {p n e : List ℕ} {s u t v a z}
    (hd : okN p n e (.D s u t v)) (ht : okN p n e (.T a z)) :
    nn n p e (.D t v s u) (.F a z) = nn p n e (.D s u t v) (.T a z) := by
  have htau := taus hd
  have hl := cutTBound ht
  have cmp : levF n e a z ≤ tau n e t v ↔ tau p e s u ≤ rk p n e - levT n e a z := by
    change levT n e a z ≤ tau n e t v ↔ _
    omega
  simp only [nn, qadj, L40VVQ.rule, Bool.or_false, cmp]

private theorem edgeDD {p n e : List ℕ} {s u t v s' u' t' v'}
    (h : okN p n e (.D s u t v)) (h' : okN p n e (.D s' u' t' v')) :
    nn n p e (.D t v s u) (.D t' v' s' u') = nn p n e (.D s u t v) (.D s' u' t' v') := by
  have ht := taus h
  have ht' := taus h'
  simp only [nn, qadj, L40VVQ.rule, swapRank p n e,
    show (tau n e t v < tau n e t' v') ↔ tau p e s' u' < tau p e s u by omega,
    show (tau n e t' v' < tau n e t v) ↔ tau p e s u < tau p e s' u' by omega,
    show (tau n e t v = 0) ↔ tau p e s u = rk p n e by omega,
    show (tau n e t' v' = 0) ↔ tau p e s' u' = rk p n e by omega,
    show (tau n e t v = rk p n e) ↔ tau p e s u = 0 by omega,
    show (tau n e t' v' = rk p n e) ↔ tau p e s' u' = 0 by omega]
  ac_rfl

private theorem edgeNN {p n e : List ℕ} (x y : MVx p.length n.length e.length)
    (hx : okN p n e x) (hy : okN p n e y) :
    nn n p e (flipN x) (flipN y) = nn p n e x y := by
  cases x <;> cases y
  · rfl
  · exact edgeFT ..
  · exact (nnComm ..).trans ((edgeDF hy hx).trans (nnComm ..))
  · exact (nnComm ..).trans ((edgeFT ..).trans (nnComm ..))
  · rfl
  · exact (nnComm ..).trans ((edgeDT hy hx).trans (nnComm ..))
  · exact edgeDF hx hy
  · exact edgeDT hx hy
  · exact edgeDD hx hy

private theorem capEdgeN {p n e : List ℕ} {a I} (hc : L40VVQ.isVx p n e (.C a I) = true)
    (x : MVx p.length n.length e.length) (hx : okN p n e x) :
    capN n p e (rk p n e - beta e a.val I) (items I) (flipN x) = capN p n e a.val I x := by
  have hb := capBound hc
  have ha := a.isLt
  cases x with
  | F s u =>
    have hl := cutFBound hx
    simp only [flipN, capN, swapRank p n e, mirror_beta hb, avoids_items, half_items,
      show (rk p n e - a.val ≤ rk p n e - levT p e s u) ↔ levF p e s u ≤ a.val by
        change _ - _ ≤ _ - levF p e s u ↔ _; omega,
      show (rk p n e - levT p e s u ≤ rk p n e - beta e a.val I) ↔ beta e a.val I ≤ levF p e s u by
        change _ - levF p e s u ≤ _ ↔ _; omega]
  | T t v =>
    have hl := cutTBound hx
    simp only [flipN, capN, mirror_beta hb, avoids_items, orient_items,
      show (levF n e t v ≤ rk p n e - beta e a.val I) ↔ beta e a.val I ≤ rk p n e - levT n e t v by
        change levT n e t v ≤ _ ↔ _; omega,
      show (rk p n e - a.val ≤ levF n e t v) ↔ rk p n e - levT n e t v ≤ a.val by
        change _ ≤ levT n e t v ↔ _; omega]
  | D s u t v =>
    have ht := taus hx
    simp only [flipN, capN, mirror_beta hb, half_items, orient_items,
      show (rk p n e - a.val ≤ tau n e t v) ↔ tau p e s u ≤ a.val by omega,
      show (tau n e t v ≤ rk p n e - beta e a.val I) ↔ beta e a.val I ≤ tau p e s u by omega]
    exact Bool.or_comm ..

private theorem capEdgeC {p n e : List ℕ} {a I b J}
    (hi : L40VVQ.isVx p n e (.C a I) = true) (hj : L40VVQ.isVx p n e (.C b J) = true) :
    capcap e (rk p n e - beta e a.val I) (items I) (rk p n e - beta e b.val J) (items J) =
      capcap e a.val I b.val J := by
  have hai := a.isLt
  have hbj := b.isLt
  have hi' := capBound hi
  have hj' := capBound hj
  have eq {x y : ℕ} (hx : x ≤ rk p n e) (hy : y ≤ rk p n e) :
      (rk p n e - x = rk p n e - y) ↔ x = y := by omega
  have le {x y : ℕ} (hx : x ≤ rk p n e) (hy : y ≤ rk p n e) :
      rk p n e - x ≤ rk p n e - y ↔ y ≤ x := by omega
  have ha : a.val ≤ rk p n e := by omega
  have hb : b.val ≤ rk p n e := by omega
  simp only [capcap, mirror_beta hi', mirror_beta hj', incl_items, disj_items,
    eq hi' hj', eq ha hb, le hj' hi', le ha hb, le hi' hj', le hb ha, le ha hj', le hb hi']
  ac_rfl

theorem edge {p n e : List ℕ} (x y : V p n e)
    (hx : L40VVQ.isVx p n e x = true) (hy : L40VVQ.isVx p n e y = true) :
    qadj n p e (rho p n e x) (rho p n e y) = qadj p n e x y := by
  cases x <;> cases y
  · exact edgeNN _ _ hx hy
  · exact capEdgeN hy _ hx
  · exact capEdgeN hx _ hy
  · exact capEdgeC hx hy

theorem transfer {p n e : List ℕ} (he : rk p n e % 2 = 0) {d : ℤ}
    (h : CMADMAux.CMdim (QVV p n e) d) : CMADMAux.CMdim (QVV n p e) d := by
  classical
  letI : Nonempty (V p n e) := ⟨.N (.F (fun _ => none) (fun _ => none))⟩
  have he' : rk n p e % 2 = 0 := (swapRank p n e).symm ▸ he
  rw [VVQAux.Q_eq_flag] at h ⊢
  apply VVQAux.flag_chart (rho p n e) _ _ _ h
  · intro x
    simp only [qverts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨rho n p e x, valid he' x hx, twice x hx⟩,
      fun ⟨y, hy, eq⟩ => eq ▸ valid he y hy⟩
  · intro x hx y hy eq
    have hh := congrArg (rho n p e) eq
    simpa only [twice x (Finset.mem_filter.mp hx).2, twice y (Finset.mem_filter.mp hy).2] using hh
  · intro x hx y hy _
    rw [edge x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2]

end ZVV1Aux

theorem unitProof_ZVV1 : L40ZV1.ZVV1 := by
  intro p e row
  obtain ⟨hp, he, pe, p2, _⟩ := row
  have sp : p.sum % 2 = 0 := by simpa [pe] using BASEMSAux.sum_parity p 1 hp
  have se : e.sum % 2 = 0 := by simpa using BASEMSAux.sum_parity e 0 (fun x hx => (he x hx).1)
  apply ZVV1Aux.transfer (p := p) (n := []) (e := e)
  · simp only [L40MS.rk, List.sum_nil, Nat.add_zero]
    omega
  · exact unitProof_VVQ0 p e ⟨hp, he, pe, p2⟩
