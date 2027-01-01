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
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Multiset.Filter
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Library.Base016.Glue
public import Library.StepsL1l.M008
public import Library.StepsL1l.M011
public import Library.StepsL1l.M059
public import Library.StepsL1l.M065
public import Library.StepsL1l.M073
public import Library.StepsL1l.M088
public import Library.StepsL1l.M094
public import Library.StepsL1l.M107
public import Library.StepsL1l.M116
public import Library.StepsL1l.M121
public import Library.StepsL1l.M123
public import Library.StepsL1l.M125
public import Library.StepsL1l.M127
public import Library.StepsL1l.M134

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNA

attribute [local instance] DNM9.AtomC.linearOrder

def KCCM : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (F : DNM2.Fold) (u : DNM4A.SPerm n), DNM4A.IsEven u → F1.IsCM (DNM5.Kc n F u)

/-- for every `n ≥ 4`, the family statement of record of `D_n`. -/
def DNASM : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM →
    DNM6A.ATOMS → DNM6B.EDGES → DNM6C.VVNEMODEL → DNM7EE.EEMODEL → DNM7MS.MSMODEL → DNM7MSB0.MSB0MODEL →
    DNM7MSR.MSRMODEL → DNM7NE.NEMODEL → DNM8.CONJ → DNCOV.COVERAGE →
    L40VVQ.VVQ → L40VV0.VVQ0 → L40VV00.VVQ00 → L40ZV0.ZVV0 → L40ZV1.ZVV1 → L40VVE.VVQE → L40VVC.VVQC →
    L40ZVN.ZVVN → L40EEQ.EEQ → L40ZE0.ZEE0 → L40MSQ.MSQ → L40MS0.MSQ0 → L40MSR.MSRQ → L40ZR0.ZMSR0 →
    L40ONC.ROWSMS → DNM9.COXD → DNM9.EBASIS → DNM9.VEC → DNM9.BRIDGE →
      ∀ n : ℕ, 4 ≤ n → UCore.CMStd (UCore.TypeName.D n)

end DNA

namespace DNASMAux

open F1 F16 UCore

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] DNM9.AtomC.linearOrder

theorem cmStd_of_kccm (h1 : DNM1.BIJ) (h2 : DNM2.POLYS) (h3 : DNM4A.FZD) (h4 : DNM5.TRANSDIM)
    (hX : DNM9.COXD) (hE : DNM9.EBASIS) (hV : DNM9.VEC) (hB : DNM9.BRIDGE) (hCM : DNA.KCCM) :
    ∀ n : ℕ, 4 ≤ n → CMStd (TypeName.D n) := by
  intro n hn W _ _ M cs hEn _hirr χ F w
  have hD : DNM9.IsTypeD n M := hEn
  obtain ⟨φ, hφ, -, -⟩ := hX n hn W M cs hD
  obtain ⟨hcol, hiso⟩ := hB h1 h2 h3 h4 hX hE hV n hn W M cs hD φ hφ
  obtain ⟨hev, h0, h1'⟩ := hiso χ F w
  rcases hcol χ with hc | hc
  · exact (F16.Glue.simpIso_isCM _ _ (h0 hc)).2 (hCM n hn (DNM9.toFold F) (φ w) hev)
  · exact (F16.Glue.simpIso_isCM _ _ (h1' hc)).2 (hCM n hn (DNM9.swapF F) (φ w) hev)

private theorem odd_sum_mod (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 1) :
    l.sum % 2 = l.length % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem even_sum_mod (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 0 ∧ 0 < x) :
    l.sum % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := (h a (by simp)).1
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons]
    omega

private theorem length_pos_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    1 ≤ l.length := by
  cases l with
  | nil => exact (h rfl).elim
  | cons => simp

private theorem vv_cm (hq : L40VVQ.VVQ) (h0 : L40VV0.VVQ0) (h00 : L40VV00.VVQ00)
    (hz : L40ZV0.ZVV0) (hz' : L40ZV1.ZVV1) (p b c : List ℕ) (h : DNM6A.IsVVRowE0 p b c) :
    F1.IsCM (L40VVQ.QVV p b c) := by
  rcases h with ⟨hp, hb, hc, hap, hbp, hn⟩
  by_cases ep : p = []
  · subst p
    by_cases eb : b = []
    · subst b
      have ec : c ≠ [] := by rintro rfl; norm_num [L40MS.rk] at hn
      exact (h00 c ⟨hc, length_pos_of_ne_nil ec⟩).2.1
    · have hbl := length_pos_of_ne_nil eb
      by_cases ec : c = []
      · subst c
        exact (hz b ⟨hb, hbp, by omega, hn⟩).2.1
      · exact (hz' b c ⟨hb, hc, hbp, by omega, length_pos_of_ne_nil ec⟩).2.1
  · have hpl := length_pos_of_ne_nil ep
    by_cases eb : b = []
    · subst b
      exact (h0 p c ⟨hp, hc, hap, by omega⟩).2.1
    · have hbl := length_pos_of_ne_nil eb
      exact (hq p b c ⟨hp, hb, hc, hap, by omega, hbp, by omega⟩).2.1

private theorem vn_cm (hq : L40VVE.VVQE) (hq0 : L40VVC.VVQC) (hz : L40ZVN.ZVVN)
    (p b c e : List ℕ) (hp : ∀ x ∈ p, x % 2 = 1) (hb : ∀ x ∈ b, x % 2 = 1)
    (hc : ∀ x ∈ c, x % 2 = 0 ∧ 0 < x) (he : ∀ x ∈ e, x % 2 = 0 ∧ 0 < x)
    (hne : e ≠ []) (hn : L40VVNQ.rk p b c e % 2 = 0) (hs : (b.length + e.length) % 2 = 0)
    (h4 : 4 ≤ L40VVNQ.rk p b c e) : F1.IsCM (L40VVNQ.QVN p b c e) := by
  have hel := length_pos_of_ne_nil hne
  by_cases hsmall : c.length ≤ 1
  · exact (hz p b c e ⟨hp, hb, hc, he, hn, hs, hel, hsmall, h4⟩).2.1
  · by_cases hpb : 1 ≤ p.length + b.length
    · exact (hq p b c e ⟨hp, hb, hc, he, hn, hs, hel, by omega, hpb⟩).2.1
    · have ep : p = [] := by by_contra H; have := length_pos_of_ne_nil H; omega
      have eb : b = [] := by by_contra H; have := length_pos_of_ne_nil H; omega
      subst p
      subst b
      simp at hs
      exact (hq0 c e ⟨hc, he, hs, by omega, by omega⟩).2.1

private theorem ee_cm (hq : L40EEQ.EEQ) (hz : L40ZE0.ZEE0) (p b c e : List ℕ)
    (hp : ∀ x ∈ p, x % 2 = 1) (hb : ∀ x ∈ b, x % 2 = 1)
    (hc : ∀ x ∈ c, x % 2 = 0 ∧ 0 < x) (he : ∀ x ∈ e, x % 2 = 0 ∧ 0 < x)
    (hn : L40EEQ.rk p b c e % 2 = 0) (hs : (b.length + e.length) % 2 = 0)
    (h4 : 4 ≤ L40EEQ.rk p b c e) : F1.IsCM (L40EEQ.QEE p b c e) := by
  by_cases ec : c = []
  · subst c
    exact (hz p b e ⟨hp, hb, he, hn, hs, h4⟩).2.1
  · exact (hq p b c e ⟨hp, hb, hc, he, hn, hs, length_pos_of_ne_nil ec⟩).2.1

private theorem msr_cm (hq : L40MSR.MSRQ) (hz : L40ZR0.ZMSR0) (p b c : List ℕ)
    (hp : ∀ x ∈ p, x % 2 = 1) (hb : ∀ x ∈ b, x % 2 = 1)
    (hc : ∀ x ∈ c, x % 2 = 0 ∧ 0 < x) (hap : p.length % 2 = 1) (hbp : b.length % 2 = 0)
    (h4 : 4 ≤ L40MS.rk p b c) : F1.IsCM (L40MSR.QMSR p b c) := by
  by_cases ec : c = []
  · subst c
    exact (hz p b ⟨hp, hb, hap, hbp, h4⟩).2.1
  · exact (hq p b c ⟨hp, hb, hc, hap, hbp, length_pos_of_ne_nil ec⟩).2.1

open DNM4A DNM8

/-- Truncating the powers at the number of coordinates still gives the whole orbit. -/
private theorem mem_cyc_iff {n : ℕ} (u : SPerm n) (i j : Fin n) :
    j ∈ cyc u i ↔ ∃ k : ℕ, (u.1 ^ k) i = j := by
  classical
  constructor
  · intro hj
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hj
    exact ⟨k, hk⟩
  · intro h
    let m := Nat.find h
    have hm : (u.1 ^ m) i = j := Nat.find_spec h
    have step (a b : ℕ) : (u.1 ^ (a + b)) i = (u.1 ^ b) ((u.1 ^ a) i) := by
      rw [Nat.add_comm, pow_add]; rfl
    have distinct (a b : Fin (m+1)) (hlt : a.val < b.val) :
        (u.1 ^ a.val) i ≠ (u.1 ^ b.val) i := by
      intro he
      have hb := b.isLt
      have hshort : a.val + (m - b.val) < Nat.find h := by change _ < m; omega
      apply Nat.find_min h hshort
      calc
        (u.1 ^ (a.val + (m - b.val))) i = (u.1 ^ (m - b.val)) ((u.1 ^ a.val) i) := step _ _
        _ = (u.1 ^ (m - b.val)) ((u.1 ^ b.val) i) := by rw [he]
        _ = (u.1 ^ (b.val + (m - b.val))) i := (step _ _).symm
        _ = j := by rw [show b.val + (m - b.val) = m by omega]; exact hm
    have inj : Function.Injective (fun a : Fin (m+1) => (u.1 ^ a.val) i) := by
      intro a b hab
      rcases lt_trichotomy a.val b.val with hlt | he | hgt
      · exact (distinct a b hlt hab).elim
      · exact Fin.ext he
      · exact (distinct b a hgt hab.symm).elim
    have bound := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fin] at bound
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), hm⟩

private theorem mem_own_cyc {n : ℕ} (u : SPerm n) (i : Fin n) : i ∈ cyc u i :=
  (mem_cyc_iff u i i).mpr ⟨0, by simp⟩

private theorem cyc_eq_of_mem {n : ℕ} (u : SPerm n) {i j : Fin n} (hj : j ∈ cyc u i) :
    cyc u j = cyc u i := by
  obtain ⟨k, hk⟩ := (mem_cyc_iff u i j).mp hj
  have trans {x y z : Fin n} (hy : y ∈ cyc u x) (hz : z ∈ cyc u y) : z ∈ cyc u x := by
    obtain ⟨a, rfl⟩ := (mem_cyc_iff u x y).mp hy
    obtain ⟨b, rfl⟩ := (mem_cyc_iff u _ z).mp hz
    exact (mem_cyc_iff u _ _).mpr ⟨b+a, by rw [pow_add]; rfl⟩
  have hback : i ∈ cyc u j := by
    have ho : 0 < orderOf u.1 := by
      first | exact orderOf_pos _ | exact (isOfFinOrder_of_finite _).orderOf_pos
    have hk' : k ≤ orderOf u.1 * k := by
      simpa using Nat.mul_le_mul_right k (show 1 ≤ orderOf u.1 from ho)
    apply (mem_cyc_iff u j i).mpr
    refine ⟨orderOf u.1 * k - k, ?_⟩
    rw [← hk]
    change ((u.1 ^ (orderOf u.1 * k - k) * u.1 ^ k) i) = i
    rw [← pow_add, Nat.sub_add_cancel hk', pow_mul, pow_orderOf_eq_one, one_pow] <;> rfl
  exact Finset.Subset.antisymm (fun _ hz => trans hj hz) (fun _ hz => trans hback hz)

/-- One signed cycle contributes its label once per coordinate. -/
def blocks (l : List ℕ) (neg : Bool) : Multiset (ℕ × Bool) :=
  (l.map fun k => Multiset.replicate k (k, neg)).sum

private structure ListsFor {n : ℕ} (u : SPerm n) (s : Finset (Fin n)) (p b c e : List ℕ) : Prop where
  po : ∀ x ∈ p, x % 2 = 1
  no : ∀ x ∈ b, x % 2 = 1
  pe : ∀ x ∈ c, x % 2 = 0 ∧ 0 < x
  ne : ∀ x ∈ e, x % 2 = 0 ∧ 0 < x
  rank_eq : p.sum + b.sum + c.sum + e.sum = s.card
  parity : (b.length + e.length) % 2 = (s.filter (fun j => u.2 j = true)).card % 2
  labels : blocks p false + blocks b true + blocks c false + blocks e true =
    s.val.map (fun j => ((cyc u j).card, cycNeg u j))

private theorem val_disjoint_union {α : Type*} [DecidableEq α] (a b : Finset α) (h : Disjoint a b) :
    (a ∪ b).val = a.val + b.val := by
  have eq : a ∪ b = a.disjUnion b h := by ext x; simp
  rw [eq]
  rfl

private theorem map_constant_on {α β : Type*} (s : Finset α) (f : α → β) (v : β)
    (h : ∀ i ∈ s, f i = v) : s.val.map f = Multiset.replicate s.card v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have eq : insert a s = Finset.cons a s ha := by ext x; simp
    rw [Finset.card_insert_of_notMem ha, eq]
    change (a ::ₘ s.val).map f = _
    rw [Multiset.map_cons,
      Multiset.replicate_succ, h a (by simp), ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

private theorem read_lists {n : ℕ} (u : SPerm n) (s : Finset (Fin n))
    (closed : ∀ i ∈ s, cyc u i ⊆ s) : ∃ p b c e, ListsFor u s p b c e := by
  classical
  by_cases h : s.Nonempty
  · obtain ⟨i, hi⟩ := h
    let C := cyc u i
    let R := s \ C
    have hC : C ⊆ s := closed i hi
    have hR : ∀ j ∈ R, cyc u j ⊆ R := by
      intro j hj k hk
      obtain ⟨hjs, hjc⟩ := Finset.mem_sdiff.mp hj
      refine Finset.mem_sdiff.mpr ⟨closed j hjs hk, fun hki => hjc ?_⟩
      have heq : cyc u j = C := (cyc_eq_of_mem u hk).symm.trans (cyc_eq_of_mem u hki)
      rw [← heq]
      exact mem_own_cyc u j
    have hdis : Disjoint C R := Finset.disjoint_left.mpr fun _ hc hr => (Finset.mem_sdiff.mp hr).2 hc
    have hunion : C ∪ R = s := by
      ext x
      by_cases hx : x ∈ C
      · simp [hx, hC hx]
      · simp [R, hx]
    have card : C.card + R.card = s.card := by rw [← Finset.card_union_of_disjoint hdis, hunion]
    have hpos : 0 < C.card := Finset.card_pos.mpr ⟨i, mem_own_cyc u i⟩
    have hlt : R.card < s.card := by omega
    obtain ⟨p, b, c, e, hp, hb, hc, he, hs, hpneg, hlabel⟩ := read_lists u R hR
    let signed := fun j : Fin n => u.2 j = true
    have hsign : (C.filter signed).card + (R.filter signed).card = (s.filter signed).card := by
      have hd : Disjoint (C.filter signed) (R.filter signed) :=
        hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.card_union_of_disjoint hd, ← Finset.filter_union, hunion]
    have lab : s.val.map (fun j => ((cyc u j).card, cycNeg u j)) =
        Multiset.replicate C.card (C.card, cycNeg u i) +
          (blocks p false + blocks b true + blocks c false + blocks e true) := by
      rw [hlabel, ← hunion, val_disjoint_union _ _ hdis, Multiset.map_add]
      congr 1
      apply map_constant_on
      intro j hj
      have hh := cyc_eq_of_mem u hj
      simp [C, cycNeg, hh]
    change (b.length + e.length) % 2 = (R.filter signed).card % 2 at hpneg
    by_cases hn : (C.filter signed).card % 2 = 1
    · have ht : cycNeg u i = true := by simpa [cycNeg, C, signed] using hn
      rw [ht] at lab
      by_cases ho : C.card % 2 = 1
      · refine ⟨p, C.card :: b, c, e, hp, ?_, hc, he, ?_, ?_, ?_⟩
        · simpa using And.intro ho hb
        · simp only [List.sum_cons]; omega
        · change ((b.length + 1) + e.length) % 2 = (s.filter signed).card % 2; omega
        · rw [lab]; simp [blocks, add_comm, add_left_comm, add_assoc]
      · refine ⟨p, b, c, C.card :: e, hp, hb, hc, ?_, ?_, ?_, ?_⟩
        · simpa using And.intro (And.intro (show C.card % 2 = 0 by omega) hpos) he
        · simp only [List.sum_cons]; omega
        · change (b.length + (e.length + 1)) % 2 = (s.filter signed).card % 2; omega
        · rw [lab]; simp [blocks, add_comm, add_left_comm, add_assoc]
    · have ht : cycNeg u i = false := by simpa [cycNeg, C, signed] using hn
      rw [ht] at lab
      by_cases ho : C.card % 2 = 1
      · refine ⟨C.card :: p, b, c, e, ?_, hb, hc, he, ?_, ?_, ?_⟩
        · simpa using And.intro ho hp
        · simp only [List.sum_cons]; omega
        · change (b.length + e.length) % 2 = (s.filter signed).card % 2; omega
        · rw [lab]; simp [blocks, add_comm, add_left_comm, add_assoc]
      · refine ⟨p, b, C.card :: c, e, hp, hb, ?_, he, ?_, ?_, ?_⟩
        · simpa using And.intro (And.intro (show C.card % 2 = 0 by omega) hpos) hc
        · simp only [List.sum_cons]; omega
        · change (b.length + e.length) % 2 = (s.filter signed).card % 2; omega
        · rw [lab]; simp [blocks, add_comm, add_left_comm, add_assoc]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
    refine ⟨[], [], [], [], ?_⟩
    constructor <;> simp [blocks]
termination_by s.card
decreasing_by assumption

private theorem ms_model_cm (h1 : DNM1.BIJ) (h2 : DNM2.POLYS) (h3 : DNM4A.FZD) (h4 : DNM5.TRANSDIM)
    (hm : DNM7MS.MSMODEL) (hm0 : DNM7MSB0.MSB0MODEL) (hq : L40MSQ.MSQ) (hq0 : L40MS0.MSQ0)
    (p b c : List ℕ) (hp : ∀ x ∈ p, x % 2 = 1) (hb : ∀ x ∈ b, x % 2 = 1)
    (hc : ∀ x ∈ c, x % 2 = 0 ∧ 0 < x) (hap : p.length % 2 = 1) (hbp : b.length % 2 = 0)
    (hn : 4 ≤ L40MS.rk p b c) :
    F1.IsCM (L40MSQ.QMS p b c) ∧
      ∃ φ ψ, UCore.IsoOn (DNM5.Kc _ .S (DNM7MS.stdRep p b c)) (L40MSQ.QMS p b c)
        (DNM7MS.atomsC _ .S (DNM7MS.stdRep p b c)) (L40MSQ.qverts p b c) φ ψ := by
  by_cases eb : b = []
  · subst b
    obtain ⟨φ, ψ, hf, hg, hs⟩ := hm0 h1 h2 h3 h4 p c hp hc hap hn
    exact ⟨(hq0 p c ⟨hp, hc, hap, by omega⟩).2.1, φ, ψ, ⟨hf, hg, hs⟩⟩
  · have hbl := length_pos_of_ne_nil eb
    have hr : L40MS.IsMSRow p b c := ⟨hp, hb, hc, hap, hbp, by omega⟩
    obtain ⟨φ, ψ, hf, hg, hs⟩ := hm h1 h2 h3 h4 p b c hr hn
    exact ⟨(hq p b c hr).2.1, φ, ψ, ⟨hf, hg, hs⟩⟩

private theorem odd_ne_models_cm (h1 : DNM1.BIJ) (h2 : DNM2.POLYS) (h3 : DNM4A.FZD)
    (h4 : DNM5.TRANSDIM) (hm : DNM7NE.NEMODEL) (hq : L40ONC.ROWSMS)
    (p b c e : List ℕ) (hr : L40ONC.IsONRow p b c e) (F : DNM2.Fold) :
    let par := match F with | .S => 1 | .SR => 0
    let w := DNM7EE.stdRep p b c e
    F1.IsCM (L40ONQ.QON par p b c e) ∧
      ∃ φ ψ, UCore.IsoOn (DNM5.Kc _ F w) (L40ONQ.QON par p b c e)
        (DNM7MS.atomsC _ F w) (L40ONQ.overts par p b c e) φ ψ := by
  rcases hr with ⟨hp, hb, hc, he, hne, hn, hs, hsize⟩
  cases F with
  | S =>
    obtain ⟨φ, ψ, hf, hg, hface⟩ := hm.1 h1 h2 h3 h4 p b c e hp hb hc he hne hn hs hsize
    exact ⟨(hq 1 (by decide) p b c e ⟨hp, hb, hc, he, hne, hn, hs, hsize⟩).2.1,
      φ, ψ, ⟨hf, hg, hface⟩⟩
  | SR =>
    obtain ⟨φ, ψ, hf, hg, hface⟩ := hm.2 h1 h2 h3 h4 p b c e hp hb hc he hne hn hs hsize
    exact ⟨(hq 0 (by decide) p b c e ⟨hp, hb, hc, he, hne, hn, hs, hsize⟩).2.1,
      φ, ψ, ⟨hf, hg, hface⟩⟩

private theorem cycle_lists {n : ℕ} (u : SPerm n) (hu : IsEven u) :
    ∃ p b c e : List ℕ,
      (∀ x ∈ p, x % 2 = 1) ∧ (∀ x ∈ b, x % 2 = 1) ∧
      (∀ x ∈ c, x % 2 = 0 ∧ 0 < x) ∧ (∀ x ∈ e, x % 2 = 0 ∧ 0 < x) ∧
      L40EEQ.rk p b c e = n ∧ (b.length + e.length) % 2 = 0 ∧
      sctype u = blocks p false + blocks b true + blocks c false + blocks e true := by
  obtain ⟨p, b, c, e, hp, hb, hc, he, hn, hsign, hlabels⟩ :=
    read_lists u Finset.univ (fun _ _ => Finset.subset_univ _)
  exact ⟨p, b, c, e, hp, hb, hc, he, by simpa [L40EEQ.rk] using hn,
    hsign.trans hu, hlabels.symm⟩

/-- A map on the ambient vertex types which is injective on a carrier and
identifies the two collections of faces. The carrier may include extra vertices. -/
private structure FaceImage {V W : Type*} [DecidableEq W]
    (X : Finset (Finset V)) (Y : Finset (Finset W)) (A : Finset V) (f : V → W) : Prop where
  support : ∀ s ∈ X, s ⊆ A
  inj : Set.InjOn f (↑A)
  face : ∀ s ⊆ A, s ∈ X ↔ s.image f ∈ Y
  onto : ∀ t ∈ Y, ∃ s ∈ X, s.image f = t

private theorem faceImage_of_model {V W : Type*} [DecidableEq V] [DecidableEq W]
    {X : Finset (Finset V)} {Y : Finset (Finset W)} {A : Finset V} {B : Finset W}
    {f : V → W} {g : W → V} (h : UCore.IsoOn X Y A B f g)
    (hx : ∀ s ∈ X, s ⊆ A) (hy : ∀ t ∈ Y, t ⊆ B) : FaceImage X Y A f := by
  classical
  refine ⟨hx, ?_, h.face, ?_⟩
  · intro a ha a' ha' heq
    exact (h.fwd _ ha).2.symm.trans ((congrArg g heq).trans (h.fwd _ ha').2)
  · intro t ht
    have hg : t.image g ⊆ A := by
      intro a ha
      obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.mp ha
      exact (h.bwd x (hy _ ht hxt)).1
    have hid : (t.image g).image f = t := by
      ext x
      constructor
      · intro hmem
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨y, hyt, rfl⟩ := Finset.mem_image.mp ha
        rwa [(h.bwd _ (hy _ ht hyt)).2]
      · intro hxt
        exact Finset.mem_image.mpr ⟨g x, Finset.mem_image_of_mem _ hxt, (h.bwd _ (hy _ ht hxt)).2⟩
    exact ⟨t.image g, (h.face _ hg).mpr (hid.symm ▸ ht), hid⟩

private theorem kc_support {n : ℕ} {w : SPerm n} {F : DNM2.Fold} {s}
    (hs : s ∈ DNM5.Kc n F w) : s ⊆ DNM7MS.atomsC n F w :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1

private theorem vv_faceImage (h1 : DNM1.BIJ) (h2 : DNM2.POLYS) (h3 : DNM4A.FZD) (h4 : DNM5.TRANSDIM)
    (ha : DNM6A.ATOMS) (hed : DNM6B.EDGES) (p b c : List ℕ) (hr : DNM6A.IsVVRowE0 p b c)
    (w : SPerm (L40MS.rk p b c)) (hw : DNM6A.IsStd p b c w) :
    FaceImage (L40VVQ.QVV p b c) (DNM5.Kc _ .SR w) (L40VVQ.qverts p b c)
      (fun x => DNM5.AtomC.mk (DNM6B.atomQ p b c w x)) := by
  classical
  obtain ⟨-, -, hf, ho⟩ := hed ha h1 h2 h3 h4 p b c hr w hw
  have eq (s) : DNM6B.atomFace p b c w s = s.image (fun x => DNM5.AtomC.mk (DNM6B.atomQ p b c w x)) := by
    unfold DNM6B.atomFace
    congr 1 <;> exact Subsingleton.elim _ _
  simp only [eq] at hf ho
  refine ⟨?_, Finset.card_image_iff.mp (hf _ (Finset.Subset.refl _)).2, fun s hsub => (hf s hsub).1.symm, ho⟩
  intro s hs
  simp only [L40VVQ.QVV, Finset.mem_filter, Finset.mem_powerset] at hs
  exact hs.1

private theorem class_faceImage {n : ℕ} {w w' : SPerm n} {F : DNM2.Fold} {f g}
    (h : DNM8.IsoKc (DNM5.Kc n F w) (DNM5.Kc n F w') f g) :
    FaceImage (DNM5.Kc n F w) (DNM5.Kc n F w') (DNM7MS.atomsC n F w) f := by
  classical
  obtain ⟨hl, hr, hf⟩ := h
  have eq (s : Finset (DNM5.AtomC n)) : @Finset.image _ _ (fun a b => Classical.propDecidable (a=b)) f s =
      s.image f := by congr 1 <;> exact Subsingleton.elim _ _
  simp only [eq] at hf
  refine ⟨fun _ => kc_support, (Function.LeftInverse.injective hl).injOn, fun s _ => hf s, ?_⟩
  intro t ht
  have hid : (t.image g).image f = t := by simp [Finset.image_image, Function.comp_def, hr]
  exact ⟨t.image g, (hf _).mpr (by rw [hid]; exact ht), hid⟩

private theorem kc_single {n : ℕ} {F : DNM2.Fold} {w : SPerm n} (s) (hs : s ∈ DNM5.Kc n F w)
    (x : DNM5.AtomC n) (hx : x ∈ s) : {x} ∈ DNM5.Kc n F w := by
  classical
  have hx' := kc_support hs hx
  obtain ⟨t, ht, hxval⟩ := Finset.mem_map.mp hx'
  have ht' : t ∈ DNM5.cpfC n := (Finset.mem_filter.mp ht).1
  have eq : t = x.val := congrArg DNM5.AtomC.val hxval
  simp only [DNM5.Kc, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
    Finset.singleton_biUnion]
  exact ⟨hx', eq ▸ ht'⟩

private theorem vv_single (p b c : List ℕ) (s) (hs : s ∈ L40VVQ.QVV p b c) (x) (hx : x ∈ s) :
    {x} ∈ L40VVQ.QVV p b c := by
  simp only [L40VVQ.QVV, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
  exact ⟨Finset.singleton_subset_iff.mpr (hs.1 hx), by simp⟩

private theorem faceImage_simpIso {V W : Type} [LinearOrder V] [LinearOrder W]
    {X : Finset (Finset V)} {Y : Finset (Finset W)} {A : Finset V} {f : V → W}
    (h : FaceImage X Y A f) (good : ∀ s ∈ X, ∀ x ∈ s, {x} ∈ X) : F16.SimpIso X Y := by
  classical
  have single {U : Type} [LinearOrder U] {Z : Finset (Finset U)} {u : U} :
      u ∈ verts Z ↔ {u} ∈ Z := by
    change _ ∈ Finset.filter _ _ ↔ _
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hs => ⟨Finset.mem_biUnion.mpr ⟨{u}, hs, by simp⟩, hs⟩⟩
  have incl : verts X ⊆ A := by
    intro x hx
    exact h.support {x} (single.mp hx) (by simp)
  have maps (x : ↥(verts X)) : f x.val ∈ verts Y := by
    apply single.mpr
    simpa only [Finset.image_singleton] using
      (h.face {x.val} (Finset.singleton_subset_iff.mpr (incl x.property))).mp (single.mp x.property)
  let vertexMap : ↥(verts X) → ↥(verts Y) := fun x => ⟨f x.val, maps x⟩
  have hinj : Function.Injective vertexMap := by
    intro x y hxy
    exact Subtype.ext (h.inj (incl x.property) (incl y.property) (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective vertexMap := by
    intro y
    have hy := single.mp y.property
    obtain ⟨s, hs, heq⟩ := h.onto {y.val} hy
    have hym : y.val ∈ s.image f := by rw [heq]; simp
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hym
    have hxA := h.support s hs hx
    have hxv : x ∈ verts X := single.mpr ((h.face {x} (Finset.singleton_subset_iff.mpr hxA)).mpr
      (by simpa [hxy] using hy))
    exact ⟨⟨x, hxv⟩, Subtype.ext hxy⟩
  let e := Equiv.ofBijective vertexMap ⟨hinj, hsurj⟩
  refine ⟨e, (fun s hs x hx => single.mpr (good s hs x hx)), ?_, ?_⟩
  · intro t ht y hyt
    obtain ⟨s, hs, rfl⟩ := h.onto t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyt
    exact maps ⟨x, single.mpr (good s hs x hx)⟩
  · intro s
    let S := s.map (Function.Embedding.subtype (fun x => x ∈ verts X))
    have hsA : S ⊆ A := by
      intro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hx
      exact incl v.property
    have he (v : ↥(verts X)) : (e v).val = f v.val := rfl
    have eq : (s.map e.toEmbedding).map (Function.Embedding.subtype (fun y => y ∈ verts Y)) = S.image f := by
      simp only [S, Finset.map_eq_image, Finset.image_image, Function.comp_def,
        Function.Embedding.coe_subtype, Equiv.coe_toEmbedding, he]
    rw [eq]
    exact h.face S hsA

private theorem vv_kc_cm (h1 : DNM1.BIJ) (h2 : DNM2.POLYS) (h3 : DNM4A.FZD) (h4 : DNM5.TRANSDIM)
    (ha : DNM6A.ATOMS) (hed : DNM6B.EDGES) (p b c : List ℕ) (hr : DNM6A.IsVVRowE0 p b c)
    (w : SPerm (L40MS.rk p b c)) (hw : DNM6A.IsStd p b c w) (hcm : F1.IsCM (L40VVQ.QVV p b c)) :
    F1.IsCM (DNM5.Kc _ .SR w) :=
  (F16.Glue.simpIso_isCM _ _ (faceImage_simpIso (vv_faceImage h1 h2 h3 h4 ha hed p b c hr w hw)
    (vv_single p b c))).mp hcm

private theorem vv_blockPerm_eq (l : List ℕ) : DNM6C.blockPerm l = DNM7MS.blockPerm l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [DNM6C.blockPerm, DNM7MS.blockPerm, ih]

private theorem vn_std_eq (p b c e : List ℕ) : DNM6C.stdRep p b c e = DNM7EE.stdRep p b c e := by
  apply Prod.ext
  · exact congrArg ((finCongr (show (DNM6C.rowLens p b c e).sum = L40VVNQ.rk p b c e by
        simp [DNM6C.rowLens, L40VVNQ.rk, List.sum_append, Nat.add_assoc])).permCongr)
        (vv_blockPerm_eq _)
  · rfl

private theorem perm_of_lens_eq {n : ℕ} {l l' : List ℕ} (eq : l = l') (h : l.sum = n) (h' : l'.sum = n) :
    (finCongr h).permCongr (DNM7MS.blockPerm l) = (finCongr h').permCongr (DNM7MS.blockPerm l') := by
  subst l'; rfl

private theorem ms_std_eq (p b c : List ℕ) : DNM7EE.stdRep p b c [] = DNM7MS.stdRep p b c := by
  apply Prod.ext
  · apply perm_of_lens_eq
    simp [DNM7EE.rowLens, DNM7MS.rowLens]
  · funext j
    simp [DNM7EE.stdRep, DNM7EE.stdSign, DNM7MS.stdRep, DNM7MS.stdSign]

private theorem cm_of_type (h1 : DNM1.BIJ) (h2 : DNM2.POLYS) (hC : DNM8.CONJ)
    {n : ℕ} (hn : 4 ≤ n) (F : DNM2.Fold) {u w : SPerm n}
    (hu : IsEven u) (hw : IsEven w) (ht : sctype u = sctype w) (hm : F1.IsCM (DNM5.Kc n F w)) :
    F1.IsCM (DNM5.Kc n F u) := by
  obtain ⟨f, g, h⟩ := (hC h1 h2 n hn F).2.2.2 u w hu hw ht
  exact (F16.Glue.simpIso_isCM _ _ (faceImage_simpIso (class_faceImage h) kc_single)).mpr hm

private theorem model_cm_ordered {n : ℕ} {w : SPerm n} {F : DNM2.Fold} {W : Type} [LinearOrder W]
    {B : Finset W} {Q : Finset (Finset W)} (support : ∀ s ∈ Q, s ⊆ B)
    (hm : ∃ f g, UCore.IsoOn (DNM5.Kc n F w) Q (DNM7MS.atomsC n F w) B f g)
    (hq : F1.IsCM Q) : F1.IsCM (DNM5.Kc n F w) := by
  obtain ⟨f, g, h⟩ := hm
  exact (F16.Glue.simpIso_isCM _ _ (faceImage_simpIso (faceImage_of_model h
    (fun _ => kc_support) support) kc_single)).mpr hq

private theorem model_cm {n : ℕ} {w : SPerm n} {F : DNM2.Fold} {W : Type} [LinearOrder W]
    {d : DecidableEq W} {B : Finset W} {Q : Finset (Finset W)} (support : ∀ s ∈ Q, s ⊆ B)
    (hm : ∃ f g, @UCore.IsoOn _ _ d (DNM5.Kc n F w) Q (DNM7MS.atomsC n F w) B f g)
    (hq : F1.IsCM Q) : F1.IsCM (DNM5.Kc n F w) := by
  have deq : d = (fun a b : W => LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  rw [deq] at hm
  exact model_cm_ordered (w := w) (F := F) support hm hq

private theorem model_cm_of_maps {n : ℕ} {w : SPerm n} {F : DNM2.Fold} {W : Type} [LinearOrder W]
    {d : DecidableEq W} {B : Finset W} {Q : Finset (Finset W)} (support : ∀ s ∈ Q, s ⊆ B)
    (hm : ∃ (f : DNM5.AtomC n → W) (g : W → DNM5.AtomC n),
      (∀ a ∈ DNM7MS.atomsC n F w, f a ∈ B ∧ g (f a) = a) ∧
      (∀ x ∈ B, g x ∈ DNM7MS.atomsC n F w ∧ f (g x) = x) ∧
      ∀ s ⊆ DNM7MS.atomsC n F w, s ∈ DNM5.Kc n F w ↔ @Finset.image _ _ d f s ∈ Q)
    (hq : F1.IsCM Q) : F1.IsCM (DNM5.Kc n F w) := by
  obtain ⟨f, g, h, h', hf⟩ := hm
  exact model_cm (d := d) support ⟨f, g, ⟨h, h', hf⟩⟩ hq

private theorem odd_ne_kc_cm (h1 : DNM1.BIJ) (h2 : DNM2.POLYS) (h3 : DNM4A.FZD)
    (h4 : DNM5.TRANSDIM) (hm : DNM7NE.NEMODEL) (hq : L40ONC.ROWSMS)
    (p b c e : List ℕ) (hr : L40ONC.IsONRow p b c e) (F : DNM2.Fold) :
    F1.IsCM (DNM5.Kc _ F (DNM7EE.stdRep p b c e)) := by
  cases F with
  | S =>
    obtain ⟨hcm, maps⟩ := odd_ne_models_cm h1 h2 h3 h4 hm hq p b c e hr .S
    exact model_cm (B := L40ONQ.overts 1 p b c e) (Q := L40ONQ.QON 1 p b c e)
      (w := DNM7EE.stdRep p b c e) (F := .S)
      (by intro s hs; simp only [L40ONQ.QON, Finset.mem_filter, Finset.mem_powerset] at hs; exact hs.1) maps hcm
  | SR =>
    obtain ⟨hcm, maps⟩ := odd_ne_models_cm h1 h2 h3 h4 hm hq p b c e hr .SR
    exact model_cm (B := L40ONQ.overts 0 p b c e) (Q := L40ONQ.QON 0 p b c e)
      (w := DNM7EE.stdRep p b c e) (F := .SR)
      (by intro s hs; simp only [L40ONQ.QON, Finset.mem_filter, Finset.mem_powerset] at hs; exact hs.1) maps hcm

private def interval (n o m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => o ≤ x.val ∧ x.val < o + m)

private theorem mem_interval {n o m : ℕ} {j : Fin n} :
    j ∈ interval n o m ↔ o ≤ j.val ∧ j.val < o + m := by simp [interval]

private theorem interval_card {n o m : ℕ} (h : o + m ≤ n) : (interval n o m).card = m := by
  let emb : Fin m ↪ Fin n := ⟨fun j => ⟨o + j.val, by have := j.isLt; omega⟩,
    fun j k he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  have eq : interval n o m = Finset.univ.map emb := by
    ext x
    rw [mem_interval, Finset.mem_map]
    constructor
    · intro ⟨hlo, hhi⟩
      refine ⟨⟨x.val - o, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change o + (x.val - o) = x.val
      omega
    · rintro ⟨j, -, rfl⟩
      change o ≤ o + j.val ∧ o + j.val < o + m
      have := j.isLt
      omega
  simp [eq]

private theorem one_block {n o m : ℕ} (u : SPerm n) (neg : Bool) (hm : 0 < m) (hend : o + m ≤ n)
    (hp : ∀ j ∈ interval n o m, (u.1 j).val = if j.val + 1 < o + m then j.val + 1 else o)
    (hs : ∀ j ∈ interval n o m, u.2 j = (neg && decide (j.val = o))) :
    (interval n o m).val.map (fun j => ((cyc u j).card, cycNeg u j)) =
      Multiset.replicate m (m, neg) ∧
    ((interval n o m).filter (fun j => u.2 j = true)).card = (if neg then 1 else 0) := by
  classical
  let base : Fin n := ⟨o, by omega⟩
  have hbase : base ∈ interval n o m := mem_interval.mpr (by change o ≤ o ∧ o < o + m; omega)
  have step (j : Fin n) (hj : j ∈ interval n o m) : u.1 j ∈ interval n o m := by
    apply mem_interval.mpr
    have h := mem_interval.mp hj
    rw [hp j hj]
    split <;> omega
  have bounded (k : ℕ) : (u.1 ^ k) base ∈ interval n o m := by
    induction k with
    | zero => simpa using hbase
    | succ k ih => simpa only [pow_succ', Equiv.Perm.mul_apply] using step _ ih
  have walk (k : ℕ) (hk : k < m) : ((u.1 ^ k) base).val = o + k := by
    induction k with
    | zero => simp [base]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hp _ (bounded k), ih (by omega), if_pos (by omega)]
      omega
  have orbit : cyc u base = interval n o m := by
    ext j
    constructor
    · intro hj
      obtain ⟨k, rfl⟩ := (mem_cyc_iff _ _ _).mp hj
      exact bounded k
    · intro hj
      have h := mem_interval.mp hj
      apply (mem_cyc_iff _ _ _).mpr
      refine ⟨j.val - o, Fin.ext ?_⟩
      rw [walk _ (by omega)]
      omega
  have count : ((interval n o m).filter (fun j => u.2 j = true)).card = (if neg then 1 else 0) := by
    cases neg with
    | false =>
      have empty : (interval n o m).filter (fun j => u.2 j = true) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hmem, htrue⟩ := Finset.mem_filter.mp hj
        simp [hs _ hmem] at htrue
      simp [empty]
    | true =>
      have singleton : (interval n o m).filter (fun j => u.2 j = true) = {base} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨hj, htrue⟩
          apply Fin.ext
          simpa [hs _ hj, base] using htrue
        · rintro rfl
          exact ⟨hbase, by simp [hs base hbase, base]⟩
      simp [singleton]
  refine ⟨?_, count⟩
  have label (j : Fin n) (hj : j ∈ interval n o m) :
      ((cyc u j).card, cycNeg u j) = (m, neg) := by
    have hj' : j ∈ cyc u base := orbit.symm ▸ hj
    have heq := (cyc_eq_of_mem u hj').trans orbit
    rw [cycNeg, heq, interval_card hend, count]
    cases neg <;> rfl
  rw [map_constant_on _ _ _ label, interval_card hend]

private def nextAt : List ℕ → ℕ → ℕ
  | [], j => j
  | x :: l, j => if j < x then (if j + 1 < x then j + 1 else 0) else x + nextAt l (j - x)

private def marksAt : List (ℕ × Bool) → ℕ → Bool
  | [], _ => false
  | (x, s) :: l, j => if j < x then (s && decide (j = 0)) else marksAt l (j - x)

private def signedSize (l : List (ℕ × Bool)) := (l.map Prod.fst).sum
private def signedLabels (l : List (ℕ × Bool)) : Multiset (ℕ × Bool) :=
  (l.map fun t => Multiset.replicate t.1 t).sum
private def signCount (l : List (ℕ × Bool)) : ℕ :=
  (l.map fun t => if t.2 then 1 else 0).sum

private theorem interval_stats {n : ℕ} (u : SPerm n) (l : List (ℕ × Bool)) (o : ℕ)
    (hpos : ∀ t ∈ l, 0 < t.1) (hbound : o + signedSize l ≤ n)
    (hp : ∀ j ∈ interval n o (signedSize l), (u.1 j).val = o + nextAt (l.map Prod.fst) (j.val - o))
    (hs : ∀ j ∈ interval n o (signedSize l), u.2 j = marksAt l (j.val - o)) :
    (interval n o (signedSize l)).val.map (fun j => ((cyc u j).card, cycNeg u j)) = signedLabels l ∧
      ((interval n o (signedSize l)).filter (fun j => u.2 j = true)).card = signCount l := by
  classical
  induction l generalizing o with
  | nil =>
    have emp : interval n o 0 = ∅ := by
      ext j
      simp only [mem_interval, Nat.add_zero, Finset.notMem_empty, iff_false]
      omega
    simp [signedSize, emp, signedLabels, signCount]
  | cons t l ih =>
    rcases t with ⟨m, neg⟩
    have size : signedSize ((m,neg)::l) = m + signedSize l := by simp [signedSize]
    rw [size] at hp hs hbound ⊢
    let A := interval n o m
    let B := interval n (o+m) (signedSize l)
    have union_eq : A ∪ B = interval n o (m + signedSize l) := by
      ext j
      simp only [A, B, Finset.mem_union, mem_interval]
      omega
    have disj : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      have := mem_interval.mp hj
      have := mem_interval.mp hk
      omega
    have subA : A ⊆ interval n o (m + signedSize l) := by rw [← union_eq]; exact Finset.subset_union_left
    have subB : B ⊆ interval n o (m + signedSize l) := by rw [← union_eq]; exact Finset.subset_union_right
    obtain ⟨hAlab,hAcount⟩ := one_block (o := o) u neg (hpos (m,neg) (by simp)) (by omega : o + m ≤ n)
      (by
        intro j hj
        have bounds := mem_interval.mp hj
        rw [hp _ (subA hj)]
        simp only [List.map_cons, nextAt, if_pos (show j.val - o < m by omega)]
        split_ifs <;> omega)
      (by
        intro j hj
        have bounds := mem_interval.mp hj
        rw [hs _ (subA hj)]
        simp [marksAt, show j.val - o < m by omega, show (j.val - o = 0) ↔ j.val = o by omega])
    obtain ⟨hBlab,hBcount⟩ := ih (o+m) (fun t ht => hpos t (List.mem_cons_of_mem _ ht)) (by omega)
      (by
        intro j hj
        have bounds := mem_interval.mp hj
        rw [hp _ (subB hj)]
        simp only [List.map_cons, nextAt, if_neg (show ¬ j.val - o < m by omega),
          Nat.sub_sub, Nat.add_assoc])
      (by
        intro j hj
        have bounds := mem_interval.mp hj
        rw [hs _ (subB hj)]
        simp [marksAt, show ¬ j.val - o < m by omega, Nat.sub_sub])
    rw [← union_eq, val_disjoint_union _ _ disj, Multiset.map_add, Finset.filter_union,
      Finset.card_union_of_disjoint (disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    simp only [A, B]
    rw [hAlab, hBlab, hAcount, hBcount]
    simp [signedLabels, signCount]

def tag (l : List ℕ) (s : Bool) : List (ℕ × Bool) := l.map fun m => (m,s)

def word (p b c e : List ℕ) : List (ℕ × Bool) :=
  tag p false ++ tag b true ++ tag c false ++ tag e true

private theorem lens_tag (l : List ℕ) (s : Bool) : (tag l s).map Prod.fst = l := by
  simp [tag, List.map_map, Function.comp_def]

private theorem lens_word (p b c e : List ℕ) :
    (word p b c e).map Prod.fst = DNM7EE.rowLens p b c e := by
  simp [word, DNM7EE.rowLens, lens_tag]

private theorem size_word (p b c e : List ℕ) : signedSize (word p b c e) = L40EEQ.rk p b c e := by
  simp [signedSize, lens_word, DNM7EE.rowLens, L40EEQ.rk, List.sum_append, Nat.add_assoc]

private theorem labels_word (p b c e : List ℕ) : signedLabels (word p b c e) =
    blocks p false + blocks b true + blocks c false + blocks e true := by
  simp [signedLabels, word, blocks, tag, List.map_map, Function.comp_def, List.sum_append, add_assoc]

private theorem count_word (p b c e : List ℕ) : signCount (word p b c e) = b.length + e.length := by
  have aux (l : List ℕ) (s : Bool) : signCount (tag l s) = if s then l.length else 0 := by
    induction l with
    | nil => cases s <;> rfl
    | cons x xs ih =>
      cases s <;> simp_all [signCount, tag, Nat.add_comm]
  have app (u v : List (ℕ × Bool)) : signCount (u ++ v) = signCount u + signCount v := by
    simp [signCount, List.sum_append]
  simp [word, app, aux]

private def hasMark : List (ℕ × Bool) → ℕ → ℕ → Prop
  | [], _, _ => False
  | (m,s) :: l, o, j => (s = true ∧ j = o) ∨ hasMark l (o+m) j

private theorem hasMark_ge (l : List (ℕ × Bool)) (o j : ℕ) (h : hasMark l o j) : o ≤ j := by
  induction l generalizing o with
  | nil => exact False.elim h
  | cons t l ih =>
    rcases t with ⟨m,s⟩
    rcases h with ⟨-, rfl⟩ | ht
    · exact le_rfl
    · have := ih _ ht
      omega

private theorem marksAt_iff (l : List (ℕ × Bool)) (hpos : ∀ t ∈ l, 0 < t.1) (o j : ℕ) (hlo : o ≤ j) :
    marksAt l (j-o) = true ↔ hasMark l o j := by
  induction l generalizing o with
  | nil => simp [marksAt, hasMark]
  | cons t l ih =>
    rcases t with ⟨m,s⟩
    have hm : 0 < m := hpos (m,s) (by simp)
    have htail : ∀ t ∈ l, 0 < t.1 := fun t ht => hpos t (List.mem_cons_of_mem _ ht)
    by_cases h : j-o < m
    · have hn : ¬ hasMark l (o+m) j := fun ht => (by have := hasMark_ge _ _ _ ht; omega)
      simp [marksAt, hasMark, h, hn, show (j - o = 0) ↔ j = o by omega]
    · have hn : j ≠ o := by omega
      simpa [marksAt, hasMark, h, hn, Nat.sub_sub] using ih htail (o+m) (by omega)

private theorem hasMark_append (u v : List (ℕ × Bool)) (o j : ℕ) :
    hasMark (u++v) o j ↔ hasMark u o j ∨ hasMark v (o + signedSize u) j := by
  induction u generalizing o with
  | nil => simp [hasMark, signedSize]
  | cons t u ih =>
    rcases t with ⟨m,s⟩
    simp [hasMark, signedSize, ih, Nat.add_assoc, or_assoc]

private theorem hasMark_tag_false (l : List ℕ) (o j : ℕ) : ¬ hasMark (tag l false) o j := by
  induction l generalizing o with
  | nil => simp [tag, hasMark]
  | cons m l ih => simpa [tag, hasMark] using ih (o+m)

private theorem hasMark_tag_true (l : List ℕ) (o j : ℕ) :
    hasMark (tag l true) o j ↔ ∃ k : Fin l.length, j = o + (l.take k.val).sum := by
  induction l generalizing o with
  | nil => simp [tag, hasMark]
  | cons m l ih =>
    change (true = true ∧ j = o ∨ hasMark (tag l true) (o+m) j) ↔
      ∃ k : Fin (l.length+1), j = o + ((m::l).take k.val).sum
    simp [Fin.exists_fin_succ, ih, Nat.add_assoc]

private theorem std_marks (p b c e : List ℕ) (hpos : ∀ t ∈ word p b c e, 0 < t.1)
    (j : Fin (L40EEQ.rk p b c e)) :
    DNM7EE.stdSign p b c e j = marksAt (word p b c e) j.val := by
  have sz (u v : List (ℕ × Bool)) : signedSize (u++v) = signedSize u + signedSize v := by
    simp [signedSize, List.sum_append]
  have st (l : List ℕ) (s : Bool) : signedSize (tag l s) = l.sum := by simp [signedSize, lens_tag]
  have iff' := marksAt_iff (word p b c e) hpos 0 j.val (Nat.zero_le _)
  simp only [Nat.sub_zero] at iff'
  have hh : DNM7EE.stdSign p b c e j = true ↔ marksAt (word p b c e) j.val = true := by
    simpa [DNM7EE.stdSign, word, hasMark_append, hasMark_tag_true, hasMark_tag_false, sz, st, Nat.add_assoc]
      using iff'.symm
  cases h₁ : DNM7EE.stdSign p b c e j <;> cases h₂ : marksAt (word p b c e) j.val <;> simp_all

private theorem blockPerm_val (l : List ℕ) (j : Fin l.sum) :
    (DNM7MS.blockPerm l j).val = nextAt l j.val := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons m l ih =>
    let E : (Fin m ⊕ Fin l.sum) ≃ Fin (m::l).sum := finSumFinEquiv.trans (finCongr List.sum_cons.symm)
    have act (x : Fin m ⊕ Fin l.sum) :
        DNM7MS.blockPerm (m::l) (E x) = E ((Equiv.sumCongr (finRotate m) (DNM7MS.blockPerm l)) x) := by
      simp only [DNM7MS.blockPerm, E, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    obtain ⟨x,rfl⟩ := E.surjective j
    rw [act]
    cases x with
    | inr y =>
      change m + (DNM7MS.blockPerm l y).val = nextAt (m::l) (m + y.val)
      simp [nextAt, ih, Nat.add_sub_cancel_left]
    | inl y =>
      change (finRotate m y).val = nextAt (m::l) y.val
      simp only [nextAt, if_pos y.isLt]
      cases m with
      | zero => exact Fin.elim0 y
      | succ m =>
        have rot : finRotate (m+1) y = y + 1 := finRotate_apply y
        rw [rot]
        change (y.val + 1 % (m+1)) % (m+1) = _
        cases m with
        | zero => simp [show y.val = 0 by have := y.isLt; omega]
        | succ m =>
          rw [Nat.mod_eq_of_lt (by omega : 1 < (m+1)+1)]
          by_cases h : y.val + 1 < (m+1)+1
          · simp [h, Nat.mod_eq_of_lt h]
          · have heq : y.val + 1 = (m+1)+1 := by have := y.isLt; omega
            simp [heq]

private theorem std_next (p b c e : List ℕ) (j : Fin (L40EEQ.rk p b c e)) :
    ((DNM7EE.stdRep p b c e).1 j).val = nextAt ((word p b c e).map Prod.fst) j.val := by
  rw [lens_word]
  let h : (DNM7EE.rowLens p b c e).sum = L40EEQ.rk p b c e :=
    by simp [DNM7EE.rowLens, L40EEQ.rk, List.sum_append, Nat.add_assoc]
  change (DNM7MS.blockPerm _ ((finCongr h).symm j)).val = _
  exact blockPerm_val _ _

private theorem std_type_even (p b c e : List ℕ) (hpos : ∀ t ∈ word p b c e, 0 < t.1)
    (hsign : (b.length + e.length) % 2 = 0) :
    IsEven (DNM7EE.stdRep p b c e) ∧
    sctype (DNM7EE.stdRep p b c e) = blocks p false + blocks b true + blocks c false + blocks e true := by
  let n := L40EEQ.rk p b c e
  have full : interval n 0 (signedSize (word p b c e)) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    exact mem_interval.mpr ⟨Nat.zero_le _, by simpa [size_word, n] using j.isLt⟩
  obtain ⟨hl, hc⟩ := interval_stats (DNM7EE.stdRep p b c e) (word p b c e) 0 hpos
    (by simp [size_word])
    (fun j _ => by simpa using std_next p b c e j)
    (fun j _ => by simpa [DNM7EE.stdRep] using std_marks p b c e hpos j)
  rw [full, labels_word] at hl
  rw [full, count_word] at hc
  exact ⟨by unfold IsEven; rw [hc]; exact hsign, hl⟩

private theorem cpos_offset (l : List ℕ) (j k t : ℕ) (h : DNM6A.cpos l j = some (k,t)) : t ≤ j := by
  induction l generalizing j k with
  | nil => simp [DNM6A.cpos] at h
  | cons m l ih =>
    by_cases hj : j < m
    · have eq : j = t := by
        simpa [DNM6A.cpos, hj] using congrArg (fun v : Option (ℕ × ℕ) => (v.getD (0,0)).2) h
      exact eq.ge
    · cases he : DNM6A.cpos l (j-m) with
      | none => simp [DNM6A.cpos, hj, he] at h
      | some q =>
        rcases q with ⟨a,s⟩
        have eq : s = t := by
          simpa [DNM6A.cpos, hj, he] using congrArg (fun v : Option (ℕ × ℕ) => (v.getD (0,0)).2) h
        subst s
        have := ih _ _ he
        omega

private def nextCpos (l : List ℕ) (j : ℕ) : ℕ :=
  match DNM6A.cpos l j with
  | some (k,t) => if t+1 < l.getD k 0 then j+1 else j-t
  | none => j

private theorem nextCpos_eq (l : List ℕ) (j : ℕ) : nextCpos l j = nextAt l j := by
  induction l generalizing j with
  | nil => rfl
  | cons m l ih =>
    by_cases h : j < m
    · simp [nextCpos, nextAt, DNM6A.cpos, h]
    · have ht := ih (j-m)
      unfold nextCpos at ht ⊢
      cases hh : DNM6A.cpos l (j-m) with
      | none =>
        simp only [hh] at ht
        simp [DNM6A.cpos, nextAt, h, hh, ← ht] <;> omega
      | some q =>
        rcases q with ⟨k,t⟩
        have hoff := cpos_offset l (j-m) k t hh
        simp only [hh] at ht
        simp [nextAt, DNM6A.cpos, h, hh, ← ht] <;> split_ifs <;> omega

private theorem marks_cpos (l : List (ℕ × Bool)) (j : ℕ) :
    marksAt l j = (match DNM6A.cpos (l.map Prod.fst) j with
      | some (k,t) => (l.getD k (0,false)).2 && decide (t=0)
      | none => false) := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨m,s⟩
    by_cases hj : j < m
    · simp [marksAt, DNM6A.cpos, hj]
    · cases hh : DNM6A.cpos (l.map Prod.fst) (j-m) with
      | none => simp [marksAt, DNM6A.cpos, hj, ih (j-m), hh]
      | some q => rcases q with ⟨k,t⟩; simp [marksAt, DNM6A.cpos, hj, ih (j-m), hh]

private theorem tag_lookup (p b c : List ℕ) (k : ℕ) :
    ((tag p false ++ tag b true ++ tag c false).getD k (0,false)).2 =
      decide (p.length ≤ k ∧ k < p.length + b.length) := by
  have fc (l : List ℕ) (a : ℕ) : ((tag l false).getD a (0,false)).2 = false := by
    induction l generalizing a with
    | nil => cases a <;> rfl
    | cons x l ih => cases a with
      | zero => rfl
      | succ a => exact ih a
  have bc (l : List ℕ) (a : ℕ) :
      ((tag l true ++ tag c false).getD a (0,false)).2 = decide (a < l.length) := by
    induction l generalizing a with
    | nil =>
      change ((tag c false).getD a (0,false)).2 = decide (a < 0)
      simpa using fc c a
    | cons x l ih => cases a with
      | zero => simp [tag]
      | succ a => simpa [tag] using ih a
  induction p generalizing k with
  | nil => simpa [tag, List.append_assoc] using bc b k
  | cons x p ih => cases k with
    | zero => simp [tag]
    | succ k =>
      simpa [tag, Nat.succ_add, List.append_assoc] using ih k

private theorem std_isStd (p b c : List ℕ) (hpos : ∀ t ∈ word p b c [], 0 < t.1) :
    DNM6A.IsStd p b c (DNM7MS.stdRep p b c) := by
  intro j
  have hperm := std_next p b c [] j
  have hsign := std_marks p b c [] hpos j
  change (DNM7EE.stdRep p b c []).2 j = _ at hsign
  rw [ms_std_eq] at hperm hsign
  constructor
  · change _ = nextCpos (DNM6A.cl p b c) j.val
    rw [nextCpos_eq]
    let h : (DNM7MS.rowLens p b c).sum = L40MS.rk p b c :=
      by simp [DNM7MS.rowLens, L40MS.rk, List.sum_append, Nat.add_assoc]
    exact blockPerm_val _ ((finCongr h).symm j)
  · rw [hsign, marks_cpos, lens_word]
    unfold DNM6A.neg0
    simp only [DNM6A.cl, DNM7EE.rowLens, List.append_nil]
    cases hh : DNM6A.cpos (p ++ b ++ c) j.val with
    | none => rfl
    | some q =>
      rcases q with ⟨k,t⟩
      simp only [word, tag, List.map_nil, List.append_nil]
      change (((tag p false ++ tag b true ++ tag c false).getD k (0,false)).2 && decide (t=0)) = _
      rw [tag_lookup]
      simp [Bool.and_assoc]

private theorem word_pos (p b c e : List ℕ)
    (hp : ∀ x ∈ p, x % 2 = 1) (hb : ∀ x ∈ b, x % 2 = 1)
    (hc : ∀ x ∈ c, x % 2 = 0 ∧ 0 < x) (he : ∀ x ∈ e, x % 2 = 0 ∧ 0 < x) :
    ∀ t ∈ word p b c e, 0 < t.1 := by
  intro t ht
  simp only [word, tag, List.mem_append, List.mem_map, or_assoc] at ht
  rcases ht with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · have := hp x hx; change 0 < x; omega
  · have := hb x hx; change 0 < x; omega
  · exact (hc x hx).2
  · exact (he x hx).2

end DNASMAux

set_option maxHeartbeats 500000 in
theorem unitProof_DNASM : DNA.DNASM := by
  intro h1 h2 h3 h4 hA hE hVN hEE hMS hMB hMR hNE hC _hCov hVVQ hVV0 hVV00 hZV0 hZV1 hVVE hVVC hZVN
    hEEQ hZE0 hMSQ hMS0 hMSRQ hZR0 hON hX hEb hV hB
  apply DNASMAux.cmStd_of_kccm h1 h2 h3 h4 hX hEb hV hB
  intro n hn F u hu
  obtain ⟨p, b, c, e, hp, hb, hc, he, rfl, hsign, htype⟩ := DNASMAux.cycle_lists u hu
  have hstd : DNM4A.IsEven (DNM7EE.stdRep p b c e) ∧
      DNM8.sctype (DNM7EE.stdRep p b c e) =
        DNASMAux.blocks p false + DNASMAux.blocks b true + DNASMAux.blocks c false + DNASMAux.blocks e true ∧
      DNM6A.IsStd p b c (DNM7MS.stdRep p b c) := by
    exact ⟨(DNASMAux.std_type_even p b c e (DNASMAux.word_pos p b c e hp hb hc he) hsign).1,
      (DNASMAux.std_type_even p b c e (DNASMAux.word_pos p b c e hp hb hc he) hsign).2,
      DNASMAux.std_isStd p b c (DNASMAux.word_pos p b c [] hp hb hc (by simp))⟩
  apply DNASMAux.cm_of_type h1 h2 hC hn F hu hstd.1 (htype.trans hstd.2.1.symm)
  by_cases hpar : L40EEQ.rk p b c e % 2 = 0
  · cases F with
    | S =>
      exact DNASMAux.model_cm_of_maps (w := DNM7EE.stdRep p b c e) (F := .S)
        (B := L40EEQ.everts p b c e) (Q := L40EEQ.QEE p b c e)
        (by intro s hs; simp only [L40EEQ.QEE, Finset.mem_filter, Finset.mem_powerset] at hs; exact hs.1)
        (hEE h1 h2 h3 h4 p b c e hp hb hc he hpar hsign hn)
        (DNASMAux.ee_cm hEEQ hZE0 p b c e hp hb hc he hpar hsign hn)
    | SR =>
      by_cases hempty : e = []
      · subst e
        rw [DNASMAux.ms_std_eq]
        have hbp : b.length % 2 = 0 := by simpa using hsign
        have hap : p.length % 2 = 0 := by
          have := DNASMAux.odd_sum_mod p hp
          have := DNASMAux.odd_sum_mod b hb
          have := DNASMAux.even_sum_mod c hc
          simp [L40EEQ.rk] at hpar
          omega
        have hr : DNM6A.IsVVRowE0 p b c := ⟨hp, hb, hc, hap, hbp, hn⟩
        exact DNASMAux.vv_kc_cm h1 h2 h3 h4 hA hE p b c hr _ hstd.2.2
          (DNASMAux.vv_cm hVVQ hVV0 hVV00 hZV0 hZV1 p b c hr)
      · rw [← DNASMAux.vn_std_eq]
        exact DNASMAux.model_cm_of_maps (w := DNM6C.stdRep p b c e) (F := .SR)
          (B := L40VVNQ.nverts p b c e) (Q := L40VVNQ.QVN p b c e)
          (by intro s hs; simp only [L40VVNQ.QVN, Finset.mem_filter, Finset.mem_powerset] at hs; exact hs.1)
          (hVN h1 h2 h3 h4 p b c e hp hb hc he hempty hpar hsign hn)
          (DNASMAux.vn_cm hVVE hVVC hZVN p b c e hp hb hc he hempty hpar hsign hn)
  · have hodd : L40EEQ.rk p b c e % 2 = 1 := by omega
    by_cases hempty : e = []
    · subst e
      rw [DNASMAux.ms_std_eq]
      have hbp : b.length % 2 = 0 := by simpa using hsign
      have hap : p.length % 2 = 1 := by
        have := DNASMAux.odd_sum_mod p hp
        have := DNASMAux.odd_sum_mod b hb
        have := DNASMAux.even_sum_mod c hc
        simp [L40EEQ.rk] at hodd
        omega
      cases F with
      | S =>
        obtain ⟨hcm, hm⟩ := DNASMAux.ms_model_cm h1 h2 h3 h4 hMS hMB hMSQ hMS0 p b c hp hb hc hap hbp hn
        exact DNASMAux.model_cm (w := DNM7MS.stdRep p b c) (F := .S)
          (B := L40MSQ.qverts p b c) (Q := L40MSQ.QMS p b c)
          (by intro s hs; simp only [L40MSQ.QMS, Finset.mem_filter, Finset.mem_powerset] at hs; exact hs.1) hm hcm
      | SR =>
        exact DNASMAux.model_cm_of_maps (w := DNM7MS.stdRep p b c) (F := .SR)
          (B := L40MSR.rverts p b c) (Q := L40MSR.QMSR p b c)
          (by intro s hs; simp only [L40MSR.QMSR, Finset.mem_filter, Finset.mem_powerset] at hs; exact hs.1)
          (hMR h1 h2 h3 h4 p b c hp hb hc hap hbp hn)
          (DNASMAux.msr_cm hMSRQ hZR0 p b c hp hb hc hap hbp hn)
    · have hr : L40ONC.IsONRow p b c e := ⟨hp, hb, hc, he, hempty, hodd, hsign, hn⟩
      exact DNASMAux.odd_ne_kc_cm h1 h2 h3 h4 hNE hON p b c e hr F
