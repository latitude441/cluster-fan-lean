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
public import Library.StepsL1l.M042
public import Library.StepsL1l.M075

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM6BAux

open DNM1 DNM2 DNM4A DNM4B DNM5 DNM6A DNM6B L40VVQ

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev V (p m e : List ℕ) :=
  VVx p.length m.length e.length (L40MS.rk p m e + 1)

theorem flip_twice {a b c N} (x : VVx a b c N) : capFlip (capFlip x) = x := by
  cases x with
  | N => rfl
  | C al I =>
    apply congrArg (VVx.C al)
    funext j
    cases h : I j with
    | none => simp [capFlip,h]
    | some v => simp [capFlip,h]

private theorem capU_flip (e : List ℕ) (I : Fin e.length → Option (Bool × Bool)) :
    capU e (fun j => (I j).map fun v => (!v.1,v.2)) = capU e I := by
  unfold capU
  apply Finset.sum_congr rfl
  intro j _
  cases h : I j <;> simp [h]

private theorem pair_subset {α : Type*} [DecidableEq α] {a b : α} {s : Finset α}
    (ha : a ∈ s) (hb : b ∈ s) : ({a,b} : Finset α) ⊆ s := by
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> assumption

private theorem flip_mem {p m e} (x : V p m e) :
    capFlip x ∈ qverts p m e ↔ x ∈ qverts p m e := by
  cases x with
  | N => rfl
  | C al I => simp [qverts, isVx, capFlip, beta, capU_flip]

private theorem atomQ_bij (ha : ATOMS) (hb : BIJ) (hp : POLYS) (hf : FZD) (ht : TRANSDIM)
    {p m e} (hr : IsVVRowE0 p m e) {w} (hw : IsStd p m e w) :
    (∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w) ∧
    Set.InjOn (atomQ p m e w) ↑(qverts p m e) ∧
    ∀ A ∈ gAtoms _ Fold.SR w, ∃ x ∈ qverts p m e, atomQ p m e w x = A := by
  obtain ⟨_,hmem,hinj,honto⟩ := (ha hb hp hf ht p m e hr).2 w hw
  refine ⟨fun x hx => hmem _ ((flip_mem x).2 hx), ?_, ?_⟩
  · intro x hx y hy h
    have he := hinj ((flip_mem x).2 hx) ((flip_mem y).2 hy) h
    simpa only [flip_twice] using congrArg capFlip he
  · intro A hA
    obtain ⟨y,hy,he⟩ := honto A hA
    exact ⟨capFlip y, (flip_mem y).2 hy, by simpa only [atomQ, flip_twice] using he⟩

private theorem face_down {n} {s t : Finset (Vec n × Vec n)}
    (ht : IsFace n t) (hst : s ⊆ t) : IsFace n s := by
  classical
  obtain ⟨f,hf,hc,u,hu,rfl⟩ := ht
  let v := fun E => (Theta n E, spAct u (xtwo n E))
  let f' := f.filter fun E => v E ∈ s
  have hsub : f' ⊆ f := Finset.filter_subset _ _
  refine ⟨f', hsub.trans hf, fun E h E' h' => hc E (hsub h) E' (hsub h'), u, hu, ?_⟩
  ext a
  change a ∈ s ↔ a ∈ f'.image v
  constructor
  · intro h
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp (hst h)
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hE,h⟩,rfl⟩
  · intro h
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hE).2

theorem cpf_down {n} {s t : Finset (Vec n × Vec n)} (ht : t ∈ cpfC n)
    (hst : s ⊆ t) : s ∈ cpfC n := by
  classical
  obtain ⟨hbox,hface⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hst.trans (Finset.mem_powerset.mp hbox)),
    face_down hface hst⟩

private theorem kc_iff {n F w} {A : Finset (AtomC n)} :
    A ∈ Kc n F w ↔ (∀ a ∈ A, a.val ∈ gAtoms n F w) ∧ A.biUnion AtomC.val ∈ cpfC n := by
  classical
  rw [Kc, Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_left fun _ => ?_
  constructor
  · intro hs a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp (hs ha)
    exact hv
  · intro hs a ha
    exact Finset.mem_map.mpr ⟨a.val, hs a ha, rfl⟩

private theorem union_atomFace {p m e w} (s : Finset (V p m e)) :
    (atomFace p m e w s).biUnion AtomC.val = atomUnion p m e w s := by
  classical
  ext a
  simp [atomFace, atomUnion]

theorem assemble {p m e : List ℕ} {w : SPerm (L40MS.rk p m e)}
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    (hi : Set.InjOn (atomQ p m e w) ↑(qverts p m e))
    (ho : ∀ A ∈ gAtoms _ Fold.SR w, ∃ x ∈ qverts p m e, atomQ p m e w x = A)
    (hedge : ∀ x ∈ qverts p m e, ∀ y ∈ qverts p m e, x ≠ y →
      (atomQ p m e w x ∪ atomQ p m e w y ∈ cpfC _ ↔ qadj p m e x y = true))
    (hflag : ∀ s ⊆ qverts p m e,
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → atomQ p m e w x ∪ atomQ p m e w y ∈ cpfC _) →
        atomUnion p m e w s ∈ cpfC _) :
    (∀ s ⊆ qverts p m e, (atomFace p m e w s ∈ Kc _ Fold.SR w ↔ s ∈ QVV p m e) ∧
      (atomFace p m e w s).card = s.card) ∧
    ∀ A ∈ Kc _ Fold.SR w, ∃ s ∈ QVV p m e, atomFace p m e w s = A := by
  classical
  have face (s : Finset (V p m e)) (hs : s ⊆ qverts p m e) :
      atomFace p m e w s ∈ Kc _ Fold.SR w ↔ s ∈ QVV p m e := by
    rw [kc_iff, union_atomFace, QVV, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h
      refine ⟨hs, ?_⟩
      intro x hx y hy hne
      apply (hedge _ (hs hx) _ (hs hy) hne).mp
      apply cpf_down h.2
      exact Finset.union_subset (Finset.subset_biUnion_of_mem _ hx) (Finset.subset_biUnion_of_mem _ hy)
    · rintro ⟨_,hg⟩
      refine ⟨?_, hflag s hs fun x hx y hy hne => (hedge _ (hs hx) _ (hs hy) hne).mpr (hg x hx y hy hne)⟩
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact hm _ (hs hx)
  refine ⟨fun s hs => ⟨face s hs, ?_⟩, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact hi (hs hx) (hs hy) (AtomC.mk.inj he)
  · intro A hA
    let s := (qverts p m e).filter fun x => AtomC.mk (atomQ p m e w x) ∈ A
    have hs : s ⊆ qverts p m e := Finset.filter_subset _ _
    have he : atomFace p m e w s = A := by
      ext a
      constructor
      · intro ha
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp hx).2
      · intro ha
        obtain ⟨x,hx,hv⟩ := ho _ ((kc_iff.mp hA).1 a ha)
        have h : AtomC.mk (atomQ p m e w x) = a := by rw [hv]
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h.symm ▸ ha⟩,h⟩
    exact ⟨s,(face s hs).mp (he ▸ hA),he⟩

private theorem gen_mem {p m e} (hn : 4 ≤ L40MS.rk p m e) {x : V p m e}
    (hx : x ∈ qverts p m e) : (gen p m e x).1 ∈ polyElems (L40MS.rk p m e) := by
  have hv := (Finset.mem_filter.mp hx).2
  have pos : 0 < L40MS.rk p m e := by omega
  cases x with
  | N v =>
    cases v with
    | F A B =>
      apply DNM1Aux.p_mem.mpr
      simp only [isVx,Bool.and_eq_true,decide_eq_true_eq] at hv
      exact ⟨Nat.mod_lt _ pos,hv.1.2,by omega⟩
    | T A B =>
      apply DNM1Aux.p_mem.mpr
      simp only [isVx,Bool.and_eq_true,decide_eq_true_eq] at hv
      exact ⟨Nat.mod_lt _ pos,hv.1.2,by omega⟩
    | D A B C D =>
      apply DNM1Aux.d_mem.mpr
      exact ⟨Nat.mod_lt _ pos,by split <;> decide⟩
  | C al I =>
    simp only [isVx, qv, Bool.and_eq_true, decide_eq_true_eq] at hv
    apply DNM1Aux.p_mem.mpr
    exact ⟨Nat.mod_lt _ pos,by omega,by omega⟩

private def polyPair {n} (w : SPerm n) (v : PE × Vec n) : Finset (PE × Vec n) :=
  {v, (Ref n Fold.SR v.1, eps n Fold.SR v.1 • spAct w v.2)}

def realize {n} (s : Finset (PE × Vec n)) : Finset (Vec n × Vec n) :=
  s.image fun v => (Theta n v.1,v.2)

private theorem atom_realize {p m e} (hn : 4 ≤ L40MS.rk p m e) (hb : BIJ) (hp : POLYS)
    (w : SPerm (L40MS.rk p m e)) {x : V p m e} (hx : x ∈ qverts p m e) :
    atomQ p m e w x = realize (polyPair w (gen p m e (capFlip x))) := by
  have h := (hp hb _ hn).1 Fold.SR _ (gen_mem hn ((flip_mem x).2 hx))
  simp [atomQ,atomOf,gAct,realize,polyPair,h.2.1,h.2.2]

private theorem realize_face {n} (hb : BIJ) (hn : 4 ≤ n) {s : Finset (PE × Vec n)}
    (hs : ∀ a ∈ s, a.1 ∈ polyElems n) :
    IsFace n (realize s) ↔ IsCompat n (s.image Prod.fst) ∧
      ∃ u : SPerm n, IsEven u ∧ ∀ a ∈ s, a.2 = spAct u (xtwo n a.1) := by
  classical
  constructor
  · rintro ⟨f,hf,hc,u,hu,he⟩
    have pt (a : PE × Vec n) (ha : a ∈ s) : a.1 ∈ f ∧ a.2 = spAct u (xtwo n a.1) := by
      have H : (Theta n a.1,a.2) ∈ realize s := Finset.mem_image_of_mem _ ha
      rw [he] at H
      obtain ⟨E,hE,eq⟩ := Finset.mem_image.mp H
      have h := (hb _ hn).2.1 (hf hE) (hs a ha) (congrArg Prod.fst eq)
      exact ⟨h ▸ hE, h ▸ (congrArg Prod.snd eq).symm⟩
    have sub : s.image Prod.fst ⊆ f := by
      intro E hE
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hE
      exact (pt a ha).1
    exact ⟨fun E h F k => hc E (sub h) F (sub k), u,hu,fun a ha => (pt a ha).2⟩
  · rintro ⟨hc,u,hu,h⟩
    refine ⟨s.image Prod.fst,?_,hc,u,hu,?_⟩
    · intro E hE
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hE
      exact hs a ha
    · unfold realize sigma
      rw [Finset.image_image]
      exact Finset.image_congr fun a ha => Prod.ext rfl (h a ha)

def changes {n} (a b : Vec n) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i ≠ b i

private theorem changes_act {n} (u : SPerm n) (a b : Vec n) :
    changes (spAct u a) (spAct u b) = (changes a b).map u.1.toEmbedding := by
  classical
  ext j
  simp only [changes, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ,true_and,spAct]
  cases h : u.2 j <;> simp [h]

private theorem changes_triangle {n} {a b c : Vec n}
    (h : (changes a b).card + (changes b c).card = (changes a c).card) :
    changes a b ⊆ changes a c := by
  classical
  have sub : changes a c ⊆ changes a b ∪ changes b c := by
    intro i hi
    simp only [changes, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at *
    by_cases he : a i=b i
    · exact Or.inr (fun e => hi (he.trans e))
    · exact Or.inl he
  have hle := Finset.card_le_card sub
  have hsum := Finset.card_union_add_card_inter (changes a b) (changes b c)
  have hd : Disjoint (changes a b) (changes b c) := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp (by omega))
  intro i hi
  by_contra hno
  have eq : a i = c i := by simpa [changes] using hno
  have ne : a i ≠ b i := (Finset.mem_filter.mp hi).2
  exact Finset.disjoint_left.mp hd hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ne (eq.trans e.symm)⟩)

private theorem matchChains {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (d : β → ℕ) (A B : β → Finset α) (hc : ∀ j, (A j).card = (B j).card)
    (ha : ∀ i j, d i ≤ d j → A i ⊆ A j) (hb : ∀ i j, d i ≤ d j → B i ⊆ B j) :
    ∃ π : Equiv.Perm α, ∀ i j, π i ∈ B j ↔ i ∈ A j := by
  classical
  let pat (C : β → Finset α) (i : α) := Finset.univ.filter fun j => i ∈ C j
  have h (P : Finset β) : (DNM4AAux.mass A P ∅).card = (DNM4AAux.mass B P ∅).card := by
    by_cases hp : P.Nonempty
    · obtain ⟨j,hj,hm⟩ := P.exists_min_image d hp
      have minSet (C : β → Finset α) (hC : ∀ i k, d i ≤ d k → C i ⊆ C k) :
          DNM4AAux.mass C P ∅ = C j := by
        ext i
        simp only [DNM4AAux.mass, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, false_implies, implies_true, and_true]
        exact ⟨fun H => H j hj, fun hi k hk => hC j k (hm k hk) hi⟩
      rw [minSet A ha,minSet B hb,hc]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hp,DNM4AAux.mass]
  have fibers (C : β → Finset α) (P : Finset β) :
      (Finset.univ.filter fun i => pat C i = P) = DNM4AAux.mass C P (Finset.univ \ P) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DNM4AAux.mass, Finset.mem_sdiff]
    constructor
    · intro he
      subst P
      simp [pat]
    · rintro ⟨hpos,hneg⟩
      ext j
      simp only [pat,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => by by_contra no; exact hneg j no h, hpos j⟩
  obtain ⟨π,hπ⟩ := DNM4AAux.matchFibers (pat A) (pat B) (fun P => by
    rw [fibers,fibers]; exact DNM4AAux.mass_eq A B h _ P)
  exact ⟨π,fun i j => by simpa [pat] using Finset.ext_iff.mp (hπ i) j⟩

private theorem changes_add {n} {a b c : Vec n} (h : ∀ i, a i = b i ∨ b i = c i) :
    (changes a b).card + (changes b c).card = (changes a c).card := by
  classical
  have hd : Disjoint (changes a b) (changes b c) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (h i).elim (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext i
  rcases h i with he|he <;> simp [changes,he]

private abbrev PairTrans {n : ℕ} (f : Finset PE) (y : PE → Vec n) :=
  ∀ E ∈ f, ∀ F ∈ f, ∃ u : SPerm n, IsEven u ∧ y E = spAct u (xtwo n E) ∧ y F = spAct u (xtwo n F)

private theorem mono_diam_trans {n} (hn : 4 ≤ n) {f : Finset PE} {y : PE → Vec n}
    (one : oneCol f) (pair : PairTrans f y) :
    ∃ u : SPerm n, ∀ E ∈ f, isChord E = false → y E = spAct u (xtwo n E) := by
  classical
  let D := f.filter fun E => isChord E = false
  let d := fun E => DNM4BAux.delta n (ppos E)
  obtain ⟨E,hE,hdE⟩ := one.1
  obtain ⟨O,hO,least⟩ := D.exists_min_image d ⟨E,Finset.mem_filter.mpr ⟨hE,hdE⟩⟩
  have mem {F} (h : F ∈ D) : F ∈ f := (Finset.mem_filter.mp h).1
  have diam {F} (h : F ∈ D) : isChord F = false := (Finset.mem_filter.mp h).2
  have full {F} (h : F ∈ D) (i : Fin n) : xtwo n F i = 1 ∨ xtwo n F i = -1 := by
    have hd := diam h
    cases F with
    | P => contradiction
    | D v c => exact DNM4BAux.diameter_full hn v c i
  have yfull {F} (h : F ∈ D) (i : Fin n) : y F i = 1 ∨ y F i = -1 := by
    obtain ⟨u,_,he,_⟩ := pair _ (mem h) _ (mem h)
    rw [he]
    rcases full h (u.1.symm i) with h|h <;> cases hh : u.2 i <;> simp [spAct,h,hh]
  have card {F G} (hf : F ∈ D) (hg : G ∈ D) :
      (changes (y F) (y G)).card = (changes (xtwo n F) (xtwo n G)).card := by
    obtain ⟨u,_,a,b⟩ := pair _ (mem hf) _ (mem hg)
    rw [a,b,changes_act,Finset.card_map]
  have between {F G H} (hf : F ∈ D) (hg : G ∈ D) (hh : H ∈ D)
      (h₁ : d F ≤ d G) (h₂ : d G ≤ d H) (i : Fin n) :
      xtwo n F i = xtwo n G i ∨ xtwo n G i = xtwo n H i := by
    obtain ⟨r,rfl⟩ := (DNM4BAux.idxPerm hn).surjective i
    have form {J} (hj : J ∈ D) : xtwo n J (DNM4BAux.idx hn r) =
        (if r.val < d J then -1 else 1) * DNM4BAux.signAt n (dcol F) r := by
      have hd := diam hj
      have sc := one.2 F (mem hf) J (mem hj) (diam hf) hd
      cases J with
      | P => contradiction
      | D v c => rw [sc]; exact DNM4BAux.diameter_coord hn v c r
    change xtwo n F (DNM4BAux.idx hn r) = xtwo n G (DNM4BAux.idx hn r) ∨
      xtwo n G (DNM4BAux.idx hn r) = xtwo n H (DNM4BAux.idx hn r)
    rw [form hf,form hg,form hh]
    split_ifs <;> first | tauto | omega
  let A (j : D) := changes (xtwo n O) (xtwo n j.val)
  let B (j : D) := changes (y O) (y j.val)
  obtain ⟨π,hπ⟩ := matchChains (fun j : D => d j.val) A B (fun j => (card hO j.property).symm)
    (fun i j hij => changes_triangle (changes_add (between hO i.property j.property (least _ i.property) hij)))
    (fun i j hij => changes_triangle (by
      rw [card hO i.property, card i.property j.property, card hO j.property]
      exact changes_add (between hO i.property j.property (least _ i.property) hij)))
  let u : SPerm n := (π,fun i => decide (y O i ≠ xtwo n O (π.symm i)))
  refine ⟨u,?_⟩
  intro F hf hd
  have hj : F ∈ D := Finset.mem_filter.mpr ⟨hf,hd⟩
  funext i
  have he := hπ (π.symm i) ⟨F,hj⟩
  simp only [B,A,changes,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.apply_symm_apply] at he
  rcases full hO (π.symm i) with a|a <;> rcases full hj (π.symm i) with b|b <;>
    rcases yfull hO i with c|c <;> rcases yfull hj i with e|e <;> simp_all [spAct,u]

private theorem pair_good {n} (hn : 4 ≤ n) {f : Finset PE} (hf : f ⊆ polyElems n)
    {y : PE → Vec n} (pair : PairTrans f y) {E G} (he : E ∈ f) (hg : G ∈ f) :
    DNM4BAux.Good n {E,G} y := by
  classical
  obtain ⟨u,_,a,b⟩ := pair E he G hg
  apply DNM4BAux.transport_good u
  · intro H hH
    simp only [Finset.mem_insert,Finset.mem_singleton] at hH
    rcases hH with rfl|rfl <;> assumption
  · apply DNM4BAux.frame_good hn
    exact pair_subset (hf he) (hf hg)

private theorem chord_in_diam {n} (hn : 4 ≤ n) {f : Finset PE} (hf : f ⊆ polyElems n)
    {y : PE → Vec n} (pair : PairTrans f y) {E v c} (hE : E ∈ f) (hD : PE.D v c ∈ f)
    (ch : isChord E = true) {s t} (sub : far n E s ⊆ far n (.D v c) t) (i : Fin n)
    (hi : lab (y E) s i ≠ 0) : lab (y E) s i = labD (y (.D v c)) t i := by
  obtain ⟨u,_,he,hd⟩ := pair _ hE _ hD
  let k := u.1.symm i
  let z : ℤ := if u.2 i then -1 else 1
  have lab_eq : lab (y E) s i = z * lab (xtwo n E) s k := by
    rw [he]
    obtain a|a|a := (DNM4AAux.frame_shape hn (DNM4AAux.short_of (hf hE) ch) ch).1 k
    all_goals
      change (if s then (-1:ℤ) else 1) * ((z * xtwo n E k) / 2) = _
      cases s <;> cases h : u.2 i <;> simp_all [lab,z]
  rw [lab_eq] at hi ⊢
  rw [(DNM4BAux.frame_sub_diam hn (DNM4AAux.short_of (hf hE) ch) ch t s sub k
    (right_ne_zero_of_mul hi)).2, hd]
  change z * ((if t then (-1:ℤ) else 1) * _) = (if t then (-1:ℤ) else 1) * (z * _)
  ring

theorem cfg_flag {n} (hn : 4 ≤ n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f) {y : PE → Vec n}
    (pair : PairTrans f y) : IsFace n (cfg n f y) := by
  classical
  apply (unitProof_VECD hb hp hz n hn f hf hc y).mpr
  have small {E G} (he : E ∈ f) (hg : G ∈ f) := pair_good hn hf pair he hg
  have memD {E} (h : E ∈ f) (hc : isChord E = false) :
      ∀ i, y E i = 1 ∨ y E i = -1 := (small h h).1.2 _ (by simp) hc
  refine ⟨⟨?_,fun _ he hd => memD he hd⟩,?_,?_,?_,?_,?_⟩
  · intro E hE
    have ⟨he,ch⟩ := Finset.mem_filter.mp hE
    exact (small he he).1.1 _ (Finset.mem_filter.mpr ⟨by simp,ch⟩)
  · intro E hE F hF
    obtain ⟨he,ch⟩ := Finset.mem_filter.mp hE
    obtain ⟨hf',ch'⟩ := Finset.mem_filter.mp hF
    exact (small he hf').2.1 _ (Finset.mem_filter.mpr ⟨by simp,ch⟩) _
      (Finset.mem_filter.mpr ⟨by simp,ch'⟩)
  · intro one j hj
    let D := f.filter fun E => isChord E = false
    obtain ⟨u,hu⟩ := mono_diam_trans hn one pair
    have sub : D ⊆ f := Finset.filter_subset _ _
    have good := DNM4BAux.transport_good (f := D) u
      (fun E hE => hu E (sub hE) (Finset.mem_filter.mp hE).2)
      (DNM4BAux.frame_good hn (sub.trans hf))
    have one' : oneCol D := by
      obtain ⟨⟨E,hE,hd⟩,hs⟩ := one
      exact ⟨⟨E,Finset.mem_filter.mpr ⟨hE,hd⟩,hd⟩,fun A hA B hB => hs A (sub hA) B (sub hB)⟩
    simpa [D,secLab,sector,and_imp] using good.2.2.1 one' j hj
  · intro _ j _ E hE ch s sub i hi F hF hd t ht
    cases F with
    | P => contradiction
    | D v c =>
      exact (chord_in_diam hn hf pair hE hF ch
        (fun _ ha => ((Finset.mem_filter.mp (sub ha)).2 _ hF hd t).mp ht) i hi).symm
  · intro v h₀ h₁
    have good := (small h₀ h₁).2.2.2.2
    obtain ⟨a,k,diff,agree,_⟩ := good v (by simp) (by simp)
    refine ⟨a,k,diff,agree,?_⟩
    intro E hE ch s t sub i hi
    have e₀ := chord_in_diam hn hf pair hE h₀ ch sub i hi
    have e₁ := chord_in_diam hn hf pair hE h₁ ch sub i hi
    refine ⟨?_,e₀⟩
    intro hki
    subst k
    have nz := memD h₀ rfl i
    have eq := e₀.symm.trans e₁
    cases a <;> cases t <;> simp [labD] at eq diff <;> omega
  · intro E he hd
    obtain ⟨u,hu,act,_⟩ := pair _ he _ he
    rw [act]
    exact (DNM4BAux.parity_iff u _ ((DNM4BAux.frame_good hn hf).1.2 E he hd)).mpr hu

private theorem realize_flag {n} (hn : 4 ≤ n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (s : Finset (PE × Vec n)) (hs : ∀ a ∈ s, a.1 ∈ polyElems n)
    (hpair : ∀ a ∈ s, ∀ b ∈ s, IsFace n (realize {a,b})) :
    IsFace n (realize s) := by
  classical
  let f := s.image Prod.fst
  let y (E : PE) := if h : ∃ v, (E,v) ∈ s then h.choose else (0 : Vec n)
  have existsY {E} (he : E ∈ f) : ∃ v, (E,v) ∈ s := by
    obtain ⟨⟨_,v⟩,h,rfl⟩ := Finset.mem_image.mp he
    exact ⟨v,h⟩
  have hy {E} (he : E ∈ f) : (E,y E) ∈ s := by
    simpa only [y,dif_pos (existsY he)] using (existsY he).choose_spec
  have sub : f ⊆ polyElems n := fun E hE => hs _ (hy hE)
  have two {a b} (ha : a ∈ s) (hbs : b ∈ s) := (realize_face hb hn (s := {a,b})
    (fun z h => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> apply hs <;> assumption)).mp (hpair _ ha _ hbs)
  have hc : IsCompat n f := by
    intro E hE F hF ne
    exact (two (hy hE) (hy hF)).1 E (Finset.mem_image.mpr ⟨(E,y E),by simp,rfl⟩)
      F (Finset.mem_image.mpr ⟨(F,y F),by simp,rfl⟩) ne
  have htrans : PairTrans f y := by
    intro E hE F hF
    obtain ⟨u,hu,h⟩ := (two (hy hE) (hy hF)).2
    exact ⟨u,hu,h (E,y E) (by simp), h (F,y F) (by simp)⟩
  have unique (a) (ha : a ∈ s) : a.2 = y a.1 := by
    obtain ⟨u,_,h⟩ := (two ha (hy (Finset.mem_image_of_mem Prod.fst ha))).2
    exact (h a (by simp)).trans (h (a.1,y a.1) (by simp)).symm
  have eq : realize s = cfg n f y := by
    unfold realize cfg
    dsimp only [f]
    rw [Finset.image_image]
    exact Finset.image_congr fun a ha => Prod.ext rfl (unique a ha)
  rw [eq]
  exact cfg_flag hn hb hp hz sub hc htrans

theorem atom_flag {p m e} (hn : 4 ≤ L40MS.rk p m e) (hb : BIJ) (hp : POLYS)
    (hz : FZD) (ht : TRANSDIM) {w : SPerm (L40MS.rk p m e)} (hw : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    (σ : Finset (V p m e)) (hσ : σ ⊆ qverts p m e)
    (hpair : ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → atomQ p m e w x ∪ atomQ p m e w y ∈ cpfC _) :
    atomUnion p m e w σ ∈ cpfC _ := by
  classical
  let A := fun x : V p m e => polyPair w (gen p m e (capFlip x))
  let s := σ.biUnion A
  have hx {x} (h : x ∈ σ) : atomQ p m e w x = realize (A x) := atom_realize hn hb hp w (hσ h)
  have hu : atomUnion p m e w σ = realize s := by
    ext a
    simp only [atomUnion,Finset.mem_biUnion,realize,s,Finset.mem_image]
    constructor
    · rintro ⟨x,h,h'⟩
      rw [hx h] at h'
      obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp h'
      exact ⟨b,⟨x,h,hb⟩,eq⟩
    · rintro ⟨b,⟨x,h,hb⟩,rfl⟩
      exact ⟨x,h,hx h ▸ Finset.mem_image_of_mem _ hb⟩
  rw [hu,(ht hb hp _ hn Fold.SR w hw).1]
  apply realize_flag hn hb hp hz
  · intro a ha
    obtain ⟨x,hx',ha⟩ := Finset.mem_biUnion.mp ha
    have h := gen_mem hn ((flip_mem x).2 (hσ hx'))
    change a ∈ {_,_} at ha
    simp only [A,polyPair,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact h
    · exact ((hp hb _ hn).1 Fold.SR _ h).1
  · intro a ha b hbs
    obtain ⟨x,hsx,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨z,hsz,hbs⟩ := Finset.mem_biUnion.mp hbs
    have h : atomQ p m e w x ∪ atomQ p m e w z ∈ cpfC _ := by
      by_cases he : x = z
      · subst z
        simpa using (Finset.mem_filter.mp (hm x (hσ hsx))).1
      · exact hpair x hsx z hsz he
    apply face_down ((ht hb hp _ hn Fold.SR w hw).1 _ |>.mp h)
    rw [hx hsx,hx hsz]
    unfold realize
    rw [← Finset.image_union]
    exact Finset.image_subset_image (pair_subset (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hbs))

private theorem pairwise_realize {n} (hn : 4 ≤ n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (s : Finset (PE × Vec n)) (hs : ∀ a ∈ s, a.1 ∈ polyElems n) :
    IsFace n (realize s) ↔ ∀ a ∈ s, ∀ b ∈ s, IsFace n (realize {a,b}) := by
  refine ⟨?_,realize_flag hn hb hp hz s hs⟩
  intro h a ha b hbs
  exact face_down h (Finset.image_subset_image (pair_subset ha hbs))

private theorem cpos_at (l : List ℕ) (k : Fin l.length) (t : ℕ) (ht : t < l.get k) :
    (l.take k.val).sum + t < l.sum ∧ cpos l ((l.take k.val).sum + t) = some (k.val,t) := by
  induction l with
  | nil => exact Fin.elim0 k
  | cons a l ih =>
    rcases k with ⟨k,hk⟩
    cases k with
    | zero =>
      change t < a at ht
      simp [ht,cpos] <;> omega
    | succ k =>
      let i : Fin l.length := ⟨k,by simpa using hk⟩
      obtain ⟨bound,h⟩ := ih i ht
      have eq : a + (l.take k).sum + t - a = (l.take k).sum + t := by omega
      change a + (l.take k).sum + t < a + l.sum ∧
        cpos (a::l) (a + (l.take k).sum + t) = some (k+1,t)
      have hn : ¬a + (l.take k).sum + t < a := by omega
      change (l.take k).sum + t < l.sum at bound
      change cpos l ((l.take k).sum + t) = some (k,t) at h
      exact ⟨by omega,by simp only [cpos,if_neg hn,eq,h,Option.map_some]⟩

private theorem cpos_total (l : List ℕ) (j : ℕ) (hj : j < l.sum) :
    ∃ k : Fin l.length, ∃ t, t < l.get k ∧ j = (l.take k.val).sum + t := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    by_cases h : j < a
    · exact ⟨⟨0,by simp⟩, j, h, by simp⟩
    · obtain ⟨k,t,ht,he⟩ := ih (j-a) (by simp at hj; omega)
      exact ⟨⟨k.val+1,by simpa using k.isLt⟩,t,ht,by simp [List.take_succ_cons]; omega⟩

abbrev block {p m e : List ℕ} := Fin (cl p m e).length

private def atOffset (p m e : List ℕ) (k : block (p:=p) (m:=m) (e:=e)) (t : ℕ)
    (ht : t < (cl p m e).get k) : Fin (L40MS.rk p m e) :=
  ⟨((cl p m e).take k.val).sum + t, by
    simpa [cl,L40MS.rk,Nat.add_assoc] using (cpos_at (cl p m e) k t ht).1⟩

private theorem read_offset {p m e k t ht} :
    cpos (cl p m e) (atOffset p m e k t ht).val = some (k.val,t) :=
  (cpos_at (cl p m e) k t ht).2

private theorem offsets_cover {p m e} (j : Fin (L40MS.rk p m e)) :
    ∃ k t ht, atOffset p m e k t ht = j := by
  obtain ⟨k,t,ht,h⟩ := cpos_total (cl p m e) j.val (by simpa [cl,L40MS.rk,Nat.add_assoc] using j.isLt)
  exact ⟨k,t,ht,Fin.ext h.symm⟩

private theorem fixed_root_single {n} (hb : BIJ) (hn : 4 ≤ n) {w : SPerm n}
    {v : PE × Vec n} (hv : v.1 ∈ polyElems n) (hfix : Ref n Fold.SR v.1 = v.1)
    (hface : IsFace n (realize (polyPair w v))) : realize (polyPair w v) = {(Theta n v.1,v.2)} := by
  have valid : ∀ a ∈ polyPair w v, a.1 ∈ polyElems n := by
    intro a ha
    simp only [polyPair,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hv
    · simpa [hfix] using hv
  obtain ⟨u,_,h⟩ := ((realize_face hb hn valid).mp hface).2
  have first := h v (Finset.mem_insert_self ..)
  have second := h (Ref n Fold.SR v.1,eps n Fold.SR v.1 • spAct w v.2) (by simp [polyPair])
  simp only [hfix] at second
  simp [realize,polyPair,hfix,second,← first]

private theorem chord_test {n} (hb : BIJ) (hp : POLYS) (hz : FZD) (hn : 4 ≤ n)
    {E F : PE} (hE : E ∈ polyElems n) (hF : F ∈ polyElems n)
    (chE : isChord E = true) (chF : isChord F = true)
    (v z : Vec n) (faceE : IsFace n (cfg n {E} (fun _ => v)))
    (faceF : IsFace n (cfg n {F} (fun _ => z))) :
    IsFace n (realize {(E,v),(F,z)}) ↔
      (E = F → v = z) ∧ IsCompat n {E,F} ∧
      (∀ s t, (far n E s ⊆ far n F t → lsub (lab v s) (lab z t)) ∧
        (Disjoint (far n E s) (far n F t) → ldisj (lab v s) (lab z t))) ∧
      (∀ s t, (far n F s ⊆ far n E t → lsub (lab z s) (lab v t)) ∧
        (Disjoint (far n F s) (far n E t) → ldisj (lab z s) (lab v t))) := by
  classical
  let Y := fun A => if A = E then v else z
  have eY : Y E = v := by simp [Y]
  have fY (h : E=F → v=z) : Y F = z := by by_cases h' : F=E <;> simp [Y,h',h]
  have eq (h : E=F → v=z) : realize {(E,v),(F,z)} = cfg n {E,F} Y := by
    simp [realize,cfg,eY,fY h]
  have chars (A) (h : A ∈ ({E,F} : Finset PE)) : isChord A = true := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> assumption
  have sub : ({E,F} : Finset PE) ⊆ polyElems n :=
    pair_subset hE hF
  have one {A : PE} (a : A ∈ polyElems n) (ch : isChord A = true) (y : Vec n)
      (h : IsFace n (cfg n {A} (fun _ => y))) := (unitProof_VECC hb hp hz n hn {A}
        (Finset.singleton_subset_iff.mpr a) (by simpa using ch)
        (by intro B hB C hC ne; simp_all) (fun _ => y)).mp h
  constructor
  · intro hh
    have valid : ∀ a ∈ ({(E,v),(F,z)} : Finset _), a.1 ∈ polyElems n := by
      simp [hE,hF]
    obtain ⟨hc,u,_,act⟩ := (realize_face hb hn valid).mp hh
    have consistent : E=F → v=z := by
      rintro rfl
      exact (act (E,v) (by simp)).trans (act (E,z) (by simp)).symm
    have comp : IsCompat n {E,F} := by simpa using hc
    have hL := ((unitProof_VECC hb hp hz n hn _ sub chars comp Y).mp (eq consistent ▸ hh)).2
    refine ⟨consistent,comp,?_,?_⟩
    · intro s t; simpa only [eY,fY consistent] using hL F (by simp) E (by simp) t s
    · intro s t; simpa only [eY,fY consistent] using hL E (by simp) F (by simp) t s
  · rintro ⟨consistent,comp,ef,fe⟩
    rw [eq consistent]
    apply (unitProof_VECC hb hp hz n hn _ sub chars comp Y).mpr
    have e := one hE chE v faceE
    have f := one hF chF z faceF
    constructor
    · intro A hA
      rcases Finset.mem_insert.mp hA with hA|hA
      · subst A
        simpa only [eY] using e.1 E (by simp)
      · have hAF := Finset.mem_singleton.mp hA
        subst A
        simpa only [fY consistent] using f.1 F (by simp)
    · intro A hA B hB s t
      simp only [Finset.mem_insert,Finset.mem_singleton] at hA hB
      rcases hA with rfl|rfl <;> rcases hB with rfl|rfl <;>
        simp only [eY,fY consistent]
      · exact e.2 _ (by simp) _ (by simp) s t
      · exact fe t s
      · exact ef t s
      · exact f.2 _ (by simp) _ (by simp) s t

private theorem rep_of_window {n : ℕ} (E : PE) (a : ℤ)
    (hmod : a ≡ (ppos E : ℤ) [ZMOD (n : ℤ)])
    (lo : 3 ≤ 2*a + plen n E) (hi : 2*a + plen n E ≤ 2*n + 2) :
    wrep n E = a := by
  let b : ℤ := 2 - (((plen n E + 1) / 2 : ℕ) : ℤ)
  change b + (((ppos E : ℤ) - b) % (n : ℤ)) = a
  have hm := hmod.sub_right b
  change (a-b) % (n:ℤ) = ((ppos E:ℤ)-b) % (n:ℤ) at hm
  rw [← hm,Int.emod_eq_of_lt (by dsimp [b]; omega) (by dsimp [b]; omega)]
  omega

private theorem fixed_center {n v L : ℕ} (hv : v < n) (a : ℤ)
    (hm : a ≡ (v : ℤ) [ZMOD (n : ℤ)]) (h : (n:ℤ) ∣ 2*a + L - 2) :
    Ref n Fold.SR (.P v L) = .P v L := by
  have eq : 2-a-(L:ℤ) ≡ a [ZMOD (n:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    convert h using 1 <;> ring
  have h' := (((Int.ModEq.refl (2:ℤ)).sub hm.symm).sub_right (L:ℤ)).trans (eq.trans hm)
  change (2-(v:ℤ)-(L:ℤ)) % (n:ℤ) = v % (n:ℤ) at h'
  change PE.P (((2-(v:ℤ)-(L:ℤ)) % (n:ℤ)).toNat) L = PE.P v L
  rw [h',Int.emod_eq_of_lt (by omega) (by exact_mod_cast hv)] <;> rfl

private def cutF (n L : ℕ) := PE.P ((n+1-L/2)%n) L
private def cutT (n L : ℕ) := PE.P ((2*n+1-(n+L)/2)%n) L

private theorem cutF_window {n L : ℕ} (hn : 4 ≤ n) (low : 2 ≤ L) (high : L+1 ≤ n) (even : L%2=0) :
    wrep n (cutF n L) = 1+(n:ℤ)-(L/2:ℕ) ∧ Ref n Fold.SR (cutF n L) = cutF n L := by
  let a : ℤ := 1+(n:ℤ)-(L/2:ℕ)
  have nat : ((n+1-L/2 : ℕ):ℤ) = a := by dsimp [a]; omega
  have hm : a ≡ (ppos (cutF n L):ℤ) [ZMOD (n:ℤ)] := by
    change a % (n:ℤ) = (((n+1-L/2)%n:ℕ):ℤ) % (n:ℤ)
    rw [Int.natCast_mod,nat,Int.emod_emod]
  refine ⟨rep_of_window _ a hm (by dsimp [a,cutF,plen]; omega) (by dsimp [a,cutF,plen]; omega),?_⟩
  apply fixed_center (Nat.mod_lt _ (by omega)) a hm
  exact ⟨2,by dsimp [a]; omega⟩

private theorem cutT_window {n L : ℕ} (hn : 4 ≤ n) (low : 2 ≤ L) (high : L+1 ≤ n) (even : (n-L)%2=0) :
    wrep n (cutT n L) = 1+((n-L)/2:ℕ) ∧ Ref n Fold.SR (cutT n L) = cutT n L := by
  let a : ℤ := 1+((n-L)/2:ℕ)
  have nat : ((2*n+1-(n+L)/2 : ℕ):ℤ) = a+n := by dsimp [a]; omega
  have hm : a ≡ (ppos (cutT n L):ℤ) [ZMOD (n:ℤ)] := by
    change a % (n:ℤ) = (((2*n+1-(n+L)/2)%n:ℕ):ℤ) % (n:ℤ)
    rw [Int.natCast_mod,nat]; simp
  refine ⟨rep_of_window _ a hm (by dsimp [a,cutT,plen]; omega) (by dsimp [a,cutT,plen]; omega),?_⟩
  apply fixed_center (Nat.mod_lt _ (by omega)) a hm
  exact ⟨1,by dsimp [a]; omega⟩

private theorem cut_single {p m e} (hn : 4 ≤ L40MS.rk p m e) (hb : BIJ) (hp : POLYS)
    {w : SPerm (L40MS.rk p m e)} (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {x : V p m e} (hx : x ∈ qverts p m e)
    (hfix : Ref (L40MS.rk p m e) Fold.SR (gen p m e (capFlip x)).1 = (gen p m e (capFlip x)).1) :
    atomQ p m e w x = {(Theta _ (gen p m e (capFlip x)).1,(gen p m e (capFlip x)).2)} := by
  classical
  have h : IsFace _ (atomQ p m e w x) := (Finset.mem_filter.mp (Finset.mem_filter.mp (hm x hx)).1).2
  rw [atom_realize hn hb hp w hx] at h ⊢
  exact fixed_root_single hb hn (gen_mem hn ((flip_mem x).2 hx)) hfix h

private def poBlock (p m e : List ℕ) (i : Fin p.length) : block (p:=p) (m:=m) (e:=e) :=
  ⟨i.val,by simp [cl] <;> omega⟩
private def noBlock (p m e : List ℕ) (i : Fin m.length) : block (p:=p) (m:=m) (e:=e) :=
  ⟨p.length + i.val,by simp [cl] <;> omega⟩
private def peBlock (p m e : List ℕ) (i : Fin e.length) : block (p:=p) (m:=m) (e:=e) :=
  ⟨p.length + m.length + i.val,by simp [cl] <;> omega⟩

private theorem po_len (p m e : List ℕ) (i : Fin p.length) :
    (cl p m e).get (poBlock p m e i) = p.get i := by
  simp [List.get_eq_getElem,cl,poBlock,List.getElem_append,i.isLt]

private theorem no_len (p m e : List ℕ) (i : Fin m.length) :
    (cl p m e).get (noBlock p m e i) = m.get i := by
  simp [List.get_eq_getElem,cl,noBlock,List.getElem_append,show p.length+i.val<p.length+m.length by omega]

private theorem pe_len (p m e : List ℕ) (i : Fin e.length) :
    (cl p m e).get (peBlock p m e i) = e.get i := by
  simp [List.get_eq_getElem,cl,peBlock,List.getElem_append,Nat.add_assoc,
    show ¬p.length+(m.length+i.val)<p.length by omega]

theorem signed_incl (a b : Option Bool) :
    (sgnO a ≠ 0 → sgnO b = sgnO a) ↔ a = none ∨ a = b := by
  cases a with
  | none => simp [sgnO]
  | some a => cases b with
    | none => cases a <;> decide
    | some b => cases a <;> cases b <;> decide

private theorem stable_incl {p m e} (hr : IsVVRowE0 p m e) {A B C D} :
    lsub (stabVec p m e A B) (stabVec p m e C D) ↔
      L40MS.incl A C = true ∧ L40MS.incl B D = true := by
  classical
  simp only [L40MS.incl,decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro i
      have pos : 0 < (cl p m e).get (poBlock p m e i) := by
        rw [po_len]; have hh := hr.1 _ (List.get_mem p i); omega
      have hj := h (atOffset p m e _ 0 pos)
      apply (signed_incl _ _).mp
      simpa [stabVec,read_offset,poBlock,i.isLt] using hj
    · intro i
      have pos : 0 < (cl p m e).get (peBlock p m e i) := by
        rw [pe_len]; exact (hr.2.2.1 _ (List.get_mem e i)).2
      have hj := h (atOffset p m e _ 0 pos)
      apply (signed_incl _ _).mp
      simpa [stabVec,read_offset,peBlock,i.isLt,Nat.add_assoc] using hj
  · rintro ⟨hP,hE⟩ j
    unfold stabVec
    cases h : cpos (cl p m e) j.val with
    | none => simp
    | some v =>
      rcases v with ⟨k,t⟩
      dsimp only
      split_ifs with h h'
      · exact (signed_incl _ _).mpr (hP _)
      · exact (signed_incl _ _).mpr (hE _)
      · simp

private theorem anti_incl {p m e} (hr : IsVVRowE0 p m e) {A B C D} :
    lsub (antiVec p m e A B) (antiVec p m e C D) ↔
      L40MS.incl A C = true ∧ L40MS.incl B D = true := by
  classical
  simp only [L40MS.incl,decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro i
      have pos : 0 < (cl p m e).get (noBlock p m e i) := by
        rw [no_len]; have hh := hr.2.1 _ (List.get_mem m i); omega
      have hj := h (atOffset p m e _ 0 pos)
      apply (signed_incl _ _).mp
      simpa [antiVec,read_offset,noBlock,i.isLt] using hj
    · intro i
      have pos : 0 < (cl p m e).get (peBlock p m e i) := by
        rw [pe_len]; exact (hr.2.2.1 _ (List.get_mem e i)).2
      have hj := h (atOffset p m e _ 0 pos)
      apply (signed_incl _ _).mp
      simpa [antiVec,read_offset,peBlock,i.isLt,Nat.add_assoc] using hj
  · rintro ⟨hN,hE⟩ j
    unfold antiVec
    cases h : cpos (cl p m e) j.val with
    | none => simp
    | some v =>
      rcases v with ⟨k,t⟩
      dsimp only
      split_ifs <;> simp only [one_mul,neg_one_mul,neg_ne_zero,neg_inj,ne_eq,not_true_eq_false,
        false_implies] <;> first | exact (signed_incl _ _).mpr (hN _) | exact (signed_incl _ _).mpr (hE _) | simp

theorem cross_aligned {n L M : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L ≤ n)
    (hM : 2 ≤ M ∧ M ≤ n) (short : L+M < 2*n) {a b : ℤ}
    (hd : -(2*(n:ℤ)) ≤ (2*b+M)-(2*a+L) ∧ (2*b+M)-(2*a+L) ≤ 2*n) :
    cross n (a,a+L) (b,b+M) = false ↔
      (a ≤ b ∧ b+M ≤ a+L) ∨ (b ≤ a ∧ a+L ≤ b+M) ∨ b+M ≤ a ∨ a+L ≤ b := by
  have red (z : ℤ) (h : -(2*(n:ℤ)) < z ∧ z < 2*n) :
      z % (2*(n:ℤ)) = if z<0 then z+2*n else z := by
    split_ifs with neg
    · calc
        _ = (z+2*n)%(2*(n:ℤ)) := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    · exact Int.emod_eq_of_lt (by omega) h.2
  have ra := red (b-a) (by omega)
  have rb := red (b+M-a) (by omega)
  have rl : (L:ℤ) % (2*(n:ℤ)) = L := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [cross,inArc,outArc,add_sub_cancel_left]
  change (decide (0 < (b-a) % (2*(n:ℤ))) && decide ((b-a) % (2*(n:ℤ)) < (L:ℤ) % (2*(n:ℤ))) &&
      decide ((L:ℤ) % (2*(n:ℤ)) < (b+M-a) % (2*(n:ℤ))) ||
    decide (0 < (b+M-a) % (2*(n:ℤ))) && decide ((b+M-a) % (2*(n:ℤ)) < (L:ℤ) % (2*(n:ℤ))) &&
      decide ((L:ℤ) % (2*(n:ℤ)) < (b-a) % (2*(n:ℤ)))) = false ↔ _
  rw [ra,rb,rl]
  split_ifs <;> simp <;> omega

private theorem raw_match {n : ℕ} (E : PE) (a : ℤ) (h : a ≡ (ppos E:ℤ) [ZMOD (n:ℤ)]) :
    ∃ s : Bool, a ≡ DNM4AAux.sideStart n E s [ZMOD 2*(n:ℤ)] := by
  have hr : (ppos E:ℤ) ≡ wrep n E [ZMOD (n:ℤ)] := (DNM1Aux.rep_mod n E).symm
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (h.trans hr)
  by_cases even : k%2 = 0
  · refine ⟨false,Int.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
    simp only [DNM4AAux.sideStart,Bool.false_eq_true,if_false,add_zero]
    calc
      _ = (n:ℤ)*k := hk
      _ = _ := by nth_rw 1 [show k=2*(k/2) by omega]; ring
  · refine ⟨true,Int.modEq_iff_dvd.mpr ⟨k/2+1,?_⟩⟩
    change wrep n E+n-a = _
    calc
      _ = (wrep n E-a)+n := by ring
      _ = _ := by rw [hk]; nth_rw 1 [show k=2*(k/2)+1 by omega]; ring

private theorem alignment_mod (n : ℕ) (E F : PE) (s t : Bool) :
    DNM4AAux.aligned n E F s t ≡ DNM4AAux.sideStart n F t [ZMOD 2*(n:ℤ)] := by
  symm
  apply Int.modEq_iff_dvd.mpr
  refine ⟨if s=t then 0 else if s then (if DNM4AAux.center n F ≤ DNM4AAux.center n E then 1 else 0)
    else (if DNM4AAux.center n F ≤ DNM4AAux.center n E then 0 else -1),?_⟩
  cases s <;> cases t <;> by_cases h : DNM4AAux.center n F ≤ DNM4AAux.center n E <;>
    simp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset,h] <;> ring

private theorem poly_of_laminar {n v u L M : ℕ} (hn : 4 ≤ n)
    (he : PE.P v L ∈ polyElems n) (hf : PE.P u M ∈ polyElems n)
    (lam : ∀ s t, far n (.P u M) t ⊆ far n (.P v L) s ∨
      far n (.P v L) s ⊆ far n (.P u M) t ∨ Disjoint (far n (.P u M) t) (far n (.P v L) s)) :
    polyCompat n (.P v L) (.P u M) = true := by
  have shape (v L : ℕ) (g : ℤ × ℤ) (h : g ∈ chords n (.P v L)) :
      g.2 = g.1+L ∧ g.1 ≡ (v:ℤ) [ZMOD (n:ℤ)] := by
    simp only [chords,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp [Int.ModEq]
  simp only [polyCompat,List.all_eq_true,Bool.not_eq_true']
  intro g hg k hk
  obtain ⟨ge,ha⟩ := shape v L g hg
  obtain ⟨ke,hb⟩ := shape u M k hk
  obtain ⟨s,ms⟩ := raw_match (.P v L) g.1 ha
  obtain ⟨t,mt⟩ := raw_match (.P u M) k.1 hb
  have model := DNM4AAux.cross_congr (L := L) (M := M) ms (mt.trans (alignment_mod n (.P v L) (.P u M) s t).symm)
  rw [← ge,← ke] at model
  rw [model]
  have hL := (DNM1Aux.p_mem.mp he).2
  have hM := (DNM1Aux.p_mem.mp hf).2
  apply (cross_aligned (L:=L) (M:=M) hn (by omega) (by omega) (by omega)
    (DNM4AAux.placement hn (.P v L) (.P u M) s t)).mpr
  obtain ⟨inc,dis,rev⟩ := DNM4AAux.boxes hn (DNM4AAux.short_of he rfl) (DNM4AAux.short_of hf rfl) s t
  rcases lam s t with h|h|h
  · exact Or.inl (inc.mp h)
  · exact Or.inr (Or.inl (rev.mp h))
  · exact Or.inr (Or.inr (dis.mp h))

private theorem concentric_boxes {n v u L M : ℕ} (hn : 4 ≤ n)
    (he : PE.P v L ∈ polyElems n) (hf : PE.P u M ∈ polyElems n)
    (eq : DNM4AAux.center n (.P v L) = DNM4AAux.center n (.P u M)) (s t : Bool) :
    (far n (.P u M) t ⊆ far n (.P v L) s ↔ s=t ∧ M ≤ L) ∧
      (Disjoint (far n (.P u M) t) (far n (.P v L) s) ↔ s≠t) := by
  obtain ⟨inc,dis,_⟩ := DNM4AAux.boxes hn (DNM4AAux.short_of he rfl) (DNM4AAux.short_of hf rfl) s t
  rw [inc,dis]
  have hL := (DNM1Aux.p_mem.mp he).2
  have hM := (DNM1Aux.p_mem.mp hf).2
  have ar : 2*wrep n (.P v L)+(L:ℤ) = 2*wrep n (.P u M)+(M:ℤ) := eq
  cases s <;> cases t <;>
    simp [DNM4AAux.aligned, DNM4AAux.sideStart, DNM4AAux.off, DNM4AAux.offset, eq, plen] <;> omega

private theorem concentric_compatible {n v u L M : ℕ} (hn : 4 ≤ n)
    (he : PE.P v L ∈ polyElems n) (hf : PE.P u M ∈ polyElems n)
    (eq : DNM4AAux.center n (.P v L) = DNM4AAux.center n (.P u M)) :
    polyCompat n (.P v L) (.P u M) = true := by
  apply poly_of_laminar hn he hf
  intro s t
  obtain ⟨p,r⟩ := concentric_boxes hn he hf eq s t
  have q := (concentric_boxes hn hf he eq.symm t s).1
  by_cases h : s=t
  · rcases le_total M L with hl|hl
    · exact Or.inl (p.mpr ⟨h,hl⟩)
    · exact Or.inr (Or.inl (q.mpr ⟨h.symm,hl⟩))
  · exact Or.inr (Or.inr (r.mpr h))

private theorem lab_double {n} (a : Vec n) (s : Bool) (i : Fin n) :
    lab ((2:ℤ) • a) s i = (if s then (-1:ℤ) else 1) * a i := by
  simp [lab,Pi.smul_apply]

private theorem concentric_labels {n} {a b : Vec n} (ab : lsub a b ∨ lsub b a) (s t : Bool) (ne : s ≠ t) :
    ldisj (lab ((2:ℤ) • a) s) (lab ((2:ℤ) • b) t) := by
  intro i hn he
  rw [lab_double] at hn
  simp only [lab_double] at he
  have an : a i ≠ 0 := by intro h; simp [h] at hn
  have bn : b i ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact hn he.symm
  have eq : a i=b i := ab.elim (fun h => (h i an).symm) (fun h => h i bn)
  cases s <;> cases t <;> simp at ne he <;> omega

private theorem concentric_face {n v u L M : ℕ} (hn : 4 ≤ n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (he : PE.P v L ∈ polyElems n) (hf : PE.P u M ∈ polyElems n)
    (ce : DNM4AAux.center n (.P v L) = DNM4AAux.center n (.P u M))
    (a b : Vec n) (sa : IsFace n (cfg n {.P v L} (fun _ => (2:ℤ) • a)))
    (sb : IsFace n (cfg n {.P u M} (fun _ => (2:ℤ) • b))) :
    IsFace n (realize {(.P v L,(2:ℤ) • a),(.P u M,(2:ℤ) • b)}) ↔
      (L ≤ M → lsub a b) ∧ (M ≤ L → lsub b a) := by
  rw [chord_test hb hp hz hn he hf rfl rfl _ _ sa sb]
  have down {A B : Vec n} (t : Bool) (h : lsub A B) :
      lsub (lab ((2:ℤ) • A) t) (lab ((2:ℤ) • B) t) := by
    intro i hi
    simp only [lab_double] at *
    rw [h i (right_ne_zero_of_mul hi)]
  constructor
  · rintro ⟨_,_,ef,fe⟩
    constructor
    · intro h i hi
      have H := (ef false false).1 ((concentric_boxes hn hf he ce.symm false false).1.mpr ⟨rfl,h⟩) i
      simp only [lab_double] at H
      norm_num at H
      exact H hi
    · intro h i hi
      have H := (fe false false).1 ((concentric_boxes hn he hf ce false false).1.mpr ⟨rfl,h⟩) i
      simp only [lab_double] at H
      norm_num at H
      exact H hi
  · rintro ⟨ef,fe⟩
    have ordered : lsub a b ∨ lsub b a := (le_total L M).imp ef fe
    refine ⟨?_,?_,?_,?_⟩
    · intro eq
      have same := (PE.P.inj eq).2
      have h : a=b := by
        funext i
        by_cases ha : a i = 0
        · by_cases hb' : b i = 0
          · exact ha.trans hb'.symm
          · exact fe same.ge i hb'
        · exact (ef same.le i ha).symm
      rw [h]
    · intro E hE F hF ne
      simp only [Finset.mem_insert,Finset.mem_singleton] at hE hF
      rcases hE with rfl|rfl <;> rcases hF with rfl|rfl
      · contradiction
      · exact (hz n hn _ he _ hf ne).mpr (concentric_compatible hn he hf ce)
      · exact (hz n hn _ hf _ he ne).mpr (concentric_compatible hn hf he ce.symm)
      · contradiction
    · intro s t
      obtain ⟨inc,dis⟩ := concentric_boxes hn hf he ce.symm t s
      constructor
      · intro h
        obtain ⟨rfl,h'⟩ := inc.mp h
        exact down _ (ef h')
      · exact fun h => concentric_labels ordered _ _ (Ne.symm (dis.mp h))
    · intro s t
      obtain ⟨inc,dis⟩ := concentric_boxes hn he hf ce t s
      constructor
      · intro h
        obtain ⟨rfl,h'⟩ := inc.mp h
        exact down _ (fe h')
      · exact fun h => concentric_labels ordered.symm _ _ (Ne.symm (dis.mp h))

private theorem size_mono {l : List ℕ} {a b : Fin l.length → Option Bool}
    (h : L40MS.incl a b = true) : L40MS.lsize l a ≤ L40MS.lsize l b := by
  apply Finset.sum_le_sum
  intro i _
  rcases (of_decide_eq_true h) i with h|h <;> simp [h]

private theorem incl_antisymm {k : ℕ} {a b : Fin k → Option Bool}
    (h₁ : L40MS.incl a b = true) (h₂ : L40MS.incl b a = true) : a=b := by
  funext i
  rcases (of_decide_eq_true h₁) i with ha|ha <;> rcases (of_decide_eq_true h₂) i with hb|hb <;> simp_all

private theorem ranks_of_cuts {l m : List ℕ} (a a' : Fin l.length → Option Bool)
    (b b' : Fin m.length → Option Bool) (ne : a=a' → b=b' → False) :
    let L := L40MS.lsize l a + L40MS.lsize m b + 1
    let M := L40MS.lsize l a' + L40MS.lsize m b' + 1
    let ab := L40MS.incl a a' = true ∧ L40MS.incl b b' = true
    let ba := L40MS.incl a' a = true ∧ L40MS.incl b' b = true
    ((L ≤ M → ab) ∧ (M ≤ L → ba)) ↔ L ≠ M ∧ (ab ∨ ba) := by
  dsimp only
  constructor
  · intro ⟨h,k⟩
    refine ⟨fun eq => ?_, (le_total _ _).imp h k⟩
    exact ne (incl_antisymm (h eq.le).1 (k eq.ge).1) (incl_antisymm (h eq.le).2 (k eq.ge).2)
  · rintro ⟨h,ab|ba⟩
    · have := size_mono ab.1
      have := size_mono ab.2
      exact ⟨fun _ => ab,fun _ => by omega⟩
    · have := size_mono ba.1
      have := size_mono ba.2
      exact ⟨fun _ => by omega,fun _ => ba⟩

private theorem kind_F {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS)
    (ht : TRANSDIM) {w : SPerm (L40MS.rk p m e)} (hw : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    (a : Fin p.length → Option Bool) (b : Fin e.length → Option Bool)
      (h : VVx.N (.F a b) ∈ qverts p m e) :
      let n := L40MS.rk p m e
      let L := L40MS.levF p e a b
      let E := cutF n L
      let y := (2:ℤ) • stabVec p m e a b
      E ∈ polyElems n ∧ DNM4AAux.center n E = 2*(n:ℤ)+2 ∧
        atomQ p m e w (.N (.F a b)) = {(Theta n E,y)} ∧ IsFace n (cfg n {E} (fun _ => y)) := by
    let n := L40MS.rk p m e
    have hn : 4 ≤ n := hr.2.2.2.2.2
    dsimp only
    have hv := (Finset.mem_filter.mp h).2
    simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hwrep,hfix⟩ := cutF_window hn hv.1.2 hv.2 hv.1.1.1
    have hs := cut_single hn hb hp hm h hfix
    have mem := gen_mem hn h

    refine ⟨mem,?_,hs,?_⟩
    · change 2*wrep n (cutF n (L40MS.levF p e a b)) + (L40MS.levF p e a b : ℤ) = _
      rw [hwrep]
      dsimp [n] at *
      omega
    · have hface := ((ht hb hp n hn Fold.SR w hw).1 _).mp (Finset.mem_filter.mp (hm _ h)).1
      rw [hs] at hface
      simpa [cfg,capFlip,gen,cutF,n] using hface

private theorem rule_FF {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w : SPerm (L40MS.rk p m e)} (hw : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A C : Fin p.length → Option Bool} {B D : Fin e.length → Option Bool}
    (hx : VVx.N (.F A B) ∈ qverts p m e) (hz' : VVx.N (.F C D) ∈ qverts p m e)
    (ne : (VVx.N (.F A B) : V p m e) ≠ VVx.N (.F C D)) :
    (atomQ p m e w (.N (.F A B)) ∪ atomQ p m e w (.N (.F C D)) ∈ cpfC _ ↔
      qadj p m e (.N (.F A B)) (.N (.F C D)) = true) := by
  let n := L40MS.rk p m e
  have hn : 4 ≤ n := hr.2.2.2.2.2
  obtain ⟨he,ce,sa,fa⟩ := kind_F hr hb hp ht hw hm _ _ hx
  obtain ⟨hf,cf,sb,fb⟩ := kind_F hr hb hp ht hw hm _ _ hz'
  rw [sa,sb,(ht hb hp n hn Fold.SR w hw).1]
  have hh := concentric_face hn hb hp hz he hf (ce.trans cf.symm) _ _ fa fb
  simp only [realize,Finset.image_insert,Finset.image_singleton] at hh
  rw [Finset.singleton_union]
  simp only [cutF]
  rw [hh]
  simp only [stable_incl hr,L40MS.levF]
  have H := ranks_of_cuts A C B D (fun ha hb' => ne (by rw [ha,hb']))
  dsimp only at H
  rw [H]
  simp [qadj,rule,L40MS.levF,or_comm]
  intro g h
  exact ⟨fun h' => g (by omega),h⟩

private theorem kind_T {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS)
    (ht : TRANSDIM) {w : SPerm (L40MS.rk p m e)} (hw : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    (a : Fin m.length → Option Bool) (b : Fin e.length → Option Bool)
      (h : VVx.N (.T a b) ∈ qverts p m e) :
      let n := L40MS.rk p m e
      let L := L40MS.levT m e a b
      let E := cutT n L
      let y := (2:ℤ) • antiVec p m e a b
      E ∈ polyElems n ∧ DNM4AAux.center n E = (n:ℤ)+2 ∧
        atomQ p m e w (.N (.T a b)) = {(Theta n E,y)} ∧ IsFace n (cfg n {E} (fun _ => y)) := by
    let n := L40MS.rk p m e
    have hn : 4 ≤ n := hr.2.2.2.2.2
    dsimp only
    have hv := (Finset.mem_filter.mp h).2
    simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hwrep,hfix⟩ := cutT_window hn hv.1.2 hv.2 hv.1.1.1
    have hs := cut_single hn hb hp hm h hfix
    have mem := gen_mem hn h

    refine ⟨mem,?_,hs,?_⟩
    · change 2*wrep n (cutT n (L40MS.levT m e a b)) + (L40MS.levT m e a b : ℤ) = _
      rw [hwrep]
      dsimp [n] at *
      omega
    · have hface := ((ht hb hp n hn Fold.SR w hw).1 _).mp (Finset.mem_filter.mp (hm _ h)).1
      rw [hs] at hface
      simpa [cfg,capFlip,gen,cutT,n] using hface

private theorem rule_TT {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w : SPerm (L40MS.rk p m e)} (hw : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A C : Fin m.length → Option Bool} {B D : Fin e.length → Option Bool}
    (hx : VVx.N (.T A B) ∈ qverts p m e) (hz' : VVx.N (.T C D) ∈ qverts p m e)
    (ne : (VVx.N (.T A B) : V p m e) ≠ VVx.N (.T C D)) :
    (atomQ p m e w (.N (.T A B)) ∪ atomQ p m e w (.N (.T C D)) ∈ cpfC _ ↔
      qadj p m e (.N (.T A B)) (.N (.T C D)) = true) := by
  let n := L40MS.rk p m e
  have hn : 4 ≤ n := hr.2.2.2.2.2
  obtain ⟨he,ce,sa,fa⟩ := kind_T hr hb hp ht hw hm _ _ hx
  obtain ⟨hf,cf,sb,fb⟩ := kind_T hr hb hp ht hw hm _ _ hz'
  rw [sa,sb,(ht hb hp n hn Fold.SR w hw).1]
  have hh := concentric_face hn hb hp hz he hf (ce.trans cf.symm) _ _ fa fb
  simp only [realize,Finset.image_insert,Finset.image_singleton] at hh
  rw [Finset.singleton_union]
  simp only [cutT]
  rw [hh]
  simp only [anti_incl hr,L40MS.levT]
  have H := ranks_of_cuts A C B D (fun ha hb' => ne (by rw [ha,hb']))
  dsimp only at H
  rw [H]
  simp [qadj,rule,L40MS.levT,or_comm]
  intro g h
  exact ⟨fun h' => g (by omega),h⟩

private theorem disj_sym {n} {a b : Vec n} (h : ldisj a b) : ldisj b a := by
  intro i hi eq
  exact h i (fun ha => hi (eq.symm.trans ha)) eq.symm

private theorem chord_geometry_test {n v u L M : ℕ} (hn : 4 ≤ n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (he : PE.P v L ∈ polyElems n) (hf : PE.P u M ∈ polyElems n) (a b : Vec n)
    (sa : IsFace n (cfg n {.P v L} (fun _ => a))) (sb : IsFace n (cfg n {.P u M} (fun _ => b))) :
    let E := PE.P v L
    let F := PE.P u M
    IsFace n (realize {(E,a),(F,b)}) ↔ (E=F → a=b) ∧ ∀ s t,
      let x := DNM4AAux.sideStart n E s
      let z := DNM4AAux.aligned n E F s t
      let p := x ≤ z ∧ z+M ≤ x+L
      let q := z ≤ x ∧ x+L ≤ z+M
      let r := z+M ≤ x ∨ x+L ≤ z
      (p ∨ q ∨ r) ∧ (p → lsub (lab b t) (lab a s)) ∧ (q → lsub (lab a s) (lab b t)) ∧
        (r → ldisj (lab a s) (lab b t)) := by
  dsimp only
  rw [chord_test hb hp hz hn he hf rfl rfl _ _ sa sb]
  let E := PE.P v L
  let F := PE.P u M
  have boxes := DNM4AAux.boxes hn (DNM4AAux.short_of he rfl) (DNM4AAux.short_of hf rfl)
  have sub : ({E,F} : Finset PE) ⊆ polyElems n := pair_subset he hf
  have only : ∀ A ∈ ({E,F} : Finset PE), isChord A = true := by simp [E,F,isChord]
  constructor
  · rintro ⟨consistent,hc,ab,ba⟩
    refine ⟨consistent,fun s t => ?_⟩
    obtain ⟨p,r,q⟩ := boxes s t
    have lam := DNM4AAux.laminar hz hn sub only hc (E:=E) (F:=F) (by simp) (by simp) s t
    exact ⟨lam.imp p.mp (Or.imp q.mp r.mp),fun h => (ba t s).1 (p.mpr h),
      fun h => (ab s t).1 (q.mpr h),fun h => (ab s t).2 (r.mpr h).symm⟩
  · rintro ⟨consistent,H⟩
    have lam (s t) : far n F t ⊆ far n E s ∨ far n E s ⊆ far n F t ∨ Disjoint (far n F t) (far n E s) :=
      (H s t).1.imp (boxes s t).1.mpr (Or.imp (boxes s t).2.2.mpr (boxes s t).2.1.mpr)
    refine ⟨consistent,?_,?_,?_⟩
    · intro A hA B hB ne
      simp only [Finset.mem_insert,Finset.mem_singleton] at hA hB
      rcases hA with rfl|rfl <;> rcases hB with rfl|rfl
      · contradiction
      · exact (hz n hn _ he _ hf ne).mpr (poly_of_laminar hn he hf lam)
      · exact (hz n hn _ hf _ he ne).mpr (poly_of_laminar hn hf he (fun s t =>
          (lam t s).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun hd => Or.inr (Or.inr hd.symm)))))
      · contradiction
    · intro s t
      exact ⟨fun h => (H s t).2.2.1 ((boxes s t).2.2.mp h),
        fun h => (H s t).2.2.2 ((boxes s t).2.1.mp h.symm)⟩
    · intro t s
      exact ⟨fun h => (H s t).2.1 ((boxes s t).1.mp h),
        fun h => disj_sym ((H s t).2.2.2 ((boxes s t).2.1.mp h))⟩

def apart {n} (a b : Vec n) := ∀ i, a i = 0 ∨ b i = 0

private theorem mixed_apart {p m e} (hr : IsVVRowE0 p m e) (A B C D) :
    apart (stabVec p m e A B) (antiVec p m e C D) ↔ L40MS.disj B D = true := by
  have sign (a : Option Bool) : sgnO a = 0 ↔ a = none := by
    cases a with
    | none => decide
    | some b => cases b <;> decide
  simp only [L40MS.disj,decide_eq_true_eq]
  constructor
  · intro H i
    have pos : 0 < (cl p m e).get (peBlock p m e i) := by
      rw [pe_len]; exact (hr.2.2.1 _ (List.get_mem e i)).2
    simpa [stabVec,antiVec,read_offset,peBlock,i.isLt,Nat.add_assoc,sign] using H (atOffset p m e _ 0 pos)
  · intro H j
    simp only [stabVec,antiVec]
    cases hv : cpos (cl p m e) j.val with
    | none => simp
    | some v =>
      rcases v with ⟨k,t⟩
      dsimp only
      split_ifs <;> simp_all [sign] <;> first | omega | exact H _

private theorem apart_labels {n} (a b : Vec n)
    (ha : ∀ i, a i=0 ∨ a i=1 ∨ a i= -1) (hb : ∀ i, b i=0 ∨ b i=1 ∨ b i= -1) :
    (∀ s t : Bool, ldisj (lab ((2:ℤ) • a) s) (lab ((2:ℤ) • b) t)) ↔ apart a b := by
  constructor
  · intro h i
    have h' := h false false i
    have h'' := h false true i
    simp only [lab_double] at h' h''
    norm_num at h' h''
    rcases ha i with a|a|a <;> rcases hb i with b|b|b <;> omega
  · intro h s t i hi
    simp only [lab_double] at hi ⊢
    rcases h i with he|he
    · exact False.elim (hi (by rw [he,mul_zero]))
    · simpa only [he,mul_zero] using Ne.symm hi

private theorem single_shape {n} (hn : 4 ≤ n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    {E} (he : E ∈ polyElems n) (ch : isChord E = true) (a : Vec n)
    (hs : IsFace n (cfg n {E} (fun _ => (2:ℤ) • a))) :
    ∀ i, a i=0 ∨ a i=1 ∨ a i= -1 := by
  have hw := (unitProof_VECC hb hp hz n hn {E} (by simpa using he) (by simpa using ch)
    (by intro A h B k ne; simp_all) (fun _ => (2:ℤ) • a)).mp hs
  intro i
  have hh := (hw.1 E (by simp)).1 i
  simp [Pi.smul_apply] at hh
  omega

private theorem quarter_face {n v u L M : ℕ} (hn : 4 ≤ n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (he : PE.P v L ∈ polyElems n) (hf : PE.P u M ∈ polyElems n)
    (diff : DNM4AAux.center n (.P v L) = DNM4AAux.center n (.P u M) + n)
    (a b : Vec n) (sa : IsFace n (cfg n {.P v L} (fun _ => (2:ℤ) • a)))
    (sb : IsFace n (cfg n {.P u M} (fun _ => (2:ℤ) • b))) :
    IsFace n (realize {(.P v L,(2:ℤ) • a),(.P u M,(2:ℤ) • b)}) ↔ L+M ≤ n ∧ apart a b := by
  have ce : 2*wrep n (.P v L)+(L:ℤ) = (2*wrep n (.P u M)+(M:ℤ)) + n := diff
  have hL := (DNM1Aux.p_mem.mp he).2
  have hM := (DNM1Aux.p_mem.mp hf).2
  have ne : PE.P v L ≠ PE.P u M := by intro h; rw [h] at diff; omega
  have boxes (s t : Bool) :
      let x := DNM4AAux.sideStart n (.P v L) s
      let z := DNM4AAux.aligned n (.P v L) (.P u M) s t
      ¬(x ≤ z ∧ z+M ≤ x+L) ∧ ¬(z ≤ x ∧ x+L ≤ z+M) ∧
        ((z+M ≤ x ∨ x+L ≤ z) ↔ L+M ≤ n) := by
    cases s <;> cases t <;> simp [DNM4AAux.sideStart,DNM4AAux.aligned,DNM4AAux.off,
      DNM4AAux.offset,diff] <;> omega
  have cg := chord_geometry_test hn hb hp hz he hf _ _ sa sb
  dsimp only at cg
  rw [cg]
  rw [← apart_labels a b (single_shape hn hb hp hz he rfl a sa) (single_shape hn hb hp hz hf rfl b sb)]
  constructor
  · rintro ⟨_,h⟩
    have dis (s t) := (h s t).1.resolve_left (boxes s t).1 |>.resolve_left (boxes s t).2.1
    exact ⟨(boxes false false).2.2.mp (dis false false),fun s t => (h s t).2.2.2 (dis s t)⟩
  · rintro ⟨hs,h⟩
    refine ⟨fun heq => (ne heq).elim,fun s t => ?_⟩
    exact ⟨Or.inr (Or.inr ((boxes s t).2.2.mpr hs)),fun H => ((boxes s t).1 H).elim,
      fun H => ((boxes s t).2.1 H).elim,fun _ => h s t⟩

private theorem rule_FT {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w : SPerm (L40MS.rk p m e)} (hw : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A : Fin p.length → Option Bool} {B D : Fin e.length → Option Bool} {C : Fin m.length → Option Bool}
    (hx : VVx.N (.F A B) ∈ qverts p m e) (hy : VVx.N (.T C D) ∈ qverts p m e) :
    (atomQ p m e w (.N (.F A B)) ∪ atomQ p m e w (.N (.T C D)) ∈ cpfC _ ↔
      qadj p m e (.N (.F A B)) (.N (.T C D)) = true) := by
  have hn := hr.2.2.2.2.2
  obtain ⟨he,ce,sa,fa⟩ := kind_F hr hb hp ht hw hm _ _ hx
  obtain ⟨hf,cf,sb,fb⟩ := kind_T hr hb hp ht hw hm _ _ hy
  have cc : DNM4AAux.center (L40MS.rk p m e) (cutF (L40MS.rk p m e) (L40MS.levF p e A B)) =
      DNM4AAux.center (L40MS.rk p m e) (cutT (L40MS.rk p m e) (L40MS.levT m e C D)) + (L40MS.rk p m e : ℤ) := by
    rw [ce,cf]; ring
  have hh := quarter_face hn hb hp hz he hf cc _ _ fa fb
  simp only [realize,Finset.image_insert,Finset.image_singleton] at hh
  rw [sa,sb,Finset.singleton_union,(ht hb hp _ hn Fold.SR w hw).1]
  simp only [cutF,cutT] at hh ⊢
  rw [hh,mixed_apart hr]
  simp [qadj,rule]

def advance (m t : ℕ) := if t+1<m then t+1 else 0

private theorem advance_lt {m t} (ht : t<m) : advance m t < m := by
  dsimp [advance]; split <;> omega

private theorem getD_block (l : List ℕ) (i : Fin l.length) : l.getD i.val 0 = l.get i := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero => rfl
    | succ i => exact ih ⟨i,by simpa using hi⟩

private theorem std_next {p m e w} (hw : IsStd p m e w) (k : block (p:=p) (m:=m) (e:=e))
    (t : ℕ) (ht : t < (cl p m e).get k) :
    w.1 (atOffset p m e k t ht) =
      atOffset p m e k (advance ((cl p m e).get k) t) (advance_lt ht) := by
  apply Fin.ext
  rw [(hw _).1]
  unfold nxt
  rw [read_offset]
  change (if t+1 < (cl p m e).getD k.val 0 then (atOffset p m e k t ht).val+1
    else (atOffset p m e k t ht).val-t) = _
  rw [getD_block _ k]
  simp only [atOffset,advance]
  split <;> omega

private theorem std_sign {p m e w} (hw : IsStd p m e w) (k : block (p:=p) (m:=m) (e:=e))
    (t : ℕ) (ht : t < (cl p m e).get k) :
    w.2 (atOffset p m e k t ht) = decide (p.length ≤ k.val ∧ k.val < p.length+m.length ∧ t=0) := by
  rw [(hw _).2]; simp only [neg0,read_offset]

private theorem advance_even {l t} (hl : l%2=0) (ht : t<l) :
    advance l t % 2 = 0 ↔ t%2 ≠ 0 := by
  dsimp [advance]; split <;> omega

private def flipItems {k} (I : Fin k → Option (Bool × Bool)) :=
  fun j => (I j).map fun a => (!a.1,a.2)

private theorem movement {p m e} {w : SPerm (L40MS.rk p m e)} (hw : IsStd p m e w)
    (v y : Vec (L40MS.rk p m e))
    (local_move : ∀ k t ht,
      let next := advance ((cl p m e).get k) t
      (if p.length ≤ k.val ∧ k.val < p.length+m.length ∧ next=0 then (-1:ℤ) else 1) *
        v (atOffset p m e k t ht) = y (atOffset p m e k next (advance_lt ht))) : spAct w v = y := by
  funext j
  obtain ⟨k,t,ht,eq⟩ := offsets_cover (w.1.symm j)
  have next := std_next hw k t ht
  have jn : atOffset p m e k _ (advance_lt ht) = j := by rw [← next,eq,Equiv.apply_symm_apply]
  unfold spAct
  rw [← eq,← jn,std_sign hw]
  simpa only [decide_eq_true_eq] using local_move k t ht

private theorem item_flip_move {p m e} (hr : IsVVRowE0 p m e) {w} (hw : IsStd p m e w)
    (I : Fin e.length → Option (Bool × Bool)) :
    spAct w (itemVec p m e (flipItems I)) = -itemVec p m e I := by
  apply movement hw
  intro k t ht
  dsimp only
  simp only [Pi.neg_apply,itemVec,read_offset]
  by_cases pe : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length
  · let i : Fin e.length := ⟨_,pe.2⟩
    have hk : k = peBlock p m e i := Fin.ext (by dsimp [peBlock,i]; omega)
    have hl : (cl p m e).get k % 2 = 0 := by
      rw [hk,pe_len]; exact (hr.2.2.1 _ (List.get_mem e i)).1
    have parity := advance_even hl ht
    have no : ¬(p.length ≤ k.val ∧ k.val < p.length+m.length ∧ advance ((cl p m e).get k) t=0) := by omega
    simp only [if_neg no,dif_pos pe,one_mul]
    change (match flipItems I i with
      | none => (0:ℤ)
      | some (o,b) => if (o == b) = decide (t%2=0) then (if o then -1 else 1) else 0) =
      -(match I i with
        | none => (0:ℤ)
        | some (o,b) => if (o == b) = decide (advance ((cl p m e).get k) t%2=0) then (if o then -1 else 1) else 0)
    cases val : I i with
    | none => simp [flipItems,val]
    | some pair =>
      rcases pair with ⟨o,b⟩
      cases o <;> cases b <;> by_cases h : t%2=0 <;> simp_all [flipItems]
  · simp [pe]

private def capR (a b : ℕ) := PE.P (1+a/2) ((b-a)/2)
private def capL (n a b : ℕ) := PE.P (n+1-b/2) ((b-a)/2)

private theorem cap_windows {n a b : ℕ} (ha : a%2=0) (hb : b%2=0)
    (hl : a+4 ≤ b) (hr : b ≤ n) :
    wrep n (capR a b) = 1+(a/2:ℕ) ∧ wrep n (capL n a b) = (n:ℤ)+1-(b/2:ℕ) ∧
    Ref n Fold.SR (capR a b) = capL n a b ∧ eps n Fold.SR (capR a b) = -1 := by
  have len : (((b-a)/2:ℕ):ℤ) = ((b/2:ℕ):ℤ)-(a/2:ℕ) := by omega
  have vl : (((n+1-b/2):ℕ):ℤ) = (n:ℤ)+1-(b/2:ℕ) := by omega
  have eR : wrep n (capR a b) = 1+(a/2:ℕ) := by
    apply rep_of_window
    · simp [Int.ModEq,capR,ppos]
    · dsimp [capR,plen]; omega
    · dsimp [capR,plen]; omega
  have eL : wrep n (capL n a b) = (n:ℤ)+1-(b/2:ℕ) := by
    apply rep_of_window
    · simp [Int.ModEq,capL,ppos,vl]
    · dsimp [capL,plen]; omega
    · dsimp [capL,plen]; omega
  have refl : Ref n Fold.SR (capR a b) = capL n a b := by
    simp only [capR,capL,Ref,cen,PE.P.injEq,and_true]
    have e : 2-((1+a/2:ℕ):ℤ)-((b-a)/2:ℕ) = (((n+1-b/2):ℕ):ℤ) - n := by omega
    change ((2-((1+a/2:ℕ):ℤ)-((b-a)/2:ℕ))%(n:ℤ)).toNat = _
    rw [e]
    have hpos : 0 ≤ ((n+1-b/2:ℕ):ℤ) := by omega
    have hlt : ((n+1-b/2:ℕ):ℤ) < n := by omega
    simp [Int.sub_emod,Int.emod_eq_of_lt hpos hlt]
  refine ⟨eR,eL,refl,?_⟩
  change (if (2-wrep n (capR a b)-((b-a)/2:ℕ)-wrep n (Ref n Fold.SR (capR a b))) % (2*(n:ℤ)) = 0
    then (1:ℤ) else -1) = -1
  simp only [refl,eR,eL]
  have e : 2-(1+(a/2:ℕ):ℤ)-((b-a)/2:ℕ)-((n:ℤ)+1-(b/2:ℕ)) = -(n:ℤ) := by omega
  have red : (-(n:ℤ))%(2*(n:ℤ)) = n := by
    calc
      _ = (-(n:ℤ)+2*n)%(2*(n:ℤ)) := by simp
      _ = _ := by rw [show -(n:ℤ)+2*n=n by ring,Int.emod_eq_of_lt (by omega) (by omega)]
  rw [e,red,if_neg (by omega)]

private theorem kind_cap {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS)
    {w} (hw : IsStd p m e w) {al I} (hx : VVx.C al I ∈ qverts p m e) :
    let n := L40MS.rk p m e
    let b := beta e al.val I
    let r := (capR al.val b,(2:ℤ) • itemVec p m e (flipItems I))
    let l := (capL n al.val b,(2:ℤ) • itemVec p m e I)
    polyPair w (gen p m e (capFlip (.C al I))) = {r,l} ∧
      atomQ p m e w (.C al I) = realize {r,l} := by
  let n := L40MS.rk p m e
  let b := beta e al.val I
  have hv := (Finset.mem_filter.mp hx).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv
  have W := cap_windows hv.1.1.1 hv.1.2.1 hv.2 hv.1.2.2
  have pos : 1+al.val/2 < n := by dsimp [n]; omega
  have bflip : beta e al.val (flipItems I) = b := by
    unfold b beta
    rw [show capU e (flipItems I) = capU e I from capU_flip e I]
  have G : gen p m e (capFlip (.C al I)) =
      (capR al.val b,(2:ℤ) • itemVec p m e (flipItems I)) := by
    change (PE.P ((1+al.val/2)%n) ((beta e al.val (flipItems I)-al.val)/2),_) = _
    rw [bflip,Nat.mod_eq_of_lt pos]
    rfl
  have act : (-1:ℤ) • spAct w ((2:ℤ) • itemVec p m e (flipItems I)) = (2:ℤ) • itemVec p m e I := by
    funext j
    have he := congrFun (item_flip_move hr hw I) j
    simp only [Pi.neg_apply,spAct] at he
    simp only [spAct,Pi.smul_apply,smul_eq_mul]
    linear_combination -2*he
  dsimp only
  rw [atom_realize hr.2.2.2.2.2 hb hp w hx,G]
  dsimp only [b]
  simp only [polyPair,W.2.2.1,W.2.2.2,act,and_self]

private theorem pe_reduction {p m e} (hr : IsVVRowE0 p m e)
    (R : Fin (L40MS.rk p m e) → Prop) (T : Fin e.length → Bool → Prop)
    (loc : ∀ k t ht, R (atOffset p m e k t ht) ↔
      if h : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length
      then T ⟨_,h.2⟩ (decide (t%2=0)) else True) :
    (∀ j, R j) ↔ ∀ i b, T i b := by
  constructor
  · intro all i b
    have hlen := hr.2.2.1 _ (List.get_mem e i)
    change e.get i % 2 = 0 ∧ 0 < e.get i at hlen
    let k := peBlock p m e i
    let t : ℕ := if b then 0 else 1
    have ht : t < (cl p m e).get k := by
      change t < (cl p m e).get (peBlock p m e i)
      rw [pe_len]
      have hi : 1 < e.get i := by omega
      cases b
      · exact hi
      · exact hlen.2
    have H := (loc k t ht).mp (all _)
    have db : decide (t%2=0) = b := by cases b <;> rfl
    simpa [k,peBlock,db,i.isLt,Nat.add_assoc] using H
  · intro H j
    obtain ⟨k,t,ht,rfl⟩ := offsets_cover j
    apply (loc k t ht).mpr
    split
    · exact H _ _
    · trivial

private def itemCode (v : Option (Bool × Bool)) (even : Bool) : ℤ :=
  match v with
  | none => 0
  | some (o,h) => if (o == h) = even then (if o then -1 else 1) else 0

private theorem item_at {p m e} (I : Fin e.length → Option (Bool × Bool)) {k t ht} :
    itemVec p m e I (atOffset p m e k t ht) =
      if h : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length
      then itemCode (I ⟨_,h.2⟩) (decide (t%2=0)) else 0 := by
  simp only [itemVec,read_offset]
  by_cases h : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length
  · rw [dif_pos h,dif_pos h]
    rcases I ⟨k.val-p.length-m.length,h.2⟩ with _ | ⟨o,hf⟩ <;> rfl
  · rw [dif_neg h,dif_neg h]

private theorem pe_stable_at {p m e : List ℕ} {A B} {k : block (p:=p) (m:=m) (e:=e)} {t ht}
    (h : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length) :
    stabVec p m e A B (atOffset p m e k t ht) = sgnO (B ⟨_,h.2⟩) := by
  simp [stabVec,read_offset,h,show ¬k.val<p.length by omega]

private theorem pe_anti_at {p m e : List ℕ} {A B} {k : block (p:=p) (m:=m) (e:=e)} {t ht}
    (h : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length) :
    antiVec p m e A B (atOffset p m e k t ht) =
      (if t%2=0 then 1 else -1)*sgnO (B ⟨_,h.2⟩) := by
  simp [antiVec,read_offset,h,show ¬(p.length ≤ k.val ∧ k.val-p.length<m.length) by omega]

private theorem item_orient {p m e} (hr : IsVVRowE0 p m e) (I A B) :
    lsub (itemVec p m e I) (stabVec p m e A B) ↔ orientIn I B = true := by
  let T (i : Fin e.length) (b : Bool) := itemCode (I i) b ≠ 0 → sgnO (B i) = itemCode (I i) b
  unfold lsub
  rw [pe_reduction hr _ T (by
    intro k t ht
    rw [item_at]
    split <;> simp_all [T,pe_stable_at])]
  simp only [orientIn,decide_eq_true_eq]
  apply forall_congr'; intro i
  dsimp [T]
  cases val : I i with
  | none => simp [itemCode]
  | some pair =>
    rcases pair with ⟨o,h⟩
    cases b : B i with
    | none => cases o <;> cases h <;> decide
    | some s => cases o <;> cases h <;> cases s <;> decide

private theorem item_half {p m e} (hr : IsVVRowE0 p m e) (I A B) :
    lsub (itemVec p m e I) (antiVec p m e A B) ↔ halfIn I B = true := by
  let T (i : Fin e.length) (b : Bool) := itemCode (I i) b ≠ 0 →
    (if b then 1 else -1)*sgnO (B i) = itemCode (I i) b
  unfold lsub
  rw [pe_reduction hr _ T (by
    intro k t ht
    rw [item_at]
    split <;> simp_all [T,pe_anti_at])]
  simp only [halfIn,decide_eq_true_eq]
  apply forall_congr'; intro i
  dsimp [T]
  cases val : I i with
  | none => simp [itemCode]
  | some pair =>
    rcases pair with ⟨o,h⟩
    cases b : B i with
    | none => cases o <;> cases h <;> decide
    | some s => cases o <;> cases h <;> cases s <;> decide

private theorem item_incl {p m e} (hr : IsVVRowE0 p m e) (I J) :
    lsub (itemVec p m e I) (itemVec p m e J) ↔ inclI I J = true := by
  let T (i : Fin e.length) (b : Bool) := itemCode (I i) b ≠ 0 → itemCode (J i) b = itemCode (I i) b
  unfold lsub
  rw [pe_reduction hr _ T (by
    intro k t ht; simp only [item_at]; split <;> simp_all [T])]
  simp only [inclI,decide_eq_true_eq]
  apply forall_congr'; intro i
  dsimp [T]
  cases val : I i with
  | none => simp [itemCode]
  | some pair =>
    rcases pair with ⟨o,h⟩
    cases b : J i with
    | none => cases o <;> cases h <;> decide
    | some p =>
      rcases p with ⟨v,k⟩
      cases o <;> cases h <;> cases v <;> cases k <;> decide

private theorem item_orient_flip {p m e} (hr : IsVVRowE0 p m e) (I A B) :
    lsub (-itemVec p m e (flipItems I)) (stabVec p m e A B) ↔ orientIn I B = true := by
  let T (i : Fin e.length) (b : Bool) := -itemCode (flipItems I i) b ≠ 0 →
    sgnO (B i) = -itemCode (flipItems I i) b
  unfold lsub
  simp only [Pi.neg_apply]
  rw [pe_reduction hr _ T (by
    intro k t ht
    rw [item_at]
    split <;> simp_all [T,pe_stable_at])]
  simp only [orientIn,decide_eq_true_eq]
  apply forall_congr'; intro i
  dsimp [T,flipItems]
  cases val : I i with
  | none => simp [itemCode]
  | some pair =>
    rcases pair with ⟨o,h⟩
    cases b : B i with
    | none => cases o <;> cases h <;> decide
    | some s => cases o <;> cases h <;> cases s <;> decide

private theorem half_flip {k} (I : Fin k → Option (Bool × Bool)) (B) :
    halfIn (flipItems I) B = halfIn I B := by
  unfold halfIn
  congr 1
  apply propext
  apply forall_congr'; intro i
  cases h : I i with
  | none => simp [flipItems,h]
  | some pair => cases pair; simp [flipItems,h]

private theorem avoids_flip {k} (I : Fin k → Option (Bool × Bool)) (B) :
    avoids (flipItems I) B = avoids I B := by simp [avoids,flipItems]

private theorem item_avoid {p m e} (hr : IsVVRowE0 p m e) (I A B C) :
    (apart (stabVec p m e A B) (itemVec p m e I) ↔ avoids I B = true) ∧
    (apart (antiVec p m e C B) (itemVec p m e I) ↔ avoids I B = true) := by
  let T (i : Fin e.length) (b : Bool) := sgnO (B i) = 0 ∨ itemCode (I i) b = 0
  have test : (∀ i b, T i b) ↔ avoids I B = true := by
    simp only [avoids,decide_eq_true_eq]
    apply forall_congr'; intro i
    dsimp [T]
    cases val : I i with
    | none => simp [itemCode]
    | some pair =>
      rcases pair with ⟨o,h⟩
      cases b : B i with
      | none => cases o <;> cases h <;> decide
      | some s => cases o <;> cases h <;> cases s <;> decide
  constructor
  · refine (pe_reduction hr _ T ?_).trans test
    intro k t ht
    rw [item_at]; split <;> simp_all [T,pe_stable_at]
  · refine (pe_reduction hr _ T ?_).trans test
    intro k t ht
    rw [item_at]; split <;> try simp_all [T,pe_anti_at]
    split <;> simp_all

private theorem crossing_cut_test {n v u L M : ℕ} (hn : 4 ≤ n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (he : PE.P v L ∈ polyElems n) (hf : PE.P u M ∈ polyElems n) (ne : PE.P v L ≠ PE.P u M)
    (a b : Vec n) (sa : IsFace n (cfg n {.P v L} (fun _ => (2:ℤ) • a)))
    (sb : IsFace n (cfg n {.P u M} (fun _ => (2:ℤ) • b)))
    (flip : Bool) (inside outside : Prop)
    (layout : ∀ s t : Bool,
      let x := DNM4AAux.sideStart n (.P v L) s
      let z := DNM4AAux.aligned n (.P v L) (.P u M) s t
      let same := t = (if flip then !s else s)
      ((x ≤ z ∧ z+M ≤ x+L) ↔ inside ∧ same) ∧ ¬(z ≤ x ∧ x+L ≤ z+M) ∧
        ((z+M ≤ x ∨ x+L ≤ z) ↔ outside ∨ ¬same)) :
    IsFace n (realize {(.P v L,(2:ℤ) • a),(.P u M,(2:ℤ) • b)}) ↔
      (inside ∧ lsub (if flip then -b else b) a) ∨ (outside ∧ apart a b) := by
  have cg := chord_geometry_test hn hb hp hz he hf _ _ sa sb
  dsimp only at cg
  rw [cg]
  have signs := apart_labels a b (single_shape hn hb hp hz he rfl a sa) (single_shape hn hb hp hz hf rfl b sb)
  constructor
  · rintro ⟨_,H⟩
    by_cases h : outside
    · exact Or.inr ⟨h,signs.mp (fun s t => (H s t).2.2.2 ((layout s t).2.2.mpr (Or.inl h)))⟩
    · have same : flip = (if flip then !false else false) := by cases flip <;> rfl
      have lay := layout false flip
      have inc := ((H false flip).1.resolve_right (fun e => e.elim lay.2.1
        (fun r => (lay.2.2.mp r).elim h (fun n => n same))))
      refine Or.inl ⟨(lay.1.mp inc).1,?_⟩
      have sub := (H false flip).2.1 inc
      cases flip <;> simpa only [lsub,lab_double,Bool.false_eq_true,if_true,if_false,one_mul,neg_one_mul,Pi.neg_apply] using sub
  · intro ok
    refine ⟨fun heq => (ne heq).elim,fun s t => ?_⟩
    obtain ⟨p,nq,r⟩ := layout s t
    have norm : (inside ∧ t=(if flip then !s else s)) ∨ outside ∨ t≠(if flip then !s else s) := by
      by_cases e : t=(if flip then !s else s)
      · rcases ok with ⟨h,_⟩|⟨h,_⟩
        · exact Or.inl ⟨h,e⟩
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr e)
    refine ⟨norm.imp p.mpr (fun H => Or.inr (r.mpr H)),?_,fun H => (nq H).elim,?_⟩
    · intro inc
      obtain ⟨_,hs⟩ := p.mp inc
      have notdis : ¬(DNM4AAux.aligned n (.P v L) (.P u M) s t + M ≤ DNM4AAux.sideStart n (.P v L) s ∨
          DNM4AAux.sideStart n (.P v L) s + L ≤ DNM4AAux.aligned n (.P v L) (.P u M) s t) := by
        obtain ⟨h1,h2⟩ := inc
        have hM := (DNM1Aux.p_mem.mp hf).2.1
        omega
      rcases ok with ⟨_,sub⟩|⟨h,_⟩
      · intro i hi
        have si := sub i
        simp only [lab_double] at hi ⊢
        cases flip <;> cases s <;> cases t <;> simp at hs si hi ⊢ <;> omega
      · exact (notdis (r.mpr (Or.inl h))).elim
    · intro dis
      rcases ok with ⟨h,sub⟩|⟨_,ap⟩
      · have diff : t≠(if flip then !s else s) := by
          intro eq
          obtain ⟨h1,h2⟩ := p.mpr ⟨h,eq⟩
          have hM := (DNM1Aux.p_mem.mp hf).2.1
          omega
        intro i ha same
        have si := sub i
        simp only [lab_double] at ha same
        cases flip <;> cases s <;> cases t <;> simp at diff si ha same <;> omega
      · exact signs.mpr ap s t

private theorem union_test {n} (hn : 4 ≤ n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (P Q : Finset (PE × Vec n)) (pv : ∀ a ∈ P, a.1 ∈ polyElems n) (qv' : ∀ a ∈ Q, a.1 ∈ polyElems n)
    (pf : IsFace n (realize P)) (qf : IsFace n (realize Q)) :
    IsFace n (realize P ∪ realize Q) ↔ ∀ a ∈ P, ∀ b ∈ Q, IsFace n (realize {a,b}) := by
  classical
  have eq : realize P ∪ realize Q = realize (P ∪ Q) := by simp only [realize,Finset.image_union]
  rw [eq,pairwise_realize hn hb hp hz _ (fun a ha => (Finset.mem_union.mp ha).elim (pv a) (qv' a))]
  constructor
  · intro H a ha b hb'
    exact H a (Finset.mem_union_left _ ha) b (Finset.mem_union_right _ hb')
  · intro H a ha b hb'
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb' with hb'|hb'
    · exact (pairwise_realize hn hb hp hz P pv).mp pf a ha b hb'
    · exact H a ha b hb'
    · simpa only [Finset.pair_comm b a] using H b hb' a ha
    · exact (pairwise_realize hn hb hp hz Q qv').mp qf a ha b hb'

private theorem cap_cut_layout {n a b L : ℕ} (ha : a%2=0) (hb : b%2=0) (hab : a+4≤b) (hbn : b≤n)
    (hL : 2≤L ∧ L+1≤n) (front mirror : Bool) (even : if front then L%2=0 else (n-L)%2=0) :
    let E := if front then cutF n L else cutT n L
    let F := if mirror then capL n a b else capR a b
    let M := (b-a)/2
    let inside := if front then b≤L else n-L≤a
    let outside := if front then L≤a else b≤n-L
    let flip := front && !mirror
    E ≠ F ∧ ∀ s t : Bool,
      let x := DNM4AAux.sideStart n E s
      let z := DNM4AAux.aligned n E F s t
      let same := t = (if flip then !s else s)
      ((x ≤ z ∧ z+M ≤ x+L) ↔ inside ∧ same) ∧ ¬(z ≤ x ∧ x+L ≤ z+M) ∧
        ((z+M ≤ x ∨ x+L ≤ z) ↔ outside ∨ ¬same) := by
  have hn : 4≤n := by omega
  have ⟨cr,cl,_,_⟩ := cap_windows ha hb hab hbn
  have cenR : DNM4AAux.center n (capR a b) = 2+2*(a/2:ℕ)+( ((b-a)/2:ℕ):ℤ) := by
    change 2 * wrep n (capR a b) + ((b-a)/2:ℕ) = _
    rw [cr]; ring
  have cenL : DNM4AAux.center n (capL n a b) = 2*((n:ℤ)+1-(b/2:ℕ)) + ((b-a)/2:ℕ) := by
    change 2 * wrep n (capL n a b) + ((b-a)/2:ℕ) = _
    rw [cl]
  cases front with
  | false =>
      change (n-L)%2=0 at even
      have w := (cutT_window hn hL.1 hL.2 even).1
      have cen : DNM4AAux.center n (cutT n L) = (n:ℤ)+2 := by
        change 2*wrep n (cutT n L)+(L:ℤ) = _
        rw [w]; omega
      cases mirror <;>
        simp only [Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true,
          Bool.and_false,Bool.and_true,Bool.false_and,Bool.true_and] <;> constructor
      all_goals first
      | intro eq
        have h := congrArg (DNM4AAux.center n) eq
        simp only [cen,cenR,cenL] at h
        omega
      | intro s t
        cases s <;> cases t <;>
          simp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset,w,cr,cl,cen,cenL,cenR] <;>
          (try split_ifs) <;> (try simp only [one_mul,neg_one_mul,zero_mul]) <;> omega
  | true =>
      change L%2=0 at even
      have w := (cutF_window hn hL.1 hL.2 even).1
      have cen : DNM4AAux.center n (cutF n L) = 2*(n:ℤ)+2 := by
        change 2*wrep n (cutF n L)+(L:ℤ) = _
        rw [w]; omega
      cases mirror <;>
        simp only [Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true,
          Bool.and_false,Bool.and_true,Bool.false_and,Bool.true_and] <;> constructor
      all_goals first
      | intro eq
        have h := congrArg (DNM4AAux.center n) eq
        simp only [cen,cenR,cenL] at h
        omega
      | intro s t
        cases s <;> cases t <;>
          simp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset,w,cr,cl,cen,cenL,cenR] <;>
          (try split_ifs) <;> (try simp only [one_mul,neg_one_mul,zero_mul]) <;> omega

private theorem elem_Fcap {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    {al b : ℕ} (ha : al%2=0) (hbe : b%2=0) (hab : al+4≤b) (hbn : b≤L40MS.rk p m e)
    (A : Fin p.length → Option Bool) (B : Fin e.length → Option Bool) (I : Fin e.length → Option (Bool × Bool))
    (mirror : Bool) :
    let n := L40MS.rk p m e
    let L := L40MS.levF p e A B
    let E := cutF n L
    let F := if mirror then capL n al b else capR al b
    let Y := stabVec p m e A B
    let X := itemVec p m e (if mirror then I else flipItems I)
    2≤L ∧ L+1≤n → L%2=0 →
    E ∈ polyElems n → F ∈ polyElems n →
    IsFace n (cfg n {E} (fun _ => (2:ℤ) • Y)) → IsFace n (cfg n {F} (fun _ => (2:ℤ) • X)) →
    (IsFace n (realize {(E,(2:ℤ) • Y),(F,(2:ℤ) • X)}) ↔
      ((b≤L) ∧ orientIn I B = true) ∨ ((L≤al) ∧ avoids I B = true)) := by
  dsimp only
  intro hL even he hf sa sb
  have hn := hr.2.2.2.2.2
  have lay := cap_cut_layout ha hbe hab hbn hL true mirror even
  cases mirror
  · simp only [Bool.false_eq_true,if_false] at hf sb ⊢
    have H := crossing_cut_test hn hb hp hz he hf lay.1 _ _ sa sb true _ _ lay.2
    simpa only [cutF,cutT,capR,capL,Bool.false_eq_true,if_false,if_true,item_orient_flip hr,
      (item_avoid hr (flipItems I) A B (fun _ => none)).1,avoids_flip] using H
  · simp only [if_true] at hf sb ⊢
    have H := crossing_cut_test hn hb hp hz he hf lay.1 _ _ sa sb false _ _ lay.2
    simpa only [cutF,cutT,capR,capL,Bool.false_eq_true,if_false,if_true,item_orient hr,
      (item_avoid hr I A B (fun _ => none)).1] using H

private theorem elem_Tcap {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    {al b : ℕ} (ha : al%2=0) (hbe : b%2=0) (hab : al+4≤b) (hbn : b≤L40MS.rk p m e)
    (A : Fin m.length → Option Bool) (B : Fin e.length → Option Bool) (I : Fin e.length → Option (Bool × Bool))
    (mirror : Bool) :
    let n := L40MS.rk p m e
    let L := L40MS.levT m e A B
    let E := cutT n L
    let F := if mirror then capL n al b else capR al b
    let Y := antiVec p m e A B
    let X := itemVec p m e (if mirror then I else flipItems I)
    2≤L ∧ L+1≤n → (n-L)%2=0 →
    E ∈ polyElems n → F ∈ polyElems n →
    IsFace n (cfg n {E} (fun _ => (2:ℤ) • Y)) → IsFace n (cfg n {F} (fun _ => (2:ℤ) • X)) →
    (IsFace n (realize {(E,(2:ℤ) • Y),(F,(2:ℤ) • X)}) ↔
      ((n-L≤al) ∧ halfIn I B = true) ∨ ((b≤n-L) ∧ avoids I B = true)) := by
  dsimp only
  intro hL even he hf sa sb
  have hn := hr.2.2.2.2.2
  have lay := cap_cut_layout ha hbe hab hbn hL false mirror even
  cases mirror
  · simp only [Bool.false_eq_true,if_false] at hf sb ⊢
    have H := crossing_cut_test hn hb hp hz he hf lay.1 _ _ sa sb false _ _ lay.2
    simpa only [cutF,cutT,capR,capL,Bool.false_eq_true,if_false,if_true,item_half hr,half_flip,
      (item_avoid hr (flipItems I) (fun _ => none) B A).2,avoids_flip] using H
  · simp only [if_true] at hf sb ⊢
    have H := crossing_cut_test hn hb hp hz he hf lay.1 _ _ sa sb false _ _ lay.2
    simpa only [cutF,cutT,capR,capL,Bool.false_eq_true,if_false,if_true,item_half hr,
      (item_avoid hr I (fun _ => none) B A).2] using H

theorem cap_data {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS)
    {w} (hw : IsStd p m e w) (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {al I} (hx : VVx.C al I ∈ qverts p m e) :
    let n := L40MS.rk p m e
    let b := beta e al.val I
    let r := (capR al.val b,(2:ℤ) • itemVec p m e (flipItems I))
    let l := (capL n al.val b,(2:ℤ) • itemVec p m e I)
    r.1 ∈ polyElems n ∧ l.1 ∈ polyElems n ∧ atomQ p m e w (.C al I) = realize {r,l} ∧
      IsFace n (realize {r,l}) ∧ IsFace n (cfg n {r.1} (fun _ => r.2)) ∧
      IsFace n (cfg n {l.1} (fun _ => l.2)) := by
  classical
  have hv := (Finset.mem_filter.mp hx).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv
  have ⟨_,eq⟩ := kind_cap hr hb hp hw hx
  have hface : IsFace _ (atomQ p m e w (.C al I)) := (Finset.mem_filter.mp (Finset.mem_filter.mp (hm _ hx)).1).2
  rw [eq] at hface
  refine ⟨DNM1Aux.p_mem.mpr ⟨by omega, by omega, by omega⟩,
    DNM1Aux.p_mem.mpr ⟨by omega,by omega,by omega⟩, eq,hface,?_,?_⟩
  all_goals
    apply face_down hface
    simp [cfg,realize]

private theorem rule_Fcap {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w} (hw : IsStd p m e w) (heven : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A : Fin p.length → Option Bool} {B : Fin e.length → Option Bool} {al I}
    (hx : VVx.N (.F A B) ∈ qverts p m e) (hy : VVx.C al I ∈ qverts p m e) :
    (atomQ p m e w (.N (.F A B)) ∪ atomQ p m e w (.C al I) ∈ cpfC _ ↔
      qadj p m e (.N (.F A B)) (.C al I) = true) := by
  let n := L40MS.rk p m e
  let L := L40MS.levF p e A B
  let b := beta e al.val I
  let E := (cutF n L, (2:ℤ) • stabVec p m e A B)
  let R := (capR al.val b, (2:ℤ) • itemVec p m e (flipItems I))
  let S := (capL n al.val b, (2:ℤ) • itemVec p m e I)
  have hn := hr.2.2.2.2.2
  have hv := (Finset.mem_filter.mp hx).2
  have hc := (Finset.mem_filter.mp hy).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv hc
  obtain ⟨he,_,se,fe⟩ := kind_F hr hb hp ht heven hm _ _ hx
  obtain ⟨hR,hS,sc,fc,fR,fS⟩ := cap_data hr hb hp hw hm hy
  have P (mirror : Bool) := elem_Fcap hr hb hp hz hc.1.1.1 hc.1.2.1 hc.2 hc.1.2.2 A B I mirror
    ⟨hv.1.2,hv.2⟩ hv.1.1.1 he
  have e : atomQ p m e w (.N (.F A B)) = realize {E} := by simpa [E,realize] using se
  have ef : IsFace n (realize {E}) := by simpa [cfg,realize,E] using fe
  rw [e,sc,(ht hb hp _ hn Fold.SR w heven).1]
  change IsFace n (realize {E} ∪ realize {R,S}) ↔ _
  rw [union_test hn hb hp hz {E} {R,S} (by simpa using he) (by simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,forall_eq']; exact ⟨hR,hS⟩) ef fc]
  simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,forall_eq']
  rw [show IsFace n (realize {E,R}) ↔ ((b≤L) ∧ orientIn I B = true) ∨ ((L≤al.val) ∧ avoids I B = true) from P false hR fe fR,
    show IsFace n (realize {E,S}) ↔ ((b≤L) ∧ orientIn I B = true) ∨ ((L≤al.val) ∧ avoids I B = true) from P true hS fe fS]
  simp [qadj,capN,n,L,b,or_comm]

private theorem rule_Tcap {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w} (hw : IsStd p m e w) (heven : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A : Fin m.length → Option Bool} {B : Fin e.length → Option Bool} {al I}
    (hx : VVx.N (.T A B) ∈ qverts p m e) (hy : VVx.C al I ∈ qverts p m e) :
    (atomQ p m e w (.N (.T A B)) ∪ atomQ p m e w (.C al I) ∈ cpfC _ ↔
      qadj p m e (.N (.T A B)) (.C al I) = true) := by
  let n := L40MS.rk p m e
  let L := L40MS.levT m e A B
  let b := beta e al.val I
  let E := (cutT n L, (2:ℤ) • antiVec p m e A B)
  let R := (capR al.val b, (2:ℤ) • itemVec p m e (flipItems I))
  let S := (capL n al.val b, (2:ℤ) • itemVec p m e I)
  have hn := hr.2.2.2.2.2
  have hv := (Finset.mem_filter.mp hx).2
  have hc := (Finset.mem_filter.mp hy).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv hc
  obtain ⟨he,_,se,fe⟩ := kind_T hr hb hp ht heven hm _ _ hx
  obtain ⟨hR,hS,sc,fc,fR,fS⟩ := cap_data hr hb hp hw hm hy
  have P (mirror : Bool) := elem_Tcap hr hb hp hz hc.1.1.1 hc.1.2.1 hc.2 hc.1.2.2 A B I mirror
    ⟨hv.1.2,hv.2⟩ hv.1.1.1 he
  have e : atomQ p m e w (.N (.T A B)) = realize {E} := by simpa [E,realize] using se
  have ef : IsFace n (realize {E}) := by simpa [cfg,realize,E] using fe
  rw [e,sc,(ht hb hp _ hn Fold.SR w heven).1]
  change IsFace n (realize {E} ∪ realize {R,S}) ↔ _
  rw [union_test hn hb hp hz {E} {R,S} (by simpa using he) (by simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,forall_eq']; exact ⟨hR,hS⟩) ef fc]
  simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,forall_eq']
  rw [show IsFace n (realize {E,R}) ↔ ((n-L≤al.val) ∧ halfIn I B = true) ∨ ((b≤n-L) ∧ avoids I B = true) from P false hR fe fR,
    show IsFace n (realize {E,S}) ↔ ((n-L≤al.val) ∧ halfIn I B = true) ∨ ((b≤n-L) ∧ avoids I B = true) from P true hS fe fS]
  simp [qadj,capN,n,L,b,or_comm]

private def capItems {k} (m : Bool) (I : Fin k → Option (Bool × Bool)) :=
  if m then I else flipItems I

private theorem capItems_incl {k} (I J : Fin k → Option (Bool × Bool)) (m : Bool) :
    inclI (capItems m I) (capItems m J) = inclI I J := by
  cases m
  · simp only [capItems,Bool.false_eq_true,if_false,inclI]
    congr 1
    apply propext
    apply forall_congr'; intro i
    cases a : I i with
    | none => simp [flipItems,a]
    | some p =>
      cases b : J i with
      | none => simp [flipItems,a,b]
      | some q => cases p; cases q; simp [flipItems,a,b]
  · rfl

private theorem cap_supports {p m e} (hr : IsVVRowE0 p m e) (I J : Fin e.length → Option (Bool × Bool)) :
    (∀ r t, apart (itemVec p m e (capItems r I)) (itemVec p m e (capItems t J))) ↔ disjI I J = true := by
  let T (i : Fin e.length) (odd : Bool) := ∀ r t : Bool,
    itemCode (capItems r I i) odd = 0 ∨ itemCode (capItems t J i) odd = 0
  have H := pe_reduction hr (fun j => ∀ r t : Bool, itemVec p m e (capItems r I) j = 0 ∨
    itemVec p m e (capItems t J) j = 0) T (by
      intro k t ht
      by_cases h : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length <;> simp [item_at,h,T])
  have P : (∀ i b, T i b) ↔ disjI I J = true := by
    simp only [disjI,decide_eq_true_eq]
    apply forall_congr'; intro i
    dsimp [T]
    cases a : I i with
    | none => simp [capItems,flipItems,itemCode,a]
    | some u =>
      rcases u with ⟨o,s⟩
      cases b : J i with
      | none => simp [capItems,flipItems,itemCode,b]
      | some v =>
        rcases v with ⟨p,t⟩
        cases o <;> cases s <;> cases p <;> cases t <;>
          simp [capItems,flipItems,itemCode,a,b]
  exact (show (∀ r t, apart (itemVec p m e (capItems r I)) (itemVec p m e (capItems t J))) ↔ _ from
    ⟨fun h j r t => h r t j,fun h r t j => h j r t⟩).trans (H.trans P)

private theorem cap_cross_support {p m e} (hr : IsVVRowE0 p m e) (I J) (r t : Bool) (ne : r≠t)
    (inc : inclI I J = true ∨ inclI J I = true) :
    apart (itemVec p m e (capItems r I)) (itemVec p m e (capItems t J)) := by
  let T (i : Fin e.length) (b : Bool) :=
    itemCode (capItems r I i) b = 0 ∨ itemCode (capItems t J i) b = 0
  unfold apart
  refine (pe_reduction hr (fun j => itemVec p m e (capItems r I) j = 0 ∨ itemVec p m e (capItems t J) j = 0) T (by
    intro k t ht
    by_cases h : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length <;> simp [item_at,T,h])).mpr ?_
  intro i b
  have one : I i = none ∨ J i = none ∨ I i = J i := by
    rcases inc with h|h
    · rcases (of_decide_eq_true h) i with hi|hij
      · exact Or.inl hi
      · exact Or.inr (Or.inr hij)
    · rcases (of_decide_eq_true h) i with hj|hji
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr hji.symm)
  dsimp [T]
  rcases one with hi|hj|eq
  · cases r <;> simp [capItems,flipItems,itemCode,hi]
  · cases t <;> simp [capItems,flipItems,itemCode,hj]
  · cases a : J i with
    | none => cases r <;> simp [capItems,flipItems,itemCode,eq,a]
    | some v =>
      rcases v with ⟨o,s⟩
      cases r <;> cases t <;> cases b <;> cases o <;> cases s <;> simp_all [capItems,flipItems,itemCode]

private def capElem (n a b : ℕ) (mirror : Bool) :=
  if mirror then capL n a b else capR a b

private theorem cap_layout {n a b c d : ℕ}
    (ha : a%2=0) (hb : b%2=0) (hc : c%2=0) (hd : d%2=0)
    (ab : a+4≤b) (cd : c+4≤d) (bn : b≤n) (dn : d≤n) (i j s t : Bool) :
    let E := capElem n a b i
    let F := capElem n c d j
    let L := (b-a)/2
    let M := (d-c)/2
    let x := DNM4AAux.sideStart n E s
    let z := DNM4AAux.aligned n E F s t
    ((x≤z ∧ z+M≤x+L) ↔ i=j ∧ s=t ∧ a≤c ∧ d≤b) ∧
    ((z≤x ∧ x+L≤z+M) ↔ i=j ∧ s=t ∧ c≤a ∧ b≤d) ∧
    ((z+M≤x ∨ x+L≤z) ↔ i≠j ∨ s≠t ∨ b≤c ∨ d≤a) := by
  obtain ⟨er,el,_,_⟩ := cap_windows ha hb ab bn
  obtain ⟨fr,fl,_,_⟩ := cap_windows hc hd cd dn
  dsimp only
  simp only [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset]
  have lenR (a b : ℕ) : plen n (capR a b) = (b-a)/2 := rfl
  have lenL (a b : ℕ) : plen n (capL n a b) = (b-a)/2 := rfl
  by_cases order : DNM4AAux.center n (capElem n c d j) ≤ DNM4AAux.center n (capElem n a b i)
  all_goals
    simp only [order,if_true,if_false]
    cases i <;> cases j <;> cases s <;> cases t <;>
      simp [capElem,DNM4AAux.sideStart,DNM4AAux.center,er,el,fr,fl,lenR,lenL] at order ⊢ <;> omega

private def CapTests {p m e : List ℕ} (I J : Fin e.length → Option (Bool × Bool)) (a b c d : ℕ) :=
  ∀ i j s t : Bool,
    let X := itemVec p m e (capItems i I)
    let Y := itemVec p m e (capItems j J)
    let P := i=j ∧ s=t ∧ a≤c ∧ d≤b
    let Q := i=j ∧ s=t ∧ c≤a ∧ b≤d
    let R := i≠j ∨ s≠t ∨ b≤c ∨ d≤a
    (P ∨ Q ∨ R) ∧ (P → lsub (lab ((2:ℤ) • Y) t) (lab ((2:ℤ) • X) s)) ∧
      (Q → lsub (lab ((2:ℤ) • X) s) (lab ((2:ℤ) • Y) t)) ∧
      (R → ldisj (lab ((2:ℤ) • X) s) (lab ((2:ℤ) • Y) t))

private theorem item_shape {p m e} (I : Fin e.length → Option (Bool × Bool)) (j : Fin (L40MS.rk p m e)) :
    itemVec p m e I j = 0 ∨ itemVec p m e I j = 1 ∨ itemVec p m e I j = -1 := by
  have code (v : Option (Bool × Bool)) (b : Bool) :
      itemCode v b = 0 ∨ itemCode v b = 1 ∨ itemCode v b = -1 := by
    cases v with
    | none => exact Or.inl rfl
    | some p => rcases p with ⟨o,h⟩; cases o <;> cases h <;> cases b <;> decide
  obtain ⟨k,t,ht,rfl⟩ := offsets_cover j
  by_cases h : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length
  · simp only [item_at,dif_pos h]
    exact code _ _
  · simp only [item_at,dif_neg h,true_or]

private theorem cap_tests_iff {p m e} (hr : IsVVRowE0 p m e)
    (I J : Fin e.length → Option (Bool × Bool))
    (a b c d : ℕ) (hab : a+4≤b) (hcd : c+4≤d)
    (hne : a=c → I=J → False) :
    CapTests (p:=p) (m:=m) (e:=e) I J a b c d ↔ ¬(a=c ∧ b=d) ∧
      ((a≤c ∧ d≤b ∧ inclI J I = true) ∨ (c≤a ∧ b≤d ∧ inclI I J = true) ∨
        ((b≤c ∨ d≤a) ∧ disjI I J = true)) := by
  classical
  let X := fun i => itemVec p m e (capItems i I)
  let Y := fun j => itemVec p m e (capItems j J)
  have incl (J K : Fin e.length → Option (Bool × Bool)) (i : Bool) :
      lsub (itemVec p m e (capItems i J)) (itemVec p m e (capItems i K)) ↔ inclI J K = true := by
    rw [item_incl hr,capItems_incl]
  have apart_iff (i j : Bool) := apart_labels (X i) (Y j) (item_shape _) (item_shape _)
  constructor
  · intro all
    have H := all true true false false
    have subJI (h : a≤c ∧ d≤b) : inclI J I = true := by
      apply (incl J I true).mp
      simpa only [lsub,lab_double,Bool.false_eq_true,if_false,one_mul] using H.2.1 ⟨rfl,rfl,h⟩
    have subIJ (h : c≤a ∧ b≤d) : inclI I J = true := by
      apply (incl I J true).mp
      simpa only [lsub,lab_double,Bool.false_eq_true,if_false,one_mul] using H.2.2.1 ⟨rfl,rfl,h⟩
    refine ⟨?_,?_⟩
    · rintro ⟨rfl,rfl⟩
      apply hne rfl
      funext k
      have h := (of_decide_eq_true (subJI ⟨le_rfl,le_rfl⟩)) k
      have g := (of_decide_eq_true (subIJ ⟨le_rfl,le_rfl⟩)) k
      rcases h with h|h <;> rcases g with g|g <;> simp_all
    · rcases H.1 with h|h|h
      · exact Or.inl ⟨h.2.2.1,h.2.2.2,subJI h.2.2⟩
      · exact Or.inr (Or.inl ⟨h.2.2.1,h.2.2.2,subIJ h.2.2⟩)
      · have sep : b≤c ∨ d≤a := by simpa using h
        exact Or.inr (Or.inr ⟨sep,(cap_supports hr I J).mp (fun i j => (apart_iff i j).mp
          (fun s t => (all i j s t).2.2.2 (Or.inr (Or.inr sep))))⟩)
  · rintro ⟨ne,law⟩ i j s t
    have contain₁ : a≤c ∧ d≤b → inclI J I = true := by
      intro h
      rcases law with h|h|h
      · exact h.2.2
      · exfalso; apply ne; constructor <;> omega
      · exfalso; rcases h.1 with h|h <;> omega
    have contain₂ : c≤a ∧ b≤d → inclI I J = true := by
      intro h
      rcases law with h|h|h
      · exfalso; apply ne; constructor <;> omega
      · exact h.2.2
      · exfalso; rcases h.1 with h|h <;> omega
    have signed {v z : Vec (L40MS.rk p m e)} (h : lsub v z) (s : Bool) :
        lsub (lab ((2:ℤ) • v) s) (lab ((2:ℤ) • z) s) := by
      intro k hk
      simp only [lab_double] at *
      rw [h k (right_ne_zero_of_mul hk)]
    refine ⟨?_,?_,?_,?_⟩
    · by_cases e : i=j
      · by_cases f : s=t
        · rcases law with h|h|h
          · exact Or.inl ⟨e,f,h.1,h.2.1⟩
          · exact Or.inr (Or.inl ⟨e,f,h.1,h.2.1⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl f)))
      · exact Or.inr (Or.inr (Or.inl e))
    · rintro ⟨hij,hst,h⟩
      subst j
      subst t
      exact signed ((incl J I i).mpr (contain₁ h)) s
    · rintro ⟨hij,hst,h⟩
      subst j
      subst t
      exact signed ((incl I J i).mpr (contain₂ h)) s
    · intro dis
      rcases law with h|h|h
      · by_cases eq : i=j
        · subst j
          apply concentric_labels (Or.inr ((incl J I i).mpr h.2.2))
          rcases dis with no|no|left|right <;> first | exact no | contradiction | omega
        · exact (apart_iff i j).mpr (cap_cross_support hr I J i j eq (Or.inr h.2.2)) s t
      · by_cases eq : i=j
        · subst j
          apply concentric_labels (Or.inl ((incl I J i).mpr h.2.2))
          rcases dis with no|no|left|right <;> first | exact no | contradiction | omega
        · exact (apart_iff i j).mpr (cap_cross_support hr I J i j eq (Or.inl h.2.2)) s t
      · exact (apart_iff i j).mpr ((cap_supports hr I J).mpr h.2 i j) s t

theorem capcap_iff (e : List ℕ) (a c : ℕ) (I J : Fin e.length → Option (Bool × Bool)) :
    capcap e a I c J = true ↔ ¬(a = c ∧ beta e a I = beta e c J) ∧
      ((a ≤ c ∧ beta e c J ≤ beta e a I ∧ inclI J I = true) ∨
        (c ≤ a ∧ beta e a I ≤ beta e c J ∧ inclI I J = true) ∨
        ((beta e a I ≤ c ∨ beta e c J ≤ a) ∧ disjI I J = true)) := by
  unfold capcap
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,Bool.and_eq_false_iff,
    decide_eq_false_iff_not,not_and_or]
  constructor
  · rintro ⟨h1,(h2|h2)|h2⟩
    · exact ⟨h1,Or.inr (Or.inl ⟨h2.1.1,h2.1.2,h2.2⟩)⟩
    · exact ⟨h1,Or.inl ⟨h2.1.1,h2.1.2,h2.2⟩⟩
    · exact ⟨h1,Or.inr (Or.inr h2)⟩
  · rintro ⟨h1,h2|h2|h2⟩
    · exact ⟨h1,Or.inl (Or.inr ⟨⟨h2.1,h2.2.1⟩,h2.2.2⟩)⟩
    · exact ⟨h1,Or.inl (Or.inl ⟨⟨h2.1,h2.2.1⟩,h2.2.2⟩)⟩
    · exact ⟨h1,Or.inr h2⟩

private theorem rule_capcap {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w} (hw : IsStd p m e w) (heven : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {al I al' J} (hx : VVx.C al I ∈ qverts p m e) (hy : VVx.C al' J ∈ qverts p m e)
    (ne : (VVx.C al I : V p m e) ≠ VVx.C al' J) :
    atomQ p m e w (.C al I) ∪ atomQ p m e w (.C al' J) ∈ cpfC _ ↔
      qadj p m e (.C al I) (.C al' J) = true := by
  let n := L40MS.rk p m e
  let a := al.val
  let b := beta e a I
  let c := al'.val
  let d := beta e c J
  let X (i : Bool) := (capElem n a b i, (2:ℤ) • itemVec p m e (capItems i I))
  let Y (j : Bool) := (capElem n c d j, (2:ℤ) • itemVec p m e (capItems j J))
  have h := (Finset.mem_filter.mp hx).2
  have k := (Finset.mem_filter.mp hy).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at h k
  have layout := cap_layout h.1.1.1 h.1.2.1 k.1.1.1 k.1.2.1 h.2 k.2 h.1.2.2 k.1.2.2
  obtain ⟨xr,xl,ex,fx,fr,fl⟩ := cap_data hr hb hp hw hm hx
  obtain ⟨yr,yl,ey,fy,gr,gl⟩ := cap_data hr hb hp hw hm hy
  have hx' (i) : (X i).1 ∈ polyElems n ∧ IsFace n (cfg n {(X i).1} (fun _ => (X i).2)) := by
    cases i
    · exact ⟨xr,fr⟩
    · exact ⟨xl,fl⟩
  have hy' (j) : (Y j).1 ∈ polyElems n ∧ IsFace n (cfg n {(Y j).1} (fun _ => (Y j).2)) := by
    cases j
    · exact ⟨yr,gr⟩
    · exact ⟨yl,gl⟩
  have base := union_test hr.2.2.2.2.2 hb hp hz {X false,X true} {Y false,Y true}
    (by simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,forall_eq']; exact ⟨xr,xl⟩)
    (by simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,forall_eq']; exact ⟨yr,yl⟩) fx fy
  have perm : (∀ A ∈ ({X false,X true} : Finset _), ∀ B ∈ ({Y false,Y true} : Finset _),
      IsFace n (realize {A,B})) ↔ ∀ i j, IsFace n (realize {X i,Y j}) := by
    constructor
    · intro H i j
      have hi : X i ∈ ({X false,X true} : Finset _) := by
        cases i
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hj : Y j ∈ ({Y false,Y true} : Finset _) := by
        cases j
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact H _ hi _ hj
    · intro H A hA B hB
      simp only [Finset.mem_insert,Finset.mem_singleton] at hA hB
      rcases hA with rfl|rfl <;> rcases hB with rfl|rfl
      · exact H false false
      · exact H false true
      · exact H true false
      · exact H true true
  have test (i j : Bool) :
      IsFace n (realize {X i,Y j}) ↔
        ((X i).1=(Y j).1 → (X i).2=(Y j).2) ∧ ∀ s t,
          let P := i=j ∧ s=t ∧ a≤c ∧ d≤b
          let Q := i=j ∧ s=t ∧ c≤a ∧ b≤d
          let R := i≠j ∨ s≠t ∨ b≤c ∨ d≤a
          (P ∨ Q ∨ R) ∧ (P → lsub (lab (Y j).2 t) (lab (X i).2 s)) ∧
          (Q → lsub (lab (X i).2 s) (lab (Y j).2 t)) ∧ (R → ldisj (lab (X i).2 s) (lab (Y j).2 t)) := by
    have hx'' := hx' i
    have hy'' := hy' j
    have l := layout i j
    cases i <;> cases j
    all_goals
      have cg := chord_geometry_test hr.2.2.2.2.2 hb hp hz hx''.1 hy''.1 _ _ hx''.2 hy''.2
      dsimp only at cg
      refine cg.trans (and_congr_right (fun _ => ?_))
      apply forall_congr'; intro s
      apply forall_congr'; intro t
      obtain ⟨lp,lq,lr⟩ := l s t
      simp only [X,Y,capElem,capR,capL,capItems,a,b,c,d,n,Bool.false_eq_true,if_false,if_true] at lp lq lr ⊢
      simp only [lp,lq,lr]
  have law := cap_tests_iff hr I J a b c d h.2 k.2 (fun hc hij => by
    have eq : al=al' := Fin.ext hc; exact ne (by rw [eq,hij]))
  have ruleIff : qadj p m e (.C al I) (.C al' J) = true ↔ CapTests (p:=p) (m:=m) I J a b c d := by
    rw [law]
    exact capcap_iff e a c I J
  rw [ex,ey,(ht hb hp _ hr.2.2.2.2.2 Fold.SR w heven).1]
  change IsFace n (realize {X false,X true} ∪ realize {Y false,Y true}) ↔ _
  rw [base,perm,ruleIff]
  refine ⟨fun H i j => ((test i j).mp (H i j)).2,?_⟩
  intro H i j
  refine (test i j).mpr ⟨?_,H i j⟩
  intro eq
  exfalso
  have size : (b-a)/2 = (d-c)/2 := by
    have q := congrArg (plen n) eq
    cases i <;> cases j <;> simpa [X,Y,capElem,capR,capL,plen] using q
  have M := layout i j false false
  have start : DNM4AAux.aligned n (X i).1 (Y j).1 false false = DNM4AAux.sideStart n (X i).1 false := by
    rw [eq]; simp [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset]
  have inc := M.1.mp (by
    change DNM4AAux.sideStart n (X i).1 false ≤ DNM4AAux.aligned n (X i).1 (Y j).1 false false ∧
      DNM4AAux.aligned n (X i).1 (Y j).1 false false + ((d-c)/2:ℕ) ≤ DNM4AAux.sideStart n (X i).1 false + ((b-a)/2:ℕ)
    rw [start,size]; exact ⟨le_rfl,le_rfl⟩)
  have rev := M.2.1.mp (by
    change DNM4AAux.aligned n (X i).1 (Y j).1 false false ≤ DNM4AAux.sideStart n (X i).1 false ∧
      DNM4AAux.sideStart n (X i).1 false + ((b-a)/2:ℕ) ≤ DNM4AAux.aligned n (X i).1 (Y j).1 false false + ((d-c)/2:ℕ)
    rw [start,size]; exact ⟨le_rfl,le_rfl⟩)
  exact (law.mp H).1 ⟨le_antisymm inc.2.2.1 rev.2.2.1,le_antisymm rev.2.2.2 inc.2.2.2⟩

private theorem align_full {n} (v y : Vec n) (π : Equiv.Perm (Fin n))
    (hv : ∀ i, v i=1 ∨ v i= -1) (hy : ∀ i, y i=1 ∨ y i= -1) :
    let u : SPerm n := (π,fun j => decide (y j ≠ v (π.symm j)))
    y = spAct u v := by
  funext j
  rcases hv (π.symm j) with h|h <;> rcases hy j with g|g <;> simp [spAct,h,g]

private theorem match_changes {n} (v u a b : Vec n)
    (hv : ∀ i, v i=1 ∨ v i= -1) (hu : ∀ i, u i=1 ∨ u i= -1)
    (ha : ∀ i, a i=1 ∨ a i= -1) (hb : ∀ i, b i=1 ∨ b i= -1)
    (par : nneg a % 2 = nneg v % 2) :
    (∃ w : SPerm n, IsEven w ∧ a=spAct w v ∧ b=spAct w u) ↔
      (changes v u).card = (changes a b).card := by
  constructor
  · rintro ⟨w,_,rfl,rfl⟩; rw [changes_act,Finset.card_map]
  · intro hc
    obtain ⟨π,hπ⟩ := matchChains (fun _ : Unit => 0) (fun _ => changes v u) (fun _ => changes a b)
      (fun _ => hc) (fun _ _ _ => Finset.Subset.rfl) (fun _ _ _ => Finset.Subset.rfl)
    let w : SPerm n := (π, fun j => decide (a j ≠ v (π.symm j)))
    have e : a=spAct w v := align_full v a π hv ha
    refine ⟨w,(DNM4BAux.parity_iff w v hv).mp (e ▸ par),e,?_⟩
    funext i
    have H := hπ (π.symm i) ()
    simp only [changes,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.apply_symm_apply] at H
    rcases hv (π.symm i) with f|f <;> rcases hu (π.symm i) with g|g <;>
      rcases ha i with h|h <;> rcases hb i with k|k <;> simp [w,spAct,f,g,h,k] at H ⊢

private theorem two_face {n} (hb : BIJ) (hn : 4≤n) {E F : PE} (he : E ∈ polyElems n)
    (hf : F ∈ polyElems n) (a b : Vec n) :
    IsFace n (realize {(E,a),(F,b)}) ↔ IsCompat n {E,F} ∧
      ∃ u : SPerm n, IsEven u ∧ a=spAct u (xtwo n E) ∧ b=spAct u (xtwo n F) := by
  rw [realize_face hb hn (by simp [he,hf])]
  simp

private theorem diam_pair {n v u c d : ℕ} (hn : 4≤n) (hb : BIJ) (hz : FZD)
    (he : PE.D v c ∈ polyElems n) (hf : PE.D u d ∈ polyElems n) (a b : Vec n)
    (ha : ∀ i, a i=1 ∨ a i= -1) (hbs : ∀ i, b i=1 ∨ b i= -1)
    (par : nneg a % 2 = nneg (xtwo n (.D v c)) % 2) :
    IsFace n (realize {(.D v c,a),(.D u d,b)}) ↔
      (v=u ∨ c=d) ∧ (changes (xtwo n (.D v c)) (xtwo n (.D u d))).card = (changes a b).card := by
  rw [two_face hb hn he hf,match_changes _ _ _ _ (DNM4BAux.diameter_full hn v c) (DNM4BAux.diameter_full hn u d) ha hbs par]
  apply and_congr_left
  intro _
  constructor
  · intro H
    by_cases eq : PE.D v c = .D u d
    · exact Or.inl (PE.D.inj eq).1
    · have ok := (hz n hn _ he _ hf eq).mp (H _ (by simp) _ (by simp) eq)
      simp only [polyCompat,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      tauto
  · intro ok A hA B hB ne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hA hB
    rcases hA with rfl|rfl <;> rcases hB with rfl|rfl
    · contradiction
    · apply (hz n hn _ he _ hf ne).mpr
      rcases ok with h|h
      · subst u
        have hcd : c≠d := fun h => ne (by rw [h])
        simp [polyCompat,hcd]
      · subst d
        have hvu : v≠u := fun h => ne (by rw [h])
        simp [polyCompat,hvu]
    · apply (hz n hn _ hf _ he ne).mpr
      rcases ok with h|h
      · subst u
        have hdc : d≠c := fun h => ne (by rw [h])
        simp [polyCompat,hdc]
      · subst d
        have huv : u≠v := fun h => ne (by rw [h])
        simp [polyCompat,huv]
    · contradiction

private theorem stable_move {p m e} {w} (hw : IsStd p m e w) (A B) :
    spAct w (stabVec p m e A B) = stabVec p m e A B := by
  apply movement hw
  intro k t ht
  dsimp only
  simp only [stabVec,read_offset]
  by_cases h : p.length ≤ k.val ∧ k.val < p.length+m.length
  · have np : ¬k.val < p.length := by omega
    have ne : ¬(p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length) := by omega
    simp [np,ne]
  · have nn : ¬(p.length ≤ k.val ∧ k.val < p.length+m.length ∧ advance ((cl p m e).get k) t=0) := by omega
    simp only [if_neg nn,one_mul]

private theorem anti_move {p m e} (hr : IsVVRowE0 p m e) {w} (hw : IsStd p m e w) (A B) :
    spAct w (antiVec p m e A B) = -antiVec p m e A B := by
  apply movement hw
  intro k t ht
  let l := (cl p m e).get k
  have hNO (h : p.length ≤ k.val ∧ k.val-p.length<m.length) : l%2=1 := by
    let i : Fin m.length := ⟨_,h.2⟩
    have eq : k=noBlock p m e i := Fin.ext (by dsimp [i,noBlock]; omega)
    change (cl p m e).get k % 2 = 1; rw [eq,no_len]; exact hr.2.1 _ (List.get_mem m i)
  have hPE (h : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length<e.length) : l%2=0 := by
    let i : Fin e.length := ⟨_,h.2⟩
    have eq : k=peBlock p m e i := Fin.ext (by dsimp [i,peBlock]; omega)
    change (cl p m e).get k % 2 = 0; rw [eq,pe_len]; exact (hr.2.2.1 _ (List.get_mem e i)).1
  simp only [Pi.neg_apply,antiVec,read_offset]
  change (if p.length ≤ k.val ∧ k.val < p.length+m.length ∧ advance l t=0 then (-1:ℤ) else 1) *
    ((if t%2=0 then 1 else -1) * _) = -((if advance l t%2=0 then 1 else -1) * _)
  change t<l at ht
  by_cases next : t+1 < l
  · have nw : advance l t = t+1 := if_pos next
    rw [nw]
    by_cases h : t%2=0
    · simp [h,show (t+1)%2 ≠ 0 by omega] <;> split_ifs <;> simp
    · simp [h,show (t+1)%2 = 0 by omega] <;> split_ifs <;> simp
  · have nw : advance l t = 0 := if_neg next
    rw [nw]
    by_cases no : p.length ≤ k.val ∧ k.val-p.length < m.length
    · have odd := hNO no
      have no' : p.length ≤ k.val ∧ k.val < p.length+m.length := by omega
      simp [no,no',show t%2=0 by omega]
    · have no' : ¬(p.length ≤ k.val ∧ k.val < p.length+m.length) := by omega
      by_cases pe : p.length+m.length ≤ k.val ∧ k.val-p.length-m.length < e.length
      · have even := hPE pe
        simp [no,no',pe,show t%2≠0 by omega]
      · simp [no,no',pe]

private theorem sp_add {n} (w : SPerm n) (v y : Vec n) : spAct w (v+y) = spAct w v + spAct w y := by
  funext i; simp [spAct,mul_add]

private theorem odd_sum_mod (l : List ℕ) (h : ∀ a ∈ l, a%2=1) : l.sum%2 = l.length%2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons,List.length_cons]; omega

private theorem even_sum_mod (l : List ℕ) (h : ∀ a ∈ l, a%2=0) : l.sum%2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons]; omega

private theorem row_even {p m e} (hr : IsVVRowE0 p m e) : L40MS.rk p m e % 2 = 0 := by
  obtain ⟨hp,hm,he,pa,ma,_⟩ := hr
  have := odd_sum_mod p hp
  have := odd_sum_mod m hm
  have := even_sum_mod e (fun a h => (he a h).1)
  unfold L40MS.rk; omega

private def diamR (n t c : ℕ) := PE.D (1+t/2) c
private def diamL (n t c : ℕ) := PE.D ((n+1-t/2)%n) c

private theorem diam_windows {n t c : ℕ} (hn : 4≤n) (even : n%2=0) (ht : t%2=0) (bound : t≤n) :
    wrep n (diamR n t c) = 1+(t/2:ℕ) ∧
    wrep n (diamL n t c) = (if t=n then 1+(n/2:ℕ) else 1-(t/2:ℕ):ℤ) ∧
    Ref n Fold.SR (diamR n t c) = diamL n t c ∧
    eps n Fold.SR (diamR n t c) = if t=n then 1 else -1 := by
  have ar : (((n+1-t/2):ℕ):ℤ) = (1-(t/2:ℕ):ℤ)+n := by omega
  have eR : wrep n (diamR n t c) = 1+(t/2:ℕ) := by
    apply rep_of_window <;> simp [diamR,ppos,plen,Int.ModEq] <;> omega
  have eL : wrep n (diamL n t c) = (if t=n then 1+(n/2:ℕ) else 1-(t/2:ℕ):ℤ) := by
    apply rep_of_window
    · simp only [diamL,ppos,Int.ModEq,Int.natCast_mod,ar,Int.emod_emod]
      split_ifs with hh
      · subst t
        have e : (1+(n/2:ℕ):ℤ) = (1-(n/2:ℕ):ℤ)+n := by omega
        rw [e]
      · simp
    · simp only [diamL,plen]; split_ifs <;> omega
    · simp only [diamL,plen]; split_ifs <;> omega
  have ref : Ref n Fold.SR (diamR n t c) = diamL n t c := by
    have nc : swapCol n Fold.SR = false := by simp [swapCol,even]
    have eq : (2-((1+t/2:ℕ):ℤ)) % (n:ℤ) = ((n+1-t/2:ℕ):ℤ) % n := by
      rw [ar,show 2-((1+t/2:ℕ):ℤ) = (1-(t/2:ℕ):ℤ) by omega]
      simp
    change PE.D (((2-((1+t/2:ℕ):ℤ)) % (n:ℤ)).toNat) (if swapCol n Fold.SR then 1-c else c) =
      PE.D ((n+1-t/2)%n) c
    rw [eq,nc]
    congr 1
  refine ⟨eR,eL,ref,?_⟩
  change (if (2-wrep n (diamR n t c)-n-wrep n (Ref n Fold.SR (diamR n t c))) % (2*(n:ℤ)) = 0
    then (1:ℤ) else -1) = _
  simp only [ref,eR,eL]
  by_cases ht' : t=n
  · subst t
    rw [if_pos rfl]
    have z : 2-(1+(n/2:ℕ):ℤ)-n-(1+(n/2:ℕ)) = -(2*(n:ℤ)) := by omega
    rw [z]
    simp
  · simp only [if_neg ht']
    have z : 2-(1+(t/2:ℕ):ℤ)-n-(1-(t/2:ℕ)) = -(n:ℤ) := by omega
    have r₁ : (-(n:ℤ))%(2*(n:ℤ)) = n := by
      calc
        _ = (-(n:ℤ)+2*n)%(2*(n:ℤ)) := by simp
        _ = _ := by rw [show -(n:ℤ)+2*n=n by ring,Int.emod_eq_of_lt (by omega) (by omega)]
    rw [z,r₁,if_neg (by omega)]

private theorem sign_distance_parity {n} (a b : Vec n) (ha : ∀ i, a i=1 ∨ a i= -1)
    (hb : ∀ i, b i=1 ∨ b i= -1) :
    (changes a b).card % 2 = (nneg a + nneg b) % 2 := by
  classical
  let A := Finset.univ.filter fun i => a i<0
  let B := Finset.univ.filter fun i => b i<0
  have eq : changes a b = (A \ B) ∪ (B \ A) := by
    ext i
    rcases ha i with h|h <;> rcases hb i with g|g <;> simp [changes,A,B,h,g]
  have h₁ : (A \ B).card + (A ∩ B).card = A.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext; simp; tauto
    · apply Finset.disjoint_left.mpr; intro i hi hj; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2
  have h₂ : (B \ A).card + (A ∩ B).card = B.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext; simp; tauto
    · apply Finset.disjoint_left.mpr; intro i hi hj; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).1
  change _ = (A.card+B.card)%2
  rw [eq,Finset.card_union_of_disjoint]
  · omega
  · apply Finset.disjoint_left.mpr; intro i hi hj; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1

private theorem frame_distance {n v u c d : ℕ} (hn : 4≤n) (hc : c<2) (hd : d<2) :
    let x := DNM4BAux.delta n v
    let y := DNM4BAux.delta n u
    (changes (xtwo n (.D v c)) (xtwo n (.D u d))).card =
      (max x y - min x y) + (if c=d then 0 else 1) := by
  classical
  let x := DNM4BAux.delta n v
  let y := DNM4BAux.delta n u
  have hx : x<n := DNM4BAux.delta_lt hn v
  have hy : y<n := DNM4BAux.delta_lt hn u
  let between := Finset.univ.filter fun r : Fin n => min x y ≤ r.val ∧ r.val < max x y
  let last : Fin n := ⟨n-1,by omega⟩
  let extra : Finset (Fin n) := if c=d then ∅ else {last}
  have eq : changes (xtwo n (.D v c)) (xtwo n (.D u d)) =
      (between ∪ extra).map (DNM4BAux.idxPerm hn).toEmbedding := by
    ext i
    obtain ⟨r,rfl⟩ := (DNM4BAux.idxPerm hn).surjective i
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,Finset.mem_union,changes,Finset.mem_filter,
      Finset.mem_univ,true_and]
    change xtwo n (.D v c) (DNM4BAux.idx hn r) ≠ xtwo n (.D u d) (DNM4BAux.idx hn r) ↔ _
    rw [DNM4BAux.diameter_coord hn,DNM4BAux.diameter_coord hn]
    have hl : r=last ↔ r.val=n-1 := Fin.ext_iff
    simp only [between,Finset.mem_filter,Finset.mem_univ,true_and,extra]
    dsimp [DNM4BAux.signAt,DNM1Aux.colorSign]
    change _ ↔ (min x y ≤ r.val ∧ r.val < max x y ∨ _)
    split_ifs <;> simp_all <;> omega
  have count : between.card = max x y - min x y := by
    have eq : between.image Fin.val = Finset.Ico (min x y) (max x y) := by
      ext i
      simp only [between,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ico]
      exact ⟨fun ⟨r,hr,he⟩ => he ▸ hr,fun hi => ⟨⟨i,by omega⟩,hi,rfl⟩⟩
    simpa only [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Ico] using congrArg Finset.card eq
  have dis : Disjoint between extra := by
    apply Finset.disjoint_left.mpr
    intro i hi hx'
    have hh := (Finset.mem_filter.mp hi).2
    by_cases hd : c=d
    · simpa [extra,hd] using hx'
    · have eq : i = last := by simpa [extra,hd] using hx'
      subst i; dsimp [last] at hh; omega
  rw [eq,Finset.card_map,Finset.card_union_of_disjoint dis,count]
  by_cases h : c=d <;> simp [extra,h,x,y]

private theorem diam_metric {n v u c d : ℕ} (hn : 4≤n) (hb : BIJ) (hz : FZD)
    (he : PE.D v c ∈ polyElems n) (hf : PE.D u d ∈ polyElems n) (a b : Vec n)
    (ha : ∀ i, a i=1 ∨ a i= -1) (hbs : ∀ i, b i=1 ∨ b i= -1)
    (pa : nneg a % 2 = nneg (xtwo n (.D v c)) % 2)
    (pb : nneg b % 2 = nneg (xtwo n (.D u d)) % 2) :
    let x := DNM4BAux.delta n v
    let y := DNM4BAux.delta n u
    IsFace n (realize {(.D v c,a),(.D u d,b)}) ↔
      if v=u then (changes a b).card ≤ 1 else (changes a b).card = max x y - min x y := by
  rw [diam_pair hn hb hz he hf a b ha hbs pa]
  have p₁ := sign_distance_parity a b ha hbs
  have p₂ := sign_distance_parity _ _ (DNM4BAux.diameter_full hn v c) (DNM4BAux.diameter_full hn u d)
  have dist := frame_distance (v:=v) (u:=u) hn (DNM1Aux.d_mem.mp he).2 (DNM1Aux.d_mem.mp hf).2
  dsimp only at dist ⊢
  rw [dist] at p₂ ⊢
  by_cases vv : v=u
  · subst u; by_cases cc : c=d <;> simp [cc] at * <;> omega
  · by_cases cc : c=d <;> simp [cc,vv] at * <;> omega

private theorem diam_box {n v c u L : ℕ} (hn : 4≤n) (hf : PE.P u L ∈ polyElems n)
    (s t : Bool) :
    let E := PE.D v c
    let F := PE.P u L
    let x := DNM4AAux.sideStart n E s
    let z := DNM4AAux.aligned n E F s t
    (far n F t ⊆ far n E s ↔ x≤z ∧ z+L≤x+n) ∧
      (Disjoint (far n F t) (far n E s) → z+L≤x ∨ x+n≤z) := by
  let E := PE.D v c
  let F := PE.P u L
  have sh := DNM4AAux.short_of hf rfl
  have eq : far n F t = DNM4AAux.arc n (DNM4AAux.aligned n E F s t) L :=
    DNM4AAux.far_align n F s t _ _
  change (far n F t ⊆ far n E s ↔ DNM4AAux.sideStart n E s ≤ DNM4AAux.aligned n E F s t ∧
      DNM4AAux.aligned n E F s t+L ≤ DNM4AAux.sideStart n E s+n) ∧
    (Disjoint (far n F t) (far n E s) → DNM4AAux.aligned n E F s t+L ≤ DNM4AAux.sideStart n E s ∨
      DNM4AAux.sideStart n E s+n ≤ DNM4AAux.aligned n E F s t)
  constructor
  · refine ⟨fun h => DNM4BAux.d_includes hn sh s t h,?_⟩
    rintro ⟨hl,hr⟩ j hj
    change j ∈ DNM4AAux.arc n (DNM4AAux.sideStart n E s) n
    rw [eq] at hj
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hj
    rw [← he]
    have h := Finset.mem_range.mp hk
    exact DNM4AAux.mem_arc (by omega) (by omega)
  · intro h
    rw [eq] at h
    change Disjoint (DNM4AAux.arc n (DNM4AAux.aligned n E F s t) L)
      (DNM4AAux.arc n (DNM4AAux.sideStart n E s) n) at h
    by_contra! no
    let z := max (DNM4AAux.aligned n E F s t) (DNM4AAux.sideStart n E s)
    have hL := (DNM1Aux.p_mem.mp hf).2
    exact Finset.disjoint_left.mp h (DNM4AAux.mem_arc (z:=z) (by dsimp [z]; omega) (by dsimp [z]; omega))
      (DNM4AAux.mem_arc (z:=z) (by dsimp [z]; omega) (by dsimp [z]; omega))

private theorem diam_chord_compat {n v c u L : ℕ} (hn : 4≤n) (hz : FZD)
    (he : PE.D v c ∈ polyElems n) (hf : PE.P u L ∈ polyElems n)
    (side : ∀ t, ∃ s, far n (.P u L) t ⊆ far n (.D v c) s) :
    IsCompat n {.D v c,.P u L} := by
  let E := PE.D v c
  let F := PE.P u L
  have lam (s t : Bool) : far n F t ⊆ far n E s ∨ Disjoint (far n F t) (far n E s) := by
    obtain ⟨r,hr⟩ := side t
    by_cases h : r=s
    · exact Or.inl (h ▸ hr)
    · right; apply Finset.disjoint_left.mpr
      intro j hj ht
      have neg : r = !s := by cases r <;> cases s <;> simp_all
      rw [neg] at hr
      exact (DNM4BAux.side_partition hn ⟨j,DNM4BAux.far_edge hn s _ ht⟩ v c s).mp (hr hj) ht
  have raw (g k : ℤ × ℤ) (hg : g ∈ chords n E) (hk : k ∈ chords n F) :
      cross n g k = false ∧ cross n k g = false := by
    have h : g=((v:ℤ),(v:ℤ)+n) := by simpa [E,chords] using hg
    subst g
    have kh : k.2=k.1+L ∧ k.1 ≡ (u:ℤ) [ZMOD (n:ℤ)] := by
      simp [F,chords] at hk
      rcases hk with rfl|rfl <;> simp [Int.ModEq]
    obtain ⟨s,ms⟩ := raw_match E v (Int.ModEq.refl _)
    obtain ⟨t,mt⟩ := raw_match F k.1 kh.2
    have mt' := mt.trans (alignment_mod n E F s t).symm
    have v₁ := DNM4AAux.cross_congr (L:=n) (M:=L) ms mt'
    have v₂ := DNM4AAux.cross_congr (L:=L) (M:=n) mt' ms
    rw [← kh.1] at v₁ v₂
    rw [v₁,v₂]
    have hL := (DNM1Aux.p_mem.mp hf).2
    have place := DNM4AAux.placement hn E F s t
    change -(2*(n:ℤ)) ≤ (2*DNM4AAux.aligned n E F s t+L)-(2*DNM4AAux.sideStart n E s+n) ∧
      (2*DNM4AAux.aligned n E F s t+L)-(2*DNM4AAux.sideStart n E s+n) ≤ 2*n at place
    have lo := (diam_box hn hf (v:=v) (c:=c) s t)
    have law := (lam s t).imp lo.1.mp lo.2
    exact ⟨(cross_aligned (L:=n) (M:=L) hn (by omega) (by omega) (by omega) place).mpr (by tauto),
      (cross_aligned (L:=L) (M:=n) (a:=DNM4AAux.aligned n E F s t) (b:=DNM4AAux.sideStart n E s)
        hn (by omega) (by omega) (by omega) (by omega)).mpr (by tauto)⟩
  intro A hA B hB ne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hA hB
  rcases hA with rfl|rfl <;> rcases hB with rfl|rfl
  · contradiction
  · apply (hz n hn _ he _ hf ne).mpr
    simp only [polyCompat,List.all_eq_true,Bool.not_eq_true']
    exact fun g hg k hk => (raw g k hg hk).1
  · apply (hz n hn _ hf _ he ne).mpr
    simp only [polyCompat,List.all_eq_true,Bool.not_eq_true']
    exact fun k hk g hg => (raw g k hg hk).2
  · contradiction

private theorem diam_chord_test {n v c u L : ℕ} (hn : 4≤n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (he : PE.D v c ∈ polyElems n) (hf : PE.P u L ∈ polyElems n)
    (a b : Vec n) (sa : IsFace n (cfg n {.D v c} (fun _ => a)))
    (sb : IsFace n (cfg n {.P u L} (fun _ => b))) :
    IsFace n (realize {(.D v c,a),(.P u L,b)}) ↔
      ∀ t, ∃ s, far n (.P u L) t ⊆ far n (.D v c) s ∧ lsub (lab b t) (labD a s) := by
  classical
  let E := PE.D v c
  let F := PE.P u L
  let f : Finset PE := {E,F}
  let y := fun J => if J=E then a else b
  have yE : y E = a := by simp [y]
  have yF : y F = b := by simp [y,E,F]
  have sub : f ⊆ polyElems n := pair_subset he hf
  rw [two_face hb hn he hf]
  constructor
  · rintro ⟨hc,w,hw,ea,eb⟩ t
    have ok := (hz n hn E he F hf (by simp [E,F])).mp (hc E (by simp [E]) F (by simp [F]) (by simp [E,F]))
    obtain ⟨s,hs⟩ := DNM4BAux.chord_side hn hf ok t
    have trans : PairTrans f y := by
      have act (A) (h : A ∈ f) : y A = spAct w (xtwo n A) := by
        simp only [f,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl
        · exact yE.trans ea
        · exact yF.trans eb
      exact fun A h B k => ⟨w,hw,act A h,act B k⟩
    refine ⟨s,hs,fun i hi => ?_⟩
    simpa [yE,yF,E,F] using (chord_in_diam hn sub trans (E:=F) (v:=v) (c:=c)
      (by simp [f]) (by simp [f,E]) rfl hs i (yF ▸ hi)).symm
  · intro H
    refine ⟨diam_chord_compat hn hz he hf (fun t => (H t).imp fun s hs => hs.1),?_⟩
    have one (J : PE) : IsCompat n {J} := by intro A h B k ne; simp_all
    obtain ⟨w,hw,act⟩ := (DNM4AAux.faceOrb hb hn (Finset.singleton_subset_iff.mpr he) (one E) _).mp sa
    have ea : a = spAct w (xtwo n E) := act E (by simp [E])
    have full := DNM4BAux.diameter_full hn v c
    have afull (i : Fin n) : a i=1 ∨ a i= -1 := by
      rw [ea]; rcases full (w.1.symm i) with g|g <;> cases h : w.2 i <;> simp [spAct,E,h,g]
    have par : nneg a % 2 = nneg (xtwo n E) % 2 := ea ▸ (DNM4BAux.parity_iff w _ full).mpr hw
    have h₁ := ((unitProof_VECC hb hp hz n hn {F} (Finset.singleton_subset_iff.mpr hf)
      (by simp [F,isChord]) (one F) _).mp sb).1 F (by simp)
    have hx := DNM4AAux.frame_shape hn (DNM4AAux.short_of hf rfl) rfl
    let supp (z : Vec n) := Finset.univ.filter fun i => z i≠0
    have num : (supp (xtwo n F)).card = (supp b).card := hx.2.trans h₁.2.symm
    obtain ⟨π,hπ⟩ := matchChains (fun _ : Unit => 0) (fun _ => supp (xtwo n F)) (fun _ => supp b)
      (fun _ => num) (fun _ _ _ => Finset.Subset.rfl) (fun _ _ _ => Finset.Subset.rfl)
    let z : SPerm n := (π,fun i => decide (a i ≠ xtwo n E (π.symm i)))
    have ez : a = spAct z (xtwo n E) := align_full _ _ π full afull
    refine ⟨z,(DNM4BAux.parity_iff z _ full).mp (ez ▸ par),ez,?_⟩
    obtain ⟨s,hs,hl⟩ := H false
    funext i
    have mem := hπ (π.symm i) ()
    simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.apply_symm_apply] at mem
    have hF := (hx.1 (π.symm i))
    have hB := h₁.1 i
    have hA := afull i
    have hD := full (π.symm i)
    have can := DNM4BAux.frame_sub_diam hn (DNM4AAux.short_of hf rfl) rfl s false hs (π.symm i)
    have desired := hl i
    change b i = (if decide (a i ≠ xtwo n E (π.symm i)) then -1 else 1) * xtwo n F (π.symm i)
    change _ ∨ _ ∨ _ at hB
    dsimp only [E,F] at *
    cases s <;> rcases hF with g|g|g <;> rcases hB with b'|b'|b' <;>
      rcases hA with a'|a' <;> rcases hD with d'|d' <;> simp_all [lab,labD]

private def diamElem (n t c : ℕ) (left : Bool) := if left then diamL n t c else diamR n t c

private def diamVec {n : ℕ} (t : ℕ) (P Q : Vec n) (left : Bool) : Vec n :=
  if left then (if t=n then P-Q else Q-P) else P+Q

private theorem kind_D {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS)
    {w} (hw : IsStd p m e w) (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A B C D} (hx : VVx.N (.D A B C D) ∈ qverts p m e) :
    let n := L40MS.rk p m e
    let t := L40MS.tau p e A B
    let P := stabVec p m e A B
    let Q := antiVec p m e C D
    ∃ c : ℕ, c<2 ∧
      let V := fun i => (diamElem n t c i,diamVec t P Q i)
      atomQ p m e w (.N (.D A B C D)) = realize {V false,V true} ∧
        IsFace n (realize {V false,V true}) ∧
        ∀ i, (V i).1 ∈ polyElems n ∧ IsFace n (cfg n {(V i).1} (fun _ => (V i).2)) := by
  classical
  let n := L40MS.rk p m e
  let t := L40MS.tau p e A B
  let P := stabVec p m e A B
  let Q := antiVec p m e C D
  have hn : 4≤n := hr.2.2.2.2.2
  have hv := (Finset.mem_filter.mp hx).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv
  have ht : t%2=0 ∧ t≤n := hv.2
  let c := if nneg (P+Q)%2 = nneg (xtwo n (diamR n t 0))%2 then 0 else 1
  have hpos : (1+t/2)%n = 1+t/2 := Nat.mod_eq_of_lt (by omega)
  have G : gen p m e (capFlip (.N (.D A B C D))) = (diamR n t c,P+Q) := by
    change (PE.D ((1+t/2)%n) (if nneg (P+Q)%2=nneg (xtwo n (.D ((1+t/2)%n) 0))%2 then 0 else 1),P+Q) = _
    rw [hpos] <;> rfl
  obtain ⟨_,_,re,ep⟩ := diam_windows (c:=c) hn (row_even hr) ht.1 ht.2
  have act : spAct w (P+Q) = P-Q := by
    dsimp only [P,Q]
    rw [sp_add,stable_move hw,anti_move hr hw,sub_eq_add_neg]
  let V := fun i => (diamElem n t c i,diamVec t P Q i)
  have orbit : atomQ p m e w (.N (.D A B C D)) = realize {V false,V true} := by
    rw [atom_realize hn hb hp w hx,G]
    congr 1
    dsimp only [n] at re ep ⊢
    simp only [polyPair,re,ep,act,V,diamElem,diamVec,Bool.false_eq_true,if_false,if_true]
    try dsimp only [n]
    by_cases h : t=L40MS.rk p m e <;> simp [h,neg_sub]
  have localf : IsFace n (realize {V false,V true}) :=
    orbit ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp (hm _ hx)).1).2
  have cc : c<2 := by dsimp [c]; split <;> decide
  refine ⟨c,cc,orbit,localf,?_⟩
  intro i
  constructor
  · cases i <;> apply DNM1Aux.d_mem.mpr
    · exact ⟨by omega,cc⟩
    · exact ⟨Nat.mod_lt _ (by omega),cc⟩
  · apply face_down localf
    cases i <;> simp [cfg,realize,V,n,t,P,Q]

private theorem diam_parts_apart {p m e A B C D} (h : VVx.N (.D A B C D) ∈ qverts p m e) :
    apart (stabVec p m e A B) (antiVec p m e C D) := by
  have hv := (Finset.mem_filter.mp h).2
  simp only [isVx,Bool.and_eq_true,decide_eq_true_eq] at hv
  intro j
  unfold stabVec antiVec
  cases hj : cpos (cl p m e) j.val with
  | none => simp
  | some z =>
    rcases z with ⟨k,t⟩
    dsimp only
    by_cases hp : p.length+m.length ≤ k ∧ k-p.length-m.length < e.length
    · let i : Fin e.length := ⟨_,hp.2⟩
      have hh := hv.1.2 i
      have no : ¬(p.length ≤ k ∧ k-p.length < m.length) := by omega
      simp only [dif_neg (show ¬k<p.length by omega),dif_pos hp,dif_neg no]
      change sgnO (B i) = 0 ∨ _ * sgnO (D i) = 0
      cases b : B i <;> cases d : D i <;> simp_all [sgnO]
    · split_ifs <;> simp_all <;> omega

def orient {n} (s : Bool) (z : Vec n) : Vec n := if s then -z else z

private theorem orient_lab {n} (z : Vec n) (s : Bool) : lab ((2:ℤ) • z) s = orient s z := by
  funext i; rw [lab_double]; cases s <;> simp [orient]

private theorem orient_diam {n} (z : Vec n) (s : Bool) : labD z s = orient s z := by
  funext i; cases s <;> simp [orient,labD]

private theorem in_common_part {n} (P Q a : Vec n) (h : apart P Q) :
    (lsub a (P+Q) ∧ lsub a (P-Q)) ↔ lsub a P := by
  constructor
  · intro ⟨l,r⟩ i hi
    have x := l i hi
    have y := r i hi
    simp only [Pi.add_apply,Pi.sub_apply] at x y
    omega
  · intro H
    have eq (i) (hi : a i ≠ 0) : P i = a i ∧ Q i = 0 :=
      ⟨H i hi,(h i).resolve_left (H i hi ▸ hi)⟩
    exact ⟨fun i hi => by simp [(eq i hi).1,(eq i hi).2],fun i hi => by simp [(eq i hi).1,(eq i hi).2]⟩

private inductive Piece where
  | F (L : ℕ)
  | T (L : ℕ)
  | cap (a b : ℕ) (left : Bool)

def Piece.elem (n : ℕ) : Piece → PE
  | .F L => cutF n L
  | .T L => cutT n L
  | .cap a b j => capElem n a b j

def Piece.valid (n : ℕ) : Piece → Prop
  | .F L => 2≤L ∧ L+1≤n ∧ L%2=0
  | .T L => 2≤L ∧ L+1≤n ∧ (n-L)%2=0
  | .cap a b _ => a%2=0 ∧ b%2=0 ∧ a+4≤b ∧ b≤n

private def Piece.onSide (n tau : ℕ) (dleft side : Bool) : Piece → Prop
  | .F L => L≤tau ∧ side=dleft
  | .T L => tau≤n-L ∧ side=false
  | .cap a b cleft =>
    if dleft=cleft then (b≤tau ∧ side=true) ∨ (tau≤a ∧ side=false) else side=false

private theorem diam_piece_layout {n tau c : ℕ} (hn : 4≤n) (even : n%2=0) (ht : tau%2=0)
    (htn : tau≤n) (G : Piece) (good : G.valid n) (hE : G.elem n ∈ polyElems n)
    (dleft s t : Bool) :
    far n (G.elem n) t ⊆ far n (diamElem n tau c dleft) s ↔
      G.onSide n tau dleft ((s != t) != (dleft && decide (tau=n))) := by
  have box : far n (G.elem n) t ⊆ far n (diamElem n tau c dleft) s ↔
      DNM4AAux.sideStart n (diamElem n tau c dleft) s ≤
        DNM4AAux.aligned n (diamElem n tau c dleft) (G.elem n) s t ∧
      DNM4AAux.aligned n (diamElem n tau c dleft) (G.elem n) s t + plen n (G.elem n) ≤
        DNM4AAux.sideStart n (diamElem n tau c dleft) s + n := by
    cases dleft <;> cases G with
    | F L => exact (diam_box hn hE s t).1
    | T L => exact (diam_box hn hE s t).1
    | cap a b j => cases j <;> exact (diam_box hn hE s t).1
  rw [box]
  have W := diam_windows (c:=c) hn even ht htn
  cases G with
  | F L =>
    obtain ⟨lo,hi,par⟩ := good
    obtain ⟨E,_⟩ := cutF_window hn lo hi par
    cases dleft <;> cases s <;> cases t <;>

      simp [Piece.elem,Piece.onSide,diamElem,DNM4AAux.aligned,DNM4AAux.sideStart,
        DNM4AAux.off,DNM4AAux.offset,DNM4AAux.center,E,W.1,W.2.1] <;>
      (try simp only [cutF,diamL,diamR,plen]) <;> (try split_ifs) <;> (try simp_all) <;> omega
  | T L =>
    obtain ⟨lo,hi,par⟩ := good
    obtain ⟨E,_⟩ := cutT_window hn lo hi par
    cases dleft <;> cases s <;> cases t <;>

      simp [Piece.elem,Piece.onSide,diamElem,DNM4AAux.aligned,DNM4AAux.sideStart,
        DNM4AAux.off,DNM4AAux.offset,DNM4AAux.center,E,W.1,W.2.1] <;>
      (try simp only [cutT,diamL,diamR,plen]) <;> (try split_ifs) <;> (try simp_all) <;> omega
  | cap a b j =>
    obtain ⟨pa,pb,ab,bn⟩ := good
    obtain ⟨R,K,_,_⟩ := cap_windows pa pb ab bn
    cases j <;> cases dleft <;> cases s <;> cases t <;>

      simp [Piece.elem,Piece.onSide,diamElem,capElem,DNM4AAux.aligned,DNM4AAux.sideStart,
        DNM4AAux.off,DNM4AAux.offset,DNM4AAux.center,R,K,W.1,W.2.1] <;>
      (try simp only [capR,capL,diamL,diamR,plen]) <;> (try split_ifs) <;> (try simp_all) <;> omega

private def normDiam {n} (P Q : Vec n) (left : Bool) := if left then Q-P else P+Q

private theorem diam_orient {n} (tau : ℕ) (P Q : Vec n) (i s t : Bool) :
    orient t (orient s (diamVec tau P Q i)) =
      orient ((s != t) != (i && decide (tau=n))) (normDiam P Q i) := by
  cases i <;> cases s <;> cases t <;> by_cases eq : tau=n <;>
    simp [orient,diamVec,normDiam,eq,neg_sub]

private theorem piece_single_diam {n tau c} (hn : 4≤n) (even : n%2=0) (ht : tau%2=0)
    (htn : tau≤n) (G : Piece) (good : G.valid n) (hz : FZD) (hb : BIJ) (hp : POLYS)
    (i : Bool) (P Q Y : Vec n)
    (he : diamElem n tau c i ∈ polyElems n) (hf : G.elem n ∈ polyElems n)
    (se : IsFace n (cfg n {diamElem n tau c i} (fun _ => diamVec tau P Q i)))
    (sf : IsFace n (cfg n {G.elem n} (fun _ => (2:ℤ) • Y))) :
    IsFace n (realize {(diamElem n tau c i,diamVec tau P Q i),(G.elem n,(2:ℤ) • Y)}) ↔
      ∃ s, G.onSide n tau i s ∧ lsub Y (orient s (normDiam P Q i)) := by
  have test : IsFace n (realize {(diamElem n tau c i,diamVec tau P Q i),(G.elem n,(2:ℤ) • Y)}) ↔
      ∀ t, ∃ s, far n (G.elem n) t ⊆ far n (diamElem n tau c i) s ∧
        lsub (lab ((2:ℤ) • Y) t) (labD (diamVec tau P Q i) s) := by
    cases i <;> cases G with
    | F L => exact diam_chord_test hn hb hp hz he hf _ _ se sf
    | T L => exact diam_chord_test hn hb hp hz he hf _ _ se sf
    | cap a b j => cases j <;> exact diam_chord_test hn hb hp hz he hf _ _ se sf
  have sub (t s : Bool) :
      lsub (lab ((2:ℤ) • Y) t) (labD (diamVec tau P Q i) s) ↔
        lsub Y (orient ((s != t) != (i && decide (tau=n))) (normDiam P Q i)) := by
    rw [orient_lab,orient_diam,← diam_orient]
    cases t <;> simp [orient,lsub,neg_eq_iff_eq_neg]
  rw [test]
  constructor
  · intro H
    obtain ⟨s,hs,hh⟩ := H false
    exact ⟨_,(diam_piece_layout hn even ht htn G good hf i s false).mp hs,(sub false s).mp hh⟩
  · rintro ⟨r,hr,hl⟩ t
    let s := (r != (i && decide (tau=n))) != t
    have eq : ((s != t) != (i && decide (tau=n))) = r := by
      cases r <;> cases t <;> cases i <;> by_cases h : tau=n <;> simp [s,h]
    exact ⟨s,(diam_piece_layout hn even ht htn G good hf i s t).mpr (eq ▸ hr),
      (sub t s).mpr (eq ▸ hl)⟩

private def Piece.labelRule {n} (tau : ℕ) (Y P Q : Vec n) : Piece → Prop
  | .F L => L≤tau ∧ lsub Y P
  | .T L => tau≤n-L ∧ lsub Y Q
  | .cap a b left =>
    (b≤tau ∧ lsub (if left then Y else -Y) P) ∨ (tau≤a ∧ lsub Y Q)

private theorem dual_diam_labels {n tau} (G : Piece) (Y P Q : Vec n) (sep : apart P Q) :
    (∀ i : Bool, ∃ s : Bool, G.onSide n tau i s ∧ lsub Y (orient s (normDiam P Q i))) ↔
      G.labelRule tau Y P Q := by
  have sep' : apart Q P := fun i => (sep i).symm
  have L := in_common_part P Q Y sep
  have L' := in_common_part P Q (-Y) sep
  have R : (lsub Y (P+Q) ∧ lsub Y (Q-P)) ↔ lsub Y Q := by simpa only [add_comm Q P] using in_common_part Q P Y sep'
  have flip (a b : Vec n) : lsub Y (-a) ∧ lsub Y (-b) ↔ lsub (-Y) a ∧ lsub (-Y) b := by
    have f (x : Vec n) : lsub Y (-x) ↔ lsub (-Y) x := by
      simp only [lsub,Pi.neg_apply,neg_ne_zero,neg_eq_iff_eq_neg]
    rw [f,f]
  have R' : (lsub Y (-(P+Q)) ∧ lsub Y (Q-P)) ↔ lsub (-Y) P := by
    rw [← neg_sub P Q,flip]; exact L'
  cases G with
  | F L₀ =>
    simp [Piece.onSide,Piece.labelRule,Bool.forall_bool,normDiam,orient]
    tauto
  | T L₀ =>
    simp [Piece.onSide,Piece.labelRule,Bool.forall_bool,normDiam,orient]
    tauto
  | cap a b left =>
    simp at R'
    cases left <;> simp [Piece.onSide,Piece.labelRule,Bool.forall_bool,Bool.exists_bool,normDiam,orient,neg_sub] <;> tauto

private theorem union_pairs {n} (hn : 4 ≤ n) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (A B : Bool → PE × Vec n) (ap : ∀ i, (A i).1 ∈ polyElems n) (bp : ∀ j, (B j).1 ∈ polyElems n)
    (af : IsFace n (realize {A false,A true})) (bf : IsFace n (realize {B false,B true})) :
    IsFace n (realize {A false,A true} ∪ realize {B false,B true}) ↔
      ∀ i j : Bool, IsFace n (realize {A i,B j}) := by
  rw [union_test hn hb hp hz _ _ (by simp [ap]) (by simp [bp]) af bf]
  simp [Bool.forall_bool,and_assoc,and_left_comm,and_comm]

private theorem diam_piece_family {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w} (hw : IsStd p m e w) (even : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A B C D} (hx : VVx.N (.D A B C D) ∈ qverts p m e)
    (G : Bool → Piece) (Y : Bool → Vec (L40MS.rk p m e)) :
    let n := L40MS.rk p m e
    let Z := fun j => ((G j).elem n,(2:ℤ) • Y j)
    (∀ j, (G j).valid n ∧ (Z j).1 ∈ polyElems n ∧ IsFace n (cfg n {(Z j).1} (fun _ => (Z j).2))) →
    IsFace n (realize {Z false,Z true}) →
    ((atomQ p m e w (.N (.D A B C D)) ∪ realize {Z false,Z true} ∈ cpfC n) ↔
      ∀ j, (G j).labelRule (L40MS.tau p e A B) (Y j) (stabVec p m e A B) (antiVec p m e C D)) := by
  dsimp only
  intro good face
  have hv := (Finset.mem_filter.mp hx).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨c,cc,eq,df,dig⟩ := kind_D hr hb hp hw hm hx
  let X := fun i => (diamElem (L40MS.rk p m e) (L40MS.tau p e A B) c i,
    diamVec (L40MS.tau p e A B) (stabVec p m e A B) (antiVec p m e C D) i)
  let Z := fun j => ((G j).elem (L40MS.rk p m e),(2:ℤ) • Y j)
  rw [eq,(ht hb hp _ hr.2.2.2.2.2 Fold.SR w even).1]
  change IsFace _ (realize {X false,X true} ∪ realize {Z false,Z true}) ↔ _
  rw [union_pairs hr.2.2.2.2.2 hb hp hz X Z (fun i => (dig i).1) (fun j => (good j).2.1) df face]
  have eq' (i j : Bool) := piece_single_diam hr.2.2.2.2.2 (row_even hr) hv.2.1 hv.2.2 (G j)
    (good j).1 hz hb hp i _ _ (Y j) (dig i).1 (good j).2.1 (dig i).2 (good j).2.2
  constructor
  · intro H j
    exact (dual_diam_labels _ _ _ _ (diam_parts_apart hx)).mp fun i => (eq' i j).mp (H i j)
  · intro H i j
    exact (eq' i j).mpr (((dual_diam_labels _ _ _ _ (diam_parts_apart hx)).mpr (H j)) i)

private theorem rule_DF {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w} (hw : IsStd p m e w) (even : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A B C D U V} (hx : VVx.N (.D A B C D) ∈ qverts p m e) (hy : VVx.N (.F U V) ∈ qverts p m e) :
    atomQ p m e w (.N (.D A B C D)) ∪ atomQ p m e w (.N (.F U V)) ∈ cpfC _ ↔
      qadj p m e (.N (.D A B C D)) (.N (.F U V)) = true := by
  let n := L40MS.rk p m e
  let L := L40MS.levF p e U V
  let Y := stabVec p m e U V
  let G := Piece.F L
  have hv := (Finset.mem_filter.mp hy).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨he,_,ey,fy⟩ := kind_F hr hb hp ht even hm _ _ hy
  have valid : G.valid n := ⟨hv.1.2,hv.2,hv.1.1.1⟩
  have hh := diam_piece_family hr hb hp hz ht hw even hm hx (fun _ => G) (fun _ => Y)
    (fun _ => ⟨valid,he,fy⟩) (by simpa [realize,cfg,G,Piece.elem] using fy)
  rw [ey]
  simpa [qadj,rule,realize,Piece.labelRule,G,Piece.elem,stable_incl hr,n,L,Y,and_assoc] using hh

private theorem rule_DT {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w} (hw : IsStd p m e w) (even : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A B C D U V} (hx : VVx.N (.D A B C D) ∈ qverts p m e) (hy : VVx.N (.T U V) ∈ qverts p m e) :
    atomQ p m e w (.N (.D A B C D)) ∪ atomQ p m e w (.N (.T U V)) ∈ cpfC _ ↔
      qadj p m e (.N (.D A B C D)) (.N (.T U V)) = true := by
  let n := L40MS.rk p m e
  let L := L40MS.levT m e U V
  let Y := antiVec p m e U V
  let G := Piece.T L
  have hv := (Finset.mem_filter.mp hy).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨he,_,ey,fy⟩ := kind_T hr hb hp ht even hm _ _ hy
  have valid : G.valid n := ⟨hv.1.2,hv.2,hv.1.1.1⟩
  have hh := diam_piece_family hr hb hp hz ht hw even hm hx (fun _ => G) (fun _ => Y)
    (fun _ => ⟨valid,he,fy⟩) (by simpa [realize,cfg,G,Piece.elem] using fy)
  rw [ey]
  simpa [qadj,rule,realize,Piece.labelRule,G,Piece.elem,anti_incl hr,n,L,Y,and_assoc] using hh

private theorem rule_Dcap {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w} (hw : IsStd p m e w) (even : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A B C D al I} (hx : VVx.N (.D A B C D) ∈ qverts p m e) (hy : VVx.C al I ∈ qverts p m e) :
    atomQ p m e w (.N (.D A B C D)) ∪ atomQ p m e w (.C al I) ∈ cpfC _ ↔
      qadj p m e (.N (.D A B C D)) (.C al I) = true := by
  let n := L40MS.rk p m e
  let b := beta e al.val I
  let G := fun j : Bool => Piece.cap al.val b j
  let Y := fun j : Bool => itemVec p m e (capItems j I)
  obtain ⟨hR,hS,eq,face,fr,fs⟩ := cap_data hr hb hp hw hm hy
  have hv := (Finset.mem_filter.mp hy).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv
  have valid (j : Bool) : (G j).valid n := ⟨hv.1.1.1,hv.1.2.1,hv.2,hv.1.2.2⟩
  have H := diam_piece_family hr hb hp hz ht hw even hm hx G Y (by
    intro j; refine ⟨valid j,?_⟩
    cases j
    · exact ⟨hR,fr⟩
    · exact ⟨hS,fs⟩) face
  rw [eq]
  refine H.trans ?_
  simp [qadj,capN,Piece.labelRule,G,Y,capItems,Bool.forall_bool,item_half hr,item_orient hr,item_orient_flip hr,half_flip,b]

private abbrev distV {n} (a b : Vec n) := (changes a b).card

private theorem dist_sym {n} (a b : Vec n) : distV a b = distV b a := by
  simp only [distV,changes,ne_comm]

private theorem dist_neg {n} (a b : Vec n) : distV (-a) (-b) = distV a b := by simp [distV,changes]

private theorem dist_compl {n} (a b : Vec n) (ha : ∀ i, a i=1 ∨ a i= -1)
    (hb : ∀ i, b i=1 ∨ b i= -1) : distV (-a) b + distV a b = n := by
  classical
  have eq : changes (-a) b = Finset.univ \ changes a b := by
    ext i
    rcases ha i with h|h <;> rcases hb i with k|k <;> simp [changes,h,k]
  dsimp only [distV]
  rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have h := Finset.card_le_card (Finset.subset_univ (changes a b))
  simp only [Finset.card_univ,Fintype.card_fin] at *
  omega

private theorem dist_sum {n} (a b : Vec n) :
    distV a b = ∑ i : Fin n, (if a i=b i then 0 else 1 : ℕ) := by
  classical
  simp [distV,changes,Finset.card_filter,ite_not]

private theorem path_eq {n} (x y z t : Vec n) :
    distV x y + distV y z + distV z t = distV x t ↔
    ∀ i, (if x i=y i then 0 else 1 : ℕ) + (if y i=z i then 0 else 1) + (if z i=t i then 0 else 1) =
      (if x i=t i then 0 else 1) := by
  classical
  let A := fun i : Fin n => (if x i=y i then 0 else 1 : ℕ) + (if y i=z i then 0 else 1) +
    (if z i=t i then 0 else 1)
  let B := fun i : Fin n => (if x i=t i then 0 else 1 : ℕ)
  have leAB (i : Fin n) : B i ≤ A i := by dsimp [A,B]; split_ifs <;> simp_all
  simp only [dist_sum,← Finset.sum_add_distrib]
  change (∑ i, A i) = ∑ i, B i ↔ ∀ i, A i=B i
  constructor
  · intro hh i
    have e : ∑ j : Fin n, (A j-B j) = 0 := by
      have H : ∑ j : Fin n, ((A j-B j)+B j) = ∑ j, A j := Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (leAB j)
      rw [Finset.sum_add_distrib,hh] at H
      omega
    have h := Finset.sum_eq_zero_iff.mp e i (Finset.mem_univ _)
    have := leAB i
    omega
  · exact fun h => Finset.sum_congr rfl (fun i _ => h i)

private theorem dist_triangle {n} (x y z : Vec n) : distV x z ≤ distV x y + distV y z := by
  simp only [dist_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> simp_all

private theorem norm_flip {p m e} (hr : IsVVRowE0 p m e) {w} (hw : IsStd p m e w) (A B C D) :
    normDiam (stabVec p m e A B) (antiVec p m e C D) true =
      -spAct w (normDiam (stabVec p m e A B) (antiVec p m e C D) false) := by
  simp [normDiam,sp_add,stable_move hw,anti_move hr hw,sub_eq_add_neg,add_comm]

private theorem norm_full {n} {tau} (P Q : Vec n) (c i) (hn : 4≤n) (hb : BIJ)
    (he : diamElem n tau c i ∈ polyElems n)
    (hs : IsFace n (cfg n {diamElem n tau c i} (fun _ => diamVec tau P Q i))) :
    (∀ k, diamVec tau P Q i k = 1 ∨ diamVec tau P Q i k = -1) ∧
    nneg (diamVec tau P Q i)%2 = nneg (xtwo n (diamElem n tau c i))%2 := by
  let E := diamElem n tau c i
  have full : ∀ k, xtwo n E k = 1 ∨ xtwo n E k = -1 := by
    cases i <;> exact DNM4BAux.diameter_full hn _ c
  obtain ⟨u,even,act⟩ := (DNM4AAux.faceOrb hb hn (Finset.singleton_subset_iff.mpr he)
    (by intro A hA B hB ne; simp_all) _).mp hs
  have eq := act E (by simp [E])
  change diamVec tau P Q i = spAct u (xtwo n E) at eq
  rw [eq]
  refine ⟨?_,(DNM4BAux.parity_iff u _ full).mpr even⟩
  intro k
  rcases full (u.1.symm k) with H|H <;> cases s : u.2 k <;> simp [spAct,s,H]

private theorem normal_parts {n} (P Q : Vec n) (h : apart P Q)
    (H : ∀ i, (P+Q) i=1 ∨ (P+Q) i= -1) (i : Fin n) :
    (P i=1 ∧ Q i=0) ∨ (P i= -1 ∧ Q i=0) ∨ (P i=0 ∧ Q i=1) ∨ (P i=0 ∧ Q i= -1) := by
  have ha := h i
  have hb := H i
  simp only [Pi.add_apply] at hb
  omega

private theorem path_incl {n} (P Q P' Q' : Vec n) (ap : apart P Q) (ap' : apart P' Q')
    (h : ∀ i, (P+Q) i=1 ∨ (P+Q) i= -1) (h' : ∀ i, (P'+Q') i=1 ∨ (P'+Q') i= -1) :
    distV (P'+Q') (P+Q) + distV (P+Q) (Q-P) + distV (Q-P) (Q'-P') = distV (P'+Q') (Q'-P') ↔
      lsub P P' ∧ lsub Q' Q := by
  rw [path_eq]
  have cond (i : Fin n) :
      ((if (P'+Q') i=(P+Q) i then 0 else 1 : ℕ) + (if (P+Q) i=(Q-P) i then 0 else 1) +
        (if (Q-P) i=(Q'-P') i then 0 else 1) = (if (P'+Q') i=(Q'-P') i then 0 else 1)) ↔
        (P i ≠ 0 → P' i=P i) ∧ (Q' i ≠ 0 → Q i=Q' i) := by
    rcases normal_parts P Q ap h i with p|p|p|p <;> rcases normal_parts P' Q' ap' h' i with q|q|q|q <;>
      simp [p.1,p.2,q.1,q.2]
  exact ⟨fun H => ⟨fun i => ((cond i).mp (H i)).1,fun i => ((cond i).mp (H i)).2⟩,
    fun ⟨p,q⟩ i => (cond i).mpr ⟨p i,q i⟩⟩

private def dPos (n tau : ℕ) (i : Bool) := if i then (n+1-tau/2)%n else 1+tau/2
private def dFlip (n tau : ℕ) (i : Bool) := i && decide (tau=n)

theorem dE (n tau c : ℕ) (i : Bool) : diamElem n tau c i = .D (dPos n tau i) c := by cases i <;> rfl

private theorem dVec_orient {n} (tau) (P Q : Vec n) (i : Bool) :
    diamVec tau P Q i = orient (dFlip n tau i) (normDiam P Q i) := by
  cases i <;> by_cases h : tau=n <;> simp [diamVec,orient,dFlip,normDiam,h,neg_sub]

private def modelDist (t u : ℕ) (i j : Bool) := if i=j then (max t u - min t u)/2 else (t+u)/2

private theorem position_data {n t u : ℕ} (hn : 4≤n) (en : n%2=0) (ta : t%2=0) (tb : t≤n)
    (ua : u%2=0) (ub : u≤n) (i j : Bool) :
    let x := DNM4BAux.delta n (dPos n t i)
    let y := DNM4BAux.delta n (dPos n u j)
    (max x y - min x y = if dFlip n t i=dFlip n u j then modelDist t u i j else n-modelDist t u i j) ∧
      (dPos n t i=dPos n u j → t=u ∧ (i=j ∨ t=0 ∨ t=n)) := by
  have hs (v : ℕ) (ev : v%2=0) (hv : v≤n) :
      ((DNM4BAux.delta n (dPos n v false):ℤ) + DNM4BAux.start n = (1:ℤ)+(v/2:ℕ)) ∧
      ((DNM4BAux.delta n (dPos n v true):ℤ) + DNM4BAux.start n =
        if v = n then (1:ℤ)+(n/2:ℕ) else (1:ℤ)-(v/2:ℕ)) := by
    have W := diam_windows (c:=0) hn en ev hv
    have D0 := DNM4BAux.drep hn (dPos n v false) 0
    have D1 := DNM4BAux.drep hn (dPos n v true) 0
    rw [← dE] at D0 D1
    change wrep n (diamR n v 0) = _ at D0
    change wrep n (diamL n v 0) = _ at D1
    rw [W.1] at D0
    rw [W.2.1] at D1
    constructor
    · omega
    · by_cases h : v = n
      · rw [if_pos h] at D1
        rw [if_pos h]
        omega
      · rw [if_neg h] at D1
        rw [if_neg h]
        omega
  have mm (a b : ℕ) : max a b - min a b = (a - b) + (b - a) := by
    rcases le_total a b with hab|hab
    · rw [max_eq_right hab,min_eq_left hab]; omega
    · rw [max_eq_left hab,min_eq_right hab]; omega
  obtain ⟨a0,a1⟩ := hs t ta tb
  obtain ⟨b0,b1⟩ := hs u ua ub
  dsimp only
  by_cases h : t = n <;> by_cases g : u = n
  all_goals
    first | rw [if_pos h] at a1 | rw [if_neg h] at a1
    first | rw [if_pos g] at b1 | rw [if_neg g] at b1
    first
      | have dt : decide (t = n) = true := decide_eq_true h
      | have dt : decide (t = n) = false := decide_eq_false h
    first
      | have du : decide (u = n) = true := decide_eq_true g
      | have du : decide (u = n) = false := decide_eq_false g
    constructor
    · cases i <;> cases j <;>
        simp only [modelDist,dFlip,dt,du,Bool.true_and,Bool.false_and,Bool.true_eq_false,
          Bool.false_eq_true,eq_self_iff_true,↓reduceIte,mm] <;>
        omega
    · intro eq
      have same := congrArg (DNM4BAux.delta n) eq
      cases i <;> cases j <;>
        simp only [Bool.false_eq_true,Bool.true_eq_false,eq_self_iff_true,false_or,true_or,and_true] <;>
        omega

private theorem orient_distance {n} (a b : Vec n) (ha : ∀ i, a i=1 ∨ a i= -1)
    (hb : ∀ i, b i=1 ∨ b i= -1) (f g : Bool) {q : ℕ} (hq : q≤n) :
    distV (orient f a) (orient g b) = (if f=g then q else n-q) ↔ distV a b=q := by
  have x := dist_compl a b ha hb
  have y := dist_compl b a hb ha
  rw [dist_sym (-b) a,dist_sym b a] at y
  cases f <;> cases g <;> simp [orient,dist_neg] <;> omega

private theorem norm_full_of_actual {n} (t) (P Q : Vec n) (i) (H : ∀ k, diamVec t P Q i k=1 ∨ diamVec t P Q i k= -1) :
    ∀ k, normDiam P Q i k=1 ∨ normDiam P Q i k= -1 := by
  rw [dVec_orient] at H
  intro k
  have h := H k
  cases s : dFlip n t i <;> simp [orient,s] at h <;> omega

private theorem dual_metric {n t u c d : ℕ} (hn : 4≤n) (en : n%2=0)
    (ta : t%2=0) (tb : t≤n) (ua : u%2=0) (ub : u≤n) (hb : BIJ) (hz : FZD)
    (P Q P' Q' : Vec n) (i j : Bool)
    (hv : diamElem n t c i ∈ polyElems n) (hw : diamElem n u d j ∈ polyElems n)
    (sv : IsFace n (cfg n {diamElem n t c i} (fun _ => diamVec t P Q i)))
    (sw : IsFace n (cfg n {diamElem n u d j} (fun _ => diamVec u P' Q' j)))
    (normal : c=d ∨ t≠u) :
    IsFace n (realize {(diamElem n t c i,diamVec t P Q i),(diamElem n u d j,diamVec u P' Q' j)}) ↔
      distV (normDiam P Q i) (normDiam P' Q' j) = modelDist t u i j := by
  obtain ⟨fv,pv⟩ := norm_full P Q c i hn hb hv sv
  obtain ⟨fw,pw⟩ := norm_full P' Q' d j hn hb hw sw
  have geom := position_data hn en ta tb ua ub i j
  have hq : modelDist t u i j ≤ n := by unfold modelDist; split <;> omega
  have od := orient_distance _ _ (norm_full_of_actual t P Q i fv) (norm_full_of_actual u P' Q' j fw)
    (dFlip n t i) (dFlip n u j) hq
  simp only [dE] at hv hw pv pw ⊢
  rcases normal with eq|ne
  · subst d
    rw [diam_pair hn hb hz hv hw _ _ fv fw pv]
    have fr := frame_distance (v:=dPos n t i) (u:=dPos n u j) hn
      (DNM1Aux.d_mem.mp hv).2 (DNM1Aux.d_mem.mp hw).2
    dsimp only at fr
    rw [fr,geom.1]
    simpa only [or_true,true_and,if_true,add_zero,dVec_orient,eq_comm] using od
  · have neq := fun h => ne (geom.2 h).1
    have met := diam_metric hn hb hz hv hw _ _ fv fw pv pw
    dsimp only at met
    rw [met,if_neg neq,geom.1]
    simpa only [dVec_orient] using od

private theorem interval_metric {n t u} (lt : t<u) (ta : t%2=0) (ua : u%2=0)
    (P Q U V : Vec n) (ap : apart P Q) (aq : apart U V)
    (ha : ∀ i, (P+Q) i=1 ∨ (P+Q) i= -1) (hb : ∀ i, (U+V) i=1 ∨ (U+V) i= -1)
    (at' : distV (P+Q) (Q-P) = t) (au : distV (U+V) (V-U) = u)
    (iso : distV (P+Q) (U+V) = distV (Q-P) (V-U)) :
    (∀ i j, distV (normDiam P Q i) (normDiam U V j) = modelDist t u i j) ↔ lsub P U ∧ lsub V Q := by
  rw [← path_incl P Q U V ap aq ha hb,dist_sym (U+V) (P+Q),at',au,← iso]
  constructor
  · intro H
    have e := H false false
    simp [modelDist,normDiam,le_of_lt lt] at e
    omega
  · intro H i j
    have e₁ := dist_triangle (P+Q) (Q-P) (V-U)
    have e₂ := dist_triangle (U+V) (P+Q) (V-U)
    have e₃ := dist_triangle (Q-P) (P+Q) (U+V)
    have e₄ := dist_triangle (U+V) (Q-P) (V-U)
    rw [at',← iso] at e₁
    rw [au,dist_sym (U+V) (P+Q)] at e₂
    rw [dist_sym (Q-P) (P+Q),at'] at e₃
    rw [au,dist_sym (U+V) (Q-P),← iso] at e₄
    cases i <;> cases j <;> simp [modelDist,normDiam,le_of_lt lt] <;> omega

private theorem own_interval {n t c : ℕ} (hn : 4≤n) (en : n%2=0) (ta : t%2=0)
    (tb : t≤n) (hb : BIJ) (hz : FZD) (P Q : Vec n) :
    let Z := fun i => (diamElem n t c i,diamVec t P Q i)
    IsFace n (realize {Z false,Z true}) →
    (∀ i, (Z i).1 ∈ polyElems n ∧ IsFace n (cfg n {(Z i).1} (fun _ => (Z i).2))) →
    distV (P+Q) (Q-P) = t := by
  dsimp only
  intro own hs
  have H := (dual_metric hn en ta tb ta tb hb hz P Q P Q false true
    (hs false).1 (hs true).1 (hs false).2 (hs true).2 (Or.inl rfl)).mp own
  have H' : distV (P+Q) (Q-P) = (t+t)/2 := by simpa [modelDist,normDiam] using H
  omega

private theorem dd_strict {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w} (hw : IsStd p m e w) (even : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    {A B C D U V M N} (hx : VVx.N (.D A B C D) ∈ qverts p m e)
    (hy : VVx.N (.D U V M N) ∈ qverts p m e)
    (lt : L40MS.tau p e A B < L40MS.tau p e U V) :
    atomQ p m e w (.N (.D A B C D)) ∪ atomQ p m e w (.N (.D U V M N)) ∈ cpfC _ ↔
      (L40MS.incl A U = true ∧ L40MS.incl B V = true) ∧ L40MS.incl M C = true ∧ L40MS.incl N D = true := by
  have hn := hr.2.2.2.2.2
  have ev := row_even hr
  have hv := (Finset.mem_filter.mp hx).2
  have hu := (Finset.mem_filter.mp hy).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv hu
  obtain ⟨c,_,xe,xf,xs⟩ := kind_D hr hb hp hw hm hx
  obtain ⟨d,_,ye,yf,ys⟩ := kind_D hr hb hp hw hm hy
  have xt := own_interval hn ev hv.2.1 hv.2.2 hb hz _ _ xf xs
  have yt := own_interval hn ev hu.2.1 hu.2.2 hb hz _ _ yf ys
  have fx := (norm_full _ _ c false hn hb (xs false).1 (xs false).2).1
  have fy := (norm_full _ _ d false hn hb (ys false).1 (ys false).2).1
  have iso : distV (normDiam (stabVec p m e A B) (antiVec p m e C D) true)
      (normDiam (stabVec p m e U V) (antiVec p m e M N) true) =
      distV (normDiam (stabVec p m e A B) (antiVec p m e C D) false)
        (normDiam (stabVec p m e U V) (antiVec p m e M N) false) := by
    rw [norm_flip hr hw A B C D,norm_flip hr hw U V M N,dist_neg,distV,changes_act,Finset.card_map]
  rw [xe,ye,(ht hb hp _ hn Fold.SR w even).1,union_pairs hn hb hp hz _ _ (fun i => (xs i).1)
    (fun j => (ys j).1) xf yf,← stable_incl hr,← anti_incl hr,← interval_metric lt hv.2.1 hu.2.1 _ _ _ _
      (diam_parts_apart hx) (diam_parts_apart hy) fx fy xt yt iso.symm]
  exact forall_congr' fun i => forall_congr' fun j =>
    dual_metric hn ev hv.2.1 hv.2.2 hu.2.1 hu.2.2 hb hz _ _ _ _ i j (xs i).1 (ys j).1
      (xs i).2 (ys j).2 (Or.inr lt.ne)

private theorem block_cases {p m e} (k : block (p:=p) (m:=m) (e:=e)) :
    (∃ i, k=poBlock p m e i) ∨ (∃ i, k=noBlock p m e i) ∨ (∃ i, k=peBlock p m e i) := by
  have bound := k.isLt
  simp only [cl,List.length_append] at bound
  by_cases h : k.val<p.length
  · exact Or.inl ⟨⟨_,h⟩,Fin.ext rfl⟩
  · by_cases g : k.val<p.length+m.length
    · exact Or.inr (Or.inl ⟨⟨k.val-p.length,by omega⟩,Fin.ext (by dsimp [noBlock]; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨k.val-p.length-m.length,by omega⟩,Fin.ext (by dsimp [peBlock]; omega)⟩)

private theorem block_pos {p m e} (hr : IsVVRowE0 p m e) (k : block (p:=p) (m:=m) (e:=e)) :
    0 < (cl p m e).get k := by
  rcases block_cases k with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · rw [po_len]; have := hr.1 _ (List.get_mem p i); omega
  · rw [no_len]; have := hr.2.1 _ (List.get_mem m i); omega
  · rw [pe_len]; exact (hr.2.2.1 _ (List.get_mem e i)).2

private theorem offset_inj {p m e k l t u ht hu}
    (eq : atOffset p m e k t ht = atOffset p m e l u hu) : k=l ∧ t=u := by
  have h := congrArg (fun j : Fin (L40MS.rk p m e) => cpos (cl p m e) j.val) eq
  simp only [read_offset,Option.some.injEq,Prod.mk.injEq] at h
  exact ⟨Fin.ext h.1,h.2⟩

private theorem one_block {p m e} (hr : IsVVRowE0 p m e) (a b : Vec (L40MS.rk p m e))
    (bad : block (p:=p) (m:=m) (e:=e) → Prop)
    (test : ∀ k t ht, a (atOffset p m e k t ht) ≠ b (atOffset p m e k t ht) ↔ bad k) :
    distV a b = 1 ↔ ∃ k, (cl p m e).get k=1 ∧ bad k ∧ ∀ l, l≠k → ¬bad l := by
  classical
  rw [distV, Finset.card_eq_one]
  constructor
  · rintro ⟨j,eq⟩
    obtain ⟨k,t,ht,rfl⟩ := offsets_cover j
    have hm : atOffset p m e k t ht ∈ changes a b := eq ▸ Finset.mem_singleton_self _
    have ne := (Finset.mem_filter.mp hm).2
    have hbad := (test k t ht).mp ne
    have alone {l v hv} (h : bad l) :
        atOffset p m e l v hv = atOffset p m e k t ht := by
      apply Finset.mem_singleton.mp
      rw [← eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(test l v hv).mpr h⟩
    refine ⟨k,?_,hbad,fun l ne h => ne (offset_inj (alone (v:=0) (hv:=block_pos hr l) h)).1⟩
    by_contra no
    have lpos := block_pos hr k
    have h₀ := (offset_inj (alone (v:=0) (hv:=lpos) hbad)).2
    have h₁ := (offset_inj (alone (v:=1) (hv:=by omega) hbad)).2
    omega
  · rintro ⟨k,len,hbad,other⟩
    refine ⟨atOffset p m e k 0 (block_pos hr k),?_⟩
    ext j
    obtain ⟨l,t,ht,rfl⟩ := offsets_cover j
    simp only [changes,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,test]
    constructor
    · intro h
      have eq : l=k := by by_contra ne; exact other l ne h
      subst l; have e : t=0 := by omega
      subst t; rfl
    · intro eq
      exact (offset_inj eq).1 ▸ hbad

private def blockLabel {p m e : List ℕ}
    (A : Fin p.length → Option Bool) (B : Fin m.length → Option Bool) (C : Fin e.length → Option Bool)
    (k : block (p:=p) (m:=m) (e:=e)) :=
  if hp : k.val<p.length then A ⟨_,hp⟩
  else if hm : k.val-p.length<m.length then B ⟨_,hm⟩
  else if he : k.val-p.length-m.length<e.length then C ⟨_,he⟩ else none

private theorem blockLabel_po {p m e} (A B C) (i : Fin p.length) :
    blockLabel A B C (poBlock p m e i) = A i := by simp [blockLabel,poBlock,i.isLt]
private theorem blockLabel_no {p m e} (A B C) (i : Fin m.length) :
    blockLabel A B C (noBlock p m e i) = B i := by simp [blockLabel,noBlock,i.isLt]
private theorem blockLabel_pe {p m e} (A B C) (i : Fin e.length) :
    blockLabel A B C (peBlock p m e i) = C i := by simp [blockLabel,peBlock,i.isLt,Nat.add_assoc]

private def oneDiff (l : List ℕ) (A B : Fin l.length → Option Bool) :=
  ∃ i, l.get i=1 ∧ A i ≠ B i ∧ ∀ j, j≠i → A j=B j

private theorem aggregate_one {p m e} (hr : IsVVRowE0 p m e) (P N E P' N' E') :
    (∃ k : block (p:=p) (m:=m) (e:=e), (cl p m e).get k=1 ∧ blockLabel P N E k≠blockLabel P' N' E' k ∧
      ∀ k', k'≠k → ¬(blockLabel P N E k'≠blockLabel P' N' E' k')) ↔
      (oneDiff p P P' ∧ N=N' ∧ E=E') ∨ (P=P' ∧ oneDiff m N N' ∧ E=E') := by
  constructor
  · rintro ⟨k,len,bad,elsewhere⟩
    have elsewhere' := fun l h => Classical.not_not.mp (elsewhere l h)
    rcases block_cases k with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · left
      simp only [po_len,blockLabel_po] at len bad
      refine ⟨⟨i,len,bad,fun j hj => ?_⟩,funext fun j => ?_,funext fun j => ?_⟩
      · simpa only [blockLabel_po] using elsewhere' (poBlock p m e j) (fun h => by
          have hv := congrArg Fin.val h
          exact hj (Fin.ext hv))
      · simpa only [blockLabel_no] using elsewhere' (noBlock p m e j) (fun h => by
          have := congrArg Fin.val h; dsimp [noBlock,poBlock] at this; omega)
      · simpa only [blockLabel_pe] using elsewhere' (peBlock p m e j) (fun h => by
          have := congrArg Fin.val h; dsimp [peBlock,poBlock] at this; omega)
    · right
      simp only [no_len,blockLabel_no] at len bad
      refine ⟨funext fun j => ?_,⟨i,len,bad,fun j hj => ?_⟩,funext fun j => ?_⟩
      · simpa only [blockLabel_po] using elsewhere' (poBlock p m e j) (fun h => by
          have := congrArg Fin.val h; dsimp [noBlock,poBlock] at this; omega)
      · simpa only [blockLabel_no] using elsewhere' (noBlock p m e j) (fun h => by
          have := congrArg Fin.val h; dsimp [noBlock] at this; apply hj; apply Fin.ext; omega)
      · simpa only [blockLabel_pe] using elsewhere' (peBlock p m e j) (fun h => by
          have := congrArg Fin.val h; dsimp [peBlock,noBlock] at this; omega)
    · rw [pe_len] at len
      have he : e.get i % 2 = 0 := (hr.2.2.1 _ (List.get_mem e i)).1
      omega
  · rintro (⟨⟨i,len,h,rest⟩,rfl,rfl⟩|⟨rfl,⟨i,len,h,rest⟩,rfl⟩)
    · refine ⟨poBlock p m e i,by simpa only [po_len],by simpa only [blockLabel_po],?_⟩
      intro k ne
      rcases block_cases k with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩ <;> simp [blockLabel_no,blockLabel_po,blockLabel_pe]
      exact rest j (fun eq => ne (eq ▸ rfl))
    · refine ⟨noBlock p m e i,by simpa only [no_len],by simpa only [blockLabel_no],?_⟩
      intro k ne
      rcases block_cases k with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩ <;> simp [blockLabel_no,blockLabel_po,blockLabel_pe]
      exact rest j (fun eq => ne (eq ▸ rfl))

private theorem sign_inj : Function.Injective sgnO := by
  intro a b
  cases a with
  | none => cases b with
    | none => simp
    | some t => cases t <;> decide
  | some s => cases b with
    | none => cases s <;> decide
    | some t => cases s <;> cases t <;> decide

private theorem stable_read {p m e A B k t ht} :
    stabVec p m e A B (atOffset p m e k t ht) = sgnO (blockLabel A (fun _ => none) B k) := by
  rcases block_cases k with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · rw [blockLabel_po]
    simp [stabVec,read_offset,poBlock,i.isLt]
  · rw [blockLabel_no]
    simp [stabVec,read_offset,noBlock,i.isLt,not_le.mpr i.isLt,sgnO,show p.length+i.val < p.length+m.length by omega]
  · rw [blockLabel_pe]
    simp [stabVec,read_offset,peBlock,i.isLt,Nat.add_assoc]

private theorem anti_read {p m e A B k t ht} :
    antiVec p m e A B (atOffset p m e k t ht) =
      (if t%2=0 then (1:ℤ) else -1)*sgnO (blockLabel (fun _ => none) A B k) := by
  rcases block_cases k with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · rw [blockLabel_po]
    simp [antiVec,read_offset,poBlock,i.isLt,not_le.mpr i.isLt,sgnO,show ¬p.length+m.length ≤ i.val by omega]
  · rw [blockLabel_no]
    simp [antiVec,read_offset,noBlock,i.isLt]
  · rw [blockLabel_pe]
    simp [antiVec,read_offset,peBlock,i.isLt,Nat.add_assoc]

private theorem stable_one {p m e} (hr : IsVVRowE0 p m e) (A B U V) :
    distV (stabVec p m e A B) (stabVec p m e U V) = 1 ↔ oneDiff p A U ∧ B=V := by
  let z : Fin m.length → Option Bool := fun _ => none
  rw [one_block hr _ _ (fun k => blockLabel A z B k ≠ blockLabel U z V k) (by
    intro k t ht; simp only [stable_read,z]; exact not_congr sign_inj.eq_iff),aggregate_one hr]
  simp [oneDiff]

private theorem anti_one {p m e} (hr : IsVVRowE0 p m e) (A B U V) :
    distV (antiVec p m e A B) (antiVec p m e U V) = 1 ↔ oneDiff m A U ∧ B=V := by
  let z : Fin p.length → Option Bool := fun _ => none
  rw [one_block hr _ _ (fun k => blockLabel z A B k ≠ blockLabel z U V k) (by
    intro k t ht; simp only [anti_read,z]; split <;> simp [sign_inj.eq_iff]),aggregate_one hr]
  simp [oneDiff]

private theorem stable_eq {p m e} (hr : IsVVRowE0 p m e) {A B U V}
    (eq : stabVec p m e A B = stabVec p m e U V) : A=U ∧ B=V := by
  have H := (stable_incl hr (A:=A) (B:=B) (C:=U) (D:=V)).mp (fun i _ => congrFun eq.symm i)
  have K := (stable_incl hr (A:=U) (B:=V) (C:=A) (D:=B)).mp (fun i _ => congrFun eq i)
  exact ⟨incl_antisymm H.1 K.1,incl_antisymm H.2 K.2⟩

private theorem anti_eq {p m e} (hr : IsVVRowE0 p m e) {A B U V}
    (eq : antiVec p m e A B = antiVec p m e U V) : A=U ∧ B=V := by
  have H := (anti_incl hr (A:=A) (B:=B) (C:=U) (D:=V)).mp (fun i _ => congrFun eq.symm i)
  have K := (anti_incl hr (A:=U) (B:=V) (C:=A) (D:=B)).mp (fun i _ => congrFun eq i)
  exact ⟨incl_antisymm H.1 K.1,incl_antisymm H.2 K.2⟩

private theorem dist_zero {n} {x y : Vec n} : distV x y = 0 ↔ x=y := by
  constructor
  · intro h
    have e := Finset.card_eq_zero.mp h
    funext i
    by_contra ne
    have mem : i ∈ changes x y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
    simp [e] at mem
  · rintro rfl; simp [distV,changes]

private theorem zero_endpoint {n} {P Q : Vec n} (h : distV (P+Q) (Q-P) = 0) : P=0 := by
  funext i
  have H := congrFun (dist_zero.mp h) i
  simp only [Pi.add_apply,Pi.sub_apply] at H
  change P i=0; omega

private theorem full_endpoint {n} {P Q : Vec n} (sep : apart P Q) (h : distV (P+Q) (Q-P) = n) : Q=0 := by
  have eq : changes (P+Q) (Q-P) = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simpa only [Finset.card_univ,Fintype.card_fin] using h.ge)
  funext i
  have H : i ∈ changes (P+Q) (Q-P) := eq ▸ Finset.mem_univ _
  have ne := (Finset.mem_filter.mp H).2
  rcases sep i with hx|hx
  · simp [hx] at ne
  · exact hx

private theorem endpoint_pos {n t} (hn : 4≤n) (en : n%2=0) (ht : t=0 ∨ t=n) (i : Bool) :
    dPos n t i = dPos n t false := by
  rcases ht with ht|ht
  · subst t
    cases i <;> simp [dPos,Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<n)]
  · subst t
    cases i
    · rfl
    · change (n+1-n/2)%n = 1+n/2
      rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem same_interval {n t c d : ℕ} (hn : 4≤n) (en : n%2=0) (ta : t%2=0) (tb : t≤n)
    (hb : BIJ) (hz : FZD) (P Q U V : Vec n) (ap : apart P Q) (au : apart U V)
    (ax : distV (P+Q) (Q-P) = t) (ay : distV (U+V) (V-U) = t)
    (bad : c=d → P+Q=U+V → False) :
    let X := fun i => (diamElem n t c i,diamVec t P Q i)
    let Y := fun j => (diamElem n t d j,diamVec t U V j)
    (∀ i, (X i).1 ∈ polyElems n ∧ IsFace n (cfg n {(X i).1} (fun _ => (X i).2))) →
    (∀ j, (Y j).1 ∈ polyElems n ∧ IsFace n (cfg n {(Y j).1} (fun _ => (Y j).2))) →
    ((∀ i j, IsFace n (realize {X i,Y j})) ↔ (t=0 ∨ t=n) ∧ distV (P+Q) (U+V) = 1) := by
  dsimp only
  intro xs ys
  have fullx i := norm_full P Q c i hn hb (xs i).1 (xs i).2
  have fully j := norm_full U V d j hn hb (ys j).1 (ys j).2
  have test (i j : Bool) := diam_metric hn hb hz (dE n t c i ▸ (xs i).1) (dE n t d j ▸ (ys j).1)
    (diamVec t P Q i) (diamVec t U V j) (fullx i).1 (fully j).1
    (dE n t c i ▸ (fullx i).2) (dE n t d j ▸ (fully j).2)
  constructor
  · intro H
    have H₀ := H false false
    simp only [dE] at H₀
    have hg := H false true
    simp only [dE] at hg
    have ok := ((diam_pair hn hb hz (dE n t c false ▸ (xs false).1) (dE n t d true ▸ (ys true).1) _ _
      (fullx false).1 (fully true).1 (dE n t c false ▸ (fullx false).2)).mp hg).1
    have base := ((diam_pair hn hb hz (dE n t c false ▸ (xs false).1) (dE n t d false ▸ (ys false).1) _ _
      (fullx false).1 (fully false).1 (dE n t c false ▸ (fullx false).2)).mp H₀).2
    have cc := (DNM1Aux.d_mem.mp (dE n t c false ▸ (xs false).1)).2
    have dd := (DNM1Aux.d_mem.mp (dE n t d false ▸ (ys false).1)).2
    have fr := frame_distance (v:=dPos n t false) (u:=dPos n t false) hn cc dd
    dsimp only at fr
    rw [fr] at base
    simp only [max_self,min_self,Nat.sub_self,zero_add,diamVec,Bool.false_eq_true,if_false] at base
    by_cases cd : c=d
    · have eq : distV (P+Q) (U+V)=0 := by simpa [cd,eq_comm] using base
      exact (bad cd (dist_zero.mp eq)).elim
    · have same := ok.resolve_right cd
      have ends := ((position_data hn en ta tb ta tb false true).2 same).2
      exact ⟨by simpa using ends,by simpa [cd,eq_comm] using base⟩
  · rintro ⟨ends,dist⟩ i j
    simp only [dE]
    apply (test i j).mpr
    rw [endpoint_pos hn en ends i,endpoint_pos hn en ends j,if_pos rfl]
    rcases ends with h|h
    · have p := zero_endpoint (ax.trans h)
      have u := zero_endpoint (ay.trans h)
      cases i <;> cases j <;> simpa [h,diamVec,p,u,distV,show (0:ℕ)≠n by omega] using dist.le
    · have q := full_endpoint ap (ax.trans h)
      have v := full_endpoint au (ay.trans h)
      cases i <;> cases j <;> simpa [h,diamVec,q,v,distV] using dist.le

private theorem dd_equal {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w} (hw : IsStd p m e w) (even : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    (hinj : Set.InjOn (atomQ p m e w) ↑(qverts p m e))
    {A B C D U V M N} (hx : VVx.N (.D A B C D) ∈ qverts p m e)
    (hy : VVx.N (.D U V M N) ∈ qverts p m e)
    (ne : (VVx.N (.D A B C D) : DNM6BAux.V p m e) ≠ VVx.N (.D U V M N))
    (eqt : L40MS.tau p e A B = L40MS.tau p e U V) :
    atomQ p m e w (.N (.D A B C D)) ∪ atomQ p m e w (.N (.D U V M N)) ∈ cpfC _ ↔
      qadj p m e (.N (.D A B C D)) (.N (.D U V M N)) = true := by
  have hn := hr.2.2.2.2.2
  have en := row_even hr
  have hv := (Finset.mem_filter.mp hx).2
  simp only [isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨c,_,xe,xf,xs⟩ := kind_D hr hb hp hw hm hx
  obtain ⟨d,_,ye,yf,ys⟩ := kind_D hr hb hp hw hm hy
  rw [← eqt] at ye yf ys
  have xt := own_interval hn en hv.2.1 hv.2.2 hb hz _ _ xf xs
  have yt := own_interval hn en hv.2.1 hv.2.2 hb hz _ _ yf ys
  have bad : c=d → stabVec p m e A B + antiVec p m e C D = stabVec p m e U V + antiVec p m e M N → False := by
    intro cd heq
    apply ne; apply hinj hx hy
    rw [xe,ye,cd]
    have hL := (norm_flip hr hw A B C D).trans ((congrArg (fun v => -spAct w v) heq).trans (norm_flip hr hw U V M N).symm)
    have rev : stabVec p m e A B-antiVec p m e C D = stabVec p m e U V-antiVec p m e M N := by
      simpa only [normDiam,if_true,neg_sub] using congrArg Neg.neg hL
    simp only [normDiam,if_true] at hL
    simp only [diamVec,Bool.false_eq_true,if_false,if_true,heq,hL,rev]
  rw [xe,ye,(ht hb hp _ hn Fold.SR w even).1,union_pairs hn hb hp hz _ _ (fun i => (xs i).1)
    (fun j => (ys j).1) xf yf,same_interval hn en hv.2.1 hv.2.2 hb hz _ _ _ _
      (diam_parts_apart hx) (diam_parts_apart hy) xt yt bad xs ys]
  have symm (l) (a b : Fin (List.length l) → Option Bool) : oneDiff l a b ↔ oneDiff l b a := by
    unfold oneDiff
    constructor <;> rintro ⟨i,h,g,r⟩ <;> exact ⟨i,h,g.symm,fun j ne => (r j ne).symm⟩
  by_cases zero : L40MS.tau p e A B = 0
  · have p₀ := zero_endpoint (xt.trans zero)
    have p₁ := zero_endpoint (yt.trans zero)
    have ⟨a,b⟩ := stable_eq hr (p₀.trans p₁.symm)
    simp only [p₀,p₁,zero_add,anti_one hr]
    have zero₂ := eqt.symm.trans zero
    have seq := symm m M C
    unfold oneDiff at seq
    simp [qadj,rule,zero,zero₂,show 0≠L40MS.rk p m e by omega,a,b,oneDiff,and_assoc] at seq ⊢ <;> grind
  · by_cases top : L40MS.tau p e A B = L40MS.rk p m e
    · have q₀ := full_endpoint (diam_parts_apart hx) (xt.trans top)
      have q₁ := full_endpoint (diam_parts_apart hy) (yt.trans top)
      have ⟨c',d'⟩ := anti_eq hr (q₀.trans q₁.symm)
      simp only [q₀,q₁,add_zero,stable_one hr]
      have top₂ := eqt.symm.trans top
      have seq := symm p U A
      unfold oneDiff at seq
      simp [qadj,rule,zero,top,top₂,show L40MS.rk p m e ≠ 0 by omega,c',d',oneDiff,and_assoc] at seq ⊢ <;> grind
    · simp [qadj,rule,← eqt,zero,top]

private theorem rule_DD {p m e} (hr : IsVVRowE0 p m e) (hb : BIJ) (hp : POLYS) (hz : FZD)
    (ht : TRANSDIM) {w} (hw : IsStd p m e w) (even : IsEven w)
    (hm : ∀ x ∈ qverts p m e, atomQ p m e w x ∈ gAtoms _ Fold.SR w)
    (hi : Set.InjOn (atomQ p m e w) ↑(qverts p m e))
    {A B C D U V M N} (hx : VVx.N (.D A B C D) ∈ qverts p m e)
    (hy : VVx.N (.D U V M N) ∈ qverts p m e)
    (ne : (VVx.N (.D A B C D) : DNM6BAux.V p m e) ≠ VVx.N (.D U V M N)) :
    atomQ p m e w (.N (.D A B C D)) ∪ atomQ p m e w (.N (.D U V M N)) ∈ cpfC _ ↔
      qadj p m e (.N (.D A B C D)) (.N (.D U V M N)) = true := by
  rcases lt_trichotomy (L40MS.tau p e A B) (L40MS.tau p e U V) with lt|eq|gt
  · rw [dd_strict hr hb hp hz ht hw even hm hx hy lt]
    simp [qadj,rule,lt,not_lt.mpr lt.le] <;> grind
  · exact dd_equal hr hb hp hz ht hw even hm hi hx hy ne eq
  · rw [Finset.union_comm,dd_strict hr hb hp hz ht hw even hm hy hx gt]
    simp [qadj,rule,gt,not_lt.mpr gt.le] <;> grind

end DNM6BAux

theorem unitProof_EDGES : DNM6B.EDGES := by
  intro ha hb hp hz ht p m e hr w hw
  obtain ⟨hm,hi,ho⟩ := DNM6BAux.atomQ_bij ha hb hp hz ht hr hw
  have hn := hr.2.2.2.2.2
  have heven := ((ha hb hp hz ht p m e hr).2 w hw).1
  have hflag := DNM6BAux.atom_flag hn hb hp hz ht heven hm
  suffices hedge : ∀ x ∈ L40VVQ.qverts p m e, ∀ z ∈ L40VVQ.qverts p m e, x ≠ z →
      (DNM6B.atomQ p m e w x ∪ DNM6B.atomQ p m e w z ∈ DNM5.cpfC _ ↔ L40VVQ.qadj p m e x z = true) from
    ⟨hedge,hflag,DNM6BAux.assemble hm hi ho hedge hflag⟩
  suffices hd : ∀ A B C D, (L40VVQ.VVx.N (.D A B C D)) ∈ L40VVQ.qverts p m e →
      ∀ z ∈ L40VVQ.qverts p m e, L40VVQ.VVx.N (.D A B C D) ≠ z →
        (DNM6B.atomQ p m e w (.N (.D A B C D)) ∪ DNM6B.atomQ p m e w z ∈ DNM5.cpfC _ ↔
          L40VVQ.qadj p m e (.N (.D A B C D)) z = true) by
    intro x hx z h' ne
    cases x with
    | C al I =>
      cases z with
      | C al' J => exact DNM6BAux.rule_capcap hr hb hp hz ht hw heven hm hx h' ne
      | N v =>
        rw [Finset.union_comm]
        cases v with
        | F A B => exact DNM6BAux.rule_Fcap hr hb hp hz ht hw heven hm h' hx
        | T A B => exact DNM6BAux.rule_Tcap hr hb hp hz ht hw heven hm h' hx
        | D A B C D => exact hd A B C D h' _ hx ne.symm
    | N v =>
      cases v with
      | D A B C D => exact hd A B C D hx _ h' ne
      | F A B =>
        cases z with
        | C => exact DNM6BAux.rule_Fcap hr hb hp hz ht hw heven hm hx h'
        | N v =>
          cases v with
          | F => exact DNM6BAux.rule_FF hr hb hp hz ht heven hm hx h' ne
          | T => exact DNM6BAux.rule_FT hr hb hp hz ht heven hm hx h'
          | D C D E F => simpa only [Finset.union_comm,L40VVQ.qadj,Bool.or_comm] using hd C D E F h' _ hx ne.symm
      | T A B =>
        cases z with
        | C => exact DNM6BAux.rule_Tcap hr hb hp hz ht hw heven hm hx h'
        | N v =>
          cases v with
          | F => simpa only [Finset.union_comm,L40VVQ.qadj,Bool.or_comm] using
              DNM6BAux.rule_FT hr hb hp hz ht heven hm h' hx
          | T => exact DNM6BAux.rule_TT hr hb hp hz ht heven hm hx h' ne
          | D C D E F => simpa only [Finset.union_comm,L40VVQ.qadj,Bool.or_comm] using hd C D E F h' _ hx ne.symm
  intro A B C D hx z hy ne
  cases z with
  | C => exact DNM6BAux.rule_Dcap hr hb hp hz ht hw heven hm hx hy
  | N v =>
    cases v with
    | F => exact DNM6BAux.rule_DF hr hb hp hz ht hw heven hm hx hy
    | T => exact DNM6BAux.rule_DT hr hb hp hz ht hw heven hm hx hy
    | D P Q M N =>
      exact DNM6BAux.rule_DD hr hb hp hz ht hw heven hm hi hx hy ne
