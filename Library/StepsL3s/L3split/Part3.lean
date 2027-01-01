/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split.Part2
public import Library.Tools486.Main
public import Library.Base040.Main
public import Library.Base044.MainOpt
public import Library.Base049.MainOpt
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Library.Base002.Main
public import Library.Base005.Main
public import Library.Base006.Main
public import Library.Base058.MainOpt
public import Library.Base025.Dom
public import Library.Base025.PFD
public import Library.Base047.MainOpt
public import Library.Base008.Main
public import Library.Base049.Main
public import Library.Base065.Main
public import Library.Base060.Main
public import Library.Base032.Main
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Library.Base044.Main
public import Library.Base060.Rot
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Library.Base011.Main
public import Library.Base001.Main
public import Library.Base016.MainOpt
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Library.Base009.Main
public import Library.Base020.Main
public import Library.Base026.Main
public import Library.Base016.Basic
public import Library.Base018.Basic
public import Library.Base010.Glueing
public import Library.Base011.Iso
public import Library.Base015.Cite
public import Library.Base016.CpfApi
public import Library.Base016.OrbitApi
public import Library.Base039.Disj
public import Library.Base039.SxSign
public import Library.Base024.Glue
public import Library.Base017.Glue
public import Library.Base072.Main
public import Library.Base073.Main
public import Library.Base073.RootApi
public import Library.Base073.Bridge
public import Library.Base016.Glue
public import Library.Base008.PD

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.all false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
namespace HXRF
open F1 F16 F18 HXT486
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite
namespace U04Aux
variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)
theorem even_stable_span (A : Finset Q.B)
    (hpres : ∀ x ∈ coordSpace Q A, grp Q u x ∈ coordSpace Q A)
    (hplus : ∀ x ∈ coordSpace Q A, grp Q u x = x → x = 0)
    (hminus : ∀ x ∈ coordSpace Q A, grp Q u x = -x → x = 0) : Even A.card := by
  classical
  let inc := Finsupp.lmapDomain ℝ ℝ (Subtype.val : A → Q.B)
  let D := inc.range
  have hi : Function.Injective inc := Finsupp.mapDomain_injective Subtype.val_injective
  let m : Module.End ℝ D := (grp Q u).restrict hpres
  have noEig (t : ℝ) (x : D) (he : m x = t • x) : x = 0 := by
    by_cases hx : x = 0
    · exact hx
    have hxv : x.val ≠ 0 := fun h => hx (Subtype.ext h)
    have heq : vec Q u x.val = t • x.val := congrArg Subtype.val he
    have H := F16.Glue.geometricForm_geometricRepresentation Q.cs u x.val x.val
    change form Q (vec Q u x.val) (vec Q u x.val) = form Q x.val x.val at H
    rw [heq] at H
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at H
    have hp := F8.geometricForm_pos Q.cs x.val hxv
    change 0 < form Q x.val x.val at hp
    have hprod : (t*t - 1) * form Q x.val x.val = 0 := by linarith only [H]
    have hor : t = 1 ∨ t = -1 := by
      have hz := (mul_eq_zero.mp hprod).resolve_right hp.ne'
      have h' : (t-1)*(t+1) = 0 := by nlinarith only [hz]
      rcases mul_eq_zero.mp h' with hy|hy
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hor with rfl|rfl
    · exact Subtype.ext (hplus _ x.property (by simpa using heq))
    · exact Subtype.ext (hminus _ x.property (by simpa using heq))
  have hev := even_without_real_eigenvectors (E := D) m noEig
  have hd : Module.finrank ℝ D = A.card := by
    have hh := (LinearEquiv.ofInjective inc hi).finrank_eq
    simpa [D] using hh.symm
  exact hd ▸ hev

theorem coordSpace_perm {A : Finset Q.B} (δ : Equiv.Perm Q.B) (hA : ∀ i ∈ A, δ i ∈ A)
    {x : Q.B →₀ ℝ} (hx : x ∈ coordSpace Q A) : Finsupp.mapDomain δ x ∈ coordSpace Q A := by
  obtain ⟨a,rfl⟩ := hx
  let d : A → A := fun i => ⟨δ i.val,hA i.val i.property⟩
  refine ⟨Finsupp.mapDomain d a,?_⟩
  change Finsupp.mapDomain Subtype.val (Finsupp.mapDomain d a) =
    Finsupp.mapDomain δ (Finsupp.mapDomain Subtype.val a)
  exact (nestedDomains d (Subtype.val : A → Q.B) a).trans
    (nestedDomains (Subtype.val : A → Q.B) δ a).symm

/-- Every union of components of the ordinary normal-form support has even cardinality. -/
theorem even_support_components (hn : IsNF Q L u 1) (hm : FixTriv Q u 1 (-1))
    (A : Finset Q.B) (hAL : A ⊆ L) (hsep : ∀ i ∈ A, ∀ j ∈ L, j ∉ A → Q.M i j = 2) :
    Even A.card := by
  apply even_stable_span Q u A (separated_span_pres Q L A hsep u hn.2.1)
  · intro x hx h
    have hp : pLin Q u 1 x = x := by
      change grp Q u (Finsupp.mapDomain id x) = x
      rwa [Finsupp.mapDomain_id]
    exact supported_fixed_zero Q L A hAL x hx ((hn.2.2 x).1 hp).1
  · intro x _ h
    apply hm x
    change grp Q u (Finsupp.mapDomain id x) = (-1 : ℝ) • x
    simpa [Finsupp.mapDomain_id] using h

theorem even_twisted_stable (A : Finset Q.B) (hAL : A ⊆ L)
    (hsep : ∀ i ∈ A, ∀ j ∈ L, j ∉ A → Q.M i j = 2) (δ : Equiv.Perm Q.B)
    (hd : ∀ i ∈ A, δ i ∈ A) (k : Q.G) (hk : k ∈ parabolic Q.cs ↑L)
    (hu : ∀ x, grp Q u x = -(grp Q k (Finsupp.mapDomain δ x)))
    (hp : FixTriv Q u 1 1) (hm : ∀ x, grp Q u x = -x → ∀ i ∈ L, grp Q (Q.cs.simple i) x = x) :
    Even A.card := by
  apply even_stable_span Q u A
  · intro x hx
    rw [hu]
    exact (coordSpace Q A).neg_mem (separated_span_pres Q L A hsep k hk _ (coordSpace_perm Q δ hd hx))
  · intro x _ h
    apply hp x
    change grp Q u (Finsupp.mapDomain id x) = (1 : ℝ) • x
    simpa [Finsupp.mapDomain_id] using h
  · intro x hx h
    exact supported_fixed_zero Q L A hAL x hx (hm x h)

open Classical in
noncomputable def dgNbrs {V : Type} [Fintype V] (G : SimpleGraph V) (a : V) : Finset V :=
  Finset.univ.filter (G.Adj a)

theorem dgCount {V : Type} (s : Finset V) (p : V → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    by_cases h : p a <;> simp [h,ha,ih]

open Classical in
noncomputable def dgArcs {V : Type} [Fintype V] (G : SimpleGraph V) : Finset (V × V) :=
  Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)

theorem dgArcs_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    (dgArcs G).card = ∑ v, (dgNbrs G v).card := by
  classical
  simp only [dgArcs,dgNbrs,dgCount,Fintype.sum_prod_type]

theorem dgRootEdges {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Preconnected)
    (a : V) :
    ∃ E : Finset (V × V), E.card = Fintype.card V - 1 ∧
      (∀ p ∈ E, G.Adj p.1 p.2) ∧ ∀ p ∈ E, p.swap ∉ E := by
  classical
  let d (x : V) := sInf {n : ℕ | ∃ p : G.Walk x a, p.length = n}
  have hpred (x : V) (hx : x ≠ a) : ∃ y, G.Adj x y ∧ d y < d x := by
    obtain ⟨p⟩ := hc x a
    have hS : Set.Nonempty {n : ℕ | ∃ t : G.Walk x a, t.length = n} := ⟨_,p,rfl⟩
    obtain ⟨t,ht⟩ := Nat.sInf_mem hS
    change t.length = d x at ht
    cases t with
    | nil => exact (hx rfl).elim
    | cons h t =>
      refine ⟨_,h,?_⟩
      calc d _ ≤ t.length := Nat.sInf_le ⟨t,rfl⟩
           _ < _ := by rw [← ht]; simp
  let D := Finset.univ.erase a
  choose f hf using fun x : D => hpred x.val (Finset.mem_erase.mp x.property).1
  let edge (x : D) : V × V := (x.val,f x)
  let E := Finset.univ.image edge
  have hinj : Function.Injective edge := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  refine ⟨E,?_,?_,?_⟩
  · rw [show E.card = _ from Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    exact Finset.card_erase_of_mem (Finset.mem_univ a)
  · intro e he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    exact (hf x).1
  · intro e he hh
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,_,hxy⟩ := Finset.mem_image.mp hh
    have h₁ : y.val = f x := congrArg Prod.fst hxy
    have h₂ : f y = x.val := congrArg Prod.snd hxy
    have hlt := (hf y).2
    rw [h₁,h₂] at hlt
    exact hlt.asymm (hf x).2

theorem dgSumDegree {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Preconnected)
    (a : V) :
    2 * (Fintype.card V-1) ≤ ∑ v, (dgNbrs G v).card := by
  classical
  obtain ⟨E,he,hG,hns⟩ := dgRootEdges G hc a
  let E' := E.image Prod.swap
  have hi : Function.Injective (@Prod.swap V V) := fun _ _ h => by simpa using congrArg Prod.swap h
  have dis : Disjoint E E' := Finset.disjoint_left.mpr (by
    intro p hp hh
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hh
    exact hns r hr hp)
  have incl : E ∪ E' ⊆ dgArcs G := by
    intro p hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hp with h|h
    · exact hG p h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact (hG q hq).symm
  have h := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint dis,show E'.card = E.card from Finset.card_image_of_injective E hi,
    he,dgArcs_card] at h
  omega

theorem dgDegree_image {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hi : Function.Injective f) (he : ∀ {i j}, G.Adj i j → H.Adj (f i) (f j)) (x : V) :
    (dgNbrs G x).card ≤ (dgNbrs H (f x)).card := by
  classical
  rw [← Finset.card_image_of_injective (dgNbrs G x) hi]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he (Finset.mem_filter.mp hj).2⟩

theorem dgColorEdges {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Bool) (hc : ∀ {i j}, G.Adj i j → col i ≠ col j) (c : Bool) :
    ∑ i ∈ Finset.univ.filter (fun i => col i = c), (dgNbrs G i).card =
      ∑ i ∈ Finset.univ.filter (fun i => col i = !c), (dgNbrs G i).card := by
  classical
  let edge (i j : V) : ℕ := if G.Adj i j then 1 else 0
  have restrict (t : Bool) (i : V) (hi : col i = t) :
      (dgNbrs G i).card = ∑ j ∈ Finset.univ.filter (fun j => col j = !t), edge i j := by
    simp only [dgNbrs,dgCount,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases ha : G.Adj i j
    · have hn := hc ha
      rw [hi] at hn
      have hy : col j = !t := by cases t <;> cases hj : col j <;> simp_all
      simp [edge,ha,hy]
    · simp [ha,edge]
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => col i = c), ∑ j ∈ Finset.univ.filter (fun j => col j = !c), edge i j :=
      Finset.sum_congr rfl (fun i hi => restrict c i (Finset.mem_filter.mp hi).2)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [restrict (!c) j (Finset.mem_filter.mp hj).2, Bool.not_not]
      apply Finset.sum_congr rfl
      intro i _
      simp [edge,G.adj_comm]

/-- A connected even-order graph of maximum degree two has equally many
vertices in its two colour classes. -/
theorem dgBalanced {V : Type} [Fintype V] (G : SimpleGraph V) (hpre : G.Preconnected)
    (a : V) (col : V → Bool) (hp : ∀ {i j}, G.Adj i j → col i ≠ col j)
    (he : Even (Fintype.card V)) (hd : ∀ i, (dgNbrs G i).card ≤ 2) (c : Bool) :
    (Finset.univ.filter (fun i => col i = c)).card = (Finset.univ.filter (fun i => col i = !c)).card := by
  classical
  let C := (Finset.univ.filter (fun i => col i = c))
  let D := (Finset.univ.filter (fun i => col i = !c))
  have dis : Disjoint C D := Finset.disjoint_left.mpr (by
    intro i h₁ h₂
    have hh := (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
    cases c <;> contradiction)
  have cov : C ∪ D = Finset.univ := by
    ext i
    simp only [C,D,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    cases c <;> cases hi : col i <;> simp
  have hcard := congrArg Finset.card cov
  rw [Finset.card_union_of_disjoint dis,Finset.card_univ] at hcard
  have hsum := dgSumDegree G hpre a
  rw [← cov,Finset.sum_union dis] at hsum
  have hEq := dgColorEdges G col hp c
  change ∑ i ∈ C, (dgNbrs G i).card = ∑ i ∈ D, (dgNbrs G i).card at hEq
  have hb (S : Finset V) : ∑ i ∈ S, (dgNbrs G i).card ≤ S.card * 2 := by
    simpa using Finset.sum_le_sum (s := S) (fun i _ => hd i)
  have h₁ := hb C
  have h₂ := hb D
  obtain ⟨k,hk⟩ := he
  change C.card = D.card
  omega

open Classical in
theorem dgOffDiag (Q : CoxFactor) (i j : Q.B) (hij : i ≠ j) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≤
       (if (coxeterGraph Q.M).Adj i j then -(1/2:ℝ) else 0) := by
  classical
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  by_cases h2 : Q.M i j = 2
  · have hn : ¬ (coxeterGraph Q.M).Adj i j := by
      intro ha
      rcases (SimpleGraph.fromRel_adj _ i j).mp ha with ⟨_,h|h⟩
      · exact h h2
      · exact h (by rw [Q.M.symmetric]; exact h2)
    rw [if_neg hn,h2]
    norm_num [Real.cos_pi_div_two]
  · have ha : (coxeterGraph Q.M).Adj i j := (SimpleGraph.fromRel_adj _ i j).mpr ⟨hij,Or.inl h2⟩
    have h0 := F16.Glue.coxeterMatrix_ne_zero Q.cs i j
    have h1 := Q.M.off_diagonal i j hij
    have h3 : (3:ℝ) ≤ Q.M i j := by exact_mod_cast (show 3 ≤ Q.M i j by omega)
    have hpos : (0:ℝ) < Q.M i j := by linarith
    have hθ : Real.pi / (Q.M i j : ℝ) ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
    have hπ := Real.pi_pos
    have hcos := Real.strictAntiOn_cos.antitoneOn
      (show Real.pi / (Q.M i j : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith⟩)
      (show Real.pi / 3 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith⟩) hθ
    rw [Real.cos_pi_div_three] at hcos
    rw [if_pos ha]
    linarith

theorem dgGramPos (Q : CoxFactor) (x : Q.B → ℝ) (a : Q.B) (hxa : x a ≠ 0) :
    0 < ∑ i, ∑ j, x i * x j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) := by
  classical
  let w : Q.B →₀ ℝ := ∑ i, x i • simpleRoot i
  have hwa : w a = x a := by
    simp [w,simpleRoot,Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.single_apply]
  have hn : w ≠ 0 := by intro h; apply hxa; rw [← hwa,h]; rfl
  have hp := F16.Glue.geometricForm_pos Q.cs w hn
  change 0 < F16.CoxeterMatrix.geometricForm Q.M w w at hp
  have hform : F16.CoxeterMatrix.geometricForm Q.M w w =
      ∑ i, ∑ j, x i*x j*F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) := by
    dsimp only [w]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [F16.Glue.geometricForm_comm (simpleRoot j) (simpleRoot i)]
    ring
  rwa [hform] at hp

/-- Positive definiteness bounds the number of branching vertices of the
whole diagram. Use coefficient two at nonleaves and one at leaves. -/
theorem dgBranch_budget (Q : CoxFactor) {a b : Q.B}
    (ha : 3 ≤ (dgNbrs (coxeterGraph Q.M) a).card) (hb : 3 ≤ (dgNbrs (coxeterGraph Q.M) b).card)
    (hcoll : a = b → 4 ≤ (dgNbrs (coxeterGraph Q.M) a).card) : False := by
  classical
  let G := coxeterGraph Q.M
  let d (i : Q.B) := (dgNbrs G i).card
  let l (i : Q.B) : ℝ := if d i = 1 then 1 else 0
  let x (i : Q.B) : ℝ := 2-l i
  let e (i j : Q.B) : ℝ := if G.Adj i j then 1 else 0
  let A i j := F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j)
  change 3 ≤ d a at ha
  change 3 ≤ d b at hb
  have hpre : G.Preconnected := Q.irr.2.preconnected
  have hdeg (i : Q.B) : 0 < d i := by
    by_cases h : i = a
    · subst i; omega
    obtain ⟨p⟩ := hpre i a
    cases p with
    | nil => exact (h rfl).elim
    | cons adj p => exact Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩⟩
  have hx (i : Q.B) : 0 < x i := by dsimp [x,l]; split <;> norm_num
  have hEL (i) : (∑ j, e i j) = (d i : ℝ) := by
    have hh := dgCount (Finset.univ : Finset Q.B) (G.Adj i)
    change (∑ j, if G.Adj i j then (1:ℝ) else 0) = _
    exact_mod_cast hh.symm
  have hsum := dgSumDegree G hpre a
  have hD : 2*(Fintype.card Q.B) ≤ (∑ i, d i)+2 := by
    change 2*(Fintype.card Q.B-1) ≤ ∑ i, d i at hsum
    omega
  have hD' : 2*(Fintype.card Q.B : ℝ) ≤ (∑ i, (d i : ℝ))+2 := by exact_mod_cast hD
  have h₁ (i : Q.B) :
      2-l i+(if i=a then (1:ℝ) else 0)+(if i=b then (1:ℝ) else 0) ≤ d i := by
    have hd1 := hdeg i
    by_cases hi : i = a
    · subst i
      by_cases heq : a = b
      · subst b
        have h4 := hcoll rfl
        change 4 ≤ d a at h4
        simp [l,show d a ≠ 1 by omega]; exact_mod_cast h4
      · simp [l,heq,show d a ≠ 1 by omega]; exact_mod_cast ha
    by_cases hj : i = b
    · subst i; simp [l,hi,show d b ≠ 1 by omega]; exact_mod_cast hb
    by_cases hd : d i = 1
    · simp [l,hi,hj,hd] <;> norm_num
    · simp [l,hi,hj,hd]; exact_mod_cast (show 2 ≤ d i by omega)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
  have hentry (i j : Q.B) :
      2*(x i*x j*A i j) ≤ (if i=j then 8-6*l i else 0) - 4*e i j + 2*l i*e i j + 2*l j*e i j := by
    by_cases heq : i=j
    · subst j
      have hd := F16.Glue.geometricForm_simpleRoot_self (M := Q.M) i
      have hnn : ¬ G.Adj i i := fun h => G.ne_of_adj h rfl
      by_cases hx : d i=1 <;> simp [x,l,hx,A,hd,e,hnn] <;> norm_num
    · have hu := dgOffDiag Q i j heq
      change A i j ≤ (if G.Adj i j then -(1/2:ℝ) else 0) at hu
      by_cases hij : G.Adj i j <;> by_cases hi : d i = 1 <;> by_cases hj : d j = 1 <;>
        simp [e,hij,x,l,heq,hi,hj] at hu ⊢ <;> linarith
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hentry i j))
  have hdiag (i : Q.B) : (∑ j : Q.B, if i=j then 8-6*l i else 0) = 8-6*l i := by simp
  have hrow (i : Q.B) : (∑ j, 2*l i * e i j) = 2*l i := by
    rw [← Finset.mul_sum,hEL]
    by_cases hi : d i = 1 <;> simp [l,hi]
  have hcol : (∑ i, ∑ j, 2*l j * e i j) = ∑ i, 2*l i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    refine Eq.trans ?_ (hrow i)
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [e]
    rw [G.adj_comm j i]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hdiag,hrow] at hle
  rw [hcol] at hle
  simp only [← Finset.mul_sum,hEL, Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hle
  have hpos := dgGramPos Q x a (hx a).ne'
  change 0 < ∑ i, ∑ j, x i*x j*A i j at hpos
  linarith

theorem dgBranch_unique (Q : CoxFactor) {a b : Q.B}
    (ha : 3 ≤ (dgNbrs (coxeterGraph Q.M) a).card) (hb : 3 ≤ (dgNbrs (coxeterGraph Q.M) b).card) : a = b := by
  by_contra hn
  exact dgBranch_budget Q ha hb (fun h => (hn h).elim)

theorem dgDegree_le_three (Q : CoxFactor) (a : Q.B) : (dgNbrs (coxeterGraph Q.M) a).card ≤ 3 := by
  by_contra! h
  exact dgBranch_budget Q (b := a) (by omega) (by omega) (fun _ => h)

/-- In two embeddings of the same connected even-order diagram the
multiplicities of each colour agree. If their colourings disagree, every
source degree is at most two. -/
theorem dgEvenCounts {V : Type} [Fintype V] (G : SimpleGraph V) (hpre : G.Preconnected)
    (r : V) (heven : Even (Fintype.card V)) (Q : CoxFactor)
    (f g : V → Q.B) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfa : ∀ {i j}, G.Adj i j → (coxeterGraph Q.M).Adj (f i) (f j))
    (hga : ∀ {i j}, G.Adj i j → (coxeterGraph Q.M).Adj (g i) (g j))
    (c : Bool) :
    (Finset.univ.filter (fun i => Q.chi.colour (f i) = c)).card =
      (Finset.univ.filter (fun i => Q.chi.colour (g i) = c)).card := by
  classical
  let cf (i : V) := Q.chi.colour (f i)
  let cg (i : V) := Q.chi.colour (g i)
  have hfc {i j : V} (h : G.Adj i j) : cf i ≠ cf j := F16.Glue.colour_ne_of_adj Q.chi (hfa h)
  have hgc {i j : V} (h : G.Adj i j) : cg i ≠ cg j := F16.Glue.colour_ne_of_adj Q.chi (hga h)
  have edge {i j : V} (h : G.Adj i j) : cf i = cg i ↔ cf j = cg j := by
    have h₁ := hfc h
    have h₂ := hgc h
    cases hi : cf i <;> cases h'i : cg i <;> cases hj : cf j <;> cases h'j : cg j <;> simp_all
  have path {i j : V} (p : G.Walk i j) : cf i = cg i ↔ cf j = cg j := by
    induction p with
    | nil => rfl
    | cons adj _ ih => exact (edge adj).trans ih
  have comp (i : V) : cf r = cg r ↔ cf i = cg i := path (hpre r i).some
  by_cases hsame : cf r = cg r
  · have hi (i : V) : cf i = cg i := (comp i).1 hsame
    change (Finset.univ.filter (fun i => cf i = c)).card = (Finset.univ.filter (fun i => cg i = c)).card
    simp only [hi]
  · have hdiff (i : V) : cf i ≠ cg i := fun h => hsame ((comp i).2 h)
    have hd (i : V) : (dgNbrs G i).card ≤ 2 := by
      by_contra! h
      have hf' := dgDegree_image G _ f hf hfa i
      have hg' := dgDegree_image G _ g hg hga i
      have hEq : f i = g i := dgBranch_unique Q (a:=f i) (b:=g i) (by omega) (by omega)
      exact hdiff i (congrArg Q.chi.colour hEq)
    have hcol (i : V) : (cg i = c) ↔ cf i = !c := by
      have hn := hdiff i
      cases c <;> cases h₁ : cf i <;> cases h₂ : cg i <;> simp_all
    change (Finset.univ.filter (fun i => cf i = c)).card = (Finset.univ.filter (fun i => cg i = c)).card
    simp only [hcol]
    exact dgBalanced G hpre r cf (fun h => hfc h) heven hd c

/-- When embedded even-order connected components together contain a
whole colour class, every other injection of those diagrams contains it too. -/
theorem dgEven_cover {J : Type} [Fintype J] (C : J → CoxFactor) (Q : CoxFactor)
    (f g : (Σ j, (C j).B) → Q.B) (hf : Function.Injective f) (hg : Function.Injective g)
    (hp : ∀ j, Even (Fintype.card (C j).B))
    (hfa : ∀ j {i k : (C j).B}, (coxeterGraph (C j).M).Adj i k →
      (coxeterGraph Q.M).Adj (f ⟨j,i⟩) (f ⟨j,k⟩))
    (hga : ∀ j {i k : (C j).B}, (coxeterGraph (C j).M).Adj i k →
      (coxeterGraph Q.M).Adj (g ⟨j,i⟩) (g ⟨j,k⟩))
    (c : Bool) (hcov : ∀ i, Q.chi.colour i = c → ∃ p, f p = i) :
    ∀ i, Q.chi.colour i = c → ∃ p, g p = i := by
  classical
  let A (e : (Σ j, (C j).B) → Q.B) := Finset.univ.filter (fun x => Q.chi.colour (e x) = c)
  let S := Finset.univ.filter (fun i => Q.chi.colour i = c)
  have hcard (e : (Σ j, (C j).B) → Q.B) : (A e).card =
      ∑ j, (Finset.univ.filter (fun k : (C j).B => Q.chi.colour (e ⟨j,k⟩) = c)).card := by
    simp only [A,dgCount,Fintype.sum_sigma]
  have hfg : (A f).card = (A g).card := by
    rw [hcard,hcard]
    apply Finset.sum_congr rfl
    intro j _
    have hin (e : (Σ j, (C j).B) → Q.B) (hi : Function.Injective e) :
        Function.Injective (fun k : (C j).B => e ⟨j,k⟩) := by
      intro a b hab
      exact eq_of_heq (Sigma.mk.inj_iff.mp (hi hab)).2
    exact dgEvenCounts _ (C j).irr.2.preconnected (Classical.choice (C j).irr.1) (hp j) Q _ _
      (hin f hf) (hin g hg) (hfa j) (hga j) c
  have hsub (e : (Σ j, (C j).B) → Q.B) : (A e).image e ⊆ S := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  have hfs : (A f).image f = S := Finset.Subset.antisymm (hsub f) (by
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    obtain ⟨p,rfl⟩ := hcov i hh
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩)
  have hgs : (A g).image g = S := Finset.eq_of_subset_of_card_le (hsub g) (by
    rw [← hfs,Finset.card_image_of_injective _ hf,Finset.card_image_of_injective _ hg,hfg])
  intro i hi
  have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  rw [← hgs] at hm
  obtain ⟨p,_,he⟩ := Finset.mem_image.mp hm
  exact ⟨p,he⟩

/-- Subtract the colour multiplicities in a family of injectively embedded
components to count the surviving vertices outside their images. -/
theorem dgComplement_counts_of_parts {J : Type} [Fintype J] (C : J → CoxFactor) (Q : CoxFactor)
    (f g : (Σ j, (C j).B) → Q.B) (hf : Function.Injective f) (hg : Function.Injective g)
    (c : Bool)
    (hparts : (∑ j, (Finset.univ.filter (fun k : (C j).B => Q.chi.colour (f ⟨j,k⟩) = c)).card) =
      ∑ j, (Finset.univ.filter (fun k : (C j).B => Q.chi.colour (g ⟨j,k⟩) = c)).card) :
    (Finset.univ.filter (fun i => Q.chi.colour i = c) \ Finset.univ.image f).card =
      (Finset.univ.filter (fun i => Q.chi.colour i = c) \ Finset.univ.image g).card := by
  classical
  let T := Finset.univ.filter (fun i => Q.chi.colour i = c)
  let A (h : (Σ j, (C j).B) → Q.B) := Finset.univ.filter (fun i => Q.chi.colour (h i) = c)
  have hcard (h : (Σ j, (C j).B) → Q.B) : (A h).card =
      ∑ j, (Finset.univ.filter (fun k : (C j).B => Q.chi.colour (h ⟨j,k⟩) = c)).card := by
    simp only [A,dgCount,Fintype.sum_sigma]
  have hs (h : (Σ j, (C j).B) → Q.B) : (A h).image h ⊆ T := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  have heq (h : (Σ j, (C j).B) → Q.B) : T \ Finset.univ.image h = T \ (A h).image h := by
    ext i
    simp only [Finset.mem_sdiff]
    apply and_congr_right
    intro hi
    have hcol := (Finset.mem_filter.mp hi).2
    apply not_congr
    constructor
    · intro h'
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h'
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcol⟩,rfl⟩
    · intro h'
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h'
      exact Finset.mem_image_of_mem h (Finset.mem_univ x)
  change (T \ Finset.univ.image f).card = (T \ Finset.univ.image g).card
  rw [heq,heq,Finset.card_sdiff_of_subset (hs f),Finset.card_sdiff_of_subset (hs g),
    Finset.card_image_of_injective _ hf,Finset.card_image_of_injective _ hg,hcard,hcard,hparts]

theorem dgEven_complement_counts {J : Type} [Fintype J] (C : J → CoxFactor) (Q : CoxFactor)
    (f g : (Σ j, (C j).B) → Q.B) (hf : Function.Injective f) (hg : Function.Injective g)
    (hp : ∀ j, Even (Fintype.card (C j).B))
    (hfa : ∀ j {i k : (C j).B}, (coxeterGraph (C j).M).Adj i k →
      (coxeterGraph Q.M).Adj (f ⟨j,i⟩) (f ⟨j,k⟩))
    (hga : ∀ j {i k : (C j).B}, (coxeterGraph (C j).M).Adj i k →
      (coxeterGraph Q.M).Adj (g ⟨j,i⟩) (g ⟨j,k⟩)) (c : Bool) :
    (Finset.univ.filter (fun i => Q.chi.colour i = c) \ Finset.univ.image f).card =
      (Finset.univ.filter (fun i => Q.chi.colour i = c) \ Finset.univ.image g).card := by
  apply dgComplement_counts_of_parts C Q f g hf hg c
  apply Finset.sum_congr rfl
  intro j _
  have hin (e : (Σ j, (C j).B) → Q.B) (hi : Function.Injective e) :
      Function.Injective (fun k : (C j).B => e ⟨j,k⟩) := by
    intro a b hab
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hi hab)).2
  exact dgEvenCounts _ (C j).irr.2.preconnected (Classical.choice (C j).irr.1) (hp j) Q _ _
    (hin f hf) (hin g hg) (hfa j) (hga j) c

theorem dgInvol_even {V : Type} (f : V → V) (hff : ∀ x, f (f x) = x) (s : Finset V) :
    (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f x ≠ x) → Even s.card := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  ·
    intro hm hn
    by_cases he : s = ∅
    · simp [he]
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
    let t := (s.erase a).erase (f a)
    have hfa := Finset.mem_erase.mpr ⟨hn a ha,hm a ha⟩
    have h₁ := Finset.card_erase_add_one ha
    have h₂ := Finset.card_erase_add_one hfa
    have hcard : t.card+2=s.card := by dsimp [t]; omega
    have hsub : t ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hlt : t ⊂ s := lt_of_le_of_ne hsub (fun h => by rw [h] at hcard; omega)
    have htmap (x) (hx : x ∈ t) : f x ∈ t := by
      obtain ⟨hxf,hxe⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxa,hxs⟩ := Finset.mem_erase.mp hxe
      refine Finset.mem_erase.mpr ⟨fun h => hxa (by simpa only [hff] using congrArg f h),
        Finset.mem_erase.mpr ⟨fun h => hxf (by simpa only [hff] using congrArg f h),hm x hxs⟩⟩
    obtain ⟨m,hmc⟩ := ih t hlt htmap (fun i hi => hn i (hsub hi))
    exact ⟨m+1,by omega⟩

theorem dgTotalDegree_lt (Q : CoxFactor) : ∑ i, (dgNbrs (coxeterGraph Q.M) i).card < 2*Fintype.card Q.B := by
  classical
  let G := coxeterGraph Q.M
  let A i j := F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j)
  let e (i j : Q.B) : ℝ := if G.Adj i j then 1 else 0
  have hE (i : Q.B) : (∑ j, e i j) = ((dgNbrs G i).card : ℝ) := by
    change (∑ j, if G.Adj i j then (1:ℝ) else 0) = _
    exact_mod_cast (dgCount (Finset.univ : Finset Q.B) (G.Adj i)).symm
  have h (i j : Q.B) : 2*A i j ≤ (if i=j then 2 else 0) - e i j := by
    by_cases hij : i=j
    · subst j
      have hn : ¬G.Adj i i := fun h => G.ne_of_adj h rfl
      simp [A,e,F16.Glue.geometricForm_simpleRoot_self,hn]
    · have hh := dgOffDiag Q i j hij
      change A i j ≤ (if G.Adj i j then _ else _) at hh
      by_cases hed : G.Adj i j <;> simp [hij,e,hed] at hh ⊢ <;> linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hE,← Finset.mul_sum] at hh
  have hh₁ := dgGramPos Q (fun _ => 1) (Classical.choice Q.irr.1) (by norm_num)
  change 0 < ∑ i, ∑ j, (1:ℝ)*1*A i j at hh₁
  simp only [one_mul] at hh₁
  have hlt : ∑ i, ((dgNbrs G i).card : ℝ) < 2*(Fintype.card Q.B : ℝ) := by linarith
  exact_mod_cast hlt

open Classical in
theorem dgOriented_count (Q : CoxFactor) (c : Bool) :
    (Finset.univ.filter (fun p : Q.B × Q.B => (coxeterGraph Q.M).Adj p.1 p.2 ∧
      Q.chi.colour p.1 = c)).card = Fintype.card Q.B - 1 := by
  classical
  let G := coxeterGraph Q.M
  let C := Finset.univ.filter (fun i => Q.chi.colour i = c)
  let D := Finset.univ.filter (fun i => Q.chi.colour i = !c)
  let d (i : Q.B) := (dgNbrs G i).card
  have hc : (Finset.univ.filter (fun p : Q.B × Q.B => G.Adj p.1 p.2 ∧ Q.chi.colour p.1 = c)).card =
      ∑ i ∈ C, d i := by
    rw [dgCount,Fintype.sum_prod_type]
    dsimp only [C]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : Q.chi.colour i = c
    · simp only [h, and_true, if_true, d, dgNbrs, dgCount, and_self]
    · simp [h]
  rw [hc]
  have hs : ∑ i ∈ C, d i = ∑ i ∈ D, d i :=
    dgColorEdges G Q.chi.colour (fun h => F16.Glue.colour_ne_of_adj Q.chi h) c
  have dis : Disjoint C D := Finset.disjoint_left.mpr (by
    intro i h₁ h₂
    have hh := (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
    cases c <;> contradiction)
  have cov : C ∪ D = Finset.univ := by
    ext i
    simp only [C,D,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    cases c <;> cases hh : Q.chi.colour i <;> simp
  have ht : ∑ i, d i = (∑ i ∈ C, d i) + (∑ i ∈ D, d i) := by
    conv_lhs => rw [← cov,Finset.sum_union dis]
  have hlo := dgSumDegree G Q.irr.2.preconnected (Classical.choice Q.irr.1)
  have hup := dgTotalDegree_lt Q
  change 2*(Fintype.card Q.B-1) ≤ ∑ i, d i at hlo
  change (∑ i, d i) < 2*Fintype.card Q.B at hup
  omega

/-- An involution preserving both the edges and the colours of an even
component of maximum degree two fixes that component pointwise. -/
theorem dgEvenPath_fixed (C : CoxFactor) (de : Equiv.Perm C.B)
    (hd : ∀ i, de (de i) = i) (he : Even (Fintype.card C.B))
    (hmax : ∀ i, (dgNbrs (coxeterGraph C.M) i).card ≤ 2)
    (hcol : ∀ i, C.chi.colour (de i) = C.chi.colour i)
    (hmap : ∀ {i j}, (coxeterGraph C.M).Adj i j → (coxeterGraph C.M).Adj (de i) (de j)) :
    ∀ i, de i = i := by
  classical
  let G := coxeterGraph C.M
  let E := Finset.univ.filter (fun p : C.B × C.B => G.Adj p.1 p.2 ∧ C.chi.colour p.1 = true)
  let f (p : C.B × C.B) := (de p.1, de p.2)
  have hff (p : C.B × C.B) : f (f p) = p := Prod.ext (hd _) (hd _)
  have hf (p : C.B × C.B) (hp : p ∈ E) : f p ∈ E := by
    obtain ⟨_,ha,hc⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmap ha,(hcol _).trans hc⟩
  obtain ⟨p,hp,heq⟩ : ∃ p ∈ E, f p = p := by
    by_contra! h
    obtain ⟨n,hn⟩ := dgInvol_even f hff E hf h
    have hcard : E.card = Fintype.card C.B - 1 := dgOriented_count C true
    have hnon : 0 < Fintype.card C.B := Fintype.card_pos_iff.mpr C.irr.1
    obtain ⟨m,hm⟩ := he
    omega
  have hu : de p.1 = p.1 := congrArg Prod.fst heq
  have hv : de p.2 = p.2 := congrArg Prod.snd heq
  have huv := (Finset.mem_filter.mp hp).2.1
  have step {i j k : C.B} (hi : de i = i) (hk : de k = k) (hik : G.Adj i k) (hij : G.Adj i j) : de j = j := by
    by_contra hn
    have hji : j ≠ k := fun h => hn (h ▸ hk)
    have hyk : de j ≠ k := fun h => hji (de.injective (h.trans hk.symm))
    have hdej : G.Adj i (de j) := hi ▸ hmap hij
    have hsub : {j,k,de j} ⊆ dgNbrs G i := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hdej⟩
    have h3 := Finset.card_le_card hsub
    simp [hji,Ne.symm hyk,Ne.symm hn] at h3
    have hh : (dgNbrs G i).card ≤ 2 := hmax i
    omega
  have path {i j : C.B} (w : G.Walk i j) :
      de i=i → (∃ k, G.Adj i k ∧ de k=k) → de j=j := by
    induction w with
    | nil => exact fun h _ => h
    | cons ha _ ih =>
      rintro hi ⟨k,hik,hk⟩
      exact ih (step hi hk hik ha) ⟨_,ha.symm,hi⟩
  intro i
  obtain ⟨w⟩ := C.irr.2.preconnected p.1 i
  exact path w hu ⟨p.2,huv,hv⟩

theorem dgLocal_fixedCounts (C Q : CoxFactor) (D : Equiv.Perm Q.B) (f g : C.B → Q.B)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfa : ∀ {i j}, (coxeterGraph C.M).Adj i j → (coxeterGraph Q.M).Adj (f i) (f j))
    (hga : ∀ {i j}, (coxeterGraph C.M).Adj i j → (coxeterGraph Q.M).Adj (g i) (g j))
    (hfix : ∀ i, D (f i) = f i ↔ D (g i) = g i)
    (hpart : (∃ i, D (f i) = f i) → Even (Fintype.card C.B) ∧
       ∃ d : Equiv.Perm C.B, (∀ i, d (d i) = i) ∧ (∀ i, C.chi.colour (d i) = C.chi.colour i) ∧
         (∀ i j, (coxeterGraph C.M).Adj i j → (coxeterGraph C.M).Adj (d i) (d j)) ∧
         ∀ i, D (f i) = f (d i)) (c : Bool) :
    (Finset.univ.filter (fun i => Q.chi.colour (f i) = c ∧ D (f i) = f i)).card =
      (Finset.univ.filter (fun i => Q.chi.colour (g i) = c ∧ D (g i) = g i)).card := by
  classical
  by_cases ha : ∃ i, D (f i) = f i
  · obtain ⟨he,d,hdd,hcol,hmap,hd⟩ := hpart ha
    by_cases hag : ∀ i, Q.chi.colour (f i) = Q.chi.colour (g i)
    · simp only [hag,hfix]
    push_neg at hag
    obtain ⟨r,hr⟩ := hag
    have same {i j : C.B} (hij : (coxeterGraph C.M).Adj i j) :
        Q.chi.colour (f i) = Q.chi.colour (g i) ↔ Q.chi.colour (f j) = Q.chi.colour (g j) := by
      have h₁ := F16.Glue.colour_ne_of_adj Q.chi (hfa hij)
      have h₂ := F16.Glue.colour_ne_of_adj Q.chi (hga hij)
      cases hi : Q.chi.colour (f i) <;> cases h'i : Q.chi.colour (g i) <;>
        cases hj : Q.chi.colour (f j) <;> cases h'j : Q.chi.colour (g j) <;> simp_all
    have walk {i j : C.B} (w : (coxeterGraph C.M).Walk i j) :
        Q.chi.colour (f i) = Q.chi.colour (g i) ↔ Q.chi.colour (f j) = Q.chi.colour (g j) := by
      induction w with
      | nil => rfl
      | cons adj _ ih => exact (same adj).trans ih
    have hmax (i : C.B) : (dgNbrs (coxeterGraph C.M) i).card ≤ 2 := by
      by_contra! hn
      have hh := dgBranch_unique Q (hn.trans_le (dgDegree_image _ _ f hf hfa i))
        (hn.trans_le (dgDegree_image _ _ g hg hga i))
      exact hr ((walk (C.irr.2.preconnected r i).some).2 (congrArg Q.chi.colour hh))
    have hid := dgEvenPath_fixed C d hdd he hmax hcol (fun h => hmap _ _ h)
    have hall (i) : D (f i) = f i := (hd _).trans (congrArg f (hid _))
    have hall' i := (hfix i).1 (hall i)
    simp only [hall,hall',and_true]
    exact dgEvenCounts _ C.irr.2.preconnected r he Q f g hf hg hfa hga c
  · have hnone (i : C.B) : D (f i) ≠ f i := fun h => ha ⟨i,h⟩
    have hnone' (i : C.B) : D (g i) ≠ g i := fun h => hnone _ ((hfix i).2 h)
    simp only [hnone,hnone',and_false]

/-- Twisted comparison when all missing vertices are fixed and every
component meeting the fixed set is stable and even. The moving vertices
give identical contributions on the two sides. -/
theorem dgTwisted_complement_counts {J : Type} [Fintype J] (C : J → CoxFactor) (Q : CoxFactor)
    (D : Equiv.Perm Q.B) (f g : (Σ j, (C j).B) → Q.B) (hf : Function.Injective f)
    (hg : Function.Injective g)
    (hfa : ∀ j {i k : (C j).B}, (coxeterGraph (C j).M).Adj i k →
      (coxeterGraph Q.M).Adj (f ⟨j,i⟩) (f ⟨j,k⟩))
    (hga : ∀ j {i k : (C j).B}, (coxeterGraph (C j).M).Adj i k →
      (coxeterGraph Q.M).Adj (g ⟨j,i⟩) (g ⟨j,k⟩))
    (hfix : ∀ p, D (f p) = f p ↔ D (g p) = g p)
    (hcover_f : ∀ i, D i ≠ i → ∃ p, f p = i) (hcover_g : ∀ i, D i ≠ i → ∃ p, g p = i)
    (hpart : ∀ j, (∃ i, D (f ⟨j,i⟩) = f ⟨j,i⟩) → Even (Fintype.card (C j).B) ∧
       ∃ d : Equiv.Perm (C j).B, (∀ i, d (d i) = i) ∧ (∀ i, (C j).chi.colour (d i) = (C j).chi.colour i) ∧
         (∀ i k, (coxeterGraph (C j).M).Adj i k → (coxeterGraph (C j).M).Adj (d i) (d k)) ∧
         ∀ i, D (f ⟨j,i⟩) = f ⟨j,d i⟩) (c : Bool) :
    (Finset.univ.filter (fun i => Q.chi.colour i = c) \ Finset.univ.image f).card =
      (Finset.univ.filter (fun i => Q.chi.colour i = c) \ Finset.univ.image g).card := by
  classical
  let U := Finset.univ.filter (fun i => Q.chi.colour i = c)
  let S := Finset.univ.filter (fun i => Q.chi.colour i = c ∧ D i = i)
  let A (e : (Σ j, (C j).B) → Q.B) := Finset.univ.filter (fun p => Q.chi.colour (e p) = c ∧ D (e p) = e p)
  have hcard (e : (Σ j, (C j).B) → Q.B) :
      (A e).card = ∑ j, (Finset.univ.filter (fun i : (C j).B =>
        Q.chi.colour (e ⟨j,i⟩) = c ∧ D (e ⟨j,i⟩) = e ⟨j,i⟩)).card := by
    simp only [A,dgCount,Fintype.sum_sigma]
  have hfg : (A f).card = (A g).card := by
    rw [hcard,hcard]
    apply Finset.sum_congr rfl
    intro j _
    have hin (e : (Σ j, (C j).B) → Q.B) (hi : Function.Injective e) :
        Function.Injective (fun k : (C j).B => e ⟨j,k⟩) := by
      intro a b hab
      exact eq_of_heq (Sigma.mk.inj_iff.mp (hi hab)).2
    exact dgLocal_fixedCounts (C j) Q D _ _ (hin f hf) (hin g hg) (hfa j) (hga j)
      (fun i => hfix ⟨j,i⟩) (hpart j) c
  have hsub (e : (Σ j, (C j).B) → Q.B) : (A e).image e ⊆ S := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  have hm (e : (Σ j, (C j).B) → Q.B) (hcov : ∀ i, D i≠i → ∃ p, e p=i) :
      U \ Finset.univ.image e = S \ (A e).image e := by
    ext i
    constructor
    · intro h
      obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp h
      have hdi : D i=i := by
        by_contra hd
        obtain ⟨p,rfl⟩ := hcov i hd
        exact hn (Finset.mem_image_of_mem e (Finset.mem_univ p))
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2,hdi⟩,?_⟩
      intro ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
      exact hn (Finset.mem_image_of_mem e (Finset.mem_univ p))
    · intro h
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hc,hd⟩ := (Finset.mem_filter.mp hs).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,?_⟩
      intro hi
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
      exact hn (Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hd⟩,rfl⟩)
  change (U \ Finset.univ.image f).card = (U \ Finset.univ.image g).card
  rw [hm f hcover_f,hm g hcover_g,Finset.card_sdiff_of_subset (hsub f),Finset.card_sdiff_of_subset (hsub g),
    Finset.card_image_of_injective _ hf,Finset.card_image_of_injective _ hg,hfg]

/-- Restrict an involution of the ambient diagram to an embedded component
which meets the fixed set. An edge starting at this component cannot enter
another embedded component. -/
theorem dgStable_component {J : Type} (C : J → CoxFactor) (Q : CoxFactor)
    (D : Equiv.Perm Q.B) (hDD : ∀ i, D (D i) = i)
    (hcolD : ∀ i, Q.chi.colour (D i) = Q.chi.colour i)
    (hmapD : ∀ {i j}, (coxeterGraph Q.M).Adj i j → (coxeterGraph Q.M).Adj (D i) (D j))
    (f : (Σ j, (C j).B) → Q.B) (hf : Function.Injective f)
    (hfa : ∀ j (i k : (C j).B), (coxeterGraph (C j).M).Adj i k ↔
      (coxeterGraph Q.M).Adj (f ⟨j,i⟩) (f ⟨j,k⟩))
    (hcross : ∀ j l (i : (C j).B) (k : (C l).B),
      (coxeterGraph Q.M).Adj (f ⟨j,i⟩) (f ⟨l,k⟩) → j = l)
    (hinherit : ∀ j i, (C j).chi.colour i = Q.chi.colour (f ⟨j,i⟩))
    (hcover : ∀ i, D i ≠ i → ∃ p, f p = i)
    (j : J) (hr : ∃ i, D (f ⟨j,i⟩) = f ⟨j,i⟩) :
    ∃ d : Equiv.Perm (C j).B, (∀ i, d (d i) = i) ∧
      (∀ i, (C j).chi.colour (d i) = (C j).chi.colour i) ∧
      (∀ i k, (coxeterGraph (C j).M).Adj i k → (coxeterGraph (C j).M).Adj (d i) (d k)) ∧
      ∀ i, D (f ⟨j,i⟩) = f ⟨j,d i⟩ := by
  classical
  obtain ⟨r,hr⟩ := hr
  have himage (p : Σ j, (C j).B) : ∃ q, f q = D (f p) := by
    by_cases h : D (f p) = f p
    · exact ⟨p,h.symm⟩
    · exact hcover _ (by rw [hDD]; exact Ne.symm h)
  let prop (i : (C j).B) := ∃ k, f ⟨j,k⟩ = D (f ⟨j,i⟩)
  have step {i k : (C j).B} (h : (coxeterGraph (C j).M).Adj i k) (hi : prop i) : prop k := by
    obtain ⟨i',hi'⟩ := hi
    obtain ⟨⟨l,k'⟩,hk'⟩ := himage ⟨j,k⟩
    have h' := hmapD ((hfa j i k).1 h)
    rw [← hi',← hk'] at h'
    have hjl := hcross j l i' k' h'
    subst l
    exact ⟨k',hk'⟩
  have path {i k : (C j).B} (w : (coxeterGraph (C j).M).Walk i k) : prop i → prop k := by
    induction w with
    | nil => exact id
    | cons adj _ ih => exact fun h => ih (step adj h)
  have hall (i : (C j).B) : prop i := path ((C j).irr.2.preconnected r i).some ⟨r,hr.symm⟩
  choose d hd using hall
  have hdd (i) : d (d i) = i := by
    apply eq_of_heq
    apply (Sigma.mk.inj_iff.mp (hf (show f ⟨j,d (d i)⟩ = f ⟨j,i⟩ by rw [hd,hd,hDD]))).2
  let δ : Equiv.Perm (C j).B := ⟨d,d,hdd,hdd⟩
  refine ⟨δ,hdd,?_,?_,fun i => (hd i).symm⟩
  · intro i
    change (C j).chi.colour (d i) = _
    rw [hinherit,hd,hcolD,← hinherit]
  · intro i k hik
    apply (hfa j _ _).2
    change (coxeterGraph Q.M).Adj (f ⟨j,d i⟩) (f ⟨j,d k⟩)
    rw [hd,hd]
    exact hmapD ((hfa j i k).1 hik)

/-- Images of distinct simple roots under a common transporter preserve diagram adjacency. -/
theorem dgAdj_transporter (Q : CoxFactor) (L : Finset Q.B) (f : L → Q.B) (hf : Function.Injective f)
    (z : Q.G) (hz : ∀ i : L, F16.CoxeterSystem.geometricRepresentation Q.cs z (simpleRoot (f i)) =
      simpleRoot i.val) {i j : L} (hij : (coxeterGraph Q.M).Adj i.val j.val) :
    (coxeterGraph Q.M).Adj (f i) (f j) := by
  classical
  have hne := (coxeterGraph Q.M).ne_of_adj hij
  have hfne : f i ≠ f j := fun h => hne (congrArg Subtype.val (hf h))
  have hh := F16.Glue.geometricForm_geometricRepresentation Q.cs z (simpleRoot (f i)) (simpleRoot (f j))
  rw [hz,hz] at hh
  have hG := dgOffDiag Q i.val j.val hne
  rw [if_pos hij,hh] at hG
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨hfne,Or.inl ?_⟩
  intro h2
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,h2] at hG
  norm_num [Real.cos_pi_div_two] at hG

theorem support_component_chart (L : Finset Q.B) :
    ∃ (r : ℕ) (C : Fin r → CoxFactor) (e : (Σ j, (C j).B) → L), Function.Bijective e ∧
      (∀ j (a b : (C j).B), (C j).M a b = Q.M (e ⟨j,a⟩).val (e ⟨j,b⟩).val) ∧
      (∀ j (a : (C j).B), (C j).chi.colour a = Q.chi.colour (e ⟨j,a⟩).val) ∧
      ∀ j k (a : (C j).B) (b : (C k).B), j ≠ k → Q.M (e ⟨j,a⟩).val (e ⟨k,b⟩).val = 2 := by
  classical
  obtain ⟨G,inst,M,cs,ι,hM,hs,hinj⟩ := F53.EmbApi.restrict_embed Q.cs L
  letI : Group G := inst
  letI : Finite G := Finite.of_injective ι hinj
  let χ : Bicolouring cs :=
    { colour := fun i => Q.chi.colour i.val
      comm := fun i j hij => by
        change cs.simple i * cs.simple j = cs.simple j * cs.simple i
        apply hinj
        rw [map_mul,map_mul,hs,hs]
        exact (Q.chi.comm i.val j.val hij).eq }
  obtain ⟨P,hP,_⟩ := component_presentation cs χ
  refine ⟨P.r,P.Q,fun p => P.e p.1 p.2,⟨hP.inj,?_⟩,?_,hP.col,?_⟩
  · intro i
    obtain ⟨j,k,hk⟩ := hP.cov i
    exact ⟨⟨j,k⟩,hk⟩
  · intro j a b
    exact (hP.mat j a b).trans (hM _ _)
  · intro j k a b hjk
    exact (hM _ _).symm.trans (hP.cross j k a b hjk)

theorem chart_fiber_inj {r : ℕ} {C : Fin r → CoxFactor} {L : Finset Q.B}
    (e : (Σ j, (C j).B) → L) (he : Function.Injective e) (j : Fin r) :
    Function.Injective (fun a : (C j).B => (e ⟨j,a⟩).val) :=
  fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp (he (Subtype.ext h))).2

theorem chart_fiber_separated {r : ℕ} {C : Fin r → CoxFactor} (L : Finset Q.B)
    (e : (Σ j, (C j).B) → L) (he : Function.Surjective e)
    (hc : ∀ j k (a : (C j).B) (b : (C k).B), j ≠ k → Q.M (e ⟨j,a⟩).val (e ⟨k,b⟩).val = 2)
    (j : Fin r) :
    let S := Finset.univ.image (fun a : (C j).B => (e ⟨j,a⟩).val)
    S ⊆ L ∧ ∀ a ∈ S, ∀ b ∈ L, b ∉ S → Q.M a b = 2 := by
  classical
  constructor
  · intro a ha
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
    exact (e ⟨j,p⟩).property
  · intro a ha b hb hnb
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨k,q⟩,hq⟩ := he ⟨b,hb⟩
    have hbq : (e ⟨k,q⟩).val = b := congrArg Subtype.val hq
    have hjk : j ≠ k := by
      rintro rfl
      exact hnb (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hbq⟩)
    rw [← hbq]
    exact hc j k p q hjk

theorem chart_adj_iff {r : ℕ} {C : Fin r → CoxFactor} {L : Finset Q.B}
    (e : (Σ j, (C j).B) → L) (he : Function.Injective e)
    (hmat : ∀ j (a b : (C j).B), (C j).M a b = Q.M (e ⟨j,a⟩).val (e ⟨j,b⟩).val)
    (j : Fin r) (a b : (C j).B) :
    (coxeterGraph (C j).M).Adj a b ↔ (coxeterGraph Q.M).Adj (e ⟨j,a⟩).val (e ⟨j,b⟩).val := by
  simp only [coxeterGraph,SimpleGraph.fromRel_adj,hmat]
  exact and_congr (not_congr (chart_fiber_inj Q e he j).eq_iff.symm) Iff.rfl

open Classical in
theorem chart_outside_counts {r : ℕ} {C : Fin r → CoxFactor} (L : Finset Q.B)
    (e : (Σ j, (C j).B) → L) (he : Function.Bijective e) (f : L → Q.B)
    (eqn : (Finset.univ.filter (fun i => InJ Q F i) \ Finset.univ.image (f ∘ e)).card =
      (Finset.univ.filter (fun i => InJ Q F i) \ Finset.univ.image (fun p => (e p).val)).card) :
    (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ Set.range f)).card =
      (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ L)).card := by
  classical
  let g : (Σ j, (C j).B) → Q.B := fun p => (e p).val
  let f' : (Σ j, (C j).B) → Q.B := f ∘ e
  have range_f (i : Q.B) : i ∈ Finset.univ.image f' ↔ i ∈ Set.range f := by
    refine ⟨fun hi => ?_,fun hi => ?_⟩
    · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hi
      exact ⟨e p,hp⟩
    · obtain ⟨a,rfl⟩ := hi
      obtain ⟨p,rfl⟩ := he.2 a
      exact Finset.mem_image_of_mem f' (Finset.mem_univ p)
  have range_g (i : Q.B) : i ∈ Finset.univ.image g ↔ i ∈ L := by
    refine ⟨fun hi => ?_,fun hi => ?_⟩
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
      exact (e p).property
    · obtain ⟨p,hp⟩ := he.2 ⟨i,hi⟩
      exact Finset.mem_image.mpr ⟨p,Finset.mem_univ p,congrArg Subtype.val hp⟩
  have h1 : Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ Set.range f) =
      (Finset.univ.filter (fun i => InJ Q F i) \ Finset.univ.image f') := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,range_f]
  have h2 : Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ L) =
      (Finset.univ.filter (fun i => InJ Q F i) \ Finset.univ.image g) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,range_g]
  rwa [h1,h2]

open Classical in
theorem complement_count_of_fixMinus (hn : IsNF Q L u 1) (hm : FixTriv Q u 1 (-1))
    (f : L → Q.B) (hf : Function.Injective f) (z : Q.G)
    (hz : ∀ i : L, grp Q z (simpleRoot (f i)) = simpleRoot i.val) :
    (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ Set.range f)).card =
      (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ L)).card := by
  classical
  obtain ⟨r,C,e,he,hmat,_hc,hcross⟩ := support_component_chart Q L
  let g : (Σ j, (C j).B) → Q.B := fun p => (e p).val
  let f' : (Σ j, (C j).B) → Q.B := f ∘ e
  have hg : Function.Injective g := Subtype.val_injective.comp he.1
  have hf' : Function.Injective f' := hf.comp he.1
  have ho (j : Fin r) : Even (Fintype.card (C j).B) := by
    let q (a : (C j).B) := (e ⟨j,a⟩).val
    obtain ⟨hS,hsep⟩ := chart_fiber_separated Q L e he.2 hcross j
    have heven := even_support_components Q u L hn hm (Finset.univ.image q) hS hsep
    rwa [Finset.card_image_of_injective _ (chart_fiber_inj Q e he.1 j),Finset.card_univ] at heven
  have hag (j : Fin r) {a b : (C j).B} (h : (coxeterGraph (C j).M).Adj a b) :
      (coxeterGraph Q.M).Adj (g ⟨j,a⟩) (g ⟨j,b⟩) := (chart_adj_iff Q e he.1 hmat j a b).1 h
  have haf (j : Fin r) {a b : (C j).B} (h : (coxeterGraph (C j).M).Adj a b) :
      (coxeterGraph Q.M).Adj (f' ⟨j,a⟩) (f' ⟨j,b⟩) :=
    dgAdj_transporter Q L f hf z hz (hag j h)
  let c := match F with | .S => false | .SR => true
  have eqn := dgEven_complement_counts C Q f' g hf' hg ho haf hag c
  apply chart_outside_counts Q F L e he f
  have hfilter : Finset.univ.filter (InJ Q F) = Finset.univ.filter (fun i => Q.chi.colour i = c) :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [hfilter]
  exact eqn

/-- A diagram involution fixing a node of a component restricts to an
involution of that whole component, with its inherited colours. -/
theorem chart_stable_at_fixed {r : ℕ} {C : Fin r → CoxFactor} (L : Finset Q.B)
    (e : (Σ j, (C j).B) → L) (he : Function.Bijective e)
    (hmat : ∀ j (a b : (C j).B), (C j).M a b = Q.M (e ⟨j,a⟩).val (e ⟨j,b⟩).val)
    (hcol : ∀ j (a : (C j).B), (C j).chi.colour a = Q.chi.colour (e ⟨j,a⟩).val)
    (hcross : ∀ j k (a : (C j).B) (b : (C k).B), j ≠ k → Q.M (e ⟨j,a⟩).val (e ⟨k,b⟩).val = 2)
    (D : Equiv.Perm Q.B) (hcolD : ∀ i, Q.chi.colour (D i) = Q.chi.colour i)
    (dAdj : ∀ {i k}, (coxeterGraph Q.M).Adj i k → (coxeterGraph Q.M).Adj (D i) (D k))
    (hdd : ∀ i, D (D i) = i)
    (hDL : ∀ i ∈ L, D i ∈ L) (j : Fin r) (x : (C j).B) (hfixed : D (e ⟨j,x⟩).val = (e ⟨j,x⟩).val) :
    ∃ d : Equiv.Perm (C j).B, (∀ i, d (d i) = i) ∧
      (∀ i, (C j).chi.colour (d i) = (C j).chi.colour i) ∧
      (∀ i k, (coxeterGraph (C j).M).Adj i k → (coxeterGraph (C j).M).Adj (d i) (d k)) ∧
      ∀ i, D (e ⟨j,i⟩).val = (e ⟨j,d i⟩).val := by
  classical
  let q := fun i : (C j).B => (e ⟨j,i⟩).val
  let S := Finset.univ.image q
  obtain ⟨hS,hsep⟩ := chart_fiber_separated Q L e he.2 hcross j

  have step {i k : (C j).B} (hik : (coxeterGraph (C j).M).Adj i k) (hi : D (q i) ∈ S) : D (q k) ∈ S := by
    by_contra hnot
    have htwo := hsep _ hi _ (hDL _ (e ⟨j,k⟩).property) hnot
    have hadj := dAdj ((chart_adj_iff Q e he.1 hmat j i k).1 hik)
    have hh := ((SimpleGraph.fromRel_adj _ _ _).1 hadj).2
    rcases hh with hh|hh
    · exact hh htwo
    · apply hh
      rw [Q.M.symmetric]
      exact htwo
  have walk {i k : (C j).B} (w : (coxeterGraph (C j).M).Walk i k) : D (q i) ∈ S → D (q k) ∈ S := by
    induction w with
    | nil => exact id
    | cons ha _ ih => exact fun h => ih (step ha h)
  have all (i : (C j).B) : ∃ a : (C j).B, D (q i) = q a := by
    obtain ⟨w⟩ := (C j).irr.2.preconnected x i
    have hx : D (q x) ∈ S := by
      rw [show D (q x) = q x from hfixed]
      exact Finset.mem_image_of_mem q (Finset.mem_univ x)
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (walk w hx)
    exact ⟨a,ha.symm⟩
  choose d h using all
  have i2 (i : (C j).B) : d (d i) = i := by
    apply chart_fiber_inj Q e he.1 j
    change q (d (d i)) = q i
    rw [← h,← h,hdd]
  let de : Equiv.Perm (C j).B := ⟨d,d,i2,i2⟩
  refine ⟨de,i2,?_,?_,h⟩
  · intro i
    rw [hcol,hcol]
    change Q.chi.colour (q (d i)) = Q.chi.colour (q i)
    rw [← h,hcolD]
  · intro i k ha
    apply (chart_adj_iff Q e he.1 hmat j _ _).2
    change (coxeterGraph Q.M).Adj (q (d i)) (q (d k))
    rw [← h,← h]
    exact dAdj ((chart_adj_iff Q e he.1 hmat j _ _).1 ha)

open Classical in
theorem complement_count_of_square (hp : FixTriv Q u 1 1) (D : Equiv.Perm Q.B)
    (hcolD : ∀ i, Q.chi.colour (D i) = Q.chi.colour i)
    (dAdj : ∀ {i k}, (coxeterGraph Q.M).Adj i k → (coxeterGraph Q.M).Adj (D i) (D k))
    (hdd : ∀ i, D (D i) = i) (f : L → Q.B) (hf : Function.Injective f) (z : Q.G)
    (hz : ∀ a : L, grp Q z (simpleRoot (f a)) = simpleRoot a.val)
    (houtL : ∀ i ∉ L, D i = i) (houtf : ∀ i ∉ Set.range f, D i = i)
    (hsq : ∀ a b : L, D a.val = b.val → D (f a) = f b)
    (k : Q.G) (hk : k ∈ parabolic Q.cs ↑L)
    (hu : ∀ v, grp Q u v = -(grp Q k (Finsupp.mapDomain D v)))
    (hm : ∀ v, grp Q u v = -v → ∀ i ∈ L, grp Q (Q.cs.simple i) v = v) :
    (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ Set.range f)).card =
      (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ L)).card := by
  classical
  obtain ⟨r,C,e,he,hmat,hcol,hcross⟩ := support_component_chart Q L
  let g : (Σ j, (C j).B) → Q.B := fun p => (e p).val
  let f' : (Σ j, (C j).B) → Q.B := f ∘ e
  have hg : Function.Injective g := Subtype.val_injective.comp he.1
  have hf' : Function.Injective f' := hf.comp he.1
  have hag (j : Fin r) {a b : (C j).B} (h : (coxeterGraph (C j).M).Adj a b) :
      (coxeterGraph Q.M).Adj (g ⟨j,a⟩) (g ⟨j,b⟩) := (chart_adj_iff Q e he.1 hmat j a b).1 h
  have haf (j : Fin r) {a b : (C j).B} (h : (coxeterGraph (C j).M).Adj a b) :
      (coxeterGraph Q.M).Adj (f' ⟨j,a⟩) (f' ⟨j,b⟩) :=
    dgAdj_transporter Q L f hf z hz (hag j h)
  have hDL (a) (ha : a ∈ L) : D a ∈ L := by
    by_contra hno
    have hh := D.injective (houtL (D a) hno)
    exact hno (by rwa [hh])
  let liftD (a : L) : L := ⟨D a.val,hDL a.val a.property⟩
  have hfD (a : L) : D (f a) = f (liftD a) := hsq a (liftD a) rfl
  have hfix (p) : D (f' p) = f' p ↔ D (g p) = g p := by
    change D (f (e p)) = f (e p) ↔ D (e p).val = (e p).val
    rw [hfD,hf.eq_iff]
    exact Subtype.ext_iff
  have hcoverF (i) (hi : D i ≠ i) : ∃ p, f' p = i := by
    have hz : i ∈ Set.range f := Classical.byContradiction (fun h => hi (houtf i h))
    obtain ⟨a,rfl⟩ := hz
    obtain ⟨p,rfl⟩ := he.2 a
    exact ⟨p,rfl⟩
  have hcoverG (i) (hi : D i ≠ i) : ∃ p, g p = i := by
    have hz : i ∈ L := Classical.byContradiction (fun h => hi (houtL i h))
    obtain ⟨p,hh⟩ := he.2 ⟨i,hz⟩
    exact ⟨p,congrArg Subtype.val hh⟩
  apply chart_outside_counts Q F L e he f
  let c := match F with | .S => false | .SR => true
  have hfilter : Finset.univ.filter (InJ Q F) = Finset.univ.filter (fun i => Q.chi.colour i = c) :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [hfilter]
  apply dgTwisted_complement_counts C Q D f' g hf' hg haf hag hfix hcoverF hcoverG (c := c)
  intro j hx
  obtain ⟨x,hx⟩ := hx
  obtain ⟨d,hi,hc,ha,hdg⟩ := chart_stable_at_fixed Q L e he hmat hcol hcross D hcolD dAdj hdd hDL j x
    ((hfix ⟨j,x⟩).1 hx)
  let q := fun a : (C j).B => (e ⟨j,a⟩).val
  let S := Finset.univ.image q
  obtain ⟨hS,hsep⟩ := chart_fiber_separated Q L e he.2 hcross j
  have hstay (v) (hv : v ∈ S) : D v ∈ S := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨d a,Finset.mem_univ _,(hdg a).symm⟩
  have even := even_twisted_stable Q u L S hS hsep D hstay k hk hu hp hm
  change Even (Finset.univ.image q).card at even
  rw [Finset.card_image_of_injective _ (chart_fiber_inj Q e he.1 j),Finset.card_univ] at even
  exact ⟨even,d,hi,hc,ha,fun i => hsq _ _ (hdg i)⟩

namespace Extreme

open U04Aux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

theorem square_fixed {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u 1)
    {x : CPFVtx Q.B} (hx : x ∈ σ.biUnion AtomOf.val) :
    grp Q u (grp Q u x.pt) = x.pt := by
  classical
  have hcpf := U04Aux.cpf_union Q F u hσ
  have hV := F16.cpf_face_subset_verts Q.cs Q.chi _ hcpf hx
  have hy := U04Aux.partner_mem Q F u hσ hx
  have hyy := U04Aux.partner_mem Q F u hσ hy
  have h2 := U04Aux.untwisted_twice Q F u hV
  have hre := congrArg CPFVtx.root h2
  have he := F16.cpf_root_injOn Q.cs Q.chi _ hcpf _ hyy x hx hre
  exact congrArg CPFVtx.pt (h2.symm.trans he)

theorem points_in_minus {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u 1)
    (hf : FixTriv Q u 1 1) {x : CPFVtx Q.B} (hx : x ∈ σ.biUnion AtomOf.val) :
    grp Q u x.pt = -x.pt := by
  have h2 := square_fixed Q F u hσ hx
  have hz := hf (grp Q u x.pt + x.pt) (by
    change grp Q u (Finsupp.mapDomain id _) = _
    rw [Finsupp.mapDomain_id,map_add,h2,one_smul,add_comm])
  exact eq_neg_of_add_eq_zero_left hz

theorem points_in_plus {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u 1)
    (hf : FixTriv Q u 1 (-1)) {x : CPFVtx Q.B} (hx : x ∈ σ.biUnion AtomOf.val) :
    grp Q u x.pt = x.pt := by
  have h2 := square_fixed Q F u hσ hx
  apply sub_eq_zero.mp
  exact hf _ (by
    change grp Q u (Finsupp.mapDomain id _) = _
    rw [Finsupp.mapDomain_id,map_sub,h2,neg_one_smul,neg_sub])

theorem sheet_of_face {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u 1) :
    ∃ w : Q.G, InSheet Q w σ := by
  classical
  obtain ⟨f,hf,w,hw⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).mp (U04Aux.cpf_union Q F u hσ)
  refine ⟨w,fun a ha x hx => ?_⟩
  obtain ⟨r,hr,heq⟩ := (hw x).mp (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)
  rw [← heq]
  rfl

theorem point_ne_zero {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u 1)
    {x : CPFVtx Q.B} (hx : x ∈ σ.biUnion AtomOf.val) : x.pt ≠ 0 := by
  classical
  obtain ⟨w,hw⟩ := sheet_of_face Q F u hσ
  have hs := U04Aux.sheet_at Q hw hx
  have hcpf := U04Aux.cpf_union Q F u hσ
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hcpf hx
  intro hzero
  rw [hzero] at hs
  have hxv : xv Q.chi x.root = 0 := by
    have ht := congrArg (grp Q w⁻¹) hs.symm
    simpa only [grp,F16.Glue.geometricRepresentation_inv_apply_apply,map_zero] using ht
  have hh := F44.Bridge.xv_sub Q.cs Q.chi x.root
  rw [hxv,map_zero,sub_zero] at hh
  rcases (F44.Bridge.mem_aPos Q.cs _).1 ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).1 hv).1 with hp | ⟨i,hi⟩
  · exact F16.Glue.root_ne_zero Q.cs hp.1 hh.symm
  · have he := congrArg (fun r : Q.B →₀ ℝ => r i) (hh.trans hi)
    simp only [Finsupp.zero_apply,Finsupp.neg_apply,F16.Glue.simpleRoot_apply_self] at he
    norm_num at he

/-- Under triviality of the plus eigenspace every atom consists of a single fixed vertex. -/
theorem plus_trivial_fix_vertex (hp : FixTriv Q u 1 1) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ piece Q (some F) u 1) {x : CPFVtx Q.B} (hx : x ∈ σ.biUnion AtomOf.val) :
    pieceT Q (some F) u 1 x = x := by
  classical
  let T := pieceT Q (some F) u 1
  have hcpf := U04Aux.cpf_union Q F u hs
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hcpf hx
  have hy := U04Aux.partner_mem Q F u hs hx
  obtain ⟨w,hw⟩ := sheet_of_face Q F u hs
  have hxsh := U04Aux.sheet_at Q hw hx
  have hysh := U04Aux.sheet_at Q hw hy
  by_cases hN : ∃ i, InJ Q F i ∧ x.root = -simpleRoot i
  · obtain ⟨i,hi,hr⟩ := hN
    exact F16.cpf_root_injOn Q.cs Q.chi _ hcpf _ hy x hx (U04Aux.fixed_N_label Q F u i hi x hr)
  · have he := (U04Aux.B_partner Q F u x hv hN).1
    rw [points_in_minus Q F u hs hp hx,neg_neg] at he
    have hxv := (F16.Glue.geometricRepresentation_apply_injective Q.cs w)
      (hysh.symm.trans (he.trans hxsh))
    have hr := F44.Bridge.xv_sub Q.cs Q.chi (T x).root
    rw [show xv Q.chi (T x).root = xv Q.chi x.root from hxv, F44.Bridge.xv_sub] at hr
    exact F16.cpf_root_injOn Q.cs Q.chi _ hcpf _ hy x hx hr.symm

/-- When the minus eigenspace is trivial, each vertex has an exceptional negative label. -/
theorem minus_trivial_negative (hm : FixTriv Q u 1 (-1)) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ piece Q (some F) u 1) {x : CPFVtx Q.B} (hx : x ∈ σ.biUnion AtomOf.val) :
    ∃ i, InJ Q F i ∧ x.root = -simpleRoot i := by
  classical
  by_contra hN
  have hcpf := U04Aux.cpf_union Q F u hs
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hcpf hx
  have hy := U04Aux.partner_mem Q F u hs hx
  obtain ⟨w,hw⟩ := sheet_of_face Q F u hs
  have hxsh := U04Aux.sheet_at Q hw hx
  have hysh := U04Aux.sheet_at Q hw hy
  have hpt := (U04Aux.B_partner Q F u x hv hN).1
  have hfix := points_in_plus Q F u hs hm hx
  rw [hfix,hysh,hxsh,← map_neg] at hpt
  have hxv := (F16.Glue.geometricRepresentation_apply_injective Q.cs w) hpt
  have hroot : (pieceT Q (some F) u 1 x).root = -x.root := by
    rw [← F44.Bridge.xv_sub Q.cs Q.chi (pieceT Q (some F) u 1 x).root,hxv,map_neg,neg_sub_neg]
    exact (neg_sub _ _).symm.trans (congrArg Neg.neg (F44.Bridge.xv_sub Q.cs Q.chi x.root))
  apply U04Aux.no_antipodes Q (U04Aux.labels_face Q hcpf) (Finset.mem_image_of_mem _ hx)
  rw [← hroot]
  exact Finset.mem_image_of_mem _ hy

theorem negative_singleton_face (i : Q.B) (hi : InJ Q F i) (g : Q.G)
    (hfix : grp Q u (grp Q g (xv Q.chi (-simpleRoot i))) = grp Q g (xv Q.chi (-simpleRoot i))) :
    let x : CPFVtx Q.B := ⟨-simpleRoot i,grp Q g (xv Q.chi (-simpleRoot i))⟩
    ({⟨{x}⟩} : Finset (AtomOf (CPFVtx Q.B))) ∈ piece Q (some F) u 1 := by
  classical
  let x : CPFVtx Q.B := ⟨-simpleRoot i,grp Q g (xv Q.chi (-simpleRoot i))⟩
  have hv : x ∈ verts (cpf Q.cs Q.chi) := (F44.Vert.mem_verts_cpf Q.cs Q.chi x).2
    ⟨F44.Vert.neg_simpleRoot_mem_aPos Q.cs i,g,rfl⟩
  have hc : {x} ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hv).2
  have he : pieceT Q (some F) u 1 x = x := by
    have hN : U04Aux.negLabel Q F x.root := ⟨i,hi,rfl⟩
    have h := (U04Aux.vertex_formula Q F u x hv).2
    rw [if_pos hN] at h
    exact congrArg₂ CPFVtx.mk (U04Aux.fixed_N_label Q F u i hi x rfl) (h.trans hfix)
  have hat : {x} ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) := by
    refine Finset.mem_filter.mpr ⟨hc,Finset.singleton_nonempty _,by simp [he],?_⟩
    intro t _ ht hn _
    obtain ⟨a,ha⟩ := hn
    exact Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (ht ha)) ▸ ha))
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨{x},hat,rfl⟩)),?_⟩
  simpa using hc

theorem first_min_one (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (he : ¬ ∃ w, tb w < tb b) : z = 1 := by
  have hzero : kap Q L (cw Q)⁻¹ ≤ 0 := Nat.sInf_le ⟨1,(parabolic Q.cs ↑L).one_mem,by simp⟩
  by_contra hn
  have hp : 0 < Q.cs.length z := Nat.pos_of_ne_zero (mt Q.cs.length_eq_zero_iff.mp hn)
  exact he ⟨_,ho.2 _ _ ((hzero.trans_lt hp).trans_eq hz.2)⟩

noncomputable def rootF (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  (Fx Q.chi F ⟨a,0⟩).root

theorem rootF_on (x : CPFVtx Q.B) : rootF Q F x.root = (Fx Q.chi F x).root := by
  cases F <;> rfl

theorem rootF_aut {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    rootF Q F a ∈ aPos Q.cs ∧ rootF Q F (rootF Q F a) = a := by
  let x : CPFVtx Q.B := ⟨a,xv Q.chi a⟩
  have hx : x ∈ verts (cpf Q.cs Q.chi) := (F44.Vert.mem_verts_cpf Q.cs Q.chi _).2
    ⟨ha,1,by simp [x]⟩
  have hy := (F44.jvtgt Q F).1.1.mapsTo hx
  change rootF Q F x.root ∈ aPos Q.cs ∧ rootF Q F (rootF Q F x.root) = x.root
  rw [rootF_on,rootF_on]
  exact ⟨((F44.Vert.mem_verts_cpf Q.cs Q.chi _).1 hy).1,congrArg CPFVtx.root ((F44.jvtgt Q F).2.2 x hx)⟩

theorem iterate_levels (i : ℕ) (hi : i < Q.chi.order+2) (n : ℕ) :
    (Rphi Q.chi)^[n] '' lev Q.chi i = lev Q.chi ((i+2*n)%(Q.chi.order+2)) := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ n ih =>
    rw [Function.iterate_succ',Function.comp_def,← Set.image_image (Rphi Q.chi) ((Rphi Q.chi)^[n]),ih]
    have hh := (F44.levels_L1 Q).2.2 ((i+2*n)%(Q.chi.order+2))
      (show (i+2*n)%(Q.chi.order+2) ≤ Q.chi.order+1 by
        have h := Nat.mod_lt (i+2*n) (show 0 < Q.chi.order+2 by omega)
        omega)
    rw [hh,Nat.mod_add_mod,Nat.mul_succ,Nat.add_assoc]

theorem rphi_closed {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    Rphi Q.chi a ∈ aPos Q.cs := by
  obtain ⟨i,⟨hi,hle⟩,_⟩ := (F44.levels_L1 Q).2.1 a ha
  have hr := (F44.levels_L1 Q).2.2 i hi
  have hx := Set.mem_image_of_mem (Rphi Q.chi) hle
  rw [hr] at hx
  apply (F44.levels_L1 Q).1 _ _ hx
  have := Nat.mod_lt (i+2) (show 0 < Q.chi.order+2 by omega)
  omega

theorem rootF_reverse {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    Rphi Q.chi (rootF Q F (Rphi Q.chi a)) = rootF Q F a := by
  have h (x : Q.B →₀ ℝ) (hx : x ∈ aPos Q.cs) : rootF Q .S (rootF Q .SR x) = Rphi Q.chi x :=
    (rootF_aut Q .S (rphi_closed Q hx)).2
  rw [← h _ (rootF_aut Q F (rphi_closed Q ha)).1,← h _ ha]
  cases F with
  | S =>
    rw [(rootF_aut Q .S (rootF_aut Q .SR ha).1).2,(rootF_aut Q .SR ha).2]
  | SR =>
    rw [(rootF_aut Q .SR (rootF_aut Q .S (rootF_aut Q .SR ha).1).1).2,
      (rootF_aut Q .S (rootF_aut Q .SR ha).1).2]

theorem iter_closed {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (n : ℕ) :
    (Rphi Q.chi)^[n] a ∈ aPos Q.cs := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact rphi_closed Q ih

theorem rootF_reverse_iter {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (n : ℕ) :
    (Rphi Q.chi)^[n] (rootF Q F ((Rphi Q.chi)^[n] a)) = rootF Q F a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      _ = (Rphi Q.chi)^[n] (Rphi Q.chi (rootF Q F ((Rphi Q.chi)^[n+1] a))) := Function.iterate_succ_apply _ _ _
      _ = (Rphi Q.chi)^[n] (rootF Q F ((Rphi Q.chi)^[n] a)) := by
        rw [Function.iterate_succ_apply',rootF_reverse Q F (iter_closed Q ha n)]
      _ = _ := ih

theorem negBase (F : Refl) : ∃ k < Q.chi.order+2,
    ∀ a ∈ lev Q.chi k, (∃ i, InJ Q F i ∧ a = -simpleRoot i) ∧ rootF Q F a = a := by
  classical
  cases F with
  | S =>
    refine ⟨0,by omega,fun a ha => ?_⟩
    obtain ⟨i,hi,hr⟩ : ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i := by simpa [lev] using ha
    refine ⟨⟨i,hi,hr⟩,?_⟩
    change Sphi Q.chi a = a
    rw [Sphi,if_pos ⟨i,hi,hr⟩]
  | SR =>
    refine ⟨Q.chi.order+1,by omega,fun a ha => ?_⟩
    rw [(F44.top_levels Q.cs Q.chi (F44.levels_L1 Q)).2] at ha
    obtain ⟨i,hi,hr⟩ := ha
    refine ⟨⟨i,hi,hr⟩,?_⟩
    let x : CPFVtx Q.B := ⟨a,0⟩
    have h := U04Aux.fixed_N_label Q .SR (1:Q.G) i hi x hr
    have hδ : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
    change (Fx Q.chi .SR (act Q.cs 1 (dact 1 x))).root = x.root at h
    rw [hδ,← rootF_on] at h
    exact h

theorem two_surjective_residue {k i d : ℕ} (hd : Odd d) (hk : k < d) (hi : i < d) :
    ∃ n, (k+2*n)%d = i := by
  obtain ⟨m,hm⟩ := hd
  let a := i+(d-k)
  refine ⟨(m+1)*a,?_⟩
  have he : k+2*((m+1)*a) = i+(a+1)*d := by
    calc k+2*((m+1)*a) = k+a+d*a := by rw [hm]; ring
         _ = i+(a+1)*d := by
           have hh : k+a = i+d := by dsimp [a]; omega
           rw [hh]; ring
  rw [he]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hi]

theorem two_torsion_residue {k n d : ℕ} (hd : Odd d) (hk : k < d)
    (he : (k+2*n+2*n)%d = k) : (k+2*n)%d = k := by
  obtain ⟨m,hm⟩ := hd
  let q := (k+2*n+2*n)/d
  have hdiv : 2*n+2*n = d*q := by
    have hh := Nat.mod_add_div (k+2*n+2*n) d
    rw [he] at hh
    dsimp [q]
    omega
  have hpar : 2*n+2*n=2*(m*q)+q := by
    calc _ = d*q := hdiv
         _ = _ := by rw [hm]; ring
  have hq : q = 2*(q/2) := by omega
  have heq : 2*n=d*(q/2) := by
    have hh : d*q=2*(d*(q/2)) := calc
      d*q = d*(2*(q/2)) := congrArg (fun k=>d*k) hq
      _ = _ := by ring
    omega
  rw [heq]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hk]

theorem odd_order_fixed_label (hod : Odd Q.chi.order) {r : Q.B →₀ ℝ} (hr : r ∈ aPos Q.cs)
    (hF : rootF Q F r = r) : ∃ i, InJ Q F i ∧ r = -simpleRoot i := by
  let d := Q.chi.order+2
  have hodd : Odd d := by obtain ⟨m,hm⟩ := hod; exact ⟨m+1,by dsimp [d]; omega⟩
  obtain ⟨k,hk,hkF⟩ := negBase Q F
  obtain ⟨i,⟨hi,hri⟩,hui⟩ := (F44.levels_L1 Q).2.1 r hr
  obtain ⟨n,hn⟩ := two_surjective_residue hodd hk (show i<d by dsimp [d]; omega)
  rw [← hn,← iterate_levels Q k hk n] at hri
  obtain ⟨a,ha,har⟩ := hri
  have hap := (F44.levels_L1 Q).1 k (by omega) ha
  have hrev := rootF_reverse_iter Q F hap n
  rw [har,hF,(hkF a ha).2] at hrev
  have hlevi : r ∈ lev Q.chi i := by
    rw [← hn,← iterate_levels Q k hk n]
    exact ⟨a,ha,har⟩
  have hlev := Set.mem_image_of_mem ((Rphi Q.chi)^[n]) hlevi
  rw [iterate_levels Q i (by omega) n,hrev] at hlev
  have hu := ((F44.levels_L1 Q).2.1 a hap).unique
    (show k ≤ Q.chi.order+1 ∧ _ from ⟨by omega,ha⟩)
    (show (i+2*n)%d ≤ Q.chi.order+1 ∧ _ from
      ⟨by have hh := Nat.mod_lt (i+2*n) (show 0<d by dsimp [d]; omega); dsimp [d] at *; omega,hlev⟩)
  have hh : (k+2*n+2*n)%d = k := by rw [← Nat.mod_add_mod,hn,← hu]
  have hki := two_torsion_residue hodd hk hh
  rw [hn] at hki
  rw [hki] at hlevi
  exact (hkF r hlevi).1

/-- With odd Coxeter number a fixed-point-free element has no reflection-piece vertices. -/
theorem odd_order_plus_empty (hod : Odd Q.chi.order) (hp : FixTriv Q u 1 1) :
    piece Q (some F) u 1 = {∅} := by
  classical
  ext σ
  rw [Finset.mem_singleton]
  refine ⟨fun hs => ?_,fun h => h ▸ (U04Aux.piece_complex Q F u 1).1⟩
  by_contra hn
  obtain ⟨A,hA⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hA)
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp ht).2.1
  have hxu : x ∈ σ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A,hA,(congrArg AtomOf.val he) ▸ hx⟩
  have hcpf := U04Aux.cpf_union Q F u hs
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hcpf hxu
  have htfix := plus_trivial_fix_vertex Q F u hp hs hxu
  have hF : rootF Q F x.root = x.root := by
    have hδ : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
    have h := congrArg CPFVtx.root htfix
    change (Fx Q.chi F (act Q.cs u (dact 1 x))).root = x.root at h
    rw [hδ,← rootF_on] at h
    exact h
  obtain ⟨i,hi,hxroot⟩ := odd_order_fixed_label Q F hod ((F44.Vert.mem_verts_cpf Q.cs Q.chi _).1 hv).1 hF
  have hN : U04Aux.negLabel Q F x.root := ⟨i,hi,hxroot⟩
  have hpt := (U04Aux.vertex_formula Q F u x hv).2
  rw [if_pos hN,htfix] at hpt
  exact point_ne_zero Q F u hs hxu (hp _ (by
    change grp Q u (Finsupp.mapDomain id _) = _
    rw [Finsupp.mapDomain_id,one_smul]
    exact hpt.symm))

theorem root_norm_of_aPos {r : Q.B →₀ ℝ} (hr : r ∈ aPos Q.cs) :
    F16.CoxeterMatrix.geometricForm Q.M r r = 1 := by
  rcases (F44.Bridge.mem_aPos Q.cs r).1 hr with hp | ⟨i,rfl⟩
  · obtain ⟨w,i,rfl⟩ := hp.1
    rw [F16.Glue.geometricForm_geometricRepresentation,F16.Glue.geometricForm_simpleRoot_self]
  · simp only [map_neg,LinearMap.neg_apply,neg_neg,F16.Glue.geometricForm_simpleRoot_self]

theorem cone_vanish {V : Type} [LinearOrder V] (S : Finset V) (X : Finset (Finset V)) (hX : IsComplex X)
    (hS : ∀ s∈X, s ⊆ S) (p : S) (hins : ∀ s∈X, insert p.val s ∈ X) : U04Aux.Acyclic X := by
  classical
  letI : DecidableEq (↥S) := LinearOrder.toDecidableEq
  let D := U04Aux.restrictFaces S X
  let a := Function.Embedding.subtype (fun x => x ∈ S)
  have hm (s : Finset S) : s ∈ D ↔ s.map a ∈ X := U04Aux.mem_restrictFaces hS s
  have hD : IsComplex D :=
    ⟨(hm ∅).2 (by simpa using hX.1),fun s hs t ht => (hm t).2 (hX.2 _ ((hm s).1 hs) _ (Finset.map_subset_map.mpr ht))⟩
  have hi (s : Finset S) (hs : s∈D) : insert p s ∈ D := by
    apply (hm _).2
    rw [Finset.map_insert]
    exact hins _ ((hm _).1 hs)
  let O := D.filter (fun s => p ∉ s)
  have ho : IsComplex O := ⟨Finset.mem_filter.mpr ⟨hD.1,Finset.notMem_empty _⟩,
    fun s hs t ht => Finset.mem_filter.mpr ⟨hD.2 _ (Finset.mem_filter.mp hs).1 _ ht,
      fun hp => (Finset.mem_filter.mp hs).2 (ht hp)⟩⟩
  have he : D = U04Aux.coneFaces p O := by
    ext s
    rw [U04Aux.cone_mem,Finset.mem_filter]
    refine ⟨fun h => ⟨hD.2 _ h _ (Finset.erase_subset _ _),Finset.notMem_erase _ _⟩,fun h => ?_⟩
    by_cases hp : p ∈ s
    · simpa only [Finset.insert_erase hp] using hi _ h.1
    · simpa only [Finset.erase_eq_of_notMem hp] using h.1
  have hvan : U04Aux.Acyclic D := by
    rw [he]
    exact U04Aux.cone_acyclic p O ho (fun s hs => (Finset.mem_filter.mp hs).2)
  have e := F11.Iso.homIso_push (OrderEmbedding.subtype (fun v => v ∈ S)) (U04Aux.restrictFaces S X)
  rw [U04Aux.push_restrictFaces hS] at e
  intro i
  haveI := hvan i
  exact (Classical.choice (e.2 i)).injective.subsingleton

theorem face_range_vanish {V : Type} [LinearOrder V] (Y : Finset (Finset V)) (i : ℤ)
    (hgap : ∀ s∈Y, (s.card : ℤ) ≠ i+1) : Subsingleton (homology Y i) := by
  haveI : IsEmpty (faces Y i) := ⟨fun ⟨s,hs⟩ => (hgap _ (Finset.mem_filter.mp hs).1) (Finset.mem_filter.mp hs).2⟩
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  apply Subtype.ext
  funext x
  exact isEmptyElim x

/-- The new faces of a shelling interval have vanishing augmented homology below the size of its maximal simplex minus one. -/
theorem interval_lower {V : Type} [LinearOrder V] (I A : Finset V) (Y : Finset (Finset V))
    (hY : ∀ s, s ∈ Y ↔ I ⊆ s ∧ s ⊆ A) (i : ℤ) (hi : A ⊆ I → i < (A.card:ℤ)-1) : Subsingleton (homology Y i) := by
  classical
  have hX : IsComplex A.powerset :=
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),fun s hs t ht => Finset.mem_powerset.mpr (ht.trans (Finset.mem_powerset.mp hs))⟩
  by_cases htop : A ⊆ I
  · apply face_range_vanish
    intro s hs hcard
    have he := Finset.Subset.antisymm ((hY s).1 hs).2 (htop.trans ((hY s).1 hs).1)
    rw [he] at hcard
    have := hi htop
    omega
  obtain ⟨p,hpA,hpI⟩ := Finset.not_subset.mp htop
  have hv := cone_vanish A A.powerset hX (fun s hs => Finset.mem_powerset.mp hs) ⟨p,hpA⟩
    (fun s hs => Finset.mem_powerset.mpr (Finset.insert_subset hpA (Finset.mem_powerset.mp hs)))
  by_cases hI : I=∅
  · have he : Y=A.powerset := by ext s; rw [hY,Finset.mem_powerset,hI]; simp
    rw [he]
    exact hv i
  let O := A.powerset.filter (fun s => ¬ I ⊆ s)
  have hO : IsComplex O := by
    refine ⟨Finset.mem_filter.mpr ⟨hX.1,fun h => hI (Finset.Subset.antisymm h (Finset.empty_subset _))⟩,?_⟩
    intro s hs t ht
    exact Finset.mem_filter.mpr ⟨hX.2 _ (Finset.mem_filter.mp hs).1 _ ht,
      fun h => (Finset.mem_filter.mp hs).2 (h.trans ht)⟩
  have hvO := cone_vanish A O hO (fun s hs => Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) ⟨p,hpA⟩ (by
    intro s hs
    obtain ⟨hsub,hmiss⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hpA (Finset.mem_powerset.mp hsub)),?_⟩
    intro h
    apply hmiss
    intro q hq
    rcases Finset.mem_insert.mp (h hq) with he | hs
    · exact False.elim (hpI (by simpa only [he] using hq))
    · exact hs)
  have he : Y=A.powerset \ O := by
    ext s
    rw [hY]
    simp only [O,Finset.mem_sdiff,Finset.mem_powerset,Finset.mem_filter]
    tauto
  rw [he]
  exact (U04Aux.rel_vanish_acyclic hX hO (Finset.filter_subset _ _) hvO i).1 (hv i)

/-- Successive lower-vanishing relative steps imply lower vanishing of their union, including a void initial filtration stage. -/
theorem filtration_lower {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (d : ℤ)
    (S : ℕ → Finset (Finset V)) (n : ℕ) (hfinal : S n = Δ) (hzero : S 0=∅)
    (hcx : ∀ k, S k = ∅ ∨ IsComplex (S k)) (hle : ∀ k, S k ⊆ S (k+1))
    (hstep : ∀ k < n, ∀ i < d, Subsingleton (homology (S (k+1) \ S k) i))
    (i : ℤ) (hi : i < d) : Subsingleton (homology Δ i) := by
  classical
  suffices h : ∀ k ≤ n, Subsingleton (homology (S k) i) by rw [← hfinal]; exact h n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    rw [hzero]
    exact face_range_vanish _ i (fun _ h => (Finset.notMem_empty _ h).elim)
  | succ k ih =>
    intro hk
    rcases hcx k with h0 | hc
    · simpa only [h0,Finset.sdiff_empty] using hstep k (by omega) i hi
    rcases hcx (k+1) with h0 | hc'
    · rw [h0]
      exact face_range_vanish _ i (fun _ h => (Finset.notMem_empty _ h).elim)
    haveI := ih (by omega)
    haveI : Subsingleton (F6.relHomology (S (k+1)) (S k) i) := hstep k (by omega) i hi
    apply (F6.vanish_iff_conn _ _ hc hc' (hle k) i).2
    exact ⟨fun x => ⟨0,Subsingleton.elim _ _⟩,fun x y _ => Subsingleton.elim x y⟩

theorem all_atoms_negative (hm : FixTriv Q u 1 (-1)) {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ piece Q (some F) u 1) {a : AtomOf (CPFVtx Q.B)} (ha : a∈σ) : IsNAtom Q F a := by
  classical
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 ha)
  refine ⟨(congrArg AtomOf.val he) ▸ (Finset.mem_filter.mp ht).2.1,fun x hx => ?_⟩
  exact minus_trivial_negative Q F u hm hs (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)

theorem minus_block_simplex (hnf : IsNF Q L u 1) (hm : FixTriv Q u 1 (-1)) :
    Ublk Q F u 1 L b = (Ablk Q F u 1 L b).powerset := by
  classical
  ext σ
  constructor
  · intro hs
    apply Finset.mem_powerset.mpr
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ,hs,ha⟩,all_atoms_negative Q F u hm (Finset.mem_filter.mp hs).1 ha⟩
  · intro hs
    have hA := U04Aux.adjoin_negative Q F u L b hnf (U04Aux.empty_in_block Q F u L b)
    rw [Finset.union_empty] at hA
    exact U04Aux.block_down Q F u L b hA (Finset.mem_powerset.mp hs)

theorem form_neg_coord (r : Q.B →₀ ℝ) (i : Q.B) :
    U04Aux.form Q r (lam Q (-simpleRoot i)) =
      r i * (if Q.chi.colour i then -(1/2:ℝ) else 1/2) := by
  change F8.CoxeterMatrix.geometricForm Q.M r (lam Q _) = _
  rw [F8.CH.form_eq_sum,Finset.sum_eq_single i]
  · rw [show F8.CoxeterMatrix.geometricForm Q.M (F8.simpleRoot i) (lam Q (-simpleRoot i)) = _ from
      U04Aux.form_label Q (-simpleRoot i) i,Finsupp.neg_apply,F16.Glue.simpleRoot_apply_self]
    cases Q.chi.colour i <;> norm_num
  · intro j _ hji
    rw [show F8.CoxeterMatrix.geometricForm Q.M (F8.simpleRoot j) (lam Q (-simpleRoot i)) = _ from
      U04Aux.form_label Q (-simpleRoot i) j]
    simp [simpleRoot, hji, Ne.symm hji]
  · intro hn; exact mul_eq_zero.mpr (Or.inl (Finsupp.notMem_support_iff.mp hn))

/-- On a face of negative singleton atoms, newness is precisely coverage of the right descents. -/
theorem all_negative_new (hn : FixTriv Q u 1 (-1)) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Ublk Q F u 1 L b) :
    σ ∉ Kbefore Q F u 1 L tb b ↔ ∀ k, DR Q z k → ∃ a∈σ, HasType Q a k := by
  classical
  constructor
  · intro hnew k hk
    by_contra hmiss
    apply hnew
    apply U04Aux.old_of_missing_coordinate Q F u L tb b z hs ho hz k hk
    intro a ha x hx
    obtain ⟨j,_,he⟩ := (all_atoms_negative Q F u hn (Finset.mem_filter.mp hs).1 ha).2 x hx
    have hj : j ≠ k := fun hh => hmiss ⟨a,ha,x,hx,hh ▸ he⟩
    simp [he,simpleRoot,hj,Ne.symm hj]
  · intro hcover
    obtain ⟨E,hdom,hE⟩ := U04Aux.parabolic_vector Q L
    apply (U04Aux.new_iff_chamber Q F u L tb b z ho hz hs E hdom hE).2
    intro r hr hort
    change 0 ≤ F8.CoxeterMatrix.geometricForm Q.M r _
    rw [F8.CH.form_eq_sum]
    apply Finset.sum_nonneg
    intro k _
    by_cases hk : DR Q z k
    · obtain ⟨a,ha,x,hx,hroot⟩ := hcover k hk
      have hzr := hort (lam Q x.root) (Submodule.subset_span (show lam Q x.root ∈
        {y | ∃ a ∈ σ, ∃ p ∈ a.val, lam Q p.root = y} from ⟨a,ha,x,hx,rfl⟩))
      rw [hroot,form_neg_coord] at hzr
      rcases mul_eq_zero.mp hzr with hzero | hbad
      · simp [hzero]
      · cases hc : Q.chi.colour k <;> simp [hc] at hbad
    · apply mul_nonneg (hr.2 k)
      have hpos := U04Aux.positive_of_min_length Q z k (le_of_not_gt hk)
      have hmov := U04Aux.form_move Q z⁻¹ (simpleRoot k) E
      rw [inv_inv] at hmov
      exact hmov ▸ U04Aux.form_nonneg Q hpos hdom

theorem unique_negative_type (hnf : IsNF Q L u 1) {a a' : AtomOf (CPFVtx Q.B)}
    (ha : a∈Ablk Q F u 1 L b) (ha' : a'∈Ablk Q F u 1 L b) {k : Q.B}
    (ht : HasType Q a k) (ht' : HasType Q a' k) : a=a' := by
  obtain ⟨x,hx,hxr⟩ := ht
  obtain ⟨y,hy,hyr⟩ := ht'
  have hs := U04Aux.common_sheet_of_fixed_N Q F u L b hnf
    (U04Aux.fixed_N_of_vertex_formula Q F u L b (U04Aux.N_point Q F u L b))
  have hp := hs a ha x hx
  have hp' := hs a' ha' y hy
  have hxy : x=y := by
    cases x
    cases y
    exact congrArg₂ CPFVtx.mk (hxr.trans hyr.symm) (hp.trans ((congrArg (fun r => grp Q b (xv Q.chi r)) (hxr.trans hyr.symm)).trans hp'.symm))
  have he : a.val=a'.val := by rw [U04Aux.negative_singleton Q F u L b hnf ha x hx,
    U04Aux.negative_singleton Q F u L b hnf ha' y hy,hxy]
  cases a
  cases a'
  exact congrArg AtomOf.mk he

/-- In a minus-trivial member every block either contributes nothing or one Boolean interval of faces. -/
theorem minus_interval (hnf : IsNF Q L u 1) (hn : FixTriv Q u 1 (-1)) (ho : IsBlockOrder Q L tb)
    (hz : IsBlockMin Q L b z) :
    let U := Ublk Q F u 1 L b
    let O := Oblk Q F u 1 L tb b
    let A := Ablk Q F u 1 L b
    U \ O = ∅ ∨ ∀ σ, σ ∈ U \ O ↔ Rblk Q F u 1 L b z ⊆ σ ∧ σ ⊆ A := by
  classical
  let A := Ablk Q F u 1 L b
  by_cases hall : ∀ k, DR Q z k → ∃ a∈A, HasType Q a k
  · right
    intro σ
    have hU (s) : s ∈ Ublk Q F u 1 L b ↔ s ⊆ A := by rw [minus_block_simplex Q F u L b hnf hn,Finset.mem_powerset]
    constructor
    · intro h
      obtain ⟨hu,ho'⟩ := Finset.mem_sdiff.mp h
      have hnew : σ ∉ Kbefore Q F u 1 L tb b := fun he => ho' (Finset.mem_filter.mpr ⟨hu,he⟩)
      have hcov := (all_negative_new Q F u L tb b z hn ho hz hu).1 hnew
      refine ⟨?_,(hU _).1 hu⟩
      intro a ha
      obtain ⟨hA,k,ht,hk⟩ := Finset.mem_filter.mp ha
      obtain ⟨c,hc,hck⟩ := hcov k hk
      rwa [unique_negative_type Q F u L b hnf hA ((hU _).1 hu hc) ht hck]
    · rintro ⟨hR,hsub⟩
      have hu := (hU _).2 hsub
      refine Finset.mem_sdiff.mpr ⟨hu,fun h => ?_⟩
      apply ((all_negative_new Q F u L tb b z hn ho hz hu).2 ?_) (Finset.mem_filter.mp h).2
      intro k hk
      obtain ⟨a,ha,ht⟩ := hall k hk
      exact ⟨a,hR (Finset.mem_filter.mpr ⟨ha,k,ht,hk⟩),ht⟩
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro σ h
    obtain ⟨hu,ho'⟩ := Finset.mem_sdiff.mp h
    have hnew := (all_negative_new Q F u L tb b z hn ho hz hu).1 (fun he => ho' (Finset.mem_filter.mpr ⟨hu,he⟩))
    rw [minus_block_simplex Q F u L b hnf hn,Finset.mem_powerset] at hu
    exact hall (fun k hk => by obtain ⟨a,ha,hT⟩ := hnew k hk; exact ⟨a,hu ha,hT⟩)

theorem face_in_some_block {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ∈piece Q (some F) u 1) :
    ∃ w, σ∈Ublk Q F u 1 L w := by
  classical
  obtain ⟨w,hw⟩ := sheet_of_face Q F u hs
  exact ⟨w,Finset.mem_filter.mpr ⟨hs,1,(parabolic Q.cs ↑L).one_mem,by simpa only [one_mul] using hw⟩⟩

theorem same_block (ho : IsBlockOrder Q L tb) {b w : Q.G} (he : tb w=tb b)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : InBlock Q L w σ) : InBlock Q L b σ := by
  obtain ⟨g,hg,hS⟩ := hs
  have hwb := (ho.1 b w).1 he.symm
  refine ⟨g*(w*b⁻¹),(parabolic Q.cs ↑L).mul_mem hg hwb,?_⟩
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using hS

theorem lower_of_minus_pure_blocks (hnf : IsNF Q L u 1) (hn : FixTriv Q u 1 (-1)) (ho : IsBlockOrder Q L tb)
    (hmax : ∀ b z, IsBlockMin Q L b z → (∀ k, DR Q z k ↔ k ∈ U04Aux.negativeTypes Q F u L b) →
      dim (piece Q (some F) u 1) ≤ ((Ablk Q F u 1 L b).card:ℤ)-1) :
    LowerVanishing (piece Q (some F) u 1) := by
  classical
  letI := Fintype.ofFinite Q.G
  let K := piece Q (some F) u 1
  let S := fun n : ℕ => K.filter (fun s => ∃ w, tb w < n ∧ InBlock Q L w s)
  let T := Finset.univ.sup tb + 1
  have hfin : S T=K := by
    ext s
    refine ⟨fun h => (Finset.mem_filter.mp h).1,fun h => ?_⟩
    obtain ⟨w,hw⟩ := face_in_some_block Q F u L h
    exact Finset.mem_filter.mpr ⟨h,w,Nat.lt_succ_of_le (Finset.le_sup (f:=tb) (Finset.mem_univ w)),(Finset.mem_filter.mp hw).2⟩
  have hz : S 0=∅ := by simp [S]
  have hc (k) : S k = ∅ ∨ IsComplex (S k) := by
    by_cases he : ∃ w, tb w < k
    · obtain ⟨w,hw⟩ := he
      right
      refine ⟨Finset.mem_filter.mpr ⟨(U04Aux.piece_complex Q F u 1).1,w,hw,(Finset.mem_filter.mp
        (U04Aux.empty_in_block Q F u L w)).2⟩,?_⟩
      intro s hs t ht
      obtain ⟨hk,w,hw,hs'⟩ := Finset.mem_filter.mp hs
      have hb := U04Aux.block_down Q F u L w (Finset.mem_filter.mpr ⟨hk,hs'⟩) ht
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,w,hw,(Finset.mem_filter.mp hb).2⟩
    · left
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨_,w,hw,_⟩ := Finset.mem_filter.mp hs
      exact he ⟨w,hw⟩
  have hle (k) : S k ⊆ S (k+1) := by
    intro s hs
    obtain ⟨hk,w,hw,hs⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hk,w,by omega,hs⟩
  apply filtration_lower _ _ S T hfin hz hc hle
  intro k _ i hi
  by_cases he : ∃ b, tb b=k
  · obtain ⟨b, rfl⟩ := he
    obtain ⟨z,hz'⟩ := U04Aux.exists_min_frame Q L b
    have hid : S (tb b+1) \ S (tb b) = Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b := by
      ext s
      constructor
      · intro h
        obtain ⟨hs,hnot⟩ := Finset.mem_sdiff.mp h
        obtain ⟨hK,w,hw,hs⟩ := Finset.mem_filter.mp hs
        have hge : tb b ≤ tb w := by
          by_contra! hlt
          exact hnot (Finset.mem_filter.mpr ⟨hK,w,hlt,hs⟩)
        have huv := Finset.mem_filter.mpr ⟨hK,same_block Q L tb ho (by omega : tb w=tb b) hs⟩
        refine Finset.mem_sdiff.mpr ⟨huv,fun h => hnot ?_⟩
        simpa only [Kbefore,S,K,Finset.mem_filter] using (Finset.mem_filter.mp h).2
      · intro h
        obtain ⟨hu,ho'⟩ := Finset.mem_sdiff.mp h
        obtain ⟨hK,hS⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hK,b,by omega,hS⟩,
          fun h => ho' (Finset.mem_filter.mpr ⟨hu,by simpa only [Kbefore,S,K,Finset.mem_filter] using h⟩)⟩
    rw [hid]
    rcases minus_interval Q F u L tb b z hnf hn ho hz' with hz | hint
    · rw [hz]
      exact face_range_vanish _ i (fun _ h => (Finset.notMem_empty _ h).elim)
    · apply interval_lower _ _ _ hint i
      intro hcrit
      apply hi.trans_le (hmax b z hz' ?_)
      let A := Ablk Q F u 1 L b
      have hnew : A ∈ Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b := (hint A).2 ⟨Finset.filter_subset _ _,Finset.Subset.refl _⟩
      have hA := (Finset.mem_sdiff.mp hnew).1
      intro k
      rw [U04Aux.mem_negativeTypes]
      refine ⟨(all_negative_new Q F u L tb b z hn ho hz' hA).1 (fun h => (Finset.mem_sdiff.mp hnew).2 (Finset.mem_filter.mpr ⟨hA,h⟩)) k,?_⟩
      rintro ⟨a,ha,x,hx,hr⟩
      obtain ⟨_,j,⟨y,hy,hy'⟩,hj⟩ := Finset.mem_filter.mp (hcrit ha)
      rw [U04Aux.negative_singleton Q F u L b hnf ha x hx] at hy
      rw [Finset.mem_singleton.mp hy] at hy'
      exact U04Aux.neg_simple_inj Q (hy'.symm.trans hr) ▸ hj
  · apply face_range_vanish
    intro s hs
    obtain ⟨h,hnot⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨hk,w,hw,hB⟩ := Finset.mem_filter.mp h
    exact (hnot (Finset.mem_filter.mpr ⟨hk,w,lt_of_le_of_ne (by omega) (fun heq => he ⟨w,heq⟩),hB⟩)).elim

namespace HalfTurn

theorem even_word {G : Type*} [Group G] (x y : G) (m : ℕ) :
    F9.altProd x y (2 * m) = (x * y) ^ m := by
  induction m with
  | zero => simp [F9.altProd]
  | succ m ih =>
    rw [Nat.mul_succ, pow_succ']
    change x * (y * F9.altProd x y (2 * m)) = x * y * (x * y) ^ m
    rw [ih, mul_assoc]

def reflIndex : F16.Refl → ℤ
  | .S => 0
  | .SR => -1

/-- Conjugate a reflected word by the integral rotation prescribed by its parity. -/
theorem dihedral_conjugator {G : Type*} [Group G] (r a : G)
    (ha : SemiconjBy a r r⁻¹) (k : ℤ) (F : F16.Refl) :
    ∃ (F' : F16.Refl) (n : ℤ),
      r ^ n * (r ^ reflIndex F' * a) * (r ^ n)⁻¹ = r ^ k * (r ^ reflIndex F * a) := by
  let j := k + reflIndex F
  let n := (j + 1) / 2
  have hex : ∃ F' : F16.Refl, n + reflIndex F' + n = j := by
    by_cases hj : j % 2 = 0
    · refine ⟨.S, ?_⟩
      change (j + 1) / 2 + 0 + (j + 1) / 2 = j
      omega
    · refine ⟨.SR, ?_⟩
      change (j + 1) / 2 + (-1) + (j + 1) / 2 = j
      omega
  obtain ⟨F', hF'⟩ := hex
  refine ⟨F', n, ?_⟩
  have hs : a * (r ^ n)⁻¹ = r ^ n * a := by
    have h := ha.zpow_right (-n)
    change a * r ^ (-n) = r⁻¹ ^ (-n) * a at h
    simpa only [zpow_neg, inv_zpow, inv_inv] using h
  calc
    r ^ n * (r ^ reflIndex F' * a) * (r ^ n)⁻¹ =
        (r ^ n * r ^ reflIndex F') * (a * (r ^ n)⁻¹) := by simp only [mul_assoc]
    _ = r ^ (n + reflIndex F' + n) * a := by rw [hs]; simp only [zpow_add, mul_assoc]
    _ = r ^ k * (r ^ reflIndex F * a) := by rw [hF']; simp only [j, zpow_add, mul_assoc]

/-- The concrete opposition lift used in the half-turn calculation. -/
noncomputable def halfLift {B : Type} (δ : Equiv.Perm B) (x : CPFVtx B) : CPFVtx B :=
  ⟨Finsupp.mapDomain δ x.root, -x.pt⟩

theorem longest_action_of_simples (Q : CoxFactor) (δ : Equiv.Perm Q.B) (w : Q.G)
    (hh : ∀ i, grp Q w (simpleRoot i) = -simpleRoot (δ i)) :
    ∀ y, grp Q w y = -Finsupp.mapDomain δ y := by
  have hlinear : grp Q w = -(dlin Q δ) := by
    ext i j
    simpa [simpleRoot, dlin] using congrArg (fun v : Q.B →₀ ℝ => v j) (hh i)
  intro y
  exact LinearMap.congr_fun hlinear y

section Orbit

variable {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T T' : V → V}

theorem face_subset_verts (hY : IsComplex Y) {s : Finset V} (hs : s ∈ Y) :
    s ⊆ verts Y := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hs, hx⟩,
    hY.2 s hs {x} (Finset.singleton_subset_iff.mpr hx)⟩

theorem mem_atoms_image (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x))
    {s : Finset V} (hs : s ∈ atoms Y T) : s.image e ∈ atoms Y T' := by
  classical
  obtain ⟨hsY, hne, hinv, hmin⟩ := Finset.mem_filter.mp hs
  have image_eq (t : Finset V) (ht : t ∈ Y) :
      (t.image e).image T' = (t.image T).image e := by
    simp only [Finset.image_image]
    exact Finset.image_congr fun x hx => (hT x (face_subset_verts hY ht hx)).symm
  refine Finset.mem_filter.mpr ⟨(he s).2 hsY, hne.image e, (image_eq s hsY).trans ?_, ?_⟩
  · rw [hinv]
  · intro t htY hts htn htinv
    let v := t.image e.symm
    have hv : v.image e = t := by simp [v, Finset.image_image]
    have hvY : v ∈ Y := (he v).mp (by simpa only [hv] using htY)
    have hvs : v ⊆ s := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hts hy)
      simpa using hz
    have hvi : v.image T = v := by
      apply Finset.image_injective e.injective
      rw [← image_eq v hvY, hv, htinv]
    rw [← hv, hmin v hvY hvs (htn.image _) hvi]

noncomputable def onAtom (e : Equiv.Perm V) (a : AtomOf V) : AtomOf V :=
  ⟨a.val.image e⟩

theorem mem_orbit_image (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x))
    {s : Finset (AtomOf V)} (hs : s ∈ orbitC Y T) :
    s.image (onAtom e) ∈ orbitC Y T' := by
  classical
  obtain ⟨hsub, hunion⟩ := Finset.mem_filter.mp hs
  have hsub' := Finset.mem_powerset.mp hsub
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp (hsub' ha)
    exact Finset.mem_map.mpr ⟨_, mem_atoms_image hY e he hT ht, rfl⟩
  · have h : (s.image (onAtom e)).biUnion AtomOf.val = (s.biUnion AtomOf.val).image e := by
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxb
        exact Finset.mem_image.mpr ⟨y, Finset.mem_biUnion.mpr ⟨a, ha, hy⟩, rfl⟩
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.mp hy
        exact Finset.mem_biUnion.mpr ⟨onAtom e a, Finset.mem_image_of_mem _ ha,
          Finset.mem_image_of_mem _ hya⟩
    rw [h]
    exact (he _).2 hunion

theorem orbit_complex (hY : IsComplex Y) (f : V → V) : IsComplex (orbitC Y f) := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨by simp, by simpa using hY.1⟩, ?_⟩
  intro s hs t hts
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hts.trans (Finset.mem_powerset.mp hs₁)),
    hY.2 _ hs₂ _ (by
      intro x hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨a, hts ha, hax⟩)⟩

theorem perm_iso {X Z : Finset (Finset V)} (hX : IsComplex X) (hZ : IsComplex Z)
    (p : Equiv.Perm V) (h : ∀ s : Finset V, s ∈ X ↔ s.image p ∈ Z) : SimpIso X Z := by
  classical
  have hv (x : V) : x ∈ verts X ↔ p x ∈ verts Z := by
    have sing (A : Finset (Finset V)) (a : V) : a ∈ verts A ↔ {a} ∈ A := by
      refine ⟨fun m => (Finset.mem_filter.mp m).2, fun m => Finset.mem_filter.mpr ⟨?_, m⟩⟩
      exact Finset.mem_biUnion.mpr ⟨{a}, m, Finset.mem_singleton_self a⟩
    simpa only [sing, Finset.image_singleton] using h {x}
  let e : verts X ≃ verts Z :=
    { toFun := fun x => ⟨p x, (hv x).mp x.property⟩
      invFun := fun y => ⟨p.symm y, (hv _).mpr (by simpa using y.property)⟩
      left_inv := by intro x; apply Subtype.ext; exact p.symm_apply_apply _
      right_inv := by intro y; apply Subtype.ext; exact p.apply_symm_apply _ }
  refine ⟨e, fun _ hs => face_subset_verts hX hs, fun _ hs => face_subset_verts hZ hs, ?_⟩
  intro s
  rw [h]
  have heq :
      (s.map (Function.Embedding.subtype (· ∈ verts X))).image p =
        (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Z)) := by
    simp only [Finset.map_eq_image, Finset.image_image] <;> rfl
  rw [heq]

theorem orbit_conjugacy (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x)) :
    SimpIso (orbitC Y T) (orbitC Y T') := by
  classical
  have back (s : Finset V) : s.image e.symm ∈ Y ↔ s ∈ Y := by
    simpa [Finset.image_image] using (he (s.image e.symm)).symm
  have hback (x : V) (hx : x ∈ verts Y) : e.symm (T' x) = T (e.symm x) := by
    have hs : {x} ∈ Y := (Finset.mem_filter.mp hx).2
    have hs' : {e.symm x} ∈ Y := by simpa using (back _).2 hs
    have hv := face_subset_verts hY hs' (Finset.mem_singleton_self _)
    apply e.injective
    simpa using (hT _ hv).symm
  have inverse (q : Equiv.Perm V) (a : AtomOf V) : onAtom q.symm (onAtom q a) = a := by
    cases a
    simp [onAtom, Finset.image_image]
  let p : Equiv.Perm (AtomOf V) :=
    { toFun := onAtom e
      invFun := onAtom e.symm
      left_inv := inverse e
      right_inv := inverse e.symm }
  apply perm_iso (orbit_complex hY T) (orbit_complex hY T') p
  intro s
  refine ⟨mem_orbit_image hY e he hT, fun h => ?_⟩
  have hh := mem_orbit_image hY e.symm back hback h
  change (s.image p).image p.symm ∈ _ at hh
  simpa [Finset.image_image] using hh

end Orbit

abbrev V (Q : CoxFactor) := CPFVtx Q.B

theorem act_one_v (Q : CoxFactor) (x : V Q) : act Q.cs 1 x = x := by
  cases x
  simp [act]

theorem act_mul_v (Q : CoxFactor) (g h : Q.G) (x : V Q) :
    act Q.cs (g*h) x = act Q.cs g (act Q.cs h x) := by
  simp [act, map_mul]

noncomputable def actPerm (Q : CoxFactor) (g : Q.G) : Equiv.Perm (V Q) where
  toFun := act Q.cs g
  invFun := act Q.cs g⁻¹
  left_inv x := by rw [← act_mul_v, inv_mul_cancel, act_one_v]
  right_inv x := by rw [← act_mul_v, mul_inv_cancel, act_one_v]

open Classical in
noncomputable def refMap (Q : CoxFactor) (F : F16.Refl) (x : V Q) : V Q :=
  if x ∈ verts (cpf Q.cs Q.chi) then Fx Q.chi F x else x

theorem ref_on (Q : CoxFactor) (F : F16.Refl) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    refMap Q F x = Fx Q.chi F x := by simp [refMap, hx]

theorem ref_involution (Q : CoxFactor) (F : F16.Refl) : Function.Involutive (refMap Q F) := by
  intro x
  by_cases hx : x ∈ verts (cpf Q.cs Q.chi)
  · have hy := (F44.jvtgt Q F).1.1.mapsTo hx
    rw [ref_on Q F hx, ref_on Q F hy]
    exact (F44.jvtgt Q F).2.2 _ hx
  · simp [refMap, hx]

noncomputable def refPerm (Q : CoxFactor) (F : F16.Refl) : Equiv.Perm (V Q) where
  toFun := refMap Q F
  invFun := refMap Q F
  left_inv := ref_involution Q F
  right_inv := ref_involution Q F

noncomputable def rotation (Q : CoxFactor) := refPerm Q .S * refPerm Q .SR

theorem ref_commutes (Q : CoxFactor) (F : F16.Refl) (g : Q.G) :
    Commute (refPerm Q F) (actPerm Q g) := by
  ext x
  change refMap Q F (act Q.cs g x) = act Q.cs g (refMap Q F x)
  by_cases hx : x ∈ verts (cpf Q.cs Q.chi)
  · rw [ref_on Q F hx, ref_on Q F (F44.Vert.act_mem_verts Q.cs Q.chi g hx)]
    exact (F44.jvtgt Q F).2.1 g x hx
  · have hy : act Q.cs g x ∉ verts (cpf Q.cs Q.chi) := by
      intro hy
      apply hx
      have h := F44.Vert.act_mem_verts Q.cs Q.chi g⁻¹ hy
      rwa [← act_mul_v, inv_mul_cancel, act_one_v] at h
    simp [refMap, hx, hy]

theorem rot_on (Q : CoxFactor) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    rotation Q x = Rx Q.chi x := by
  have hroot := (F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx
  have hy : Rx Q.chi x ∈ verts (cpf Q.cs Q.chi) := by
    apply (F44.Vert.mem_verts_cpf Q.cs Q.chi _).mpr
    exact ⟨(F44.Bridge.rphi_bijOn Q.cs Q.chi).mapsTo hroot.1, _, rfl⟩
  change refMap Q .S (refMap Q .SR x) = _
  rw [ref_on Q .SR hx, ref_on Q .S ((F44.jvtgt Q .SR).1.1.mapsTo hx)]
  exact (F44.jvtgt Q .S).2.2 _ hy

theorem rot_mem (Q : CoxFactor) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    rotation Q x ∈ verts (cpf Q.cs Q.chi) := by
  change refMap Q .S (refMap Q .SR x) ∈ _
  rw [ref_on Q .SR hx, ref_on Q .S ((F44.jvtgt Q .SR).1.1.mapsTo hx)]
  exact (F44.jvtgt Q .S).1.1.mapsTo ((F44.jvtgt Q .SR).1.1.mapsTo hx)

def facePerms {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) : Subgroup (Equiv.Perm V) where
  carrier := {p | ∀ s : Finset V, s.image p ∈ Y ↔ s ∈ Y}
  one_mem' := by simp
  mul_mem' := by
    intro p q hp hq s
    have he : s.image (p*q) = (s.image q).image p := by rw [Finset.image_image]; rfl
    rw [he, hp, hq]
  inv_mem' := by
    intro p hp s
    simpa [Finset.image_image] using (hp (s.image (p⁻¹ : Equiv.Perm V))).symm

theorem ref_perm_faces (Q : CoxFactor) (F : F16.Refl) :
    refPerm Q F ∈ facePerms (cpf Q.cs Q.chi) := by
  classical
  have hf : ∀ s ∈ cpf Q.cs Q.chi, s.image (refPerm Q F) ∈ cpf Q.cs Q.chi := by
    intro s hs
    have hsub := F16.cpf_face_subset_verts Q.cs Q.chi s hs
    have h := ((F44.jvtgt Q F).1.2 s hsub).mp hs
    have he : s.image (refPerm Q F) = s.image (Fx Q.chi F) :=
      Finset.image_congr (fun x hx => ref_on Q F (hsub hx))
    rwa [he]
  intro s
  refine ⟨fun hs => ?_, hf s⟩
  have h := hf _ hs
  have he : (s.image (refPerm Q F)).image (refPerm Q F) = s := by
    rw [Finset.image_image]
    have hp : (fun x => refPerm Q F (refPerm Q F x)) = id := funext (ref_involution Q F)
    simpa only [Function.comp_def, hp, Finset.image_id]
  rwa [he] at h

theorem rotation_faces (Q : CoxFactor) (n : ℤ) (s : Finset (V Q)) :
    s.image ((rotation Q) ^ n) ∈ cpf Q.cs Q.chi ↔ s ∈ cpf Q.cs Q.chi :=
  ((facePerms (cpf Q.cs Q.chi)).zpow_mem
    ((facePerms (cpf Q.cs Q.chi)).mul_mem (ref_perm_faces Q .S) (ref_perm_faces Q .SR)) n :
      (rotation Q)^n ∈ facePerms (cpf Q.cs Q.chi)) s

theorem rot_refl_rel (Q : CoxFactor) :
    SemiconjBy (refPerm Q .S) (rotation Q) (rotation Q)⁻¹ := by
  have hA : (refPerm Q .S) * (refPerm Q .S) = 1 := Equiv.ext (ref_involution Q .S)
  have hB : (refPerm Q .SR)⁻¹ = refPerm Q .SR := rfl
  change refPerm Q .S * (refPerm Q .S * refPerm Q .SR) =
    (refPerm Q .S * refPerm Q .SR)⁻¹ * refPerm Q .S
  rw [← mul_assoc, hA, one_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, hB]

theorem refl_word (Q : CoxFactor) (F : F16.Refl) :
    (rotation Q) ^ reflIndex F * refPerm Q .S = refPerm Q F := by
  cases F with
  | S => simp [reflIndex]
  | SR =>
    change (rotation Q)^(-1 : ℤ) * refPerm Q .S = refPerm Q .SR
    simp [rotation, mul_assoc]
    rfl

theorem dact_one_v (Q : CoxFactor) (x : V Q) : dact (1 : Equiv.Perm Q.B) x = x := by
  cases x
  simp [dact]

theorem opposition_linear (Q : CoxFactor) (δ : Equiv.Perm Q.B) (ho : ∀ i, δ i = F16.opp Q.cs Set.univ i) (x : Q.B →₀ ℝ) :
    grp Q (longest Q.cs Set.univ) x = -Finsupp.mapDomain δ x := by
  apply longest_action_of_simples
  intro i
  rw [ho i]
  exact F9.longest_simpleRoot Q.cs i

theorem longest_power (Q : CoxFactor) {m : ℕ} (hm : Q.chi.order = 2*m) :
    longest Q.cs Set.univ = (Q.chi.prod true * Q.chi.prod false)^m := by
  have h₁ := (F9.lemmaAW_word Q.cs Q.irr ⟨Q.chi.colour, Q.chi.comm⟩).1
  change F9.altProd (Q.chi.prod true) (Q.chi.prod false) Q.chi.order = longest Q.cs Set.univ at h₁
  rw [hm, even_word] at h₁
  exact h₁.symm

def exceptional (Q : CoxFactor) (a : Q.B →₀ ℝ) : Prop :=
  (∃ i, Q.chi.colour i = false ∧ a = simpleRoot i) ∨ ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i

theorem exc_iff (Q : CoxFactor) (x : Q.B →₀ ℝ) :
    exceptional Q x ↔ x ∈ lev Q.chi Q.chi.order ∨ x ∈ lev Q.chi (Q.chi.order+1) := by
  obtain ⟨h₀,h₁⟩ := F44.top_levels Q.cs Q.chi (F44.levels_L1 Q)
  rw [h₀,h₁]
  rfl

theorem no_exc (Q : CoxFactor) {i : ℕ} {a : Q.B →₀ ℝ} (hi : i < Q.chi.order) (ha : a ∈ lev Q.chi i) :
    ¬ exceptional Q a := by
  intro h
  have hL := F44.levels_L1 Q
  have hv := hL.1 i (by omega) ha
  have hu := hL.2.1 a hv
  rcases (exc_iff Q a).mp h with ht | ht
  · have := hu.unique (show i ≤ Q.chi.order+1 ∧ _ from ⟨by omega, ha⟩)
        (show Q.chi.order ≤ Q.chi.order+1 ∧ _ from ⟨by omega, ht⟩)
    omega
  · have := hu.unique (show i ≤ Q.chi.order+1 ∧ _ from ⟨by omega, ha⟩)
        (show Q.chi.order+1 ≤ Q.chi.order+1 ∧ _ from ⟨le_rfl, ht⟩)
    omega

theorem root_step_level (Q : CoxFactor) {i : ℕ} {x : V Q}
    (hx : x ∈ verts (cpf Q.cs Q.chi)) (ha : x.root ∈ lev Q.chi i) :
    (rotation Q x).root ∈ lev Q.chi (i+2) := by
  rw [rot_on Q hx]
  change Rphi Q.chi x.root ∈ _
  rw [← F44.OptApi.l1_image_lev Q.cs Q.chi i]
  exact ⟨_,ha,rfl⟩

theorem regular_step (Q : CoxFactor) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi))
    (h : ¬ exceptional Q x.root) : rotation Q x =
      ⟨grp Q (Q.chi.prod true * Q.chi.prod false) x.root, x.pt⟩ := by
  classical
  unfold exceptional at h
  rw [rot_on Q hx, (F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hx).1,
    F44.Vert.rphi_other Q.chi (fun y => h (Or.inl y)) (fun y => h (Or.inr y)),
    if_neg h] <;> rfl

theorem exception_step (Q : CoxFactor) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi))
    (h : exceptional Q x.root) : rotation Q x = ⟨-x.root,-x.pt⟩ := by
  classical
  unfold exceptional at h
  rw [rot_on Q hx, (F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hx).1, if_pos h]
  rcases h with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
  · rw [he, F44.Vert.rphi_white Q.chi hi]
  · rw [he, F44.Vert.rphi_black Q.chi hi, neg_neg]

theorem regular_run (Q : CoxFactor) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi))
    {i : ℕ} (ha : x.root ∈ lev Q.chi i) (n : ℕ) (hn : i+2*n ≤ Q.chi.order+1) :
    let y := ((rotation Q)^n) x
    y ∈ verts (cpf Q.cs Q.chi) ∧ y.root ∈ lev Q.chi (i+2*n) ∧
      y.root = grp Q ((Q.chi.prod true * Q.chi.prod false)^n) x.root ∧ y.pt = x.pt := by
  induction n with
  | zero => simpa [grp] using And.intro hx ha
  | succ n ih =>
    obtain ⟨hv, hl, hr, hp⟩ := ih (by omega)
    let y := ((rotation Q)^n) x
    have hreg := regular_step Q hv (no_exc Q (by omega : i+2*n < Q.chi.order) hl)
    have hlev := root_step_level Q hv hl
    have heq : ((rotation Q)^(n+1)) x = rotation Q y := by rw [pow_succ']; rfl
    dsimp only
    rw [heq]
    refine ⟨rot_mem Q hv, ?_, ?_, ?_⟩
    · convert hlev using 1 <;> omega
    · change (rotation Q (((rotation Q)^n) x)).root = _
      rw [hreg]
      change grp Q _ (((rotation Q)^n) x).root = _
      rw [hr, pow_succ']
      simp only [grp, map_mul] <;> rfl
    · exact (congrArg CPFVtx.pt hreg).trans hp

theorem half_rotation (Q : CoxFactor) (δ : Equiv.Perm Q.B) (ho : ∀ i, δ i = F16.opp Q.cs Set.univ i)
    {m : ℕ} (hm : Q.chi.order = 2*m) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    ((rotation Q)^(m+1)) x = halfLift δ x := by
  obtain ⟨i, ⟨hi, hl⟩, _⟩ := (F44.levels_L1 Q).2.1 x.root
    ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx).1
  let j := m - i/2
  have htop : i+2*j = Q.chi.order + i%2 := by dsimp [j]; omega
  obtain ⟨hv, hlevel, hroot, hpt⟩ := regular_run Q hx hl j (by omega)
  let y := ((rotation Q)^j) x
  have he : exceptional Q y.root := by
    apply (exc_iff Q _).mpr
    rcases Nat.mod_two_eq_zero_or_one i with hp | hp
    · left; simpa only [htop, hp, Nat.add_zero] using hlevel
    · right; simpa only [htop, hp] using hlevel
  have hy := exception_step Q hv he
  let z := rotation Q y
  have hzlev : z.root ∈ lev Q.chi (i%2) := by
    have hL := (F44.levels_L1 Q).2.2 (i+2*j) (by omega)
    have hn : (i+2*j+2)%(Q.chi.order+2) = i%2 := by
      rw [htop]
      have hh : Q.chi.order+(i%2)+2 = i%2+(Q.chi.order+2) := by omega
      rw [hh, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [← hn, ← hL]
    refine ⟨y.root,hlevel,?_⟩
    change Rphi Q.chi y.root = (rotation Q y).root
    rw [rot_on Q hv]
    rfl
  obtain ⟨_,_,hroot',hpt'⟩ := regular_run Q (rot_mem Q hv) hzlev (i/2) (by omega)
  have hn : m+1 = i/2+(1+j) := by dsimp [j]; omega
  have heq : ((rotation Q)^(m+1)) x = ((rotation Q)^(i/2)) z := by
    rw [hn, pow_add, pow_add, pow_one]; rfl
  rw [heq]
  have hyroot : z.root = -y.root := congrArg CPFVtx.root hy
  have hypt : z.pt = -y.pt := congrArg CPFVtx.pt hy
  have hc (a b : Q.G) (v) : grp Q a (grp Q b v) = grp Q (a*b) v := by
    simp only [grp, map_mul] <;> rfl
  have hdeg : i / 2 + j = m := by dsimp [j]; omega
  have h₁ : (((rotation Q)^(i/2)) z).root = (halfLift δ x).root := by
    change _ = Finsupp.mapDomain δ x.root
    rw [hroot',hyroot,map_neg]
    change -(grp Q _ (((rotation Q)^j) x).root) = _
    rw [hroot,hc,← pow_add,hdeg,← longest_power Q hm,opposition_linear Q δ ho,neg_neg]
  have h₂ : (((rotation Q)^(i/2)) z).pt = (halfLift δ x).pt := by
    exact hpt'.trans (hypt.trans (congrArg Neg.neg hpt))
  cases hP : ((rotation Q)^(i/2)) z with
  | mk a b =>
    rw [hP] at h₁ h₂
    exact congrArg₂ CPFVtx.mk h₁ h₂

end HalfTurn

theorem unique_dominant (a : Q.B →₀ ℝ) (w : Q.G) (ha : a ∈ F8.closedChamber Q.M)
    (hw : grp Q w a ∈ F8.closedChamber Q.M) : grp Q w a = a := by
  apply U04Aux.chamber_unique Q (U:=⊥) (q:=a) (q':=grp Q w a) (g:=w) ?_ rfl ?_ ?_
  · intro y hy
    have : y=0 := (Submodule.mem_bot ℝ).1 hy
    rw [this]; exact map_zero (grp Q w)
  · intro r hr _
    exact U04Aux.form_nonneg Q hr.2 ha
  · intro r hr _
    exact U04Aux.form_nonneg Q hr.2 hw

/-- A first minus-trivial N-free block has dimension minus one as soon as the critical blocks attain the dimension bound. -/
theorem minus_first_of_critical (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (he : ¬ ∃ w, tb w < tb b) (hA : Ablk Q F u 1 L b = ∅)
    (hd : (∀ k, DR Q z k ↔ k∈U04Aux.negativeTypes Q F u L b) →
      dim (piece Q (some F) u 1) ≤ ((Ablk Q F u 1 L b).card:ℤ)-1) :
    dim (piece Q (some F) u 1) ≤ -1 := by
  classical
  obtain rfl := first_min_one Q L tb b z ho hz he
  have hh := hd (fun k => by
    rw [U04Aux.mem_negativeTypes,hA]
    simp only [Finset.notMem_empty,false_and,exists_false,iff_false]
    change ¬ Q.cs.length (1*Q.cs.simple k) < Q.cs.length (1:Q.G)
    rw [Q.cs.length_one]; omega)
  simpa only [hA,Finset.card_empty,Nat.cast_zero,zero_sub] using hh

/-- Choose a generic vector in the fixed subspace and put the fixed subspace in a standard chamber. -/
theorem normalize_untwisted (v : Q.G) : ∃ g : Q.G, ∃ L, IsNF Q L (g*v*g⁻¹) 1 := by
  classical
  let U := LinearMap.ker (grp Q v - LinearMap.id)
  have hm (x : Q.B →₀ ℝ) : x∈U ↔ grp Q v x=x := by
    change (grp Q v - (LinearMap.id : Module.End ℝ (Q.B →₀ ℝ))) x=0 ↔ _
    simp only [LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  obtain ⟨q,hq,hqgen⟩ := F49.OptStab.exists_generic Q.cs U
  obtain ⟨g,S,hnf,_⟩ := U04Aux.normalize_at_vector Q v q ((hm q).1 hq) (by
    intro x hx w hw
    apply ((F49.stab_subspace Q.cs U w).2 ?_) x ((hm x).2 hx)
    let D : Submodule ℝ (Q.B →₀ ℝ) := Submodule.span ℝ {q}
    have hD := (F49.stab_subspace Q.cs D w).1 (fun x hx => by
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
      change grp Q w (c • q) = c • q
      rw [map_smul,show grp Q w q=q from hw])
    apply Subgroup.closure_mono ?_ hD
    rintro t ⟨ht,hf⟩
    exact ⟨ht,hqgen t ht (hf q (Submodule.subset_span (Set.mem_singleton q)))⟩)
  exact ⟨g,S,hnf⟩

theorem conjugate_piece (g : Q.G) : SimpIso (piece Q (some F) u 1) (piece Q (some F) (g*u*g⁻¹) 1) := by
  classical
  let e := HalfTurn.actPerm Q g
  apply HalfTurn.orbit_conjugacy (F16.cpf_isComplex Q.cs Q.chi) e
  · intro s
    have hface (v : Q.G) (s : Finset (CPFVtx Q.B)) (hs : s∈cpf Q.cs Q.chi) :
        s.image (HalfTurn.actPerm Q v) ∈ cpf Q.cs Q.chi := F16.act_mem_cpf Q.cs Q.chi _ hs v
    refine ⟨fun hs => ?_,hface g s⟩
    have hh := hface g⁻¹ _ hs
    have hcan (x : CPFVtx Q.B) : HalfTurn.actPerm Q g⁻¹ (e x) = x := by
      change act Q.cs g⁻¹ (act Q.cs g x)=x
      rw [← HalfTurn.act_mul_v,inv_mul_cancel,HalfTurn.act_one_v]
    simpa only [Finset.image_image,Function.comp_def,hcan,Finset.image_id'] using hh
  · intro x hx
    have ht (w : Q.G) (x : CPFVtx Q.B) : pieceT Q (some F) w 1 x = Fx Q.chi F (act Q.cs w x) := by
      change Fx Q.chi F (act Q.cs w (dact 1 x)) = _
      rw [HalfTurn.dact_one_v]
    rw [ht,ht]
    change act Q.cs g (Fx Q.chi F (act Q.cs u x)) = Fx Q.chi F (act Q.cs (g*u*g⁻¹) (act Q.cs g x))
    rw [← (F44.jvtgt Q F).2.1 g _ (F44.Vert.act_mem_verts Q.cs Q.chi u hx),← HalfTurn.act_mul_v,← HalfTurn.act_mul_v]
    rw [show (g*u*g⁻¹)*g=g*u from by group]

theorem negativeType_fixed_ray (hnf : IsNF Q L u 1) (k : Q.B) :
    k ∈ U04Aux.negativeTypes Q F u L b ↔ InJ Q F k ∧
      grp Q u (grp Q b (xv Q.chi (-simpleRoot k))) = grp Q b (xv Q.chi (-simpleRoot k)) := by
  classical
  rw [U04Aux.mem_negativeTypes]
  constructor
  · rintro ⟨a,ha,x,hx,hr⟩
    obtain ⟨j,hj,he⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
    refine ⟨U04Aux.neg_simple_inj Q (he.symm.trans hr) ▸ hj,?_⟩
    have hfix := U04Aux.fixed_N_of_vertex_formula Q F u L b (U04Aux.N_point Q F u L b) a ha x hx
    have hsheet := U04Aux.common_sheet_of_fixed_N Q F u L b hnf
      (U04Aux.fixed_N_of_vertex_formula Q F u L b (U04Aux.N_point Q F u L b)) a ha x hx
    change grp Q u (Finsupp.mapDomain id x.pt) = x.pt at hfix
    rwa [Finsupp.mapDomain_id,hsheet,hr] at hfix
  · rintro ⟨hk,hfix⟩
    let x : CPFVtx Q.B := ⟨-simpleRoot k,grp Q b (xv Q.chi (-simpleRoot k))⟩
    let a : AtomOf (CPFVtx Q.B) := ⟨{x}⟩
    have hσ : {a} ∈ Ublk Q F u 1 L b := by
      refine Finset.mem_filter.mpr ⟨negative_singleton_face Q F u k hk b hfix,1,(parabolic Q.cs _).one_mem,?_⟩
      rw [one_mul]
      intro c hc y hy
      rcases Finset.mem_singleton.mp hc with rfl
      rcases Finset.mem_singleton.mp hy with rfl
      rfl
    refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨{a},hσ,Finset.mem_singleton_self _⟩,
      Finset.singleton_nonempty _,?_⟩,x,Finset.mem_singleton_self _,rfl⟩
    intro y hy
    rcases Finset.mem_singleton.mp hy with rfl
    exact ⟨k,hk,rfl⟩

theorem normal_fixed_iff_orthogonal (hnf : IsNF Q L u 1) (y : Q.B →₀ ℝ) :
    grp Q u y=y ↔ ∀ l:L, U04Aux.form Q (simpleRoot l.val) y=0 := by
  have hδ : dlin Q (1:Equiv.Perm Q.B) y=y := by change Finsupp.mapDomain id y=y; rw [Finsupp.mapDomain_id]
  have he := hnf.2.2 y
  change grp Q u (dlin Q 1 y) = y ↔ _ at he
  rw [hδ] at he
  constructor
  · intro h l
    have hf := ((he.1 h).1 _ l.property)
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _ at hf
    rw [F16.Glue.geometricRepresentation_simple_apply,sub_eq_self] at hf
    have hroot := F16.Glue.root_ne_zero Q.cs (F8.Inv.simpleRoot_mem_positiveRoots Q.cs l.val).1
    have hh := (smul_eq_zero.mp hf).resolve_right hroot
    change 2*U04Aux.form Q (simpleRoot l.val) y = 0 at hh
    linarith
  · intro h
    apply he.2 ⟨?_,rfl⟩
    intro l hl
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_simple_apply,show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot l) y=0 from h ⟨l,hl⟩]
    simp

/-- A type occurs in the negative simplex precisely when every transported simple root of the left parabolic has zero coefficient there. -/
theorem negativeTypes_coordinates (hnf : IsNF Q L u 1) (hz : IsBlockMin Q L b z) (k : Q.B) :
    k ∈ U04Aux.negativeTypes Q F u L b ↔ InJ Q F k ∧
      ∀ l:L, (grp Q z⁻¹ (simpleRoot l.val)) k = 0 := by
  classical
  rw [negativeType_fixed_ray Q F u L b hnf]
  apply and_congr_right
  intro _
  obtain ⟨g,hg,hgb⟩ := hz.1
  let n := xv Q.chi (-simpleRoot k)
  let a := lam Q (-simpleRoot k)
  have hcw : cw Q*cw Q=1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have he : grp Q z a = grp Q g (grp Q b n) := by
    change U04Aux.vec Q z (U04Aux.vec Q (cw Q) n) = U04Aux.vec Q g (U04Aux.vec Q b n)
    rw [← U04Aux.vec_mul,← U04Aux.vec_mul,hgb,mul_assoc (g*b),hcw,mul_one]
  have hfix (t : Q.G) (ht : t∈parabolic Q.cs ↑L) (y : Q.B →₀ ℝ) (hy : grp Q u y=y) : grp Q t y=y := by
    apply U04Aux.parabolic_fixes Q L ?_ ht
    exact ((hnf.2.2 y).1 (by change grp Q u (Finsupp.mapDomain id y)=y; rwa [Finsupp.mapDomain_id])).1
  have hh : grp Q u (grp Q b n)=grp Q b n ↔ grp Q u (grp Q z a) = grp Q z a := by
    constructor
    · intro h
      rwa [he,hfix g hg _ h]
    · intro h
      have hin := hfix g⁻¹ ((parabolic Q.cs ↑L).inv_mem hg) _ h
      rw [he] at hin
      change F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ (F16.CoxeterSystem.geometricRepresentation Q.cs g _) = _ at hin
      rw [F16.Glue.geometricRepresentation_inv_apply_apply] at hin
      rwa [he,← hin] at h
  change grp Q u (grp Q b n)=grp Q b n ↔ _
  rw [hh,normal_fixed_iff_orthogonal Q u L hnf]
  apply forall_congr'
  intro l
  have h := U04Aux.form_move Q z (simpleRoot l.val) a
  rw [← h,show a=lam Q (-simpleRoot k) from rfl,form_neg_coord]
  constructor
  · intro hx
    exact (mul_eq_zero.mp hx).resolve_right (by split <;> norm_num)
  · intro hx; rw [hx,zero_mul]

/-- Take the first block containing a face supported on negative atoms. Its minimum
has no descent outside the full negative type set of that block. -/
theorem earliest_negative_block (ho : IsBlockOrder Q L tb)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ∈piece Q (some F) u 1) (hN : ∀a∈σ, IsNAtom Q F a) :
    ∃ b z, IsBlockMin Q L b z ∧ σ ⊆ Ablk Q F u 1 L b ∧
      ∀ k, DR Q z k → k∈U04Aux.negativeTypes Q F u L b := by
  classical
  letI := Fintype.ofFinite Q.G
  let S := Finset.univ.filter (fun w : Q.G => σ ∈ Ublk Q F u 1 L w)
  obtain ⟨g,hg⟩ := face_in_some_block Q F u L hσ
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image S tb ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩
  have hu := (Finset.mem_filter.mp hb).2
  obtain ⟨z,hz⟩ := U04Aux.exists_min_frame Q L b
  have hsub (a) (ha : a∈σ) : a ∈ Ablk Q F u 1 L b :=
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ,hu,ha⟩,hN _ ha⟩
  refine ⟨b,z,hz,hsub,fun k hk => ?_⟩
  by_contra hmiss
  have he := U04Aux.old_of_missing_coordinate Q F u L tb b z hu ho hz k hk (by
    intro a ha x hx
    obtain ⟨j,hj,he⟩ := (hN _ ha).2 x hx
    have hne : j≠k := by
      rintro rfl
      exact hmiss ((U04Aux.mem_negativeTypes Q F u L b _).2 ⟨a,hsub a ha,x,hx,he⟩)
    simp [he,simpleRoot,hne,Ne.symm hne])
  simp only [Kbefore, Finset.mem_filter] at he
  obtain ⟨_,w,hw,hb'⟩ := he
  exact (hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨hσ,hb'⟩⟩)).not_gt hw

/-- It suffices to bound the number of negative types at the blocks whose descents they cover. -/
theorem minus_dim_upper (hnf : IsNF Q L u 1) (hn : FixTriv Q u 1 (-1)) (ho : IsBlockOrder Q L tb)
    (m : ℕ) (hcount : ∀ b z, IsBlockMin Q L b z →
      (∀ k, DR Q z k → k ∈ U04Aux.negativeTypes Q F u L b) → (U04Aux.negativeTypes Q F u L b).card ≤ m) :
    dim (piece Q (some F) u 1) ≤ (m:ℤ)-1 := by
  classical
  have hle : (piece Q (some F) u 1).sup Finset.card ≤ m := by
    apply Finset.sup_le
    intro σ hs
    obtain ⟨b,z,hz,hsub,hdesc⟩ := earliest_negative_block Q F u L tb ho hs (fun a ha => all_atoms_negative Q F u hn hs ha)
    exact (Finset.card_le_card hsub).trans ((U04Aux.negativeTypes_card Q F u L b hnf).ge.trans (hcount b z hz hdesc))
  unfold dim
  omega

/-- Constancy of the selected type count at descent-covered blocks implies both the
absolute vanishing and the first N-free dimension bound needed in the factor step. -/
theorem minus_of_contributing_count (hnf : IsNF Q L u 1) (hn : FixTriv Q u 1 (-1)) (ho : IsBlockOrder Q L tb)
    (m : ℕ) (hcount : ∀ b z, IsBlockMin Q L b z →
      (∀ k, DR Q z k → k ∈ U04Aux.negativeTypes Q F u L b) → (U04Aux.negativeTypes Q F u L b).card = m) :
    LowerVanishing (piece Q (some F) u 1) ∧
      ∀ b z, IsBlockMin Q L b z → (¬ ∃w, tb w < tb b) → Ablk Q F u 1 L b = ∅ →
        dim (piece Q (some F) u 1) ≤ -1 := by
  classical
  have hupper := minus_dim_upper Q F u L tb hnf hn ho m (fun b z hz h => (hcount b z hz h).le)
  have hcrit (b z) (hz : IsBlockMin Q L b z) (h : ∀k, DR Q z k ↔ k ∈ U04Aux.negativeTypes Q F u L b) :
      dim (piece Q (some F) u 1) ≤ ((Ablk Q F u 1 L b).card:ℤ)-1 := by
    rw [← U04Aux.negativeTypes_card Q F u L b hnf,hcount b z hz (fun k => (h k).1)]
    exact hupper
  refine ⟨lower_of_minus_pure_blocks Q F u L tb hnf hn ho hcrit,?_⟩
  intro b z hz he hA
  exact minus_first_of_critical Q F u L tb b z ho hz he hA (hcrit b z hz)

/-- The all-negative subcomplex, with each face represented on the same atom type as the original member. -/
noncomputable def Npiece : Finset (Finset (AtomOf (CPFVtx Q.B))) := by
  classical exact (piece Q (some F) u 1).filter (fun σ => ∀a∈σ, IsNAtom Q F a)

theorem Npiece_complex : IsComplex (Npiece Q F u) := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨(U04Aux.piece_complex Q F u 1).1,by simp⟩,?_⟩
  intro s hs t ht
  obtain ⟨h,hN⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨(U04Aux.piece_complex Q F u 1).2 _ h _ ht,fun a ha => hN a (ht ha)⟩

noncomputable def nU (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) := by
  classical exact (Npiece Q F u).filter (InBlock Q L b)
noncomputable def nO (b : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) := by
  classical exact (nU Q F u L b).filter (fun s => s∈Kbefore Q F u 1 L tb b)

theorem nU_mem {σ} : σ ∈ nU Q F u L b ↔ σ ∈ Ublk Q F u 1 L b ∧ ∀a∈σ, IsNAtom Q F a := by
  classical
  simp only [nU,Npiece,Ublk,Finset.mem_filter]
  tauto

theorem nU_pow (hnf : IsNF Q L u 1) : nU Q F u L b = (Ablk Q F u 1 L b).powerset := by
  classical
  ext σ
  rw [nU_mem,Finset.mem_powerset]
  refine ⟨fun h a ha => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ,h.1,ha⟩,h.2 a ha⟩,fun h => ?_⟩
  have hA := U04Aux.adjoin_negative Q F u L b hnf (U04Aux.empty_in_block Q F u L b)
  rw [Finset.union_empty] at hA
  exact ⟨U04Aux.block_down Q F u L b hA h,fun a ha => (Finset.mem_filter.mp (h ha)).2⟩

theorem negface_new (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Ublk Q F u 1 L b)
    (hN : ∀a∈σ, IsNAtom Q F a) :
    σ ∉ Kbefore Q F u 1 L tb b ↔ ∀ k, DR Q z k → ∃ a∈σ, HasType Q a k := by
  classical
  constructor
  · intro hnew k hk
    by_contra hmiss
    apply hnew
    apply U04Aux.old_of_missing_coordinate Q F u L tb b z hs ho hz k hk
    intro a ha x hx
    obtain ⟨j,_,he⟩ := (hN a ha).2 x hx
    have hj : j ≠ k := fun hh => hmiss ⟨a,ha,x,hx,hh ▸ he⟩
    simp [he,simpleRoot,hj,Ne.symm hj]
  · intro hcover
    obtain ⟨E,hdom,hE⟩ := U04Aux.parabolic_vector Q L
    apply (U04Aux.new_iff_chamber Q F u L tb b z ho hz hs E hdom hE).2
    intro r hr hort
    change 0 ≤ F8.CoxeterMatrix.geometricForm Q.M r _
    rw [F8.CH.form_eq_sum]
    apply Finset.sum_nonneg
    intro k _
    by_cases hk : DR Q z k
    · obtain ⟨a,ha,x,hx,hroot⟩ := hcover k hk
      have hzr := hort (lam Q x.root) (Submodule.subset_span (show lam Q x.root ∈
        {y | ∃ a ∈ σ, ∃ p ∈ a.val, lam Q p.root = y} from ⟨a,ha,x,hx,rfl⟩))
      rw [hroot,form_neg_coord] at hzr
      rcases mul_eq_zero.mp hzr with hzero | hbad
      · simp [hzero]
      · cases hc : Q.chi.colour k <;> simp [hc] at hbad
    · apply mul_nonneg (hr.2 k)
      have hpos := U04Aux.positive_of_min_length Q z k (le_of_not_gt hk)
      have hmov := U04Aux.form_move Q z⁻¹ (simpleRoot k) E
      rw [inv_inv] at hmov
      exact hmov ▸ U04Aux.form_nonneg Q hpos hdom

theorem n_interval (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) :
    let U := nU Q F u L b
    let O := nO Q F u L tb b
    let A := Ablk Q F u 1 L b
    U \ O = ∅ ∨ ∀ σ, σ ∈ U \ O ↔ Rblk Q F u 1 L b z ⊆ σ ∧ σ ⊆ A := by
  classical
  let A := Ablk Q F u 1 L b
  have hU (s) : s ∈ nU Q F u L b ↔ s ⊆ A := by rw [nU_pow Q F u L b hnf,Finset.mem_powerset]
  by_cases hall : ∀ k, DR Q z k → ∃ a∈A, HasType Q a k
  · right
    intro σ
    constructor
    · intro h
      obtain ⟨hu,ho'⟩ := Finset.mem_sdiff.mp h
      have hnew : σ ∉ Kbefore Q F u 1 L tb b := fun he => ho' (Finset.mem_filter.mpr ⟨hu,he⟩)
      obtain ⟨hb,hN⟩ := (nU_mem Q F u L b).1 hu
      have hcov := (negface_new Q F u L tb b z ho hz hb hN).1 hnew
      refine ⟨?_,(hU _).1 hu⟩
      intro a ha
      obtain ⟨hA,k,ht,hk⟩ := Finset.mem_filter.mp ha
      obtain ⟨c,hc,hck⟩ := hcov k hk
      rwa [unique_negative_type Q F u L b hnf hA ((hU _).1 hu hc) ht hck]
    · rintro ⟨hR,hsub⟩
      have hu := (hU _).2 hsub
      obtain ⟨hb,hN⟩ := (nU_mem Q F u L b).1 hu
      refine Finset.mem_sdiff.mpr ⟨hu,fun h => ?_⟩
      apply ((negface_new Q F u L tb b z ho hz hb hN).2 ?_) (Finset.mem_filter.mp h).2
      intro k hk
      obtain ⟨a,ha,ht⟩ := hall k hk
      exact ⟨a,hR (Finset.mem_filter.mpr ⟨ha,k,ht,hk⟩),ht⟩
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro σ h
    obtain ⟨hu,ho'⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hb,hN⟩ := (nU_mem Q F u L b).1 hu
    have hnew := (negface_new Q F u L tb b z ho hz hb hN).1 (fun he => ho' (Finset.mem_filter.mpr ⟨hu,he⟩))
    exact hall (fun k hk => by obtain ⟨a,ha,hT⟩ := hnew k hk; exact ⟨a,(hU _).1 hu ha,hT⟩)

theorem Npiece_upper (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb) (m : ℕ)
    (hc : ∀ b z, IsBlockMin Q L b z → (∀k, DR Q z k → k∈U04Aux.negativeTypes Q F u L b) →
      (U04Aux.negativeTypes Q F u L b).card ≤ m) : dim (Npiece Q F u) ≤ (m:ℤ)-1 := by
  classical
  have hh : (Npiece Q F u).sup Finset.card ≤ m := by
    apply Finset.sup_le
    intro s hs
    obtain ⟨h,hN⟩ := Finset.mem_filter.mp hs
    obtain ⟨w,z,hz,hsub,hdesc⟩ := earliest_negative_block Q F u L tb ho h hN
    exact (Finset.card_le_card hsub).trans ((U04Aux.negativeTypes_card Q F u L w hnf).ge.trans (hc w z hz hdesc))
  unfold dim
  omega

set_option maxHeartbeats 600000 in
theorem Npiece_lower_of_count (hnf : IsNF Q L u 1) (ho : IsBlockOrder Q L tb) (m : ℕ)
    (hcount : ∀ b z, IsBlockMin Q L b z → (∀k, DR Q z k → k∈U04Aux.negativeTypes Q F u L b) →
      (U04Aux.negativeTypes Q F u L b).card = m) : LowerVanishing (Npiece Q F u) := by
  classical
  letI := Fintype.ofFinite Q.G
  let K := Npiece Q F u
  let S := fun n : ℕ => K.filter (fun s => ∃ w, tb w < n ∧ InBlock Q L w s)
  let T := Finset.univ.sup tb + 1
  have hfin : S T=K := by
    ext s
    refine ⟨fun h => (Finset.mem_filter.mp h).1,fun h => ?_⟩
    obtain ⟨w,hw⟩ := face_in_some_block Q F u L (Finset.mem_filter.mp h).1
    exact Finset.mem_filter.mpr ⟨h,w,Nat.lt_succ_of_le (Finset.le_sup (f:=tb) (Finset.mem_univ w)),(Finset.mem_filter.mp hw).2⟩
  have hz : S 0=∅ := by simp [S]
  have hc (k) : S k = ∅ ∨ IsComplex (S k) := by
    by_cases he : ∃ w, tb w < k
    · obtain ⟨w,hw⟩ := he
      right
      refine ⟨Finset.mem_filter.mpr ⟨(Npiece_complex Q F u).1,w,hw,(Finset.mem_filter.mp
        (U04Aux.empty_in_block Q F u L w)).2⟩,?_⟩
      intro s hs t ht
      obtain ⟨hk,w,hw,hs'⟩ := Finset.mem_filter.mp hs
      have hb := U04Aux.block_down Q F u L w (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,hs'⟩) ht
      exact Finset.mem_filter.mpr ⟨(Npiece_complex Q F u).2 _ hk _ ht,w,hw,(Finset.mem_filter.mp hb).2⟩
    · left
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨_,w,hw,_⟩ := Finset.mem_filter.mp hs
      exact he ⟨w,hw⟩
  have hle (k) : S k ⊆ S (k+1) := by
    intro s hs
    obtain ⟨hk,w,hw,hs⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hk,w,by omega,hs⟩
  apply filtration_lower _ _ S T hfin hz hc hle
  intro k _ i hi
  by_cases he : ∃ b, tb b=k
  · obtain ⟨b,rfl⟩ := he
    obtain ⟨z,hz'⟩ := U04Aux.exists_min_frame Q L b
    have before (s) (hs : s∈K) : s∈S (tb b) ↔ s∈Kbefore Q F u 1 L tb b := by
      have hK : s ∈ piece Q (some F) u 1 := (Finset.mem_filter.mp hs).1
      simp only [Kbefore,S,Finset.mem_filter,hs,hK,true_and]
    have hid : S (tb b+1) \ S (tb b) = nU Q F u L b \ nO Q F u L tb b := by
      ext s
      constructor
      · intro h
        obtain ⟨hs,hnot⟩ := Finset.mem_sdiff.mp h
        obtain ⟨hK,w,hw,hs⟩ := Finset.mem_filter.mp hs
        have hge : tb b ≤ tb w := by
          by_contra! hlt
          exact hnot (Finset.mem_filter.mpr ⟨hK,w,hlt,hs⟩)
        have huv : s∈nU Q F u L b := Finset.mem_filter.mpr ⟨hK,same_block Q L tb ho (by omega : tb w=tb b) hs⟩
        exact Finset.mem_sdiff.mpr ⟨huv,fun h => hnot ((before _ hK).2 (Finset.mem_filter.mp h).2)⟩
      · intro h
        obtain ⟨hu,ho'⟩ := Finset.mem_sdiff.mp h
        obtain ⟨hK,hS⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hK,b,by omega,hS⟩,
          fun h => ho' (Finset.mem_filter.mpr ⟨hu,(before _ hK).1 h⟩)⟩
    rw [hid]
    rcases n_interval Q F u L tb b z hnf ho hz' with hh | hint
    · rw [hh]
      exact face_range_vanish _ i (fun _ h => (Finset.notMem_empty _ h).elim)
    · apply interval_lower _ _ _ hint i
      intro _
      let A := Ablk Q F u 1 L b
      have hnew : A∈nU Q F u L b \ nO Q F u L tb b := (hint A).2 ⟨Finset.filter_subset _ _,Finset.Subset.refl _⟩
      have hu := (Finset.mem_sdiff.mp hnew).1
      obtain ⟨hb,hN⟩ := (nU_mem Q F u L b).1 hu
      have hcov := (negface_new Q F u L tb b z ho hz' hb hN).1 (fun h => (Finset.mem_sdiff.mp hnew).2 (Finset.mem_filter.mpr ⟨hu,h⟩))
      have hm := hcount b z hz' (fun k hk => (U04Aux.mem_negativeTypes Q F u L b k).2 (hcov k hk))
      have hd := Npiece_upper Q F u L tb hnf ho m (fun b z hz h => (hcount b z hz h).le)
      change i < ((Ablk Q F u 1 L b).card:ℤ)-1
      rw [← U04Aux.negativeTypes_card Q F u L b hnf,hm]
      exact hi.trans_le hd
  · apply face_range_vanish
    intro s hs
    obtain ⟨h,hnot⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨hk,w,hw,hB⟩ := Finset.mem_filter.mp h
    exact (hnot (Finset.mem_filter.mpr ⟨hk,w,lt_of_le_of_ne (by omega) (fun heq => he ⟨w,heq⟩),hB⟩)).elim

theorem even_opp_perm {m : ℕ} (hm : Q.chi.order=2*m) :
    ∃ δ : Equiv.Perm Q.B, (∀i, δ i=opp Q.cs Set.univ i) ∧ ∀i, Q.chi.colour (δ i)=Q.chi.colour i := by
  let w := longest Q.cs Set.univ
  let c := Q.chi.prod true * Q.chi.prod false
  have hw : w*w=1 := by
    rw [show w=c^m from HalfTurn.longest_power Q hm,←pow_add,show m+m=Q.chi.order by omega]
    exact pow_orderOf_eq_one c
  let d := opp Q.cs Set.univ
  have hd (i : Q.B) : d (d i)=i := by
    have hh : U04Aux.vec Q w (U04Aux.vec Q w (simpleRoot i)) = simpleRoot i := by
      rw [← U04Aux.vec_mul,hw]
      simp [U04Aux.vec,grp]
    change grp Q w (grp Q w (simpleRoot i)) = simpleRoot i at hh
    rw [show grp Q w (simpleRoot i) = -simpleRoot (d i) from F9.longest_simpleRoot Q.cs i,
      map_neg,show grp Q w (simpleRoot (d i)) = -simpleRoot (d (d i)) from F9.longest_simpleRoot Q.cs _,neg_neg] at hh
    by_contra h
    have := congrArg (fun y : Q.B →₀ ℝ => y i) hh
    simpa [simpleRoot,h,Ne.symm h] using this
  refine ⟨⟨d,d,hd,hd⟩,fun _ => rfl,?_⟩
  exact (F9.lemmaCC Q.cs Q.irr (⟨Q.chi.colour,Q.chi.comm⟩ : F9.Bicolouring Q.cs)).1.mp
    ⟨m,by change Q.chi.order = m+m; omega⟩

noncomputable def turned (δ : Equiv.Perm Q.B) (x : CPFVtx Q.B) : CPFVtx Q.B :=
  Fx Q.chi F (HalfTurn.halfLift δ (act Q.cs u x))

set_option maxHeartbeats 600000 in
theorem even_intertwiner {m : ℕ} (hm : Q.chi.order=2*m) (δ : Equiv.Perm Q.B)
    (ho : ∀i, δ i=opp Q.cs Set.univ i) :
    ∃ (F' : F16.Refl) (e : Equiv.Perm (CPFVtx Q.B)),
      (∀ s : Finset (CPFVtx Q.B), s.image e∈cpf Q.cs Q.chi ↔ s∈cpf Q.cs Q.chi) ∧
      ∀x∈verts (cpf Q.cs Q.chi), e (pieceT Q (some F) u 1 x)=turned Q F' u δ (e x) := by
  classical
  let r := HalfTurn.rotation Q
  let a := HalfTurn.refPerm Q .S
  let g := HalfTurn.actPerm Q u
  let k : ℤ := (m+1:ℕ)
  have ha := HalfTurn.rot_refl_rel Q
  have hg : Commute r g := (HalfTurn.ref_commutes Q .S u).mul_left (HalfTurn.ref_commutes Q .SR u)
  obtain ⟨F',t,ht⟩ := HalfTurn.dihedral_conjugator r a ha k F
  let X := r^(HalfTurn.reflIndex F)*a
  let Y := r^(HalfTurn.reflIndex F')*a
  let e := r^(-t)
  have hs : e*X = (Y*r^k)*e := by
    have hf : Y*r^k = r^(-k)*Y := by
      have h := ha.zpow_right k
      change a * r ^ k = r⁻¹ ^ k * a at h
      dsimp [Y]
      rw [mul_assoc,h,inv_zpow,←zpow_neg,←mul_assoc,←zpow_add,add_comm,zpow_add,mul_assoc]
    change r^t*Y*(r^t)⁻¹=r^k*X at ht
    rw [hf]
    calc e*X = e*(r^(-k)*(r^t*Y*(r^t)⁻¹)) := by rw [ht]; group
         _ = r^(-k)*Y*e := by dsimp [e]; group
  have hew : e*(X*g)=(Y*r^k*g)*e := by
    calc
      e*(X*g) = (e*X)*g := (mul_assoc _ _ _).symm
      _ = ((Y*r^k)*e)*g := congrArg (· * g) hs
      _ = (Y*r^k)*(e*g) := mul_assoc _ _ _
      _ = (Y*r^k)*(g*e) := congrArg ((Y*r^k)*·) (hg.zpow_left (-t)).eq
      _ = (Y*r^k*g)*e := (mul_assoc _ _ _).symm
  refine ⟨F',e,HalfTurn.rotation_faces Q (-t),?_⟩
  intro x hx
  have ev (j : ℤ) (y : CPFVtx Q.B) (hy : y∈verts (cpf Q.cs Q.chi)) :
      (r^j) y∈verts (cpf Q.cs Q.chi) := by
    have hv := (HalfTurn.rotation_faces Q j {y}).2 (Finset.mem_filter.mp hy).2
    rw [Finset.image_singleton] at hv
    exact F16.cpf_face_subset_verts Q.cs Q.chi _ hv (Finset.mem_singleton_self _)
  have he := ev (-t) x hx
  have hgx := F44.Vert.act_mem_verts Q.cs Q.chi u he
  have hv := ev k (act Q.cs u (e x)) hgx
  have hleft : pieceT Q (some F) u 1 x=(X*g) x := by
    dsimp only [X,r,a]
    rw [HalfTurn.refl_word]
    change Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x)) = HalfTurn.refMap Q F (act Q.cs u x)
    rw [HalfTurn.dact_one_v,HalfTurn.ref_on Q F (F44.Vert.act_mem_verts Q.cs Q.chi u hx)]
  have hright : turned Q F' u δ (e x)=(Y*r^k*g) (e x) := by
    dsimp only [Y,r,a]
    rw [HalfTurn.refl_word]
    change Fx Q.chi F' (HalfTurn.halfLift δ (act Q.cs u (e x)))=HalfTurn.refMap Q F' ((r^k) (act Q.cs u (e x)))
    rw [HalfTurn.ref_on Q F' hv]
    change _=Fx Q.chi F' (((HalfTurn.rotation Q)^((m+1:ℕ):ℤ)) (act Q.cs u (e x)))
    rw [zpow_natCast,HalfTurn.half_rotation Q δ ho hm hgx]
  rw [hleft,hright]
  exact congrFun (congrArg Equiv.toFun hew) x

theorem vertex_point_ne_zero {x : CPFVtx Q.B} (hx : x∈verts (cpf Q.cs Q.chi)) : x.pt≠0 := by
  obtain ⟨hr,g,hg⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi x).1 hx
  have he : x.pt=grp Q g (xv Q.chi x.root) := by first | exact hg | exact hg.symm
  intro hzero
  have hv : xv Q.chi x.root=0 := by
    apply F16.Glue.geometricRepresentation_apply_injective Q.cs g
    simpa only [map_zero] using hg.symm.trans hzero
  have hh := F44.Bridge.xv_sub Q.cs Q.chi x.root
  rw [hv,map_zero,sub_zero] at hh
  have hn := root_norm_of_aPos Q hr
  simp only [←hh,map_zero,LinearMap.zero_apply] at hn
  norm_num at hn

theorem opp_fixes_minus_ray (i : Q.B) {x : CPFVtx Q.B} (hx : x∈verts (cpf Q.cs Q.chi))
    (hr : x.root= -simpleRoot i) (hminus : grp Q u x.pt = -x.pt) : opp Q.cs Set.univ i=i := by
  classical
  obtain ⟨_,g,hg⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi x).1 hx
  obtain ⟨ω,hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  let c : ℝ := if Q.chi.colour i then -(1/2:ℝ) else 1/2
  have hcn : c ≠ 0 := by dsimp [c]; split <;> norm_num
  have hwt : lam Q (-simpleRoot i) = c • ω i := by
    apply U04Aux.eq_of_pairings Q
    intro a
    rw [form_neg_coord,map_smul]
    change _ = c * F16.CoxeterMatrix.geometricForm Q.M a (ω i)
    rw [F44.Orth.form_weight hω]
    exact mul_comm _ _
  let s := g*cw Q
  have he : x.pt=grp Q g (xv Q.chi x.root) := by first | exact hg | exact hg.symm
  have hpt : x.pt=c • grp Q s (ω i) := by
    rw [he,hr,←map_smul,←hwt]
    change U04Aux.vec Q g _ = U04Aux.vec Q (g*cw Q) (U04Aux.vec Q (cw Q) _)
    rw [← U04Aux.vec_mul,mul_assoc,show cw Q*cw Q=1 from F44.Bridge.prod_mul_self Q.cs Q.chi false,mul_one]
  rw [hpt,map_smul,←smul_neg] at hminus
  have hu : grp Q u (grp Q s (ω i))= -grp Q s (ω i) := by
    apply sub_eq_zero.mp
    have hz : c • (grp Q u (grp Q s (ω i))-(-grp Q s (ω i)))=0 := by
      rw [smul_sub,hminus,sub_self]
    exact (smul_eq_zero.mp hz).resolve_left hcn
  let w := longest Q.cs Set.univ
  let z := w⁻¹*(s⁻¹*(u*s))
  have hz : grp Q z (ω i)=grp Q w⁻¹ (-(ω i)) := by
    change U04Aux.vec Q (w⁻¹*(s⁻¹*(u*s))) _ = _
    rw [U04Aux.vec_mul,U04Aux.vec_mul,U04Aux.vec_mul,show U04Aux.vec Q u (U04Aux.vec Q s (ω i))= - U04Aux.vec Q s (ω i) from hu]
    exact congrArg (grp Q w⁻¹) ((map_neg (grp Q s⁻¹) _).trans (congrArg Neg.neg (U04Aux.vec_inv Q s _)))
  have hdom : ω i∈F8.closedChamber Q.M := by
    intro j
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i)
    rw [hω]; split <;> norm_num
  have hmove (j : Q.B) : U04Aux.form Q (simpleRoot j) (grp Q z (ω i))=U04Aux.form Q (simpleRoot (opp Q.cs Set.univ j)) (ω i) := by
    rw [hz]
    have h := U04Aux.form_move Q w⁻¹ (simpleRoot j) (-(ω i))
    rw [inv_inv,show U04Aux.vec Q w (simpleRoot j)= -simpleRoot (opp Q.cs Set.univ j) from F9.longest_simpleRoot Q.cs j] at h
    rw [←h]
    simp only [U04Aux.form,map_neg,LinearMap.neg_apply,neg_neg]
  have hd' : grp Q z (ω i)∈F8.closedChamber Q.M := by
    intro j
    change 0 ≤ U04Aux.form Q (simpleRoot j) (grp Q z (ω i))
    rw [hmove]
    exact hdom _
  have hh := hmove i
  rw [unique_dominant Q _ _ hdom hd'] at hh
  by_contra hn
  change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (ω i)=F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (opp Q.cs Set.univ i)) (ω i) at hh
  simp [hω,hn,Ne.symm hn] at hh

theorem turned_fixed {m : ℕ} (hm : Q.chi.order=2*m) (δ : Equiv.Perm Q.B)
    (ho : ∀i, δ i=opp Q.cs Set.univ i) (hc : ∀ i, Q.chi.colour (δ i)=Q.chi.colour i)
    (hp : FixTriv Q u 1 1) {x : CPFVtx Q.B} (hx : x∈verts (cpf Q.cs Q.chi)) :
    turned Q F u δ x=x ↔ U04Aux.negLabel Q F x.root ∧ grp Q (u*u) x.pt=x.pt := by
  classical
  let y := HalfTurn.halfLift δ (act Q.cs u x)
  have hv := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  have hy : y∈verts (cpf Q.cs Q.chi) := by
    have hh := (HalfTurn.rotation_faces Q ((m+1:ℕ):ℤ) {act Q.cs u x}).2 (Finset.mem_filter.mp hv).2
    rw [Finset.image_singleton,zpow_natCast,HalfTurn.half_rotation Q δ ho hm hv] at hh
    exact F16.cpf_face_subset_verts Q.cs Q.chi _ hh (Finset.mem_singleton_self _)
  have hr : U04Aux.negLabel Q F y.root ↔ U04Aux.negLabel Q F x.root :=
    U04Aux.negLabel_embed Q F Q δ δ.injective (fun i => (hc i).symm) _
  have hform := U04Aux.vertex_formula Q F 1 y hy
  have hid : pieceT Q (some F) 1 1 y=turned Q F u δ x := by
    change Fx Q.chi F (act Q.cs 1 (dact (1 : Equiv.Perm Q.B) y))=Fx Q.chi F y
    rw [HalfTurn.dact_one_v,HalfTurn.act_one_v]
  have hpt : U04Aux.vec Q (1:Q.G) y.pt = -grp Q u x.pt := by simp [U04Aux.vec,y,HalfTurn.halfLift,act,grp]
  dsimp only at hform
  rw [hid,hpt] at hform
  constructor
  · intro he
    rw [he] at hform
    by_cases h : U04Aux.negLabel Q F y.root
    · refine ⟨hr.1 h,?_⟩
      have hminus : grp Q u x.pt = -x.pt := by
        have hh := hform.2
        rw [if_pos h] at hh
        simpa only [neg_neg] using congrArg Neg.neg hh.symm
      change U04Aux.vec Q (u*u) x.pt=x.pt
      rw [U04Aux.vec_mul,show U04Aux.vec Q u x.pt= -x.pt from hminus]
      exact (map_neg (grp Q u) _).trans ((congrArg Neg.neg hminus).trans (neg_neg _))
    · have hh := hform.2
      rw [if_neg h,neg_neg] at hh
      exfalso
      exact vertex_point_ne_zero Q hx (hp _ (by change grp Q u (Finsupp.mapDomain id _) = _; rw [Finsupp.mapDomain_id,one_smul,←hh]))
  · rintro ⟨hN,hsq⟩
    have hsq' : grp Q u (grp Q u x.pt)=x.pt := (U04Aux.vec_mul Q u u x.pt).symm.trans hsq
    have hminus : grp Q u x.pt= -x.pt := by
      apply eq_neg_of_add_eq_zero_left
      apply hp
      change grp Q u (Finsupp.mapDomain id _) = _
      rw [Finsupp.mapDomain_id,map_add,hsq',one_smul,add_comm]
    have hp' := hform.2
    rw [if_pos (hr.2 hN),hminus,neg_neg] at hp'
    have hr' := hform.1
    rw [if_pos (hr.2 hN)] at hr'
    obtain ⟨i,hi,hxi⟩ := hN
    refine congrArg₂ CPFVtx.mk (hr'.trans ?_) hp'
    change Finsupp.mapDomain δ x.root=x.root
    rw [hxi]
    change Finsupp.lmapDomain ℝ ℝ δ (-simpleRoot i)=_
    rw [map_neg,show (Finsupp.lmapDomain ℝ ℝ δ) (simpleRoot i)=simpleRoot (δ i) from (F58.XjApi.simpleRoot_mapDomain δ i).symm,
      ho i,opp_fixes_minus_ray Q u i hx hxi hminus]

theorem fixed_atom_singleton {V : Type*} [LinearOrder V] {Y : Finset (Finset V)}
    {T : V → V} (hY : IsComplex Y) {s : Finset (AtomOf V)} (hs : s∈orbitC Y T)
    (hf : ∀x∈s.biUnion AtomOf.val,T x=x) {a : AtomOf V} (ha : a∈s) :
    ∃ x, a.val={x} ∧ T x=x := by
  classical
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 ha)
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp ht).2.1
  have hev : t=a.val := congrArg AtomOf.val he
  have hfx := hf x (Finset.mem_biUnion.mpr ⟨a,ha,hev ▸ hx⟩)
  have h := (Finset.mem_filter.mp ht).2.2.2 {x}
    (hY.2 _ (Finset.mem_filter.mp ht).1 _ (Finset.singleton_subset_iff.mpr hx))
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _) (by simp [hfx])
  exact ⟨x,hev ▸ h.symm,hfx⟩

theorem orbit_of_fixed_singletons {V : Type*} [LinearOrder V] {Y : Finset (Finset V)}
    {T : V→V} (hY : IsComplex Y) {s : Finset (AtomOf V)} (hs : s.biUnion AtomOf.val∈Y)
    (h : ∀a∈s,∃x,a.val={x} ∧ T x=x) : s∈orbitC Y T := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hs⟩
  intro a ha
  obtain ⟨x,hx,hf⟩ := h a ha
  have hv : {x}∈Y := hY.2 _ hs _ (Finset.singleton_subset_iff.mpr
    (Finset.mem_biUnion.mpr ⟨a,ha,hx ▸ Finset.mem_singleton_self _⟩))
  have hat : {x}∈atoms Y T := by
    refine Finset.mem_filter.mpr ⟨hv,Finset.singleton_nonempty _,by simp [hf],?_⟩
    intro t _ ht hn _
    obtain ⟨a,ha⟩ := hn
    exact Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (ht ha)) ▸ ha))
  exact Finset.mem_map.mpr ⟨{x},hat,by cases a; exact congrArg AtomOf.mk hx.symm⟩

theorem fixed_conjugate_face {G : F16.Refl} {δ : Equiv.Perm Q.B}
    (hp : FixTriv Q u 1 1) (e : Equiv.Perm (CPFVtx Q.B))
    (he : ∀s : Finset (CPFVtx Q.B),s.image e∈cpf Q.cs Q.chi ↔ s∈cpf Q.cs Q.chi)
    (hT : ∀ x∈verts (cpf Q.cs Q.chi),e (pieceT Q (some F) u 1 x)=turned Q G u δ (e x))
    {s : Finset (AtomOf (CPFVtx Q.B))} (hs : s∈orbitC (cpf Q.cs Q.chi) (turned Q G u δ)) :
    ∀x∈s.biUnion AtomOf.val,turned Q G u δ x=x := by
  classical
  let Y := cpf Q.cs Q.chi
  have back (t : Finset (CPFVtx Q.B)) : t.image e.symm∈Y ↔ t∈Y := by
    simpa [Finset.image_image] using (he (t.image e.symm)).symm
  have hb (x : CPFVtx Q.B) (hx : x∈verts Y) : e.symm (turned Q G u δ x)=pieceT Q (some F) u 1 (e.symm x) := by
    have hv : {e.symm x}∈Y := by simpa using (back {x}).2 (Finset.mem_filter.mp hx).2
    apply e.injective
    simpa using (hT _ (F16.cpf_face_subset_verts Q.cs Q.chi _ hv (Finset.mem_singleton_self _))).symm
  have hs' := HalfTurn.mem_orbit_image (F16.cpf_isComplex Q.cs Q.chi) e.symm back hb hs
  intro x hx
  have hxx : e.symm x∈(s.image (HalfTurn.onAtom e.symm)).biUnion AtomOf.val := by
    obtain ⟨a,ha,hax⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ hax⟩
  have fix' := plus_trivial_fix_vertex Q F u hp hs' hxx
  have hxv := F16.cpf_face_subset_verts Q.cs Q.chi _ (Finset.mem_filter.mp hs).2 hx
  exact e.symm.injective ((hb x hxv).trans fix')

theorem even_plus_Npiece {m : ℕ} (hm : Q.chi.order=2*m) (hp : FixTriv Q u 1 1) :
    ∃ G : F16.Refl, SimpIso (piece Q (some F) u 1) (Npiece Q G (u*u)) := by
  classical
  obtain ⟨δ,hδ,hc⟩ := even_opp_perm Q hm
  obtain ⟨G,e,he,hT⟩ := even_intertwiner Q F u hm δ hδ
  let T := turned Q G u δ
  let Y := cpf Q.cs Q.chi
  let Z := orbitC Y T
  have hiso : SimpIso (piece Q (some F) u 1) Z :=
    HalfTurn.orbit_conjugacy (F16.cpf_isComplex Q.cs Q.chi) e he hT
  refine ⟨G,?_⟩
  suffices eq : Z=Npiece Q G (u*u) by rwa [←eq]
  ext s
  change s∈orbitC Y T ↔ s∈(piece Q (some G) (u*u) 1).filter _
  rw [Finset.mem_filter]
  constructor
  · intro hs
    have hfix := fixed_conjugate_face Q F u hp e he hT hs
    have hun : s.biUnion AtomOf.val∈Y := (Finset.mem_filter.mp hs).2
    have hxfix {x : CPFVtx Q.B} (hx : x∈s.biUnion AtomOf.val) :=
      (turned_fixed Q G u hm δ hδ hc hp (F16.cpf_face_subset_verts Q.cs Q.chi _ hun hx)).1 (hfix x hx)
    constructor
    · apply orbit_of_fixed_singletons (F16.cpf_isComplex Q.cs Q.chi) hun
      intro a ha
      obtain ⟨x,hx,_⟩ := fixed_atom_singleton (F16.cpf_isComplex Q.cs Q.chi) hs hfix ha
      have hx' := Finset.mem_biUnion.mpr ⟨a,ha,hx ▸ Finset.mem_singleton_self _⟩
      obtain ⟨hN,hp'⟩ := hxfix hx'
      have hf := U04Aux.vertex_formula Q G (u*u) x (F16.cpf_face_subset_verts Q.cs Q.chi _ hun hx')
      rw [if_pos hN,if_pos hN] at hf
      exact ⟨x,hx,congrArg₂ CPFVtx.mk hf.1 (hf.2.trans hp')⟩
    · intro a ha
      obtain ⟨x,hx,_⟩ := fixed_atom_singleton (F16.cpf_isComplex Q.cs Q.chi) hs hfix ha
      refine ⟨hx ▸ Finset.singleton_nonempty _,fun y hy => (hxfix (Finset.mem_biUnion.mpr ⟨a,ha,hy⟩)).1⟩
  · rintro ⟨hs,hNeg⟩
    have hun := U04Aux.cpf_union Q G (u*u) hs
    have hN {x : CPFVtx Q.B} (hx : x∈s.biUnion AtomOf.val) : U04Aux.negLabel Q G x.root := by
      obtain ⟨a,ha,hax⟩ := Finset.mem_biUnion.mp hx
      exact (hNeg a ha).2 x hax
    have hfix (x : CPFVtx Q.B) (hx : x∈s.biUnion AtomOf.val) : pieceT Q (some G) (u*u) 1 x=x := by
      obtain ⟨i,hi,hr⟩ := hN hx
      exact F16.cpf_root_injOn Q.cs Q.chi _ hun _ (U04Aux.partner_mem Q G (u*u) hs hx) x hx
        (U04Aux.fixed_N_label Q G (u*u) i hi x hr)
    apply orbit_of_fixed_singletons (F16.cpf_isComplex Q.cs Q.chi) hun
    intro a ha
    obtain ⟨x,hx,hfx⟩ := fixed_atom_singleton (F16.cpf_isComplex Q.cs Q.chi) hs hfix ha
    have hx' := Finset.mem_biUnion.mpr ⟨a,ha,hx ▸ Finset.mem_singleton_self _⟩
    have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hun hx'
    have hh := (U04Aux.vertex_formula Q G (u*u) x hv).2
    rw [hfx,if_pos (hN hx')] at hh
    exact ⟨x,hx,(turned_fixed Q G u hm δ hδ hc hp hv).2 ⟨hN hx',hh.symm⟩⟩

theorem some_block_order : ∃ o, IsBlockOrder Q L o := U04Aux.exists_block_order Q L

theorem plus_of_square_count (hp : FixTriv Q u 1 1)
    (hcount : Even Q.chi.order → ∀ (G : Refl) (v : Q.G) (S : Finset Q.B), FixTriv Q v 1 1 → IsNF Q S (v*v) 1 →
      ∃ m : ℕ, ∀ b z, IsBlockMin Q S b z → (∀ k, DR Q z k → k∈U04Aux.negativeTypes Q G (v*v) S b) →
        (U04Aux.negativeTypes Q G (v*v) S b).card=m) : LowerVanishing (piece Q (some F) u 1) := by
  classical
  rcases Nat.even_or_odd Q.chi.order with ⟨m,hm⟩ | hod
  · have hm' : Q.chi.order=2*m := by omega
    obtain ⟨g,S,hnf⟩ := normalize_untwisted Q (u*u)
    let v := g*u*g⁻¹
    have hnf' : IsNF Q S (v*v) 1 := by
      rw [show v*v=g*(u*u)*g⁻¹ from by dsimp [v]; group]
      exact hnf
    have hp' : FixTriv Q v 1 1 := by
      intro x hx
      change grp Q v (Finsupp.mapDomain id x)=_ at hx
      rw [Finsupp.mapDomain_id,one_smul] at hx
      have hh : grp Q g (grp Q u (grp Q g⁻¹ x))=x := by
        exact ((U04Aux.vec_mul Q g u _).symm.trans ((U04Aux.vec_mul Q (g*u) g⁻¹ _).symm.trans hx))
      have he : grp Q u (grp Q g⁻¹ x)=grp Q g⁻¹ x := by
        have he' := congrArg (grp Q g⁻¹) hh
        simpa only [grp,F16.Glue.geometricRepresentation_inv_apply_apply] using he'
      have h0 := hp (grp Q g⁻¹ x) (by change grp Q u (Finsupp.mapDomain id _) = _; rwa [Finsupp.mapDomain_id,one_smul])
      have hx0 := congrArg (grp Q g) h0
      simpa only [grp,F16.Glue.geometricRepresentation_apply_inv_apply,map_zero] using hx0
    obtain ⟨G,he⟩ := even_plus_Npiece Q F v hm' hp'
    obtain ⟨n,hC⟩ := hcount ⟨m,hm⟩ G v S hp' hnf'
    obtain ⟨o,hO⟩ := some_block_order Q S
    have hK := Npiece_lower_of_count Q G (v*v) S o hnf' hO n hC
    exact (F16.Glue.simpIso_lowerVanishing _ _ (conjugate_piece Q F u g)).2 ((F16.Glue.simpIso_lowerVanishing _ _ he).2 hK)
  · rw [odd_order_plus_empty Q F u hod hp]
    intro i hi
    apply face_range_vanish
    intro s hs
    have hs' := Finset.mem_singleton.mp hs
    subst s
    simp only [dim,Finset.sup_singleton,Finset.card_empty,Nat.cast_zero,zero_sub] at hi
    simp only [Finset.card_empty,Nat.cast_zero]
    omega

end Extreme

open Classical in
/-- On an ordinary negative-eigenvalue-free component, the active shelling
blocks all have the same number of negative directions. -/
theorem minus_count (hnf : IsNF Q L u 1) (hn : FixTriv Q u 1 (-1))
    (hz : IsBlockMin Q L b z) (hdes : ∀ k, DR Q z k → k ∈ negativeTypes Q F u L b) :
    (negativeTypes Q F u L b).card =
      (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ L)).card := by
  classical
  obtain ⟨f,hf,hs,hI⟩ := contributing_types Q F L b z hz (negativeTypes Q F u L b)
    (Extreme.negativeTypes_coordinates Q F u L b z hnf hz)
    (fun i hi hd => hi (hdes i hd))
  rw [hI]
  exact complement_count_of_fixMinus Q F u L hnf hn f hf z hs

theorem minus_estimates (hnf : IsNF Q L u 1) (hn : FixTriv Q u 1 (-1))
    (ho : IsBlockOrder Q L tb) :
    LowerVanishing (piece Q (some F) u 1) ∧
    ∀ b z, IsBlockMin Q L b z → (¬ ∃ w, tb w < tb b) →
      Ablk Q F u 1 L b = ∅ → dim (piece Q (some F) u 1) ≤ -1 := by
  classical
  exact Extreme.minus_of_contributing_count Q F u L tb hnf hn ho _
    (fun b z hz hd => minus_count Q F u L b z hnf hn hz hd)

open Classical in
/-- The colour count for the negative subcomplex after a half turn. -/
theorem square_count (hnf : IsNF Q L (u*u) 1) (hp : FixTriv Q u 1 1)
    (m : ℕ) (hm : Q.chi.order = 2*m)
    (hz : IsBlockMin Q L b z) (hdes : ∀ k, DR Q z k → k ∈ negativeTypes Q F (u*u) L b) :
    (negativeTypes Q F (u*u) L b).card =
      (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ L)).card := by
  classical
  obtain ⟨D,hD,hcol⟩ := Extreme.even_opp_perm Q hm
  let w := longest Q.cs Set.univ
  have hsimple (i : Q.B) : vec Q w (simpleRoot i) = -simpleRoot (D i) := by
    rw [hD]; exact F9.longest_simpleRoot Q.cs i
  have hw₂ : w*w=1 := by
    let c := Q.chi.prod true * Q.chi.prod false
    rw [show w=c^m from Extreme.HalfTurn.longest_power Q hm,←pow_add,show m+m=Q.chi.order by omega]
    exact pow_orderOf_eq_one c
  have hdd (i : Q.B) : D (D i) = i := by
    have h := vec_mul Q w w (simpleRoot i)
    rw [hw₂,hsimple] at h
    change grp Q 1 (simpleRoot i) = grp Q w (-simpleRoot (D i)) at h
    rw [map_neg,show grp Q w (simpleRoot (D i)) = _ from hsimple (D i),neg_neg] at h
    simp only [grp,map_one,Module.End.one_apply] at h
    exact (neg_simple_inj Q (congrArg Neg.neg h)).symm
  have hAdj {i k : Q.B} (h : (coxeterGraph Q.M).Adj i k) : (coxeterGraph Q.M).Adj (D i) (D k) := by
    have hne := h.ne
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    refine ⟨D.injective.ne hne,Or.inl ?_⟩
    intro h2
    have hh := F16.Glue.geometricForm_geometricRepresentation Q.cs w (simpleRoot i) (simpleRoot k)
    change F16.CoxeterMatrix.geometricForm Q.M (vec Q w _) (vec Q w _) = _ at hh
    rw [hsimple,hsimple] at hh
    simp only [map_neg,LinearMap.neg_apply,neg_neg] at hh
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,h2] at hh
    have H := dgOffDiag Q i k hne
    rw [if_pos h] at H
    norm_num [Real.cos_pi_div_two] at hh
    linarith
  obtain ⟨f,hf,ht,hI⟩ := contributing_types Q F L b z hz (negativeTypes Q F (u*u) L b)
    (Extreme.negativeTypes_coordinates Q F (u*u) L b z hnf hz) (fun i hi hd => hi (hdes i hd))
  rw [hI]
  obtain ⟨hl,hr,he⟩ := opposition_transport Q u L D w hsimple z f ht (square_normal_negative Q u L hnf hp)
  obtain ⟨k,hk,hu,hminus⟩ := opposition_split Q u L D w hsimple
    (Extreme.HalfTurn.opposition_linear Q D hD) hnf hp
  exact complement_count_of_square Q F u L hp D hcol hAdj hdd f hf z ht hl hr he k hk hu hminus

theorem plus_lower (hp : FixTriv Q u 1 1) : LowerVanishing (piece Q (some F) u 1) := by
  classical
  apply Extreme.plus_of_square_count Q F u hp
  rintro ⟨m,hm⟩ G v S hv hs
  exact ⟨_,fun b z hz hd => square_count Q G v S b z hs hv m (by omega) hz hd⟩

end U04Aux

theorem unitProof_Thm6_Untw : Thm6_Untw := by
  classical
  intro Q F u L hnf hm hc hp tb ho b z hz hr
  by_cases hA : Ablk Q F u 1 L b = ∅
  · obtain ⟨hM,hO⟩ := U04Aux.nfree_pairs Q F u L tb b hA
    simpa only [CoreAt,hM,hO,hA,Finset.card_empty,Nat.cast_zero,sub_zero] using
      U04Aux.mixed_nfree_step Q F u L tb b z hnf hm le_rfl hc ho hz hA
  · have hne := Finset.nonempty_iff_ne_empty.mpr hA
    have he := U04Aux.nonempty_has_earlier Q F u L tb b z ho hz hne hr
    let K := piece Q (some F) u 1
    let A := Ablk Q F u 1 L b
    let M := Mblk Q F u 1 L b
    let M' := Mpblk Q F u 1 L tb b
    apply (U04Aux.step_iff_below M M' (dim K - A.card)
      (fun _ hs => U04Aux.complementary_card_bound Q F u L b hnf hs)).2
    by_cases hd : dim K - A.card ≤ -1
    · exact fun i hi => U04Aux.homology_below_neg_one (M \ M') i (hi.trans_le hd)
    by_cases hold : M ⊆ M'
    · have heq : M = M' := Finset.Subset.antisymm hold (fun _ hs => (Finset.mem_filter.mp hs).1)
      rw [heq]
      exact fun i hi => (U04Aux.equal_step M' (dim K - A.card)).1 i hi.ne
    let I := U04Aux.negativeTypes Q F u L b
    let J := Finset.univ \ I
    obtain ⟨G,inst,N,cs,χ,ι,hM,hcol,hi,hin,hrange⟩ := U04Aux.restrict_types Q I
    letI : Group G := inst
    letI : Finite G := Finite.of_injective ι hin
    let e : J → Q.B := Subtype.val
    have hrange' (i : Q.B) : i ∉ I ↔ ∃ j : J, e j = i := by
      constructor
      · intro h
        exact ⟨⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩,rfl⟩
      · rintro ⟨j,rfl⟩
        exact (Finset.mem_sdiff.mp j.property).2
    obtain ⟨P,hP,hbij,hcard,_⟩ := U04Aux.component_presentation cs χ
    obtain ⟨v,hv,hmap⟩ := U04Aux.parabolic_action_link_data Q F u L b hnf cs χ e
      Subtype.val_injective hrange' hM hcol ι hi
    obtain ⟨vs,rfl⟩ := hbij.2 v
    let Y := orbitC (cpf cs χ) (U04Aux.restrictedAction cs χ (pelt P vs) (U04Aux.jColour F))
    let idx := U04Aux.sheetIndex Q F u L b ι
    let U := U04Aux.sheetLayer cs χ Y (fun g => tb (idx g) = tb b)
    let O := U04Aux.sheetLayer cs χ Y (fun g => tb (idx g) < tb b)
    obtain ⟨hiso,hpair⟩ := U04Aux.parabolic_time_pair Q F u L tb b cs χ e
      Subtype.val_injective hrange' hM hcol ι hi hnf ho (pelt P vs) hmap
    have hdim : dim K - A.card = dim Y := by
      rw [← hp (Ablk Q F u 1 L b) (U04Aux.negative_face Q F u L b hnf)
        ⟨hne, fun a ha => (Finset.mem_filter.mp ha).2⟩]
      exact (F11.simpIso_homIso _ _ hiso).1
    suffices step : ∀ i < dim Y, Subsingleton (relHomology U O i) by
      intro i hi
      haveI := step i (hdim ▸ hi)
      exact (Classical.choice (hpair i)).injective.subsingleton
    have hrank (j : Fin P.r) : Fintype.card (P.Q j).B ≤ Fintype.card Q.B := by
      calc
        _ ≤ rankP P := Finset.single_le_sum (fun (k : Fin P.r) _ => Nat.zero_le (Fintype.card (P.Q k).B)) (Finset.mem_univ j)
        _ = Fintype.card J := hcard
        _ ≤ _ := Fintype.card_le_of_injective e Subtype.val_injective
    apply U04Aux.sheet_step_of_extreme_factors Q F u L tb b P hP e Subtype.val_injective hrange' hM hcol ι hi
      hnf ho hrange hbij.2 vs hv hmap hrank hc

    · intro j w
      dsimp only
      exact U04Aux.plus_lower (P.Q j) F _
    · intro j w S
      dsimp only
      intro hNF hA t ht hminus hf
      obtain ⟨z₁,hz₁⟩ := U04Aux.exists_min_frame (P.Q j) S w
      exact (U04Aux.minus_estimates (P.Q j) F _ S t hNF hminus ht).2 w z₁ hz₁ hf hA

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U05RAux

/-- `κ = 0` is attained: some `g ∈ Q_L` has `g b c_w = 1`. -/
theorem kap_zero_mem (Q : CoxFactor) (L : Finset Q.B) (b : Q.G) (h : kap Q L b = 0) :
    ∃ g ∈ F16.parabolic Q.cs ↑L, g * b * cw Q = 1 := by
  have hne : ({n | ∃ g ∈ F16.parabolic Q.cs ↑L, Q.cs.length (g * b * cw Q) = n} : Set ℕ).Nonempty :=
    ⟨_, 1, Subgroup.one_mem _, rfl⟩
  have hm := Nat.sInf_mem hne
  unfold kap at h
  rw [h] at hm
  obtain ⟨g, hg, hl⟩ := hm
  exact ⟨g, hg, Q.cs.length_eq_zero_iff.mp hl⟩

/-- `O_β` is void at the first block. -/
theorem oblk_first (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ)
    (b : Q.G) (htb : IsBlockOrder Q L tb) (hmin : IsBlockMin Q L b 1) : Oblk Q F u 1 L tb b = ∅ := by
  classical
  obtain ⟨⟨g0, hg0, h1⟩, hlen⟩ := hmin
  have hk : kap Q L b = 0 := by rw [← hlen]; exact Q.cs.length_one
  by_contra hne
  obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  simp only [Oblk, Kbefore, Finset.mem_filter] at hσ
  obtain ⟨_, _, b', hlt, _⟩ := hσ
  rcases Nat.eq_zero_or_pos (kap Q L b') with h0 | hpos
  · obtain ⟨g, hg, hgb⟩ := kap_zero_mem Q L b' h0
    have e : g * b' = g0 * b := mul_right_cancel (hgb.trans h1)
    have hmem : b' * b⁻¹ ∈ F16.parabolic Q.cs ↑L := by
      have h2 : b' * b⁻¹ = g⁻¹ * g0 := by
        calc b' * b⁻¹ = g⁻¹ * (g * b') * b⁻¹ := by group
          _ = g⁻¹ * (g0 * b) * b⁻¹ := by rw [e]
          _ = g⁻¹ * g0 := by group
      rw [h2]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hg0
    have := (htb.1 b b').mpr hmem
    omega
  · have := htb.2 b b' (hk ▸ hpos)
    omega

variable {V : Type*} [LinearOrder V]

/-- With `O` void the step is the reduced homology: (G) and `dim U = d` give a free step in degree `d`. -/
theorem step_void (U : Finset (Finset V)) (d : ℤ) (hG : GoodG U) (hd : dim U = d) :
    StepGood U ∅ d := by
  classical
  have hG' : GoodG (U \ ∅) := by rw [Finset.sdiff_empty]; exact hG
  have hd' : dim (U \ ∅) = d := by rw [Finset.sdiff_empty]; exact hd
  obtain ⟨hlow, hfree⟩ := hG'
  constructor
  · intro n hn
    show Subsingleton (homology (U \ ∅) n)
    rcases lt_or_gt_of_ne hn with h | h
    · exact hlow n (by rw [hd']; exact h)
    · have : IsEmpty (faces (U \ ∅) n) := ⟨fun t => by
        obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.property
        have hle := Finset.le_sup (f := Finset.card) ht
        unfold dim at hd'
        omega⟩
      infer_instance
  · show Module.Free ℤ (homology (U \ ∅) d)
    rw [hd'] at hfree
    exact hfree

end U05RAux

theorem unitProof_CoreFirst_rel : CoreFirst_rel := by
  classical
  intro hFG hFD Q F u L hNF hMix tb htb b z hmin hcore hz
  have hz' : z = 1 := hz
  subst hz'
  unfold CoreAt
  rw [U05RAux.oblk_first Q F u L tb b htb hmin]
  exact U05RAux.step_void _ _ (hFG Q F u L hNF hMix b hmin hcore) (hFD Q F u L hNF hMix b hmin hcore)

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U07Aux

/-- The common-face coefficients of positive weight suffice for this test. -/
theorem abs_wall_of_sign {ι : Type*} (W : Finset ι) (c f : ι → ℝ) {ta tb A B : ℝ}
    (ha : 0 ≤ ta) (hb : 0 ≤ tb) (h : ta * A + tb * B = ∑ i ∈ W, c i * f i)
    (hs : (∀ i ∈ W, 0 < c i → 0 ≤ f i) ∨ (∀ i ∈ W, 0 < c i → f i ≤ 0)) :
    ∑ i ∈ W, c i * |f i| ≤ ta * |A| + tb * |B| := by
  rcases hs with hs | hs
  · calc
      _ ≤ ∑ i ∈ W, c i * f i := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hc : 0 < c i
        · rw [abs_of_nonneg (hs i hi hc)]
        · exact mul_le_mul_of_nonpos_left (le_abs_self _) (le_of_not_gt hc)
      _ = _ := h.symm
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) ha)
                          (mul_le_mul_of_nonneg_left (le_abs_self _) hb)
  · calc
      _ ≤ ∑ i ∈ W, -(c i * f i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_neg]
        by_cases hc : 0 < c i
        · rw [abs_of_nonpos (hs i hi hc)]
        · exact mul_le_mul_of_nonpos_left (neg_le_abs _) (le_of_not_gt hc)
      _ = -(ta * A + tb * B) := by rw [Finset.sum_neg_distrib, h]
      _ = ta * (-A) + tb * (-B) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (neg_le_abs _) ha)
                          (mul_le_mul_of_nonneg_left (neg_le_abs _) hb)

theorem eval_wall (Q : CoxFactor) (r : Q.B →₀ ℝ) {W : Finset (Q.B →₀ ℝ)}
    {a b : Q.B →₀ ℝ} {ta tb : ℝ} {c : (Q.B →₀ ℝ) → ℝ}
    (heq : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ i ∈ W, c i • HXRF.lam Q i) :
    ta * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r +
      tb * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q b) r =
      ∑ i ∈ W, c i * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q i) r := by
  let e := (F16.CoxeterMatrix.geometricForm Q.M).flip r
  simpa [e, map_add, map_smul, map_sum] using congrArg (fun x => e x) heq

theorem wall_card (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a : Q.B →₀ ℝ}
    (ha : a ∉ W) (hC : IsCluster Q (insert a W)) : W.card + 1 = Fintype.card Q.B := by
  obtain ⟨_, g, hg, hsub, hcard⟩ := F60.gamma_pure Q.cs Q.chi _ hC.1
  rw [← hC.2 g hg hsub, Finset.card_insert_of_notMem ha] at hcard
  exact hcard

theorem small_common_face {ι : Type*} (W : Finset ι) (c f : ι → ℝ) (h : W.card ≤ 1) :
    (∀ i ∈ W, 0 < c i → 0 ≤ f i) ∨ (∀ i ∈ W, 0 < c i → f i ≤ 0) := by
  classical
  by_cases hn : ∃ i ∈ W, f i < 0
  · obtain ⟨i, hi, hneg⟩ := hn
    right
    intro j hj _
    rw [Finset.card_le_one.mp h j hj i hi]
    exact hneg.le
  · exact Or.inl (fun i hi _ => le_of_not_gt (fun hneg => hn ⟨i, hi, hneg⟩))

theorem conv_le_two (Q : CoxFactor) (hq : Fintype.card Q.B ≤ 2) : CONV Q := by
  intro r _ W a b ha _ _ hC _ ta tb c hta htb heq
  apply abs_wall_of_sign W c (fun w => F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) r)
    hta.le htb.le (eval_wall Q r heq)
  have hcard := wall_card Q ha hC
  exact small_common_face W _ _ (by omega)

theorem block_coord (Q : CoxFactor) (e : Bool) (v : Q.B →₀ ℝ) (i : Q.B) :
    (grp Q (Q.chi.prod e) v) i =
      if Q.chi.colour i = e then v i - 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v else v i := by
  classical
  let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hv := congrArg (fun z : Q.B →₀ ℝ => z i) (F20.Glue.prod_apply Q.cs χ e v)
  change grp Q (Q.chi.prod e) v i =
    (v - ∑ j ∈ Finset.univ.filter (fun j => Q.chi.colour j = e),
      (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) v) • simpleRoot j) i at hv
  rw [hv, Finsupp.sub_apply]
  change v i - (Finsupp.applyAddHom i) _ = _
  rw [map_sum]
  by_cases hi : Q.chi.colour i = e <;>
    simp [hi, simpleRoot, Finsupp.single_apply]

theorem lam_coord (Q : CoxFactor) (a : Q.B →₀ ℝ) (i : Q.B) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) (simpleRoot i) =
      if Q.chi.colour i = true then a i else -a i := by
  let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hw : Q.chi.prod false * Q.chi.prod false = 1 := F20.Glue.prod_mul_self Q.cs χ false
  let y := HXRF.lam Q a
  have h1 : grp Q (Q.chi.prod false) y = xv Q.chi a := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ (F16.CoxeterSystem.geometricRepresentation Q.cs _ _) = _
    rw [← Module.End.mul_apply, ← map_mul, cw, hw, map_one, Module.End.one_apply]
  have h2 := (F16.one_sub_cox_bijective Q.cs Q.chi).2 a
  rw [map_mul, Module.End.mul_apply] at h2
  change xv Q.chi a - grp Q (Q.chi.prod true) y = a at h2
  rw [← h1] at h2
  have h := congrArg (fun z : Q.B →₀ ℝ => z i) h2
  change grp Q (Q.chi.prod false) y i - grp Q (Q.chi.prod true) y i = a i at h
  rw [block_coord, block_coord] at h
  have hc : F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) (simpleRoot i) =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y := F20.Glue.geometricForm_comm _ _
  rw [hc]
  cases he : Q.chi.colour i <;> simp [he] at h ⊢ <;> linarith

theorem compat_neg_simple (Q : CoxFactor) (i : Q.B) (b : Q.B →₀ ℝ) (hb : b ∈ aPos Q.cs)
    (hc : Compat Q.chi (-simpleRoot i) b) : b i = 0 := by
  exact (F49.C1Api.compat_neg_simple Q.cs Q.chi i b hb).mp hc

/-- Signed simple coordinates of an almost-positive root paired with an arbitrary vector. -/
theorem lam_pairing (Q : CoxFactor) (a r : Q.B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r =
      ∑ i, (if Q.chi.colour i = true then a i else -a i) * r i := by
  classical
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs =>
    simp only [map_add, mul_add, Finsupp.add_apply, Finset.sum_add_distrib, hr, hs]
  | single j b =>
    have h : Finsupp.single j b = b • simpleRoot j := by
      simp [simpleRoot, Finsupp.smul_single]
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.single_eq_same, h, map_smul, smul_eq_mul, ← lam_coord Q a j]
      ring
    · intro i _ hij
      simp [hij.symm]
    · simp

theorem root_sign (Q : CoxFactor) (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) :
    IsNonneg r ∨ IsNonneg (-r) := by
  obtain ⟨w, i, rfl⟩ := hr
  rcases Q.cs.length_mul_simple w i with h | h
  · exact Or.inl (F20.Glue.nonneg_of_length_lt Q.cs w i (by omega))
  · right
    have hs : w * Q.cs.simple i * Q.cs.simple i = w := by simp [mul_assoc]
    have hn := F20.Glue.nonneg_of_length_lt Q.cs (w * Q.cs.simple i) i (by rw [hs]; omega)
    rw [F20.Glue.geometricRepresentation_mul_apply, F20.Glue.geometricRepresentation_simple_apply,
      F20.Glue.geometricForm_simpleRoot_self] at hn
    simp only [mul_one, two_smul, sub_add_cancel_left, map_neg] at hn
    exact hn

theorem form_invariant (Q : CoxFactor) (w : Q.G) (x y : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (grp Q w x) (grp Q w y) =
      F16.CoxeterMatrix.geometricForm Q.M x y := by
  obtain ⟨l, rfl⟩ := Q.cs.wordProd_surjective w
  induction l with
  | nil => simp [grp]
  | cons i l ih =>
    rw [CoxeterSystem.wordProd_cons]
    change F20.CoxeterMatrix.geometricForm Q.M
      (F20.CoxeterSystem.geometricRepresentation Q.cs _ x)
      (F20.CoxeterSystem.geometricRepresentation Q.cs _ y) = _
    rw [F20.Glue.geometricRepresentation_mul_apply, F20.Glue.geometricRepresentation_mul_apply,
      F20.Glue.geometricRepresentation_simple_apply, F20.Glue.geometricRepresentation_simple_apply]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      F20.Glue.geometricForm_simpleRoot_self, mul_one]
    rw [F20.Glue.geometricForm_comm (F20.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.wordProd l) x)
      (F20.simpleRoot i)]
    convert ih using 1
    ring_nf
    rfl

theorem root_action (Q : CoxFactor) (w : Q.G) (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) :
    grp Q w r ∈ roots Q.cs := by
  obtain ⟨g, i, rfl⟩ := hr
  exact ⟨w * g, i, DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) w g) _⟩

theorem block_involution (Q : CoxFactor) (e : Bool) (x : Q.B →₀ ℝ) :
    grp Q (Q.chi.prod e) (grp Q (Q.chi.prod e) x) = x := by
  let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hw : Q.chi.prod e * Q.chi.prod e = 1 := F20.Glue.prod_mul_self Q.cs χ e
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ (F16.CoxeterSystem.geometricRepresentation Q.cs _ x) = x
  rw [← Module.End.mul_apply, ← map_mul, hw, map_one, Module.End.one_apply]

theorem lam_iff (Q : CoxFactor) (a y : Q.B →₀ ℝ) :
    HXRF.lam Q a = y ↔ grp Q (Q.chi.prod false) y - grp Q (Q.chi.prod true) y = a := by
  let t := grp Q (Q.chi.prod false)
  let b := grp Q (Q.chi.prod true)
  have hx (z) : xv Q.chi a = z ↔ z - b (t z) = a := by
    let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
    have he := F20.Glue.xv_eq_iff Q.cs χ a z
    rw [map_mul, Module.End.mul_apply] at he
    exact he
  constructor
  · rintro rfl
    change t (t (xv Q.chi a)) - b (t (xv Q.chi a)) = a
    rw [show t (t (xv Q.chi a)) = xv Q.chi a from block_involution Q false _]
    exact (hx _).mp rfl
  · intro h
    have hz : xv Q.chi a = t y := (hx _).mpr (by
      rw [show t (t y) = y from block_involution Q false y]
      exact h)
    change t (xv Q.chi a) = y
    rw [hz]
    exact block_involution Q false y

theorem lam_block (Q : CoxFactor) (a : Q.B →₀ ℝ) (e : Bool) :
    HXRF.lam Q (grp Q (Q.chi.prod e) a) = -grp Q (Q.chi.prod (!e)) (HXRF.lam Q a) := by
  apply (lam_iff Q _ _).mpr
  have hx := (lam_iff Q a _).mp rfl
  conv_rhs => rw [← hx, map_sub]
  cases e <;> simp only [Bool.not_true, Bool.not_false, map_neg, block_involution] <;> abel

def LevelSigns (Q : CoxFactor) (l : ℕ) : Prop :=
  ∀ r ∈ roots Q.cs, (∀ a ∈ lev Q.chi l, 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r) ∨
    (∀ a ∈ lev Q.chi l, F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r ≤ 0)

theorem level_step (Q : CoxFactor) (l l' : ℕ) (e : Bool)
    (he : (grp Q (Q.chi.prod e)) '' lev Q.chi l = lev Q.chi l')
    (h : LevelSigns Q l) : LevelSigns Q l' := by
  intro r hr
  let t := grp Q (Q.chi.prod (!e))
  have hpair (a : Q.B →₀ ℝ) :
      F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (grp Q (Q.chi.prod e) a)) r =
        -F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) (t r) := by
    rw [lam_block, map_neg, LinearMap.neg_apply]
    have hinv := form_invariant Q (Q.chi.prod (!e)) (HXRF.lam Q a) (t r)
    change F16.CoxeterMatrix.geometricForm Q.M (t (HXRF.lam Q a)) (t (t r)) = _ at hinv
    rw [show t (t r) = r from block_involution Q _ _] at hinv
    exact congrArg Neg.neg hinv
  rcases h (t r) (root_action Q _ r hr) with h | h
  · right
    rw [← he]
    rintro _ ⟨a, ha, rfl⟩
    rw [hpair]
    exact neg_nonpos.mpr (h a ha)
  · left
    rw [← he]
    rintro _ ⟨a, ha, rfl⟩
    rw [hpair]
    exact neg_nonneg.mpr (h a ha)

theorem level_base (Q : CoxFactor) (l : ℕ) (hl : l ≤ 1) : LevelSigns Q l := by
  intro r hr
  have pair : ∀ a ∈ lev Q.chi l, ∃ i, 2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r = r i := by
    intro a ha
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
    · change a ∈ (Rphi Q.chi)^[0] '' {a | ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i} at ha
      obtain ⟨b, ⟨i, hi, rfl⟩, rfl⟩ := ha
      refine ⟨i, ?_⟩
      change 2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (-simpleRoot i)) r = _
      rw [lam_pairing]
      rw [Finset.sum_eq_single i]
      · simp [hi, simpleRoot]
      · intro j _ hji
        simp [simpleRoot, hji.symm]
      · simp
    · change a ∈ (Rphi Q.chi)^[0] '' {a | ∃ i, Q.chi.colour i = true ∧ a = simpleRoot i} at ha
      obtain ⟨b, ⟨i, hi, rfl⟩, rfl⟩ := ha
      refine ⟨i, ?_⟩
      change 2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (simpleRoot i)) r = _
      rw [lam_pairing, Finset.sum_eq_single i]
      · simp [hi, simpleRoot]
      · intro j _ hji
        simp [simpleRoot, hji.symm]
      · simp
  rcases root_sign Q r hr with h | h
  · left
    intro a ha
    obtain ⟨i, hi⟩ := pair a ha
    linarith [h i]
  · right
    intro a ha
    obtain ⟨i, hi⟩ := pair a ha
    have hneg : 0 ≤ -(r i) := h i
    linarith

theorem level_signs (Q : CoxFactor) (l : ℕ) (hl : l ≤ Q.chi.order + 1) : LevelSigns Q l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases hbase : l ≤ 1
    · exact level_base Q l hbase
    · let m := l - 2
      have hm : m ≤ Q.chi.order := by dsimp [m]; omega
      have hmid : 1 ≤ Q.chi.order - m := by dsimp [m]; omega
      have hfinal : Q.chi.order + 2 - (Q.chi.order - m) = l := by dsimp [m]; omega
      obtain ⟨hb, hw, _⟩ := F47.blocks_lev Q.cs Q.chi (F44.levels_L1 Q)
      have hprev := ih m (by dsimp [m]; omega) (by omega)
      have hstep := level_step Q _ _ false (hw m hm) hprev
      have hend := level_step Q _ _ true (hb _ hmid (by omega)) hstep
      rwa [hfinal] at hend

theorem one_level_wall (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b r : Q.B →₀ ℝ}
    (hr : r ∈ roots Q.cs) {ta tb : ℝ} {c : (Q.B →₀ ℝ) → ℝ}
    (hta : 0 < ta) (htb : 0 < tb)
    (heq : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w)
    (l : ℕ) (hl : l ≤ Q.chi.order + 1) (hs : ∀ w ∈ W, 0 < c w → w ∈ lev Q.chi l) :
    ∑ w ∈ W, c w * |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) r| ≤
      ta * |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r| +
      tb * |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q b) r| := by
  apply abs_wall_of_sign _ _ _ hta.le htb.le (eval_wall Q r heq)
  exact (level_signs Q l hl r hr).imp (fun h w hw hc => h w (hs w hw hc))
    (fun h w hw hc => h w (hs w hw hc))

theorem face_coord_sign (Q : CoxFactor) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (i : Q.B) :
    (∀ a ∈ f, 0 ≤ a i) ∨ (∀ a ∈ f, a i ≤ 0) := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  obtain ⟨hpos, hcompat⟩ := Finset.mem_filter.mp hf
  have hsub := Finset.mem_powerset.mp hpos
  by_cases h : ∀ a ∈ f, 0 ≤ a i
  · exact Or.inl h
  push Not at h
  obtain ⟨a, ha, hneg⟩ := h
  have hea : a = -simpleRoot i := by
    rcases Finset.mem_union.mp (hsub ha) with hp | hn
    · exact False.elim ((not_lt_of_ge ((Finset.mem_filter.mp hp).2 i)) hneg)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
      by_contra hij
      have hj : j ≠ i := fun he => hij (he ▸ rfl)
      simp [simpleRoot, hj] at hneg
  right
  intro b hb
  by_cases he : a = b
  · simpa [← he] using hneg.le
  · exact le_of_eq (compat_neg_simple Q i b (hsub hb) (hea ▸ hcompat a ha b hb he))

theorem simple_wall (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} (hW : W ∈ gammaC Q.chi)
    (i : Q.B) {a b : Q.B →₀ ℝ} {ta tb : ℝ} {c : (Q.B →₀ ℝ) → ℝ} (hta : 0 < ta) (htb : 0 < tb)
    (heq : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w) :
    ∑ w ∈ W, c w * |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) (simpleRoot i)| ≤
      ta * |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) (simpleRoot i)| +
      tb * |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q b) (simpleRoot i)| := by
  apply abs_wall_of_sign _ _ _ hta.le htb.le (eval_wall Q _ heq)
  rcases face_coord_sign Q hW i with h | h <;> cases hi : Q.chi.colour i
  · right; intro w hw _; have hc := lam_coord Q w i; simp [hi] at hc; linarith [h w hw]
  · left; intro w hw _; have hc := lam_coord Q w i; simp [hi] at hc; linarith [h w hw]
  · left; intro w hw _; have hc := lam_coord Q w i; simp [hi] at hc; linarith [h w hw]
  · right; intro w hw _; have hc := lam_coord Q w i; simp [hi] at hc; linarith [h w hw]

/-- Evaluation of the signed wall relation on arbitrary ray heights. -/
def wallForm (Q : CoxFactor) (a b : Q.B →₀ ℝ) (W : Finset (Q.B →₀ ℝ))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (h : (Q.B →₀ ℝ) → ℝ) : ℝ :=
  ta * h a + tb * h b - ∑ w ∈ W, c w * h w

/-- Wall relations whose positive common-face coefficients all lie on one belt level.
Positive rescaling is included through the freely chosen coefficients. -/
def beltRelations (Q : CoxFactor) : Set (((Q.B →₀ ℝ) → ℝ) → ℝ) :=
  {z | ∃ a b W ta tb c l, 0 < ta ∧ 0 < tb ∧ l ≤ Q.chi.order + 1 ∧
    ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w ∧
    (∀ w ∈ W, 0 < c w → w ∈ lev Q.chi l) ∧ z = wallForm Q a b W ta tb c}

theorem abs_of_decomposition (Q : CoxFactor) (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs)
    {z : ((Q.B →₀ ℝ) → ℝ) → ℝ} (hz : z ∈ AddSubmonoid.closure (beltRelations Q)) :
    0 ≤ z (fun w => |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) r|) := by
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨a, b, W, ta, tb, c, l, ha, hb, hl, he, hc, rfl⟩ := hz
    exact sub_nonneg.mpr (one_level_wall Q hr ha hb he l hl hc)
  | zero => exact le_rfl
  | add x y _ _ hx hy => exact add_nonneg hx hy

theorem decompose_of_positive_sum (Q : CoxFactor) {ι : Type} (I : Finset ι)
    (μ : ι → ℝ) (hμ : ∀ i ∈ I, 0 < μ i) (z : ι → (((Q.B →₀ ℝ) → ℝ) → ℝ))
    (hz : ∀ i ∈ I, z i ∈ beltRelations Q) :
    ∑ i ∈ I, μ i • z i ∈ AddSubmonoid.closure (beltRelations Q) := by
  apply AddSubmonoid.sum_mem
  intro i hi
  apply AddSubmonoid.subset_closure
  obtain ⟨a,b,W,ta,tb,c,l,ha,hb,hl,he,hc,hrow⟩ := hz i hi
  refine ⟨a,b,W,μ i * ta,μ i * tb,fun w => μ i * c w,l,
    mul_pos (hμ i hi) ha, mul_pos (hμ i hi) hb, hl, ?_, ?_, ?_⟩
  · simpa only [smul_add, Finset.smul_sum, smul_smul] using congrArg (fun x => μ i • x) he
  · intro w hw hp
    exact hc w hw ((mul_pos_iff_of_pos_left (hμ i hi)).mp hp)
  · funext h
    rw [hrow]
    change μ i * (_ + _ - _) = _ + _ - _
    simp only [mul_sub, mul_add, Finset.mul_sum, mul_assoc]

theorem relation_on_labels (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b : Q.B →₀ ℝ}
    {ta tb : ℝ} {c : (Q.B →₀ ℝ) → ℝ}
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w) :
    ta • a + tb • b = ∑ w ∈ W, c w • w := by
  let d := grp Q (Q.chi.prod false) - grp Q (Q.chi.prod true)
  have hd (v) : d (HXRF.lam Q v) = v := (lam_iff Q v _).mp rfl
  simpa only [map_add, map_smul, map_sum, hd] using congrArg (fun y => d y) he

theorem coord_zero_of_common_negative (Q : CoxFactor) {f : Finset (Q.B →₀ ℝ)}
    (hf : f ∈ gammaC Q.chi) {i : Q.B} (hi : -simpleRoot i ∈ f)
    {b : Q.B →₀ ℝ} (hb : b ∈ f) (hne : b ≠ -simpleRoot i) : b i = 0 := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  obtain ⟨hsub, hcomp⟩ := Finset.mem_filter.mp hf
  exact compat_neg_simple Q i b (Finset.mem_powerset.mp hsub hb) (hcomp _ hi _ hb hne.symm)

theorem coeff_zero_of_common_negative (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b : Q.B →₀ ℝ}
    (ha : a ∉ W) (hb : b ∉ W) (hA : IsCluster Q (insert a W)) (hB : IsCluster Q (insert b W))
    {ta tb : ℝ} {c : (Q.B →₀ ℝ) → ℝ}
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w)
    {i : Q.B} (hi : -simpleRoot i ∈ W) : c (-simpleRoot i) = 0 := by
  have az := coord_zero_of_common_negative Q hA.1 (Finset.mem_insert_of_mem hi)
    (Finset.mem_insert_self _ _) (fun h => ha (h ▸ hi))
  have bz := coord_zero_of_common_negative Q hB.1 (Finset.mem_insert_of_mem hi)
    (Finset.mem_insert_self _ _) (fun h => hb (h ▸ hi))
  have h := congrArg (Finsupp.applyAddHom i) (relation_on_labels Q he)
  simp only [map_add, map_sum, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
    az, bz, mul_zero, add_zero] at h
  rw [Finset.sum_eq_single_of_mem (-simpleRoot i) hi] at h
  · simpa [simpleRoot] using h
  · intro j hj hne
    rw [coord_zero_of_common_negative Q hA.1 (Finset.mem_insert_of_mem hi)
      (Finset.mem_insert_of_mem hj) hne, mul_zero]

noncomputable def tau (Q : CoxFactor) (e : Bool) : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) :=
  F20.tauC (cs := Q.cs) ⟨Q.chi.colour, Q.chi.comm⟩ e

def NegSimple (Q : CoxFactor) (a : Q.B →₀ ℝ) : Prop := ∃ i, a = -simpleRoot i

theorem tau_invol (Q : CoxFactor) (e : Bool) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    tau Q e (tau Q e a) = a :=
  (F20.tau_eq Q.cs ⟨Q.chi.colour, Q.chi.comm⟩).2.2.2 e a ha

theorem tau_linear (Q : CoxFactor) (e : Bool) (a : Q.B →₀ ℝ) (ha : ¬ NegSimple Q a) :
    tau Q e a = grp Q (Q.chi.prod e) a := by
  unfold tau F20.tauC
  split
  · rename_i hx
    obtain ⟨i, _, hi⟩ := hx
    exact (ha ⟨i, hi⟩).elim
  · rfl

theorem labels_in_ap (Q : CoxFactor) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) :
    f ⊆ aPos Q.cs := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1

theorem tau_face (Q : CoxFactor) (e : Bool) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi) :
    f.image (tau Q e) ∈ gammaC Q.chi := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let F := if e then Refl.S else Refl.SR
  let v := fun a => (⟨a, grp Q 1 (xv Q.chi a)⟩ : CPFVtx Q.B)
  have hcpf : f.image v ∈ cpf Q.cs Q.chi := by
    apply Finset.mem_image.mpr
    exact ⟨(f,1), Finset.mem_product.mpr ⟨hf, Finset.mem_univ _⟩, rfl⟩
  have hsub : f.image v ⊆ verts (cpf Q.cs Q.chi) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hcpf, hz⟩,
      (cpf_isComplex Q.cs Q.chi).2 _ hcpf _ (Finset.singleton_subset_iff.mpr hz)⟩
  have hnew := ((F44.jvtgt Q F).1.2 _ hsub).mp hcpf
  obtain ⟨⟨g,w⟩, hg, he⟩ := Finset.mem_image.mp hnew
  have him := congrArg (Finset.image CPFVtx.root) he
  simp only [Finset.image_image, Function.comp_def] at him
  change g.image id = f.image (fun a => (Fx Q.chi F (v a)).root) at him
  rw [Finset.image_id] at him
  have ht : f.image (tau Q e) = f.image (fun a => (Fx Q.chi F (v a)).root) := by
    apply Finset.image_congr
    intro a ha
    have hτ := F20.tau_eq Q.cs ⟨Q.chi.colour, Q.chi.comm⟩
    cases e with
    | false => exact (hτ.2.2.1 a (labels_in_ap Q hf ha)).symm
    | true => exact (hτ.1 a).symm
  rw [ht, ← him]
  exact (Finset.mem_product.mp hg).1

theorem tau_cluster (Q : CoxFactor) (e : Bool) {f : Finset (Q.B →₀ ℝ)} (hf : IsCluster Q f) :
    IsCluster Q (f.image (tau Q e)) := by
  refine ⟨tau_face Q e f hf.1, ?_⟩
  intro g hg hsub
  apply Finset.eq_of_subset_of_card_le hsub
  obtain ⟨_, f', hf', hsub', hc⟩ := F60.gamma_pure Q.cs Q.chi f hf.1
  rw [← hf.2 f' hf' hsub'] at hc
  rw [Finset.card_image_of_injOn, hc]
  · exact (F60.gamma_pure Q.cs Q.chi g hg).1
  · intro a ha b hb he
    simpa only [tau_invol Q e (labels_in_ap Q hf.1 ha), tau_invol Q e (labels_in_ap Q hf.1 hb)]
      using congrArg (tau Q e) he

theorem tau_pairing (Q : CoxFactor) (e : Bool) (a r : Q.B →₀ ℝ) (ha : ¬ NegSimple Q a) :
    |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (tau Q e a)) (grp Q (Q.chi.prod (!e)) r)| =
      |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q a) r| := by
  rw [tau_linear Q e a ha, lam_block, map_neg, LinearMap.neg_apply, abs_neg, form_invariant]

def PairConv (Q : CoxFactor) (a b : Q.B →₀ ℝ) : Prop :=
  ∀ r ∈ roots Q.cs, ∀ W : Finset (Q.B →₀ ℝ), a ∉ W → b ∉ W → a ≠ b →
    IsCluster Q (insert a W) → IsCluster Q (insert b W) →
    ∀ (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ), 0 < ta → 0 < tb →
    ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w →
    0 ≤ wallForm Q a b W ta tb c (fun w => |F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) r|)

theorem pair_step (Q : CoxFactor) (e : Bool) (a b : Q.B →₀ ℝ)
    (ha : ¬ NegSimple Q a) (hb : ¬ NegSimple Q b) (h : PairConv Q (tau Q e a) (tau Q e b)) :
    PairConv Q a b := by
  classical
  intro r hr W aout bout hab hA hB ta tb c hta htb he
  let t := tau Q e
  let g := grp Q (Q.chi.prod (!e))
  have aap := labels_in_ap Q hA.1 (Finset.mem_insert_self a W)
  have bap := labels_in_ap Q hB.1 (Finset.mem_insert_self b W)
  have wap {w} (hw : w ∈ W) := labels_in_ap Q hA.1 (Finset.mem_insert_of_mem hw)
  have ti {x y} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) (he : t x = t y) : x = y := by
    exact (tau_invol Q e hx).symm.trans ((congrArg t he).trans (tau_invol Q e hy))
  have hs {x} (hx : x ∈ aPos Q.cs) (hxW : x ∉ W) : t x ∉ W.image t := by
    rintro hh
    obtain ⟨y, hy, hey⟩ := Finset.mem_image.mp hh
    exact hxW ((ti (wap hy) hx hey) ▸ hy)
  have hA' : IsCluster Q (insert (t a) (W.image t)) := by
    simpa only [Finset.image_insert] using tau_cluster Q e hA
  have hB' : IsCluster Q (insert (t b) (W.image t)) := by
    simpa only [Finset.image_insert] using tau_cluster Q e hB
  have htinj : Set.InjOn t ↑W := fun x hx y hy => ti (wap hx) (wap hy)
  have hwt {w} (hw : w ∈ W) (hc : c w ≠ 0) : ¬ NegSimple Q w := by
    rintro ⟨i, rfl⟩
    exact hc (coeff_zero_of_common_negative Q aout bout hA hB he hw)
  have hlin {w} (hw : ¬ NegSimple Q w) : HXRF.lam Q (t w) = -(g (HXRF.lam Q w)) := by
    rw [show t w = _ from tau_linear Q e w hw, lam_block]
  have hrel : ta • HXRF.lam Q (t a) + tb • HXRF.lam Q (t b) =
      ∑ w ∈ W.image t, c (t w) • HXRF.lam Q w := by
    rw [Finset.sum_image htinj, hlin ha, hlin hb, smul_neg, smul_neg, ← neg_add]
    have he' := congrArg (fun x => g x) he
    simp only [map_add, map_smul, map_sum] at he'
    rw [he', ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    rw [show t (t w) = w from tau_invol Q e (wap hw)]
    by_cases hc : c w = 0
    · simp [hc]
    · rw [hlin (hwt hw hc), smul_neg]
  have hi := h (g r) (root_action Q _ r hr) (W.image t) (hs aap aout) (hs bap bout)
    (fun hh => hab (ti aap bap hh)) hA' hB' ta tb (fun w => c (t w)) hta htb hrel
  unfold wallForm at hi ⊢
  rw [Finset.sum_image htinj] at hi
  dsimp only [t, g] at hi
  rw [tau_pairing Q e a r ha, tau_pairing Q e b r hb] at hi
  apply le_trans hi
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  rw [tau_invol Q e (wap hw)]
  by_cases hc : c w = 0
  · simp [hc]
  · rw [tau_pairing Q e w r (hwt hw hc)]

theorem reaches_negative (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    ∃ k : ℕ, NegSimple Q ((Rphi Q.chi)^[k] a) := by
  classical
  obtain ⟨l, ⟨hl,hal⟩, _⟩ := (F44.levels_L1 Q).2.1 a ha
  let R := Rphi Q.chi
  let N := Q.chi.order + 2
  have hrepr : ∃ m ≤ N, ∃ i, R^[m] (-simpleRoot i) = a := by
    unfold lev at hal
    split at hal
    · obtain ⟨v, ⟨i, hi, rfl⟩, he⟩ := hal
      exact ⟨l / 2, by dsimp [N]; omega, i, he⟩
    · obtain ⟨v, ⟨i, hi, rfl⟩, he⟩ := hal
      have hfirst : R (-simpleRoot i) = simpleRoot i := by
        change Rphi Q.chi (-simpleRoot i) = _
        unfold Rphi
        split
        · exact neg_neg _
        · split
          · exact neg_neg _
          · rename_i hno
            exact (hno ⟨i, hi, rfl⟩).elim
      refine ⟨l / 2 + 1, by dsimp [N]; omega, i, ?_⟩
      rw [Function.iterate_succ_apply, hfirst]
      exact he
  obtain ⟨m, hm, i, rfl⟩ := hrepr
  refine ⟨N - m, i, ?_⟩
  change R^[N - m] (R^[m] (-simpleRoot i)) = _
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]
  apply (F47.rot_order_gamma Q.cs Q.chi (F44.levels_L1 Q)).1
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem pair_swap (Q : CoxFactor) {a b : Q.B →₀ ℝ} (h : PairConv Q a b) : PairConv Q b a := by
  intro r hr W hb ha hne hB hA tb ta c htb hta he
  have hh := h r hr W ha hb hne.symm hA hB ta tb c hta htb ((add_comm _ _).trans he)
  simpa only [wallForm, add_comm] using hh

theorem conv_of_negative (Q : CoxFactor) (hN : ∀ i b, PairConv Q (-simpleRoot i) b) : CONV Q := by
  have hbase {a b} : NegSimple Q a ∨ NegSimple Q b → PairConv Q a b := by
    rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact hN i _
    · exact pair_swap Q (hN i _)
  have hd (k : ℕ) : ∀ a b, NegSimple Q ((Rphi Q.chi)^[k] a) → PairConv Q a b := by
    induction k with
    | zero => exact fun a b ha => hbase (Or.inl ha)
    | succ k ih =>
      intro a b hk
      by_cases he : NegSimple Q a ∨ NegSimple Q b
      · exact hbase he
      push Not at he
      apply pair_step Q false a b he.1 he.2
      by_cases he' : NegSimple Q (tau Q false a) ∨ NegSimple Q (tau Q false b)
      · exact hbase he'
      push Not at he'
      apply pair_step Q true _ _ he'.1 he'.2
      have hR (x) : Rphi Q.chi x = tau Q true (tau Q false x) :=
        (F20.tau_eq Q.cs ⟨Q.chi.colour, Q.chi.comm⟩).2.1 x
      rw [← hR, ← hR]
      exact ih _ _ (by simpa only [Function.iterate_succ_apply] using hk)
  intro r hr W a b ha hb hab hA hB ta tb c hta htb he
  obtain ⟨k,hk⟩ := reaches_negative Q (labels_in_ap Q hA.1 (Finset.mem_insert_self _ _))
  exact sub_nonneg.mp (hd k a b hk r hr W ha hb hab hA hB ta tb c hta htb he)

theorem reflection_fixed (Q : CoxFactor) (w : Q.G) (i : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (w * Q.cs.simple i * w⁻¹) x = x ↔
      F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot i)) x = 0 := by
  let y := grp Q w⁻¹ x
  have hy : grp Q w y = x := Representation.self_inv_apply _ _ _
  have hinj : Function.Injective (grp Q w) := by
    intro p q hpq
    have he := congrArg (grp Q w⁻¹) hpq
    simpa only [grp, Representation.inv_self_apply] using he
  have hconj : grp Q (w * Q.cs.simple i * w⁻¹) x = grp Q w (grp Q (Q.cs.simple i) y) := by
    simp only [grp, map_mul, Module.End.mul_apply, y]
  have heval : F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot i)) x =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y := by
    conv_lhs => rw [← hy]
    exact form_invariant Q w _ _
  rw [heval, hconj]
  conv_lhs => rhs; rw [← hy]
  rw [hinj.eq_iff]
  change F20.CoxeterSystem.geometricRepresentation Q.cs _ y = y ↔ _
  rw [F20.Glue.geometricRepresentation_simple_apply]
  have hn : F20.simpleRoot i ≠ 0 := by simp [F20.simpleRoot]
  change y - (2 * F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot i) y) • F20.simpleRoot i = y ↔
    F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot i) y = 0
  simp [hn]

theorem wall_normal (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b : Q.B →₀ ℝ}
    (ha : a ∉ W) (hb : b ∉ W) (hA : IsCluster Q (insert a W)) (hB : IsCluster Q (insert b W)) :
    ∃ r ∈ roots Q.cs, (∀ w ∈ W, F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q w) = 0) ∧
      F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q a) ≠ 0 ∧
      F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q b) ≠ 0 := by
  have hst {x} (hx : x ∉ W) (hC : IsCluster Q (insert x W)) :=
    F60.cluster_stab Q.cs Q.chi (insert x W) hC.1
      (by rw [Finset.card_insert_of_notMem hx]; exact wall_card Q hx hC)
  obtain ⟨t, ht, hfix⟩ := (hst ha hA).2 a (Finset.mem_insert_self _ _)
  obtain ⟨w, i, hti⟩ := ht
  let r₀ := grp Q w (simpleRoot i)
  have hr : r₀ ∈ roots Q.cs := ⟨w,i,rfl⟩
  refine ⟨grp Q (cw Q) r₀, root_action Q _ _ hr, ?_⟩
  have hbet (y) : F16.CoxeterMatrix.geometricForm Q.M (grp Q (cw Q) r₀) (HXRF.lam Q y) = 0 ↔
      grp Q t (xv Q.chi y) = xv Q.chi y := by
    change F16.CoxeterMatrix.geometricForm Q.M (grp Q (cw Q) r₀) (grp Q (cw Q) _) = 0 ↔ _
    rw [form_invariant, hti]
    exact (reflection_fixed Q w i _).symm
  have hall (z) (hz : z ∈ W) : grp Q t (xv Q.chi z) = xv Q.chi z := by
    apply (hfix t).mpr (Or.inr rfl)
    simp only [Finset.mem_erase, Finset.mem_insert]
    exact ⟨fun heq => ha (heq ▸ hz), Or.inr hz⟩
  have hnot {x} (hx : x ∉ W) (hC : IsCluster Q (insert x W)) :
      F16.CoxeterMatrix.geometricForm Q.M (grp Q (cw Q) r₀) (HXRF.lam Q x) ≠ 0 := by
    intro hzero
    have ht1 := (hst hx hC).1 t (by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hbet _).mp hzero
      · exact hall y hy)
    have hff : grp Q t r₀ = r₀ := by change F16.CoxeterSystem.geometricRepresentation Q.cs t r₀ = r₀; rw [ht1, map_one, Module.End.one_apply]
    rw [hti] at hff
    have horth := (reflection_fixed Q w i r₀).mp hff
    rw [show F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot i)) r₀ =
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) from form_invariant Q w _ _] at horth
    have hunit : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 :=
      F20.Glue.geometricForm_simpleRoot_self i
    linarith
  exact ⟨fun w hw => (hbet w).mpr (hall w hw), hnot ha hA, hnot hb hB⟩

/-- A root hyperplane contains the wall, and the exchanged rays are strictly on opposite sides. -/
theorem separates_wall (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b : Q.B →₀ ℝ}
    (ha : a ∉ W) (hb : b ∉ W) (hA : IsCluster Q (insert a W)) (hB : IsCluster Q (insert b W))
    {ta tb : ℝ} {c : (Q.B →₀ ℝ) → ℝ} (hta : 0 < ta) (htb : 0 < tb)
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w) :
    ∃ r ∈ roots Q.cs, let f := fun w => F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) r
      (∀ w ∈ W, f w = 0) ∧ ((0 < f a ∧ f b < 0) ∨ (f a < 0 ∧ 0 < f b)) := by
  obtain ⟨r,hr,hw,han,hbn⟩ := wall_normal Q ha hb hA hB
  let f := fun w => F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) r
  have hf (w) : f w = F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q w) :=
    F20.Glue.geometricForm_comm _ _
  have hw' (w) (hwW : w ∈ W) : f w = 0 := (hf w).trans (hw w hwW)
  refine ⟨r,hr,hw',?_⟩
  have he' : ta * f a + tb * f b = ∑ w ∈ W, c w * f w := eval_wall Q r he
  have hsum : (∑ w ∈ W, c w * f w) = 0 := Finset.sum_eq_zero (fun w h => by rw [hw' w h, mul_zero])
  rw [hsum] at he'
  rcases lt_or_gt_of_ne (show f a ≠ 0 from fun h => han ((hf a).symm.trans h)) with hl | hr'
  · right
    refine ⟨hl, ?_⟩
    exact pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hta hl] : 0 < tb * f b) htb.le
  · left
    refine ⟨hr', ?_⟩
    have hneg : tb * f b < 0 := by linarith [mul_pos hta hr']
    by_contra! hfb
    exact (mul_nonneg htb.le hfb).not_gt hneg

theorem cluster_basis (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : IsCluster Q C) (hne : C.Nonempty) :
    ∃ B : Module.Basis (↥C) ℝ (Q.B →₀ ℝ), ∀ j, B j = HXRF.lam Q j := by
  classical
  have hi : LinearIndependent ℝ (fun j : ↥C => HXRF.lam Q j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    let W := C.erase j.1
    have he : insert j.1 W = C := Finset.insert_erase j.2
    have hj : j.1 ∉ W := Finset.notMem_erase _ _
    have hjC : IsCluster Q (insert j.1 W) := by rwa [he]
    obtain ⟨r,_,hw,hn,_⟩ := wall_normal Q hj hj hjC hjC
    let f := F16.CoxeterMatrix.geometricForm Q.M r
    have hval := congrArg f hg
    rw [map_sum, map_zero, Finset.sum_eq_single j] at hval
    · simpa only [map_smul, smul_eq_mul, mul_eq_zero, f, hn, or_false] using hval
    · intro k _ hkj
      have hk : k.1 ∈ W := Finset.mem_erase.mpr ⟨fun e => hkj (Subtype.ext e), k.2⟩
      simp [f, hw _ hk]
    · simp
  obtain ⟨j,hj⟩ := hne
  letI : Nonempty (↥C) := ⟨⟨j,hj⟩⟩
  have hcard := wall_card Q (W := C.erase j) (Finset.notMem_erase j C) (by rwa [Finset.insert_erase hj])
  have hsize : Fintype.card (↥C) = Module.finrank ℝ (Q.B →₀ ℝ) := by
    simpa [Module.finrank_finsupp, Finset.card_erase_add_one hj] using hcard
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hi hsize, fun j => by
    simp [basisOfLinearIndependentOfCardEqFinrank]⟩

theorem cluster_interpolant (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : IsCluster Q C) (hne : C.Nonempty) :
    ∃ L : ((Q.B →₀ ℝ) → ℝ) → ((Q.B →₀ ℝ) →ₗ[ℝ] ℝ),
      ∀ h w, w ∈ C → L h (HXRF.lam Q w) = h w := by
  obtain ⟨B,hB⟩ := cluster_basis Q C hC hne
  refine ⟨fun h => B.constr ℝ (fun j => h j), fun h w hw => ?_⟩
  rw [← hB ⟨w,hw⟩, Module.Basis.constr_basis]

/-- Across one wall the change in linear interpolation is the coefficient of the
departing ray times the wall relation, normalized by its endpoint coefficient. -/
theorem wall_jump (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (a b : Q.B →₀ ℝ)
    (ha : a ∉ W) (hC : IsCluster Q (insert a W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (hta : 0 < ta)
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w) :
    ∃ d : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ, d (HXRF.lam Q a) = 1 ∧ (∀ w ∈ W, d (HXRF.lam Q w) = 0) ∧
      ∀ (h : (Q.B →₀ ℝ) → ℝ) (L L' : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ),
        (∀ w ∈ insert a W, L (HXRF.lam Q w) = h w) →
        (∀ w ∈ insert b W, L' (HXRF.lam Q w) = h w) →
        ∀ x, L x - L' x = (d x / ta) * wallForm Q a b W ta tb c h := by
  classical
  obtain ⟨B,hB⟩ := cluster_basis Q _ hC (Finset.insert_nonempty _ _)
  let j : ↥(insert a W) := ⟨a,Finset.mem_insert_self _ _⟩
  let d := B.coord j
  have hd (k : ↥(insert a W)) : d (B k) = if k = j then 1 else 0 := by
    simp [d, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hdj : d (HXRF.lam Q a) = 1 := by rw [← hB j,hd,if_pos rfl]
  have hdw (w) (hw : w ∈ W) : d (HXRF.lam Q w) = 0 := by
    let k : ↥(insert a W) := ⟨w, Finset.mem_insert_of_mem hw⟩
    have hk : k ≠ j := by
      intro e
      have hwa : w = a := congrArg Subtype.val e
      exact ha (hwa ▸ hw)
    rw [← hB k,hd,if_neg hk]
  refine ⟨d, hdj, hdw, ?_⟩
  intro h L L' hL hL'
  let Z := wallForm Q a b W ta tb c h
  have he' := congrArg L' he
  simp only [map_add,map_smul,map_sum,smul_eq_mul,hL' b (Finset.mem_insert_self _ _)] at he'
  have hsum : (∑ w ∈ W, c w * L' (HXRF.lam Q w)) = ∑ w ∈ W, c w * h w :=
    Finset.sum_congr rfl (fun w hw => by rw [hL' w (Finset.mem_insert_of_mem hw)])
  rw [hsum] at he'
  have hscale : h a - L' (HXRF.lam Q a) = Z / ta := by
    apply (eq_div_iff hta.ne').mpr
    dsimp [Z,wallForm]
    linarith only [he']
  have hmap : L-L' = (Z/ta) • d := by
    apply B.ext
    intro k
    change L (B k) - L' (B k) = Z/ta * d (B k)
    rw [hB]
    rcases Finset.mem_insert.mp k.2 with he | hw
    · rw [he,hdj,hL a (Finset.mem_insert_self _ _), mul_one]
      exact hscale
    · rw [hdw _ hw,hL _ k.2,hL' _ (Finset.mem_insert_of_mem hw)]
      ring
  intro x
  calc L x - L' x = Z/ta * d x := DFunLike.congr_fun hmap x
       _ = _ := by dsimp [Z]; ring

theorem belt_smul (Q : CoxFactor) {z : ((Q.B →₀ ℝ) → ℝ) → ℝ}
    (hz : z ∈ AddSubmonoid.closure (beltRelations Q)) {t : ℝ} (ht : 0 ≤ t) :
    t • z ∈ AddSubmonoid.closure (beltRelations Q) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using (AddSubmonoid.zero_mem (AddSubmonoid.closure (beltRelations Q)))
  induction hz using AddSubmonoid.closure_induction with
  | mem z h =>
    simpa using decompose_of_positive_sum Q ({()} : Finset Unit) (fun _ => t)
      (fun _ _ => ht) (fun _ => z) (fun _ _ => h)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact AddSubmonoid.add_mem _ hx hy

open Classical in
noncomputable def interpolate (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) :
    ((Q.B →₀ ℝ) → ℝ) → ((Q.B →₀ ℝ) →ₗ[ℝ] ℝ) :=
  if H : IsCluster Q C ∧ C.Nonempty then (cluster_interpolant Q C H.1 H.2).choose else 0

theorem interpolate_on (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)} (hC : IsCluster Q C) (h : (Q.B →₀ ℝ) → ℝ)
    (w) (hw : w ∈ C) : interpolate Q C h (HXRF.lam Q w) = h w := by
  rw [interpolate,dif_pos ⟨hC,⟨w,hw⟩⟩]
  apply Exists.choose_spec (cluster_interpolant Q C hC ⟨w,hw⟩) h w hw

/-- A wall in the link contributes its wall functional with a nonnegative factor
when the test vector is on the side of the departing chamber.  It contributes
zero when the test vector lies in the common hyperplane. -/
theorem belt_jump (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (a b x : Q.B →₀ ℝ)
    (ha : a ∉ W) (hC : IsCluster Q (insert a W)) (hD : IsCluster Q (insert b W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (hta : 0 < ta)
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w)
    (hside : ∀ d : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ, d (HXRF.lam Q a) = 1 →
      (∀ w ∈ W, d (HXRF.lam Q w) = 0) →
      d x = 0 ∨ (0 < d x ∧ wallForm Q a b W ta tb c ∈ AddSubmonoid.closure (beltRelations Q))) :
    (fun h => interpolate Q (insert a W) h x - interpolate Q (insert b W) h x) ∈
      AddSubmonoid.closure (beltRelations Q) := by
  obtain ⟨d,hda,hdw,hj⟩ := wall_jump Q W a b ha hC ta tb c hta he
  have ez : (fun h => interpolate Q (insert a W) h x - interpolate Q (insert b W) h x) =
      (d x / ta) • wallForm Q a b W ta tb c := by
    funext h
    exact hj h _ _ (interpolate_on Q hC h) (interpolate_on Q hD h) x
  rw [ez]
  rcases hside d hda hdw with h0 | ⟨hp,hz⟩
  · simp [h0]
  · exact belt_smul Q hz (div_nonneg hp.le hta.le)

/-- Telescoping along a gallery in a rank-two link recovers the entire
wall functional, including its coefficients on the common face. -/
theorem belt_gallery (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (a b : Q.B →₀ ℝ)
    (ha : a ∉ W) (hC : IsCluster Q (insert a W)) (hD : IsCluster Q (insert b W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (hta : 0 < ta)
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w)
    (n : ℕ) (C : ℕ → Finset (Q.B →₀ ℝ)) (h₀ : C 0 = insert a W) (hₙ : C n = insert b W)
    (hstep : ∀ j < n, (fun h => interpolate Q (C j) h (HXRF.lam Q a) -
      interpolate Q (C (j+1)) h (HXRF.lam Q a)) ∈ AddSubmonoid.closure (beltRelations Q)) :
    wallForm Q a b W ta tb c ∈ AddSubmonoid.closure (beltRelations Q) := by
  let Z := fun (j : ℕ) (h : (Q.B →₀ ℝ) → ℝ) => interpolate Q (C j) h (HXRF.lam Q a)
  have htel (m : ℕ) (hm : m ≤ n) : Z 0 - Z m ∈ AddSubmonoid.closure (beltRelations Q) := by
    induction m with
    | zero => simp
    | succ j ih =>
      have H := AddSubmonoid.add_mem _ (ih (by omega)) (hstep j (by omega))
      exact (show (Z 0 - Z j) + (Z j - Z (j+1)) = Z 0 - Z (j+1) by abel) ▸ H
  obtain ⟨d,hda,_,hj⟩ := wall_jump Q W a b ha hC ta tb c hta he
  have heq : ta • (Z 0 - Z n) = wallForm Q a b W ta tb c := by
    funext h
    change ta * (interpolate Q (C 0) h _ - interpolate Q (C n) h _) = _
    rw [h₀,hₙ,hj h _ _ (interpolate_on Q hC h) (interpolate_on Q hD h),hda]
    field_simp
  exact heq ▸ belt_smul Q (htel n le_rfl) hta.le

noncomputable def lamMap (Q : CoxFactor) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) where
  toFun := HXRF.lam Q
  map_add' a b := (lam_iff Q _ _).mpr (by
    rw [map_add,map_add,add_sub_add_comm,(lam_iff Q a _).mp rfl,(lam_iff Q b _).mp rfl])
  map_smul' t a := (lam_iff Q _ _).mpr (by
    simp only [RingHom.id_apply, map_smul, ← smul_sub, (lam_iff Q a _).mp rfl])

/-- The mesh base case at a negative simple endpoint. If the other endpoint has
all its off-node support on simple rays present in the wall at one level, every
positive wall coefficient is on that level. -/
theorem negative_mesh_support (Q : CoxFactor) (i : Q.B) (W : Finset (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ)
    (ha : -simpleRoot i ∉ W) (hC : IsCluster Q (insert (-simpleRoot i) W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ)
    (he : ta • HXRF.lam Q (-simpleRoot i) + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w)
    (l : ℕ) (hmesh : ∀ j ≠ i, b j ≠ 0 → simpleRoot j ∈ W ∧ simpleRoot j ∈ lev Q.chi l) :
    ∀ w ∈ W, 0 < c w → w ∈ lev Q.chi l := by
  classical
  intro w hw hp
  by_contra hn
  let C := insert (-simpleRoot i) W
  obtain ⟨B,hB⟩ := cluster_basis Q C hC (Finset.insert_nonempty _ _)
  let k : ↥C := ⟨w,Finset.mem_insert_of_mem hw⟩
  let d := B.coord k
  have hcoord (a) (hh : a ∈ C) : d (HXRF.lam Q a) = if a = w then 1 else 0 := by
    rw [← hB ⟨a,hh⟩]
    simp [d, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, k, Subtype.ext_iff]
  have hwa : -simpleRoot i ≠ w := fun e => ha (e.symm ▸ hw)
  have hzero : d (HXRF.lam Q (-simpleRoot i)) = 0 := by rw [hcoord _ (Finset.mem_insert_self _ _),if_neg hwa]
  let L := d.comp (lamMap Q)
  have hkill (j) (hj : b j ≠ 0) : L (simpleRoot j) = 0 := by
    by_cases hji : j = i
    · subst j
      have hz : L (-simpleRoot i) = 0 := hzero
      simpa using hz
    · obtain ⟨hm,hl⟩ := hmesh j hji hj
      change d (HXRF.lam Q _) = _
      have hne : simpleRoot j ≠ w := by intro e; exact hn (e ▸ hl)
      rw [hcoord _ (Finset.mem_insert_of_mem hm),if_neg hne]
  have hkillb : L b = 0 := by
    have hb : b = ∑ j ∈ b.support, b j • simpleRoot j := by
      ext j
      change b j = (Finsupp.applyAddHom j) _
      rw [map_sum]
      by_cases hj : j ∈ b.support
      · rw [Finset.sum_eq_single_of_mem j hj]
        · simp [simpleRoot]
        · intro k _ hk
          simp [simpleRoot,hk]
      · have hz : b j = 0 := Finsupp.notMem_support_iff.mp hj
        rw [hz,eq_comm]
        apply Finset.sum_eq_zero
        intro k hk
        simp [simpleRoot,show k ≠ j from fun e => hj (e ▸ hk)]
    rw [hb,map_sum]
    exact Finset.sum_eq_zero (fun j hj => by rw [map_smul,hkill _ (Finsupp.mem_support_iff.mp hj),smul_zero])
  have hdb : d (HXRF.lam Q b) = 0 := hkillb
  have ev := congrArg d he
  simp only [map_add,map_smul,map_sum,hzero,hdb,smul_zero,add_zero,smul_eq_mul] at ev
  rw [Finset.sum_eq_single_of_mem w hw] at ev
  · rw [hcoord _ (Finset.mem_insert_of_mem hw),if_pos rfl,mul_one] at ev
    linarith
  · intro z hz hzw
    simp [hcoord z (Finset.mem_insert_of_mem hz), hzw]

/-- An explicit reflection normal determines the sign of the coefficient
in the gallery identity.  No interpolation or height choices enter this test. -/
theorem belt_jump_of_normal (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (a b x r : Q.B →₀ ℝ)
    (ha : a ∉ W) (hC : IsCluster Q (insert a W)) (hD : IsCluster Q (insert b W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (hta : 0 < ta)
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w)
    (hrW : ∀ w ∈ W, F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q w) = 0)
    (hra : F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q a) ≠ 0)
    (hx : F16.CoxeterMatrix.geometricForm Q.M r x = 0 ∨
      (0 < F16.CoxeterMatrix.geometricForm Q.M r x / F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q a) ∧
        wallForm Q a b W ta tb c ∈ AddSubmonoid.closure (beltRelations Q))) :
    (fun h => interpolate Q (insert a W) h x - interpolate Q (insert b W) h x) ∈
      AddSubmonoid.closure (beltRelations Q) := by
  apply belt_jump Q W a b x ha hC hD ta tb c hta he
  intro d hda hdw
  let A := F16.CoxeterMatrix.geometricForm Q.M r
  obtain ⟨B,hB⟩ := cluster_basis Q _ hC (Finset.insert_nonempty _ _)
  have hd : A = A (HXRF.lam Q a) • d := by
    apply B.ext
    intro k
    rw [hB]
    change A (HXRF.lam Q k) = A (HXRF.lam Q a) * d (HXRF.lam Q k)
    rcases Finset.mem_insert.mp k.2 with hk | hk
    · rw [hk,hda,mul_one]
    · rw [hdw _ hk,mul_zero]
      exact hrW _ hk
  have heq : d x = A x / A (HXRF.lam Q a) := (eq_div_iff hra).mpr (by
    rw [mul_comm]; exact (DFunLike.congr_fun hd x).symm)
  rw [heq]
  rcases hx with h0 | hpos
  · left; change F16.CoxeterMatrix.geometricForm Q.M r x / _ = 0; rw [h0,zero_div]
  · exact Or.inr hpos

/-- If the endpoints are opposite modulo the span of a codimension-two face,
the coefficient of the remaining common ray vanishes. -/
theorem omit_panel_ray (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (a b z : Q.B →₀ ℝ)
    (ha : a ∉ W) (hz : z ∈ W) (hC : IsCluster Q (insert a W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ)
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w)
    (hb : HXRF.lam Q b ∈ Submodule.span ℝ (HXRF.lam Q '' (insert a (W.erase z) : Finset _))) :
    c z = 0 := by
  classical
  obtain ⟨B,hB⟩ := cluster_basis Q _ hC (Finset.insert_nonempty _ _)
  let k : ↥(insert a W) := ⟨z,Finset.mem_insert_of_mem hz⟩
  let d := B.coord k
  have hval (w) (hw : w ∈ insert a W) : d (HXRF.lam Q w) = if w = z then 1 else 0 := by
    rw [← hB ⟨w,hw⟩]
    simp [d, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, k, Subtype.ext_iff]
  have haz : a ≠ z := fun e => ha (e.symm ▸ hz)
  have hsub : Submodule.span ℝ (HXRF.lam Q '' (insert a (W.erase z) : Finset _)) ≤ LinearMap.ker d := by
    rw [Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    change d (HXRF.lam Q w) = 0
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp [hval _ (Finset.mem_insert_self _ _),haz]
    · obtain ⟨hwz,hw⟩ := Finset.mem_erase.mp hw
      simp [hval _ (Finset.mem_insert_of_mem hw),hwz]
  have hb' : d (HXRF.lam Q b) = 0 := hsub hb
  have e := congrArg d he
  simp only [map_add,map_sum,map_smul,smul_eq_mul,hval a (Finset.mem_insert_self _ _),
    if_neg haz,hb',mul_zero,add_zero] at e
  rw [Finset.sum_eq_single_of_mem z hz] at e
  · simpa [hval z (Finset.mem_insert_of_mem hz)] using e.symm
  · intro w hw hwz
    simp [hval w (Finset.mem_insert_of_mem hw),hwz]

theorem square_move (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (a b z z' : Q.B →₀ ℝ)
    (hz : z ∈ W) (hz' : z' ∉ W.erase z)
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (hzero : c z = 0)
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w) :
    ∃ c', (ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ insert z' (W.erase z), c' w • HXRF.lam Q w) ∧
      wallForm Q a b W ta tb c = wallForm Q a b (insert z' (W.erase z)) ta tb c' := by
  classical
  let c' := fun w => if w = z' then 0 else c w
  have hc (w) (hw : w ∈ W.erase z) : c' w = c w := if_neg (fun (e : w = z') => hz' (e ▸ hw))
  refine ⟨c',?_,?_⟩
  · rw [he,← Finset.sum_erase_add _ _ hz,Finset.sum_insert hz',hzero]
    simp only [c',ite_true,zero_smul,add_zero,zero_add]
    apply Finset.sum_congr rfl
    exact fun w hw => congrArg (fun t : ℝ => t • HXRF.lam Q w) (hc _ hw).symm
  · funext h
    unfold wallForm
    rw [← Finset.sum_erase_add _ _ hz, Finset.sum_insert hz',hzero]
    simp only [c',ite_true,zero_mul,add_zero,zero_add]
    congr 1
    exact Finset.sum_congr rfl (fun w hw => congrArg (fun t : ℝ => t * h w) (hc _ hw).symm)

theorem pair_simple (Q : CoxFactor) (k : Q.B) (z : Q.B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (simpleRoot k)) z =
      (if Q.chi.colour k = true then 1 else -1) * z k := by
  rw [lam_pairing,Finset.sum_eq_single k]
  · simp [simpleRoot]
  · intro b _ hb
    simp [simpleRoot,hb.symm]
  · simp

theorem label_orthogonal (Q : CoxFactor) {w : Q.B →₀ ℝ} {i : Q.B} :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (HXRF.lam Q w) = 0 ↔ w i = 0 := by
  rw [show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (HXRF.lam Q w) = _ from F20.Glue.geometricForm_comm (simpleRoot i) (HXRF.lam Q w)]
  change F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q w) (simpleRoot i) = 0 ↔ w i = 0
  have e := lam_coord Q w i
  cases hi : Q.chi.colour i <;> simp [hi] at e <;> constructor <;> intro h <;> linarith

/-- In the link of two negative simple roots, the common face spans the
intersection of their two coordinate hyperplanes. -/
theorem perpendicular_pair_support (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {i j : Q.B}
    (hi : -simpleRoot i ∉ W) (hj : -simpleRoot j ∉ W) (hij : i ≠ j)
    (hC : IsCluster Q (insert (-simpleRoot i) (insert (-simpleRoot j) W)))
    {r : Q.B →₀ ℝ} (hn : ∀ w ∈ W, F16.CoxeterMatrix.geometricForm Q.M r (HXRF.lam Q w) = 0) :
    ∀ k, k ≠ i → k ≠ j → r k = 0 := by
  classical
  let C := insert (-simpleRoot i) (insert (-simpleRoot j) W)
  have hmem (w) (hw : w ∈ W) : w ∈ C := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
  have hwi (w) (hw : w ∈ W) : w i = 0 := coord_zero_of_common_negative Q hC.1
    (Finset.mem_insert_self _ _) (hmem _ hw) (fun e => hi (e ▸ hw))
  have hwj (w) (hw : w ∈ W) : w j = 0 := coord_zero_of_common_negative Q hC.1
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (hmem _ hw) (fun e => hj (e ▸ hw))
  let z := r - r i • simpleRoot i - r j • simpleRoot j
  have hzi : z i = 0 := by simp [z,simpleRoot,hij.symm]
  have hzj : z j = 0 := by simp [z,simpleRoot,hij]
  let d := F16.CoxeterMatrix.geometricForm Q.M z
  have hsd (k) (hk : z k = 0) : d (HXRF.lam Q (-simpleRoot k)) = 0 := by
    change F16.CoxeterMatrix.geometricForm Q.M z (lamMap Q (-simpleRoot k)) = _
    rw [map_neg,map_neg]
    rw [show F16.CoxeterMatrix.geometricForm Q.M z (lamMap Q (simpleRoot k)) = _ from F20.Glue.geometricForm_comm z (lamMap Q (simpleRoot k))]
    have h := pair_simple Q k z
    change -F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (simpleRoot k)) z = 0
    rw [hk,mul_zero] at h
    linarith
  obtain ⟨B,hB⟩ := cluster_basis Q C hC (Finset.insert_nonempty _ _)
  have hd : d = 0 := by
    apply B.ext
    intro k
    rw [hB]
    change d (HXRF.lam Q k) = 0
    rcases Finset.mem_insert.mp k.2 with hk | hk
    · rw [hk]; exact hsd i hzi
    rcases Finset.mem_insert.mp hk with hk | hk
    · rw [hk]; exact hsd j hzj
    · simp [d,z,hn _ hk,(label_orthogonal Q).mpr (hwi _ hk),(label_orthogonal Q).mpr (hwj _ hk)]
  intro k hki hkj
  have hf : F16.CoxeterMatrix.geometricForm Q.M (HXRF.lam Q (simpleRoot k)) z = 0 :=
    (F20.Glue.geometricForm_comm _ _).trans (DFunLike.congr_fun hd _)
  have e := pair_simple Q k z
  rw [hf,mul_zero] at e
  have hz : z k = 0 := by cases t : Q.chi.colour k <;> simpa [t] using e.symm
  simpa [z,simpleRoot,hki.symm,hkj.symm] using hz

theorem link_coordinate (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {i j : Q.B}
    (hi : -simpleRoot i ∉ W) (hj : -simpleRoot j ∉ W) (hij : i ≠ j)
    (hM : Q.M i j = 2)
    (hC : IsCluster Q (insert (-simpleRoot i) (insert (-simpleRoot j) W)))
    {x y : Q.B →₀ ℝ} (hy : y ∉ insert x W)
    (hD : IsCluster Q (insert y (insert x W))) : x i = 0 ∨ x j = 0 := by
  obtain ⟨r,hr,hrW,_,_⟩ := wall_normal Q hy hy hD hD
  have hs := perpendicular_pair_support Q hi hj hij hC (fun w hw => hrW w (Finset.mem_insert_of_mem hw))
  have him (k) (hk : r k ≠ 0) : k = i ∨ k = j := by
    by_contra! h
    exact hk (hs k h.1 h.2)
  have horth : ∀ p q, r p ≠ 0 → r q ≠ 0 → ¬ (F19.coxeterGraph Q.M).Adj p q := by
    intro p q hp hq
    have hM' : Q.M j i = 2 := (Q.M.symmetric j i).trans hM
    rcases him _ hp with hp | hp <;> rcases him _ hq with hq | hq <;> subst p <;> subst q <;>
      simp [F19.coxeterGraph,hM,hM']
  obtain ⟨k,hsign⟩ := F19.supp_c Q.cs r hr horth
  change r = simpleRoot k ∨ r = -simpleRoot k at hsign
  have hk : r k ≠ 0 := by rcases hsign with he | he <;> simp [he,simpleRoot]
  have hu := hrW x (Finset.mem_insert_self _ _)
  have hz : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) (HXRF.lam Q x) = 0 := by
    rcases hsign with he | he <;> simpa [he] using hu
  rcases him k hk with rfl | rfl
  · exact Or.inl ((label_orthogonal Q).mp hz)
  · exact Or.inr ((label_orthogonal Q).mp hz)

open Classical in
noncomputable def linkRays (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) :=
  (aPos Q.cs).filter (fun x => x ∉ W ∧ insert x W ∈ gammaC Q.chi)

theorem cluster_of_card (Q : CoxFactor) {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ gammaC Q.chi)
    (hn : C.card = Fintype.card Q.B) : IsCluster Q C := by
  refine ⟨hC,fun D hD hCD => Finset.eq_of_subset_of_card_le hCD ?_⟩
  rw [hn]
  exact (F60.gamma_pure Q.cs Q.chi D hD).1

theorem ridge_ext (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (hW : W ∈ gammaC Q.chi)
    (hn : W.card+1=Fintype.card Q.B) : ∃ y, y ∉ W ∧ IsCluster Q (insert y W) := by
  classical
  obtain ⟨_,C,hC,hWC,hcard⟩ := F60.gamma_pure Q.cs Q.chi _ hW
  have hs : W ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hWC,by intro e; rw [e] at hn; omega⟩
  obtain ⟨y,hy,hny⟩ := Finset.exists_of_ssubset hs
  have hi := Finset.insert_subset hy hWC
  have he : insert y W = C := Finset.eq_of_subset_of_card_le hi (by rw [Finset.card_insert_of_notMem hny]; omega)
  exact ⟨y,hny,he.symm ▸ cluster_of_card Q hC hcard⟩

theorem two_complements (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (hW : W ∈ gammaC Q.chi)
    (hn : W.card+1=Fintype.card Q.B) : (linkRays Q W).card ≤ 2 := by
  classical
  let A := linkRays Q W
  have hinj : Set.InjOn (fun x => insert x W) (↑A : Set _) := by
    intro x hx y hy he
    change insert x W = insert y W at he
    have hx' : x ∈ insert y W := he ▸ Finset.mem_insert_self x W
    rcases Finset.mem_insert.mp hx' with h | h
    · exact h
    · exact ((Finset.mem_filter.mp hx).2.1 h).elim
  have hsub : A.image (fun x => insert x W) ⊆ (gammaC Q.chi).filter (fun C => W ⊆ C ∧ C.card = Fintype.card Q.B) := by
    intro C h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,hnx,hCx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hCx,Finset.subset_insert _ _,by rw [Finset.card_insert_of_notMem hnx,hn]⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  have eqn := F60.gamma_ridge2 Q.cs Q.chi _ hW hn
  calc _ ≤ _ := hcard
       _ = 2 := by
         convert eqn using 1
         apply congrArg Finset.card
         ext f
         simp only [Finset.mem_filter]

theorem gamma_mem (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) : C ∈ gammaC Q.chi ↔
    C ⊆ aPos Q.cs ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Compat Q.chi a b := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]

theorem insert_pair_face (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b : Q.B →₀ ℝ}
    (ha : insert a W ∈ gammaC Q.chi) (hb : insert b W ∈ gammaC Q.chi)
    (hab : Compat Q.chi a b) (hba : Compat Q.chi b a) :
    insert a (insert b W) ∈ gammaC Q.chi := by
  classical
  obtain ⟨hpa,hca⟩ := (gamma_mem Q _).mp ha
  obtain ⟨hpb,hcb⟩ := (gamma_mem Q _).mp hb
  refine (gamma_mem Q _).mpr ⟨?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hpa (Finset.mem_insert_self _ _)
    · exact hpb hx
  · intro x hx y hy hne
    by_cases ex : x = a
    · subst x
      rcases (Finset.mem_insert.mp hy).resolve_left (Ne.symm hne) |> Finset.mem_insert.mp with eb | hyW
      · simpa only [eb] using hab
      · exact hca _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hyW) hne
    · have hx' := (Finset.mem_insert.mp hx).resolve_left ex
      by_cases ey : y = a
      · subst y
        rcases Finset.mem_insert.mp hx' with eb | hxW
        · simpa only [eb] using hba
        · exact hca _ (Finset.mem_insert_of_mem hxW) _ (Finset.mem_insert_self _ _) hne
      · exact hcb x hx' y ((Finset.mem_insert.mp hy).resolve_left ey) hne

theorem commuting_link_size (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {i j : Q.B}
    (hi : -simpleRoot i ∉ W) (hj : -simpleRoot j ∉ W) (hij : i ≠ j)
    (hM : Q.M i j = 2)
    (hC : IsCluster Q (insert (-simpleRoot i) (insert (-simpleRoot j) W)))
    (hsym : ∀ a ∈ aPos Q.cs, ∀ b ∈ aPos Q.cs, Compat Q.chi a b → Compat Q.chi b a) :
    (linkRays Q W).card ≤ 4 := by
  classical
  let ai := -simpleRoot i
  let aj := -simpleRoot j
  have hne : ai ≠ aj := by
    intro hh
    have he := congrArg (fun z : Q.B →₀ ℝ => z i) hh
    simp [ai,aj,simpleRoot,hij.symm] at he
  have hCi : insert ai W ∈ gammaC Q.chi := (F16.gammaC_isComplex Q.cs Q.chi).2 _ hC.1 _
    (Finset.insert_subset (Finset.mem_insert_self _ _) ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
  have hCj : insert aj W ∈ gammaC Q.chi := (F16.gammaC_isComplex Q.cs Q.chi).2 _ hC.1 _ (Finset.subset_insert _ _)
  have hi' : ai ∉ insert aj W := (by simpa only [Finset.mem_insert,not_or] using And.intro hne hi)
  have hn := wall_card Q hi' hC
  have hjN : (insert aj W).card+1=Fintype.card Q.B := hn
  have hr := hjN
  rw [Finset.card_insert_of_notMem hj] at hr
  have hiN : (insert ai W).card+1=Fintype.card Q.B := by rw [Finset.card_insert_of_notMem hi]; exact hr
  have hsub : linkRays Q W ⊆ linkRays Q (insert ai W) ∪ linkRays Q (insert aj W) := by
    intro x hx
    obtain ⟨hap,hxW,hface⟩ := Finset.mem_filter.mp hx
    have hsize : (insert x W).card+1=Fintype.card Q.B := by rw [Finset.card_insert_of_notMem hxW]; exact hr
    obtain ⟨y,hy,hD⟩ := ridge_ext Q _ hface hsize
    have hmem (k) (hk : -simpleRoot k ∉ W) (hNk : insert (-simpleRoot k) W ∈ gammaC Q.chi)
        (hz : x k = 0) : x ∈ linkRays Q (insert (-simpleRoot k) W) := by
      have hnx : x ≠ -simpleRoot k := by rintro rfl; simp [simpleRoot] at hz
      have hcomp := (F49.C1Api.compat_neg_simple Q.cs Q.chi k x hap).mpr hz
      have hkn := labels_in_ap Q hNk (Finset.mem_insert_self _ _)
      exact Finset.mem_filter.mpr ⟨hap,(by simpa only [Finset.mem_insert,not_or] using And.intro hnx hxW),
        insert_pair_face Q hface hNk (hsym _ hkn _ hap hcomp) hcomp⟩
    rcases link_coordinate Q hi hj hij hM hC hy hD with hz | hz
    · exact Finset.mem_union_left _ (hmem i hi hCi hz)
    · exact Finset.mem_union_right _ (hmem j hj hCj hz)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (by have := two_complements Q _ hCi hiN; have := two_complements Q _ hCj hjN; omega))

theorem tau_ap (Q : CoxFactor) (e : Bool) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    tau Q e a ∈ aPos Q.cs := by
  classical
  have hs : {a} ∈ gammaC Q.chi := (gamma_mem Q _).mpr ⟨Finset.singleton_subset_iff.mpr ha,by simp⟩
  exact labels_in_ap Q (tau_face Q e _ hs) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))

theorem tau_link (Q : CoxFactor) (e : Bool) {W : Finset (Q.B →₀ ℝ)} (hW : W ∈ gammaC Q.chi) :
    (linkRays Q W).image (tau Q e) = linkRays Q (W.image (tau Q e)) := by
  classical
  have hh {a} (ha : a ∈ aPos Q.cs) {b} (hb : b ∈ aPos Q.cs) (he : tau Q e a = tau Q e b) : a = b := by
    rw [← tau_invol Q e ha,← tau_invol Q e hb, he]
  have hmap {W' : Finset (Q.B →₀ ℝ)} (hW' : W' ∈ gammaC Q.chi) {x} (hx : x ∈ linkRays Q W') :
      tau Q e x ∈ linkRays Q (W'.image (tau Q e)) := by
    obtain ⟨hp,hn,hf⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨tau_ap Q e hp,?_,by simpa using tau_face Q e _ hf⟩
    intro hz
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hz
    exact hn ((hh (labels_in_ap Q hW' hz) hp he) ▸ hz)
  have hwback : (W.image (tau Q e)).image (tau Q e) = W := by
    rw [Finset.image_image]
    conv_rhs => rw [← (Finset.image_id (s := W))]
    exact Finset.image_congr (fun w hw => tau_invol Q e (labels_in_ap Q hW hw))
  ext x
  constructor
  · rintro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hmap hW hy
  · intro hx
    have ht := hmap (tau_face Q e W hW) hx
    rw [hwback] at ht
    exact Finset.mem_image.mpr ⟨_,ht,tau_invol Q e (Finset.mem_filter.mp hx).1⟩

theorem rotate_link (Q : CoxFactor) (n : ℕ) {W : Finset (Q.B →₀ ℝ)} (hW : W ∈ gammaC Q.chi) :
    W.image ((Rphi Q.chi)^[n]) ∈ gammaC Q.chi ∧
      (linkRays Q W).image ((Rphi Q.chi)^[n]) = linkRays Q (W.image ((Rphi Q.chi)^[n])) := by
  classical
  have hR : Rphi Q.chi = tau Q true ∘ tau Q false :=
    funext ((F20.tau_eq Q.cs ⟨Q.chi.colour,Q.chi.comm⟩).2.1)
  induction n with
  | zero => simp [hW]
  | succ n ih =>
    have hf : (Rphi Q.chi)^[n+1] = tau Q true ∘ tau Q false ∘ (Rphi Q.chi)^[n] := by
      funext v
      rw [show n+1=1+n by omega,Function.iterate_add_apply,Function.iterate_one]
      exact congrFun hR _
    simp only [hf,← Finset.image_image]
    exact ⟨tau_face Q true _ (tau_face Q false _ ih.1), by
      rw [ih.2,tau_link Q false ih.1,tau_link Q true (tau_face Q false _ ih.1)]⟩

theorem normalize_level (Q : CoxFactor) (l : ℕ) (hl : l ≤ Q.chi.order+1) :
    ∃ k ≤ Q.chi.order+2, ∃ e : Bool, ∀ a ∈ lev Q.chi l, ∃ i,
      Q.chi.colour i = e ∧ (Rphi Q.chi)^[k] a = -simpleRoot i := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  let R := Rphi Q.chi
  let N := Q.chi.order+2
  have hneg (j : Q.B) : -simpleRoot j ∈ aPos Q.cs :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hback (m) (hm : m ≤ N) (i : Q.B) : R^[N-m] (R^[m] (-simpleRoot i)) = -simpleRoot i := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hm]
    exact (F47.rot_order_gamma Q.cs Q.chi (F44.levels_L1 Q)).1 _ (hneg i)
  by_cases he : l%2=0
  · refine ⟨N-l/2,by dsimp [N]; omega,false,?_⟩
    intro a ha
    rw [lev,if_pos he] at ha
    obtain ⟨_,⟨i,hi,rfl⟩,rfl⟩ := ha
    exact ⟨i,hi,hback _ (by dsimp [N]; omega) _⟩
  · let m := l/2+1
    refine ⟨N-m,by dsimp [N]; omega,true,?_⟩
    intro a ha
    rw [lev,if_neg he] at ha
    obtain ⟨_,⟨i,hi,rfl⟩,rfl⟩ := ha
    have hfirst : R (-simpleRoot i) = simpleRoot i := by
      unfold R Rphi
      split
      · exact neg_neg _
      · rw [if_pos ⟨i,hi,rfl⟩,neg_neg]
    refine ⟨i,hi,?_⟩
    change R^[N-m] (R^[l/2] (simpleRoot i)) = _
    calc R^[N-m] (R^[l/2] (simpleRoot i)) = R^[N-m] (R^[l/2] (R (-simpleRoot i))) := congrArg (fun v => R^[N-m] (R^[l/2] v)) hfirst.symm
         _ = _ := by rw [← Function.iterate_succ_apply]; exact hback (l/2+1) (by dsimp [N]; omega) i

theorem distinct_link_levels (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (hW : W ∈ gammaC Q.chi)
    (hsize : W.card+2 = Fintype.card Q.B) (hlarge : 4 < (linkRays Q W).card)
    (hsym : ∀ a ∈ aPos Q.cs, ∀ b ∈ aPos Q.cs, Compat Q.chi a b → Compat Q.chi b a)
    (hM : ∀ i j, i ≠ j → Q.chi.colour i = Q.chi.colour j → Q.M i j = 2)
    {a b : Q.B →₀ ℝ} (ha : a ∈ linkRays Q W) (hb : b ∈ linkRays Q W)
    {l : ℕ} (hl : l ≤ Q.chi.order+1) (hla : a ∈ lev Q.chi l) (hlb : b ∈ lev Q.chi l) : a = b := by
  classical
  let R := Rphi Q.chi
  let N := Q.chi.order+2
  obtain ⟨k,hk,e,hlev⟩ := normalize_level Q l hl
  let W' := W.image (R^[k])
  obtain ⟨i,hi,hr⟩ := hlev a hla
  obtain ⟨j,hj,hs⟩ := hlev b hlb
  have inj : Set.InjOn (R^[k]) (aPos Q.cs) := by
    intro x hx y hy he
    have hper := (F47.rot_order_gamma Q.cs Q.chi (F44.levels_L1 Q)).1
    have h' := congrArg (R^[N-k]) he
    change R^[N-k] (R^[k] x) = R^[N-k] (R^[k] y) at h'
    rwa [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.sub_add_cancel hk,hper x hx,hper y hy] at h'
  by_contra hne
  have hij : i ≠ j := by
    rintro rfl
    exact hne (inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 (hr.trans hs.symm))
  have hroot : -simpleRoot i ≠ (-simpleRoot j : Q.B →₀ ℝ) := by
    intro h
    have hh := congrArg (fun x : Q.B →₀ ℝ => x i) h
    simp [simpleRoot,hij.symm] at hh
  have hrot := (rotate_link Q k hW).2
  have mem (x) (hx : x ∈ linkRays Q W) : R^[k] x ∈ linkRays Q W' := hrot ▸ Finset.mem_image_of_mem _ hx
  obtain ⟨hiap,hin,hci⟩ := Finset.mem_filter.mp (hr ▸ mem a ha)
  obtain ⟨hjap,hjn,hcj⟩ := Finset.mem_filter.mp (hs ▸ mem b hb)
  have hcompat := (F49.C1Api.compat_neg_simple Q.cs Q.chi i _ hjap).mpr (by simp [simpleRoot,hij.symm])
  have hC := insert_pair_face Q hci hcj hcompat (hsym _ hiap _ hjap hcompat)
  have hcard : W'.card = W.card := Finset.card_image_of_injOn (inj.mono (labels_in_ap Q hW))
  have hcl := cluster_of_card Q hC (by
    rw [Finset.card_insert_of_notMem ((show -simpleRoot i ∉ insert (-simpleRoot j) W' by simpa only [Finset.mem_insert,not_or] using And.intro hroot hin)),Finset.card_insert_of_notMem hjn,hcard]
    exact hsize)
  have hsmall := commuting_link_size Q hin hjn hij (hM _ _ hij (hi.trans hj.symm)) hcl hsym
  change (linkRays Q (W.image ((Rphi Q.chi)^[k]))).card ≤ 4 at hsmall
  have hj : Set.InjOn ((Rphi Q.chi)^[k]) (linkRays Q W) := inj.mono (fun x hx => (Finset.mem_filter.mp hx).1)
  rw [← hrot, Finset.card_image_of_injOn hj] at hsmall
  omega

theorem same_colour_entry (Q : CoxFactor) {i j : Q.B} (hn : i ≠ j)
    (he : Q.chi.colour i = Q.chi.colour j) : Q.M i j = 2 := by
  let si := Q.cs.simple i
  let sj := Q.cs.simple j
  let ai : Q.B →₀ ℝ := simpleRoot i
  let aj : Q.B →₀ ℝ := simpleRoot j
  let B := F16.CoxeterMatrix.geometricForm Q.M
  have ref (k : Q.B) (x) : grp Q (Q.cs.simple k) x = x - (2 * B (simpleRoot k) x) • simpleRoot k :=
    F20.Glue.geometricRepresentation_simple_apply Q.cs k x
  have hii : grp Q si ai = -ai := by
    rw [ref,show B (simpleRoot i) ai = 1 from F20.Glue.geometricForm_simpleRoot_self i]
    simp [ai,two_smul]
  have hcomm : si * sj = sj * si := Q.chi.comm i j he
  have hv : grp Q si (grp Q sj ai) = -grp Q sj ai := by
    calc grp Q si (grp Q sj ai) = grp Q (si*sj) ai :=
            (DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) si sj) _).symm
         _ = grp Q sj (grp Q si ai) := by rw [hcomm]; exact DFunLike.congr_fun (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) sj si) _
         _ = _ := by rw [hii,map_neg]
  let z := grp Q sj ai
  change grp Q (Q.cs.simple i) z = -z at hv
  rw [ref] at hv
  have hc := congrArg (fun x : Q.B →₀ ℝ => x j) hv
  change z j - (2 * B _ z) * (simpleRoot i) j = -(z j) at hc
  simp [simpleRoot,hn] at hc
  have hz : z j = 0 := by linarith
  change (grp Q (Q.cs.simple j) ai) j = 0 at hz
  rw [ref] at hz
  have horth : B aj ai = 0 := by simpa [aj,ai,simpleRoot,hn] using hz
  have hcos : Real.cos (Real.pi / (Q.M i j : ℝ)) = 0 := by
    have horth' : F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot i) (F20.simpleRoot j) = 0 :=
      (F20.Glue.geometricForm_comm _ _).trans horth
    simpa [F20.Glue.geometricForm_simpleRoot_simpleRoot] using horth'
  have hpos : 0 < Q.M i j := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    simp [hz] at hcos
  have hle : (1 : ℝ) ≤ Q.M i j := by exact_mod_cast hpos
  have harg := Real.arccos_cos (x := Real.pi / (Q.M i j : ℝ)) (by positivity)
    (div_le_self Real.pi_pos.le hle)
  rw [hcos,Real.arccos_zero] at harg
  have hne : (Q.M i j : ℝ) ≠ 0 := by positivity
  field_simp at harg
  exact_mod_cast harg

theorem belt_level_unique (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (hW : W ∈ gammaC Q.chi)
    (hsize : W.card+2 = Fintype.card Q.B) (hlarge : 4 < (linkRays Q W).card)
    {a b : Q.B →₀ ℝ} (ha : a ∈ linkRays Q W) (hb : b ∈ linkRays Q W)
    {l : ℕ} (hl : l ≤ Q.chi.order+1) (hla : a ∈ lev Q.chi l) (hlb : b ∈ lev Q.chi l) : a = b :=
  distinct_link_levels Q W hW hsize hlarge
    (fun x hx y hy => ((F49.compat_c1 Q.cs Q.chi).1 x hx y hy).mp)
    (fun _ _ => same_colour_entry Q) ha hb hl hla hlb

theorem linkRays_filter (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a : Q.B →₀ ℝ} :
    a ∈ linkRays Q W ↔ a ∉ W ∧ insert a W ∈ gammaC Q.chi := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
    Finset.mem_filter.mpr ⟨labels_in_ap Q h.2 (Finset.mem_insert_self _ _),h⟩⟩

theorem complements_card (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (hW : W ∈ gammaC Q.chi)
    (hn : W.card+1 = Fintype.card Q.B) : (linkRays Q W).card = 2 := by
  classical
  let A := linkRays Q W
  let C := (gammaC Q.chi).filter (fun f => W ⊆ f ∧ f.card = Fintype.card Q.B)
  have hC : C.card = 2 := by
    have hh := F60.gamma_ridge2 Q.cs Q.chi W hW hn
    convert hh using 1
    apply congrArg Finset.card
    ext f
    simp only [C,Finset.mem_filter]
  have hsub : C ⊆ A.image (fun x => insert x W) := by
    intro f hf
    obtain ⟨hf,hWf,hN⟩ := Finset.mem_filter.mp hf
    have hs : W ⊂ f := Finset.ssubset_iff_subset_ne.mpr ⟨hWf,by rintro rfl; omega⟩
    obtain ⟨x,hx,hxW⟩ := Finset.exists_of_ssubset hs
    have hh : insert x W = f := Finset.eq_of_subset_of_card_le (Finset.insert_subset hx hWf) (by
      rw [Finset.card_insert_of_notMem hxW]; omega)
    exact Finset.mem_image.mpr ⟨x,(linkRays_filter Q).mpr ⟨hxW,hh.symm ▸ hf⟩,hh⟩
  apply le_antisymm (two_complements Q W hW hn)
  rw [← hC]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem other_complement (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} (hW : W ∈ gammaC Q.chi)
    (hn : W.card+1 = Fintype.card Q.B) {a : Q.B →₀ ℝ} (ha : a ∈ linkRays Q W) :
    ∃ b ∈ linkRays Q W, b ≠ a := by
  classical
  by_contra! h
  have hsub : linkRays Q W ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (h x hx)
  have hle := Finset.card_le_card hsub
  rw [complements_card Q W hW hn,Finset.card_singleton] at hle
  omega

theorem linkRay_mono (Q : CoxFactor) {A B : Finset (Q.B →₀ ℝ)} (h : A ⊆ B) :
    linkRays Q B ⊆ linkRays Q A := by
  intro x hx
  obtain ⟨hn,hB⟩ := (linkRays_filter Q).mp hx
  exact (linkRays_filter Q).mpr ⟨fun hx => hn (h hx),(F16.gammaC_isComplex Q.cs Q.chi).2 _ hB _
    (Finset.insert_subset_insert x h)⟩

theorem neg_link_iff (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {i : Q.B}
    (hni : insert (-simpleRoot i) W ∈ gammaC Q.chi) {x : Q.B →₀ ℝ}
    (hx : x ∈ linkRays Q W) : x ∈ linkRays Q (insert (-simpleRoot i) W) ↔ x i = 0 := by
  classical
  obtain ⟨hap,hn,hface⟩ := Finset.mem_filter.mp hx
  constructor
  · intro h
    obtain ⟨hne,hf⟩ := (linkRays_filter Q).mp h
    exact coord_zero_of_common_negative Q hf (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_self _ _) (fun e => hne (e ▸ Finset.mem_insert_self _ _))
  · intro h
    have hnx : x ≠ -simpleRoot i := by intro e; simp [e,simpleRoot] at h
    have hab := (F49.C1Api.compat_neg_simple Q.cs Q.chi i x hap).mpr h
    have hba := ((F49.compat_c1 Q.cs Q.chi).1 _ (labels_in_ap Q hni (Finset.mem_insert_self _ _)) _ hap).mp hab
    exact (linkRays_filter Q).mpr ⟨by simpa only [Finset.mem_insert,not_or] using And.intro hnx hn,
      insert_pair_face Q hface hni hba hab⟩

theorem exchange_positive_coordinate (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {i : Q.B} {b : Q.B →₀ ℝ}
    (ha : -simpleRoot i ∉ W) (hb : b ∉ W) (hne : -simpleRoot i ≠ b)
    (hC : IsCluster Q (insert (-simpleRoot i) W)) (hD : IsCluster Q (insert b W)) : 0 < b i := by
  classical
  have hm : b ∈ linkRays Q W := (linkRays_filter Q).mpr ⟨hb,hD.1⟩
  have nz : b i ≠ 0 := by
    intro hz
    obtain ⟨hbC,hbig⟩ := (linkRays_filter Q).mp ((neg_link_iff Q hC.1 hm).mpr hz)
    have hh := hC.2 _ hbig (Finset.subset_insert _ _)
    exact hbC (hh.symm ▸ Finset.mem_insert_self _ _)
  have hap := (Finset.mem_filter.mp hm).1
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j = k)
  rcases Finset.mem_union.mp hap with hpos | hneg
  · exact lt_of_le_of_ne ((Finset.mem_filter.mp hpos).2 i) (Ne.symm nz)
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hneg
    have hij : j ≠ i := by rintro rfl; exact hne rfl
    simp [simpleRoot,hij] at nz

theorem negative_panel_axes (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {i : Q.B}
    (hW : W.card+2 = Fintype.card Q.B) (hi : -simpleRoot i ∈ linkRays Q W) :
    ((linkRays Q W).filter (fun x => x i = 0)).card = 2 := by
  classical
  have hh := (linkRays_filter Q).mp hi
  have eqn : (linkRays Q W).filter (fun x => x i = 0) = linkRays Q (insert (-simpleRoot i) W) := by
    ext x
    rw [Finset.mem_filter]
    constructor
    · exact fun h => (neg_link_iff Q hh.2 h.1).mpr h.2
    · exact fun h => ⟨linkRay_mono Q (Finset.subset_insert _ _) h,
        (neg_link_iff Q hh.2 (linkRay_mono Q (Finset.subset_insert _ _) h)).mp h⟩
  rw [eqn]
  exact complements_card Q _ hh.2 (by rw [Finset.card_insert_of_notMem hh.1]; omega)

theorem incompatible_endpoints (Q : CoxFactor) {W : Finset (Q.B →₀ ℝ)} {a b : Q.B →₀ ℝ}
    (hb : b ∉ W) (hne : a ≠ b) (hA : IsCluster Q (insert a W)) (hB : IsCluster Q (insert b W)) :
    ¬ Compat Q.chi a b := by
  classical
  intro hab
  have hba := ((F49.compat_c1 Q.cs Q.chi).1 _ (labels_in_ap Q hA.1 (Finset.mem_insert_self _ _))
    _ (labels_in_ap Q hB.1 (Finset.mem_insert_self _ _))).mp hab
  have habW := insert_pair_face Q hB.1 hA.1 hba hab
  have hEq := hA.2 _ habW (Finset.subset_insert _ _)
  have hm : b ∈ insert a W := hEq.symm ▸ Finset.mem_insert_self b (insert a W)
  exact ((Finset.mem_insert.mp hm).elim (Ne.symm hne) hb)

theorem commuting_negative_slide (Q : CoxFactor) (i j : Q.B) (W : Finset (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ)
    (hM : Q.M i j = 2) (hij : i ≠ j) (hj : -simpleRoot j ∈ W)
    (ha : -simpleRoot i ∉ W) (hb : b ∉ W) (hab : -simpleRoot i ≠ b)
    (hA : IsCluster Q (insert (-simpleRoot i) W)) (hB : IsCluster Q (insert b W)) :
    ∃ x, let U := insert x (W.erase (-simpleRoot j))
         0 < x j ∧ x ∉ W.erase (-simpleRoot j) ∧ -simpleRoot i ∉ U ∧ b ∉ U ∧
           IsCluster Q (insert (-simpleRoot i) U) ∧ IsCluster Q (insert b U) := by
  classical
  let a := -simpleRoot i
  let t := -simpleRoot j
  let D := W.erase t
  have hDW : insert t D = W := Finset.insert_erase hj
  have ht : t ∉ D := Finset.notMem_erase _ _
  have haD : a ∉ D := fun h => ha (Finset.mem_of_mem_erase h)
  have hbD : b ∉ D := fun h => hb (Finset.mem_of_mem_erase h)
  have hAC : IsCluster Q (insert a (insert t D)) := hDW.symm ▸ hA
  have hBC : IsCluster Q (insert b (insert t D)) := hDW.symm ▸ hB
  have hBA : insert b D ∈ gammaC Q.chi := (F16.gammaC_isComplex Q.cs Q.chi).2 _ hBC.1 _
    (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  have hBt : IsCluster Q (insert t (insert b D)) := by rwa [Finset.insert_comm]
  have hnbt : t ∉ insert b D := by simp only [Finset.mem_insert,not_or]; exact ⟨fun e => hb (e ▸ hj),ht⟩
  have hN := wall_card Q hnbt hBt
  have htB : t ∈ linkRays Q (insert b D) := (linkRays_filter Q).mpr ⟨hnbt,hBt.1⟩
  obtain ⟨x,hx,hxt⟩ := other_complement Q hBA hN htB
  obtain ⟨hxB,hxC⟩ := (linkRays_filter Q).mp hx
  have hXB : IsCluster Q (insert x (insert b D)) := cluster_of_card Q hxC (by rwa [Finset.card_insert_of_notMem hxB])
  have hxj := exchange_positive_coordinate Q hnbt hxB (Ne.symm hxt) hBt hXB
  have hxD : x ∉ D := fun h => hxB (Finset.mem_insert_of_mem h)
  have hxF : x ∈ linkRays Q D := linkRay_mono Q (Finset.subset_insert _ _) hx
  have hA₀ : insert a D ∈ gammaC Q.chi := (F16.gammaC_isComplex Q.cs Q.chi).2 _ hAC.1 _
    (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  have hB₀ : b ∉ insert x D := by simp only [Finset.mem_insert,not_or]; exact ⟨fun e => hxB (e ▸ Finset.mem_insert_self _ _),hbD⟩
  have hbX : IsCluster Q (insert b (insert x D)) := by rwa [Finset.insert_comm]
  have hxi : x i = 0 := (link_coordinate Q haD ht hij hM hAC hB₀ hbX).resolve_right hxj.ne'
  have hX := (linkRays_filter Q).mp ((neg_link_iff Q hA₀ hxF).mpr hxi)
  have hnD := hN
  rw [Finset.card_insert_of_notMem hbD] at hnD
  have hXA : IsCluster Q (insert x (insert a D)) := cluster_of_card Q hX.2 (by
    rw [Finset.card_insert_of_notMem hX.1,Finset.card_insert_of_notMem haD]; omega)
  refine ⟨x,hxj,hxD,?_,hB₀,?_,hbX⟩
  · change a ∉ insert x D
    simp only [Finset.mem_insert,not_or]
    exact ⟨fun e => hX.1 (e ▸ Finset.mem_insert_self a D),haD⟩
  · rwa [Finset.insert_comm]

theorem reduce_commuting_negatives (Q : CoxFactor) (i : Q.B) (b : Q.B →₀ ℝ) (hab : -simpleRoot i ≠ b)
    (ta tb : ℝ)
    (base : ∀ W : Finset (Q.B →₀ ℝ), -simpleRoot i ∉ W → b ∉ W →
      IsCluster Q (insert (-simpleRoot i) W) → IsCluster Q (insert b W) →
      ∀ c : (Q.B →₀ ℝ) → ℝ,
      ta • HXRF.lam Q (-simpleRoot i) + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w →
      (∀ j, -simpleRoot j ∈ W → Q.M i j ≠ 2) →
      wallForm Q (-simpleRoot i) b W ta tb c ∈ AddSubmonoid.closure (beltRelations Q)) :
    ∀ W : Finset (Q.B →₀ ℝ), -simpleRoot i ∉ W → b ∉ W →
      IsCluster Q (insert (-simpleRoot i) W) → IsCluster Q (insert b W) →
      ∀ c : (Q.B →₀ ℝ) → ℝ,
      ta • HXRF.lam Q (-simpleRoot i) + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w →
      wallForm Q (-simpleRoot i) b W ta tb c ∈ AddSubmonoid.closure (beltRelations Q) := by
  classical
  intro W
  generalize hn : (W.filter (NegSimple Q)).card = n
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    intro ha hb hA hB c he
    by_cases hne : ∀ j, -simpleRoot j ∈ W → Q.M i j ≠ 2
    · exact base W ha hb hA hB c he hne
    push_neg at hne
    obtain ⟨j,hj,hM⟩ := hne
    have hij : i ≠ j := fun e => ha (e.symm ▸ hj)
    obtain ⟨x,hx,hxn,han,hbn,hAc,hBc⟩ := commuting_negative_slide Q i j W b hM hij hj ha hb hab hA hB
    have hnot : ¬ NegSimple Q x := by
      rintro ⟨k,rfl⟩
      by_cases hk : k = j <;> norm_num [simpleRoot,hk] at hx
    let D := W.erase (-simpleRoot j)
    let U := insert x D
    obtain ⟨c',he',hr⟩ := square_move Q W (-simpleRoot i) b (-simpleRoot j) x hj hxn ta tb c
      (coeff_zero_of_common_negative Q ha hb hA hB he hj) he
    have hN : (U.filter (NegSimple Q)).card < n := by
      have ht : -simpleRoot j ∈ W.filter (NegSimple Q) :=
        Finset.mem_filter.mpr ⟨hj,⟨j,rfl⟩⟩
      have eqn : U.filter (NegSimple Q) = (W.filter (NegSimple Q)).erase (-simpleRoot j) := by
        ext v
        by_cases hv : v = x
        · subst v; simp [hnot]
        · simp [U,D,Finset.mem_filter,Finset.mem_erase,hv,and_assoc,and_left_comm,and_comm]
      rw [eqn,← hn]
      exact Finset.card_erase_lt_of_mem ht
    rw [hr]
    exact ih _ hN U rfl han hbn hAc hBc c' he'

theorem gram_offdiag (Q : CoxFactor) (i j : Q.B) (h : i ≠ j) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≤ 0 := by
  change F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot i) (F20.simpleRoot j) ≤ 0
  rw [F20.Glue.geometricForm_simpleRoot_simpleRoot,neg_nonpos]
  by_cases hm : Q.M i j = 0
  · simp [hm]
  · have hh := Q.M.off_diagonal i j h
    have hn : 2 ≤ Q.M i j := by omega
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)

theorem orthogonal_zero_coord (Q : CoxFactor) {x : Q.B →₀ ℝ} (hpos : IsNonneg x) {i : Q.B}
    (hxi : x i = 0) (hform : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0) :
    ∀ j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≠ 0 → x j = 0 := by
  let B := F16.CoxeterMatrix.geometricForm Q.M
  have expand (v : Q.B →₀ ℝ) : B (simpleRoot i) v = ∑ j, v j * B (simpleRoot i) (simpleRoot j) := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb,Finsupp.add_apply,add_mul,Finset.sum_add_distrib]
    | single j t =>
      rw [Finset.sum_eq_single j]
      · rw [Finsupp.single_eq_same,show Finsupp.single j t = t • simpleRoot j by simp [simpleRoot,Finsupp.smul_single],map_smul,smul_eq_mul]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
  change B (simpleRoot i) x = 0 at hform
  rw [expand] at hform
  have hnon (k : Q.B) (hk : k ∈ Finset.univ) : x k * B (simpleRoot i) (simpleRoot k) ≤ 0 := by
    by_cases hi : i=k
    · subst k; simp [hxi]
    · exact mul_nonpos_of_nonneg_of_nonpos (hpos _) (gram_offdiag Q i k hi)
  have he := (Finset.sum_eq_zero_iff_of_nonpos hnon).mp hform
  intro j hj
  exact (mul_eq_zero.mp (he j (Finset.mem_univ _))).resolve_right hj

theorem block_simple (Q : CoxFactor) (e : Bool) (i : Q.B) (hi : Q.chi.colour i = e) :
    grp Q (Q.chi.prod e) (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [block_coord]
  by_cases hj : j = i
  · subst j
    rw [if_pos hi,show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 from
      F20.Glue.geometricForm_simpleRoot_self i]
    norm_num [simpleRoot]
  · by_cases hcol : Q.chi.colour j = e
    · have hM := same_colour_entry Q hj (hcol.trans hi.symm)
      have hg : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 := by
        change F20.CoxeterMatrix.geometricForm Q.M (F20.simpleRoot j) (F20.simpleRoot i) = 0
        simp [F20.Glue.geometricForm_simpleRoot_simpleRoot,hM]
      rw [if_pos hcol,hg]
      simp [simpleRoot,Ne.symm hj]
    · simp [hcol,simpleRoot,Ne.symm hj]

theorem negative_ap (Q : CoxFactor) (i : Q.B) : -simpleRoot i ∈ aPos Q.cs := by
  classical
  let : DecidableEq Q.B := fun j k => Classical.propDecidable (j=k)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem tau_negative (Q : CoxFactor) (e : Bool) (i : Q.B) :
    tau Q e (-simpleRoot i) = if Q.chi.colour i = e then simpleRoot i else -simpleRoot i := by
  unfold tau F20.tauC
  by_cases hi : Q.chi.colour i = e
  · rw [if_pos hi,if_neg, map_neg]
    · change -grp Q (Q.chi.prod e) (simpleRoot i) = _
      rw [block_simple Q e i hi,neg_neg]
    · rintro ⟨j,hj,h⟩
      have he : (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j := neg_inj.mp h
      by_cases eq : i=j
      · exact hj (eq ▸ hi)
      · have hval := congrArg (fun z : Q.B →₀ ℝ => z i) he
        simp [simpleRoot,Ne.symm eq] at hval
  · rw [if_neg hi,if_pos ⟨i,hi,rfl⟩]

theorem simple_level (Q : CoxFactor) (e : Bool) (j : Q.B) (hc : Q.chi.colour j = e) :
    simpleRoot j ∈ lev Q.chi (if e then 1 else Q.chi.order) := by
  cases e with
  | true =>
    simpa [lev] using (show ∃ i : Q.B, Q.chi.colour i = true ∧ (simpleRoot j : Q.B →₀ ℝ) = simpleRoot i from ⟨j,hc,rfl⟩)
  | false =>
    have h0 : -simpleRoot j ∈ lev Q.chi 0 := by
      simpa [lev] using (show ∃ i : Q.B, Q.chi.colour i = false ∧ (-(simpleRoot j : Q.B →₀ ℝ)) = -simpleRoot i from ⟨j,hc,rfl⟩)
    have he := (F47.blocks_lev Q.cs Q.chi (F44.levels_L1 Q)).2.1 0 (Nat.zero_le _)
    have hp : grp Q (Q.chi.prod false) (-simpleRoot j) = simpleRoot j := by rw [map_neg,block_simple Q _ j hc,neg_neg]
    change simpleRoot j ∈ lev Q.chi Q.chi.order
    have him := Set.mem_image_of_mem (grp Q (Q.chi.prod false)) h0
    change grp Q (Q.chi.prod false) (-simpleRoot j) ∈ _ at him
    rw [hp] at him
    simpa only [← he, Nat.sub_zero] using (show simpleRoot j ∈ lev Q.chi (Q.chi.order - 0) from he ▸ him)

theorem tau_simple_same (Q : CoxFactor) (e : Bool) (i : Q.B) (hi : Q.chi.colour i = e) :
    tau Q e (simpleRoot i) = -simpleRoot i := by
  have hh := tau_invol Q e (negative_ap Q i)
  rwa [tau_negative Q e i,if_pos hi] at hh

theorem coord_of_two_simples (Q : CoxFactor) (i : Q.B) (f : Finset (Q.B →₀ ℝ))
    (hA : insert (-simpleRoot i) f ∈ gammaC Q.chi) (hB : insert (simpleRoot i) f ∈ gammaC Q.chi)
    (y : Q.B →₀ ℝ) (hy : y ∈ f) (hp : IsNonneg y) :
    ∀ j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≠ 0 → y j = 0 := by
  have hn : ¬ NegSimple Q y := by
    rintro ⟨k,rfl⟩
    have h := hp k
    norm_num [simpleRoot] at h
  have hi := coord_zero_of_common_negative Q hA (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hy) (fun h => hn ⟨i,h⟩)
  apply orthogonal_zero_coord Q hp hi
  let e := Q.chi.colour i
  have hF := tau_face Q e _ hB
  have hneg : -simpleRoot i ∈ (insert (simpleRoot i) f).image (tau Q e) := by
    rw [← tau_simple_same Q e i rfl]
    exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  have hneq : tau Q e y ≠ -simpleRoot i := by
    intro h
    have h' := congrArg (tau Q e) h
    rw [tau_invol Q e (labels_in_ap Q hA (Finset.mem_insert_of_mem hy)),tau_negative Q e i,if_pos rfl] at h'
    simp [h',simpleRoot] at hi
  have h0 := coord_zero_of_common_negative Q hF hneg
    (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hy)) hneq
  rw [tau_linear Q e y hn,block_coord,if_pos rfl,hi] at h0
  linarith

theorem neg_in_cluster (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : IsCluster Q C)
    (j : Q.B) (hz : ∀ w ∈ C, w ≠ -simpleRoot j → w j = 0) : -simpleRoot j ∈ C := by
  classical
  by_contra hn
  have hnC : insert (-simpleRoot j) C ∈ gammaC Q.chi := by
    apply (gamma_mem Q _).mpr
    refine ⟨Finset.insert_subset (negative_ap Q j) (labels_in_ap Q hC.1),?_⟩
    intro a ha b hb hab
    by_cases he : a = -simpleRoot j
    · subst a
      have hb' := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
      exact (F49.C1Api.compat_neg_simple Q.cs Q.chi j b (labels_in_ap Q hC.1 hb')).mpr
        (hz _ hb' (Ne.symm hab))
    · have ha' := (Finset.mem_insert.mp ha).resolve_left he
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact ((F49.compat_c1 Q.cs Q.chi).1 _ (negative_ap Q j) _ (labels_in_ap Q hC.1 ha')).mp
          ((F49.C1Api.compat_neg_simple Q.cs Q.chi j a (labels_in_ap Q hC.1 ha')).mpr (hz _ ha' he))
      · exact ((gamma_mem Q _).mp hC.1).2 _ ha' _ hb' hab
  have h := hC.2 _ hnC (Finset.subset_insert _ _)
  exact hn (h.symm ▸ Finset.mem_insert_self _ C)

theorem mesh_neighbours (Q : CoxFactor) (i : Q.B) (W : Finset (Q.B →₀ ℝ))
    (b : Q.B →₀ ℝ) (hA : IsCluster Q (insert (-simpleRoot i) W))
    (hB : IsCluster Q (insert b W))
    (hb : b = grp Q (Q.chi.prod (!Q.chi.colour i)) (simpleRoot i)) :
    ∃ l ≤ Q.chi.order+1, ∀ j ≠ i, b j ≠ 0 → simpleRoot j ∈ W ∧ simpleRoot j ∈ lev Q.chi l := by
  classical
  let e := !Q.chi.colour i
  let D := W.image (tau Q e)
  have hi : Q.chi.colour i ≠ e := by simp [e]
  have hapa := negative_ap Q i
  have hnpos : ¬ NegSimple Q (simpleRoot i) := by
    rintro ⟨k,he⟩
    have h := congrArg (fun z : Q.B →₀ ℝ => z k) he
    by_cases hik : i=k <;> norm_num [simpleRoot,hik] at h
  have ht : tau Q e (simpleRoot i) = b := (tau_linear Q e _ hnpos).trans hb.symm
  have hB' : tau Q e b = simpleRoot i := by
    rw [← ht]; apply tau_invol
    have H := tau_ap Q (Q.chi.colour i) hapa
    rwa [tau_negative,if_pos rfl] at H
  have hAC := tau_cluster Q e hA
  have hBC := tau_cluster Q e hB
  rw [Finset.image_insert,tau_negative,if_neg hi] at hAC
  rw [Finset.image_insert,hB'] at hBC
  refine ⟨if e then 1 else Q.chi.order,by split <;> omega,?_⟩
  intro j hji hn
  have hval := congrArg (fun z : Q.B →₀ ℝ => z j) hb
  change b j = grp Q (Q.chi.prod e) (simpleRoot i) j at hval
  rw [block_coord] at hval
  have hc : Q.chi.colour j = e := by
    by_contra h
    rw [if_neg h] at hval
    exact hn (by simpa [simpleRoot,Ne.symm hji] using hval)
  have hg : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≠ 0 := by
    intro h
    have h' : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 :=
      (F20.Glue.geometricForm_comm _ _).trans h
    rw [if_pos hc,h'] at hval
    exact hn (by simpa [simpleRoot,Ne.symm hji] using hval)
  have hj : -simpleRoot j ∈ insert (-simpleRoot i) D := neg_in_cluster Q _ hAC j (by
    intro y hy hny
    rcases Finset.mem_insert.mp hy with hy | hy
    · simp [hy,simpleRoot,Ne.symm hji]
    have hp := labels_in_ap Q hAC.1 (Finset.mem_insert_of_mem hy)
    let : DecidableEq Q.B := fun x y => Classical.propDecidable (x=y)
    rcases Finset.mem_union.mp hp with hp | hp
    · exact coord_of_two_simples Q i D hAC.1 hBC.1 y hy (Finset.mem_filter.mp hp).2 j hg
    · obtain ⟨k,_,he⟩ := Finset.mem_image.mp hp
      have hkj : k ≠ j := by rintro rfl; exact hny he.symm
      simp [← he,simpleRoot,hkj])
  have hh : -simpleRoot j ≠ (-simpleRoot i : Q.B →₀ ℝ) := by
    intro h
    have h' := congrArg (fun z : Q.B →₀ ℝ => z j) h
    simp [simpleRoot,Ne.symm hji] at h'
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hj).resolve_left hh)
  have hh' := congrArg (tau Q e) he
  change tau Q e (tau Q e w) = tau Q e (-simpleRoot j) at hh'
  rw [tau_invol Q e (labels_in_ap Q hA.1 (Finset.mem_insert_of_mem hw)),tau_negative,if_pos hc] at hh'
  exact ⟨hh' ▸ hw,simple_level Q e j hc⟩

theorem mesh_endpoint (Q : CoxFactor) (i : Q.B) (b : Q.B →₀ ℝ) (hp : 0 < b i)
    (hb : b ∈ lev Q.chi (if Q.chi.colour i then Q.chi.order-1 else 2)) :
    b = grp Q (Q.chi.prod (!Q.chi.colour i)) (simpleRoot i) := by
  classical
  let e := !Q.chi.colour i
  have hne : Q.chi.colour i ≠ e := by simp [e]
  have repr : ∃ k : Q.B, b = grp Q (Q.chi.prod e) (simpleRoot k) := by
    cases hi : Q.chi.colour i with
    | false =>
      have h2 : b ∈ lev Q.chi 2 := by simpa [hi] using hb
      change b ∈ (Rphi Q.chi)^[1] '' {a | ∃ k : Q.B, Q.chi.colour k = false ∧ a = -simpleRoot k} at h2
      obtain ⟨_,⟨k,hk,rfl⟩,rfl⟩ := h2
      have ht := (F20.tau_eq Q.cs ⟨Q.chi.colour,Q.chi.comm⟩).2.1 (-simpleRoot k)
      change Rphi Q.chi (-simpleRoot k) = tau Q true (tau Q false (-simpleRoot k)) at ht
      have hn : ¬ NegSimple Q (simpleRoot k) := by
        rintro ⟨j,he⟩
        have h := congrArg (fun z : Q.B →₀ ℝ => z j) he
        by_cases eq : k=j <;> norm_num [simpleRoot,eq] at h
      refine ⟨k,?_⟩
      change Rphi Q.chi (-simpleRoot k) = _
      rw [ht,tau_negative,if_pos hk,tau_linear Q _ _ hn]
      simp [e,hi]
    | true =>
      have h1 : b ∈ lev Q.chi (Q.chi.order-1) := by simpa [hi] using hb
      have he := (F47.blocks_lev Q.cs Q.chi (F44.levels_L1 Q)).2.1 1
        (show 1 ≤ Q.chi.order from orderOf_pos _)
      rw [← he] at h1
      obtain ⟨x,hx,heq⟩ := h1
      change x ∈ (Rphi Q.chi)^[0] '' {a | ∃ k : Q.B, Q.chi.colour k = true ∧ a = simpleRoot k} at hx
      obtain ⟨_,⟨k,_,rfl⟩,rfl⟩ := hx
      refine ⟨k,?_⟩
      change grp Q (Q.chi.prod false) (simpleRoot k) = b at heq
      simpa [e,hi] using heq.symm
  obtain ⟨k,hk⟩ := repr
  have hval := congrArg (fun x : Q.B →₀ ℝ => x i) hk
  change b i = grp Q (Q.chi.prod e) (simpleRoot k) i at hval
  rw [block_coord,if_neg hne] at hval
  by_cases he : k=i
  · subst k; exact hk
  · simp [simpleRoot,he] at hval
    linarith

theorem mesh_belt_relation (Q : CoxFactor) (i : Q.B) (W : Finset (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ)
    (ha : -simpleRoot i ∉ W) (hb : b ∉ W) (hab : -simpleRoot i ≠ b)
    (hA : IsCluster Q (insert (-simpleRoot i) W)) (hB : IsCluster Q (insert b W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (hta : 0 < ta) (htb : 0 < tb)
    (he : ta • HXRF.lam Q (-simpleRoot i) + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w)
    (hbelt : b ∈ lev Q.chi (if Q.chi.colour i then Q.chi.order-1 else 2)) :
    wallForm Q (-simpleRoot i) b W ta tb c ∈ beltRelations Q := by
  have hpos := exchange_positive_coordinate Q ha hb hab hA hB
  obtain ⟨l,hl,hm⟩ := mesh_neighbours Q i W b hA hB (mesh_endpoint Q i b hpos hbelt)
  exact ⟨_,_,_,_,_,_,l,hta,htb,hl,he,negative_mesh_support Q i W b ha hA ta tb c he l hm,rfl⟩

noncomputable def edgeWeight (Q : CoxFactor) (i j : Q.B) : ℝ :=
  if i=j then 0 else -(2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j))

theorem edge_nonneg (Q : CoxFactor) (i j : Q.B) : 0 ≤ edgeWeight Q i j := by
  unfold edgeWeight; split
  · rfl
  · rename_i h
    linarith [gram_offdiag Q i j h]

theorem edge_symm (Q : CoxFactor) (i j : Q.B) : edgeWeight Q i j = edgeWeight Q j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp only [edgeWeight,if_neg h,if_neg (Ne.symm h)]
    rw [show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) =
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) from F20.Glue.geometricForm_comm _ _]

theorem edge_same (Q : CoxFactor) {i j : Q.B} (hc : Q.chi.colour i = Q.chi.colour j) : edgeWeight Q i j = 0 := by
  unfold edgeWeight; split
  · rfl
  · rename_i h
    have hz : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) = 0 :=
      F19.Glue.geometricForm_simpleRoot_of_eq_two (same_colour_entry Q h hc)
    simp [hz]

theorem block_mesh_coord (Q : CoxFactor) (e : Bool) (x : Q.B →₀ ℝ) (i : Q.B) (hi : Q.chi.colour i = e) :
    grp Q (Q.chi.prod e) x i + x i = ∑ j, edgeWeight Q i j * x j := by
  classical
  rw [block_coord,if_pos hi]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,mul_add,Finset.sum_add_distrib]; linarith
  | single j t =>
    rw [Finset.sum_eq_single j]
    · have h : Finsupp.single j t = t • (simpleRoot j : Q.B →₀ ℝ) := by simp [simpleRoot,Finsupp.smul_single]
      rw [Finsupp.single_eq_same,h,map_smul,smul_eq_mul,Finsupp.smul_apply,smul_eq_mul]
      by_cases he : i=j
      · subst j
        rw [show F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 from F20.Glue.geometricForm_simpleRoot_self i]
        simp [edgeWeight,simpleRoot]; ring
      · simp [edgeWeight,he,simpleRoot,Ne.symm he]; ring
    · intro p hp hpj; simp [Ne.symm hpj]
    · simp

noncomputable def lamLinear (Q : CoxFactor) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) where
  toFun := HXRF.lam Q
  map_add' a b := by
    apply (lam_iff Q _ _).mpr
    simp only [map_add]
    have ha := (lam_iff Q a _).mp rfl
    have hb := (lam_iff Q b _).mp rfl
    calc
      _ = (grp Q (Q.chi.prod false) (HXRF.lam Q a) - grp Q (Q.chi.prod true) (HXRF.lam Q a)) +
          (grp Q (Q.chi.prod false) (HXRF.lam Q b) - grp Q (Q.chi.prod true) (HXRF.lam Q b)) := by abel
      _ = _ := congrArg₂ (· + ·) ha hb
  map_smul' t a := by
    apply (lam_iff Q _ _).mpr
    rw [map_smul,map_smul,← smul_sub,(lam_iff Q a _).mp rfl]
    rfl

def meshRow (Q : CoxFactor) (a b : Q.B →₀ ℝ) (v : Q.B → (Q.B →₀ ℝ)) (d : Q.B → ℝ)
    (h : (Q.B →₀ ℝ) → ℝ) : ℝ := h a + h b - ∑ j, d j * h (v j)

theorem meshRow_mem (Q : CoxFactor) (a b : Q.B →₀ ℝ) (v : Q.B → (Q.B →₀ ℝ)) (d : Q.B → ℝ)
    (hv : Function.Injective v) (he : a+b = ∑ j, d j • v j) (l : ℕ) (hl : l ≤ Q.chi.order+1)
    (hc : ∀ j, 0 < d j → v j ∈ lev Q.chi l) : meshRow Q a b v d ∈ beltRelations Q := by
  classical
  let S := Finset.univ.image v
  let f (y : Q.B →₀ ℝ) : ℝ := if h : ∃ j, v j=y then d h.choose else 0
  have hf (j) : f (v j)=d j := by
    dsimp only [f]
    rw [dif_pos ⟨j,rfl⟩]
    congr 1
    apply hv
    exact (show ∃ t, v t=v j from ⟨j,rfl⟩).choose_spec
  have him := congrArg (lamLinear Q) he
  simp only [map_add,map_sum,map_smul] at him
  refine ⟨a,b,S,1,1,f,l,zero_lt_one,zero_lt_one,hl,?_,?_,?_⟩
  · simp only [one_smul,S,Finset.sum_image hv.injOn,hf]
    exact him
  · rintro z hz hpos
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact hc j (hf j ▸ hpos)
  · funext h
    simp [wallForm,meshRow,S,Finset.sum_image hv.injOn,hf]

theorem wall_sub_linear (Q : CoxFactor) (a b : Q.B →₀ ℝ) (V : Finset (Q.B →₀ ℝ)) (t u : ℝ)
    (d : (Q.B →₀ ℝ) → ℝ) (he : t • a + u • b = ∑ x ∈ V, d x • x)
    (h : (Q.B →₀ ℝ) → ℝ) (L : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) :
    wallForm Q a b V t u d (fun x => h x-L x) = wallForm Q a b V t u d h := by
  have H := congrArg L he
  simp only [map_add,map_sum,map_smul,smul_eq_mul] at H
  simp only [wallForm,mul_sub,Finset.sum_sub_distrib]
  linarith only [H]

theorem simple_injective (Q : CoxFactor) : Function.Injective (simpleRoot : Q.B → (Q.B →₀ ℝ)) := by
  intro i j h
  by_contra hn
  have eq := congrArg (fun z : Q.B →₀ ℝ => z i) h
  simp [simpleRoot,Ne.symm hn] at eq

theorem mesh_identity (Q : CoxFactor) (e : Bool) (i : Q.B) (hi : Q.chi.colour i ≠ e) :
    -simpleRoot i + grp Q (Q.chi.prod e) (simpleRoot i) = ∑ j, edgeWeight Q i j • simpleRoot j := by
  ext j
  have hr : (∑ m : Q.B, edgeWeight Q i m • (simpleRoot m : Q.B →₀ ℝ)) j = edgeWeight Q i j := by
    change (Finsupp.applyAddHom j) _ = _
    simp only [map_sum]
    rw [Finset.sum_eq_single j]
    · simp [simpleRoot]
    · intro m _ h; simp [simpleRoot,h]
    · simp
  rw [hr,Finsupp.add_apply,Finsupp.neg_apply,block_coord]
  by_cases hj : Q.chi.colour j = e
  · have hne : i ≠ j := fun eq => hi (eq.symm ▸ hj)
    rw [if_pos hj,edge_symm]
    simp [edgeWeight,simpleRoot,Ne.symm hne,hne]
  · have he : Q.chi.colour i = Q.chi.colour j := by
      cases e <;> cases hh : Q.chi.colour i <;> cases hh' : Q.chi.colour j <;> simp_all
    rw [if_neg hj,edge_same Q he,neg_add_cancel]

/-- The colour of the active simple reflections alternates along the belt. -/
def beltColour : ℕ → Bool
  | 0 => false
  | t+1 => !(beltColour t)

noncomputable def beltChart (Q : CoxFactor) : ℕ → Q.G
  | 0 => Q.chi.prod false
  | t+1 => beltChart Q t * Q.chi.prod (beltColour t)

noncomputable def beltRoot (Q : CoxFactor) (t : ℕ) (j : Q.B) :=
  grp Q (beltChart Q t) (simpleRoot j)

theorem geom_mul (Q : CoxFactor) (g h : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (g*h) x = grp Q g (grp Q h x) := DFunLike.congr_fun (map_mul _ g h) x

theorem beltColour_two (t : ℕ) : beltColour (t+2) = beltColour t := by simp [beltColour]

theorem beltChart_two (Q : CoxFactor) (t : ℕ) :
    beltChart Q (t+2) = (Q.chi.prod true * Q.chi.prod false) * beltChart Q t := by
  induction t with
  | zero =>
    have h := F20.Glue.prod_mul_self Q.cs ⟨Q.chi.colour,Q.chi.comm⟩ false
    change Q.chi.prod false * Q.chi.prod false = 1 at h
    change Q.chi.prod false * Q.chi.prod false * Q.chi.prod true = Q.chi.prod true * Q.chi.prod false * Q.chi.prod false
    rw [h,one_mul,mul_assoc,h,mul_one]
  | succ t ih =>
    change beltChart Q (t+2) * Q.chi.prod (beltColour (t+2)) = _ * (beltChart Q t * Q.chi.prod (beltColour t))
    rw [ih,beltColour_two,mul_assoc]

theorem belt_level (Q : CoxFactor) (t : ℕ) (ht : t ≤ Q.chi.order+1) :
    lev Q.chi t = beltRoot Q t '' {i | Q.chi.colour i = beltColour t} := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hb : t ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl|rfl
      · ext a
        change a ∈ (Rphi Q.chi)^[0] '' {z | ∃ i, Q.chi.colour i=false ∧ z = -simpleRoot i} ↔ _
        rw [Function.iterate_zero,Set.image_id]
        constructor
        · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,block_simple Q false i hi⟩
        · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,block_simple Q false i hi⟩
      · have h := F20.Glue.prod_mul_self Q.cs ⟨Q.chi.colour,Q.chi.comm⟩ false
        change Q.chi.prod false * Q.chi.prod false = 1 at h
        ext a
        change a ∈ (Rphi Q.chi)^[0] '' {z | ∃ i, Q.chi.colour i=true ∧ z=simpleRoot i} ↔ _
        rw [Function.iterate_zero,Set.image_id]
        have he (i : Q.B) : beltRoot Q 1 i = simpleRoot i := by simp [beltRoot,beltChart,beltColour,h,grp]
        constructor
        · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,he i⟩
        · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,he i⟩
    · let m := t-2
      have hm : m+2=t := by dsimp [m]; omega
      obtain ⟨hB,hW,_⟩ := F47.blocks_lev Q.cs Q.chi (F44.levels_L1 Q)
      have h1 := hW m (by omega)
      have h2 := hB (Q.chi.order-m) (by omega) (by omega)
      have heq : Q.chi.order+2-(Q.chi.order-m)=t := by omega
      rw [heq,← h1,Set.image_image] at h2
      rw [← h2,ih m (by omega) (by omega),Set.image_image,← hm,beltColour_two]
      apply Set.image_congr
      intro i hi
      change grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) (beltRoot Q m i)) = _
      rw [← geom_mul]
      change _ = grp Q (beltChart Q (m+2)) _
      rw [beltChart_two,geom_mul Q _ (beltChart Q m)]
      rfl

theorem belt_root_inj (Q : CoxFactor) (t : ℕ) : Function.Injective (beltRoot Q t) :=
  (Representation.apply_bijective (F16.CoxeterSystem.geometricRepresentation Q.cs) _).1.comp (simple_injective Q)

theorem belt_mesh (Q : CoxFactor) (t : ℕ) {i : Q.B} (hi : Q.chi.colour i = beltColour t) :
    beltRoot Q t i + beltRoot Q (t+2) i = ∑ j, edgeWeight Q i j • beltRoot Q (t+1) j := by
  have hn : Q.chi.colour i ≠ beltColour (t+1) := by simp [beltColour,hi]
  have h := congrArg (grp Q (beltChart Q (t+1))) (mesh_identity Q (beltColour (t+1)) i hn)
  simp only [map_add,map_neg,map_sum,map_smul] at h
  have hi' : grp Q (beltChart Q (t+1)) (simpleRoot i) = -beltRoot Q t i := by
    rw [beltChart,geom_mul,block_simple Q _ i hi,map_neg]; rfl
  rw [hi',neg_neg] at h
  simpa only [beltRoot,show beltChart Q (t+2) = beltChart Q (t+1) * Q.chi.prod (beltColour (t+1)) from rfl,geom_mul] using h

theorem belt_mesh_mem (Q : CoxFactor) (t : ℕ) (ht : t ≤ Q.chi.order) {i : Q.B}
    (hi : Q.chi.colour i = beltColour t) :
    meshRow Q (beltRoot Q t i) (beltRoot Q (t+2) i) (beltRoot Q (t+1)) (edgeWeight Q i) ∈ beltRelations Q := by
  apply meshRow_mem Q _ _ _ _ (belt_root_inj Q _) (belt_mesh Q t hi) (t+1) (by omega)
  intro j h
  rw [belt_level Q _ (by omega)]
  refine ⟨j,?_,rfl⟩
  change Q.chi.colour j = !(beltColour t)
  have hn : Q.chi.colour i ≠ Q.chi.colour j := fun hh => h.ne' (edge_same Q hh)
  cases h1 : beltColour t <;> cases h2 : Q.chi.colour j <;> simp_all

/-- Ordered product of the level reflections of the common face strictly before `t`. -/
noncomputable def ridgePrefix (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) : ℕ → Q.G
  | 0 => 1
  | t+1 => F48.levProd Q.chi W t * ridgePrefix Q W t

theorem prefix_full (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) :
    ridgePrefix Q W (Q.chi.order+2) = F48.jvProd Q.chi W := by
  have H (n : ℕ) : ridgePrefix Q W n = ((List.range n).reverse.map (F48.levProd Q.chi W)).prod := by
    induction n with
    | zero => simp [ridgePrefix]
    | succ n ih => simp [ridgePrefix,List.range_succ,ih]
  exact H _

theorem full_cluster_iff (Q : CoxFactor) (C : Finset (Q.B →₀ ℝ)) (hC : C ⊆ aPos Q.cs)
    (hc : C.card = Fintype.card Q.B) :
    IsCluster Q C ↔ ridgePrefix Q C (Q.chi.order+2) = Q.chi.prod true * Q.chi.prod false := by
  classical
  rw [prefix_full]
  have hG := F48.gammaJV_eq Q.cs Q.irr Q.chi (F44.levels_L1 Q) (F49.compat_c1 Q.cs Q.chi)
  have hn := (F48.ncc Q.cs Q.chi).1
  constructor
  · intro h
    have H := h.1
    rw [← hG] at H
    obtain ⟨_,ha,hl⟩ := Finset.mem_filter.mp H
    have hs := (F48.RlApi.reflLength_eq_zero_iff Q.cs _).mp (show F48.reflLength Q.cs
      ((F48.jvProd Q.chi C)⁻¹*(Q.chi.prod true*Q.chi.prod false))=0 by
      change _ + _ = _ at ha
      omega)
    exact inv_mul_eq_one.mp hs
  · intro he
    apply cluster_of_card Q (C := C) _ hc
    rw [← hG]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr hC,?_,he ▸ (hn.trans hc.symm)⟩
    rw [he]
    change _ + F48.reflLength Q.cs (_⁻¹*_) = _
    rw [inv_mul_cancel,F48.RlApi.reflLength_one,add_zero]

theorem reflection_at (Q : CoxFactor) (g : Q.G) (i : Q.B) :
    rootRefl Q.cs (grp Q g (simpleRoot i)) = g * Q.cs.simple i * g⁻¹ := by
  change rootRefl Q.cs (F16.CoxeterSystem.geometricRepresentation Q.cs g (F16.simpleRoot i)) = _
  rw [F48.RootApi.rootRefl_conj Q.cs (show F16.simpleRoot i ∈ roots Q.cs from F19.Glue.simpleRoot_mem_roots Q.cs i),F48.RootApi.rootRefl_simpleRoot]

theorem level_unique (Q : CoxFactor) {t n : ℕ} (ht : t ≤ Q.chi.order+1) (hn : n ≤ Q.chi.order+1)
    {x : Q.B →₀ ℝ} (hxt : x ∈ lev Q.chi t) (hxn : x ∈ lev Q.chi n) : t=n := by
  have H := F44.levels_L1 Q
  exact (H.2.1 _ (H.1 _ ht hxt)).unique ⟨ht,hxt⟩ ⟨hn,hxn⟩

theorem toList_product {α G : Type*} [Monoid G] (S : Finset α) (f : α → G)
    (hc : (S : Set α).Pairwise (Function.onFun Commute f)) :
    (S.toList.map f).prod = S.noncommProd f hc := by
  have key : ∀ (X : Multiset G) (l : List G) (hX : X = (l : Multiset G))
      (comm : {x | x ∈ X}.Pairwise Commute), X.noncommProd comm = l.prod := by
    intro X l hX comm
    subst hX
    exact Multiset.noncommProd_coe l comm
  unfold Finset.noncommProd
  exact (key _ _ (by rw [← Multiset.map_coe,Finset.coe_toList]) _).symm

open Classical in
theorem level_insert (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) {a : Q.B →₀ ℝ} (ha : a ∉ W)
    (t : ℕ) (ht : t ≤ Q.chi.order+1) :
    F48.levProd Q.chi (insert a W) t =
      (if a ∈ lev Q.chi t then rootRefl Q.cs a else 1) * F48.levProd Q.chi W t := by
  classical
  by_cases h : a ∈ lev Q.chi t
  · rw [if_pos h]
    let S := W.filter (fun b => b ∈ lev Q.chi t)
    have hs : a ∉ S := fun hh => ha (Finset.mem_filter.mp hh).1
    have eqn : (insert a W).filter (fun b => b ∈ lev Q.chi t) = insert a S := by simp [S,Finset.filter_insert,h]
    have comm : ((insert a S : Finset _) : Set _).Pairwise (Function.onFun Commute (rootRefl Q.cs)) := by
      have mem : ∀ b ∈ insert a S, b ∈ lev Q.chi t := by
        intro b hb; rcases Finset.mem_insert.mp hb with rfl|hh; exact h; exact (Finset.mem_filter.mp hh).2
      intro x hx y hy _
      exact (F48.levc Q.cs Q.chi (F44.levels_L1 Q) t ht _ _ (mem _ hx) (mem _ hy)).2
    unfold F48.levProd
    rw [eqn,toList_product _ _ comm,Finset.noncommProd_insert_of_notMem _ _ _ _ hs]
    congr 1
    exact (toList_product S _ _).symm
  · simp [F48.levProd,h,Finset.filter_insert]

theorem level_commutes (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (t : ℕ) (ht : t ≤ Q.chi.order+1)
    {a : Q.B →₀ ℝ} (ha : a ∈ lev Q.chi t) : Commute (rootRefl Q.cs a) (F48.levProd Q.chi W t) := by
  classical
  apply Commute.list_prod_right
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  exact (F48.levc Q.cs Q.chi (F44.levels_L1 Q) t ht _ _ ha (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2).2

noncomputable def insertionRefl (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (t : ℕ) (x : Q.B →₀ ℝ) :=
  (ridgePrefix Q W t)⁻¹ * rootRefl Q.cs x * ridgePrefix Q W t

theorem prefix_insert (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (a : Q.B →₀ ℝ) (ha : a ∉ W)
    (t : ℕ) (ht : t ≤ Q.chi.order+1) (hL : a ∈ lev Q.chi t) (n : ℕ) (hn : n ≤ Q.chi.order+2) :
    ridgePrefix Q (insert a W) n = ridgePrefix Q W n * (if t<n then insertionRefl Q W t a else 1) := by
  classical
  induction n with
  | zero => simp [ridgePrefix]
  | succ n ih =>
    have lim : n ≤ Q.chi.order+1 := by omega
    rw [ridgePrefix,ridgePrefix,level_insert Q W ha n lim,ih (by omega)]
    by_cases hit : a ∈ lev Q.chi n
    · obtain rfl := level_unique Q ht lim hL hit
      rw [if_pos hit,if_neg (lt_irrefl _),if_pos (Nat.lt_succ_self _),mul_one]
      rw [(level_commutes Q W t ht hL).eq]
      unfold insertionRefl
      group
    · have ne : t ≠ n := fun eq => hit (eq ▸ hL)
      rw [if_neg hit,one_mul,mul_assoc]
      by_cases h : t<n
      · simp [h,show t<n+1 by omega]
      · simp [h,show ¬ t<n+1 by omega]

theorem insertion_cluster (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (hW : W ⊆ aPos Q.cs)
    (hn : W.card+1=Fintype.card Q.B) {a : Q.B →₀ ℝ} (ha : a ∉ W) (t : ℕ)
    (ht : t ≤ Q.chi.order+1) (hL : a ∈ lev Q.chi t) :
    IsCluster Q (insert a W) ↔ ridgePrefix Q W (Q.chi.order+2) * insertionRefl Q W t a =
      Q.chi.prod true * Q.chi.prod false := by
  rw [full_cluster_iff Q _ (Finset.insert_subset ((F44.levels_L1 Q).1 _ ht hL) hW)
    (by rw [Finset.card_insert_of_notMem ha]; exact hn),prefix_insert Q W a ha t ht hL _ le_rfl,if_pos (by omega)]

theorem complement_unique (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) {a b : Q.B →₀ ℝ}
    (ha : a ∉ W) (hb : b ∉ W) (hab : a≠b) (hA : IsCluster Q (insert a W)) (hB : IsCluster Q (insert b W))
    {x : Q.B →₀ ℝ} (hx : x ∉ W) (hX : IsCluster Q (insert x W)) : x=a ∨ x=b := by
  classical
  have mem {v} (hv : v ∉ W) (hc : IsCluster Q (insert v W)) : v ∈ linkRays Q W :=
    (linkRays_filter Q).mpr ⟨hv,hc.1⟩
  have hW := (F16.gammaC_isComplex Q.cs Q.chi).2 _ hA.1 _ (Finset.subset_insert _ _)
  have ht := two_complements Q W hW (wall_card Q ha hA)
  have hsub : ({a,b} : Finset _) ⊆ linkRays Q W := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact mem ha hA
    · exact (Finset.mem_singleton.mp hv) ▸ mem hb hB
  have eqn := Finset.eq_of_subset_of_card_le hsub (by simpa [hab] using ht)
  simpa only [← eqn,Finset.mem_insert,Finset.mem_singleton] using mem hx hX

noncomputable def advance (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (t : ℕ) :=
  (beltChart Q (t+1))⁻¹ * F48.levProd Q.chi W t * beltChart Q t

theorem simple_acts (Q : CoxFactor) (k : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple k) x = x -
      (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot k) x) • simpleRoot k :=
  F20.Glue.geometricRepresentation_simple_apply Q.cs k x

theorem off_simple (Q : CoxFactor) {k j : Q.B} (hne : k ≠ j) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple k) x j = x j := by simp [simple_acts,simpleRoot,hne]

theorem block_at_simple (Q : CoxFactor) (e : Bool) (j : Q.B) (hj : Q.chi.colour j=e) (x : Q.B →₀ ℝ) :
    grp Q (Q.chi.prod e) x j = grp Q (Q.cs.simple j) x j := by
  rw [block_coord,if_pos hj,simple_acts]; simp [simpleRoot]

theorem block_after_simple (Q : CoxFactor) (e : Bool) (k : Q.B) (hk : Q.chi.colour k=e)
    (x : Q.B →₀ ℝ) (j : Q.B) :
    grp Q (Q.chi.prod e) (grp Q (Q.cs.simple k) x) j =
      if k=j then x j else grp Q (Q.chi.prod e) x j := by
  by_cases he : k=j
  · subst j
    rw [if_pos rfl,block_at_simple Q e k hk,← geom_mul]
    simp [grp]
  · rw [if_neg he]
    by_cases hj : Q.chi.colour j=e
    · rw [block_at_simple Q e j hj,← geom_mul,(Q.chi.comm j k (hj.trans hk.symm)).eq,
        geom_mul,off_simple Q he,← block_at_simple Q e j hj]
    · simp only [block_coord,if_neg hj,off_simple Q he]

theorem advance_coord (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (t : ℕ) (ht : t ≤ Q.chi.order+1)
    (x : Q.B →₀ ℝ) (j : Q.B) :
    grp Q (advance Q W t) x j =
      if Q.chi.colour j = beltColour t ∧ beltRoot Q t j ∉ W then grp Q (Q.chi.prod (beltColour t)) x j else x j := by
  classical
  induction W using Finset.induction_on generalizing x with
  | empty =>
    have self : (Q.chi.prod (beltColour t))⁻¹ = Q.chi.prod (beltColour t) :=
      inv_eq_of_mul_eq_one_left (F20.Glue.prod_mul_self Q.cs ⟨Q.chi.colour,Q.chi.comm⟩ _)
    have eq : advance Q ∅ t = Q.chi.prod (beltColour t) := by
      simp [advance,F48.levProd,beltChart,self]
    rw [eq]
    by_cases hj : Q.chi.colour j = beltColour t
    · simp [hj]
    · simp [hj,block_coord]
  | insert y W hy ih =>
    by_cases hit : y ∈ lev Q.chi t
    · obtain ⟨k,hk,rfl⟩ := (belt_level Q t ht) ▸ hit
      change Q.chi.colour k = beltColour t at hk
      have eq : advance Q (insert (beltRoot Q t k) W) t = advance Q W t * Q.cs.simple k := by
        unfold advance
        rw [level_insert Q W hy t ht,if_pos hit,
          (level_commutes Q W t ht hit).eq]
        change _ * (F48.levProd Q.chi W t * rootRefl Q.cs (grp Q (beltChart Q t) (simpleRoot k))) * _ = _
        rw [reflection_at]; group
      rw [eq,geom_mul,ih]
      by_cases hkj : k=j
      · subst j
        simp [hk,hy,block_after_simple Q _ k hk]
      · have hn : beltRoot Q t j ≠ beltRoot Q t k := fun h => hkj ((belt_root_inj Q t h).symm)
        simp only [Finset.mem_insert,hn,false_or,block_after_simple Q _ k hk,if_neg hkj,off_simple Q hkj]
    · have eq : advance Q (insert y W) t = advance Q W t := by simp [advance,level_insert Q W hy t ht,hit]
      rw [eq,ih]
      by_cases hj : Q.chi.colour j = beltColour t
      · have hne : beltRoot Q t j ≠ y := fun h => hit (h ▸ ((belt_level Q t ht).symm ▸ Set.mem_image_of_mem _ hj))
        simp [hj,hne]
      · simp [hj]

noncomputable def rootChart (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (t : ℕ) :=
  (beltChart Q t)⁻¹ * ridgePrefix Q W t * (ridgePrefix Q W A)⁻¹ * beltChart Q A

/-- Root of the first exchanged reflection in the current simple-root coordinates. -/
noncomputable def tracked (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B) (t : ℕ) :=
  -grp Q (rootChart Q W A t) (simpleRoot i)

theorem tracked_start (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B) :
    tracked Q W A i A = -simpleRoot i := by
  have h : rootChart Q W A A=1 := by unfold rootChart; group
  simp [tracked,h,grp]

theorem tracked_step (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B) (t : ℕ) :
    tracked Q W A i (t+1) = grp Q (advance Q W t) (tracked Q W A i t) := by
  have h : rootChart Q W A (t+1) = advance Q W t * rootChart Q W A t := by
    unfold rootChart advance; rw [ridgePrefix]; group
  simp [tracked,h,geom_mul]

theorem tracked_root (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B) (t : ℕ) :
    tracked Q W A i t ∈ roots Q.cs := by
  exact F19.Glue.neg_mem_roots_of Q.cs (rootChart Q W A t) i

theorem tracked_reflection (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B) (t : ℕ) (j : Q.B) :
    insertionRefl Q W t (beltRoot Q t j) = insertionRefl Q W A (beltRoot Q A i) ↔
      rootRefl Q.cs (tracked Q W A i t) = Q.cs.simple j := by
  unfold insertionRefl beltRoot tracked
  rw [reflection_at,reflection_at,F48.RootApi.rootRefl_neg Q.cs (show grp Q (rootChart Q W A t)
    (simpleRoot i) ∈ roots Q.cs from ⟨_,i,rfl⟩),reflection_at]
  unfold rootChart
  constructor <;> intro h
  · calc
      _ = (beltChart Q t)⁻¹ * ridgePrefix Q W t *
        ((ridgePrefix Q W A)⁻¹ * (beltChart Q A * Q.cs.simple i * (beltChart Q A)⁻¹) * ridgePrefix Q W A) *
          (ridgePrefix Q W t)⁻¹ * beltChart Q t := by group
      _ = _ := by rw [← h]; group
  · calc
      _ = (ridgePrefix Q W t)⁻¹ * beltChart Q t *
        (((beltChart Q t)⁻¹ * ridgePrefix Q W t * (ridgePrefix Q W A)⁻¹ * beltChart Q A) *
          Q.cs.simple i * ((beltChart Q t)⁻¹ * ridgePrefix Q W t * (ridgePrefix Q W A)⁻¹ * beltChart Q A)⁻¹) *
        (beltChart Q t)⁻¹ * ridgePrefix Q W t := by rw [h]; group
      _ = _ := by group

theorem current_mem (Q : CoxFactor) {t : ℕ} (ht : t ≤ Q.chi.order+1) {j : Q.B}
    (hj : Q.chi.colour j=beltColour t) : beltRoot Q t j ∈ lev Q.chi t := by
  rw [belt_level Q t ht]; exact ⟨j,hj,rfl⟩

theorem positive_simple' (Q : CoxFactor) (i : Q.B) : IsNonneg (simpleRoot i : Q.B →₀ ℝ) := by
  intro j
  simp [simpleRoot,Finsupp.single_apply]; split <;> norm_num

/-- A sign change in the interior would give a third complement to the common face. -/
theorem tracked_positive (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A B : ℕ) (i k : Q.B)
    (hAB : A ≤ B) (hB : B ≤ Q.chi.order+1) (hi : Q.chi.colour i=beltColour A) (hk : Q.chi.colour k=beltColour B)
    (ha : beltRoot Q A i ∉ W) (hb : beltRoot Q B k ∉ W) (hab : beltRoot Q A i ≠ beltRoot Q B k)
    (hCa : IsCluster Q (insert (beltRoot Q A i) W)) (hCb : IsCluster Q (insert (beltRoot Q B k) W)) :
    A < B ∧ (∀ t, A<t → t ≤ B → IsNonneg (tracked Q W A i t)) ∧ tracked Q W A i B = simpleRoot k := by
  classical
  let Z := tracked Q W A i
  have hA : A ≤ Q.chi.order+1 := le_trans hAB hB
  have wa : W ⊆ aPos Q.cs := fun _ h => labels_in_ap Q hCa.1 (Finset.mem_insert_of_mem h)
  have hn := wall_card Q ha hCa
  have ha' := (insertion_cluster Q W wa hn ha A hA (current_mem Q hA hi)).mp hCa
  have equiv (t : ℕ) (ht : t ≤ Q.chi.order+1) (j : Q.B) (hj : Q.chi.colour j=beltColour t)
      (hnj : beltRoot Q t j ∉ W) :
      IsCluster Q (insert (beltRoot Q t j) W) ↔ rootRefl Q.cs (Z t) = Q.cs.simple j := by
    rw [insertion_cluster Q W wa hn hnj t ht (current_mem Q ht hj),← ha',
      mul_right_inj,tracked_reflection]
  have eqb := (equiv B hB k hk hb).mp hCb
  have ends : Z B = simpleRoot k ∨ Z B = -simpleRoot k :=
    F48.RootApi.rootRefl_inj Q.cs (tracked_root Q W A i B) (F19.Glue.simpleRoot_mem_roots Q.cs k)
      (eqb.trans (F48.RootApi.rootRefl_simpleRoot Q.cs k).symm)
  have hlt : A<B := by
    apply lt_of_le_of_ne hAB
    rintro rfl
    rw [show Z A = -simpleRoot i from tracked_start Q W A i] at ends
    rcases ends with h|h
    · have hv := congrArg (fun x : Q.B →₀ ℝ => x i) h
      by_cases eq : k=i <;> norm_num [simpleRoot,eq] at hv
    · exact hab (congrArg (beltRoot Q A) (simple_injective Q (neg_inj.mp h)))
  have hpos (t : ℕ) (ha' : A<t) (hb' : t ≤ B) : IsNonneg (Z t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      have ht : t ≤ Q.chi.order+1 := by omega
      have step : ∀ j, Z (t+1) j =
        if Q.chi.colour j=beltColour t ∧ beltRoot Q t j ∉ W then grp Q (Q.chi.prod (beltColour t)) (Z t) j else Z t j := by
        intro j; rw [show Z (t+1) = _ from tracked_step Q W A i t,advance_coord Q W t ht]
      by_cases hstart : A=t
      · subst t
        have H : Z A = -simpleRoot i := tracked_start Q W A i
        intro j
        rw [step,H,map_neg,block_simple Q _ i hi]
        by_cases hji : j=i
        · subst j; simp [hi,ha,simpleRoot]
        · simp [simpleRoot,Ne.symm hji]
      · have prev := ih (by omega) (by omega)
        rcases root_sign Q (Z (t+1)) (tracked_root Q W A i _) with h|h
        · exact h
        exfalso
        have supp (j) (hj : Z t j ≠ 0) : Q.chi.colour j=beltColour t ∧ beltRoot Q t j ∉ W := by
          by_contra miss
          have hn := h j
          rw [Finsupp.neg_apply,step,if_neg miss] at hn
          exact hj (by linarith [prev j])
        obtain ⟨j,hj|hj⟩ := F19.supp_c Q.cs _ (tracked_root Q W A i t) (by
          intro p q hp hq hpq
          have eqcol := (supp p hp).1.trans (supp q hq).1.symm
          have edge := F19.Glue.coxeterGraph_adj_iff.mp hpq
          exact edge.2 (same_colour_entry Q edge.1 eqcol))
        · change Z t = simpleRoot j at hj
          have hZ : Z t j ≠0 := by rw [hj]; simp [simpleRoot]
          obtain ⟨hc,hnj⟩ := supp _ hZ
          have hC := (equiv t ht j hc hnj).mpr (by rw [hj]; exact F48.RootApi.rootRefl_simpleRoot Q.cs j)
          rcases complement_unique Q W ha hb hab hCa hCb hnj hC with eq|eq
          · exact hstart (level_unique Q hA ht (current_mem Q hA hi) (eq ▸ current_mem Q ht hc))
          · have hBt := level_unique Q hB ht (current_mem Q hB hk) (eq ▸ current_mem Q ht hc)
            omega
        · change Z t = -simpleRoot j at hj
          have neg := prev j
          change Z t j ≥ 0 at neg
          rw [hj] at neg
          norm_num [simpleRoot] at neg
  refine ⟨hlt,hpos,ends.resolve_right ?_⟩
  intro bad
  have h := hpos B hlt le_rfl k
  change 0 ≤ Z B k at h
  rw [bad] at h
  norm_num [simpleRoot] at h

def band (Q : CoxFactor) (e : Bool) : Finset Q.B := Finset.univ.filter (fun j => Q.chi.colour j=e)

theorem mem_band (Q : CoxFactor) {e : Bool} {j : Q.B} : j ∈ band Q e ↔ Q.chi.colour j=e := by simp [band]

noncomputable def neighbourSum (Q : CoxFactor) (x : Q.B →₀ ℝ) (j : Q.B) := ∑ i, edgeWeight Q j i*x i

theorem sum_opposite (Q : CoxFactor) (e : Bool) (i : Q.B) (hi : Q.chi.colour i=e) (f : Q.B → ℝ) :
    (∑ j, edgeWeight Q i j*f j) = ∑ j ∈ band Q (!e), edgeWeight Q i j*f j := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ h
  have hn : Q.chi.colour j ≠ !e := fun h' => h ((mem_band Q).mpr h')
  have hc : Q.chi.colour i = Q.chi.colour j := by
    cases e <;> cases hj : Q.chi.colour j <;> simp_all
  rw [edge_same Q hc,zero_mul]

theorem sum_neighbours (Q : CoxFactor) (e : Bool) (x : Q.B →₀ ℝ) (f : Q.B → ℝ) :
    (∑ i ∈ band Q e, x i*(∑ j,edgeWeight Q i j*f j)) =
      ∑ j ∈ band Q (!e), neighbourSum Q x j*f j := by
  calc
    _ = ∑ i ∈ band Q e, ∑ j ∈ band Q (!e), x i*(edgeWeight Q i j*f j) := by
      apply Finset.sum_congr rfl; intro i hi
      rw [sum_opposite Q e i ((mem_band Q).mp hi),Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      rw [neighbourSum,sum_opposite Q (!e) j ((mem_band Q).mp hj),Bool.not_not,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [edge_symm Q i j]; ring

noncomputable def potential (Q : CoxFactor) (t : ℕ) (x : Q.B →₀ ℝ) (h : (Q.B →₀ ℝ) → ℝ) :=
  (∑ i ∈ band Q (beltColour t), (neighbourSum Q x i - x i)*h (beltRoot Q t i)) -
    ∑ j ∈ band Q (!(beltColour t)), x j*h (beltRoot Q (t+1) j)

noncomputable def meshCost (Q : CoxFactor) (t : ℕ) (x : Q.B →₀ ℝ) (h : (Q.B →₀ ℝ) → ℝ) :=
  ∑ i ∈ band Q (beltColour t), x i*meshRow Q (beltRoot Q t i) (beltRoot Q (t+2) i)
    (beltRoot Q (t+1)) (edgeWeight Q i) h

noncomputable def charge (Q : CoxFactor) (t : ℕ) (x y : Q.B →₀ ℝ) (h : (Q.B →₀ ℝ) → ℝ) :=
  ∑ i ∈ band Q (beltColour t), (y i+x i-neighbourSum Q x i)*h (beltRoot Q t i)

theorem cost_identity (Q : CoxFactor) (t : ℕ) (x y : Q.B →₀ ℝ) (h : (Q.B →₀ ℝ) → ℝ)
    (hoff : ∀ j, Q.chi.colour j ≠ beltColour t → y j = x j) :
    meshCost Q t y h = potential Q t x h - potential Q (t+1) y h + charge Q t x y h := by
  let e := beltColour t
  have ho : (∑ j ∈ band Q (!e), y j*h (beltRoot Q (t+1) j)) = ∑ j ∈ band Q (!e), x j*h (beltRoot Q (t+1) j) := by
    apply Finset.sum_congr rfl; intro j hj
    rw [hoff j (by have hh := (mem_band Q).mp hj; simp [hh,e])]
  unfold meshCost potential charge meshRow
  simp only [show beltColour (t+1) = !e from rfl,show beltColour t = e from rfl,Bool.not_not,
    mul_sub,mul_add,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [sum_neighbours Q e y (fun j => h (beltRoot Q (t+1) j)),ho]
  abel

theorem meshCost_mem (Q : CoxFactor) (t : ℕ) (ht : t ≤ Q.chi.order) (x : Q.B →₀ ℝ) (hx : IsNonneg x) :
    meshCost Q t x ∈ AddSubmonoid.closure (beltRelations Q) := by
  let T (i : Q.B) := meshRow Q (beltRoot Q t i) (beltRoot Q (t+2) i) (beltRoot Q (t+1)) (edgeWeight Q i)
  have H : (∑ i ∈ band Q (beltColour t), x i • T i) ∈ AddSubmonoid.closure (beltRelations Q) := by
    apply AddSubmonoid.sum_mem
    intro i hi
    exact belt_smul Q (AddSubmonoid.subset_closure (belt_mesh_mem Q t ht ((mem_band Q).mp hi))) (hx i)
  have eqn : meshCost Q t x = ∑ i ∈ band Q (beltColour t), x i • T i := by
    funext h
    simp only [meshCost,T,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact eqn.symm ▸ H

theorem charge_interior (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (t : ℕ) (ht : t ≤ Q.chi.order+1)
    (x : Q.B →₀ ℝ) (h : (Q.B →₀ ℝ) → ℝ) (hW : ∀ y ∈ W, h y=0) :
    charge Q t x (grp Q (advance Q W t) x) h = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have he := (mem_band Q).mp hi
  by_cases hw : beltRoot Q t i ∈ W
  · rw [hW _ hw,mul_zero]
  · rw [advance_coord Q W t ht,if_pos ⟨he,hw⟩,block_mesh_coord Q _ x _ he]
    simp [neighbourSum]

theorem zero_potential (Q : CoxFactor) (t : ℕ) (h : (Q.B →₀ ℝ) → ℝ) : potential Q t 0 h = 0 := by
  simp [potential,neighbourSum]

theorem zero_cost (Q : CoxFactor) (t : ℕ) : meshCost Q t 0 = 0 := by
  funext h; simp [meshCost]

theorem single_charge_start (Q : CoxFactor) (t : ℕ) (i : Q.B) (hi : Q.chi.colour i=beltColour t) (h : (Q.B →₀ ℝ) → ℝ) :
    charge Q t 0 (simpleRoot i) h = h (beltRoot Q t i) := by
  unfold charge
  rw [Finset.sum_eq_single i]
  · simp [simpleRoot,neighbourSum]
  · intro j _ hj; simp [simpleRoot,neighbourSum,Ne.symm hj]
  · exact fun hn => False.elim (hn ((mem_band Q).mpr hi))

theorem single_charge_end (Q : CoxFactor) (t : ℕ) (i : Q.B) (hi : Q.chi.colour i=beltColour t) (h : (Q.B →₀ ℝ) → ℝ) :
    charge Q t (simpleRoot i) 0 h = h (beltRoot Q t i) := by
  have hn (j) (hj : j ∈ band Q (beltColour t)) : neighbourSum Q (simpleRoot i) j=0 := by
    rw [neighbourSum,Finset.sum_eq_single i,edge_same Q (((mem_band Q).mp hj).trans hi.symm),zero_mul]
    · intro m _ hm; simp [simpleRoot,Ne.symm hm]
    · simp
  unfold charge
  rw [Finset.sum_eq_single i]
  · rw [hn i ((mem_band Q).mpr hi)]; simp [simpleRoot]
  · intro j hj hji; rw [hn j hj]; simp [simpleRoot,Ne.symm hji]
  · exact fun h => False.elim (h ((mem_band Q).mpr hi))

theorem tracked_first (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A : ℕ) (i : Q.B)
    (hA : A ≤ Q.chi.order+1) (hi : Q.chi.colour i = beltColour A) (ha : beltRoot Q A i ∉ W) :
    tracked Q W A i (A+1) = simpleRoot i := by
  ext j
  rw [tracked_step,tracked_start,advance_coord Q W A hA,map_neg,block_simple Q _ i hi,neg_neg]
  by_cases eq : i=j
  · subst j; rw [if_pos ⟨hi,ha⟩]
  · simp [simpleRoot,eq]

/-- The nonnegative mesh coefficients telescope to the endpoint values on functions vanishing on the ridge. -/
theorem cost_between (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A B : ℕ) (i k : Q.B)
    (hAB : A<B) (hB : B ≤ Q.chi.order+1) (hi : Q.chi.colour i=beltColour A) (hk : Q.chi.colour k=beltColour B)
    (ha : beltRoot Q A i ∉ W) (hpos : ∀ t, A<t → t ≤ B → IsNonneg (tracked Q W A i t))
    (hend : tracked Q W A i B = simpleRoot k) :
    ∃ z ∈ AddSubmonoid.closure (beltRelations Q), ∀ h, (∀ w ∈ W, h w=0) →
      z h = h (beltRoot Q A i) + h (beltRoot Q B k) := by
  let Z := tracked Q W A i
  have hA : A ≤ Q.chi.order := by omega
  have h0 : Z (A+1) = simpleRoot i := tracked_first Q W A i (by omega) hi ha
  have H (n : ℕ) (ha' : A < n) (hn : n ≤ B) :
      ∃ z ∈ AddSubmonoid.closure (beltRelations Q), ∀ h, (∀ w ∈ W, h w=0) →
        z h = h (beltRoot Q A i)-potential Q n (Z n) h := by
    induction n with
    | zero => omega
    | succ t ih =>
      by_cases heq : t=A
      · subst t
        refine ⟨meshCost Q A (simpleRoot i),meshCost_mem Q A hA _ (positive_simple' Q i),?_⟩
        intro h _
        rw [h0,cost_identity Q A 0 (simpleRoot i) h (by
          intro j hne
          have hij : i ≠ j := fun eq => hne (eq ▸ hi)
          simp [simpleRoot,hij]),zero_potential,single_charge_start Q A i hi]
        ring
      · obtain ⟨z,hz,he⟩ := ih (by omega) (by omega)
        refine ⟨z + meshCost Q t (Z (t+1)),AddSubmonoid.add_mem _ hz
          (meshCost_mem Q t (by omega) _ (hpos _ (by omega) hn)),?_⟩
        intro h hw
        have lim : t ≤ Q.chi.order+1 := by omega
        have step : Z (t+1)=grp Q (advance Q W t) (Z t) := tracked_step Q W A i t
        have hoff (j) (hj : Q.chi.colour j ≠ beltColour t) : Z (t+1) j = Z t j := by
          rw [step,advance_coord Q W t lim,if_neg (fun H => hj H.1)]
        rw [Pi.add_apply,he h hw,cost_identity Q t (Z t) (Z (t+1)) h hoff]
        rw [show charge Q t (Z t) (Z (t+1)) h = 0 from step ▸ charge_interior Q W t lim (Z t) h hw]
        ring
  obtain ⟨z,hz,he⟩ := H B hAB le_rfl
  refine ⟨z,hz,?_⟩
  intro h hw
  have close := cost_identity Q B (simpleRoot k) 0 h (by
    intro j hj
    have hkj : k≠j := fun eq => hj (eq ▸ hk)
    simp [simpleRoot,hkj])
  rw [zero_cost,Pi.zero_apply,zero_potential,single_charge_end Q B k hk] at close
  have hh := he h hw
  change Z B = simpleRoot k at hend
  rw [hend] at hh
  linarith

theorem cone_sub_linear (Q : CoxFactor) {z : ((Q.B →₀ ℝ) → ℝ) → ℝ} (hz : z ∈ AddSubmonoid.closure (beltRelations Q))
    (h : (Q.B →₀ ℝ) → ℝ) (L : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) : z (fun y => h y-L y) = z h := by
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨a,b,W,ta,tb,c,_,_,_,_,he,_,rfl⟩ := hz
    exact wall_sub_linear Q _ _ _ _ _ _ (relation_on_labels Q he) h L
  | zero => rfl
  | add x y _ _ hx hy => exact congrArg₂ (·+·) hx hy

theorem ordered_wall_decomposition (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (A B : ℕ) (i k : Q.B)
    (hAB : A≤B) (hB : B ≤ Q.chi.order+1) (hi : Q.chi.colour i=beltColour A) (hk : Q.chi.colour k=beltColour B)
    (ha : beltRoot Q A i ∉ W) (hb : beltRoot Q B k ∉ W) (hab : beltRoot Q A i ≠ beltRoot Q B k)
    (hCa : IsCluster Q (insert (beltRoot Q A i) W)) (hCb : IsCluster Q (insert (beltRoot Q B k) W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (htb : 0<tb)
    (he : ta • HXRF.lam Q (beltRoot Q A i) + tb • HXRF.lam Q (beltRoot Q B k) = ∑ w ∈ W,c w • HXRF.lam Q w) :
    wallForm Q (beltRoot Q A i) (beltRoot Q B k) W ta tb c ∈ AddSubmonoid.closure (beltRelations Q) := by
  obtain ⟨hlt,hpos,hend⟩ := tracked_positive Q W A B i k hAB hB hi hk ha hb hab hCa hCb
  obtain ⟨z,hz,hev⟩ := cost_between Q W A B i k hlt hB hi hk ha hpos hend
  let a := beltRoot Q A i
  let b := beltRoot Q B k
  have H : wallForm Q a b W ta tb c = tb • z := by
    funext h
    let L := (interpolate Q (insert a W) h).comp (lamLinear Q)
    let f := fun x => h x - L x
    have hf (x) (hx : x ∈ insert a W) : f x=0 := by
      change h x-interpolate Q _ h (HXRF.lam Q x) = 0
      rw [interpolate_on Q hCa h x hx,sub_self]
    have hfW := fun w (hw : w ∈ W) => hf w (Finset.mem_insert_of_mem hw)
    have wall := wall_sub_linear Q _ _ _ _ _ _ (relation_on_labels Q he) h L
    change wallForm Q a b W ta tb c f = wallForm Q a b W ta tb c h at wall
    have hv : z f = f a+f b := hev f hfW
    change wallForm Q a b W ta tb c h = tb*z h
    rw [← wall,← cone_sub_linear Q hz h L]
    change ta*f a + tb*f b - ∑ w ∈ W, c w * f w = tb * z f
    rw [hv,hf _ (Finset.mem_insert_self _ _),Finset.sum_eq_zero (fun w hw => by rw [hfW w hw,mul_zero])]
    ring
  rw [H]
  exact belt_smul Q hz htb.le

/-- Every exchange wall form is a finite sum of relations with single-level positive support. -/
theorem wall_decomposition (Q : CoxFactor) (W : Finset (Q.B →₀ ℝ)) (a b : Q.B →₀ ℝ)
    (ha : a ∉ W) (hb : b ∉ W) (hab : a≠b) (hA : IsCluster Q (insert a W)) (hB : IsCluster Q (insert b W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (hta : 0<ta) (htb : 0<tb)
    (he : ta • HXRF.lam Q a + tb • HXRF.lam Q b = ∑ w ∈ W,c w • HXRF.lam Q w) :
    wallForm Q a b W ta tb c ∈ AddSubmonoid.closure (beltRelations Q) := by
  have levs := (F44.levels_L1 Q).2.1
  obtain ⟨A,⟨hA',hLa⟩,_⟩ := levs a (labels_in_ap Q hA.1 (Finset.mem_insert_self _ _))
  obtain ⟨B,⟨hB',hLb⟩,_⟩ := levs b (labels_in_ap Q hB.1 (Finset.mem_insert_self _ _))
  obtain ⟨i,hi,rfl⟩ := (belt_level Q A hA') ▸ hLa
  obtain ⟨k,hk,rfl⟩ := (belt_level Q B hB') ▸ hLb
  rcases le_total A B with hle|hle
  · exact ordered_wall_decomposition Q W A B i k hle hB' hi hk ha hb hab hA hB ta tb c htb he
  · have H := ordered_wall_decomposition Q W B A k i hle hA' hk hi hb ha hab.symm hB hA tb ta c hta
      ((add_comm _ _).trans he)
    have eqn : wallForm Q (beltRoot Q A i) (beltRoot Q B k) W ta tb c =
        wallForm Q (beltRoot Q B k) (beltRoot Q A i) W tb ta c := by
      funext h
      unfold wallForm
      rw [add_comm]
    exact eqn.symm ▸ H

theorem belt_of_negative_wall (Q : CoxFactor) (i : Q.B) (W : Finset (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ)
    (ha : -simpleRoot i ∉ W) (hb : b ∉ W) (hab : -simpleRoot i ≠ b)
    (hA : IsCluster Q (insert (-simpleRoot i) W)) (hB : IsCluster Q (insert b W))
    (ta tb : ℝ) (c : (Q.B →₀ ℝ) → ℝ) (hta : 0 < ta) (htb : 0 < tb)
    (he : ta • HXRF.lam Q (-simpleRoot i) + tb • HXRF.lam Q b = ∑ w ∈ W, c w • HXRF.lam Q w) :
    wallForm Q (-simpleRoot i) b W ta tb c ∈ AddSubmonoid.closure (beltRelations Q) := by
  exact wall_decomposition Q W (-simpleRoot i) b ha hb hab hA hB ta tb c hta htb he

end U07Aux

theorem unitProof_ConvAll : ConvAll := by
  intro Q
  apply U07Aux.conv_of_negative Q
  intro i b r hr W ha hb hab hA hB ta tb c hta htb he
  exact U07Aux.abs_of_decomposition Q r hr
    (U07Aux.belt_of_negative_wall Q i W b ha hb hab hA hB ta tb c hta htb he)

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U08RAux

variable {V : Type*} [LinearOrder V]

/-- The coordinate chain of a vertex, restricted to the relative faces. -/
def vertex (D : Finset (Finset V)) (x : V) : Chains D 0 :=
  fun t => if t.val = {x} then 1 else 0

theorem edge_column (D : Finset (Finset V)) {x y : V} (hxy : x < y)
    (h : ({x, y} : Finset V) ∈ D) :
    vertex D y - vertex D x ∈ LinearMap.range (bd D 1 0) := by
  classical
  have hne := ne_of_lt hxy
  let e : faces D 1 := ⟨{x, y}, Finset.mem_filter.mpr ⟨h, by simp [hne]⟩⟩
  refine ⟨fun j => if j = e then 1 else 0, ?_⟩
  funext t
  change (∑ j : faces D 1, bdMatrix D 1 0 t j * (if j = e then 1 else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (∑ v ∈ ({x, y} : Finset V),
    if ({x, y} : Finset V).erase v = t.val then sign {x, y} v else 0) = _
  have sx : sign {x, y} x = 1 := by
    simp [sign, Finset.filter_insert, Finset.filter_singleton, hxy.not_gt]
  have sy : sign {x, y} y = -1 := by
    simp [sign, Finset.filter_insert, Finset.filter_singleton, hxy]
  have ex : ({x, y} : Finset V).erase x = {y} := Finset.erase_insert (by simpa using hne)
  have ey : ({x, y} : Finset V).erase y = {x} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simpa using hne.symm)]
  simp only [Finset.sum_insert (show x ∉ ({y} : Finset V) by simpa using hne),
    Finset.sum_singleton, sx, sy, ex, ey, Pi.sub_apply, vertex,
    eq_comm (a := ({y} : Finset V)) (b := t.val),
    eq_comm (a := ({x} : Finset V)) (b := t.val)]
  split_ifs <;> decide

theorem vertex_old (U O : Finset (Finset V)) {x : V} (hx : {x} ∈ O) :
    vertex (U \ O) x = 0 := by
  funext t
  have hn := (Finset.mem_sdiff.mp (Finset.mem_filter.mp t.property).1).2
  have hne : t.val ≠ {x} := fun he => hn (he ▸ hx)
  simp [vertex, hne]

theorem edge_difference (U O : Finset (Finset V))
    (down : ∀ s ∈ O, ∀ t, t ⊆ s → t ∈ O) {x y : V} (h : {x, y} ∈ U) :
    vertex (U \ O) y - vertex (U \ O) x ∈ LinearMap.range (bd (U \ O) 1 0) := by
  classical
  by_cases ho : ({x, y} : Finset V) ∈ O
  · have hx := vertex_old U O (down _ ho {x} (by simp))
    have hy := vertex_old U O (down _ ho {y} (by simp))
    simp [hx, hy]
  have he := Finset.mem_sdiff.mpr ⟨h, ho⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact edge_column _ hxy he
  · simp
  · have hh := edge_column (U \ O) hyx (by rw [Finset.pair_comm]; exact he)
    simpa only [neg_sub] using (LinearMap.range (bd (U \ O) 1 0)).neg_mem hh

theorem all_boundaries (U O : Finset (Finset V))
    (down : ∀ s ∈ O, ∀ t, t ⊆ s → t ∈ O)
    (paths : ∀ x, {x} ∈ U → ∃ y, {y} ∈ O ∧
      Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ U) x y) :
    LinearMap.range (bd (U \ O) 1 0) = ⊤ := by
  classical
  let D := U \ O
  let R := LinearMap.range (bd D 1 0)
  have pathDiff {x y : V} (hp : Relation.ReflTransGen
      (fun a b : V => ({a, b} : Finset V) ∈ U) x y) :
      vertex D y - vertex D x ∈ R := by
    induction hp with
    | refl => simp
    | @tail y z _ h ih =>
      have hz : vertex D z - vertex D y ∈ R := edge_difference U O down h
      simpa only [sub_add_sub_cancel] using R.add_mem hz ih
  have hVertex (x : V) (hx : {x} ∈ U) : vertex D x ∈ R := by
    obtain ⟨y, hy, hp⟩ := paths x hx
    have h := pathDiff hp
    change vertex (U \ O) y - vertex D x ∈ R at h
    rw [vertex_old U O hy, zero_sub] at h
    simpa only [neg_neg] using R.neg_mem h
  have single (t : faces D 0) : (fun i : faces D 0 => if i = t then (1 : ℤ) else 0) ∈ R := by
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.property
    have hc1 : t.val.card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    have hu := (Finset.mem_sdiff.mp ht).1
    rw [hx] at hu
    convert hVertex x hu using 1
    funext i
    simp only [vertex, ← hx, Subtype.ext_iff]
  apply top_unique
  intro c _
  have h := R.sum_mem (t := Finset.univ) (fun t _ => R.smul_mem (c t) (single t))
  convert h using 1
  funext i
  simp [Finset.sum_apply, mul_ite]

theorem empty_faces (U O : Finset (Finset V)) (hOld : ∅ ∈ O)
    (size : ∀ s ∈ U, s.card ≤ 2) (n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    IsEmpty (faces (U \ O) n) := by
  constructor
  intro t
  obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.property
  obtain ⟨hu, ho⟩ := Finset.mem_sdiff.mp ht
  have hs := size _ hu
  have hn : t.val.card ≠ 0 := by
    intro h
    exact ho ((Finset.card_eq_zero.mp h) ▸ hOld)
  omega

/-- In a graph pair, paths to old vertices kill degree zero. In degree one
the homology is the cycle submodule itself because there are no two-faces. -/
theorem graph_step (U O : Finset (Finset V))
    (hOld : ∅ ∈ O) (down : ∀ s ∈ O, ∀ t, t ⊆ s → t ∈ O)
    (size : ∀ s ∈ U, s.card ≤ 2)
    (paths : ∀ x, {x} ∈ U → ∃ y, {y} ∈ O ∧
      Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ U) x y) :
    StepGood U O 1 := by
  classical
  constructor
  · intro n hn
    by_cases h0 : n = 0
    · subst n
      apply Submodule.Quotient.subsingleton_iff.mpr
      have hr : LinearMap.range (relBd U O (0 + 1) 0) = ⊤ := all_boundaries U O down paths
      rw [hr, Submodule.comap_top]
    · let _ := empty_faces U O hOld size n h0 hn
      infer_instance
  · let _ := empty_faces U O hOld size (1 + 1) (by decide) (by decide)
    have hb : relBd U O (1 + 1) 1 = 0 := by
      apply LinearMap.ext
      intro c
      calc
        relBd U O (1 + 1) 1 c = relBd U O (1 + 1) 1 0 :=
          congrArg _ (Subsingleton.elim c 0)
        _ = 0 := map_zero _
    let Z := LinearMap.ker (relBd U O 1 (1 - 1))
    have hB : (LinearMap.range (relBd U O (1 + 1) 1)).comap Z.subtype = ⊥ := by
      rw [LinearMap.range_eq_bot.mpr hb, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
    exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ hB).symm

theorem downBlock (Q : CoxFactor) (L : Finset Q.B) (b : Q.G)
    {s t : Finset (AtomOf (CPFVtx Q.B))} (h : InBlock Q L b s) (ht : t ⊆ s) :
    InBlock Q L b t := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨g, hg, fun A hA => hs A (ht hA)⟩

theorem downOld (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
    (tb : Q.G → ℕ) (b : Q.G) {s t : Finset (AtomOf (CPFVtx Q.B))}
    (h : s ∈ Oblk Q F u 1 L tb b) (ht : t ⊆ s) : t ∈ Oblk Q F u 1 L tb b := by
  classical
  simp only [Oblk, Kbefore, Ublk, Finset.mem_filter] at h ⊢
  obtain ⟨⟨hs, hb⟩, _, b', hlt, hb'⟩ := h
  have hc := F16.orbitC_isComplex _ (pieceT Q (some F) u 1) (F16.cpf_isComplex Q.cs Q.chi)
  have htK := hc.2 s hs t ht
  exact ⟨⟨htK, downBlock Q L b hb ht⟩, htK, b', hlt, downBlock Q L b' hb' ht⟩

end U08RAux

namespace U09RAux

theorem piece_isComplex (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem empty_inBlock (Q : CoxFactor) (L : Finset Q.B) (b : Q.G) :
    InBlock Q L b ∅ :=
  ⟨1, Subgroup.one_mem _, by simp [InSheet]⟩

theorem empty_mem_old (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G) (htb : IsBlockOrder Q L tb)
    (hmin : IsBlockMin Q L b z) (hz : z ≠ 1) :
    ∅ ∈ Oblk Q F u δ L tb b := by
  classical
  let b₁ := (cw Q)⁻¹
  have hfirst : kap Q L b₁ = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    exact ⟨1, Subgroup.one_mem _, by simp [b₁]⟩
  have hpos : 0 < kap Q L b := by
    rw [← hmin.2]
    apply Nat.pos_of_ne_zero
    exact fun hlen => hz (Q.cs.length_eq_zero_iff.mp hlen)
  have hbefore : tb b₁ < tb b := htb.2 b₁ b (hfirst ▸ hpos)
  have hK := (piece_isComplex Q F u δ).1
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_filter.mpr ⟨hK, empty_inBlock Q L b⟩,
    Finset.mem_filter.mpr ⟨hK, b₁, hbefore, empty_inBlock Q L b₁⟩⟩

end U09RAux

theorem unitProof_CoreNonOrthD1 : CoreNonOrthD1 := by
  classical
  intro Q F u L hNF hMix hd tb htb b z hmin hcore hz horth hnew paths
  have down : ∀ s ∈ Oblk Q F u 1 L tb b, ∀ t, t ⊆ s → t ∈ Oblk Q F u 1 L tb b :=
    fun _ hs _ ht => U08RAux.downOld Q F u L tb b hs ht
  unfold CoreAt
  rw [hd]
  apply U08RAux.graph_step _ _ (U09RAux.empty_mem_old Q F u 1 L tb b z htb hmin hz) down _ paths
  intro s hs
  have hm := (Finset.mem_filter.mp hs).1
  have hle := Finset.le_sup (f := Finset.card) hm
  unfold dim at hd
  omega

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U10RAux

theorem piece_isComplex (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem empty_inBlock (Q : CoxFactor) (L : Finset Q.B) (b : Q.G) :
    InBlock Q L b ∅ :=
  ⟨1, Subgroup.one_mem _, by simp [InSheet]⟩

theorem empty_mem_old (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B)
    (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G) (htb : IsBlockOrder Q L tb)
    (hmin : IsBlockMin Q L b z) (hz : z ≠ 1) :
    ∅ ∈ Oblk Q F u δ L tb b := by
  classical
  let b₁ := (cw Q)⁻¹
  have hfirst : kap Q L b₁ = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    exact ⟨1, Subgroup.one_mem _, by simp [b₁]⟩
  have hpos : 0 < kap Q L b := by
    rw [← hmin.2]
    apply Nat.pos_of_ne_zero
    exact fun hlen => hz (Q.cs.length_eq_zero_iff.mp hlen)
  have hbefore : tb b₁ < tb b := htb.2 b₁ b (hfirst ▸ hpos)
  have hK := (piece_isComplex Q F u δ).1
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_filter.mpr ⟨hK, empty_inBlock Q L b⟩,
    Finset.mem_filter.mpr ⟨hK, b₁, hbefore, empty_inBlock Q L b₁⟩⟩

variable {V : Type*} [LinearOrder V]

/-- A pair `(U, O)` with the empty face old and every face of `U` of card at most `d + 1 ≤ 1` has a free step
concentrated in degree `d`. -/
theorem step_le0 (U O : Finset (Finset V)) (hOld : ∅ ∈ O) (d : ℤ) (hd : d ≤ 0)
    (size : ∀ s ∈ U, (s.card : ℤ) ≤ d + 1) : StepGood U O d := by
  classical
  have hE : ∀ n : ℤ, n ≠ d → IsEmpty (faces (U \ O) n) := by
    intro n hn
    constructor
    intro t
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp t.property
    obtain ⟨hu, ho⟩ := Finset.mem_sdiff.mp ht
    have hs := size _ hu
    have hne : t.val.card ≠ 0 := by
      intro h
      exact ho ((Finset.card_eq_zero.mp h) ▸ hOld)
    omega
  constructor
  · intro n hn
    let _ := hE n hn
    infer_instance
  · let _ := hE (d + 1) (by omega)
    have hb : relBd U O (d + 1) d = 0 := by
      apply LinearMap.ext
      intro c
      calc
        relBd U O (d + 1) d c = relBd U O (d + 1) d 0 :=
          congrArg _ (Subsingleton.elim c 0)
        _ = 0 := map_zero _
    let Z := LinearMap.ker (relBd U O d (d - 1))
    have hB : (LinearMap.range (relBd U O (d + 1) d)).comap Z.subtype = ⊥ := by
      rw [LinearMap.range_eq_bot.mpr hb, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
    exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ hB).symm

end U10RAux

theorem unitProof_CoreNonOrthOther_rel : CoreNonOrthOther_rel := by
  classical
  intro hGe2 Q F u L hNF hMix hd tb htb b z hmin hcore hsel
  have hz : z ≠ 1 := hsel.1
  by_cases h2 : 2 ≤ dim (piece Q (some F) u 1)
  · exact hGe2 Q F u L hNF hMix h2 tb htb b z hmin hcore hsel
  · unfold CoreAt
    apply U10RAux.step_le0 _ _ (U10RAux.empty_mem_old Q F u 1 L tb b z htb hmin hz)
    · omega
    · intro s hs
      have hm := (Finset.mem_filter.mp hs).1
      have hle := Finset.le_sup (f := Finset.card) hm
      unfold dim
      omega

end HXRF

namespace HXRF

open F1 F16 F18 HXT486

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U15Aux

theorem even_word {G : Type*} [Group G] (x y : G) (m : ℕ) :
    F9.altProd x y (2 * m) = (x * y) ^ m := by
  induction m with
  | zero => simp [F9.altProd]
  | succ m ih =>
    rw [Nat.mul_succ, pow_succ']
    change x * (y * F9.altProd x y (2 * m)) = x * y * (x * y) ^ m
    rw [ih, mul_assoc]

def reflIndex : F16.Refl → ℤ
  | .S => 0
  | .SR => -1

/-- Conjugate a reflected word by the integral rotation prescribed by its parity. -/
theorem dihedral_conjugator {G : Type*} [Group G] (r a : G)
    (ha : SemiconjBy a r r⁻¹) (k : ℤ) (F : F16.Refl) :
    ∃ (F' : F16.Refl) (n : ℤ),
      r ^ n * (r ^ reflIndex F' * a) * (r ^ n)⁻¹ = r ^ k * (r ^ reflIndex F * a) := by
  let j := k + reflIndex F
  let n := (j + 1) / 2
  have hex : ∃ F' : F16.Refl, n + reflIndex F' + n = j := by
    by_cases hj : j % 2 = 0
    · refine ⟨.S, ?_⟩
      change (j + 1) / 2 + 0 + (j + 1) / 2 = j
      omega
    · refine ⟨.SR, ?_⟩
      change (j + 1) / 2 + (-1) + (j + 1) / 2 = j
      omega
  obtain ⟨F', hF'⟩ := hex
  refine ⟨F', n, ?_⟩
  have hs : a * (r ^ n)⁻¹ = r ^ n * a := by
    have h := ha.zpow_right (-n)
    change a * r ^ (-n) = r⁻¹ ^ (-n) * a at h
    simpa only [zpow_neg, inv_zpow, inv_inv] using h
  calc
    r ^ n * (r ^ reflIndex F' * a) * (r ^ n)⁻¹ =
        (r ^ n * r ^ reflIndex F') * (a * (r ^ n)⁻¹) := by simp only [mul_assoc]
    _ = r ^ (n + reflIndex F' + n) * a := by rw [hs]; simp only [zpow_add, mul_assoc]
    _ = r ^ k * (r ^ reflIndex F * a) := by rw [hF']; simp only [j, zpow_add, mul_assoc]

/-- The same conjugator works after multiplication by a point action commuting with rotation. -/
theorem dihedral_with_action {G : Type*} [Group G] (r a g : G)
    (ha : SemiconjBy a r r⁻¹) (hg : Commute r g) (k : ℤ) (F : F16.Refl) :
    ∃ (F' : F16.Refl) (n : ℤ),
      r ^ n * ((r ^ reflIndex F' * a) * g) =
        ((r ^ reflIndex F * a) * r ^ k * g) * r ^ n := by
  obtain ⟨F', n, hn⟩ := dihedral_conjugator r a ha (-k) F
  refine ⟨F', n, ?_⟩
  have he : r ^ n * (r ^ reflIndex F' * a) = r ^ (-k) * (r ^ reflIndex F * a) * r ^ n :=
    (mul_inv_eq_iff_eq_mul.mp hn)
  have hflip : r ^ reflIndex F * a * r ^ k = r ^ (-k) * (r ^ reflIndex F * a) := by
    have h := ha.zpow_right k
    change a * r ^ k = r⁻¹ ^ k * a at h
    rw [mul_assoc, h, inv_zpow, ← zpow_neg]
    rw [← mul_assoc, ← zpow_add, add_comm, zpow_add, mul_assoc]
  calc
    r ^ n * ((r ^ reflIndex F' * a) * g) = (r ^ n * (r ^ reflIndex F' * a)) * g :=
      (mul_assoc _ _ _).symm
    _ = ((r ^ reflIndex F * a) * r ^ k * g) * r ^ n := by
      rw [he, hflip]
      simp only [mul_assoc, (hg.zpow_left n).eq]

/-- The concrete opposition lift used in the half-turn calculation. -/
noncomputable def halfLift {B : Type} (δ : Equiv.Perm B) (x : CPFVtx B) : CPFVtx B :=
  ⟨Finsupp.mapDomain δ x.root, -x.pt⟩

theorem halfLift_commutes_act (Q : CoxFactor) (δ : Equiv.Perm Q.B) (u : Q.G) :
    Function.Commute (halfLift δ) (act Q.cs u) := by
  rintro ⟨a, y⟩
  simp [halfLift, act]

theorem longest_action_of_simples (Q : CoxFactor) (δ : Equiv.Perm Q.B) (w : Q.G)
    (hh : ∀ i, grp Q w (simpleRoot i) = -simpleRoot (δ i)) :
    ∀ y, grp Q w y = -Finsupp.mapDomain δ y := by
  have hlinear : grp Q w = -(dlin Q δ) := by
    ext i j
    simpa [simpleRoot, dlin] using congrArg (fun v : Q.B →₀ ℝ => v j) (hh i)
  intro y
  exact LinearMap.congr_fun hlinear y

theorem absorb_twist (Q : CoxFactor) (δ : Equiv.Perm Q.B) (u w : Q.G)
    (hw : ∀ y, grp Q w y = -Finsupp.mapDomain δ y) :
    act Q.cs (u * w) ∘ halfLift δ = act Q.cs u ∘ dact δ := by
  funext x
  cases x with
  | mk a y =>
    change CPFVtx.mk _ (grp Q (u * w) (-y)) = CPFVtx.mk _ (grp Q u (Finsupp.mapDomain δ y))
    have hmul (t) : grp Q (u * w) t = grp Q u (grp Q w t) := by
      simp [grp, map_mul]
    rw [hmul, map_neg, hw, neg_neg] <;> rfl

theorem pieceT_opposition (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B) (u w : Q.G)
    (hw : ∀ y, grp Q w y = -Finsupp.mapDomain δ y) :
    pieceT Q (some F) u δ = Fx Q.chi F ∘ halfLift δ ∘ act Q.cs (u * w) := by
  funext x
  have hx := congrFun (absorb_twist Q δ u w hw) x
  change act Q.cs (u * w) (halfLift δ x) = act Q.cs u (dact δ x) at hx
  change Fx Q.chi F (act Q.cs u (dact δ x)) = Fx Q.chi F (halfLift δ (act Q.cs (u * w) x))
  rw [← hx, halfLift_commutes_act Q δ (u * w) x]

section Orbit

variable {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T T' : V → V}

theorem face_subset_verts (hY : IsComplex Y) {s : Finset V} (hs : s ∈ Y) :
    s ⊆ verts Y := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hs, hx⟩,
    hY.2 s hs {x} (Finset.singleton_subset_iff.mpr hx)⟩

theorem mem_atoms_image (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x))
    {s : Finset V} (hs : s ∈ atoms Y T) : s.image e ∈ atoms Y T' := by
  classical
  obtain ⟨hsY, hne, hinv, hmin⟩ := Finset.mem_filter.mp hs
  have image_eq (t : Finset V) (ht : t ∈ Y) :
      (t.image e).image T' = (t.image T).image e := by
    simp only [Finset.image_image]
    exact Finset.image_congr fun x hx => (hT x (face_subset_verts hY ht hx)).symm
  refine Finset.mem_filter.mpr ⟨(he s).2 hsY, hne.image e, (image_eq s hsY).trans ?_, ?_⟩
  · rw [hinv]
  · intro t htY hts htn htinv
    let v := t.image e.symm
    have hv : v.image e = t := by simp [v, Finset.image_image]
    have hvY : v ∈ Y := (he v).mp (by simpa only [hv] using htY)
    have hvs : v ⊆ s := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hts hy)
      simpa using hz
    have hvi : v.image T = v := by
      apply Finset.image_injective e.injective
      rw [← image_eq v hvY, hv, htinv]
    rw [← hv, hmin v hvY hvs (htn.image _) hvi]

noncomputable def onAtom (e : Equiv.Perm V) (a : AtomOf V) : AtomOf V :=
  ⟨a.val.image e⟩

theorem mem_orbit_image (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x))
    {s : Finset (AtomOf V)} (hs : s ∈ orbitC Y T) :
    s.image (onAtom e) ∈ orbitC Y T' := by
  classical
  obtain ⟨hsub, hunion⟩ := Finset.mem_filter.mp hs
  have hsub' := Finset.mem_powerset.mp hsub
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp (hsub' ha)
    exact Finset.mem_map.mpr ⟨_, mem_atoms_image hY e he hT ht, rfl⟩
  · have h : (s.image (onAtom e)).biUnion AtomOf.val = (s.biUnion AtomOf.val).image e := by
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxb
        exact Finset.mem_image.mpr ⟨y, Finset.mem_biUnion.mpr ⟨a, ha, hy⟩, rfl⟩
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.mp hy
        exact Finset.mem_biUnion.mpr ⟨onAtom e a, Finset.mem_image_of_mem _ ha,
          Finset.mem_image_of_mem _ hya⟩
    rw [h]
    exact (he _).2 hunion

theorem orbit_complex (hY : IsComplex Y) (f : V → V) : IsComplex (orbitC Y f) := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨by simp, by simpa using hY.1⟩, ?_⟩
  intro s hs t hts
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hts.trans (Finset.mem_powerset.mp hs₁)),
    hY.2 _ hs₂ _ (by
      intro x hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨a, hts ha, hax⟩)⟩

theorem perm_iso {X Z : Finset (Finset V)} (hX : IsComplex X) (hZ : IsComplex Z)
    (p : Equiv.Perm V) (h : ∀ s : Finset V, s ∈ X ↔ s.image p ∈ Z) : SimpIso X Z := by
  classical
  have hv (x : V) : x ∈ verts X ↔ p x ∈ verts Z := by
    have sing (A : Finset (Finset V)) (a : V) : a ∈ verts A ↔ {a} ∈ A := by
      refine ⟨fun m => (Finset.mem_filter.mp m).2, fun m => Finset.mem_filter.mpr ⟨?_, m⟩⟩
      exact Finset.mem_biUnion.mpr ⟨{a}, m, Finset.mem_singleton_self a⟩
    simpa only [sing, Finset.image_singleton] using h {x}
  let e : verts X ≃ verts Z :=
    { toFun := fun x => ⟨p x, (hv x).mp x.property⟩
      invFun := fun y => ⟨p.symm y, (hv _).mpr (by simpa using y.property)⟩
      left_inv := by intro x; apply Subtype.ext; exact p.symm_apply_apply _
      right_inv := by intro y; apply Subtype.ext; exact p.apply_symm_apply _ }
  refine ⟨e, fun _ hs => face_subset_verts hX hs, fun _ hs => face_subset_verts hZ hs, ?_⟩
  intro s
  rw [h]
  have heq :
      (s.map (Function.Embedding.subtype (· ∈ verts X))).image p =
        (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Z)) := by
    simp only [Finset.map_eq_image, Finset.image_image] <;> rfl
  rw [heq]

theorem orbit_conjugacy (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x)) :
    SimpIso (orbitC Y T) (orbitC Y T') := by
  classical
  have back (s : Finset V) : s.image e.symm ∈ Y ↔ s ∈ Y := by
    simpa [Finset.image_image] using (he (s.image e.symm)).symm
  have hback (x : V) (hx : x ∈ verts Y) : e.symm (T' x) = T (e.symm x) := by
    have hs : {x} ∈ Y := (Finset.mem_filter.mp hx).2
    have hs' : {e.symm x} ∈ Y := by simpa using (back _).2 hs
    have hv := face_subset_verts hY hs' (Finset.mem_singleton_self _)
    apply e.injective
    simpa using (hT _ hv).symm
  have inverse (q : Equiv.Perm V) (a : AtomOf V) : onAtom q.symm (onAtom q a) = a := by
    cases a
    simp [onAtom, Finset.image_image]
  let p : Equiv.Perm (AtomOf V) :=
    { toFun := onAtom e
      invFun := onAtom e.symm
      left_inv := inverse e
      right_inv := inverse e.symm }
  apply perm_iso (orbit_complex hY T) (orbit_complex hY T') p
  intro s
  refine ⟨mem_orbit_image hY e he hT, fun h => ?_⟩
  have hh := mem_orbit_image hY e.symm back hback h
  change (s.image p).image p.symm ∈ _ at hh
  simpa [Finset.image_image] using hh

end Orbit

theorem cpf_complex (Q : CoxFactor) : IsComplex (cpf Q.cs Q.chi) :=
  F16.cpf_isComplex Q.cs Q.chi

theorem iso_of_intertwiner (Q : CoxFactor) (F F' : F16.Refl) (δ : Equiv.Perm Q.B) (u w : Q.G)
    (hC : IsComplex (cpf Q.cs Q.chi))
    (h : ∃ e : Equiv.Perm (CPFVtx Q.B),
      (∀ s : Finset (CPFVtx Q.B), s.image e ∈ cpf Q.cs Q.chi ↔ s ∈ cpf Q.cs Q.chi) ∧
      ∀ x ∈ verts (cpf Q.cs Q.chi), e (pieceT Q (some F') (u * w) 1 x) =
        pieceT Q (some F) u δ (e x)) :
    SimpIso (piece Q (some F') (u * w) 1) (piece Q (some F) u δ) := by
  obtain ⟨e, he, hT⟩ := h
  exact orbit_conjugacy hC e he hT

/-- Assemble the half-rotation isomorphism from rotation and reflection on CPF vertices.
The point action is the action of (u w₀). -/
theorem iso_of_lifted_rotation (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B)
    (u w : Q.G) (r a g : Equiv.Perm (CPFVtx Q.B)) (k : ℤ)
    (hC : IsComplex (cpf Q.cs Q.chi))
    (ha : SemiconjBy a r r⁻¹) (hg : Commute r g)
    (hface : ∀ (n : ℤ) (s : Finset (CPFVtx Q.B)),
      s.image (r ^ n) ∈ cpf Q.cs Q.chi ↔ s ∈ cpf Q.cs Q.chi)
    (hsrc : ∀ (F' : F16.Refl) (x) (_ : x ∈ verts (cpf Q.cs Q.chi)),
      pieceT Q (some F') (u * w) 1 x = ((r ^ reflIndex F' * a) * g) x)
    (htgt : ∀ x ∈ verts (cpf Q.cs Q.chi),
      pieceT Q (some F) u δ x = ((r ^ reflIndex F * a) * r ^ k * g) x) :
    ∃ (F' : F16.Refl) (u' : Q.G),
      SimpIso (piece Q (some F') u' 1) (piece Q (some F) u δ) := by
  obtain ⟨F', n, hn⟩ := dihedral_with_action r a g ha hg k F
  refine ⟨F', u * w, iso_of_intertwiner Q F F' δ u w hC ⟨r ^ n, hface n, ?_⟩⟩
  intro x hx
  have hx' : (r ^ n) x ∈ verts (cpf Q.cs Q.chi) := by
    have hsing := (hface n {x}).mpr (Finset.mem_filter.mp hx).2
    rw [Finset.image_singleton] at hsing
    exact face_subset_verts hC hsing (Finset.mem_singleton_self _)
  rw [hsrc F' x hx, htgt _ hx']
  exact congrFun (congrArg Equiv.toFun hn) x

abbrev V (Q : CoxFactor) := CPFVtx Q.B

theorem act_one_v (Q : CoxFactor) (x : V Q) : act Q.cs 1 x = x := by
  cases x
  simp [act]

theorem act_mul_v (Q : CoxFactor) (g h : Q.G) (x : V Q) :
    act Q.cs (g*h) x = act Q.cs g (act Q.cs h x) := by
  simp [act, map_mul]

noncomputable def actPerm (Q : CoxFactor) (g : Q.G) : Equiv.Perm (V Q) where
  toFun := act Q.cs g
  invFun := act Q.cs g⁻¹
  left_inv x := by rw [← act_mul_v, inv_mul_cancel, act_one_v]
  right_inv x := by rw [← act_mul_v, mul_inv_cancel, act_one_v]

open Classical in
noncomputable def refMap (Q : CoxFactor) (F : F16.Refl) (x : V Q) : V Q :=
  if x ∈ verts (cpf Q.cs Q.chi) then Fx Q.chi F x else x

theorem ref_on (Q : CoxFactor) (F : F16.Refl) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    refMap Q F x = Fx Q.chi F x := by simp [refMap, hx]

theorem ref_involution (Q : CoxFactor) (F : F16.Refl) : Function.Involutive (refMap Q F) := by
  intro x
  by_cases hx : x ∈ verts (cpf Q.cs Q.chi)
  · have hy := (F44.jvtgt Q F).1.1.mapsTo hx
    rw [ref_on Q F hx, ref_on Q F hy]
    exact (F44.jvtgt Q F).2.2 _ hx
  · simp [refMap, hx]

noncomputable def refPerm (Q : CoxFactor) (F : F16.Refl) : Equiv.Perm (V Q) where
  toFun := refMap Q F
  invFun := refMap Q F
  left_inv := ref_involution Q F
  right_inv := ref_involution Q F

noncomputable def rotation (Q : CoxFactor) := refPerm Q .S * refPerm Q .SR

theorem ref_commutes (Q : CoxFactor) (F : F16.Refl) (g : Q.G) :
    Commute (refPerm Q F) (actPerm Q g) := by
  ext x
  change refMap Q F (act Q.cs g x) = act Q.cs g (refMap Q F x)
  by_cases hx : x ∈ verts (cpf Q.cs Q.chi)
  · rw [ref_on Q F hx, ref_on Q F (F44.Vert.act_mem_verts Q.cs Q.chi g hx)]
    exact (F44.jvtgt Q F).2.1 g x hx
  · have hy : act Q.cs g x ∉ verts (cpf Q.cs Q.chi) := by
      intro hy
      apply hx
      have h := F44.Vert.act_mem_verts Q.cs Q.chi g⁻¹ hy
      rwa [← act_mul_v, inv_mul_cancel, act_one_v] at h
    simp [refMap, hx, hy]

theorem rot_on (Q : CoxFactor) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    rotation Q x = Rx Q.chi x := by
  have hroot := (F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx
  have hy : Rx Q.chi x ∈ verts (cpf Q.cs Q.chi) := by
    apply (F44.Vert.mem_verts_cpf Q.cs Q.chi _).mpr
    exact ⟨(F44.Bridge.rphi_bijOn Q.cs Q.chi).mapsTo hroot.1, _, rfl⟩
  change refMap Q .S (refMap Q .SR x) = _
  rw [ref_on Q .SR hx, ref_on Q .S ((F44.jvtgt Q .SR).1.1.mapsTo hx)]
  exact (F44.jvtgt Q .S).2.2 _ hy

theorem rot_mem (Q : CoxFactor) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    rotation Q x ∈ verts (cpf Q.cs Q.chi) := by
  change refMap Q .S (refMap Q .SR x) ∈ _
  rw [ref_on Q .SR hx, ref_on Q .S ((F44.jvtgt Q .SR).1.1.mapsTo hx)]
  exact (F44.jvtgt Q .S).1.1.mapsTo ((F44.jvtgt Q .SR).1.1.mapsTo hx)

def facePerms {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) : Subgroup (Equiv.Perm V) where
  carrier := {p | ∀ s : Finset V, s.image p ∈ Y ↔ s ∈ Y}
  one_mem' := by simp
  mul_mem' := by
    intro p q hp hq s
    have he : s.image (p*q) = (s.image q).image p := by rw [Finset.image_image]; rfl
    rw [he, hp, hq]
  inv_mem' := by
    intro p hp s
    simpa [Finset.image_image] using (hp (s.image (p⁻¹ : Equiv.Perm V))).symm

theorem ref_perm_faces (Q : CoxFactor) (F : F16.Refl) :
    refPerm Q F ∈ facePerms (cpf Q.cs Q.chi) := by
  classical
  have hf : ∀ s ∈ cpf Q.cs Q.chi, s.image (refPerm Q F) ∈ cpf Q.cs Q.chi := by
    intro s hs
    have hsub := F16.cpf_face_subset_verts Q.cs Q.chi s hs
    have h := ((F44.jvtgt Q F).1.2 s hsub).mp hs
    have he : s.image (refPerm Q F) = s.image (Fx Q.chi F) :=
      Finset.image_congr (fun x hx => ref_on Q F (hsub hx))
    rwa [he]
  intro s
  refine ⟨fun hs => ?_, hf s⟩
  have h := hf _ hs
  have he : (s.image (refPerm Q F)).image (refPerm Q F) = s := by
    rw [Finset.image_image]
    have hp : (fun x => refPerm Q F (refPerm Q F x)) = id := funext (ref_involution Q F)
    simpa only [Function.comp_def, hp, Finset.image_id]
  rwa [he] at h

theorem rotation_faces (Q : CoxFactor) (n : ℤ) (s : Finset (V Q)) :
    s.image ((rotation Q) ^ n) ∈ cpf Q.cs Q.chi ↔ s ∈ cpf Q.cs Q.chi :=
  ((facePerms (cpf Q.cs Q.chi)).zpow_mem
    ((facePerms (cpf Q.cs Q.chi)).mul_mem (ref_perm_faces Q .S) (ref_perm_faces Q .SR)) n :
      (rotation Q)^n ∈ facePerms (cpf Q.cs Q.chi)) s

theorem rot_refl_rel (Q : CoxFactor) :
    SemiconjBy (refPerm Q .S) (rotation Q) (rotation Q)⁻¹ := by
  have hA : (refPerm Q .S) * (refPerm Q .S) = 1 := Equiv.ext (ref_involution Q .S)
  have hB : (refPerm Q .SR)⁻¹ = refPerm Q .SR := rfl
  change refPerm Q .S * (refPerm Q .S * refPerm Q .SR) =
    (refPerm Q .S * refPerm Q .SR)⁻¹ * refPerm Q .S
  rw [← mul_assoc, hA, one_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, hB]

theorem refl_word (Q : CoxFactor) (F : F16.Refl) :
    (rotation Q) ^ reflIndex F * refPerm Q .S = refPerm Q F := by
  cases F with
  | S => simp [reflIndex]
  | SR =>
    change (rotation Q)^(-1 : ℤ) * refPerm Q .S = refPerm Q .SR
    simp [rotation, mul_assoc]
    rfl

theorem dact_one_v (Q : CoxFactor) (x : V Q) : dact (1 : Equiv.Perm Q.B) x = x := by
  cases x
  simp [dact]

theorem opposition_linear (Q : CoxFactor) (δ : Equiv.Perm Q.B) (ho : IsHalfRot Q δ) (x : Q.B →₀ ℝ) :
    grp Q (longest Q.cs Set.univ) x = -Finsupp.mapDomain δ x := by
  apply longest_action_of_simples
  intro i
  rw [ho.2 i]
  exact F9.longest_simpleRoot Q.cs i

theorem even_order (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hd : IsColDiag Q δ) (ho : IsHalfRot Q δ) :
    Even Q.chi.order := by
  apply (F9.lemmaCC Q.cs Q.irr (⟨Q.chi.colour, Q.chi.comm⟩ : F9.Bicolouring Q.cs)).1.mpr
  intro i
  change Q.chi.colour (opp Q.cs Set.univ i) = Q.chi.colour i
  rw [← ho.2 i]
  exact hd.2 i

theorem longest_power (Q : CoxFactor) {m : ℕ} (hm : Q.chi.order = 2*m) :
    longest Q.cs Set.univ = (Q.chi.prod true * Q.chi.prod false)^m := by
  have h₁ := (F9.lemmaAW_word Q.cs Q.irr ⟨Q.chi.colour, Q.chi.comm⟩).1
  change F9.altProd (Q.chi.prod true) (Q.chi.prod false) Q.chi.order = longest Q.cs Set.univ at h₁
  rw [hm, even_word] at h₁
  exact h₁.symm

def exceptional (Q : CoxFactor) (a : Q.B →₀ ℝ) : Prop :=
  (∃ i, Q.chi.colour i = false ∧ a = simpleRoot i) ∨ ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i

theorem exc_iff (Q : CoxFactor) (x : Q.B →₀ ℝ) :
    exceptional Q x ↔ x ∈ lev Q.chi Q.chi.order ∨ x ∈ lev Q.chi (Q.chi.order+1) := by
  obtain ⟨h₀,h₁⟩ := F44.top_levels Q.cs Q.chi (F44.levels_L1 Q)
  rw [h₀,h₁]
  rfl

theorem no_exc (Q : CoxFactor) {i : ℕ} {a : Q.B →₀ ℝ} (hi : i < Q.chi.order) (ha : a ∈ lev Q.chi i) :
    ¬ exceptional Q a := by
  intro h
  have hL := F44.levels_L1 Q
  have hv := hL.1 i (by omega) ha
  have hu := hL.2.1 a hv
  rcases (exc_iff Q a).mp h with ht | ht
  · have := hu.unique (show i ≤ Q.chi.order+1 ∧ _ from ⟨by omega, ha⟩)
        (show Q.chi.order ≤ Q.chi.order+1 ∧ _ from ⟨by omega, ht⟩)
    omega
  · have := hu.unique (show i ≤ Q.chi.order+1 ∧ _ from ⟨by omega, ha⟩)
        (show Q.chi.order+1 ≤ Q.chi.order+1 ∧ _ from ⟨le_rfl, ht⟩)
    omega

theorem root_step_level (Q : CoxFactor) {i : ℕ} {x : V Q}
    (hx : x ∈ verts (cpf Q.cs Q.chi)) (ha : x.root ∈ lev Q.chi i) :
    (rotation Q x).root ∈ lev Q.chi (i+2) := by
  rw [rot_on Q hx]
  change Rphi Q.chi x.root ∈ _
  rw [← F44.OptApi.l1_image_lev Q.cs Q.chi i]
  exact ⟨_,ha,rfl⟩

theorem regular_step (Q : CoxFactor) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi))
    (h : ¬ exceptional Q x.root) : rotation Q x =
      ⟨grp Q (Q.chi.prod true * Q.chi.prod false) x.root, x.pt⟩ := by
  classical
  unfold exceptional at h
  rw [rot_on Q hx, (F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hx).1,
    F44.Vert.rphi_other Q.chi (fun y => h (Or.inl y)) (fun y => h (Or.inr y)),
    if_neg h] <;> rfl

theorem exception_step (Q : CoxFactor) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi))
    (h : exceptional Q x.root) : rotation Q x = ⟨-x.root,-x.pt⟩ := by
  classical
  unfold exceptional at h
  rw [rot_on Q hx, (F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hx).1, if_pos h]
  rcases h with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
  · rw [he, F44.Vert.rphi_white Q.chi hi]
  · rw [he, F44.Vert.rphi_black Q.chi hi, neg_neg]

theorem regular_run (Q : CoxFactor) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi))
    {i : ℕ} (ha : x.root ∈ lev Q.chi i) (n : ℕ) (hn : i+2*n ≤ Q.chi.order+1) :
    let y := ((rotation Q)^n) x
    y ∈ verts (cpf Q.cs Q.chi) ∧ y.root ∈ lev Q.chi (i+2*n) ∧
      y.root = grp Q ((Q.chi.prod true * Q.chi.prod false)^n) x.root ∧ y.pt = x.pt := by
  induction n with
  | zero => simpa [grp] using And.intro hx ha
  | succ n ih =>
    obtain ⟨hv, hl, hr, hp⟩ := ih (by omega)
    let y := ((rotation Q)^n) x
    have hreg := regular_step Q hv (no_exc Q (by omega : i+2*n < Q.chi.order) hl)
    have hlev := root_step_level Q hv hl
    have heq : ((rotation Q)^(n+1)) x = rotation Q y := by rw [pow_succ']; rfl
    dsimp only
    rw [heq]
    refine ⟨rot_mem Q hv, ?_, ?_, ?_⟩
    · convert hlev using 1 <;> omega
    · change (rotation Q (((rotation Q)^n) x)).root = _
      rw [hreg]
      change grp Q _ (((rotation Q)^n) x).root = _
      rw [hr, pow_succ']
      simp only [grp, map_mul] <;> rfl
    · exact (congrArg CPFVtx.pt hreg).trans hp

theorem half_rotation (Q : CoxFactor) (δ : Equiv.Perm Q.B) (ho : IsHalfRot Q δ)
    {m : ℕ} (hm : Q.chi.order = 2*m) {x : V Q} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    ((rotation Q)^(m+1)) x = halfLift δ x := by
  obtain ⟨i, ⟨hi, hl⟩, _⟩ := (F44.levels_L1 Q).2.1 x.root
    ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx).1
  let j := m - i/2
  have htop : i+2*j = Q.chi.order + i%2 := by dsimp [j]; omega
  obtain ⟨hv, hlevel, hroot, hpt⟩ := regular_run Q hx hl j (by omega)
  let y := ((rotation Q)^j) x
  have he : exceptional Q y.root := by
    apply (exc_iff Q _).mpr
    rcases Nat.mod_two_eq_zero_or_one i with hp | hp
    · left; simpa only [htop, hp, Nat.add_zero] using hlevel
    · right; simpa only [htop, hp] using hlevel
  have hy := exception_step Q hv he
  let z := rotation Q y
  have hzlev : z.root ∈ lev Q.chi (i%2) := by
    have hL := (F44.levels_L1 Q).2.2 (i+2*j) (by omega)
    have hn : (i+2*j+2)%(Q.chi.order+2) = i%2 := by
      rw [htop]
      have hh : Q.chi.order+(i%2)+2 = i%2+(Q.chi.order+2) := by omega
      rw [hh, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [← hn, ← hL]
    refine ⟨y.root,hlevel,?_⟩
    change Rphi Q.chi y.root = (rotation Q y).root
    rw [rot_on Q hv]
    rfl
  obtain ⟨_,_,hroot',hpt'⟩ := regular_run Q (rot_mem Q hv) hzlev (i/2) (by omega)
  have hn : m+1 = i/2+(1+j) := by dsimp [j]; omega
  have heq : ((rotation Q)^(m+1)) x = ((rotation Q)^(i/2)) z := by
    rw [hn, pow_add, pow_add, pow_one]; rfl
  rw [heq]
  have hyroot : z.root = -y.root := congrArg CPFVtx.root hy
  have hypt : z.pt = -y.pt := congrArg CPFVtx.pt hy
  have hc (a b : Q.G) (v) : grp Q a (grp Q b v) = grp Q (a*b) v := by
    simp only [grp, map_mul] <;> rfl
  have hdeg : i / 2 + j = m := by dsimp [j]; omega
  have h₁ : (((rotation Q)^(i/2)) z).root = (halfLift δ x).root := by
    change _ = Finsupp.mapDomain δ x.root
    rw [hroot',hyroot,map_neg]
    change -(grp Q _ (((rotation Q)^j) x).root) = _
    rw [hroot,hc,← pow_add,hdeg,← longest_power Q hm,opposition_linear Q δ ho,neg_neg]
  have h₂ : (((rotation Q)^(i/2)) z).pt = (halfLift δ x).pt := by
    exact hpt'.trans (hypt.trans (congrArg Neg.neg hpt))
  cases hP : ((rotation Q)^(i/2)) z with
  | mk a b =>
    rw [hP] at h₁ h₂
    exact congrArg₂ CPFVtx.mk h₁ h₂

end U15Aux

theorem unitProof_HalfRot_Iso : HalfRot_Iso := by
  classical
  intro Q F u δ hcol _ hrot
  obtain ⟨m, hm⟩ := U15Aux.even_order Q δ hcol hrot
  have hm' : Q.chi.order = 2*m := by omega
  let w := F16.longest Q.cs Set.univ
  let g := U15Aux.actPerm Q (u*w)
  refine U15Aux.iso_of_lifted_rotation Q F δ u w (U15Aux.rotation Q) (U15Aux.refPerm Q .S)
    g ((m+1 : ℕ) : ℤ) (F16.cpf_isComplex Q.cs Q.chi) (U15Aux.rot_refl_rel Q) ?_
      (U15Aux.rotation_faces Q) ?_ ?_
  · exact (U15Aux.ref_commutes Q .S (u*w)).mul_left (U15Aux.ref_commutes Q .SR (u*w))
  · intro F' x hx
    rw [U15Aux.refl_word]
    change Fx Q.chi F' (act Q.cs (u*w) (dact (1 : Equiv.Perm Q.B) x)) =
      U15Aux.refMap Q F' (act Q.cs (u*w) x)
    rw [U15Aux.dact_one_v, U15Aux.ref_on Q F' (F44.Vert.act_mem_verts Q.cs Q.chi _ hx)]
  · intro x hx
    rw [U15Aux.pieceT_opposition Q F δ u w (U15Aux.opposition_linear Q δ hrot),
      U15Aux.refl_word, zpow_natCast]
    let y := act Q.cs (u*w) x
    have hy := F44.Vert.act_mem_verts Q.cs Q.chi (u*w) hx
    change Fx Q.chi F (U15Aux.halfLift δ y) = U15Aux.refMap Q F (((U15Aux.rotation Q)^(m+1)) y)
    have hhalf := U15Aux.half_rotation Q δ hrot hm' hy
    have hyv : ((U15Aux.rotation Q)^(m+1)) y ∈ verts (cpf Q.cs Q.chi) := by
      have hsing := (Finset.mem_filter.mp hy).2
      have hs := (U15Aux.rotation_faces Q ((m+1 : ℕ) : ℤ) {y}).mpr hsing
      rw [zpow_natCast, Finset.image_singleton] at hs
      exact F16.cpf_face_subset_verts Q.cs Q.chi _ hs (Finset.mem_singleton_self _)
    rw [U15Aux.ref_on Q F hyv, hhalf]

end HXRF

