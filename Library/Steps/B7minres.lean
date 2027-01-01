/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.B7minres.Part1
public import Library.Base001.Basic
public import Library.Base001.Bridge
public import Library.Base001.Chain
public import Library.Base049.BaseApi
public import Library.Base060.Sconn
public import Library.Base008.BR
public import Library.Steps.C153
public import Library.Steps.G1d
public import Library.Steps.Latfu
public import Library.Steps.Lflat
public import Library.Steps.Ltj
public import Library.Steps.O1b
public import Library.Steps.P1c
public import Library.Steps.P1t73np
public import Library.Steps.P6deg
public import Library.Steps.P6ju
public import Library.Steps.P6rdg
public import Library.StepsL3s.Endt
public import Library.StepsTwo.Fc2
public import Library.StepsTwo.R2a1
public import Mathlib
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Library.Steps.C235
public import Library.Steps.P6herdfull

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true
section

noncomputable section
open Finset B7Tate B7Cone
open scoped Classical
namespace B7Carrier
variable {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
  {g : Equiv.Perm V} {T : Finset (Finset W)}
  {m : Finset W → Finset V} {x : A V} {s : Finset W}

structure Orbits (g : Equiv.Perm V) (T : Finset (Finset W)) (m : Finset W → Finset V) : Prop where
  inv : ∀ v, g (g v) = v
  down : ∀ s ∈ T, ∀ t, t ⊆ s → t ∈ T
  stable : ∀ s ∈ T, (m s).map g.toEmbedding = m s
  mono : ∀ {s t}, s ∈ T → t ∈ T → (m s ⊆ m t ↔ s ⊆ t)
  empty : m ∅ = ∅
  step : ∀ s ∈ T, ∀ v ∈ s, ∃ a, a ∉ m (s.erase v) ∧ g a ∉ m (s.erase v) ∧
    m s = insert a (insert (g a) (m (s.erase v)))

def start (V : Type) [DecidableEq V] : A V := fun t ↦ if t = ∅ then 1 else 0

theorem empty (g : Equiv.Perm V) : total g (start V) = 0 := by
  funext t
  rw [entry]
  simp [start,double]

def pick (g : Equiv.Perm V) (S : Finset V) (x : A V) : A V :=
  if h : ∃ y, Carried S y ∧ total g y = x then h.choose else 0

def lift (g : Equiv.Perm V) (m : Finset W → Finset V) (s : Finset W) : A V :=
  if s = ∅ then start V else pick g (m s)
    (∑ i ∈ s.attach, lift g m (s.erase i.val))
termination_by s.card
decreasing_by exact card_erase_lt_of_mem i.property

theorem recursion (hn : s.Nonempty) : lift g m s =
    pick g (m s) (∑ i ∈ s, lift g m (s.erase i)) := by
  rw [lift,ite_eq_right hn.ne_empty]
  congr 1
  exact sum_attach s (fun i ↦ lift g m (s.erase i))

variable (o : Orbits g T m)
include o in
theorem lifted (hs : s ∈ T) :
    Carried (m s) (lift g m s) ∧ total g (lift g m s) = ∑ i ∈ s, lift g m (s.erase i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rw [lift,ite_eq_left rfl,o.empty,sum_empty,empty]
      refine ⟨?_,rfl⟩
      intro t ht
      exact if_neg (show t ≠ ∅ from fun h ↦ ht (le_of_eq h))
    have hl (v) (hv : v ∈ s) := ih (s.erase v) (erase_ssubset hv)
      (o.down s hs _ (erase_subset _ _))
    have hx : Carried (m s) (∑ v ∈ s, lift g m (s.erase v)) := by
      intro t ht
      rw [Finset.sum_apply]
      apply sum_eq_zero
      intro v hv
      exact (hl v hv).1 _ (fun h ↦ ht (h.trans ((o.mono
        (o.down s hs _ (erase_subset v s)) hs).mpr (erase_subset v s))))
    have hz : total g (∑ v ∈ s, lift g m (s.erase v)) = 0 := by
      rw [map_sum]
      exact (sum_congr rfl (fun v hv ↦ (hl v hv).2)).trans (twice_remove s (lift g m))
    obtain ⟨v,hv⟩ := hn
    obtain ⟨a,_,_,he⟩ := o.step s hs v hv
    have e := fill g o.inv (o.stable s hs) (show (m s).Nonempty by rw [he]; simp) hx hz
    rw [recursion (show s.Nonempty from ⟨v,hv⟩),pick,dite_eq_left e]
    exact e.choose_spec

include o in
theorem incident (hs : s ∈ T) {v : W} (hv : v ∈ s) {t : Finset V}
    (ht : m (s.erase v) ⊆ t) :
    total g (lift g m s) t = lift g m (s.erase v) t := by
  rw [(lifted o hs).2,Finset.sum_apply,sum_eq_single_of_mem v hv]
  intro w _ hw
  apply (lifted o (o.down s hs _ (erase_subset w s))).1
  intro h
  have hsub := (o.mono (o.down s hs _ (erase_subset v s))
    (o.down s hs _ (erase_subset w s))).mp (ht.trans h)
  exact notMem_erase w s (hsub (mem_erase.mpr ⟨hw,‹w ∈ s›⟩))

theorem one_entry {S : Finset V} {a : V} (ha : a ∉ S)
    (hx : Carried (insert a S) x) :
    total g x S = x S + x (S.map g.toEmbedding) + x (insert a S) := by
  rw [entry,sum_eq_single_of_mem a (mem_univ a),ite_eq_right ha]
  intro v _ hv
  by_cases h : v ∈ S
  · exact ite_eq_left h
  rw [ite_eq_right h]
  exact hx _ fun he ↦ h ((mem_insert.mp (he (mem_insert_self v S))).resolve_left hv)

theorem two_entry {S : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) (h : a ≠ b)
    (hx : Carried (insert a (insert b S)) x) :
    total g x S = x S + x (S.map g.toEmbedding) + (x (insert a S) + x (insert b S)) := by
  rw [entry,← add_sum_erase _ _ (mem_univ a),sum_eq_single_of_mem b
    (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩),ite_eq_right ha,ite_eq_right hb]
  intro v hv he
  by_cases hm : v ∈ S
  · exact ite_eq_left hm
  rw [ite_eq_right hm]
  exact hx _ fun H ↦ hm ((mem_insert.mp ((mem_insert.mp (H (mem_insert_self v S))).resolve_left
    (ne_of_mem_erase hv))).resolve_left he)

include o in
theorem leading (hs : s ∈ T) : lift g m s (m s) = 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rw [lift,ite_eq_left rfl,o.empty]
      simp [start]
    obtain ⟨v,hv⟩ := hn
    have ht := o.down s hs _ (erase_subset v s)
    let t := m (s.erase v)
    obtain ⟨a,ha,hb,he⟩ := o.step s hs v hv
    have e : total g (lift g m s) t = 1 :=
      (incident o hs hv Subset.rfl).trans (ih _ (erase_ssubset hv) ht)
    have hx := (lifted o hs).1
    have hst : t.map g.toEmbedding = t := o.stable _ ht
    rw [he] at hx ⊢
    by_cases h : a = g a
    · rw [← h,insert_idem] at hx ⊢
      rw [one_entry ha hx,hst,double,zero_add] at e
      exact e
    · rw [two_entry ha hb h hx,hst,double,zero_add] at e
      have hi : total g (lift g m s) (insert a t) = 0 :=
        (incident o hs hv (subset_insert a t)).trans
          ((lifted o ht).1 _ fun h' ↦ ha (h' (mem_insert_self a t)))
      have hba : g a ∉ insert a t := by simp [t,hb,Ne.symm h]
      rw [insert_comm a] at hx ⊢
      rw [one_entry hba hx,map_insert,hst,Equiv.toEmbedding_apply,e] at hi
      exact add_left_cancel (hi.trans (double (1:k)).symm)

set_option pp.fullNames true
end B7Carrier
end
end

section

noncomputable section
open Finset F1 B7Tate B7Rel B7End B7Cone B7Carrier
namespace B7OrbitCycle
variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W]
  {g : Equiv.Perm V} {T : Finset (Finset W)} {m : Finset W → Finset V}
  {a : Face T}

abbrev Ridge (T : Finset (Finset W)) (a : Face T) := I T a.val (dim T - 1)
def chain (g : Equiv.Perm V) (m : Finset W → Finset V) (a : Face T) (y : H T a) : A V :=
  ∑ i : Index T a, array a y i • lift g m i.val.val

variable (o : Orbits g T m)
include o in
theorem terms (i : Index T a) (t : Finset V) (ht : m a.val ⊆ t) :
    total g (lift g m i.val.val) t =
    ∑ j : Ridge T a, if j.val.val ⊆ i.val.val then lift g m j.val.val t else 0 := by
  let s := i.val.val
  have hs : s ∈ T := (mem_filter.mp i.val.property).1
  have hc := (mem_filter.mp i.val.property).2
  rw [(lifted o hs).2,Finset.sum_apply,← sum_filter]
  let E := s.filter (fun v ↦ a.val ⊆ s.erase v)
  have he (v) (h : v ∈ E) : s.erase v ∈ faces T (dim T - 1) := by
    have hd := card_erase_add_one (mem_filter.mp h).1
    change (s.card:ℤ) = dim T + 1 at hc
    exact mem_filter.mpr ⟨o.down _ hs _ (erase_subset _ _),by omega⟩
  have hsE : ∑ v ∈ s, lift g m (s.erase v) t = ∑ v ∈ E, lift g m (s.erase v) t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro v hv hn
    have h := o.down _ hs _ (erase_subset v s)
    exact (lifted o h).1 _ (fun e ↦ hn (mem_filter.mpr ⟨hv,(o.mono a.property h).mp (ht.trans e)⟩))
  rw [hsE]
  refine sum_bij (fun v hv ↦ (⟨⟨s.erase v,he v hv⟩,(mem_filter.mp hv).2⟩ : Ridge T a))
    (fun v _ ↦ mem_filter.mpr ⟨mem_univ _,erase_subset v s⟩) ?_ ?_ (fun _ _ ↦ rfl)
  · intro v hv w hw e
    have eq : s.erase v = s.erase w := congrArg (fun z : Ridge T a ↦ z.val.val) e
    by_contra hne
    have hmem := mem_erase.mpr (show v ≠ w ∧ v ∈ s from ⟨hne,(mem_filter.mp hv).1⟩)
    rw [← eq] at hmem
    exact notMem_erase v s hmem
  · intro j hj
    have hlt : j.val.val ⊆ s := (mem_filter.mp hj).2
    have hjc := (mem_filter.mp j.val.property).2
    have hcard : s.card = j.val.val.card + 1 := by unfold s; omega
    obtain ⟨v,hv,hv'⟩ := exists_eq_insert_iff.mpr ⟨hlt,hcard.symm⟩
    have hu : s.erase v = j.val.val := by simp [← hv',hv]
    refine ⟨v,mem_filter.mpr ⟨?_,by rw [hu]; exact j.property⟩,Subtype.ext (Subtype.ext hu)⟩
    rw [← hv']
    exact mem_insert_self _ _

include o in
theorem cycle (y : H T a) (t : Finset V) (ht : m a.val ⊆ t) :
    total g (chain g m a y) t = 0 := by
  rw [chain,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,terms o _ t ht,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have h : ∑ i : Index T a, (if j.val.val ⊆ i.val.val then array a y i else 0) = 0 :=
    (B7Rows.test _).mp ((B7Rows.equiv _ _ _ y).property) j
  suffices he : (∑ i : Index T a, array a y i * (if j.val.val ⊆ i.val.val then lift g m j.val.val t else 0)) =
      (∑ i : Index T a, (if j.val.val ⊆ i.val.val then array a y i else 0)) * lift g m j.val.val t by
    rw [he,h,zero_mul]
  rw [sum_mul]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul]

theorem equal_facet {i j : Index T a} (h : i.val.val ⊆ j.val.val) : i = j := by
  have hi := (mem_filter.mp i.val.property).2
  have hj := (mem_filter.mp j.val.property).2
  exact Subtype.ext (Subtype.ext (eq_of_subset_of_card_le h (by omega)))

include o in
theorem over_facet (y : H T a) (i : Index T a) (t : Finset V) (ht : m i.val.val ⊆ t) :
    chain g m a y t = array a y i * lift g m i.val.val t := by
  rw [chain,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rfl
  intro j _ hj
  have hi' := (mem_filter.mp i.val.property).1
  have hj' := (mem_filter.mp j.val.property).1
  have he : ¬ t ⊆ m j.val.val := fun e ↦ hj (equal_facet ((o.mono hi' hj').mp (ht.trans e))).symm
  simp [(lifted o hj').1 t he]

include o in
theorem at_facet (y : H T a) (i : Index T a) :
    chain g m a y (m i.val.val) = array a y i := by
  rw [over_facet o y i _ Subset.rfl,leading o (mem_filter.mp i.val.property).1,mul_one]

include o in
theorem support {X : Finset (Finset V)} (hX : IsComplex X) (hm : ∀ s ∈ T, m s ∈ X)
    (y : H T a) {t : Finset V} (ht : t ∉ X) : chain g m a y t = 0 := by
  rw [chain,Finset.sum_apply]
  apply sum_eq_zero
  intro i _
  have hi := (mem_filter.mp i.val.property).1
  have he : ¬ t ⊆ m i.val.val := fun e ↦ ht (hX.2 _ (hm _ hi) t e)
  simp [(lifted o hi).1 t he]

set_option pp.fullNames true
end B7OrbitCycle
end
end

section

noncomputable section
open Finset F1 B7Rel B7Tate
namespace B7End
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M)

theorem lifting (h : ∀ (a : Face T) (y : H T a), ∃ x : M a, ∀ i : Index T a,
    D.move (b := facet i) i.property x = 0 ↔ array a y i = 0) : Tests D := by
  let L (a : Face T) (y : H T a) := (h a y).choose
  have r (a : Face T) (y : H T a) (i : Index T a) : readings D a (L a y) i = array a y i :=
    bit ((zero_iff D _ _).trans ((h a y).choose_spec i))
  have bi (a : Face T) : Function.Bijective (L a) := by
    have hi : Function.Injective (L a) := by
      intro y z e
      apply ext
      intro i
      rw [← r,← r,e]
    let e := (D.size a).some
    have : Finite (H T a) := Finite.of_injective (array a) (fun _ _ hy ↦ ext (congrFun hy))
    have hsur := (Finite.injective_iff_bijective.mp (e.injective.comp hi)).2
    refine ⟨hi,fun x ↦ ?_⟩
    obtain ⟨y,hy⟩ := hsur (e x)
    exact ⟨y,e.injective hy⟩
  constructor
  · intro a x hx
    obtain ⟨y,rfl⟩ := (bi a).2 x
    obtain ⟨z,hz⟩ := (bi a).2 0
    rw [← hz]
    apply congrArg (L a)
    apply ext
    intro i
    rw [← r,← r,hz,map_zero,(zero_iff D _ i).mpr (hx i)]
    rfl
  · intro a x t
    obtain ⟨y,rfl⟩ := (bi a).2 x
    simp only [r]
    exact (B7Rows.test _).mp ((B7Rows.equiv _ _ _ y).property) t

set_option pp.fullNames true
end B7End
end
end

section

noncomputable section
open Finset F1 B7Rel B7End B7Tate B7Exact B7Lift B7Spin B7Cut
namespace B7Smith
variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W]
  {X : Finset (Finset V)} {T : Finset (Finset W)} {p : ℤ}
  {B : Face T → Type} [∀ s, AddCommGroup (B s)] [∀ s, Module k (B s)]
  {P : Presentation X p B} {g : Equiv.Perm V} {m : Finset W → Finset V}

structure System (P : Presentation X p B) (g : Equiv.Perm V) (m : Finset W → Finset V) : Prop where
  orbits : B7Carrier.Orbits g T m
  marks : ∀ a, (P.mark a).val = m a.val
  gen : ∀ s, (P.gen.f s).val = s.val.map g.toEmbedding
  covers : ∀ s ∈ X, s.map g.toEmbedding = s → ∃ t ∈ T, m t = s
  ambient : IsComplex X
  link : ∀ a, IsComplex (F1.link X (P.mark a).val)
  cap : dim X ≤ p
  vanish : ∀ a, Below X (P.mark a).val p

variable (S : System P g m)
include S in
theorem squared (s : Face X) : P.gen.f (P.gen.f s) = s := by
  apply Subtype.ext
  rw [S.gen,S.gen,B7Cone.over g S.orbits.inv]

abbrev C (P : Presentation X p B) (a : Face T) := R X (P.mark a)
abbrev mixed (a : Face T) := complex P.gen (squared S) (P.stable a) S.ambient (S.link a)
abbrev tip (a : Face T) := top P a (squared S) S.ambient (S.link a)
abbrev D (a : Face T) := B7Total.D (mixed S a)
abbrev put (a : Face T) := B7Total.point (mixed S a) (tip S a)

include S in
theorem supported (s : Finset W) (hs : s ∈ T) : m s ∈ X := by
  rw [← show (P.mark ⟨s,hs⟩).val = m s from S.marks _]
  exact (P.mark _).property

include S in
theorem bound (a : Face T) : B7Total.Bounded (mixed S a) p :=
  bounded _ _ _ _ _ S.cap (S.vanish a)

theorem representative (a : Face T) (y : H T a) :
    ∃ x : LinearMap.ker (norm (P.op a)), ∃ z : ∀ i, C P a i,
      put S a x.val = cut (P.mark a) (B7OrbitCycle.chain g m a y) - D S a z := by
  let v := cut (P.mark a) (B7OrbitCycle.chain g m a y)
  have hv : D S a v = 0 := by
    funext i t
    exact (coefficient (x := B7OrbitCycle.chain g m a y) P.gen (squared S) (P.stable a) S.ambient (S.link a) S.gen
      (fun _ ht ↦ B7OrbitCycle.support S.orbits S.ambient (supported S) y ht) t).trans
      (B7OrbitCycle.cycle S.orbits y _ (by rw [← S.marks a]; exact t.property))
  obtain ⟨x,z,hz⟩ := B7Total.represent (mixed S a) (tip S a) (bound S a) v
    (fun i _ ↦ by exact congrFun hv i)
  have hx : x ∈ LinearMap.ker (norm (P.op a)) := by
    rw [LinearMap.mem_ker]
    apply B7Total.point_inj (mixed S a) (tip S a)
    rw [sends_norm (B7Total.intertwines _ _),hz,map_sub,map_zero]
    exact (show D S a v - D S a (D S a z) = 0 by
      rw [hv,B7Total.squared,sub_zero])
  exact ⟨⟨x,hx⟩,z,hz⟩

theorem project_point {a b : Face T} (h : a.val ⊆ b.val) (x : B a) :
    project (P.mono h) (put S a x) = put S b (P.project h x) := by
  funext i t
  change put S a x i (down (P.mono h) t) = _
  by_cases hi : i = p
  · subst i
    rw [put,put,B7Total.here,B7Total.here]
    exact (P.proj h x t).symm
  · rw [put,put,B7Total.away _ _ _ hi,B7Total.away _ _ _ hi]
    rfl

theorem restricted {a b : Face T} (h : a.val ⊆ b.val) {x : B a} {z : ∀ i, C P a i}
    {v : B7Cone.A V} (hz : put S a x = cut (P.mark a) v - D S a z) :
    put S b (P.project h x) = cut (P.mark b) v - D S b (project (P.mono h) z) := by
  rw [← project_point S h,hz,map_sub]
  exact congrArg (fun u ↦ cut (P.mark b) v - u)
    (B7Cut.natural P.gen (squared S) (P.stable a) (P.stable b) S.ambient
      (S.link a) (S.link b) (P.mono h) z)

def rank (P : Presentation X p B) (b : Face T) := ((P.mark b).val.card:ℤ) - 1
def self (P : Presentation X p B) (b : Face T) : I X (P.mark b).val (rank P b) :=
  ⟨⟨(P.mark b).val,mem_filter.mpr ⟨(P.mark b).property,by unfold rank; omega⟩⟩,Subset.rfl⟩

include S in
theorem no_fixed {a : Face T} (i : Index T a) (j : ℤ) (hj : rank P (facet i) < j)
    (s : I X (P.mark (facet i)).val j) : index P.gen (P.stable (facet i)) s ≠ s := by
  intro he
  have eq : s.val.val.map g.toEmbedding = s.val.val :=
    (S.gen (B7Lift.face (a := P.mark (facet i)) s)).symm.trans
      ((congrArg (fun z : Face X ↦ z.val) (index_face P.gen (P.stable (facet i)) s)).symm.trans
        (congrArg (fun u : I X (P.mark (facet i)).val j ↦ u.val.val) he))
  obtain ⟨t,ht,ht'⟩ := S.covers _ (mem_filter.mp s.val.property).1 eq
  have hh : (facet i).val ⊆ t := (S.orbits.mono (facet i).property ht).mp (by
    rw [ht',← S.marks (facet i)]
    exact s.property)
  have hc := (mem_filter.mp i.val.property).2
  unfold F1.dim at hc
  have hle : t.card ≤ T.sup card := le_sup ht
  have ht2 : t = (facet i).val := (eq_of_subset_of_card_le hh (by
    change t.card ≤ i.val.val.card; omega)).symm
  rw [ht2,← S.marks (facet i)] at ht'
  have he' := (mem_filter.mp s.val.property).2
  unfold rank at hj
  rw [ht'] at hj
  omega

theorem detect {a : Face T} (i : Index T a) (y : H T a)
    {z : ∀ j, C P (facet i) j}
    (h : D S (facet i) z = cut (P.mark (facet i)) (B7OrbitCycle.chain g m a y)) :
    array a y i = 0 := by
  have hh : ∀ j, rank P (facet i) < j → D S (facet i) z j = 0 := by
    intro j hj
    rw [h]
    funext t
    have hs : m i.val.val ⊆ t.val.val := by
      rw [← show (P.mark (facet i)).val = m i.val.val from S.marks _]
      exact t.property
    have hn : ¬ t.val.val ⊆ m i.val.val := by
      intro he
      have hle := card_le_card he
      have hc := (mem_filter.mp t.val.property).2
      unfold rank at hj
      rw [S.marks] at hj
      change ((m i.val.val).card:ℤ) - 1 < j at hj
      omega
    change B7OrbitCycle.chain g m a y t.val.val = 0
    rw [B7OrbitCycle.over_facet S.orbits y i _ hs,
      (B7Carrier.lifted S.orbits (facet i).property).1 _ hn,mul_zero]
  have hs : index P.gen (P.stable (facet i)) (self P (facet i)) = self P (facet i) := by
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg (fun z : Face X ↦ z.val)
      (index_face P.gen (P.stable (facet i)) (self P (facet i)))).trans
      (congrArg (fun z : Face X ↦ z.val) (P.stable (facet i)))
  have hz := B7Detect.zero P.gen (squared S) (P.stable (facet i)) S.ambient (S.link (facet i))
    S.cap (no_fixed S i) z hh _ hs
  rw [← B7OrbitCycle.at_facet S.orbits y i,← show (P.mark (facet i)).val = m i.val.val from S.marks _]
  exact (congrFun (congrFun h _ ) (self P (facet i))).symm.trans hz

set_option pp.fullNames true
end B7Smith
end
end

section

noncomputable section
open Finset F1 B7Rel B7End B7Tate B7Exact B7Lift B7Spin B7Cut
namespace B7Smith
variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W]
  {X : Finset (Finset V)} {T : Finset (Finset W)} {p : ℤ}
  {B : Face T → Type} [∀ s, AddCommGroup (B s)] [∀ s, Module k (B s)]
  {P : Presentation X p B} {g : Equiv.Perm V} {m : Finset W → Finset V}
  (S : System P g m)

theorem class_zero {M : Type} [AddCommGroup M] [Module k M] {a : Action M}
    (x : LinearMap.ker (norm a)) : cls a x = 0 ↔ ∃ v, norm a v = x.val :=
  Submodule.Quotient.mk_eq_zero (images a)

theorem point_norm (b : Face T) (v : B b) :
    D S b (put S b v) = put S b (norm (P.op b) v) :=
  (sends_norm (B7Total.intertwines (mixed S b) (tip S b)) v).symm

theorem point_zero (b : Face T) (x : LinearMap.ker (norm (P.op b))) (z : ∀ i, C P b i)
    (h : put S b x.val = D S b z) : cls (P.op b) x = 0 := by
  apply B7Total.injective (mixed S b) (tip S b) (bound S b)
  rw [map_zero]
  change cls _ (onFixed (B7Total.intertwines (mixed S b) (tip S b)) x) = 0
  exact (class_zero _).mpr ⟨z,h.symm⟩

include S in
theorem lift_cycle (a : Face T) (y : H T a) :
    ∃ v : U P a, ∀ i : Index T a,
      (data P).move (b := facet i) i.property v = 0 ↔ array a y i = 0 := by
  obtain ⟨x,z,hz⟩ := representative S a y
  refine ⟨cls _ x,fun i ↦ ?_⟩
  let b := facet i
  let h : a.val ⊆ b.val := i.property
  let u := onFixed (B7Lift.equiv P h) x
  let f := project (P.mono h) z
  let w := B7OrbitCycle.chain g m a y
  have he : put S b u.val = cut (P.mark b) w - D S b f := restricted S h hz
  change cls (P.op b) u = 0 ↔ _
  constructor
  · intro hc
    obtain ⟨v,hv⟩ := (class_zero u).mp hc
    apply detect S i y (z := put S b v + f)
    change D S b (put S b v + f) = cut (P.mark b) w
    rw [map_add,point_norm,hv,he,sub_add_cancel]
  · intro hc
    have hw : cut (P.mark b) w = 0 := by
      funext j t
      have ht : m i.val.val ⊆ t.val.val := by
        rw [← show (P.mark b).val = m i.val.val from S.marks b]
        exact t.property
      change B7OrbitCycle.chain g m a y t.val.val = 0
      rw [B7OrbitCycle.over_facet S.orbits y i _ ht,hc,zero_mul]
    apply point_zero S b u (-f)
    rw [he,hw,zero_sub,map_neg]

include S in
theorem tests : Tests (data P) := lifting _ (lift_cycle S)

def compare : Family (U P) := assemble (data P) (tests S)

theorem naturality : Natural (data P) (compare S) := B7End.commutes _ _

theorem central {r : Rename T} (u : Symmetry (data P) r) (a : Face T) (x : U P a) :
    compare S (r.f a) (u.iso a x) = renameTop r a (compare S a x) :=
  equivariant _ _ (naturality S) u a x

set_option pp.fullNames true
end B7Smith
end
end

section

noncomputable section
open Finset F16 F18 LTJ HXLTJAux B7End B7Geo
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1200000
namespace B7Atom
variable {Q : CoxFactor} {F : Refl} {w : Q.G} {g : Equiv.Perm (Vt Q)}
  (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
  (hi : ∀ v, g (g v) = v)

abbrev At (Q : CoxFactor) := AtomOf (CPFVtx Q.B)

def unionOf (g : Equiv.Perm (Vt Q)) (s : Finset (At Q)) : Finset (Vt Q) :=
  univ.filter (fun v ↦ psi0 Q (LCTRO.orbit g v) ∈ s)

theorem membership {s : Finset (At Q)} {v : Vt Q} :
    v ∈ unionOf g s ↔ psi0 Q (LCTRO.orbit g v) ∈ s := by
  simp [unionOf]

theorem mark_eq (a : Orb Q F w) : (mark hg a).val = unionOf g a.val := by
  ext x
  rw [membership]
  constructor
  · intro h
    have hO := B7Relative.orbit_of_member (member hg a) h
    rw [← B7Geo.image hg a]
    exact mem_map.mpr ⟨_,hO,rfl⟩
  · intro h
    rw [← B7Geo.image hg a] at h
    obtain ⟨s,hs,he⟩ := mem_map.mp h
    have e := (psi0 Q).injective he
    subst s
    exact B7Relative.member_subset_union hs (mem_orbit.mpr Equiv.Perm.SameCycle.rfl)

include hi in
theorem pair (x y : Vt Q) : y ∈ LCTRO.orbit g x ↔ y = x ∨ y = g x := by
  rw [mem_orbit]
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Or.inl (by simp)
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      rcases ih with e|e
      · exact Or.inr (congrArg g e)
      · exact Or.inl ((congrArg g e).trans (hi x))
  · rintro (rfl|rfl)
    · exact Equiv.Perm.SameCycle.rfl
    · exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl

include hi hg in
theorem remove (s : Finset (At Q)) (hs : s ∈ T Q F w) (v : At Q) (hv : v ∈ s) :
    ∃ a, a ∉ unionOf g (s.erase v) ∧ g a ∉ unionOf g (s.erase v) ∧
    unionOf g s = insert a (insert (g a) (unionOf g (s.erase v))) := by
  let b : Orb Q F w := ⟨s,hs⟩
  have hv' : v ∈ (B7Geo.lift hg b).map (psi0 Q) := by rw [B7Geo.image]; exact hv
  obtain ⟨O,hO,rfl⟩ := mem_map.mp hv'
  obtain ⟨⟨a,rfl⟩,_⟩ := mem_atomsT.mp ((mem_KT.mp (member hg b)).1 hO)
  have he (x : Vt Q) :
      psi0 Q (LCTRO.orbit g x) = psi0 Q (LCTRO.orbit g a) ↔ x = a ∨ x = g a := by
    rw [(psi0 Q).injective.eq_iff,← pair hi a x]
    constructor
    · intro e
      rw [← e]
      exact (pair hi _ _).mpr (Or.inl rfl)
    · intro e
      rcases (pair hi _ _).mp e with rfl|rfl
      · rfl
      · ext y
        rw [pair hi,pair hi,hi,or_comm]
  refine ⟨a,?_,?_,?_⟩
  · rw [membership]; exact notMem_erase _ _
  · rw [membership,(he (g a)).mpr (Or.inr rfl)]
    exact notMem_erase _ _
  ext x
  rw [membership,mem_insert,mem_insert,membership,mem_erase]
  by_cases e : psi0 Q (LCTRO.orbit g x) = psi0 Q (LCTRO.orbit g a)
  · exact iff_of_true (e.symm ▸ hv) (Or.imp_right Or.inl ((he x).mp e))
  · have h := mt (he x).mpr e
    exact ⟨fun hmem ↦ Or.inr (Or.inr ⟨e,hmem⟩),by
      rintro (ha|ha|hmem)
      · exact (h (Or.inl ha)).elim
      · exact (h (Or.inr ha)).elim
      · exact hmem.2⟩

include hi hg in
theorem orbits (ht : F1.IsComplex (T Q F w)) :
    B7Carrier.Orbits g (T Q F w) (unionOf g) where
  inv := hi
  down := ht.2
  stable s hs := by
    rw [← show (mark hg ⟨s,hs⟩).val = unionOf g s from mark_eq hg _]
    exact B7Relative.union_stable (member hg _)
  mono := by
    intro s t hs ht'
    rw [← show (mark hg ⟨s,hs⟩).val = unionOf g s from mark_eq hg _,
      ← show (mark hg ⟨t,ht'⟩).val = unionOf g t from mark_eq hg _]
    exact B7Geo.order hg
  empty := by ext x; simp [membership]
  step := remove hg hi

set_option pp.fullNames true
end B7Atom
end
end

section

noncomputable section
open Finset F16 F18 LTJ HXLTJAux B7End B7Geo B7Actual B7Tate
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5500
namespace B7Diagram
variable {Q : CoxFactor} {F : Refl} {w u : Q.G} {g : Equiv.Perm (Vt Q)}
  (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
  (hw : w*w=1)

theorem orbit_complex (Q : CoxFactor) (F : Refl) (w : Q.G) :
    F1.IsComplex (T Q F w) := by
  have h : F1.IsCM (T Q F w) := SHCM.unitProof_SHCM.{0,0}.2.1 _ _
    (ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w)
  exact h.1

include hg in
theorem covers (s : Finset (Vt Q)) (hs : s ∈ Xc Q) (he : s.map g.toEmbedding = s) :
    ∃ t ∈ T Q F w, B7Atom.unionOf g t = s := by
  obtain ⟨A,ha,hu⟩ := (B7Z.unique_mark hs he).exists
  have ht : A.map (psi0 Q) ∈ T Q F w := by
    unfold T
    rw [kfw_eq_map Q F w g hg]
    exact mem_map.mpr ⟨A,ha,rfl⟩
  let a : Orb Q F w := ⟨_,ht⟩
  have hA : B7Geo.lift hg a = A := Finset.map_injective (psi0 Q) (B7Geo.image hg a)
  refine ⟨_,ht,?_⟩
  change B7Atom.unionOf g a.val = s
  rw [← B7Atom.mark_eq hg a]
  exact (congrArg LCTRO.U hA).trans hu

theorem align {X Y : Type} {d e : DecidableEq X} {r : DecidableEq Y}
    {u : Equiv.Perm X} {T : Finset (Finset Y)} {m : Finset Y → Finset X}
    (ho : @B7Carrier.Orbits X Y d r u T m) :
    @B7Carrier.Orbits X Y e r u T m := by
  have he : d = e := Subsingleton.elim d e
  subst e
  exact ho

theorem system : B7Smith.System (presentation hg hw) g (B7Atom.unionOf g) where
  orbits := align (B7Atom.orbits hg (B7Object.invol hg hw).twice (orbit_complex Q F w))
  marks := B7Atom.mark_eq hg
  gen _ := rfl
  covers := covers hg
  ambient := B7Z.complex Q
  link a := (good hg a).link
  cap := le_of_eq (eq_sub_iff_add_eq.mpr (HXG1DAux.xc_dim Q))
  vanish := by
    intro a j hj
    have hh := (B7Orbit.link_data (HXG1DAux.xc_shellable Q) (mark hg a).property).2.2.2
    have hdim : F1.dim (Xc Q) = p Q := eq_sub_iff_add_eq.mpr (HXG1DAux.xc_dim Q)
    rw [hdim] at hh
    exact hh j (ne_of_lt hj)

theorem verified : Tests (diagram hg hw) := B7Smith.tests (system hg hw)
def comparison : Family (U hg hw) := assemble (diagram hg hw) (verified hg hw)
theorem natural : Natural (diagram hg hw) (comparison hg hw) :=
  B7End.commutes (diagram hg hw) (verified hg hw)

theorem inclusion {a b : Orb Q F w} (h : a.val ⊆ b.val) (x : U hg hw a) :
    comparison hg hw b (B7Binary.arrow B7Z.weight (model hg a).reads (model hg b).reads
      (B7Parking.facet_action_apply hg (member hg a))
      (B7Parking.facet_action_apply hg (member hg b)) (B7Parking.involution_period hg hw)
      ((B7Geo.order hg).mpr h) x) =
    B7Rel.arrow k (T Q F w) (F1.dim (T Q F w)) h (comparison hg hw a x) :=
  natural hg hw h x

theorem centralizer (hu : u*w=w*u) (a : Orb Q F w) (x : U hg hw a) :
    comparison hg hw ((translate hg hu).f a) ((transport hg hw hu).iso a x) =
    renameTop (translate hg hu) a (comparison hg hw a x) :=
  canonical hg hw hu (natural hg hw) a x

theorem evaluation (a : Orb Q F w) (x : U hg hw a) (i : Index (T Q F w) a) :
    array a (comparison hg hw a x) i = 0 ↔
      (diagram hg hw).move (b := facet i) i.property x = 0 := by
  rw [forced (diagram hg hw) (natural hg hw)]
  exact zero_iff _ _ _

theorem theoremC (Q : CoxFactor) (F : Refl) (w : Q.G) (hw : w*w=1) :
    ∃ (g : Equiv.Perm (Vt Q)) (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v),
    ∃! e : Family (U hg hw), Natural (diagram hg hw) e ∧
      ∀ (u : Q.G) (hu : u*w=w*u) (a : Orb Q F w) (x : U hg hw a),
        e ((translate hg hu).f a) ((transport hg hw hu).iso a x) =
          renameTop (translate hg hu) a (e a x) := by
  obtain ⟨g,hg⟩ := exists_g Q F w
  exact ⟨g,hg,(characterization hg hw).mpr (verified hg hw)⟩

set_option pp.fullNames true
end B7Diagram
end
end

section

noncomputable section
open Finset F1 B7End B7Tate
open scoped TensorProduct
namespace B7Poly
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M) (hT : IsComplex T)

def verts (T : Finset (Finset V)) := T.biUnion id
abbrev Vertex (T : Finset (Finset V)) := {x // x ∈ verts T}
abbrev Ring (T : Finset (Finset V)) := MvPolynomial (Vertex T) k

def variableOf (T : Finset (Finset V)) (v : V) : Ring T :=
  if h : v ∈ verts T then MvPolynomial.X ⟨v,h⟩ else 0

theorem variable_eq (a : Face T) (v : V) (hv : v ∈ a.val) :
    variableOf T v = MvPolynomial.X (⟨v,mem_biUnion.mpr ⟨_,a.property,hv⟩⟩ : Vertex T) :=
  dif_pos (show v ∈ verts T from mem_biUnion.mpr ⟨_,a.property,hv⟩)

theorem constant_zero (T : Finset (Finset V)) (v : V) :
    MvPolynomial.constantCoeff (variableOf T v) = 0 := by
  unfold variableOf
  split <;> simp

abbrev Terms (M : Face T → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)] :=
  ∀ a, Ring T ⊗[k] M a

def sub (hT : IsComplex T) (b : Face T) (s : Finset V) (h : s ⊆ b.val) : Face T :=
  ⟨s,hT.2 b.val b.property s h⟩

def fromFace (hT : IsComplex T) (b : Face T) (x : Terms M) (s : Finset V) (h : s ⊆ b.val) :
    Ring T ⊗[k] M b :=
  (D.move (a := sub hT b s h) (b := b) h).baseChange (Ring T) (x (sub hT b s h))

def boundary (hT : IsComplex T) : Terms M →ₗ[Ring T] Terms M where
  toFun x b := ∑ v ∈ b.val, variableOf T v • fromFace D hT b x (b.val.erase v) (erase_subset _ _)
  map_add' x y := by
    funext b
    simp only [Pi.add_apply,fromFace,map_add,smul_add,sum_add_distrib]
  map_smul' r x := by
    funext b
    simp only [Pi.smul_apply,fromFace,map_smul,smul_sum,RingHom.id_apply]
    exact sum_congr rfl (fun v _ ↦ smul_comm _ _ _)

theorem step {a b c : Face T} (h : a.val ⊆ b.val) (j : b.val ⊆ c.val)
    (x : Ring T ⊗[k] M a) :
    (D.move j).baseChange (Ring T) ((D.move h).baseChange (Ring T) x) =
      (D.move (h.trans j)).baseChange (Ring T) x := by
  have he : (D.move j).comp (D.move h) = D.move (h.trans j) := LinearMap.ext (D.trans h j)
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,he]

theorem boundary_apply (b : Face T) (x : Terms M) :
    boundary D hT x b = ∑ v ∈ b.val, variableOf T v •
      fromFace D hT b x (b.val.erase v) (erase_subset _ _) := rfl

theorem sameSource (b : Face T) (x : Terms M) {s t : Finset V} (h : s ⊆ b.val) (j : t ⊆ b.val)
    (he : s = t) : fromFace D hT b x s h = fromFace D hT b x t j := by
  subst t
  rfl

theorem squared (x : Terms M) : boundary D hT (boundary D hT x) = 0 := by
  funext b
  let f (v w : V) := (variableOf T v * variableOf T w) •
    fromFace D hT b x ((b.val.erase v).erase w) ((erase_subset _ _).trans (erase_subset _ _))
  let q (v w : V) := if v=w then 0 else f v w
  have hq : ∑ v ∈ b.val, ∑ w ∈ b.val, q v w = 0 := by
    apply B7Cone.paired
    · intro v w
      by_cases e : v=w
      · rw [e]
      simp only [q,ite_eq_right e,ite_eq_right (Ne.symm e),f,mul_comm (variableOf T v)]
      have hd : (b.val.erase v).erase w = (b.val.erase w).erase v := by
        ext u; simp [and_left_comm]
      exact congrArg ((variableOf T w * variableOf T v) • ·) (sameSource D hT b x _ _ hd)
    · intro v; simp [q]
  rw [boundary_apply]
  change _ = (0 : Ring T ⊗[k] M b)
  rw [← hq]
  apply sum_congr rfl
  intro v hv
  rw [← add_sum_erase b.val (q v) hv, show q v v = 0 by simp [q],zero_add]
  unfold fromFace
  rw [boundary_apply,map_sum,smul_sum]
  apply sum_congr rfl
  intro w hw
  rw [map_smul,smul_smul]
  have hn : v ≠ w := (ne_of_mem_erase hw).symm
  rw [show q v w = f v w by simp [q,hn]]
  exact congrArg ((variableOf T v * variableOf T w) • ·)
    (step D (a := sub hT (sub hT b _ (erase_subset v b.val)) _ (erase_subset w (b.val.erase v)))
      (b := sub hT b _ (erase_subset v b.val)) (c := b) (erase_subset w (b.val.erase v))
      (erase_subset v b.val) _)

set_option pp.fullNames true
end B7Poly
end
end

section

noncomputable section
open Finset F1 B7End B7Tate
open scoped TensorProduct
namespace B7Poly
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M) (hT : IsComplex T)

abbrev Fac (T : Finset (Finset V)) := ↥(faces T (dim T))
abbrev Rid (T : Finset (Finset V)) := ↥(faces T (dim T-1))

abbrev topFace (f : Fac T) : Face T := ⟨f.val,(mem_filter.mp f.property).1⟩
abbrev ridge (r : Rid T) : Face T := ⟨r.val,(mem_filter.mp r.property).1⟩
abbrev one (f : Fac T) : Index T (topFace f) := ⟨f,Subset.rfl⟩

def monomial (T : Finset (Finset V)) (s : Finset V) : Ring T :=
  ∏ v ∈ verts T \ s, variableOf T v

theorem product (a : Face T) (v : V) (hv : v ∈ a.val) :
    monomial T (a.val.erase v) = monomial T a.val * variableOf T v := by
  have hm : v ∈ verts T := mem_biUnion.mpr ⟨_,a.property,hv⟩
  have he : verts T \ a.val.erase v = insert v (verts T \ a.val) := by
    ext x
    by_cases e : x = v
    · simp [e,hm]
    simp [e]
  rw [monomial,he,prod_insert (by simp [hv]),mul_comm]
  rfl

def coefficient (a : Face T) (i : Index T a) : (Ring T ⊗[k] M a) →ₗ[Ring T] Ring T :=
  (TensorProduct.AlgebraTensorModule.rid k (Ring T) (Ring T)).toLinearMap.comp
    (((LinearMap.proj i).comp (readings D a)).baseChange (Ring T))

theorem pure (a : Face T) (i : Index T a) (r : Ring T) (x : M a) :
    coefficient D a i (r ⊗ₜ[k] x) = readings D a x i • r := by
  rw [coefficient,LinearMap.comp_apply,LinearMap.baseChange_tmul,
    LinearEquiv.coe_coe,TensorProduct.AlgebraTensorModule.rid_tmul]
  rfl

theorem along_cover {a b : Face T} (h : a.val ⊆ b.val) (i : Index T b)
    (x : Ring T ⊗[k] M a) :
    coefficient D b i ((D.move h).baseChange (Ring T) x) =
      coefficient D a (B7Rel.down h i) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r x => rw [LinearMap.baseChange_tmul,pure,pure,restrict_readings]

def entry (a : Face T) (f : Fac T) (x : Ring T ⊗[k] M a) : Ring T :=
  if h : a.val ⊆ f.val then coefficient D a ⟨f,h⟩ x else 0

def augmentation : Terms M →ₗ[Ring T] Ring T :=
  ∑ f : Fac T, monomial T f.val •
    ((coefficient D (topFace f) (one f)).comp (LinearMap.proj (topFace f)))

theorem augment_apply (x : Terms M) : augmentation D x =
    ∑ f : Fac T, monomial T f.val * coefficient D (topFace f) (one f) (x (topFace f)) := by
  simp [augmentation,LinearMap.sum_apply]

theorem facet_generator (f : Fac T) (x : M (topFace f)) (hx : x ≠ 0) :
    augmentation D (Pi.single (topFace f) ((1 : Ring T) ⊗ₜ[k] x)) =
      monomial T f.val := by
  rw [augment_apply,sum_eq_single_of_mem f (mem_univ _),Pi.single_eq_same,pure]
  · have he : readings D (topFace f) x (one f) = 1 := by
      apply bit
      rw [zero_iff]
      change D.move (Subset.refl (topFace f).val) x = 0 ↔ _
      rw [D.same]
      simp [hx]
    rw [he,one_smul,mul_one]
  · intro g _ h
    have hn : topFace g ≠ topFace f := fun e ↦ h (Subtype.ext (congrArg
      (fun z : Face T ↦ z.val) e))
    rw [Pi.single_eq_of_ne hn,map_zero,mul_zero]

theorem ridge_sum (ht : Tests D) (r : Rid T) (x : Ring T ⊗[k] M (ridge r)) :
    ∑ f : Fac T, entry D (ridge r) f x = 0 := by
  have he : ∑ i : Index T (ridge r), coefficient D (ridge r) i x = 0 := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,sum_add_distrib,hx,hy,add_zero]
    | tmul c x =>
      have h := ht.rows (ridge r) x ⟨r,Subset.rfl⟩
      have hs : ∑ i : Index T (ridge r), readings D (ridge r) x i = 0 := by
        refine (sum_congr rfl (fun i _ ↦ (ite_eq_left i.property).symm)).trans h
      simp only [pure,← sum_smul,hs,zero_smul]
  rw [← he]
  symm
  let s := univ.filter fun f : Fac T ↦ r.val ⊆ f.val
  have hf : ∑ f : Fac T, entry D (ridge r) f x = ∑ f ∈ s, entry D (ridge r) f x := by
    symm
    exact sum_subset (filter_subset _ _) (fun f _ h ↦
      dif_neg (fun hle ↦ h (mem_filter.mpr ⟨mem_univ _,hle⟩)))
  rw [hf]
  refine sum_bij (fun i _ ↦ i.val) (fun i _ ↦ mem_filter.mpr ⟨mem_univ _,i.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun f h ↦ ⟨⟨f,(mem_filter.mp h).2⟩,mem_univ _,rfl⟩) ?_
  intro i _
  rw [entry,dif_pos i.property]

theorem at_facet (x : Terms M) (f : Fac T) :
    monomial T f.val * coefficient D (topFace f) (one f) (boundary D hT x (topFace f)) =
    ∑ r : Rid T, monomial T r.val * entry D (ridge r) f (x (ridge r)) := by
  rw [boundary_apply,map_sum,mul_sum]
  let s := univ.filter fun r : Rid T ↦ r.val ⊆ f.val
  have hef : ∑ r : Rid T, monomial T r.val * entry D (ridge r) f (x (ridge r)) =
      ∑ r ∈ s, monomial T r.val * entry D (ridge r) f (x (ridge r)) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro r _ h
    rw [entry,dif_neg (fun e ↦ h (mem_filter.mpr ⟨mem_univ _,e⟩)),mul_zero]
  rw [hef]
  have hfc := (mem_filter.mp f.property).2
  have hr (v) (hv : v ∈ f.val) : f.val.erase v ∈ faces T (dim T - 1) := by
    have hc := card_erase_add_one hv
    exact mem_filter.mpr ⟨hT.2 f.val (topFace f).property _ (erase_subset _ _),by omega⟩
  refine sum_bij (fun v hv ↦ (⟨f.val.erase v,hr v hv⟩ : Rid T))
    (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _,erase_subset _ _⟩) ?_ ?_ ?_
  · intro v hv w hw he
    exact erase_injOn f.val hv hw (congrArg Subtype.val he)
  · intro r h
    have hr' := (mem_filter.mp r.property).2
    obtain ⟨v,hv,e⟩ := exists_eq_insert_iff.mpr ⟨(mem_filter.mp h).2,by omega⟩
    refine ⟨v,by rw [← e]; exact mem_insert_self _ _,Subtype.ext ?_⟩
    change f.val.erase v = _
    simp [← e,hv]
  · intro v hv
    let a := sub hT (topFace f) (f.val.erase v) (erase_subset _ _)
    have hh : a.val ⊆ f.val := erase_subset _ _
    change monomial T f.val * coefficient D (topFace f) (one f)
      (variableOf T v • (D.move (a := a) (b := topFace f) hh).baseChange (Ring T) (x a)) =
      monomial T ((topFace f).val.erase v) * entry D a f (x a)
    rw [map_smul,smul_eq_mul,along_cover,entry,dif_pos hh,product _ v hv,mul_assoc]
    rfl

theorem augmented (ht : Tests D) (x : Terms M) : augmentation D (boundary D hT x) = 0 := by
  rw [augment_apply]
  simp_rw [at_facet D hT x]
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  rw [← mul_sum,ridge_sum D ht,mul_zero]

set_option pp.fullNames true
end B7Poly
end
end

section

noncomputable section
open Finset F1 B7End B7Tate
open scoped TensorProduct
namespace B7Poly
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M)

def dualIdeal (T : Finset (Finset V)) : Ideal (Ring T) :=
  Ideal.span (Set.range (fun f : Fac T ↦ monomial T f.val))

include D in
theorem nonzero (f : Fac T) : ∃ x : M (topFace f), x ≠ 0 := by
  have hr : (fun _ : Index T (topFace f) ↦ (1:k)) ∈
      LinearMap.ker (B7Rows.row T f.val (dim T)) := by
    apply (B7Rows.test _).mpr
    intro t
    have hi := (mem_filter.mp t.val.property).2
    have hj := (mem_filter.mp f.property).2
    have := card_le_card t.property
    omega
  let e := (D.size (topFace f)).some.trans (B7Rows.equiv T f.val (dim T))
  obtain ⟨x,hx⟩ := e.surjective ⟨_,hr⟩
  refine ⟨x,fun h ↦ ?_⟩
  rw [h,map_zero] at hx
  exact zero_ne_one (congrFun (congrArg Subtype.val hx) (one f))

theorem image_ideal :
    LinearMap.range (augmentation D) = (dualIdeal T : Submodule (Ring T) (Ring T)) := by
  change LinearMap.range (augmentation D) =
    Submodule.span (Ring T) (Set.range (fun f : Fac T ↦ monomial T f.val))
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [augment_apply]
    apply Submodule.sum_mem
    intro f _
    rw [mul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self f))
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    obtain ⟨x,hx⟩ := nonzero D f
    exact ⟨_,facet_generator D f x hx⟩

set_option pp.fullNames true
end B7Poly
end
end

section

noncomputable section
open Finset F1 B7End B7Tate
open scoped TensorProduct
namespace B7Poly
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  {D : Data M} (hT : IsComplex T)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
abbrev RelSpace (T : Finset (Finset V)) (a : Face T) : Type := H T a

def relative (T : Finset (Finset V)) : Data (RelSpace T) where
  move h := B7Rel.arrow k T (dim T) h
  same _ x := by simp only [B7Rel.arrow_id,LinearMap.id_apply]
  trans := by
    intro a b c h j z
    rw [← LinearMap.comp_apply,B7Rel.arrow_comp]
  size _ := ⟨LinearEquiv.refl _ _⟩

def change (e : Family M) : Terms M ≃ₗ[Ring T] Terms (RelSpace T) :=
  LinearEquiv.piCongrRight (fun a ↦ (e a).baseChange k (Ring T) _ _)

variable {e : Family M} (he : Natural D e)
include he in
theorem along {a b : Face T} (h : a.val ⊆ b.val) (x : Ring T ⊗[k] M a) :
    (e b).baseChange k (Ring T) _ _ ((D.move h).baseChange (Ring T) x) =
    ((relative T).move h).baseChange (Ring T) ((e a).baseChange k (Ring T) _ _ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r x =>
    simp only [LinearMap.baseChange_tmul,LinearEquiv.baseChange_tmul,he h]
    rfl

include he in
theorem transport (x : Terms M) :
    change e (boundary D hT x) = boundary (relative T) hT (change e x) := by
  funext b
  change (e b).baseChange k (Ring T) _ _ (boundary D hT x b) = _
  rw [boundary_apply,boundary_apply,map_sum]
  apply sum_congr rfl
  intro v _
  rw [map_smul]
  exact congrArg (variableOf T v • ·) (along he
    (a := sub hT b _ (erase_subset v b.val)) (b := b) (erase_subset v b.val) _)

def degree (a : Face T) : ℕ := T.sup card - a.val.card

def Piece (M : Face T → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
    (j : ℕ) : Submodule (Ring T) (Terms M) where
  carrier := {x | ∀ a, degree a ≠ j → x a = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro x y hx hy a ha
    rw [Pi.add_apply,hx a ha,hy a ha,add_zero]
  smul_mem' := by
    intro r x hx a ha
    rw [Pi.smul_apply,hx a ha,smul_zero]

theorem lower (D : Data M) {j : ℕ} (x : Terms M) (hx : x ∈ Piece M (j+1)) :
    boundary D hT x ∈ Piece M j := by
  intro b hb
  rw [boundary_apply]
  apply sum_eq_zero
  intro v hv
  have hne : degree (sub hT b _ (erase_subset v b.val)) ≠ j+1 := by
    have hle : b.val.card ≤ T.sup card := le_sup b.property
    have hc := card_erase_add_one hv
    unfold degree at hb ⊢
    change T.sup card - (b.val.erase v).card ≠ _
    omega
  rw [fromFace,hx _ hne,map_zero,smul_zero]

theorem bottom (D : Data M) (x : Terms M) (hx : x ∈ Piece M 0) :
    boundary D hT x = 0 := by
  funext b
  rw [boundary_apply]
  apply sum_eq_zero
  intro v hv
  have hne : degree (sub hT b _ (erase_subset v b.val)) ≠ 0 := by
    have hle : b.val.card ≤ T.sup card := le_sup b.property
    have hc := card_erase_add_one hv
    change T.sup card - (b.val.erase v).card ≠ _
    omega
  rw [fromFace,hx _ hne,map_zero,smul_zero]

set_option pp.fullNames true
end B7Poly
end
end

section

noncomputable section
open Finset F1 B7End B7Tate
open scoped TensorProduct Pointwise
namespace B7Poly
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  (M : Face T → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]

abbrev Level (T : Finset (Finset V)) (j : ℕ) := {a : Face T // degree a = j}
abbrev LevelTerms (j : ℕ) := ∀ a : Level T j, Ring T ⊗[k] M a.val

def sectionMap (j : ℕ) : Piece M j →ₗ[Ring T] LevelTerms M j where
  toFun x a := x.val a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pieceEquiv (j : ℕ) : Piece M j ≃ₗ[Ring T] LevelTerms M j := by
  apply LinearEquiv.ofBijective (sectionMap M j)
  constructor
  · intro x y h
    apply Subtype.ext
    funext a
    by_cases ha : degree a = j
    · exact congrFun h ⟨a,ha⟩
    rw [x.property a ha,y.property a ha]
  · intro x
    let y : Terms M := fun a ↦ if h : degree a = j then x ⟨a,h⟩ else 0
    have hy : y ∈ Piece M j := fun a ha ↦ dif_neg ha
    refine ⟨⟨y,hy⟩,?_⟩
    funext a
    change y a.val = x a
    exact dif_pos a.property

theorem freePiece (j : ℕ) : Module.Free (Ring T) (Piece M j) :=
  Module.Free.of_equiv (pieceEquiv M j).symm

variable {M} (D : Data M) (hT : IsComplex T)

def delta (j : ℕ) : Piece M (j+1) →ₗ[Ring T] Piece M j where
  toFun x := ⟨boundary D hT x.val,lower hT D x.val x.property⟩
  map_add' _ _ := Subtype.ext (map_add (boundary D hT) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (boundary D hT) _ _)

theorem zeroComp (j : ℕ) (x : Piece M (j+2)) : delta D hT j (delta D hT (j+1) x) = 0 :=
  Subtype.ext (squared D hT x.val)

theorem positive (x : Terms M) (a : Face T) :
    boundary D hT x a ∈ RingHom.ker (MvPolynomial.constantCoeff : Ring T →+* k) •
      (⊤ : Submodule (Ring T) (Ring T ⊗[k] M a)) := by
  rw [boundary_apply]
  apply Submodule.sum_mem
  intro v hv
  apply Submodule.smul_mem_smul
  · exact RingHom.mem_ker.mpr (constant_zero T v)
  exact Submodule.mem_top

def epsilon : Piece M 0 →ₗ[Ring T] Ring T := (augmentation D).comp (Piece M 0).subtype

theorem first (ht : Tests D) (x : Piece M 1) : epsilon D (delta D hT 0 x) = 0 :=
  augmented D hT ht x.val

theorem range_epsilon :
    LinearMap.range (epsilon D) = (dualIdeal T : Submodule (Ring T) (Ring T)) := by
  rw [← image_ideal D]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  rintro _ ⟨x,rfl⟩
  let y : Terms M := fun a ↦ if degree a = 0 then x a else 0
  have hy : y ∈ Piece M 0 := fun a ha ↦ ite_eq_right ha
  refine ⟨⟨y,hy⟩,?_⟩
  change augmentation D y = _
  rw [augment_apply,augment_apply]
  apply sum_congr rfl
  intro f _
  have he : degree (topFace f) = 0 := by
    have hh := (mem_filter.mp f.property).2
    unfold dim at hh
    change T.sup card - f.val.card = 0
    omega
  rw [show y (topFace f) = x (topFace f) from ite_eq_left he]

set_option pp.fullNames true
end B7Poly
end
end

section

noncomputable section
open Finset F16 F18 LTJ B7End B7Geo B7Actual B7Tate B7Poly
open scoped TensorProduct Pointwise
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5500
namespace B7Resolution
variable {Q : CoxFactor} {F : Refl} {w : Q.G} {g : Equiv.Perm (Vt Q)}
  (hg : ∀ x, (g x : CPFVtx Q.B) = Tmap Q.chi F w x)
  (hw : w*w=1)

abbrev P (i : ℕ) := Piece (U hg hw) i
abbrev d (i : ℕ) := delta (diagram hg hw) (B7Diagram.orbit_complex Q F w) i
abbrev aug := epsilon (diagram hg hw)

theorem free (i : ℕ) : Module.Free (B7Poly.Ring (T Q F w)) (P hg hw i) :=
  freePiece (U hg hw) i

theorem squared (i : ℕ) (x : P hg hw (i+2)) :
    d hg hw i (d hg hw (i+1) x) = 0 :=
  zeroComp (diagram hg hw) (B7Diagram.orbit_complex Q F w) i x

theorem incidence (i : ℕ) (x : P hg hw (i+1)) (b : Orb Q F w) :
    (d hg hw i x).val b = ∑ v ∈ b.val, variableOf (T Q F w) v •
      fromFace (diagram hg hw) (B7Diagram.orbit_complex Q F w) b x.val (b.val.erase v)
        (erase_subset _ _) := rfl

theorem comparison (i : ℕ) (x : P hg hw (i+1)) :
    B7Poly.change (B7Diagram.comparison hg hw) (d hg hw i x).val =
    boundary (relative (T Q F w)) (B7Diagram.orbit_complex Q F w)
      (B7Poly.change (B7Diagram.comparison hg hw) x.val) :=
  B7Poly.transport (B7Diagram.orbit_complex Q F w) (B7Diagram.natural hg hw) x.val

theorem augmented (x : P hg hw 1) : aug hg hw (d hg hw 0 x) = 0 :=
  B7Poly.first (diagram hg hw) (B7Diagram.orbit_complex Q F w) (B7Diagram.verified hg hw) x

theorem image : LinearMap.range (aug hg hw) =
    (dualIdeal (T Q F w) : Submodule (B7Poly.Ring (T Q F w)) (B7Poly.Ring (T Q F w))) :=
  range_epsilon (diagram hg hw)

theorem generator (f : Fac (T Q F w)) (x : U hg hw (topFace f)) (hx : x ≠ 0) :
    augmentation (diagram hg hw)
      (Pi.single (topFace f) ((1 : B7Poly.Ring (T Q F w)) ⊗ₜ[k] x)) =
      monomial (T Q F w) f.val :=
  facet_generator (diagram hg hw) f x hx

set_option pp.fullNames true
end B7Resolution
end
end

section

open Finset F1 F1.Chain
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {B t s : Finset V} {v : V}

def Allowed (B t s : Finset V) := B ⊆ s ∧ s ⊆ t

def d (B : Finset V) (x : Finset V → A) (s : Finset V) : A :=
  ∑ w ∈ s \ B, F1.sign s w • x (s.erase w)

def contract (v : V) (x : Finset V → A) (s : Finset V) : A :=
  if v ∈ s then 0 else F1.sign s v • x (insert v s)

theorem local_d {x y : Finset V → A} (h : ∀ a, Allowed B t a → x a = y a)
    (hs : Allowed B t s) : d B x s = d B y s := by
  apply sum_congr rfl
  intro w hw
  have hn := (mem_sdiff.mp hw).2
  have he : B ⊆ s.erase w := by
    intro u hu
    exact mem_erase.mpr ⟨fun e ↦ hn (e ▸ hu),hs.1 hu⟩
  rw [h _ ⟨he,(erase_subset _ _).trans hs.2⟩]

theorem local_contract (hv : v ∈ t) {x y : Finset V → A}
    (h : ∀ a, Allowed B t a → x a = y a)
    (hs : Allowed B t s) : contract v x s = contract v y s := by
  unfold contract
  rw [h _ ⟨hs.1.trans (subset_insert _ _),insert_subset hv hs.2⟩]

theorem paired (S : Finset V) (f : V → V → A)
    (h : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → f v w = -f w v) :
    ∑ v ∈ S, ∑ w ∈ S.erase v, f v w = 0 := by
  let g : V → V → A := fun v w ↦ if v = w then 0 else f v w
  have he (v) (hv : v ∈ S) : ∑ w ∈ S.erase v, f v w = ∑ w ∈ S, g v w := by
    rw [← add_sum_erase S (g v) hv]
    simp only [g,ite_true,zero_add]
    exact sum_congr rfl fun w hw ↦ (ite_eq_right (ne_of_mem_erase hw).symm).symm
  rw [sum_congr rfl he, ← sum_product']
  apply sum_involution (fun z _ ↦ Prod.swap z)
  · rintro ⟨a,b⟩ hm
    change g a b + g b a = 0
    by_cases e : a = b
    · simp [g,e]
    simp only [g,ite_eq_right e,ite_eq_right (Ne.symm e)]
    rw [h a (mem_product.mp hm).1 b (mem_product.mp hm).2 e,neg_add_cancel]
  · rintro ⟨a,b⟩ _ hn e
    have : b = a := congrArg Prod.fst e
    subst b
    exact hn (show g a a = 0 by simp [g])
  · intro z hm
    exact mem_product.mpr ⟨(mem_product.mp hm).2,(mem_product.mp hm).1⟩
  · intro z _
    rfl

theorem squared (B : Finset V) (x : Finset V → A) (s : Finset V) : d B (d B x) s = 0 := by
  let f (v w : V) := (F1.sign s v * F1.sign (s.erase v) w) • x ((s.erase v).erase w)
  have h (v) (hv : v ∈ s \ B) :
      F1.sign s v • d B x (s.erase v) = ∑ w ∈ (s \ B).erase v, f v w := by
    have he : s.erase v \ B = (s \ B).erase v := by ext w; simp [and_assoc]
    simp only [d,he,smul_sum,smul_smul,f]
  rw [d,sum_congr rfl h]
  apply paired
  intro v hv w hw hne
  have he : (s.erase v).erase w = (s.erase w).erase v := by ext z; simp [and_left_comm]
  unfold f
  rw [he,sign_erase_swap s v w (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1 hne,neg_smul]

theorem mixed (hv : v ∉ s) {w : V} (hw : w ∈ s) :
    F1.sign s w * F1.sign (s.erase w) v =
      -(F1.sign s v * F1.sign (insert v s) w) := by
  have hn : v ≠ w := fun e ↦ hv (e ▸ hw)
  rcases lt_or_gt_of_ne hn with h | h
  · rw [sign_insert_of_lt s hv h,sign_erase_of_not_lt s hw (not_lt.2 h.le)]
    ring
  rw [sign_insert_of_not_lt s (not_lt.2 h.le),sign_erase_of_lt s hw h]
  ring

theorem contract_at (v : V) (x : Finset V → A) (s : Finset V) :
    contract v x s = if v ∈ s then 0 else F1.sign s v • x (insert v s) := rfl

theorem d_at (B : Finset V) (x : Finset V → A) (s : Finset V) :
    d B x s = ∑ w ∈ s \ B, F1.sign s w • x (s.erase w) := rfl

theorem contracts (hv : v ∉ B) (x : Finset V → A) (s : Finset V) :
    d B (contract v x) s + contract v (d B x) s = x s := by
  by_cases hs : v ∈ s
  · rw [contract_at v (d B x),ite_eq_left hs,add_zero,d,
      sum_eq_single_of_mem v (mem_sdiff.mpr ⟨hs,hv⟩)]
    · rw [contract,ite_eq_right (notMem_erase _ _),insert_erase hs,
        sign_erase_of_not_lt s hs (lt_irrefl v),smul_smul,Chain.sign_mul_self,one_smul]
    intro w _ hw
    rw [contract,ite_eq_left (mem_erase.mpr ⟨hw.symm,hs⟩),smul_zero]
  have he : insert v s \ B = insert v (s \ B) := by
    ext z
    by_cases e : z = v
    · simp [e,hv]
    simp [e]
  have hn : v ∉ s \ B := fun h ↦ hs (mem_sdiff.mp h).1
  rw [contract_at v (d B x),ite_eq_right hs,d_at B x,he,sum_insert hn,
    sign_insert_self,erase_insert hs,smul_add,smul_smul,Chain.sign_mul_self,one_smul,
    add_left_comm,add_eq_left,d,smul_sum,← sum_add_distrib]
  apply sum_eq_zero
  intro w hw
  have hw' := (mem_sdiff.mp hw).1
  have neq : v ≠ w := fun e ↦ hs (e ▸ hw')
  have hn' : v ∉ s.erase w := fun h ↦ hs (mem_erase.mp h).2
  rw [contract,ite_eq_right hn',erase_insert_of_ne neq,smul_smul,smul_smul,
    mixed hs hw',neg_smul,neg_add_cancel]

theorem strict (h : B ⊂ t) (x : Finset V → A) (hx : ∀ s, Allowed B t s → d B x s = 0) :
    ∃ y : Finset V → A, ∀ s, Allowed B t s → d B y s = x s := by
  obtain ⟨v,hv,hb⟩ := exists_of_ssubset h
  refine ⟨contract v x,fun s hs ↦ ?_⟩
  have hz := hx (insert v s) ⟨hs.1.trans (subset_insert _ _),insert_subset hv hs.2⟩
  have hh := contracts hb x s
  rw [contract_at v (d B x),hz,smul_zero,ite_self,add_zero] at hh
  exact hh

theorem diagonal (x : Finset V → A) (hs : Allowed t t s) : s = t ∧ d t x s = 0 := by
  have e := Subset.antisymm hs.2 hs.1
  exact ⟨e,by simp [e,d]⟩

theorem impossible_interval (h : ¬ B ⊆ t) : ¬ Allowed B t s := fun hs ↦ h (hs.1.trans hs.2)

set_option pp.fullNames true
end B7Strand
end

section

noncomputable section
open Finset
open scoped Classical
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {T : Finset (Finset V)} {B t s : Finset V}
  {x : Finset V → Finset V → A} {i j : ℕ}

abbrev Table (V A : Type*) := Finset V → Finset V → A

def Good (T : Finset (Finset V)) (B : Finset V) (i j : ℕ) (t s : Finset V) :=
  t ∈ T ∧ Allowed B t s ∧ s.card = i ∧ t.card = j

def cell (T : Finset (Finset V)) (B : Finset V) (i j : ℕ) (x : Table V A) :=
  ∀ t s, ¬ Good T B i j t s → x t s = 0

theorem cell_add {y : Table V A} (hx : cell T B i j x) (hy : cell T B i j y) :
    cell T B i j (x + y) := by
  intro t s h
  rw [Pi.add_apply,Pi.add_apply,hx t s h,hy t s h,add_zero]

def horizontal (T : Finset (Finset V)) (B : Finset V) :
    Table V A →+ Table V A where
  toFun z t s := if t ∈ T ∧ Allowed B t s then d B (z t) s else 0
  map_zero' := by funext t s; simp [d]
  map_add' := by
    intro x y
    funext t s
    by_cases h : t ∈ T ∧ Allowed B t s
    · simp [h,d,smul_add,sum_add_distrib]
    simp [h]

theorem h_apply (T : Finset (Finset V)) (B : Finset V) (z : Table V A)
    (t s : Finset V) : horizontal T B z t s =
      if t ∈ T ∧ Allowed B t s then d B (z t) s else 0 := rfl

theorem h_square (T : Finset (Finset V)) (B : Finset V) (x : Table V A) :
    horizontal T B (horizontal T B x) = 0 := by
  funext t s
  rw [h_apply]
  split
  · rename_i hs
    have h (a) (ha : Allowed B t a) : horizontal T B x t a = d B (x t) a := by
      rw [h_apply,ite_eq_left ⟨hs.1,ha⟩]
    exact (local_d h hs.2).trans (squared B (x t) s)
  rfl

theorem erase_allowed (hs : Allowed B t s) {v : V} (hv : v ∈ s \ B) :
    Allowed B t (s.erase v) := by
  refine ⟨?_,(erase_subset _ _).trans hs.2⟩
  intro w hw
  exact mem_erase.mpr ⟨fun e ↦ (mem_sdiff.mp hv).2 (e ▸ hw),hs.1 hw⟩

theorem image (hx : cell T B i j x) : cell T B (i+1) j (horizontal T B x) := by
  intro t s hn
  rw [h_apply]
  split
  · rename_i hs
    apply sum_eq_zero
    intro v hv
    have h : ¬ Good T B i j t (s.erase v) := by
      intro he
      exact hn ⟨hs.1,hs.2,(card_erase_add_one (mem_sdiff.mp hv).1).symm.trans
        (congrArg (·+1) he.2.2.1),he.2.2.2⟩
    rw [hx _ _ h,smul_zero]
  rfl

theorem primitive (hx : cell T B i j x) (hi : i < j ∨ B.card < j) (hz : horizontal T B x = 0)
    (t : Finset V) : ∃ y : Finset V → A, ∀ s, Allowed B t s → d B y s = x t s := by
  by_cases ht : t ∈ T
  · by_cases hbt : B ⊂ t
    · apply strict hbt
      intro s hs
      have hh := congrFun (congrFun hz t) s
      rw [h_apply,ite_eq_left ⟨ht,hs⟩] at hh
      exact hh
    refine ⟨0,fun s hs ↦ ?_⟩
    have he : B = t := Subset.antisymm (hs.1.trans hs.2)
      (by by_contra hn; exact hbt ⟨hs.1.trans hs.2,hn⟩)
    have es : s = t := Subset.antisymm hs.2 (he ▸ hs.1)
    have hn : ¬ Good T B i j t s := by
      intro hh
      have h1 := hh.2.2.1
      have h2 := hh.2.2.2
      have h3 : B.card = t.card := congrArg card he
      rw [es] at h1
      omega
    rw [hx _ _ hn]
    simp [d]
  refine ⟨0,fun s _ ↦ ?_⟩
  rw [hx _ _ (fun h ↦ ht h.1)]
  simp [d]

theorem exact_rows (hx : cell T B (i+1) j x) (hi : i+1 < j ∨ B.card < j) (hz : horizontal T B x = 0) :
    ∃ y, cell T B i j y ∧ horizontal T B y = x := by
  choose z hz' using primitive hx hi hz
  let y : Table V A := fun t s ↦ if Good T B i j t s then z t s else 0
  have hy : cell T B i j y := fun _ _ h ↦ ite_eq_right h
  refine ⟨y,hy,?_⟩
  funext t s
  by_cases hs : Good T B (i+1) j t s
  · rw [h_apply,ite_eq_left ⟨hs.1,hs.2.1⟩,← hz' t s hs.2.1]
    apply sum_congr rfl
    intro v hv
    have he : Good T B i j t (s.erase v) := by
      have hc := card_erase_add_one (mem_sdiff.mp hv).1
      have hm := hs.2.2.1
      exact ⟨hs.1,erase_allowed hs.2.1 hv,by omega,hs.2.2.2⟩
    rw [show y t (s.erase v) = z t (s.erase v) from ite_eq_left he]
  rw [image hy _ _ hs,hx _ _ hs]

theorem first_column (hx : cell T B 0 j x) (hi : 0 < j) (hz : horizontal T B x = 0) :
    x = 0 := by
  funext t s
  by_cases hs : Good T B 0 j t s
  · obtain ⟨y,hy⟩ := primitive hx (Or.inl hi) hz t
    rw [← hy s hs.2.1]
    simp [d,card_eq_zero.mp hs.2.2.1]
  exact hx _ _ hs

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open Finset
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {T : Finset (Finset V)} {B : Finset V} {D : ℕ}

structure Column (T : Finset (Finset V)) (B : Finset V) (D : ℕ)
    (v : Table V A →+ Table V A) : Prop where
  square : ∀ x, v (v x) = 0
  anti : ∀ x, v (horizontal T B x) = -horizontal T B (v x)
  lower : ∀ {i j x}, cell T B i (j+1) x → cell T B i j (v x)
  exact : ∀ {i j x}, j < D → cell T B i j x → v x = 0 →
    ∃ y, cell T B i (j+1) y ∧ v y = x

variable {v : Table V A →+ Table V A} (c : Column T B D v)
include c

theorem fill {i j : ℕ} {x : Table V A} (hi : i+1 < j) (hj : j ≤ D)
    (hx : cell T B (i+1) j x) (hv : v x = 0) (hh : horizontal T B x = 0) :
    ∃ y, cell T B i j y ∧ v y = 0 ∧ horizontal T B y = x := by
  induction i generalizing j x with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨y,hy,he⟩ := exact_rows hx (Or.inl hi) hh
      refine ⟨y,hy,first_column (c.lower hy) (by omega) ?_,he⟩
      have h := c.anti y
      rw [he,hv] at h
      exact neg_eq_zero.mp h.symm
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨y,hy,he⟩ := exact_rows hx (Or.inl hi) hh
      have h := c.anti y
      rw [he,hv] at h
      obtain ⟨u,hu,huv,huh⟩ := ih (j := j) (by omega) (by omega)
        (c.lower hy) (c.square y) (neg_eq_zero.mp h.symm)
      obtain ⟨z,hz,hzv⟩ := c.exact (by omega) hu huv
      refine ⟨y + horizontal T B z,cell_add hy (image hz),?_,?_⟩
      · rw [map_add,c.anti,hzv,huh,add_neg_cancel]
      rw [map_add,h_square,he,add_zero]

theorem positive {i : ℕ} {x : Table V A} (hi : i+1 < D)
    (hx : cell T B (i+1) D x) (hv : v x = 0) (hh : horizontal T B x = 0) :
    ∃ y, cell T B i D y ∧ v y = 0 ∧ horizontal T B y = x :=
  fill c hi le_rfl hx hv hh

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open Finset
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {T : Finset (Finset V)} {B : Finset V} {D i : ℕ}
  {x : Table V A} {v : Table V A →+ Table V A}

def mass (T : Finset (Finset V)) (x : Table V A) : A := ∑ t ∈ T, x t t

def Edge (T : Finset (Finset V)) (B : Finset V) (v : Table V A →+ Table V A) : Prop :=
  ∀ {j x}, cell T B j (j+1) x → ∀ s ∈ T,
    v x s s = (-1:ℤ)^j • ∑ t ∈ T, ∑ w ∈ t,
      if t.erase w = s then F1.sign t w • x t s else 0

theorem diag_h (hx : cell T B i (i+1) x) {t : Finset V} (ht : t ∈ T) :
    horizontal T B x t t = ∑ w ∈ t, F1.sign t w • x t (t.erase w) := by
  rw [h_apply]
  split
  · rename_i hs
    apply sum_subset (sdiff_subset)
    intro w hw hn
    have h0 : ¬ Good T B i (i+1) t (t.erase w) := by
      intro he
      exact hn (mem_sdiff.mpr ⟨hw,fun hb ↦ notMem_erase w t (he.2.1.1 hb)⟩)
    rw [hx _ _ h0,smul_zero]
  rename_i hs
  symm
  apply sum_eq_zero
  intro w _
  have h0 : ¬ Good T B i (i+1) t (t.erase w) := by
    intro he
    exact hs ⟨ht,he.2.1.1.trans (erase_subset _ _),Subset.rfl⟩
  rw [hx _ _ h0,smul_zero]

variable (hT : ∀ t ∈ T, ∀ s, s ⊆ t → s ∈ T) (e : Edge T B v)
include hT e in
theorem transfer_mass (hx : cell T B i (i+1) x) :
    mass T (v x) = (-1:ℤ)^i • mass T (horizontal T B x) := by
  unfold mass
  rw [sum_congr rfl (e hx),← smul_sum,sum_comm]
  apply congrArg ((-1:ℤ)^i • ·)
  apply sum_congr rfl
  intro t ht
  rw [diag_h hx ht,sum_comm]
  apply sum_congr rfl
  intro w hw
  rw [sum_eq_single_of_mem (t.erase w) (hT _ ht _ (erase_subset _ _)),ite_eq_left rfl]
  intro s _ hn
  exact ite_eq_right hn.symm

theorem small (hi : i ≤ B.card) (hx : cell T B i i x) (h : mass T x = 0) : x = 0 := by
  have same (t s : Finset V) (hs : Good T B i i t s) : B = t ∧ B = s :=
    ⟨eq_of_subset_of_card_le (hs.2.1.1.trans hs.2.1.2) (hs.2.2.2.le.trans hi),
      eq_of_subset_of_card_le hs.2.1.1 (hs.2.2.1.le.trans hi)⟩
  funext t s
  by_cases hs : Good T B i i t s
  · obtain ⟨ht,he⟩ := same t s hs
    have hst : s = t := he.symm.trans ht
    rw [hst]
    rw [mass,sum_eq_single_of_mem t hs.1] at h
    · exact h
    intro u _ hn
    exact hx u u fun h' ↦ hn ((same u u h').1.symm.trans ht)
  exact hx _ _ hs

theorem diag_closed (hx : cell T B i i x) : horizontal T B x = 0 := by
  funext t s
  apply image hx
  intro he
  have : s.card ≤ t.card := card_le_card he.2.1.2
  rw [he.2.2.1,he.2.2.2] at this
  omega

include hT e in
theorem last (c : Column T B D v) (hi : i+1 ≤ D) (hx : cell T B (i+1) (i+1) x)
    (hv : v x = 0) (hm : mass T x = 0) :
    ∃ y, cell T B i (i+1) y ∧ v y = 0 ∧ horizontal T B y = x := by
  induction i generalizing x with
  | zero =>
    by_cases h : B.card < 1
    · obtain ⟨y,hy,he⟩ := exact_rows hx (Or.inr h) (diag_closed hx)
      have hz := transfer_mass hT e hy
      rw [he,hm,smul_zero] at hz
      exact ⟨y,hy,small (Nat.zero_le _) (c.lower hy) hz,he⟩
    have hh := small (le_of_not_gt h) hx hm
    exact ⟨0,fun _ _ _ ↦ rfl,map_zero _,(map_zero _).trans hh.symm⟩
  | succ i ih =>
    by_cases h : B.card < i+1+1
    · obtain ⟨y,hy,he⟩ := exact_rows hx (Or.inr h) (diag_closed hx)
      have hz := transfer_mass hT e hy
      rw [he,hm,smul_zero] at hz
      obtain ⟨u,hu,huv,huh⟩ := ih (by omega) (c.lower hy) (c.square y) hz
      obtain ⟨z,ha,hb⟩ := c.exact (by omega) hu huv
      refine ⟨y + horizontal T B z,cell_add hy (image ha),?_,?_⟩
      · rw [map_add,c.anti,hb,huh,add_neg_cancel]
      rw [map_add,h_square,he,add_zero]
    have hh := small (le_of_not_gt h) hx hm
    exact ⟨0,fun _ _ _ ↦ rfl,map_zero _,(map_zero _).trans hh.symm⟩

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open Finset F1.Chain
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {T : Finset (Finset V)} {t : Finset V}
def entry (u t : Finset V) : ℤ :=
  ∑ w ∈ u, if u.erase w = t then F1.sign u w else 0

def coface (T : Finset (Finset V)) (t : Finset V) : (Finset V → A) →+ A where
  toFun x := ∑ u ∈ T, entry u t • x u
  map_zero' := by simp
  map_add' := by intros; simp [smul_add,sum_add_distrib]

theorem coface_apply (T : Finset (Finset V)) (t : Finset V) (x : Finset V → A) :
    coface T t x = ∑ u ∈ T, ∑ w ∈ u,
      if u.erase w = t then F1.sign u w • x u else 0 := by
  change ∑ u ∈ T, entry u t • x u = _
  simp [entry,sum_smul,ite_smul]

theorem coface_congr {x y : Finset V → A} (h : ∀ u ∈ T, t ⊆ u → x u = y u) :
    coface T t x = coface T t y := by
  rw [coface_apply,coface_apply]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro w hw
  by_cases he : u.erase w = t
  · rw [h u hu (he ▸ erase_subset _ _)]
  rw [ite_eq_right he,ite_eq_right he]

variable (hT : ∀ t ∈ T, ∀ s, s ⊆ t → s ∈ T)
include hT

theorem reorder (f : Finset V → ℤ) (x : Finset V → A) :
    ∑ t ∈ T, f t • coface T t x =
      ∑ u ∈ T, ∑ w ∈ u, (f (u.erase w) * F1.sign u w) • x u := by
  simp_rw [coface_apply,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  rw [sum_eq_single_of_mem (u.erase w) (hT _ hu _ (erase_subset _ _)),
    ite_eq_left rfl,smul_smul]
  intro t _ hn
  rw [ite_eq_right hn.symm,smul_zero]

theorem coface_sq (x : Finset V → A) (t : Finset V) :
    coface T t (fun s ↦ coface T s x) = 0 := by
  change ∑ s ∈ T, entry s t • coface T s x = 0
  rw [reorder hT (fun s ↦ entry s t) x]
  apply sum_eq_zero
  intro u hu
  simp only [entry,sum_mul,sum_smul]
  apply paired
  intro v hv w hw hn
  have he : (u.erase v).erase w = (u.erase w).erase v := by ext z; simp [and_left_comm]
  rw [he]
  by_cases h : (u.erase w).erase v = t
  · rw [ite_eq_left h,ite_eq_left h,mul_comm _ (F1.sign u v),mul_comm _ (F1.sign u w),
      sign_erase_swap u v w hv hw hn,neg_smul]
  simp [h]

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open Finset
open scoped Classical
namespace B7Strand
variable {V A : Type*} [LinearOrder V] [AddCommGroup A]
  {T : Finset (Finset V)} {B t s : Finset V}
  {x : Table V A} {D i j : ℕ}

def vertical (T : Finset (Finset V)) (B : Finset V) :
    Table V A →+ Table V A where
  toFun z t s := if t ∈ T ∧ Allowed B t s then
    (-1:ℤ)^s.card • coface T t (fun u ↦ z u s) else 0
  map_zero' := by
    funext t s
    have he : (fun u : Finset V ↦ (0 : Table V A) u s) = 0 := rfl
    simp only [he,map_zero,smul_zero,ite_self]
    rfl
  map_add' := by
    intro y z
    funext t s
    have he : (fun u ↦ (y + z) u s) = (fun u ↦ y u s) + (fun u ↦ z u s) := rfl
    simp only [he,map_add,smul_add]
    simp only [Pi.add_apply]
    split <;> simp

theorem v_apply (T : Finset (Finset V)) (B : Finset V) (z : Table V A)
    (t s : Finset V) : vertical T B z t s =
      if t ∈ T ∧ Allowed B t s then
        (-1:ℤ)^s.card • coface T t (fun u ↦ z u s) else 0 := rfl

theorem lower (hx : cell T B i (j+1) x) : cell T B i j (vertical T B x) := by
  intro t s hn
  rw [v_apply]
  split
  · rename_i hs
    suffices h : coface T t (fun u ↦ x u s) = 0 by rw [h,smul_zero]
    rw [coface_apply]
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro w hw
    split
    · rename_i he
      have h0 : ¬ Good T B i (j+1) u s := by
        intro hg
        have hc := card_erase_add_one hw
        rw [he,hg.2.2.2] at hc
        exact hn ⟨hs.1,hs.2,hg.2.2.1,by omega⟩
      rw [hx _ _ h0,smul_zero]
    rfl
  rfl

theorem v_square (hT : ∀ t ∈ T, ∀ s, s ⊆ t → s ∈ T) (B : Finset V) (x : Table V A) :
    vertical T B (vertical T B x) = 0 := by
  funext t s
  rw [v_apply]
  split
  · rename_i hs
    have he : coface T t (fun u ↦ vertical T B x u s) =
        coface T t ((-1:ℤ)^s.card • (fun u ↦ coface T u (fun a ↦ x a s))) := by
      apply coface_congr
      intro u hu htu
      rw [v_apply,ite_eq_left ⟨hu,hs.2.1,hs.2.2.trans htu⟩]
      rfl
    rw [he,map_zsmul,coface_sq hT,smul_zero,smul_zero]
    rfl
  rfl

theorem anti (T : Finset (Finset V)) (B : Finset V) (x : Table V A) :
    vertical T B (horizontal T B x) = -horizontal T B (vertical T B x) := by
  funext t s
  rw [v_apply,Pi.neg_apply,Pi.neg_apply,h_apply]
  split
  · rename_i hs
    have he : coface T t (fun u ↦ horizontal T B x u s) =
        coface T t (∑ w ∈ s \ B, F1.sign s w • (fun u ↦ x u (s.erase w))) := by
      apply coface_congr
      intro u hu htu
      rw [h_apply,ite_eq_left ⟨hu,hs.2.1,hs.2.2.trans htu⟩]
      simp only [d,Finset.sum_apply,Pi.smul_apply]
    rw [he,map_sum,smul_sum,d,← sum_neg_distrib]
    apply sum_congr rfl
    intro w hw
    have hc := card_erase_add_one (mem_sdiff.mp hw).1
    rw [v_apply,ite_eq_left ⟨hs.1,erase_allowed hs.2 hw⟩,map_zsmul,
      ← hc,pow_succ,mul_neg_one,neg_smul,smul_comm]
  exact (neg_zero).symm

theorem edge (T : Finset (Finset V)) (B : Finset V) :
    Edge T B (vertical T B : Table V A →+ Table V A) := by
  intro i z hz s hs
  rw [v_apply,← coface_apply T s (fun t ↦ z t s)]
  by_cases h : B ⊆ s ∧ s.card = i
  · rw [ite_eq_left ⟨hs,h.1,Subset.rfl⟩,h.2]
  have he : (fun t ↦ z t s) = 0 := by
    funext t
    exact hz t s (fun hg ↦ h ⟨hg.2.1.1,hg.2.2.1⟩)
  rw [he,map_zero,smul_zero,smul_zero,ite_self]

def BelowTop (T : Finset (Finset V)) (B : Finset V) (D : ℕ) (A : Type*) [AddCommGroup A] :=
  ∀ {i j} {x : Table V A}, j < D → cell T B i j x → vertical T B x = 0 →
    ∃ y, cell T B i (j+1) y ∧ vertical T B y = x

variable (hT : ∀ t ∈ T, ∀ s, s ⊆ t → s ∈ T) (hc : BelowTop T B D A)
include hT hc

theorem columns : Column T B D (vertical T B : Table V A →+ Table V A) where
  square := v_square hT B
  anti := anti T B
  lower := lower
  exact := hc

theorem strand (hi : i+1 < D) (hx : cell T B (i+1) D x)
    (hv : vertical T B x = 0) (hh : horizontal T B x = 0) :
    ∃ y, cell T B i D y ∧ vertical T B y = 0 ∧ horizontal T B y = x :=
  positive (columns hT hc) hi hx hv hh

theorem augmentation_kernel (he : i+1 = D) (hx : cell T B (i+1) (i+1) x)
    (hv : vertical T B x = 0) (hm : mass T x = 0) :
    ∃ y, cell T B i (i+1) y ∧ vertical T B y = 0 ∧ horizontal T B y = x :=
  last hT (edge T B) (columns hT hc) he.le hx hv hm

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open Finset F1 B7Rel B7Tate
open scoped Classical
namespace B7Strand
set_option maxHeartbeats 1200000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {B s : Finset V} {x : Table V k} {i j : ℕ} {p q : ℤ}

def read (T : Finset (Finset V)) (x : Table V k) (s : Finset V) (p : ℤ) :
    B7Exact.C T s p := fun t ↦ x t.val.val s

theorem signs (n : ℕ) (x : k) : (-1:ℤ)^n • x = x := by
  rw [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,show -(1:k) = 1 by decide,
    one_pow,one_mul]

theorem deletion {t u : Finset V} (hc : t.card + 1 = u.card) (x : k) :
    (∑ w ∈ u, if u.erase w = t then F1.sign u w • x else 0) =
      if t ⊆ u then x else 0 := by
  by_cases h : t ⊆ u
  · obtain ⟨w,hw,he⟩ := exists_eq_insert_iff.mpr ⟨h,hc⟩
    have hm : w ∈ u := he ▸ mem_insert_self _ _
    have hh : u.erase w = t := by rw [← he,erase_insert hw]
    rw [ite_eq_left h,sum_eq_single_of_mem w hm,ite_eq_left hh,zsmul_eq_mul,
      B7Rows.sign,one_mul]
    intro z hz hn
    exact ite_eq_right (fun e ↦ hn (erase_injOn u hz hm (e.trans hh.symm)))
  rw [ite_eq_right h]
  exact sum_eq_zero fun z _ ↦ ite_eq_right (fun (e : u.erase z = t) ↦ h (e ▸ erase_subset z u))

theorem read_vertical (hx : cell T B i j x) (hs : B ⊆ s)
    (hj : (j:ℤ) = p+1) (hp : p = q+1) (t : I T s q) :
    vertical T B x t.val.val s = B7Exact.rows T s p q (read T x s p) t := by
  have ht := (mem_filter.mp t.val.property).2
  rw [v_apply,ite_eq_left ⟨(mem_filter.mp t.val.property).1,hs,t.property⟩,signs,
    coface_apply,B7Exact.rows_apply]
  let U := T.filter (fun u ↦ s ⊆ u ∧ u.card = j)
  let f (u : Finset V) := ∑ w ∈ u, if u.erase w = t.val.val then F1.sign u w • x u s else 0
  have hsum : ∑ u ∈ U, f u = ∑ u ∈ T, f u := by
    apply sum_subset (filter_subset _ _)
    intro u hu hn
    have he : x u s = 0 := hx _ _ fun h ↦ hn (mem_filter.mpr ⟨hu,h.2.1.2,h.2.2.2⟩)
    simp [f,he]
  change ∑ u ∈ T, f u = _
  rw [← hsum]
  symm
  refine sum_bij (fun u _ ↦ u.val.val) ?_ ?_ ?_ ?_
  · intro u _
    have hm := mem_filter.mp u.val.property
    exact mem_filter.mpr ⟨hm.1,u.property,by have := hm.2; omega⟩
  · intro a _ b _ h
    exact Subtype.ext (Subtype.ext h)
  · intro u hu
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hu
    exact ⟨⟨⟨u,mem_filter.mpr ⟨h1,by omega⟩⟩,h2⟩,mem_univ _,rfl⟩
  · intro u _
    have h := (mem_filter.mp u.val.property).2
    exact (deletion (t := t.val.val) (u := u.val.val) (by omega) (x _ s)).symm

theorem binary (hT : IsComplex T)
    (hl : ∀ s ∈ T, IsComplex (link T s) ∧ B7Exact.Below T s (dim T)) (B : Finset V) :
    BelowTop T B (T.sup card) k := by
  intro i j x hj hx hv
  let l : ℤ := (j:ℤ)-1
  have hp : l < dim T := by unfold l dim; omega
  have hget (s : Finset V) : ∃ y : B7Exact.C T s (l+1),
      s ∈ T → B ⊆ s → B7Exact.rows T s (l+1) l y = read T x s l := by
    by_cases h : s ∈ T ∧ B ⊆ s
    · obtain ⟨hL,hz⟩ := hl s h.1
      have hr : B7Exact.rows T s l (l-1) (read T x s l) = 0 := by
        funext t
        rw [← read_vertical hx h.2 (by unfold l; omega) (by omega) t,hv]
        rfl
      obtain ⟨y,hy⟩ := B7Exact.fill hT hL hz hp _ hr
      exact ⟨y,fun _ _ ↦ hy⟩
    exact ⟨0,fun hs hb ↦ (h ⟨hs,hb⟩).elim⟩
  choose y hy using hget
  let z : Table V k := fun t s ↦ if h : Good T B i (j+1) t s then
    y s ⟨⟨t,mem_filter.mpr ⟨h.1,by have := h.2.2.2; unfold l; omega⟩⟩,h.2.1.2⟩ else 0
  have hz : cell T B i (j+1) z := fun _ _ h ↦ dite_eq_right h
  refine ⟨z,hz,?_⟩
  funext t s
  by_cases h : Good T B i j t s
  · have ht : t ∈ faces T l := mem_filter.mpr ⟨h.1,by have := h.2.2.2; unfold l; omega⟩
    let u : I T s l := ⟨⟨t,ht⟩,h.2.1.2⟩
    have he : read T z s (l+1) = y s := by
      funext a
      obtain ⟨ha,hc⟩ := mem_filter.mp a.val.property
      have hg : Good T B i (j+1) a.val.val s :=
        ⟨ha,⟨h.2.1.1,a.property⟩,h.2.2.1,by unfold l at hc; omega⟩
      change z a.val.val s = _
      unfold z
      rw [dite_eq_left hg]
    exact (read_vertical hz h.2.1.1 (p := l+1) (by unfold l; omega) rfl u).trans
      (by rw [he,hy s (hT.2 t h.1 s h.2.1.2) h.2.1.1]; rfl)
  rw [lower hz _ _ h,hx _ _ h]

set_option pp.fullNames true
end B7Strand
end
end

section

noncomputable section
open F1 Finset F16 F18 B7Strand B7Tate
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
namespace B7Orbit
variable {Q : CoxFactor} {F : Refl} {w : Q.G}
  {B : Finset (AtomOf (CPFVtx Q.B))} {i : ℕ}
  {x : Table (AtomOf (CPFVtx Q.B)) k}

theorem tables (Q : CoxFactor) (F : Refl) (w : Q.G) (B : Finset (AtomOf (CPFVtx Q.B))) :
    IsComplex (orbit Q F w) ∧ BelowTop (orbit Q F w) B ((orbit Q F w).sup card) k := by
  have hs : SHL.Shellable (orbit Q F w) :=
    ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  have hc := (SHCM.unitProof_SHCM.{0,0}.2.1 _ _ hs).1
  refine ⟨hc,B7Strand.binary hc ?_ B⟩
  intro s h
  obtain ⟨_,hl,_,hz⟩ := link_data hs h
  exact ⟨hl,fun m hm ↦ hz m (ne_of_lt hm)⟩

theorem strand_exact (hi : i+1 < (orbit Q F w).sup card)
    (hx : cell (orbit Q F w) B (i+1) ((orbit Q F w).sup card) x)
    (hv : vertical (orbit Q F w) B x = 0) (hh : horizontal (orbit Q F w) B x = 0) :
    ∃ y, cell (orbit Q F w) B i ((orbit Q F w).sup card) y ∧
      vertical (orbit Q F w) B y = 0 ∧ horizontal (orbit Q F w) B y = x :=
  strand (tables Q F w B).1.2 (tables Q F w B).2 hi hx hv hh

theorem last_exact (hi : i+1 = (orbit Q F w).sup card)
    (hx : cell (orbit Q F w) B (i+1) (i+1) x)
    (hv : vertical (orbit Q F w) B x = 0) (hm : mass (orbit Q F w) x = 0) :
    ∃ y, cell (orbit Q F w) B i (i+1) y ∧ vertical (orbit Q F w) B y = 0 ∧
      horizontal (orbit Q F w) B y = x :=
  augmentation_kernel (tables Q F w B).1.2 (tables Q F w B).2 hi hx hv hm

theorem left_edge (hi : 0 < (orbit Q F w).sup card)
    (hx : cell (orbit Q F w) B 0 ((orbit Q F w).sup card) x)
    (hh : horizontal (orbit Q F w) B x = 0) : x = 0 :=
  first_column hx hi hh

theorem rank_zero (hx : cell (orbit Q F w) B 0 0 x)
    (hm : mass (orbit Q F w) x = 0) : x = 0 :=
  small (Nat.zero_le _) hx hm

set_option pp.fullNames true
end B7Orbit
end
end

section
attribute [-instance] MvPolynomial.instModuleSelf MvPolynomial.instModule

noncomputable section
open Finset MvPolynomial
open scoped TensorProduct
namespace B7Tensor
set_option maxHeartbeats 900000
variable {R σ M N : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def extract (b : σ →₀ ℕ) : MvPolynomial σ R ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp ((lcoeff R b).rTensor M)

theorem tmul (b : σ →₀ ℕ) (p : MvPolynomial σ R) (x : M) :
    extract b (p ⊗ₜ[R] x) = p.coeff b • x := by
  rw [extract,LinearMap.comp_apply,LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe,TensorProduct.lid_tmul]
  rfl

theorem unit [DecidableEq σ] (a b : σ →₀ ℕ) (x : M) :
    extract b (monomial a 1 ⊗ₜ[R] x) = if a = b then x else 0 := by
  rw [tmul,coeff_monomial]
  split <;> simp

theorem expansion (x : MvPolynomial σ R ⊗[R] M) :
    ∃ S : Finset (σ →₀ ℕ), (∀ b, b ∉ S → extract b x = 0) ∧
      ∀ U : Finset (σ →₀ ℕ), S ⊆ U → (∑ b ∈ U, monomial b 1 ⊗ₜ[R] extract b x) = x := by
  classical
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨S,hs,hu⟩ := hx
    obtain ⟨T,ht,hv⟩ := hy
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro b hb
      rw [map_add,hs b (fun h ↦ hb (mem_union_left _ h)),
        ht b (fun h ↦ hb (mem_union_right _ h)),add_zero]
    intro U h
    simp only [map_add,TensorProduct.tmul_add,sum_add_distrib,
      hu U (subset_union_left.trans h),hv U (subset_union_right.trans h)]
  | tmul p x =>
    refine ⟨p.support, ?_, ?_⟩
    · intro b hb
      rw [tmul,notMem_support_iff.mp hb,zero_smul]
    intro U hu
    have he : (∑ b ∈ U, monomial b (p.coeff b)) = p :=
      (sum_subset hu (fun b _ hb ↦ by rw [notMem_support_iff.mp hb,monomial_zero])).symm.trans
        (as_sum p).symm
    calc
      _ = (∑ b ∈ U, monomial b (p.coeff b)) ⊗ₜ[R] x := by
        rw [TensorProduct.sum_tmul]
        apply sum_congr rfl
        intro b _
        rw [tmul,← TensorProduct.smul_tmul,smul_monomial,smul_eq_mul,mul_one]
      _ = _ := by rw [he]

theorem ext {x y : MvPolynomial σ R ⊗[R] M} (h : ∀ b, extract b x = extract b y) : x = y := by
  classical
  obtain ⟨S,_,hs⟩ := expansion x
  obtain ⟨T,_,ht⟩ := expansion y
  have he := hs (S ∪ T) subset_union_left
  simp_rw [h] at he
  exact he.symm.trans (ht _ subset_union_right)

theorem shifted (a b : σ →₀ ℕ) (x : MvPolynomial σ R ⊗[R] M) :
    extract (a+b) ((monomial a 1 : MvPolynomial σ R) • x) = extract b x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,map_add,hx,hy]
  | tmul p x =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,tmul,tmul,coeff_monomial_mul,one_mul]

theorem supported {a b : σ →₀ ℕ} (h : ¬a ≤ b) (x : MvPolynomial σ R ⊗[R] M) :
    extract b ((monomial a 1 : MvPolynomial σ R) • x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,add_zero]
  | tmul p x =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,tmul,coeff_monomial_mul',ite_eq_right h,zero_smul]

theorem through (b : σ →₀ ℕ) (f : M →ₗ[R] N) (x : MvPolynomial σ R ⊗[R] M) :
    extract b (f.baseChange (MvPolynomial σ R) x) = f (extract b x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul p x => rw [LinearMap.baseChange_tmul,tmul,tmul,map_smul]

set_option pp.fullNames true
end B7Tensor
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly B7Tensor
open scoped TensorProduct
namespace B7Grade
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]

abbrev Exp (T : Finset (Finset V)) := Vertex T →₀ ℕ

def step (T : Finset (Finset V)) (v : V) : Exp T :=
  if h : v ∈ verts T then Finsupp.single ⟨v,h⟩ 1 else 0

def shift (a : Face T) : Exp T := ∑ v ∈ verts T \ a.val, step T v

def missing (α : Exp T) : Finset V :=
  (verts T).filter fun v ↦ ∀ h : v ∈ verts T, α ⟨v,h⟩ = 0

theorem mono (a : Face T) :
    monomial T a.val = MvPolynomial.monomial (shift a) 1 := by
  rw [shift,MvPolynomial.monomial_sum_one]
  apply prod_congr rfl
  intro v hv
  have h := (mem_sdiff.mp hv).1
  rw [step,dif_pos h,variableOf,dif_pos h]
  rfl

theorem squarefree (a : Face T) (v : Vertex T) :
    shift a v = if v.val ∈ a.val then 0 else 1 := by
  rw [shift,Finsupp.finsetSum_apply]
  have hh (u) (hu : u ∈ verts T \ a.val) (hn : u ≠ v.val) : step T u v = 0 := by
    rw [step,dif_pos (mem_sdiff.mp hu).1,Finsupp.single_eq_of_ne]
    exact fun h ↦ hn (congrArg Subtype.val h.symm)
  by_cases h : v.val ∈ a.val
  · rw [ite_eq_left h]
    exact sum_eq_zero (fun u hu ↦ hh u hu (fun e ↦ (mem_sdiff.mp hu).2 (e.symm ▸ h)))
  rw [ite_eq_right h,sum_eq_single_of_mem v.val (mem_sdiff.mpr ⟨v.property,h⟩) hh,
    step,dif_pos v.property]
  exact Finsupp.single_eq_same

theorem fits (a : Face T) (α : Exp T) : shift a ≤ α ↔ missing α ⊆ a.val := by
  constructor
  · intro h v hv
    obtain ⟨hm,hz⟩ := mem_filter.mp hv
    by_contra hn
    have hh := h (⟨v,hm⟩ : Vertex T)
    rw [squarefree,ite_eq_right hn,hz hm] at hh
    omega
  intro h v
  rw [squarefree]
  split
  · exact Nat.zero_le _
  rename_i hn
  exact Nat.one_le_iff_ne_zero.mpr (fun hz ↦
    hn (h (mem_filter.mpr ⟨v.property,fun _ ↦ hz⟩)))

abbrev Values (M : Face T → Type) := ∀ a, M a

def sample (α : Exp T) : Terms M →+ Values M where
  toFun x a := extract α (monomial T a.val • x a)
  map_zero' := by funext a; simp
  map_add' := by intro x y; funext a; simp only [Pi.add_apply,smul_add,map_add]

theorem atMark (α : Exp T) (x : Terms M) (a : Face T) :
    sample α x a = extract α (monomial T a.val • x a) := rfl

theorem absent (α : Exp T) (x : Terms M) (a : Face T) (h : ¬missing α ⊆ a.val) :
    sample α x a = 0 := by
  rw [atMark,mono]
  exact supported (fun e ↦ h ((fits a α).mp e)) _

theorem cancel (a : Face T) (β : Exp T) (x : Terms M) :
    sample (shift a + β) x a = extract β (x a) := by
  rw [atMark,mono,shifted]

theorem separate {x y : Terms M} (h : ∀ α, sample α x = sample α y) : x = y := by
  funext a
  apply B7Tensor.ext
  intro β
  rw [← cancel a β x,← cancel a β y,h]

theorem finite (x : Terms M) :
    ∃ S : Finset (Exp T), ∀ α, α ∉ S → sample α x = 0 := by
  classical
  choose s hs using fun a ↦ expansion (monomial T a.val • x a)
  refine ⟨univ.biUnion s, fun α h ↦ ?_⟩
  funext a
  exact (hs a).1 α (fun e ↦ h (mem_biUnion.mpr ⟨a,mem_univ _,e⟩))

def Homogeneous (α : Exp T) (x : Terms M) := ∀ β, β ≠ α → sample β x = 0

def Fits (α : Exp T) (y : Values M) := ∀ a, ¬missing α ⊆ a.val → y a = 0

def place (α : Exp T) (y : Values M) : Terms M :=
  fun a ↦ MvPolynomial.monomial (α - shift a) 1 ⊗ₜ[k] y a

theorem sample_place (α β : Exp T) (y : Values M) (hy : Fits α y) :
    sample β (place α y) = if α = β then y else 0 := by
  funext a
  rw [atMark,mono,place]
  by_cases h : missing α ⊆ a.val
  · rw [TensorProduct.smul_tmul',smul_eq_mul,MvPolynomial.monomial_mul_monomial,
      one_mul,add_tsub_cancel_of_le ((fits a α).mpr h),B7Tensor.unit]
    split <;> rfl
  rw [hy a h,TensorProduct.tmul_zero,smul_zero,map_zero]
  split
  · exact (hy a h).symm
  rfl

theorem here (α : Exp T) (y : Values M) (hy : Fits α y) :
    sample α (place α y) = y := by rw [sample_place α α y hy,ite_eq_left rfl]

theorem pure_degree (α : Exp T) (y : Values M) (hy : Fits α y) :
    Homogeneous α (place α y) := by
  intro β hn
  rw [sample_place α β y hy,ite_eq_right (Ne.symm hn)]

theorem homogeneous_ext {α : Exp T} {x y : Terms M} (hx : Homogeneous α x)
    (hy : Homogeneous α y) (h : sample α x = sample α y) : x = y := by
  apply separate
  intro β
  rcases eq_or_ne β α with e|e
  · exact e.symm ▸ h
  rw [hx β e,hy β e]

theorem recover {α : Exp T} {x : Terms M} (h : Homogeneous α x) :
    place α (sample α x) = x :=
  homogeneous_ext (pure_degree α _ (absent α x)) h (here α _ (absent α x))

theorem decompose (x : Terms M) : ∃ S : Finset (Exp T),
    (∑ α ∈ S, place α (sample α x)) = x := by
  obtain ⟨S,hs⟩ := finite x
  refine ⟨S, separate ?_⟩
  intro β
  rw [map_sum]
  by_cases h : β ∈ S
  · rw [sum_eq_single_of_mem β h,here β _ (absent β x)]
    intro α _ hn
    exact pure_degree α _ (absent α x) β hn.symm
  rw [hs β h]
  exact sum_eq_zero fun α hα ↦ pure_degree α _ (absent α x) β (ne_of_mem_of_not_mem hα h).symm

set_option pp.fullNames true
end B7Grade
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly
open scoped TensorProduct Pointwise
namespace B7Grade
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]

theorem contained (a : Face T) : a.val ⊆ verts T :=
  fun _ hv ↦ mem_biUnion.mpr ⟨_,a.property,hv⟩

theorem total (a : Face T) :
    (shift a).degree = (verts T).card - T.sup card + degree a := by
  have h : T.sup card ≤ (verts T).card :=
    Finset.sup_le fun s hs ↦ card_le_card (contained (T := T) ⟨s,hs⟩)
  have ha : a.val.card ≤ T.sup card := le_sup a.property
  rw [shift,map_sum]
  calc
    _ = ∑ _ ∈ verts T \ a.val, (1:ℕ) := by
      apply sum_congr rfl
      intro v hv
      rw [step,dite_eq_left (mem_sdiff.mp hv).1,Finsupp.degree_single]
    _ = _ := by
      rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (contained a)]
      unfold degree
      omega

theorem generator (a : Face T) (y : M a) :
    Homogeneous (shift a)
      (Pi.single a ((1 : B7Poly.Ring T) ⊗ₜ[k] y) : Terms M) := by
  intro β hn
  funext b
  rw [atMark]
  by_cases he : b = a
  · subst b
    rw [Pi.single_eq_same,mono,TensorProduct.smul_tmul',smul_eq_mul,mul_one,
      B7Tensor.unit,ite_eq_right (Ne.symm hn)]
    rfl
  rw [Pi.single_eq_of_ne he,smul_zero,map_zero]
  rfl

abbrev origin (T : Finset (Finset V)) : Ideal (B7Poly.Ring T) :=
  RingHom.ker (MvPolynomial.constantCoeff : B7Poly.Ring T →+* k)

def slot (M : Face T → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
    (i : ℕ) (a : Level T i) :
    (B7Poly.Ring T ⊗[k] M a.val) →ₗ[B7Poly.Ring T] Piece M i :=
  (pieceEquiv M i).symm.toLinearMap.comp
    (LinearMap.single _ (fun b : Level T i ↦ B7Poly.Ring T ⊗[k] M b.val) a)

theorem sum_slot (i : ℕ) (x : Piece M i) :
    ∑ a : Level T i, slot M i a (x.val a.val) = x := by
  apply (pieceEquiv M i).injective
  rw [map_sum]
  simp only [slot,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    LinearMap.single_apply]
  exact LinearMap.sum_single_apply (fun b : Level T i ↦ B7Poly.Ring T ⊗[k] M b.val) (pieceEquiv M i x)

theorem minimal (D : Data M) (hT : IsComplex T) (i : ℕ) :
    LinearMap.range (delta D hT i) ≤
      origin T • (⊤ : Submodule (B7Poly.Ring T) (Piece M i)) := by
  rintro _ ⟨x,rfl⟩
  have hs := sum_slot i (delta D hT i x)
  rw [← hs]
  apply Submodule.sum_mem
  intro a _
  have hh := B7Poly.positive D hT x.val a.val
  apply Submodule.smul_induction_on (p := fun u ↦ slot M i a u ∈
    origin T • (⊤ : Submodule (B7Poly.Ring T) (Piece M i))) hh
  · intro r hr y _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  intro y z hy hz
  rw [map_add]
  exact Submodule.add_mem _ hy hz

theorem all_facets (h : IsPure T) : faces T (dim T) = facets T := by
  ext s
  constructor
  · intro hs
    obtain ⟨hm,hc⟩ := mem_filter.mp hs
    unfold dim at hc
    refine mem_filter.mpr ⟨hm,fun t ht hl ↦ eq_of_subset_of_card_le hl ?_⟩
    have hh : t.card ≤ T.sup card := le_sup ht
    omega
  intro hs
  have hh := h s hs
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1,by omega⟩

theorem actual_ideal (h : IsPure T) :
    dualIdeal T = Ideal.span (Set.range (fun f : ↥(facets T) ↦ monomial T f.val)) := by
  unfold dualIdeal Fac
  rw [all_facets h]

set_option pp.fullNames true
end B7Grade
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly B7Strand
open scoped TensorProduct Classical
namespace B7Grade
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M) {α : Exp T} {x : Terms M} {i n : ℕ}

def tab : Values M →+ Table V k where
  toFun y t s :=
    if h : t ∈ faces T (dim T) ∧ s ∈ T ∧ s ⊆ t then
      readings D ⟨s,h.2.1⟩ (y ⟨s,h.2.1⟩) ⟨⟨t,h.1⟩,h.2.2⟩ else 0
  map_zero' := by funext t s; split <;> simp
  map_add' := by
    intro y z
    funext t s
    simp only [Pi.add_apply]
    split <;> simp

theorem inside (y : Values M) (a : Face T) (j : Index T a) :
    tab D y j.val.val a.val = readings D a (y a) j :=
  dite_eq_left ⟨j.val.property,a.property,j.property⟩

theorem outside (y : Values M) (t s : Finset V)
    (h : ¬(t ∈ faces T (dim T) ∧ s ∈ T ∧ s ⊆ t)) : tab D y t s = 0 :=
  dite_eq_right h

theorem column (y : Values M) (a : Face T) :
    B7Strand.read T (tab D y) a.val (dim T) = readings D a (y a) :=
  funext (inside D y a)

theorem table_cell (α : Exp T) (hx : x ∈ Piece M i) :
    cell T (missing α) (T.sup card - i) (T.sup card) (tab D (sample α x)) := by
  intro t s hn
  by_cases h : t ∈ faces T (dim T) ∧ s ∈ T ∧ s ⊆ t
  · let a : Face T := ⟨s,h.2.1⟩
    let j : Index T a := ⟨⟨t,h.1⟩,h.2.2⟩
    have he : sample α x a = 0 := by
      by_cases hm : missing α ⊆ s
      · have hc := (mem_filter.mp h.1).2
        unfold dim at hc
        have hl : s.card ≤ T.sup card := le_sup h.2.1
        have hg : degree a ≠ i := fun e ↦ hn ⟨(mem_filter.mp h.1).1,⟨hm,h.2.2⟩,
          by change T.sup card - s.card = i at e; omega,by omega⟩
        rw [atMark,hx a hg,smul_zero,map_zero]
      exact absent _ _ _ hm
    exact (inside D (sample α x) a j).trans (by rw [he,map_zero]; rfl)
  exact outside D _ _ _ h

variable (hT : IsComplex T) (ht : Tests D)

include ht in
theorem injective : Function.Injective (tab D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  funext a
  apply ht.separate a
  intro i
  rw [← zero_iff,← inside D y a i,hy]
  rfl

include hT ht in
theorem closed (α : Exp T) (hx : x ∈ Piece M i) :
    vertical T (missing α) (tab D (sample α x)) = 0 := by
  have hz := table_cell D α hx
  let y := sample α x
  funext t s
  change vertical T (missing α) (tab D y) t s = (0:k)
  by_cases h : t ∈ T ∧ Allowed (missing α) t s
  · by_cases he : t.card + 1 = T.sup card
    · let a : Face T := ⟨s,hT.2 t h.1 s h.2.2⟩
      let u : B7Rel.I T a.val (dim T - 1) :=
        ⟨⟨t,mem_filter.mpr ⟨h.1, by unfold dim; omega⟩⟩,h.2.2⟩
      have hv := read_vertical hz (s := a.val) h.2.1
        (p := dim T) (by unfold dim; omega) (by omega) u
      rw [column D y a,B7Exact.rows_apply] at hv
      exact hv.trans (ht.rows a (y a) u)
    rw [v_apply,ite_eq_left h,signs,coface_apply]
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro w hw
    split
    · rename_i e
      have hn : ¬Good T (missing α) (T.sup card-i) (T.sup card) u s := by
        intro hg
        exact he ((congrArg (fun z : Finset V ↦ z.card + 1) e.symm).trans
          ((card_erase_add_one hw).trans hg.2.2.2))
      rw [show tab D y u s = 0 from hz _ _ hn,smul_zero]
    rfl
  rw [v_apply,ite_eq_right h]

include hT ht in
theorem realize (α : Exp T) (hn : n+i = T.sup card) {z : Table V k}
    (hz : cell T (missing α) n (T.sup card) z) (hv : vertical T (missing α) z = 0) :
    ∃ y : Terms M, y ∈ Piece M i ∧ Homogeneous α y ∧ tab D (sample α y) = z := by
  have hr (a : Face T) : B7Strand.read T z a.val (dim T) ∈
      LinearMap.ker (B7Rows.row T a.val (dim T)) := by
    by_cases h : missing α ⊆ a.val
    · rw [LinearMap.mem_ker]
      funext u
      have hh := read_vertical hz h (p := dim T) (by unfold dim; omega)
        (q := dim T - 1) (by omega) u
      rw [hv] at hh
      exact hh.symm
    have he : B7Strand.read T z a.val (dim T) = 0 :=
      funext fun t ↦ hz _ _ (fun e ↦ h e.2.1.1)
    rw [he]
    exact Submodule.zero_mem _
  let e := assemble D ht
  let y : Values M := fun a ↦ (e a).symm
    ((B7Rows.equiv T a.val (dim T)).symm ⟨_,hr a⟩)
  have hy (a : Face T) : readings D a (y a) = B7Strand.read T z a.val (dim T) := by
    funext j
    rw [← forced D (commutes D ht) a (y a) j]
    change array a (e a ((e a).symm _)) j = _
    rw [LinearEquiv.apply_symm_apply]
    simp [array]
  have hzero (a : Face T) (h : ¬(missing α ⊆ a.val ∧ a.val.card = n)) : y a = 0 := by
    apply ht.separate
    intro j
    rw [← zero_iff,hy]
    exact hz _ _ (fun f ↦ h ⟨f.2.1.1,f.2.2.1⟩)
  have hf : Fits α y := fun a h ↦ hzero a (fun f ↦ h f.1)
  refine ⟨place α y,?_,pure_degree α y hf,?_⟩
  · intro a h
    have he := hzero a (fun f ↦ h (by unfold degree; have := f.2; omega))
    rw [place,he,TensorProduct.tmul_zero]
  rw [here α y hf]
  funext t s
  by_cases h : t ∈ faces T (dim T) ∧ s ∈ T ∧ s ⊆ t
  · let a : Face T := ⟨s,h.2.1⟩
    let j : Index T a := ⟨⟨t,h.1⟩,h.2.2⟩
    exact (inside D y a j).trans (congrFun (hy a) j)
  rw [outside D y t s h]
  symm
  apply hz
  intro f
  exact h ⟨mem_filter.mpr ⟨f.1,by unfold dim; have := f.2.2.2; omega⟩,
    hT.2 t f.1 s f.2.1.2,f.2.1.2⟩

set_option pp.fullNames true
end B7Grade
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly B7Strand
open scoped TensorProduct Classical
namespace B7Grade
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M) (hT : IsComplex T) (α : Exp T) (x : Terms M)

theorem step_sample (b : Face T) :
    sample α (boundary D hT x) b = ∑ v ∈ b.val,
      D.move (a := sub hT b _ (erase_subset v b.val)) (b := b) (erase_subset v b.val)
        (sample α x (sub hT b _ (erase_subset v b.val))) := by
  rw [atMark,boundary_apply,smul_sum,map_sum]
  apply sum_congr rfl
  intro v hv
  rw [smul_smul,← B7Poly.product b v hv,fromFace,← map_smul,B7Tensor.through]
  rfl

theorem homogeneous_boundary (hx : Homogeneous α x) :
    Homogeneous α (boundary D hT x) := by
  intro β hn
  funext b
  rw [step_sample,hx β hn]
  exact sum_eq_zero fun _ _ ↦ map_zero _

theorem cover (b : Face T) (j : Index T b) :
    tab D (sample α (boundary D hT x)) j.val.val b.val =
      ∑ v ∈ b.val, F1.sign b.val v • tab D (sample α x) j.val.val (b.val.erase v) := by
  rw [inside D _ b j,step_sample,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro v _
  let a := sub hT b _ (erase_subset v b.val)
  let i : Index T a := B7Rel.down (erase_subset v b.val) j
  have he (y : k) : F1.sign b.val v • y = y := by
    rw [zsmul_eq_mul,B7Rows.sign,one_mul]
  exact (restrict_readings D (a := a) (b := b) (erase_subset v b.val) (sample α x a) j).trans
    ((inside D (sample α x) a i).symm.trans (he _).symm)

include hT in
theorem horizontal_sample :
    tab D (sample α (boundary D hT x)) =
      horizontal T (missing α) (tab D (sample α x)) := by
  funext t s
  rw [h_apply]
  by_cases h : t ∈ faces T (dim T) ∧ s ∈ T ∧ s ⊆ t
  · let b : Face T := ⟨s,h.2.1⟩
    let j : Index T b := ⟨⟨t,h.1⟩,h.2.2⟩
    by_cases ha : missing α ⊆ s
    · rw [ite_eq_left ⟨(mem_filter.mp h.1).1,ha,h.2.2⟩]
      refine (cover D hT α x b j).trans ?_
      symm
      apply sum_subset sdiff_subset
      intro v hv hn
      have hm : v ∈ missing α := by
        by_contra hnv
        exact hn (mem_sdiff.mpr ⟨hv,hnv⟩)
      let a := sub hT b _ (erase_subset v b.val)
      let i : Index T a := B7Rel.down (erase_subset v b.val) j
      have he : tab D (sample α x) t (s.erase v) = 0 :=
        (inside D (sample α x) a i).trans (by
          rw [absent α x a (fun e ↦ notMem_erase v s (e hm)),map_zero]; rfl)
      rw [he,smul_zero]
    rw [ite_eq_right (fun e ↦ ha e.2.1)]
    exact (inside D _ b j).trans (by
      rw [absent α _ b ha,map_zero]; rfl)
  rw [outside D _ _ _ h]
  split
  · rename_i ha
    symm
    apply sum_eq_zero
    intro v _
    rw [outside D _ _ _ (fun e ↦ h ⟨e.1,hT.2 t ha.1 s ha.2.2,ha.2.2⟩),smul_zero]
  rfl

theorem bit_sample (a : Face T) (j : Index T a) (u : B7Poly.Ring T ⊗[k] M a) :
    (coefficient D a j u).coeff α = readings D a (B7Tensor.extract α u) j := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,MvPolynomial.coeff_add,Pi.add_apply,hu,hv]
  | tmul r y =>
    rw [B7Poly.pure,MvPolynomial.coeff_smul,B7Tensor.tmul,map_smul,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_comm]

theorem augment_sample :
    (augmentation D x).coeff α = mass T (tab D (sample α x)) := by
  rw [augment_apply,MvPolynomial.coeff_sum,mass]
  have hs : (∑ t ∈ faces T (dim T), tab D (sample α x) t t) =
      ∑ t ∈ T, tab D (sample α x) t t := by
    apply sum_subset (filter_subset _ _)
    intro t _ hn
    exact outside D _ t t (fun h ↦ hn h.1)
  rw [← hs]
  refine sum_bij (fun f _ ↦ f.val) (fun f _ ↦ f.property)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun t ht ↦ ⟨⟨t,ht⟩,mem_univ _,rfl⟩) ?_
  intro f _
  rw [← smul_eq_mul,← map_smul,bit_sample]
  exact (inside D (sample α x) (topFace f) (B7Poly.one f)).symm

theorem homogeneous_augmentation (hx : Homogeneous α x) :
    augmentation D x = MvPolynomial.monomial α (mass T (tab D (sample α x))) := by
  apply MvPolynomial.ext
  intro β
  rw [augment_sample,MvPolynomial.coeff_monomial]
  split
  · rename_i he
    rw [he]
  rename_i hn
  rw [hx β (Ne.symm hn),map_zero]
  simp [mass]

set_option pp.fullNames true
end B7Grade
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly B7Strand
namespace B7Grade
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
  (D : Data M) (hT : IsComplex T) (ht : Tests D)
  (hc : ∀ B, BelowTop T B (T.sup card) k)
  {α : Exp T} {x : Terms M} {i n : ℕ}

include hT ht hc in
theorem local_fill (α : Exp T) (hn : n+i = T.sup card) {z : Table V k}
    (hz : cell T (missing α) n (T.sup card) z) (hv : vertical T (missing α) z = 0)
    (hh : i ≠ 0 → horizontal T (missing α) z = 0) (hm : i = 0 → mass T z = 0) :
    ∃ y : Terms M, y ∈ Piece M (i+1) ∧ Homogeneous α y ∧
      tab D (sample α (boundary D hT y)) = z := by
  cases n with
  | zero =>
    have he : z = 0 := by
      by_cases hi : i = 0
      · rw [show T.sup card = 0 by omega] at hz
        exact small (Nat.zero_le _) hz (hm hi)
      exact first_column hz (by omega) (hh hi)
    exact ⟨0,Submodule.zero_mem _,fun _ _ ↦ map_zero _,by rw [map_zero,map_zero,map_zero,he]⟩
  | succ n =>
    have hp : ∃ t, cell T (missing α) n (T.sup card) t ∧
        vertical T (missing α) t = 0 ∧ horizontal T (missing α) t = z := by
      by_cases hi : i = 0
      · have he : n+1 = T.sup card := by omega
        rw [← he] at hz ⊢
        exact augmentation_kernel hT.2 (hc _) he hz hv (hm hi)
      exact strand hT.2 (hc _) (by omega) hz hv (hh hi)
    obtain ⟨t,htc,htv,hth⟩ := hp
    obtain ⟨y,hy,he,hg⟩ := realize D hT ht α (i := i+1) (by omega) htc htv
    exact ⟨y,hy,he,by rw [horizontal_sample,hg,hth]⟩

include hT ht hc in
theorem lift_degree (α : Exp T) (hx : x ∈ Piece M i)
    (hb : i ≠ 0 → boundary D hT x = 0) (ha : i = 0 → augmentation D x = 0) :
    ∃ y : Terms M, y ∈ Piece M (i+1) ∧ Homogeneous α y ∧
      boundary D hT y = place α (sample α x) := by
  by_cases hi : i ≤ T.sup card
  · have hh (he : i ≠ 0) : horizontal T (missing α) (tab D (sample α x)) = 0 := by
      rw [← horizontal_sample D hT,hb he,map_zero,map_zero]
    have hm (he : i = 0) : mass T (tab D (sample α x)) = 0 := by
      rw [← augment_sample,ha he,AddMonoidAlgebra.coeff_zero]
      rfl
    obtain ⟨y,hy,he,hg⟩ := local_fill D hT ht hc α (Nat.sub_add_cancel hi)
      (table_cell D α hx) (closed D hT ht α hx) hh hm
    refine ⟨y,hy,he,homogeneous_ext (homogeneous_boundary D hT α y he)
      (pure_degree α _ (absent α x)) ?_⟩
    rw [here α _ (absent α x)]
    exact injective D ht hg
  have he : x = 0 := by
    funext a
    exact hx a (fun e ↦ hi (e ▸ (show degree a ≤ T.sup card from Nat.sub_le _ _)))
  refine ⟨0,Submodule.zero_mem _,fun _ _ ↦ map_zero _,?_⟩
  rw [he,map_zero,map_zero]
  funext a
  simp [place]

include hT ht hc in
theorem reassemble (hx : x ∈ Piece M i)
    (hb : i ≠ 0 → boundary D hT x = 0) (ha : i = 0 → augmentation D x = 0) :
    ∃ y : Terms M, y ∈ Piece M (i+1) ∧ boundary D hT y = x := by
  obtain ⟨S,hs⟩ := decompose x
  choose y hy using fun α ↦ lift_degree D hT ht hc α hx hb ha
  refine ⟨∑ α ∈ S, y α,Submodule.sum_mem _ (fun α _ ↦ (hy α).1),?_⟩
  rw [map_sum]
  exact (sum_congr rfl (fun α _ ↦ (hy α).2.2)).trans hs

include ht hc in
theorem positive_exact (i : ℕ) :
    LinearMap.range (delta D hT (i+1)) = LinearMap.ker (delta D hT i) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (zeroComp D hT i x)
  intro x hx
  have hh : boundary D hT x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  obtain ⟨y,hy,he⟩ := reassemble D hT ht hc x.property (fun _ ↦ hh) (by omega)
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

include ht hc in
theorem last_exact :
    LinearMap.range (delta D hT 0) = LinearMap.ker (epsilon D) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (first D hT ht x)
  intro x hx
  have hh : augmentation D x.val = 0 := LinearMap.mem_ker.mp hx
  obtain ⟨y,hy,he⟩ := reassemble D hT ht hc x.property (by simp) (fun _ ↦ hh)
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

def idealAug : Piece M 0 →ₗ[B7Poly.Ring T] dualIdeal T :=
  (epsilon D).codRestrict (dualIdeal T) (fun x ↦ by
    rw [← range_epsilon D]
    exact ⟨x,rfl⟩)

theorem onto : Function.Surjective (idealAug D) := by
  intro z
  have h : z.val ∈ LinearMap.range (epsilon D) := by
    rw [range_epsilon D]
    exact z.property
  obtain ⟨x,hx⟩ := h
  exact ⟨x,Subtype.ext hx⟩

include ht hc in
theorem exact_ideal :
    LinearMap.range (delta D hT 0) = LinearMap.ker (idealAug D) := by
  rw [last_exact D hT ht hc]
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  exact ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩

set_option pp.fullNames true
end B7Grade
end
end

section

noncomputable section
open Finset F1 B7End B7Tate B7Poly
open scoped TensorProduct Pointwise
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace B7Grade

/-- `P n → ... → P 1 → P 0 → I → 0` is a finite free resolution of the ideal `I`, of length at most
`n`, and it is minimal for the ideal `m`: the image of each differential lies in `m` times its target. -/
structure IsMinimalResolution {R : Type} [CommRing R] (m I : Ideal R) (n : ℕ)
    (P : ℕ → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (d : ∀ i, P (i+1) →ₗ[R] P i) (e : P 0 →ₗ[R] I) : Prop where
  free : ∀ i, Module.Free R (P i)
  finite : ∀ i, Module.Finite R (P i)
  length : ∀ i, n < i → Subsingleton (P i)
  onto : Function.Surjective e
  exact_zero : LinearMap.range (d 0) = LinearMap.ker e
  exact_succ : ∀ i, LinearMap.range (d (i+1)) = LinearMap.ker (d i)
  minimal : ∀ i, LinearMap.range (d i) ≤ m • (⊤ : Submodule R (P i))

/-- The same resolution with the ideal written in another way. -/
theorem IsMinimalResolution.change {R : Type} [CommRing R] {m I J : Ideal R} {n : ℕ}
    {P : ℕ → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    {d : ∀ i, P (i+1) →ₗ[R] P i} {e : P 0 →ₗ[R] I} (h : IsMinimalResolution m I n P d e)
    (hj : I = J) :
    IsMinimalResolution m J n P d ((LinearEquiv.ofEq I J hj).toLinearMap.comp e) := by
  subst hj
  exact h

variable {V : Type} [LinearOrder V] {T : Finset (Finset V)}
  {M : Face T → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]

theorem finitePiece (D : Data M) (i : ℕ) : Module.Finite (B7Poly.Ring T) (Piece M i) := by
  have h (a : Face T) : Module.Finite k (M a) := by
    let e := (D.size a).some.trans (B7Rows.equiv T a.val (dim T))
    have : Finite (M a) := Finite.of_equiv _ e.symm.toEquiv
    exact Module.Finite.of_finite
  have hl : Module.Finite (B7Poly.Ring T) (LevelTerms M i) := Module.Finite.pi
  exact Module.Finite.equiv (pieceEquiv M i).symm

theorem pastEnd (i : ℕ) (hi : T.sup card < i) : Subsingleton (Piece M i) := by
  refine ⟨fun x y ↦ Subtype.ext (funext fun a ↦ ?_)⟩
  have ha : degree a ≠ i := by
    unfold degree
    omega
  rw [x.property a ha,y.property a ha]

theorem assembled (D : Data M) (hT : IsComplex T) (ht : Tests D)
    (hc : ∀ B, B7Strand.BelowTop T B (T.sup card) k) :
    IsMinimalResolution (origin T) (dualIdeal T) (T.sup card)
      (fun i ↦ Piece M i) (delta D hT) (idealAug D) where
  free := freePiece M
  finite := finitePiece D
  length := pastEnd
  onto := onto D
  exact_zero := exact_ideal D hT ht hc
  exact_succ := positive_exact D hT ht hc
  minimal := minimal D hT

/-- The part of the differential from the face `a` to the face `a` with the vertex `v` added. -/
theorem coverTerm (D : Data M) (hT : IsComplex T) {a b : Face T} {v : V} (hv : v ∉ a.val)
    (hb : b.val = insert v a.val) (h : a.val ⊆ b.val) (r : B7Poly.Ring T) (y : M a) :
    boundary D hT (Pi.single a (r ⊗ₜ[k] y)) b = (variableOf T v * r) ⊗ₜ[k] D.move h y := by
  rw [boundary_apply,sum_eq_single_of_mem v (hb ▸ mem_insert_self v _)]
  · have he : sub hT b (b.val.erase v) (erase_subset _ _) = a :=
      Subtype.ext (by change b.val.erase v = a.val; rw [hb,erase_insert hv])
    subst he
    rw [fromFace,Pi.single_eq_same,LinearMap.baseChange_tmul,TensorProduct.smul_tmul',smul_eq_mul]
  intro u hu hn
  have he : sub hT b (b.val.erase u) (erase_subset _ _) ≠ a := by
    intro e
    have e' : b.val.erase u = a.val := congrArg Subtype.val e
    exact hv (e' ▸ mem_erase.mpr ⟨hn.symm,hb ▸ mem_insert_self v _⟩)
  rw [fromFace,Pi.single_eq_of_ne he,map_zero,smul_zero]

/-- The differential has no part from `a` to `b` when `b` is not `a` with one vertex added. -/
theorem offCover (D : Data M) (hT : IsComplex T) {a b : Face T}
    (h : ∀ v ∉ a.val, b.val ≠ insert v a.val) (t : B7Poly.Ring T ⊗[k] M a) :
    boundary D hT (Pi.single a t) b = 0 := by
  rw [boundary_apply]
  apply sum_eq_zero
  intro v hv
  have he : sub hT b (b.val.erase v) (erase_subset _ _) ≠ a := by
    intro e
    have e' : b.val.erase v = a.val := congrArg Subtype.val e
    exact h v (e' ▸ notMem_erase v _) (by rw [← e',insert_erase hv])
  rw [fromFace,Pi.single_eq_of_ne he,map_zero,smul_zero]

theorem pureOf (h : LFFC2.IsPureN T (T.sup card)) : IsPure T := by
  intro s hs
  obtain ⟨hm,hc⟩ := mem_filter.mp hs
  obtain ⟨t,ht,hl,he⟩ := h.2 s hm
  rw [hc t ht hl,he]
  rfl
end B7Grade

open F16 F18 LTJ HXLTJAux B7Geo B7Actual B7Grade
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5500
namespace B7Resolution

theorem shelled (Q : CoxFactor) (F : Refl) (w : Q.G) : SHL.Shellable (T Q F w) :=
  ENDT.unitProof_ENDT.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w

theorem pure (Q : CoxFactor) (F : Refl) (w : Q.G) : IsPure (T Q F w) :=
  pureOf (B7Relative.pure_of_shelling (shelled Q F w))

/-- For `w * w = 1` the Tate quotients and the maps between them give a minimal free resolution of the
ideal of the complements of the facets of the orbit complex, over the field with two elements. -/
theorem resolution (Q : CoxFactor) (F : Refl) (w : Q.G) (hw : w*w=1) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) :
    -- free, finite, of length at most the rank, onto the ideal, exact, minimal
    IsMinimalResolution (origin (T Q F w)) (dualIdeal (T Q F w)) ((T Q F w).sup card)
      (fun i ↦ P hg hw i) (d hg hw) (idealAug (diagram hg hw)) ∧
    -- the ideal is generated by the complements of all facets
    dualIdeal (T Q F w) =
      Ideal.span (Set.range fun f : ↥(facets (T Q F w)) ↦ monomial (T Q F w) f.val) ∧
    -- the terms: the product over the faces with rank minus i vertices
    (∀ i, ∃ e : P hg hw i ≃ₗ[B7Poly.Ring (T Q F w)]
        (∀ a : {a : Orb Q F w // (T Q F w).sup card - a.val.card = i},
          B7Poly.Ring (T Q F w) ⊗[k] U hg hw a.val),
      ∀ x a, e x a = x.val a.val) ∧
    -- the differential from a to a with v added is the variable of v times the induced map
    (∀ (a b : Orb Q F w) (v : _) (_ : v ∉ a.val) (_ : b.val = insert v a.val)
        (h : a.val ⊆ b.val) (r : B7Poly.Ring (T Q F w)) (y : U hg hw a),
      boundary (diagram hg hw) (B7Diagram.orbit_complex Q F w) (Pi.single a (r ⊗ₜ[k] y)) b =
        (variableOf (T Q F w) v * r) ⊗ₜ[k] (diagram hg hw).move h y) ∧
    -- and there is no other part
    (∀ (a b : Orb Q F w), (∀ v ∉ a.val, b.val ≠ insert v a.val) →
      ∀ t : B7Poly.Ring (T Q F w) ⊗[k] U hg hw a,
        boundary (diagram hg hw) (B7Diagram.orbit_complex Q F w) (Pi.single a t) b = 0) ∧
    (∀ i x, (d hg hw i x).val =
      boundary (diagram hg hw) (B7Diagram.orbit_complex Q F w) x.val) ∧
    -- the nonzero class of a facet goes to the monomial of its complement
    (∀ (f : Fac (T Q F w)) (y : U hg hw (topFace f)), y ≠ 0 →
      augmentation (diagram hg hw) (Pi.single (topFace f) ((1 : B7Poly.Ring (T Q F w)) ⊗ₜ[k] y)) =
        monomial (T Q F w) f.val) ∧
    -- degrees: the generators at a have the squarefree degree of the complement of a
    (∀ (a : Orb Q F w) (y : U hg hw a),
      Homogeneous (shift a) (Pi.single a ((1 : B7Poly.Ring (T Q F w)) ⊗ₜ[k] y) : Terms (U hg hw))) ∧
    (∀ (a : Orb Q F w) (v : Vertex (T Q F w)), shift a v = if v.val ∈ a.val then 0 else 1) ∧
    (∀ a : Orb Q F w, (shift a).degree =
      (B7Poly.verts (T Q F w)).card - (T Q F w).sup card + ((T Q F w).sup card - a.val.card)) ∧
    (∀ (i : ℕ) (α : Exp (T Q F w)) (x : P hg hw (i+1)), Homogeneous α x.val →
      Homogeneous α (d hg hw i x).val) := by
  have hT := B7Diagram.orbit_complex Q F w
  have ht := B7Diagram.verified hg hw
  refine ⟨assembled (diagram hg hw) hT ht (fun B ↦ (B7Orbit.tables Q F w B).2),
    actual_ideal (pure Q F w),fun i ↦ ⟨pieceEquiv (U hg hw) i,fun _ _ ↦ rfl⟩,?_,?_,
    fun _ _ ↦ rfl,fun f y hy ↦ facet_generator (diagram hg hw) f y hy,
    fun a y ↦ B7Grade.generator a y,fun a v ↦ squarefree a v,fun a ↦ total a,
    fun i α x hx ↦ homogeneous_boundary (diagram hg hw) hT α x.val hx⟩
  · intro a b v hv hb h r y
    exact coverTerm (diagram hg hw) hT hv hb h r y
  intro a b h t
  exact offCover (diagram hg hw) hT h t

/-- The same with the vertex permutation supplied. -/
theorem lead (Q : CoxFactor) (F : Refl) (w : Q.G) (hw : w*w=1) :
    ∃ (g : Equiv.Perm (Vt Q)) (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v),
      IsMinimalResolution (origin (T Q F w))
        (Ideal.span (Set.range fun f : ↥(facets (T Q F w)) ↦ monomial (T Q F w) f.val))
        ((T Q F w).sup card) (fun i ↦ P hg hw i) (d hg hw)
        ((LinearEquiv.ofEq _ _ (actual_ideal (pure Q F w))).toLinearMap.comp
          (idealAug (diagram hg hw))) := by
  obtain ⟨g,hg⟩ := exists_g Q F w
  exact ⟨g,hg,(resolution Q F w hw g hg).1.change (actual_ideal (pure Q F w))⟩

set_option pp.fullNames true
end B7Resolution
end
end

/-- The field with two elements of this file is the library one. -/
theorem B7Tate.k_bridge : B7Tate.k = P6Species.k := rfl

