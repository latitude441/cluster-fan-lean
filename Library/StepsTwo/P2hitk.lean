/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2bjv
public import Library.StepsTwo.P2int
public import Library.Base016.Glue
public import Library.Base009.Main
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2BJVP

/-- A standard Coxeter word: a list of the indices in which every index occurs exactly once (its word product is a
standard Coxeter element). -/
def IsStdWord {B : Type} (l : List B) : Prop :=
  l.Nodup ∧ ∀ i : B, i ∈ l

/-- One cyclic shift of a standard word with the element conjugated alongside: `(b :: r, v) ↦ (r ++ [b], s_b v s_b)`
(the word product of `r ++ [b]` is `s_b c s_b`). -/
def shift {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (p : List B × W) : List B × W :=
  match p with
  | ([], v) => ([], v)
  | (b :: r, v) => (r ++ [b], cs.simple b * v * cs.simple b)

/-- A hit: the first letter `b` of the word satisfies `s_b ≤_T v` (absolute order). -/
def IsHit {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (p : List B × W) : Prop :=
  match p with
  | ([], _) => False
  | (b :: _, v) => PRINTBR.absOrd cs (cs.simple b) v

/-- if `s_b` is not below `v`, then `s_b` maps every simple system of the
positive roots of `ncPar (s_b v s_b)` onto a simple system of those of `ncPar v`. -/
def NOHIT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (v : W) (b : B), ¬ PRINTBR.absOrd cs (cs.simple b) v →
    ∀ D : Finset (B →₀ ℝ), P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs (cs.simple b * v * cs.simple b)) D →
      P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs v)
        (D.image (F16.CoxeterSystem.geometricRepresentation cs (cs.simple b)))

/-- HIT (the hit lemma, named hypothesis): for the standard word `b :: r` with product `c`, if `v ≤_T c` and `s_b ≤_T v`,
then `s_b v ≤_T c`, `ℓ_T(s_b v) + 1 = ℓ_T(v)`, and every simple system `D` of `ncPar (s_b v)` misses `α_b` while
`D ∪ {α_b}` is a simple system of `ncPar v`. -/
def HIT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (b : B) (r : List B), IsStdWord (b :: r) → ∀ v : W, PRINTBR.absOrd cs v (cs.wordProd (b :: r)) →
    PRINTBR.absOrd cs (cs.simple b) v →
      PRINTBR.absOrd cs (cs.simple b * v) (cs.wordProd (b :: r)) ∧
      PRINTBR.reflLen cs (cs.simple b * v) + 1 = PRINTBR.reflLen cs v ∧
      ∀ D : Finset (B →₀ ℝ), P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs (cs.simple b * v)) D →
        F16.simpleRoot b ∉ D ∧ P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs v) (insert (F16.simpleRoot b) D)

/-- for a standard word `l`, `v ≤_T c` and `v ≠ 1`, some iterate of the
cyclic shift is a hit. -/
def SEARCH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (l : List B), IsStdWord l → ∀ v : W, PRINTBR.absOrd cs v (cs.wordProd l) → v ≠ 1 →
      ∃ m : ℕ, IsHit cs ((shift cs)^[m] (l, v))

/-- every `v ≤_T c` is the product, in the order of a list `l'`
without repetition, of the reflections of the roots of a simple system `D` of the positive roots of `ncPar v`. -/
def PROP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (l : List B), IsStdWord l → ∀ v : W, PRINTBR.absOrd cs v (cs.wordProd l) →
      ∃ (D : Finset (B →₀ ℝ)) (l' : List (B →₀ ℝ)) (ts : List W),
        P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs v) D ∧ l'.Nodup ∧ l'.toFinset = D ∧
          List.Forall₂ (fun β t => F16.IsRootReflection cs β t) l' ts ∧ v = ts.prod

def UNIT_P2BJVP : Prop :=
  NOHIT → HIT → SEARCH →
    PROP ∧ ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B)
      (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), P2BJV.HBJV cs χ

end P2BJVP

namespace P2HITR

/-- the third clause of HIT): for the standard word `b :: r`, `v ≤_T c` and `s_b ≤_T v`, every simple
system `D` of `ncPar (s_b v)` misses `α_b` and `D ∪ {α_b}` is a simple system of `ncPar v`. -/
def HITSS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (b : B) (r : List B), P2BJVP.IsStdWord (b :: r) → ∀ v : W, PRINTBR.absOrd cs v (cs.wordProd (b :: r)) →
    PRINTBR.absOrd cs (cs.simple b) v →
      ∀ D : Finset (B →₀ ℝ), P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs (cs.simple b * v)) D →
        F16.simpleRoot b ∉ D ∧ P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs v) (insert (F16.simpleRoot b) D)

end P2HITR

namespace P2HITC

def HITCONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (b : B) (r : List B), P2BJVP.IsStdWord (b :: r) → ∀ v : W, PRINTBR.absOrd cs v (cs.wordProd (b :: r)) →
    PRINTBR.absOrd cs (cs.simple b) v →
      ∀ D : Finset (B →₀ ℝ), P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs (cs.simple b * v)) D →
        ∀ γ ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs v), ∃ c : (B →₀ ℝ) → ℝ,
          (∀ d ∈ insert (F16.simpleRoot b) D, 0 ≤ c d) ∧ γ = ∑ d ∈ insert (F16.simpleRoot b) D, c d • d

end P2HITC

namespace P2HITK

def UNIT_P2HITK : Prop :=
  P2HITC.HITCONE ∧ ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), P2INTC.HBESSIS cs χ

end P2HITK

namespace P2BJVPAux

open P2BJVP

section Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def Fac [DecidableEq B] (v : W) : Prop :=
  ∃ (D : Finset (B →₀ ℝ)) (l' : List (B →₀ ℝ)) (ts : List W),
    P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs v) D ∧ l'.Nodup ∧ l'.toFinset = D ∧
      List.Forall₂ (fun β t => F16.IsRootReflection cs β t) l' ts ∧ v = ts.prod

theorem prod_map_conj (h : W) : ∀ ts : List W, (ts.map (fun t => h * t * h⁻¹)).prod = h * ts.prod * h⁻¹
  | [] => by simp
  | t :: ts => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, prod_map_conj h ts]
    group

theorem isReflection_conj (h : W) {t : W} (ht : cs.IsReflection t) : cs.IsReflection (h * t * h⁻¹) := by
  obtain ⟨w, i, rfl⟩ := ht
  exact ⟨h * w, i, by group⟩

theorem reflLen_set_sub (h x : W) (k : ℕ)
    (hk : ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = x) :
    ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = h * x * h⁻¹ := by
  obtain ⟨l, hl, ht, hp⟩ := hk
  refine ⟨l.map (fun t => h * t * h⁻¹), by simp [hl], ?_, by rw [prod_map_conj, hp]⟩
  intro t htm
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp htm
  exact isReflection_conj cs h (ht u hu)

theorem reflLen_conj (h x : W) : PRINTBR.reflLen cs (h * x * h⁻¹) = PRINTBR.reflLen cs x := by
  unfold PRINTBR.reflLen
  congr 1
  ext k
  constructor
  · intro hk
    have := reflLen_set_sub cs h⁻¹ (h * x * h⁻¹) k hk
    simpa [mul_assoc] using this
  · intro hk
    exact reflLen_set_sub cs h x k hk

theorem absOrd_conj (h u v : W) (huv : PRINTBR.absOrd cs u v) :
    PRINTBR.absOrd cs (h * u * h⁻¹) (h * v * h⁻¹) := by
  unfold PRINTBR.absOrd at *
  have e : (h * u * h⁻¹)⁻¹ * (h * v * h⁻¹) = h * (u⁻¹ * v) * h⁻¹ := by group
  rw [e, reflLen_conj, reflLen_conj, reflLen_conj]
  exact huv

theorem isRootReflection_conj (b : B) {β : B →₀ ℝ} {t : W} (hβ : F16.IsRootReflection cs β t) :
    F16.IsRootReflection cs (F16.CoxeterSystem.geometricRepresentation cs (cs.simple b) β)
      (cs.simple b * t * cs.simple b) := by
  obtain ⟨w, i, hw, rfl⟩ := hβ
  refine ⟨cs.simple b * w, i, ?_, ?_⟩
  · rw [F16.Glue.geometricRepresentation_mul_apply, hw]
  · rw [mul_inv_rev, cs.inv_simple]
    group

theorem fixSp_one : PRINTBR.fixSp cs (1 : W) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  unfold PRINTBR.fixSp
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, F16.Glue.geometricRepresentation_one_apply, sub_self]

theorem posRootsIn_ncPar_one (β : B →₀ ℝ) : β ∉ P2BJV.posRootsIn cs (PRINTBR.ncPar cs (1 : W)) := by
  rintro ⟨-, t, ht, w, i, hw, rfl⟩
  have hfix : F16.CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) β = β := by
    have h1 : β ∈ PRINTBR.fixSp cs (w * cs.simple i * w⁻¹) := by
      have : PRINTBR.fixSp cs (1 : W) ≤ PRINTBR.fixSp cs (w * cs.simple i * w⁻¹) := ht
      rw [fixSp_one] at this
      exact this Submodule.mem_top
    unfold PRINTBR.fixSp at h1
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h1
    exact h1
  have hneg : F16.CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) β = -β := by
    rw [← hw, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
      F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg]
  have hz : β = 0 := by
    have h2 : β = -β := hfix.symm.trans hneg
    have h3 : (2 : ℝ) • β = 0 := by rw [two_smul]; nth_rewrite 2 [h2]; exact add_neg_cancel β
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  have hne : β ≠ 0 := by
    rw [← hw]
    intro h0
    apply F16.Glue.simpleRoot_ne_zero i
    apply F16.Glue.geometricRepresentation_apply_injective cs w
    rw [h0, map_zero]
  exact hne hz

theorem fac_one [DecidableEq B] : Fac cs (1 : W) := by
  refine ⟨∅, [], [], ⟨?_, ?_, ?_⟩, List.nodup_nil, by simp, List.Forall₂.nil, by simp⟩
  · simp
  · exact linearIndependent_empty_type
  · intro β hβ
    exact absurd hβ (posRootsIn_ncPar_one cs β)

/-- The no-hit transport: a factorization of `s_b v s_b` gives one of `v`. -/
theorem fac_of_nohit [DecidableEq B] (b : B) (v : W)
    (hS : ∀ D : Finset (B →₀ ℝ), P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs (cs.simple b * v * cs.simple b)) D →
      P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs v)
        (D.image (F16.CoxeterSystem.geometricRepresentation cs (cs.simple b))))
    (hf : Fac cs (cs.simple b * v * cs.simple b)) : Fac cs v := by
  obtain ⟨D, l', ts, hD, hnd, hl, hF, hv⟩ := hf
  subst hl
  refine ⟨_, l'.map (F16.CoxeterSystem.geometricRepresentation cs (cs.simple b)),
    ts.map (fun t => cs.simple b * t * cs.simple b), hS _ hD,
    hnd.map (F16.Glue.geometricRepresentation_apply_injective cs _), ?_, ?_, ?_⟩
  · ext x
    simp
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.Forall₂.imp (fun β t h => isRootReflection_conj cs b h) hF
  · have e : (ts.map (fun t => cs.simple b * t * cs.simple b)) =
        ts.map (fun t => cs.simple b * t * (cs.simple b)⁻¹) := by rw [cs.inv_simple]
    rw [e, prod_map_conj, ← hv, cs.inv_simple]
    simp [mul_assoc]

/-- The hit step: a factorization of `s_b v` gives one of `v`. -/
theorem fac_of_hit [DecidableEq B] (b : B) (v : W)
    (hS : ∀ D : Finset (B →₀ ℝ), P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs (cs.simple b * v)) D →
      F16.simpleRoot b ∉ D ∧ P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs v) (insert (F16.simpleRoot b) D))
    (hf : Fac cs (cs.simple b * v)) : Fac cs v := by
  obtain ⟨D, l', ts, hD, hnd, hl, hF, hv⟩ := hf
  obtain ⟨hnot, hD'⟩ := hS D hD
  refine ⟨_, F16.simpleRoot b :: l', cs.simple b :: ts, hD', ?_, ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨fun h => hnot ?_, hnd⟩
    rw [← hl]
    exact List.mem_toFinset.mpr h
  · rw [List.toFinset_cons, hl]
  · refine List.Forall₂.cons ⟨1, b, ?_, by simp⟩ hF
    exact F16.Glue.geometricRepresentation_one_apply cs _
  · rw [List.prod_cons, ← hv, cs.simple_mul_simple_cancel_left]

theorem std_shift {b : B} {r : List B} (h : IsStdWord (b :: r)) : IsStdWord (r ++ [b]) := by
  refine ⟨(List.perm_append_comm (l₁ := [b]) (l₂ := r)).nodup_iff.mp h.1, fun i => ?_⟩
  have := h.2 i
  simp only [List.mem_cons] at this
  simp only [List.mem_append, List.mem_singleton]
  tauto

theorem wordProd_shift (b : B) (r : List B) :
    cs.wordProd (r ++ [b]) = cs.simple b * cs.wordProd (b :: r) * cs.simple b := by
  simp [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons]

end Gen

theorem key (hN : NOHIT) (hH : HIT) (hS : SEARCH) {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ∀ n : ℕ, ∀ l : List B, IsStdWord l → ∀ v : W, PRINTBR.absOrd cs v (cs.wordProd l) →
      PRINTBR.reflLen cs v = n → Fac cs v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hitcase : ∀ (b : B) (r : List B), IsStdWord (b :: r) → ∀ v : W,
        PRINTBR.absOrd cs v (cs.wordProd (b :: r)) → PRINTBR.reflLen cs v = n →
        PRINTBR.absOrd cs (cs.simple b) v → Fac cs v := by
      intro b r hl v hv hn hh
      obtain ⟨h1, h2, h3⟩ := hH B W M cs b r hl v hv hh
      exact fac_of_hit cs b v h3 (ih _ (by omega) (b :: r) hl _ h1 rfl)
    have inner : ∀ m : ℕ, ∀ l : List B, IsStdWord l → ∀ v : W, PRINTBR.absOrd cs v (cs.wordProd l) →
        PRINTBR.reflLen cs v = n → IsHit cs ((shift cs)^[m] (l, v)) → Fac cs v := by
      intro m
      induction m with
      | zero =>
        intro l hl v hv hn hm
        cases l with
        | nil => exact False.elim hm
        | cons b r => exact hitcase b r hl v hv hn hm
      | succ m ihm =>
        intro l hl v hv hn hm
        cases l with
        | nil =>
          rw [Function.iterate_fixed (rfl : shift cs ([], v) = ([], v)) (m + 1)] at hm
          exact False.elim hm
        | cons b r =>
          by_cases hh : PRINTBR.absOrd cs (cs.simple b) v
          · exact hitcase b r hl v hv hn hh
          · have hm' : IsHit cs ((shift cs)^[m] (r ++ [b], cs.simple b * v * cs.simple b)) := hm
            have hv' : PRINTBR.absOrd cs (cs.simple b * v * cs.simple b) (cs.wordProd (r ++ [b])) := by
              have := absOrd_conj cs (cs.simple b) v _ hv
              rw [cs.inv_simple] at this
              rw [wordProd_shift]
              exact this
            have hn' : PRINTBR.reflLen cs (cs.simple b * v * cs.simple b) = n := by
              have := reflLen_conj cs (cs.simple b) v
              rw [cs.inv_simple] at this
              rw [this, hn]
            exact fac_of_nohit cs b v (hN B W M cs v b hh)
              (ihm (r ++ [b]) (std_shift hl) _ hv' hn' hm')
    intro l hl v hv hn
    by_cases h1 : v = 1
    · subst h1
      exact fac_one cs
    · obtain ⟨m, hm⟩ := hS B W M cs l hl v hv h1
      exact inner m l hl v hv hn hm

theorem noncommProd_eq_prod_toList {α β : Type*} [Monoid β] (s : Finset α) (f : α → β) (comm) :
    s.noncommProd f comm = (s.toList.map f).prod := by
  have key : ∀ (m : Multiset β) (h : {x | x ∈ m}.Pairwise Commute), m = ↑(s.toList.map f) →
      m.noncommProd h = (s.toList.map f).prod := by
    intro m h e
    subst e
    exact Multiset.noncommProd_coe _ _
  exact key _ _ (by rw [← Finset.coe_toList s]; rfl)

theorem coxC_std {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) :
    ∃ l : List B, IsStdWord l ∧ PRINTBR.coxC χ = cs.wordProd l := by
  let L : Bool → List B := fun e => (Finset.univ.filter (fun i => χ.colour i = e)).toList
  have hp : ∀ e, χ.prod e = cs.wordProd (L e) := by
    intro e
    unfold F16.Bicolouring.prod
    exact noncommProd_eq_prod_toList _ _ _
  refine ⟨L true ++ L false, ⟨?_, ?_⟩, ?_⟩
  · have hdis : ∀ a, a ∈ L true → a ∉ L false := by
      intro a ha hb
      simp only [L, Finset.mem_toList, Finset.mem_filter] at ha hb
      rw [ha.2] at hb
      exact Bool.noConfusion hb.2
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    exact fun a ha b hb hab => hdis a ha (hab ▸ hb)
  · intro i
    simp only [L, List.mem_append, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Bool.eq_false_or_eq_true (χ.colour i) with h | h <;> simp [h]
  · unfold PRINTBR.coxC
    rw [hp, hp, cs.wordProd_append]

end P2BJVPAux

open P2BJVP in
theorem P2BJVP.unitProof_P2BJVP : P2BJVP.UNIT_P2BJVP := by
  intro hN hH hS
  have hP : PROP := by
    intro B W _ _ _ _ M cs l hl v hv
    exact P2BJVPAux.key hN hH hS cs _ l hl v hv rfl
  refine ⟨hP, ?_⟩
  intro B W _ _ _ _ M cs χ w hw
  obtain ⟨l, hl, hc⟩ := P2BJVPAux.coxC_std χ
  have hw' : PRINTBR.absOrd cs w (cs.wordProd l) := by
    have : PRINTBR.absOrd cs w (PRINTBR.coxC χ) := hw
    rw [hc] at this
    exact this
  obtain ⟨D, l', ts, hD, hnd, hl', hF, hv⟩ := hP B W M cs l hl w hw'
  refine ⟨D, l', ts, hD, hnd, ?_, hF, hv⟩
  convert hl'

namespace P2SRCHR

/-- the product of a standard word fixes no nonzero vector. -/
def FIXC0 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (l : List B), P2BJVP.IsStdWord l → PRINTBR.fixSp cs (cs.wordProd l) = ⊥

def UNIT_P2SRCHR : Prop :=
  FIXC0 → P2BJVP.SEARCH

end P2SRCHR

namespace P2NOHIT

/-- a simple reflection `s_i` maps every positive root other than `α_i` to a positive root. -/
def SPERM : Prop :=
  ∀ (B W : Type) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (i : B) (β : B →₀ ℝ),
    β ∈ F16.positiveRoots cs → β ≠ F16.simpleRoot i →
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ F16.positiveRoots cs

/-- if the simple reflection `s_i` lies in `ncPar v`, then `s_i ≤_T v`. -/
def REFLPAR : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (v : W) (i : B),
    cs.simple i ∈ PRINTBR.ncPar cs v → PRINTBR.absOrd cs (cs.simple i) v

def UNIT_P2NOHIT : Prop :=
  SPERM → REFLPAR → P2BJVP.NOHIT

end P2NOHIT

namespace P2SPERMAux

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- Every root is nonnegative or nonpositive. -/
theorem root_dich (w : W) (k : B) :
    F16.IsNonneg (σ w (F16.simpleRoot k)) ∨ F16.IsNonneg (-(σ w (F16.simpleRoot k))) := by
  rcases cs.length_mul_simple w k with h | h
  · left
    exact F16.Glue.nonneg_of_length_lt cs w k (by omega)
  · right
    have h2 : cs.length (w * cs.simple k) < cs.length (w * cs.simple k * cs.simple k) := by
      rw [cs.simple_mul_simple_cancel_right]; omega
    have := F16.Glue.nonneg_of_length_lt cs _ k h2
    rw [F16.Glue.geometricRepresentation_mul_simple_simpleRoot] at this
    exact this

end P2SPERMAux

open P2SPERMAux in
theorem P2SPERM.unitProof_P2SPERM : P2NOHIT.SPERM := by
  intro B W _ M cs i β hβ hne
  obtain ⟨⟨w, k, hwk⟩, hnn⟩ := hβ
  classical
  -- a coefficient other than the i-th is positive
  have hpos : ∃ j, j ≠ i ∧ 0 < β j := by
    by_contra hcon
    push_neg at hcon
    have hβeq : β = (β i) • F16.simpleRoot i := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [F16.simpleRoot]
      · have h0 : β j = 0 := le_antisymm (hcon j hj) (hnn j)
        simp [F16.simpleRoot, Ne.symm hj, h0]
    have hB : F16.CoxeterMatrix.geometricForm M β β = 1 := by
      rw [← hwk]; exact F16.Glue.geometricForm_root_self cs w k
    rw [hβeq] at hB
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self] at hB
    have hi : β i = 1 := by nlinarith [hnn i]
    apply hne
    rw [hβeq, hi, one_smul]
  obtain ⟨j, hji, hj⟩ := hpos
  have hroot : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ F16.roots cs :=
    F16.Glue.geometricRepresentation_mem_roots cs _ ⟨w, k, hwk⟩
  have hcoef : (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) β) j = β j := by
    rw [F16.Glue.geometricRepresentation_simple_apply]
    simp [F16.simpleRoot, Ne.symm hji]
  refine ⟨hroot, ?_⟩
  obtain ⟨w', k', hw'⟩ := hroot
  rcases root_dich cs w' k' with h | h
  · rw [hw'] at h; exact h
  · exfalso
    rw [hw'] at h
    have := h j
    rw [Finsupp.neg_apply, hcoef] at this
    linarith

namespace P2REFLPAux

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The length parity of a product of reflections is the parity of their number. -/
theorem par_list : ∀ ts : List W, (∀ t ∈ ts, cs.IsReflection t) →
    Multiplicative.toAdd (cs.lengthParity ts.prod) = (ts.length : ZMod 2)
  | [], _ => by simp
  | t :: ts, h => by
    rw [List.prod_cons, map_mul, toAdd_mul, par_list ts (fun u hu => h u (List.mem_cons_of_mem _ hu)),
      cs.lengthParity_eq_ofAdd_length, toAdd_ofAdd, List.length_cons]
    have ho : Odd (cs.length t) := (h t List.mem_cons_self).odd_length
    rw [(ZMod.natCast_eq_one_iff_odd).mpr ho]
    push_cast
    ring

theorem par_reflLen (w : W) :
    Multiplicative.toAdd (cs.lengthParity w) = (PRINTBR.reflLen cs w : ZMod 2) := by
  obtain ⟨ts, hlen, hts, hprod⟩ := F9.Carter.exists_list_reflLength cs w
  rw [← hprod, par_list cs ts hts, hlen, hprod]
  rfl

end P2REFLPAux

open P2REFLPAux in
theorem P2REFLP.unitProof_P2REFLP : P2NOHIT.REFLPAR := by
  intro B W _ _ _ M cs v i hs
  have hC : ∀ w : W, PRINTBR.reflLen cs w + Module.finrank ℝ (PRINTBR.fixSp cs w) = Fintype.card B :=
    fun w => F9.carter_reflLength_add_finrank_ker cs w
  -- Fix(v) ≤ Fix(s v)
  have hle : PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs (cs.simple i * v) := by
    intro x hx
    have hx' := hs hx
    unfold PRINTBR.fixSp at hx hx' ⊢
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx hx' ⊢
    rw [F16.Glue.geometricRepresentation_mul_apply, hx, hx']
  have h1 : PRINTBR.reflLen cs (cs.simple i * v) ≤ PRINTBR.reflLen cs v := by
    have := Submodule.finrank_mono hle
    have a := hC v
    have b := hC (cs.simple i * v)
    omega
  have h2 : PRINTBR.reflLen cs v ≤ PRINTBR.reflLen cs (cs.simple i * v) + 1 := by
    have := F9.Carter.reflLength_mul_le cs (cs.isReflection_simple i) (cs.simple i * v)
    rw [cs.simple_mul_simple_cancel_left] at this
    exact this
  have h3 : PRINTBR.reflLen cs (cs.simple i * v) ≠ PRINTBR.reflLen cs v := by
    intro heq
    have p1 := par_reflLen cs (cs.simple i * v)
    rw [map_mul, toAdd_mul, par_reflLen cs v, cs.lengthParity_simple, toAdd_ofAdd, heq] at p1
    have : (1 : ZMod 2) = 0 := by
      have := congrArg (fun x => x - (PRINTBR.reflLen cs v : ZMod 2)) p1
      simpa using this
    exact absurd this (by decide)
  have hs1 : PRINTBR.reflLen cs (cs.simple i) = 1 := by
    have u : PRINTBR.reflLen cs (cs.simple i) ≤ 1 :=
      F9.Carter.reflLength_le_length cs [cs.simple i] (by simpa using cs.isReflection_simple i) (by simp)
    have l : PRINTBR.reflLen cs (cs.simple i) ≠ 0 := by
      intro h0
      obtain ⟨ts, hlen, -, hprod⟩ := F9.Carter.exists_list_reflLength cs (cs.simple i)
      have : ts = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
      subst this
      have h1 : cs.simple i = 1 := by rw [← hprod]; rfl
      have h2 := cs.length_simple i
      rw [h1, cs.length_one] at h2
      exact absurd h2 (by decide)
    omega
  unfold PRINTBR.absOrd
  rw [cs.inv_simple, hs1]
  omega

namespace P2NOHITAux

section Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem mem_fixSp (w : W) (x : B →₀ ℝ) : x ∈ PRINTBR.fixSp cs w ↔ σ w x = x := by
  unfold PRINTBR.fixSp
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem ss (b : B) (x : B →₀ ℝ) : σ (cs.simple b) (σ (cs.simple b) x) = x := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
    F16.Glue.geometricRepresentation_one_apply]

theorem conj3 (b : B) (w : W) (x : B →₀ ℝ) :
    σ (cs.simple b * w * cs.simple b) x = σ (cs.simple b) (σ w (σ (cs.simple b) x)) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]

/-- `t ∈ ncPar (s v s) ↔ s t s ∈ ncPar v`. -/
theorem ncPar_conj (b : B) (v t : W) :
    t ∈ PRINTBR.ncPar cs (cs.simple b * v * cs.simple b) ↔
      cs.simple b * t * cs.simple b ∈ PRINTBR.ncPar cs v := by
  show PRINTBR.fixSp cs _ ≤ PRINTBR.fixSp cs _ ↔ PRINTBR.fixSp cs _ ≤ PRINTBR.fixSp cs _
  constructor
  · intro h x hx
    rw [mem_fixSp] at hx ⊢
    have h1 : σ (cs.simple b) x ∈ PRINTBR.fixSp cs (cs.simple b * v * cs.simple b) := by
      rw [mem_fixSp, conj3, ss, hx]
    have h2 := h h1
    rw [mem_fixSp] at h2
    rw [conj3, h2, ss]
  · intro h x hx
    rw [mem_fixSp] at hx ⊢
    rw [conj3] at hx
    have h1 : σ (cs.simple b) x ∈ PRINTBR.fixSp cs v := by
      rw [mem_fixSp]
      have := congrArg (σ (cs.simple b)) hx
      rw [ss] at this
      exact this
    have h2 := h h1
    rw [mem_fixSp, conj3, ss] at h2
    apply F16.Glue.geometricRepresentation_apply_injective cs (cs.simple b)
    exact h2

theorem isRootReflection_conj (b : B) {β : B →₀ ℝ} {t : W} (hβ : F16.IsRootReflection cs β t) :
    F16.IsRootReflection cs (σ (cs.simple b) β) (cs.simple b * t * cs.simple b) := by
  obtain ⟨w, i, hw, rfl⟩ := hβ
  refine ⟨cs.simple b * w, i, ?_, ?_⟩
  · rw [F16.Glue.geometricRepresentation_mul_apply, hw]
  · rw [mul_inv_rev, cs.inv_simple]
    group

theorem refl_of_simpleRoot (b : B) {t : W} (h : F16.IsRootReflection cs (F16.simpleRoot b) t) :
    t = cs.simple b := by
  obtain ⟨w, i, hw, rfl⟩ := h
  have h1 : σ w (F16.simpleRoot i) = σ 1 (F16.simpleRoot b) := by
    rw [hw, F16.Glue.geometricRepresentation_one_apply]
  have := F16.Glue.conj_eq_of_root_eq cs h1
  rw [this]
  group

/-- Transport of the positive roots of `ncPar x` to those of `ncPar y` by `s_b`. -/
theorem pos_transport (hSP : ∀ (i : B) (β : B →₀ ℝ), β ∈ F16.positiveRoots cs → β ≠ F16.simpleRoot i →
      σ (cs.simple i) β ∈ F16.positiveRoots cs)
    (b : B) (x y : W) (hxy : ∀ t, t ∈ PRINTBR.ncPar cs x → cs.simple b * t * cs.simple b ∈ PRINTBR.ncPar cs y)
    (hsx : cs.simple b ∉ PRINTBR.ncPar cs x) (β : B →₀ ℝ) (hβ : β ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs x)) :
    σ (cs.simple b) β ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs y) := by
  obtain ⟨hpos, t, ht, hr⟩ := hβ
  have hne : β ≠ F16.simpleRoot b := by
    rintro rfl
    exact hsx (refl_of_simpleRoot cs b hr ▸ ht)
  exact ⟨hSP b β hpos hne, _, hxy t ht, isRootReflection_conj cs b hr⟩

end Gen

end P2NOHITAux

namespace P2SRCHRAux

open P2BJVP

section Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The cyclic shift carrying a vector along: `(b :: r, v, β) ↦ (r ++ [b], s_b v s_b, σ(s_b) β)`. -/
noncomputable def tshift (p : List B × W × (B →₀ ℝ)) : List B × W × (B →₀ ℝ) :=
  match p with
  | ([], v, β) => ([], v, β)
  | (b :: r, v, β) => (r ++ [b], cs.simple b * v * cs.simple b, σ (cs.simple b) β)

theorem tshift_fst (m : ℕ) : ∀ (l : List B) (v : W) (β : B →₀ ℝ),
    (((tshift cs)^[m] (l, v, β)).1, ((tshift cs)^[m] (l, v, β)).2.1) = (shift cs)^[m] (l, v) := by
  induction m with
  | zero => intro l v β; rfl
  | succ m ih =>
    intro l v β
    cases l with
    | nil =>
      rw [Function.iterate_fixed (rfl : tshift cs ([], v, β) = ([], v, β)) (m + 1),
        Function.iterate_fixed (rfl : shift cs ([], v) = ([], v)) (m + 1)]
    | cons b r =>
      exact ih (r ++ [b]) (cs.simple b * v * cs.simple b) (σ (cs.simple b) β)

theorem tshift_block : ∀ (l1 l2 : List B) (v : W) (β : B →₀ ℝ),
    (tshift cs)^[l1.length] (l1 ++ l2, v, β) =
      (l2 ++ l1, (cs.wordProd l1)⁻¹ * v * cs.wordProd l1, σ (cs.wordProd l1)⁻¹ β)
  | [], l2, v, β => by simp [F16.Glue.geometricRepresentation_one_apply]
  | b :: l1, l2, v, β => by
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : tshift cs ((b :: l1) ++ l2, v, β) =
        (l1 ++ (l2 ++ [b]), cs.simple b * v * cs.simple b, σ (cs.simple b) β) := by
      simp [tshift]
    rw [e, tshift_block l1 (l2 ++ [b])]
    simp only [List.append_assoc, List.singleton_append, cs.wordProd_cons, mul_inv_rev, cs.inv_simple,
      F16.Glue.geometricRepresentation_mul_apply]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [mul_assoc]

theorem std_shift' {b : B} {r : List B} (h : IsStdWord (b :: r)) : IsStdWord (r ++ [b]) := by
  refine ⟨(List.perm_append_comm (l₁ := [b]) (l₂ := r)).nodup_iff.mp h.1, fun i => ?_⟩
  have := h.2 i
  simp only [List.mem_cons] at this
  simp only [List.mem_append, List.mem_singleton]
  tauto

theorem reflLen_mul_le (x y : W) : PRINTBR.reflLen cs (x * y) ≤ PRINTBR.reflLen cs x + PRINTBR.reflLen cs y := by
  obtain ⟨l1, h1, r1, p1⟩ := F9.Carter.exists_list_reflLength cs x
  obtain ⟨l2, h2, r2, p2⟩ := F9.Carter.exists_list_reflLength cs y
  have := F9.Carter.reflLength_le_length cs (l1 ++ l2)
    (fun t ht => (List.mem_append.mp ht).elim (r1 t) (r2 t)) (by rw [List.prod_append, p1, p2])
  rw [List.length_append, h1, h2] at this
  exact this

end Gen

end P2SRCHRAux

open P2BJVP P2SRCHRAux P2NOHITAux in
theorem P2SRCHR.unitProof_P2SRCHR : P2SRCHR.UNIT_P2SRCHR := by
  intro hF B W _ _ _ _ M cs l hl v hv hv1
  by_contra hno
  push_neg at hno
  have hSP' : ∀ (i : B) (β : B →₀ ℝ), β ∈ F16.positiveRoots cs → β ≠ F16.simpleRoot i →
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ F16.positiveRoots cs :=
    fun i β h1 h2 => P2SPERM.unitProof_P2SPERM B W M cs i β h1 h2
  -- a positive root of ncPar v
  obtain ⟨β0, hβ0⟩ : ∃ β, β ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs v) := by
    obtain ⟨ts, hlen, hts, hprod⟩ := F9.Carter.exists_list_reflLength cs v
    cases ts with
    | nil => exact absurd hprod.symm hv1
    | cons t ts' =>
      have ht : cs.IsReflection t := hts t List.mem_cons_self
      have hlt : PRINTBR.reflLen cs t ≤ 1 :=
        F9.Carter.reflLength_le_length cs [t] (by simpa using ht) (by simp)
      have hrest : PRINTBR.reflLen cs (t⁻¹ * v) ≤ ts'.length := by
        apply F9.Carter.reflLength_le_length cs ts' (fun u hu => hts u (List.mem_cons_of_mem _ hu))
        rw [← hprod, List.prod_cons, inv_mul_cancel_left]
      have hsub := reflLen_mul_le cs t (t⁻¹ * v)
      rw [mul_inv_cancel_left] at hsub
      have hlv : PRINTBR.reflLen cs v = ts'.length + 1 := by
        have : F9.reflLength cs v = ts'.length + 1 := by rw [← hlen]; rfl
        exact this
      have habs : PRINTBR.absOrd cs t v := by
        unfold PRINTBR.absOrd
        omega
      have hfix := HXP2INTAux.fixSp_eq_inf_of_absOrd cs habs
      have htin : t ∈ PRINTBR.ncPar cs v := by
        show PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs t
        rw [hfix]; exact inf_le_left
      obtain ⟨β, ⟨hβpos, hβr⟩, -⟩ := (F16.Glue.rootReflection_bijective cs).2 t ht
      exact ⟨β, hβpos, t, htin, hβr⟩
  -- the invariant along the shifts
  have inv : ∀ m : ℕ, ∀ (p : List B × W × (B →₀ ℝ)), IsStdWord p.1 →
      p.2.2 ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs p.2.1) →
      (∀ m' ≤ m, ¬ IsHit cs ((shift cs)^[m'] (p.1, p.2.1))) →
      ((tshift cs)^[m] p).2.2 ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs ((tshift cs)^[m] p).2.1) ∧
        IsStdWord ((tshift cs)^[m] p).1 := by
    intro m
    induction m with
    | zero => intro p hp hβ _; exact ⟨hβ, hp⟩
    | succ m ih =>
      intro p hp hβ hnh
      obtain ⟨l0, v0, β⟩ := p
      cases l0 with
      | nil =>
        rw [Function.iterate_fixed (rfl : tshift cs ([], v0, β) = ([], v0, β)) (m + 1)]
        exact ⟨hβ, hp⟩
      | cons b r =>
        rw [Function.iterate_succ_apply]
        have h0 : ¬ PRINTBR.absOrd cs (cs.simple b) v0 := hnh 0 (Nat.zero_le _)
        have hsx : cs.simple b ∉ PRINTBR.ncPar cs v0 := fun h => h0 (P2REFLP.unitProof_P2REFLP B W M cs v0 b h)
        have hxy : ∀ t, t ∈ PRINTBR.ncPar cs v0 →
            cs.simple b * t * cs.simple b ∈ PRINTBR.ncPar cs (cs.simple b * v0 * cs.simple b) := by
          intro t h
          rw [ncPar_conj]
          simpa [mul_assoc] using h
        have hβ' := pos_transport cs hSP' b v0 _ hxy hsx β hβ
        apply ih (r ++ [b], cs.simple b * v0 * cs.simple b, _) (std_shift' hp) hβ'
        intro m' hm'
        have := hnh (m' + 1) (by omega)
        rw [Function.iterate_succ_apply] at this
        exact this
  set n := l.length with hn
  set c := cs.wordProd l with hc
  have hblock : ∀ k : ℕ, (tshift cs)^[k * n] (l, v, β0) =
      (l, (c ^ k)⁻¹ * v * c ^ k, F16.CoxeterSystem.geometricRepresentation cs (c ^ k)⁻¹ β0) := by
    intro k
    induction k with
    | zero => simp [F16.Glue.geometricRepresentation_one_apply]
    | succ k ih =>
      rw [show (k + 1) * n = n + k * n by ring, Function.iterate_add_apply, ih]
      have hb := tshift_block cs l [] ((c ^ k)⁻¹ * v * c ^ k)
        (F16.CoxeterSystem.geometricRepresentation cs (c ^ k)⁻¹ β0)
      rw [List.append_nil, List.nil_append] at hb
      rw [hb, ← F16.Glue.geometricRepresentation_mul_apply]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show c⁻¹ * ((c ^ k)⁻¹ * v * c ^ k) * c = (c ^ (k + 1))⁻¹ * v * c ^ (k + 1)
        rw [pow_succ]; group
      · show F16.CoxeterSystem.geometricRepresentation cs (c⁻¹ * (c ^ k)⁻¹) β0 =
          F16.CoxeterSystem.geometricRepresentation cs (c ^ (k + 1))⁻¹ β0
        rw [pow_succ, mul_inv_rev]
  have hpos : ∀ k : ℕ, F16.CoxeterSystem.geometricRepresentation cs (c ^ k)⁻¹ β0 ∈ F16.positiveRoots cs := by
    intro k
    have := (inv (k * n) (l, v, β0) hl hβ0 (fun m' _ => hno m')).1
    rw [hblock k] at this
    exact this.1
  have hNpos : 0 < orderOf c := orderOf_pos c
  set f : ℕ → (B →₀ ℝ) := fun k => F16.CoxeterSystem.geometricRepresentation cs (c ^ k)⁻¹ β0 with hfdef
  set x := ∑ k ∈ Finset.range (orderOf c), f k with hx
  have hfs : ∀ k, F16.CoxeterSystem.geometricRepresentation cs c⁻¹ (f k) = f (k + 1) := by
    intro k
    simp only [hfdef]
    rw [← F16.Glue.geometricRepresentation_mul_apply, pow_succ, mul_inv_rev]
  have hfN : f (orderOf c) = f 0 := by
    simp only [hfdef, pow_orderOf_eq_one, pow_zero]
  have hcx : F16.CoxeterSystem.geometricRepresentation cs c⁻¹ x = x := by
    rw [hx, map_sum]
    simp only [hfs]
    have h1 := Finset.sum_range_succ' f (orderOf c)
    have h2 := Finset.sum_range_succ f (orderOf c)
    rw [hfN] at h2
    have : ∑ k ∈ Finset.range (orderOf c), f (k + 1) = ∑ k ∈ Finset.range (orderOf c), f k := by
      have := h1.symm.trans h2
      exact add_right_cancel this
    exact this
  have hxfix : x ∈ PRINTBR.fixSp cs c := by
    rw [mem_fixSp]
    conv_lhs => rw [← hcx]
    exact F16.Glue.geometricRepresentation_apply_inv_apply cs c x
  rw [hF B W M cs l hl, Submodule.mem_bot] at hxfix
  obtain ⟨⟨hβr, hβnn⟩, -⟩ := hβ0
  obtain ⟨j, hj⟩ : ∃ j, 0 < β0 j := by
    by_contra hcon
    push_neg at hcon
    apply F16.Glue.root_ne_zero cs hβr
    ext j
    exact le_antisymm (hcon j) (hβnn j)
  have hxj : 0 < x j := by
    have hsum : x j = ∑ k ∈ Finset.range (orderOf c), f k j := by
      rw [hx]
      first
        | exact (map_sum (Finsupp.lapply j) f _)
        | simp
    rw [hsum]
    have h0 : f 0 j = β0 j := by
      simp [hfdef, F16.Glue.geometricRepresentation_one_apply]
    calc (0 : ℝ) < f 0 j := h0 ▸ hj
      _ ≤ ∑ k ∈ Finset.range (orderOf c), f k j :=
        Finset.single_le_sum (f := fun k => f k j) (fun k _ => (hpos k).2 j) (Finset.mem_range.mpr hNpos)
  rw [hxfix] at hxj
  simp at hxj

theorem P2SRCHR.fixc0_proof : P2SRCHR.FIXC0 := by
  intro B W _ _ _ _ M cs l hl
  have hlen : l.length = Fintype.card B := by
    rw [← List.toFinset_card_of_nodup hl.1]
    have : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hl.2 i))
    rw [this, Finset.card_univ]
  have hpr : ∀ j : Fin l.length, F9.IsPosRootOf cs (cs.simple (l.get j)) (F16.simpleRoot (l.get j)) := by
    intro j
    refine ⟨⟨F16.Glue.simpleRoot_mem_roots cs _, ?_⟩, 1, l.get j, ?_, by simp⟩
    · intro k
      simp only [F16.simpleRoot, Finsupp.single_apply]
      split_ifs <;> norm_num
    · exact F16.Glue.geometricRepresentation_one_apply cs _
  have hli : LinearIndependent ℝ (fun j : Fin l.length => F16.simpleRoot (l.get j)) := by
    have hb : LinearIndependent ℝ (fun i : B => (Finsupp.single i (1 : ℝ) : B →₀ ℝ)) :=
      by
        first
          | exact Finsupp.linearIndependent_single_one ℝ B
          | simpa using (Finsupp.basisSingleOne (R := ℝ) (ι := B)).linearIndependent
    exact hb.comp (fun j => l.get j) (List.nodup_iff_injective_get.mp hl.1)
  have hk := (F9.carter_reduced_iff_linearIndependent cs (fun j => cs.simple (l.get j))
    (fun j => F16.simpleRoot (l.get j)) hpr).mpr hli
  have hprod : (List.ofFn (fun j : Fin l.length => cs.simple (l.get j))).prod = cs.wordProd l := by
    rw [CoxeterSystem.wordProd]
    conv_rhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]
    rfl
  rw [hprod] at hk
  have hC := F9.carter_reflLength_add_finrank_ker cs (cs.wordProd l)
  have h0 : Module.finrank ℝ (PRINTBR.fixSp cs (cs.wordProd l)) = 0 := by
    have : F9.reflLength cs (cs.wordProd l) + Module.finrank ℝ (PRINTBR.fixSp cs (cs.wordProd l)) =
        Fintype.card B := hC
    omega
  exact Submodule.finrank_eq_zero.mp h0

open P2NOHITAux in
theorem P2NOHIT.unitProof_P2NOHIT : P2NOHIT.UNIT_P2NOHIT := by
  intro hSP hRP B W _ _ _ _ M cs v b hno D hD
  set f := F16.CoxeterSystem.geometricRepresentation cs (cs.simple b) with hf
  have hSP' : ∀ (i : B) (β : B →₀ ℝ), β ∈ F16.positiveRoots cs → β ≠ F16.simpleRoot i →
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ F16.positiveRoots cs :=
    fun i β h1 h2 => hSP B W M cs i β h1 h2
  have hsv : cs.simple b ∉ PRINTBR.ncPar cs v := fun h => hno (hRP B W M cs v b h)
  have hsv' : cs.simple b ∉ PRINTBR.ncPar cs (cs.simple b * v * cs.simple b) := by
    intro h
    rw [ncPar_conj] at h
    apply hsv
    simpa [mul_assoc] using h
  have h12 : ∀ t, t ∈ PRINTBR.ncPar cs (cs.simple b * v * cs.simple b) →
      cs.simple b * t * cs.simple b ∈ PRINTBR.ncPar cs v := fun t h => (ncPar_conj cs b v t).mp h
  have h21 : ∀ t, t ∈ PRINTBR.ncPar cs v →
      cs.simple b * t * cs.simple b ∈ PRINTBR.ncPar cs (cs.simple b * v * cs.simple b) := by
    intro t h
    rw [ncPar_conj]
    simpa [mul_assoc] using h
  have hff : ∀ x, f (f x) = x := fun x => ss cs b x
  have hinj : Function.Injective f := F16.Glue.geometricRepresentation_apply_injective cs _
  obtain ⟨hDsub, hDli, hDcomb⟩ := hD
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    exact pos_transport cs hSP' b _ v h12 hsv' d (hDsub hd)
  · have li' : LinearIndependent ℝ (fun d : D => f (d : B →₀ ℝ)) :=
      hDli.map' f (LinearMap.ker_eq_bot.mpr hinj)
    let e : D ≃ (D.image f) := Equiv.ofBijective (fun d => ⟨f d, Finset.mem_image_of_mem f d.2⟩)
      ⟨fun a c h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => by
        obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨a, ha⟩, Subtype.ext hay⟩⟩
    exact (linearIndependent_equiv e).mp li'
  · intro γ hγ
    have hβ := pos_transport cs hSP' b v _ h21 hsv γ hγ
    obtain ⟨c, hc0, hc⟩ := hDcomb _ hβ
    refine ⟨fun e => c (f e), ?_, ?_⟩
    · intro e he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      show 0 ≤ c (f (f d))
      rw [hff]
      exact hc0 d hd
    · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      have : γ = f (f γ) := (hff γ).symm
      rw [this, hc, map_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      show f (c d • d) = c (f (f d)) • f d
      rw [hff, map_smul]

namespace P2HITR

def UNIT_P2HITR : Prop :=
  HITSS → P2BJVP.HIT

end P2HITR

namespace P2HITRAux

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem reflLen_mul_le (x y : W) : PRINTBR.reflLen cs (x * y) ≤ PRINTBR.reflLen cs x + PRINTBR.reflLen cs y := by
  obtain ⟨l1, h1, r1, p1⟩ := F9.Carter.exists_list_reflLength cs x
  obtain ⟨l2, h2, r2, p2⟩ := F9.Carter.exists_list_reflLength cs y
  have := F9.Carter.reflLength_le_length cs (l1 ++ l2)
    (fun t ht => (List.mem_append.mp ht).elim (r1 t) (r2 t)) (by rw [List.prod_append, p1, p2])
  rw [List.length_append, h1, h2] at this
  exact this

theorem reflLen_simple (i : B) : PRINTBR.reflLen cs (cs.simple i) = 1 := by
  have u : PRINTBR.reflLen cs (cs.simple i) ≤ 1 :=
    F9.Carter.reflLength_le_length cs [cs.simple i] (by simpa using cs.isReflection_simple i) (by simp)
  have l : PRINTBR.reflLen cs (cs.simple i) ≠ 0 := by
    intro h0
    obtain ⟨ts, hlen, -, hprod⟩ := F9.Carter.exists_list_reflLength cs (cs.simple i)
    have : ts = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
    subst this
    have h1 : cs.simple i = 1 := by rw [← hprod]; rfl
    have h2 := cs.length_simple i
    rw [h1, cs.length_one] at h2
    exact absurd h2 (by decide)
  omega

end P2HITRAux

open P2HITRAux in
theorem P2HITR.unitProof_P2HITR : P2HITR.UNIT_P2HITR := by
  intro hSS B W _ _ _ _ M cs b r hl v hv hs
  have hs' : PRINTBR.reflLen cs (cs.simple b * v) + 1 = PRINTBR.reflLen cs v := by
    have h := hs
    unfold PRINTBR.absOrd at h
    rw [cs.inv_simple, reflLen_simple] at h
    omega
  refine ⟨?_, hs', hSS B W M cs b r hl v hv hs⟩
  unfold PRINTBR.absOrd at hv ⊢
  set c := cs.wordProd (b :: r)
  have e : (cs.simple b * v)⁻¹ * c = (v⁻¹ * cs.simple b * v⁻¹⁻¹) * (v⁻¹ * c) := by
    rw [mul_inv_rev, cs.inv_simple]; group
  have hrefl : cs.IsReflection (v⁻¹ * cs.simple b * v⁻¹⁻¹) := ⟨v⁻¹, b, rfl⟩
  have up := F9.Carter.reflLength_mul_le cs hrefl (v⁻¹ * c)
  rw [← e] at up
  have lo := reflLen_mul_le cs (cs.simple b * v) ((cs.simple b * v)⁻¹ * c)
  rw [mul_inv_cancel_left] at lo
  have up' : PRINTBR.reflLen cs ((cs.simple b * v)⁻¹ * c) ≤ PRINTBR.reflLen cs (v⁻¹ * c) + 1 := up
  omega

namespace P2BJVH

def UNIT_P2BJVH : Prop :=
  P2HITR.HITSS →
    P2BJVP.PROP ∧ ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B)
      (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), P2BJV.HBJV cs χ

end P2BJVH

theorem P2BJVH.unitProof_P2BJVH : P2BJVH.UNIT_P2BJVH := fun hSS =>
  P2BJVP.unitProof_P2BJVP (P2NOHIT.unitProof_P2NOHIT P2SPERM.unitProof_P2SPERM P2REFLP.unitProof_P2REFLP)
    (P2HITR.unitProof_P2HITR hSS) (P2SRCHR.unitProof_P2SRCHR P2SRCHR.fixc0_proof)

namespace P2INTCH

def UNIT_P2INTCH : Prop :=
  P2HITR.HITSS → ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), P2BJV.HPARAB cs → P2BJV.HSIMPTR cs → P2INTC.HBESSIS cs χ

end P2INTCH

theorem P2INTCH.unitProof_P2INTCH : P2INTCH.UNIT_P2INTCH := by
  intro hSS B W _ _ _ _ M cs χ hP hS
  exact P2BJV.unitProof_P2BJV B W M cs χ ((P2BJVH.unitProof_P2BJVH hSS).2 B W M cs χ) hP hS

namespace P2HITC

def UNIT_P2HITC : Prop :=
  HITCONE → P2HITR.HITSS

end P2HITC

open P2HITRAux P2NOHITAux in
theorem P2HITC.unitProof_P2HITC : P2HITC.UNIT_P2HITC := by
  intro hC B W _ _ _ _ M cs b r hl v hv hs D hD
  have hs1 : PRINTBR.reflLen cs (cs.simple b) = 1 := reflLen_simple cs b
  -- ell((cs.simple b) v) + 1 = ell(v)
  have hsv : PRINTBR.reflLen cs ((cs.simple b) * v) + 1 = PRINTBR.reflLen cs v := by
    have h := hs
    unfold PRINTBR.absOrd at h
    rw [cs.inv_simple, hs1] at h
    omega
  -- (cs.simple b) is not in ncPar ((cs.simple b) v)
  have hsu : (cs.simple b) ∉ PRINTBR.ncPar cs ((cs.simple b) * v) := by
    intro h
    have h2 := P2REFLP.unitProof_P2REFLP B W M cs ((cs.simple b) * v) b h
    unfold PRINTBR.absOrd at h2
    rw [cs.inv_simple, hs1, cs.simple_mul_simple_cancel_left] at h2
    omega
  -- Fix(v) ≤ Fix((cs.simple b)) and Fix(v) ≤ Fix((cs.simple b) v)
  have hfs : PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs (cs.simple b) := by
    rw [HXP2INTAux.fixSp_eq_inf_of_absOrd cs hs]; exact inf_le_left
  have huv : PRINTBR.absOrd cs ((cs.simple b) * v) v := by
    unfold PRINTBR.absOrd
    have e : ((cs.simple b) * v)⁻¹ * v = v⁻¹ * (cs.simple b) * v⁻¹⁻¹ := by rw [mul_inv_rev, cs.inv_simple]; group
    rw [e]
    have hr1 : PRINTBR.reflLen cs (v⁻¹ * (cs.simple b) * v⁻¹⁻¹) ≤ 1 :=
      F9.Carter.reflLength_le_length cs [v⁻¹ * (cs.simple b) * v⁻¹⁻¹] (fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨v⁻¹, b, rfl⟩) (by simp)
    have hr2 := reflLen_mul_le cs ((cs.simple b) * v) (((cs.simple b) * v)⁻¹ * v)
    rw [mul_inv_cancel_left, e] at hr2
    omega
  have hfu : PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs ((cs.simple b) * v) := by
    rw [HXP2INTAux.fixSp_eq_inf_of_absOrd cs huv]; exact inf_le_left
  obtain ⟨hDsub, hDli, hDc⟩ := hD
  -- every root of D is B-orthogonal to Fix((cs.simple b) v)
  have horth : ∀ d ∈ D, ∀ x ∈ PRINTBR.fixSp cs ((cs.simple b) * v), F16.CoxeterMatrix.geometricForm M d x = 0 := by
    intro d hd x hx
    obtain ⟨-, t, ht, w, i, hw, rfl⟩ := hDsub hd
    have hxt : x ∈ PRINTBR.fixSp cs (w * cs.simple i * w⁻¹) := ht hx
    rw [mem_fixSp, F16.Glue.geometricRepresentation_conj_apply, hw] at hxt
    have h2 : (2 * F16.CoxeterMatrix.geometricForm M d x) • d = 0 := by
      have := congrArg (fun y => x - y) hxt
      simpa using this
    have hd0 : d ≠ 0 := by
      rw [← hw]; exact F16.Glue.root_ne_zero cs ⟨w, i, rfl⟩
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hd0
  -- alpha_b is not in the span of D
  have hspan : (F16.simpleRoot b) ∉ Submodule.span ℝ (↑D : Set (B →₀ ℝ)) := by
    intro hα
    apply hsu
    show PRINTBR.fixSp cs ((cs.simple b) * v) ≤ PRINTBR.fixSp cs (cs.simple b)
    intro x hx
    have hker : Submodule.span ℝ (↑D : Set (B →₀ ℝ)) ≤
        LinearMap.ker ((F16.CoxeterMatrix.geometricForm M).flip x) := by
      rw [Submodule.span_le]
      intro d hd
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
      exact horth d hd x hx
    have h0 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot b) x = 0 := by
      have := hker hα
      rw [LinearMap.mem_ker] at this
      exact this
    rw [mem_fixSp, F16.Glue.geometricRepresentation_simple_apply]
    simp [h0]
  have hαD : (F16.simpleRoot b) ∉ D := fun h => hspan (Submodule.subset_span h)
  refine ⟨hαD, ?_, ?_, hC B W M cs b r hl v hv hs D ⟨hDsub, hDli, hDc⟩⟩
  · intro x hx
    rw [Finset.coe_insert] at hx
    rcases hx with rfl | hx
    · refine ⟨⟨F16.Glue.simpleRoot_mem_roots cs b, ?_⟩, (cs.simple b), ?_, 1, b, ?_, by simp⟩
      · intro k
        simp only [F16.simpleRoot, Finsupp.single_apply]
        split_ifs <;> norm_num
      · show PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs (cs.simple b)
        exact hfs
      · exact F16.Glue.geometricRepresentation_one_apply cs _
    · obtain ⟨hp, t, ht, hr⟩ := hDsub hx
      exact ⟨hp, t, le_trans hfu ht, hr⟩
  · show LinearIndepOn ℝ id (↑(insert (F16.simpleRoot b) D) : Set (B →₀ ℝ))
    rw [Finset.coe_insert]
    exact (linearIndepOn_id_insert (fun h => hαD h)).mpr ⟨(hDli : LinearIndepOn ℝ id (↑D : Set (B →₀ ℝ))), hspan⟩

namespace P2PARABAux

section Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

theorem mem_fixSp (w : W) (x : B →₀ ℝ) : x ∈ PRINTBR.fixSp cs w ↔ σ w x = x := by
  unfold PRINTBR.fixSp
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- The pointwise fixer of a set of vectors, as a subgroup. -/
def fixer (U : Set (B →₀ ℝ)) : Subgroup W where
  carrier := {u | ∀ z ∈ U, σ u z = z}
  mul_mem' := by
    intro a b ha hb
    show ∀ z ∈ U, σ (a * b) z = z
    intro z hz
    rw [F16.Glue.geometricRepresentation_mul_apply, hb z hz, ha z hz]
  one_mem' := by
    show ∀ z ∈ U, σ 1 z = z
    intro z _
    exact F16.Glue.geometricRepresentation_one_apply cs z
  inv_mem' := by
    intro a ha
    show ∀ z ∈ U, σ a⁻¹ z = z
    intro z hz
    have h := F16.Glue.geometricRepresentation_inv_apply_apply cs a z
    rwa [ha z hz] at h

/-- A nonnegative vector pairs nonnegatively with a dominant vector. -/
theorem form_nonneg [Fintype B] (v y : B →₀ ℝ) (hv : F16.IsNonneg v)
    (hy : ∀ i, 0 ≤ Bf (F16.simpleRoot i) y) : 0 ≤ Bf v y := by
  rw [← Finsupp.univ_sum_single v, map_sum, LinearMap.sum_apply]
  apply Finset.sum_nonneg
  intro i _
  have hs : Finsupp.single i (v i) = v i • F16.simpleRoot i := by
    simp [F16.simpleRoot]
  rw [hs, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (hv i) (hy i)

/-- Every vector has a dominant conjugate (W finite): maximise the coordinate sum over the orbit. -/
theorem exists_dom [Finite W] (x : B →₀ ℝ) :
    ∃ h : W, ∀ i, 0 ≤ Bf (F16.simpleRoot i) (σ h x) := by
  obtain ⟨h, hh⟩ := Finite.exists_max
    (fun g : W => Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ g x))
  refine ⟨h, fun i => ?_⟩
  have h1 : Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ (cs.simple i * h) x) ≤
      Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ h x) := hh _
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply,
    map_sub, map_smul] at h1
  have h2 : Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (F16.simpleRoot i) = 1 := by
    simp [F16.simpleRoot, Finsupp.linearCombination_single]
  rw [h2, smul_eq_mul, mul_one] at h1
  linarith

/-- The stabiliser of a dominant vector `y` lies in the standard parabolic subgroup of the simple roots orthogonal to `y`. -/
theorem stab_dom [Fintype B] (y : B →₀ ℝ) (hy : ∀ i, 0 ≤ Bf (F16.simpleRoot i) y) :
    ∀ n : ℕ, ∀ u : W, cs.length u = n → σ u y = y →
      u ∈ F16.parabolic cs {i | Bf (F16.simpleRoot i) y = 0} := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro u hlen hu
  by_cases h1 : u = 1
  · rw [h1]; exact Subgroup.one_mem _
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
  have hi' : cs.length (u * cs.simple i) < cs.length u := hi
  have hneg : F16.IsNonneg (-(σ u (F16.simpleRoot i))) := by
    have h2 : cs.length (u * cs.simple i) < cs.length (u * cs.simple i * cs.simple i) := by
      rw [cs.simple_mul_simple_cancel_right]; exact hi'
    have := F16.Glue.nonneg_of_length_lt cs _ i h2
    rwa [F16.Glue.geometricRepresentation_mul_simple_simpleRoot] at this
  have hle : 0 ≤ Bf (-(σ u (F16.simpleRoot i))) y := form_nonneg _ y hneg hy
  have heq : Bf (σ u (F16.simpleRoot i)) y = Bf (F16.simpleRoot i) y := by
    conv_lhs => rw [← hu]
    exact F16.Glue.geometricForm_geometricRepresentation cs u _ _
  rw [map_neg, LinearMap.neg_apply, heq] at hle
  have h0 : Bf (F16.simpleRoot i) y = 0 := le_antisymm (by linarith) (hy i)
  have hsy : σ (cs.simple i) y = y := by
    rw [F16.Glue.geometricRepresentation_simple_apply, h0]; simp
  have hu' : σ (u * cs.simple i) y = y := by
    rw [F16.Glue.geometricRepresentation_mul_apply, hsy, hu]
  have hmem := ih _ (by rw [← hlen]; exact hi') (u * cs.simple i) rfl hu'
  have hsi : cs.simple i ∈ F16.parabolic cs {i | Bf (F16.simpleRoot i) y = 0} :=
    F16.Glue.simple_mem_parabolic cs (show i ∈ {i | Bf (F16.simpleRoot i) y = 0} from h0)
  have := Subgroup.mul_mem _ hmem hsi
  rwa [cs.simple_mul_simple_cancel_right] at this

/-- A real vector space is not covered by the kernels of finitely many nonzero linear functionals. -/
theorem exists_avoid {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type} [Finite ι] (f : ι → E →ₗ[ℝ] ℝ)
    (hf : ∀ i, ∃ z, f i z ≠ 0) : ∃ x, ∀ i, f i x ≠ 0 := by
  have hcov : (⋃ i, (LinearMap.ker (f i) : Set E)) ≠ Set.univ := by
    intro hc
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
    obtain ⟨z, hz⟩ := hf i
    apply hz
    have hzk : z ∈ LinearMap.ker (f i) := by rw [hi]; exact Submodule.mem_top
    exact LinearMap.mem_ker.1 hzk
  by_contra hno
  push_neg at hno
  apply hcov
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := hno x
  exact Set.mem_iUnion.2 ⟨i, (SetLike.mem_coe).2 (LinearMap.mem_ker.2 hi)⟩

/-- A generic vector of a subspace `U`: a root orthogonal to it is orthogonal to all of `U` (W finite; a real vector space
is not a finite union of proper subspaces). -/
theorem exists_generic [Finite W] [Finite B] (U : Submodule ℝ (B →₀ ℝ)) :
    ∃ x0 ∈ U, ∀ (g : W) (j : B), Bf (σ g (F16.simpleRoot j)) x0 = 0 →
      ∀ z ∈ U, Bf (σ g (F16.simpleRoot j)) z = 0 := by
  have hf : ∀ p : {p : W × B // ∃ z ∈ U, Bf (σ p.1 (F16.simpleRoot p.2)) z ≠ 0},
      ∃ z : U, ((Bf (σ p.1.1 (F16.simpleRoot p.1.2))).comp U.subtype) z ≠ 0 := by
    intro p
    obtain ⟨z, hz, hne⟩ := p.2
    exact ⟨⟨z, hz⟩, hne⟩
  obtain ⟨x, hx⟩ := exists_avoid (E := U)
    (ι := {p : W × B // ∃ z ∈ U, Bf (σ p.1 (F16.simpleRoot p.2)) z ≠ 0})
    (fun p => (Bf (σ p.1.1 (F16.simpleRoot p.1.2))).comp U.subtype) hf
  refine ⟨(x : B →₀ ℝ), x.2, fun g j h0 z hz => ?_⟩
  by_contra hne
  exact hx (⟨(g, j), z, hz, hne⟩ : {p : W × B // ∃ z ∈ U, Bf (σ p.1 (F16.simpleRoot p.2)) z ≠ 0}) h0

theorem hparab [Finite W] (w : W) : ∃ (g : W) (J : Set B), ∀ u : W,
    u ∈ PRINTBR.ncPar cs w ↔ g⁻¹ * u * g ∈ F16.parabolic cs J := by
  classical
  have : Finite B := F16.Glue.finite_index cs
  haveI : Fintype B := Fintype.ofFinite B
  obtain ⟨x0, hx0U, hgen⟩ := exists_generic cs (PRINTBR.fixSp cs w)
  obtain ⟨h, hdom⟩ := exists_dom cs x0
  refine ⟨h⁻¹, {i | Bf (F16.simpleRoot i) (σ h x0) = 0}, fun u => ?_⟩
  rw [inv_inv]
  constructor
  · intro hu
    have hu' : PRINTBR.fixSp cs w ≤ PRINTBR.fixSp cs u := hu
    have hx : σ u x0 = x0 := (mem_fixSp cs u x0).1 (hu' hx0U)
    refine stab_dom cs (σ h x0) hdom _ _ rfl ?_
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply, hx]
  · intro hv
    have hle : F16.parabolic cs {i | Bf (F16.simpleRoot i) (σ h x0) = 0} ≤
        Subgroup.comap (MulAut.conj h⁻¹).toMonoidHom (fixer cs (PRINTBR.fixSp cs w : Set (B →₀ ℝ))) := by
      unfold F16.parabolic
      rw [Subgroup.closure_le]
      rintro _ ⟨j, hj, rfl⟩
      show ∀ z ∈ (PRINTBR.fixSp cs w : Set (B →₀ ℝ)), σ (h⁻¹ * cs.simple j * h⁻¹⁻¹) z = z
      intro z hz
      have hj0 : Bf (σ h⁻¹ (F16.simpleRoot j)) x0 = 0 := by
        rw [← F16.Glue.geometricForm_geometricRepresentation cs h,
          F16.Glue.geometricRepresentation_apply_inv_apply]
        exact hj
      have h0 := hgen h⁻¹ j hj0 z hz
      rw [F16.Glue.geometricRepresentation_conj_apply, h0]
      simp
    have hmem := hle hv
    have hfix : ∀ z ∈ (PRINTBR.fixSp cs w : Set (B →₀ ℝ)), σ (h⁻¹ * (h * u * h⁻¹) * h⁻¹⁻¹) z = z := hmem
    show PRINTBR.fixSp cs w ≤ PRINTBR.fixSp cs u
    intro z hz
    rw [mem_fixSp]
    have := hfix z hz
    rwa [show h⁻¹ * (h * u * h⁻¹) * h⁻¹⁻¹ = u by group] at this

end Gen

end P2PARABAux

namespace P2SIMPTRAux

section Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

/-- A nonnegative vector pairs nonnegatively with a dominant vector. -/
theorem form_nonneg [Fintype B] (v y : B →₀ ℝ) (hv : F16.IsNonneg v)
    (hy : ∀ i, 0 ≤ Bf (F16.simpleRoot i) y) : 0 ≤ Bf v y := by
  rw [← Finsupp.univ_sum_single v, map_sum, LinearMap.sum_apply]
  apply Finset.sum_nonneg
  intro i _
  have hs : Finsupp.single i (v i) = v i • F16.simpleRoot i := by
    simp [F16.simpleRoot]
  rw [hs, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (hv i) (hy i)

/-- Every vector has a dominant conjugate (W finite): maximise the coordinate sum over the orbit. -/
theorem exists_dom [Finite W] (x : B →₀ ℝ) :
    ∃ h : W, ∀ i, 0 ≤ Bf (F16.simpleRoot i) (σ h x) := by
  obtain ⟨h, hh⟩ := Finite.exists_max
    (fun g : W => Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ g x))
  refine ⟨h, fun i => ?_⟩
  have h1 : Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ (cs.simple i * h) x) ≤
      Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ h x) := hh _
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply,
    map_sub, map_smul] at h1
  have h2 : Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (F16.simpleRoot i) = 1 := by
    simp [F16.simpleRoot, Finsupp.linearCombination_single]
  rw [h2, smul_eq_mul, mul_one] at h1
  linarith

/-- A real vector space is not covered by the kernels of finitely many nonzero linear functionals. -/
theorem exists_avoid {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type} [Finite ι] (f : ι → E →ₗ[ℝ] ℝ)
    (hf : ∀ i, ∃ z, f i z ≠ 0) : ∃ x, ∀ i, f i x ≠ 0 := by
  have hcov : (⋃ i, (LinearMap.ker (f i) : Set E)) ≠ Set.univ := by
    intro hc
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
    obtain ⟨z, hz⟩ := hf i
    apply hz
    have hzk : z ∈ LinearMap.ker (f i) := by rw [hi]; exact Submodule.mem_top
    exact LinearMap.mem_ker.1 hzk
  by_contra hno
  push_neg at hno
  apply hcov
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := hno x
  exact Set.mem_iUnion.2 ⟨i, (SetLike.mem_coe).2 (LinearMap.mem_ker.2 hi)⟩

/-- Every root is nonnegative or nonpositive. -/
theorem root_dich (w : W) (k : B) :
    F16.IsNonneg (σ w (F16.simpleRoot k)) ∨ F16.IsNonneg (-(σ w (F16.simpleRoot k))) := by
  rcases cs.length_mul_simple w k with h | h
  · left
    exact F16.Glue.nonneg_of_length_lt cs w k (by omega)
  · right
    have h2 : cs.length (w * cs.simple k) < cs.length (w * cs.simple k * cs.simple k) := by
      rw [cs.simple_mul_simple_cancel_right]; omega
    have := F16.Glue.nonneg_of_length_lt cs _ k h2
    rw [F16.Glue.geometricRepresentation_mul_simple_simpleRoot] at this
    exact this

theorem form_inv (h : W) (a b : B →₀ ℝ) : Bf (σ h⁻¹ a) b = Bf a (σ h b) := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs h, F16.Glue.geometricRepresentation_apply_inv_apply]

/-- A regular dominant vector orthogonal to no root (W finite). -/
theorem exists_regular [Finite W] [Fintype B] :
    ∃ x : B →₀ ℝ, (∀ (w : W) (k : B), Bf (σ w (F16.simpleRoot k)) x ≠ 0) ∧
      ∀ i, 0 < Bf (F16.simpleRoot i) x := by
  have hf : ∀ p : W × B, ∃ z : B →₀ ℝ, (Bf (σ p.1 (F16.simpleRoot p.2))) z ≠ 0 := by
    intro p
    refine ⟨σ p.1 (F16.simpleRoot p.2), ?_⟩
    rw [F16.Glue.geometricForm_root_self]; exact one_ne_zero
  obtain ⟨x0, hx0⟩ := exists_avoid (E := B →₀ ℝ) (ι := W × B) (fun p => Bf (σ p.1 (F16.simpleRoot p.2))) hf
  obtain ⟨h, hh⟩ := exists_dom cs x0
  have hgen : ∀ (w : W) (k : B), Bf (σ w (F16.simpleRoot k)) (σ h x0) ≠ 0 := by
    intro w k
    rw [← form_inv cs h, ← F16.Glue.geometricRepresentation_mul_apply]
    exact hx0 (h⁻¹ * w, k)
  refine ⟨σ h x0, hgen, fun i => lt_of_le_of_ne (hh i) ?_⟩
  have := hgen 1 i
  rw [F16.Glue.geometricRepresentation_one_apply] at this
  exact fun h0 => this h0.symm

theorem pos_of_form [Fintype B] (x : B →₀ ℝ) (hx : ∀ i, 0 < Bf (F16.simpleRoot i) x) (w : W) (k : B)
    (h : 0 < Bf (σ w (F16.simpleRoot k)) x) : F16.IsNonneg (σ w (F16.simpleRoot k)) := by
  rcases root_dich cs w k with h1 | h1
  · exact h1
  · exfalso
    have := form_nonneg _ x h1 (fun i => (hx i).le)
    rw [map_neg, LinearMap.neg_apply] at this
    linarith

theorem form_pos [Fintype B] (x : B →₀ ℝ) (hgen : ∀ (w : W) (k : B), Bf (σ w (F16.simpleRoot k)) x ≠ 0)
    (hx : ∀ i, 0 < Bf (F16.simpleRoot i) x) (w : W) (k : B) (h : F16.IsNonneg (σ w (F16.simpleRoot k))) :
    0 < Bf (σ w (F16.simpleRoot k)) x :=
  lt_of_le_of_ne (form_nonneg _ x h (fun i => (hx i).le)) (fun h0 => hgen w k h0.symm)

/-- The elements that leave every coordinate outside `J` unchanged, as a subgroup. -/
def coordFix (J : Set B) : Subgroup W where
  carrier := {u | ∀ (v : B →₀ ℝ) (i : B), i ∉ J → (σ u v) i = v i}
  mul_mem' := by
    intro a b ha hb
    show ∀ (v : B →₀ ℝ) (i : B), i ∉ J → (σ (a * b) v) i = v i
    intro v i hi
    rw [F16.Glue.geometricRepresentation_mul_apply, ha _ i hi, hb v i hi]
  one_mem' := by
    show ∀ (v : B →₀ ℝ) (i : B), i ∉ J → (σ 1 v) i = v i
    intro v i _
    rw [F16.Glue.geometricRepresentation_one_apply]
  inv_mem' := by
    intro a ha
    show ∀ (v : B →₀ ℝ) (i : B), i ∉ J → (σ a⁻¹ v) i = v i
    intro v i hi
    have h := ha (σ a⁻¹ v) i hi
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
    exact h.symm

theorem parabolic_le_coordFix (J : Set B) : F16.parabolic cs J ≤ coordFix cs J := by
  unfold F16.parabolic
  rw [Subgroup.closure_le]
  rintro _ ⟨j, hj, rfl⟩
  show ∀ (v : B →₀ ℝ) (i : B), i ∉ J → (σ (cs.simple j) v) i = v i
  intro v i hi
  have hij : j ≠ i := fun h => hi (h ▸ hj)
  rw [F16.Glue.geometricRepresentation_simple_apply]
  simp [F16.simpleRoot, Finsupp.single_apply, hij]

/-- A root whose reflection lies in `W_J` has support in `J`. -/
theorem support_of_refl (J : Set B) (w : W) (k : B)
    (hu : w * cs.simple k * w⁻¹ ∈ F16.parabolic cs J) (i : B) (hi : i ∉ J) :
    (σ w (F16.simpleRoot k)) i = 0 := by
  have h0 : w * cs.simple k * w⁻¹ ∈ coordFix cs J := parabolic_le_coordFix cs J hu
  have h1 : (σ (w * cs.simple k * w⁻¹) (σ w (F16.simpleRoot k))) i = (σ w (F16.simpleRoot k)) i := h0 _ i hi
  rw [F16.Glue.geometricRepresentation_conj_apply, F16.Glue.geometricForm_root_self] at h1
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h1
  linarith

theorem expand_apply [Fintype B] (t : W) (γ : B →₀ ℝ) :
    σ t γ = ∑ i, γ i • σ t (F16.simpleRoot i) := by
  conv_lhs => rw [← Finsupp.univ_sum_single γ]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show Finsupp.single i (γ i) = γ i • F16.simpleRoot i by simp [F16.simpleRoot], map_smul]

theorem hsimptr [Finite W] (g : W) (J : Set B) (P : Set W)
    (hP : ∀ u : W, u ∈ P ↔ g⁻¹ * u * g ∈ F16.parabolic cs J)
    (D : Finset (B →₀ ℝ)) (hD : P2BJV.IsSimpleSysOf cs P D) :
    ∃ p ∈ P, ∀ β : B →₀ ℝ, β ∈ D ↔ ∃ j ∈ J, σ (p * g) (F16.simpleRoot j) = β := by
  classical
  have : Finite B := F16.Glue.finite_index cs
  haveI : Fintype B := Fintype.ofFinite B
  obtain ⟨x, hgen, hreg⟩ := exists_regular cs
  -- Step 1: an element `q` of `W_J` making `σ (g q⁻¹) α_j` positive for `j ∈ J`
  obtain ⟨q, hq⟩ := Finite.exists_max
    (fun q : F16.parabolic cs J => Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ (q : W) (σ g⁻¹ x)))
  have hdomJ : ∀ j ∈ J, 0 ≤ Bf (F16.simpleRoot j) (σ (q : W) (σ g⁻¹ x)) := by
    intro j hj
    have h1 : Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ (cs.simple j * (q : W)) (σ g⁻¹ x)) ≤
        Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ (q : W) (σ g⁻¹ x)) :=
      hq ⟨cs.simple j * q, Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic cs hj) q.2⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply,
      map_sub, map_smul] at h1
    have h2 : Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (F16.simpleRoot j) = 1 := by
      simp [F16.simpleRoot, Finsupp.linearCombination_single]
    rw [h2, smul_eq_mul, mul_one] at h1
    linarith
  obtain ⟨t, ht⟩ : ∃ t : W, t = g * (q : W)⁻¹ := ⟨_, rfl⟩
  have hpos : ∀ j ∈ J, 0 < Bf (σ t (F16.simpleRoot j)) x := by
    intro j hj
    have h3 : Bf (σ t (F16.simpleRoot j)) x = Bf (F16.simpleRoot j) (σ (q : W) (σ g⁻¹ x)) := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← form_inv cs, ht, mul_inv_rev, inv_inv]
    rw [h3]
    exact lt_of_le_of_ne (hdomJ j hj) (fun h0 => hgen t j (h3.trans h0.symm))
  have hnn : ∀ j ∈ J, F16.IsNonneg (σ t (F16.simpleRoot j)) :=
    fun j hj => pos_of_form cs x hreg t j (hpos j hj)
  have hqinv : (q : W)⁻¹ ∈ F16.parabolic cs J := Subgroup.inv_mem _ q.2
  have hpP : t * g⁻¹ ∈ P := by
    rw [hP, show g⁻¹ * (t * g⁻¹) * g = (q : W)⁻¹ by rw [ht]; group]
    exact hqinv
  have hconj : ∀ u ∈ P, t⁻¹ * u * t ∈ F16.parabolic cs J := by
    intro u hu
    have h1 := (hP u).1 hu
    rw [show t⁻¹ * u * t = (q : W) * (g⁻¹ * u * g) * (q : W)⁻¹ by rw [ht]; group]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ q.2 h1) hqinv
  -- Step 2: every root of `Π(P)` is `σ t` of a nonnegative vector supported in `J`
  have hkey : ∀ β ∈ P2BJV.posRootsIn cs P,
      (∀ i, i ∉ J → (σ t⁻¹ β) i = 0) ∧ F16.IsNonneg (σ t⁻¹ β) := by
    rintro β ⟨⟨_, hβnn⟩, t', ht'P, w', k', hw', rfl⟩
    subst hw'
    have hγ : σ t⁻¹ (σ w' (F16.simpleRoot k')) = σ (t⁻¹ * w') (F16.simpleRoot k') :=
      (F16.Glue.geometricRepresentation_mul_apply cs _ _ _).symm
    have hu : (t⁻¹ * w') * cs.simple k' * (t⁻¹ * w')⁻¹ ∈ F16.parabolic cs J := by
      have h5 := hconj _ ht'P
      rwa [show t⁻¹ * (w' * cs.simple k' * w'⁻¹) * t = (t⁻¹ * w') * cs.simple k' * (t⁻¹ * w')⁻¹ by group] at h5
    have hsupp : ∀ i, i ∉ J → (σ t⁻¹ (σ w' (F16.simpleRoot k'))) i = 0 := by
      intro i hi; rw [hγ]; exact support_of_refl cs J _ k' hu i hi
    refine ⟨hsupp, ?_⟩
    rw [hγ]
    rcases root_dich cs (t⁻¹ * w') k' with h1 | h1
    · exact h1
    · exfalso
      have hβpos : 0 < Bf (σ w' (F16.simpleRoot k')) x := form_pos cs x hgen hreg w' k' hβnn
      have hexp : σ w' (F16.simpleRoot k') =
          ∑ i, (σ (t⁻¹ * w') (F16.simpleRoot k')) i • σ t (F16.simpleRoot i) := by
        rw [← expand_apply cs t, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
      have hle : Bf (σ w' (F16.simpleRoot k')) x ≤ 0 := by
        rw [hexp, map_sum, LinearMap.sum_apply]
        apply Finset.sum_nonpos
        intro i _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ J
        · have h6 := h1 i
          rw [Finsupp.neg_apply] at h6
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hpos i hi).le
        · rw [← hγ, hsupp i hi, zero_mul]
      linarith
  -- Step 3: `σ t α_j` lies in `Π(P)` and in `D` for `j ∈ J`
  have he : ∀ j ∈ J, σ t (F16.simpleRoot j) ∈ P2BJV.posRootsIn cs P := by
    intro j hj
    refine ⟨⟨⟨t, j, rfl⟩, hnn j hj⟩, t * cs.simple j * t⁻¹, ?_, t, j, rfl, rfl⟩
    rw [hP, show g⁻¹ * (t * cs.simple j * t⁻¹) * g = (q : W)⁻¹ * cs.simple j * (q : W) by rw [ht]; group]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hqinv (F16.Glue.simple_mem_parabolic cs hj)) q.2
  have hγnn : ∀ d ∈ D, F16.IsNonneg (σ t⁻¹ d) := fun d hd => (hkey d (hD.1 (Finset.mem_coe.2 hd))).2
  have heD : ∀ j ∈ J, σ t (F16.simpleRoot j) ∈ D := by
    intro j hj
    obtain ⟨c, hc0, hc⟩ := hD.2.2 _ (he j hj)
    have hα : F16.simpleRoot j = ∑ d ∈ D, c d • σ t⁻¹ d := by
      have h7 := congrArg (σ t⁻¹) hc
      rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at h7
      rw [h7]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [map_smul]
    have hcoord : ∀ i, (F16.simpleRoot j : B →₀ ℝ) i = ∑ d ∈ D, c d * (σ t⁻¹ d) i := by
      intro i
      conv_lhs => rw [hα]
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, smul_eq_mul]
    have h1 : ∑ d ∈ D, c d * (σ t⁻¹ d) j ≠ 0 := by
      rw [← hcoord j]; simp [F16.simpleRoot]
    obtain ⟨d, hdD, hd0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hcd : c d ≠ 0 := fun h => hd0 (by rw [h, zero_mul])
    have hzero : ∀ i, i ≠ j → (σ t⁻¹ d) i = 0 := by
      intro i hij
      have h2 : ∑ d ∈ D, c d * (σ t⁻¹ d) i = 0 := by
        rw [← hcoord i]; simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hij]
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun d' hd' => mul_nonneg (hc0 d' hd') (hγnn d' hd' i))).1 h2 d hdD
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hcd
      · exact h
    have hγd : σ t⁻¹ d = (σ t⁻¹ d) j • F16.simpleRoot j := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [F16.simpleRoot]
      · rw [hzero i hij]; simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hij]
    obtain ⟨⟨⟨wd, kd, hwd⟩, _⟩, _⟩ := hD.1 (Finset.mem_coe.2 hdD)
    have hn : Bf (σ t⁻¹ d) (σ t⁻¹ d) = 1 := by
      rw [F16.Glue.geometricForm_geometricRepresentation, ← hwd, F16.Glue.geometricForm_root_self]
    rw [hγd] at hn
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self] at hn
    have hj1 : (σ t⁻¹ d) j = 1 := by nlinarith [hγnn d hdD j]
    have h8 : σ t⁻¹ d = F16.simpleRoot j := by rw [hγd, hj1, one_smul]
    have hdt : d = σ t (F16.simpleRoot j) := by
      rw [← h8, F16.Glue.geometricRepresentation_apply_inv_apply]
    rw [← hdt]; exact hdD
  -- Step 4: every element of `D` is some `σ t α_j` (linear independence of `D`)
  refine ⟨t * g⁻¹, hpP, ?_⟩
  rw [show t * g⁻¹ * g = t by group]
  intro β
  constructor
  · intro hβD
    by_contra hno
    push_neg at hno
    have hnot := hD.2.1.notMem_span_image (s := {y : D | (y : B →₀ ℝ) ≠ β}) (x := ⟨β, hβD⟩) (by simp)
    apply hnot
    have hexp : β = ∑ i, (σ t⁻¹ β) i • σ t (F16.simpleRoot i) := by
      rw [← expand_apply cs t, F16.Glue.geometricRepresentation_apply_inv_apply]
    have hmem : ∑ i, (σ t⁻¹ β) i • σ t (F16.simpleRoot i) ∈
        Submodule.span ℝ ((fun y : D => (y : B →₀ ℝ)) '' {y : D | (y : B →₀ ℝ) ≠ β}) := by
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i ∈ J
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        exact ⟨⟨σ t (F16.simpleRoot i), heD i hi⟩, hno i hi, rfl⟩
      · rw [(hkey β (hD.1 (Finset.mem_coe.2 hβD))).1 i hi, zero_smul]
        exact Submodule.zero_mem _
    rw [← hexp] at hmem
    exact hmem
  · rintro ⟨j, hj, rfl⟩
    exact heD j hj

end Gen

end P2SIMPTRAux

namespace P2SSYSAux

open P2SIMPTRAux

section Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

/-- The frame of a conjugate parabolic subgroup `P = g W_J g⁻¹`: an element `t` with `σ t α_j ∈ Π(P)` for `j ∈ J`, and every
root of `Π(P)` equal to `σ t` of a nonnegative vector supported in `J` (W finite). -/
theorem frame [Finite W] [Fintype B] (g : W) (J : Set B) (P : Set W)
    (hP : ∀ u : W, u ∈ P ↔ g⁻¹ * u * g ∈ F16.parabolic cs J) :
    ∃ t : W, (∀ j ∈ J, σ t (F16.simpleRoot j) ∈ P2BJV.posRootsIn cs P) ∧
      ∀ β ∈ P2BJV.posRootsIn cs P, (∀ i, i ∉ J → (σ t⁻¹ β) i = 0) ∧ F16.IsNonneg (σ t⁻¹ β) := by
  classical
  obtain ⟨x, hgen, hreg⟩ := exists_regular cs
  -- Step 1: an element `q` of `W_J` making `σ (g q⁻¹) α_j` positive for `j ∈ J`
  obtain ⟨q, hq⟩ := Finite.exists_max
    (fun q : F16.parabolic cs J => Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ (q : W) (σ g⁻¹ x)))
  have hdomJ : ∀ j ∈ J, 0 ≤ Bf (F16.simpleRoot j) (σ (q : W) (σ g⁻¹ x)) := by
    intro j hj
    have h1 : Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ (cs.simple j * (q : W)) (σ g⁻¹ x)) ≤
        Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (σ (q : W) (σ g⁻¹ x)) :=
      hq ⟨cs.simple j * q, Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic cs hj) q.2⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply,
      map_sub, map_smul] at h1
    have h2 : Finsupp.linearCombination ℝ (fun _ : B => (1 : ℝ)) (F16.simpleRoot j) = 1 := by
      simp [F16.simpleRoot, Finsupp.linearCombination_single]
    rw [h2, smul_eq_mul, mul_one] at h1
    linarith
  obtain ⟨t, ht⟩ : ∃ t : W, t = g * (q : W)⁻¹ := ⟨_, rfl⟩
  have hpos : ∀ j ∈ J, 0 < Bf (σ t (F16.simpleRoot j)) x := by
    intro j hj
    have h3 : Bf (σ t (F16.simpleRoot j)) x = Bf (F16.simpleRoot j) (σ (q : W) (σ g⁻¹ x)) := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← form_inv cs, ht, mul_inv_rev, inv_inv]
    rw [h3]
    exact lt_of_le_of_ne (hdomJ j hj) (fun h0 => hgen t j (h3.trans h0.symm))
  have hnn : ∀ j ∈ J, F16.IsNonneg (σ t (F16.simpleRoot j)) :=
    fun j hj => pos_of_form cs x hreg t j (hpos j hj)
  have hqinv : (q : W)⁻¹ ∈ F16.parabolic cs J := Subgroup.inv_mem _ q.2
  have hconj : ∀ u ∈ P, t⁻¹ * u * t ∈ F16.parabolic cs J := by
    intro u hu
    have h1 := (hP u).1 hu
    rw [show t⁻¹ * u * t = (q : W) * (g⁻¹ * u * g) * (q : W)⁻¹ by rw [ht]; group]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ q.2 h1) hqinv
  -- Step 2: every root of `Π(P)` is `σ t` of a nonnegative vector supported in `J`
  have hkey : ∀ β ∈ P2BJV.posRootsIn cs P,
      (∀ i, i ∉ J → (σ t⁻¹ β) i = 0) ∧ F16.IsNonneg (σ t⁻¹ β) := by
    rintro β ⟨⟨_, hβnn⟩, t', ht'P, w', k', hw', rfl⟩
    subst hw'
    have hγ : σ t⁻¹ (σ w' (F16.simpleRoot k')) = σ (t⁻¹ * w') (F16.simpleRoot k') :=
      (F16.Glue.geometricRepresentation_mul_apply cs _ _ _).symm
    have hu : (t⁻¹ * w') * cs.simple k' * (t⁻¹ * w')⁻¹ ∈ F16.parabolic cs J := by
      have h5 := hconj _ ht'P
      rwa [show t⁻¹ * (w' * cs.simple k' * w'⁻¹) * t = (t⁻¹ * w') * cs.simple k' * (t⁻¹ * w')⁻¹ by group] at h5
    have hsupp : ∀ i, i ∉ J → (σ t⁻¹ (σ w' (F16.simpleRoot k'))) i = 0 := by
      intro i hi; rw [hγ]; exact support_of_refl cs J _ k' hu i hi
    refine ⟨hsupp, ?_⟩
    rw [hγ]
    rcases root_dich cs (t⁻¹ * w') k' with h1 | h1
    · exact h1
    · exfalso
      have hβpos : 0 < Bf (σ w' (F16.simpleRoot k')) x := form_pos cs x hgen hreg w' k' hβnn
      have hexp : σ w' (F16.simpleRoot k') =
          ∑ i, (σ (t⁻¹ * w') (F16.simpleRoot k')) i • σ t (F16.simpleRoot i) := by
        rw [← expand_apply cs t, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
      have hle : Bf (σ w' (F16.simpleRoot k')) x ≤ 0 := by
        rw [hexp, map_sum, LinearMap.sum_apply]
        apply Finset.sum_nonpos
        intro i _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ J
        · have h6 := h1 i
          rw [Finsupp.neg_apply] at h6
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hpos i hi).le
        · rw [← hγ, hsupp i hi, zero_mul]
      linarith
  -- Step 3: `σ t α_j` lies in `Π(P)` and in `D` for `j ∈ J`
  have he : ∀ j ∈ J, σ t (F16.simpleRoot j) ∈ P2BJV.posRootsIn cs P := by
    intro j hj
    refine ⟨⟨⟨t, j, rfl⟩, hnn j hj⟩, t * cs.simple j * t⁻¹, ?_, t, j, rfl, rfl⟩
    rw [hP, show g⁻¹ * (t * cs.simple j * t⁻¹) * g = (q : W)⁻¹ * cs.simple j * (q : W) by rw [ht]; group]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hqinv (F16.Glue.simple_mem_parabolic cs hj)) q.2
  exact ⟨t, he, hkey⟩

/-- Every simple system of `Π(P)` is the frame image of `Δ_J`. -/
theorem simple_eq_frame [Fintype B] (J : Set B) (P : Set W) (t : W)
    (he : ∀ j ∈ J, σ t (F16.simpleRoot j) ∈ P2BJV.posRootsIn cs P)
    (hkey : ∀ β ∈ P2BJV.posRootsIn cs P, (∀ i, i ∉ J → (σ t⁻¹ β) i = 0) ∧ F16.IsNonneg (σ t⁻¹ β))
    (D : Finset (B →₀ ℝ)) (hD : P2BJV.IsSimpleSysOf cs P D) :
    ∀ β : B →₀ ℝ, β ∈ D ↔ ∃ j ∈ J, σ t (F16.simpleRoot j) = β := by
  classical
  have hγnn : ∀ d ∈ D, F16.IsNonneg (σ t⁻¹ d) := fun d hd => (hkey d (hD.1 (Finset.mem_coe.2 hd))).2
  have heD : ∀ j ∈ J, σ t (F16.simpleRoot j) ∈ D := by
    intro j hj
    obtain ⟨c, hc0, hc⟩ := hD.2.2 _ (he j hj)
    have hα : F16.simpleRoot j = ∑ d ∈ D, c d • σ t⁻¹ d := by
      have h7 := congrArg (σ t⁻¹) hc
      rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at h7
      rw [h7]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [map_smul]
    have hcoord : ∀ i, (F16.simpleRoot j : B →₀ ℝ) i = ∑ d ∈ D, c d * (σ t⁻¹ d) i := by
      intro i
      conv_lhs => rw [hα]
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, smul_eq_mul]
    have h1 : ∑ d ∈ D, c d * (σ t⁻¹ d) j ≠ 0 := by
      rw [← hcoord j]; simp [F16.simpleRoot]
    obtain ⟨d, hdD, hd0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hcd : c d ≠ 0 := fun h => hd0 (by rw [h, zero_mul])
    have hzero : ∀ i, i ≠ j → (σ t⁻¹ d) i = 0 := by
      intro i hij
      have h2 : ∑ d ∈ D, c d * (σ t⁻¹ d) i = 0 := by
        rw [← hcoord i]; simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hij]
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun d' hd' => mul_nonneg (hc0 d' hd') (hγnn d' hd' i))).1 h2 d hdD
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hcd
      · exact h
    have hγd : σ t⁻¹ d = (σ t⁻¹ d) j • F16.simpleRoot j := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [F16.simpleRoot]
      · rw [hzero i hij]; simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hij]
    obtain ⟨⟨⟨wd, kd, hwd⟩, _⟩, _⟩ := hD.1 (Finset.mem_coe.2 hdD)
    have hn : Bf (σ t⁻¹ d) (σ t⁻¹ d) = 1 := by
      rw [F16.Glue.geometricForm_geometricRepresentation, ← hwd, F16.Glue.geometricForm_root_self]
    rw [hγd] at hn
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self] at hn
    have hj1 : (σ t⁻¹ d) j = 1 := by nlinarith [hγnn d hdD j]
    have h8 : σ t⁻¹ d = F16.simpleRoot j := by rw [hγd, hj1, one_smul]
    have hdt : d = σ t (F16.simpleRoot j) := by
      rw [← h8, F16.Glue.geometricRepresentation_apply_inv_apply]
    rw [← hdt]; exact hdD
  intro β
  constructor
  · intro hβD
    by_contra hno
    push_neg at hno
    have hnot := hD.2.1.notMem_span_image (s := {y : D | (y : B →₀ ℝ) ≠ β}) (x := ⟨β, hβD⟩) (by simp)
    apply hnot
    have hexp : β = ∑ i, (σ t⁻¹ β) i • σ t (F16.simpleRoot i) := by
      rw [← expand_apply cs t, F16.Glue.geometricRepresentation_apply_inv_apply]
    have hmem : ∑ i, (σ t⁻¹ β) i • σ t (F16.simpleRoot i) ∈
        Submodule.span ℝ ((fun y : D => (y : B →₀ ℝ)) '' {y : D | (y : B →₀ ℝ) ≠ β}) := by
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i ∈ J
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        exact ⟨⟨σ t (F16.simpleRoot i), heD i hi⟩, hno i hi, rfl⟩
      · rw [(hkey β (hD.1 (Finset.mem_coe.2 hβD))).1 i hi, zero_smul]
        exact Submodule.zero_mem _
    rw [← hexp] at hmem
    exact hmem
  · rintro ⟨j, hj, rfl⟩
    exact heD j hj

/-- Existence and uniqueness of the simple system of `Π(Γ(w))` (W finite). -/
theorem ssys [Finite W] (w : W) : ∃! D : Finset (B →₀ ℝ), P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs w) D := by
  classical
  have : Finite B := F16.Glue.finite_index cs
  haveI : Fintype B := Fintype.ofFinite B
  obtain ⟨g, J, hP⟩ := P2PARABAux.hparab cs w
  obtain ⟨t, he, hkey⟩ := frame cs g J (PRINTBR.ncPar cs w) hP
  have hinjt : ∀ j k : B, σ t (F16.simpleRoot j) = σ t (F16.simpleRoot k) → j = k := by
    intro j k hjk
    have h1 := congrArg (fun y => (σ t⁻¹ y) j) hjk
    simp only [F16.Glue.geometricRepresentation_inv_apply_apply] at h1
    by_contra hne
    simp [F16.simpleRoot, Finsupp.single_apply, hne] at h1
  have hinv : ∀ j : B, σ t⁻¹ (σ t (F16.simpleRoot j)) = F16.simpleRoot j :=
    fun j => F16.Glue.geometricRepresentation_inv_apply_apply cs t _
  set E : Finset (B →₀ ℝ) := (Finset.univ.filter (· ∈ J)).image (fun j => σ t (F16.simpleRoot j)) with hE
  have memE : ∀ y, y ∈ E ↔ ∃ j ∈ J, σ t (F16.simpleRoot j) = y := by
    intro y; simp [hE]
  refine ⟨E, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := (memE y).1 (Finset.mem_coe.1 hy)
    exact he j hj
  · rw [linearIndependent_iff']
    intro s gco hsum x hx
    obtain ⟨j0, _, hx0⟩ := (memE x.1).1 x.2
    have hco : ∀ y : E, (σ t⁻¹ (y : B →₀ ℝ)) j0 = if y = x then 1 else 0 := by
      intro y
      obtain ⟨j, _, hy⟩ := (memE y.1).1 y.2
      rw [← hy, hinv]
      by_cases hyx : y = x
      · subst hyx
        rw [if_pos rfl]
        have : j = j0 := hinjt j j0 (hy.trans hx0.symm)
        subst this; simp [F16.simpleRoot]
      · rw [if_neg hyx]
        have hjj : j ≠ j0 := by
          intro h; apply hyx; apply Subtype.ext; rw [← hy, ← hx0, h]
        simp [F16.simpleRoot, Finsupp.single_apply, hjj]
    have h1 := congrArg (fun y => (σ t⁻¹ y) j0) hsum
    simp only [map_sum, map_smul, map_zero, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single x (fun y _ hyx => by rw [hco y, if_neg hyx, mul_zero])
      (fun hxs => absurd hx hxs), hco x, if_pos rfl, mul_one] at h1
    exact h1
  · intro β hβ
    obtain ⟨hsupp, hnn⟩ := hkey β hβ
    refine ⟨fun d => ∑ i, (σ t⁻¹ β) i * (σ t⁻¹ d) i, ?_, ?_⟩
    · intro d hd
      obtain ⟨j, _, rfl⟩ := (memE d).1 hd
      beta_reduce
      rw [hinv]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hnn i) (by
        simp only [F16.simpleRoot, Finsupp.single_apply]; split_ifs <;> norm_num))
    · rw [hE, Finset.sum_image (fun x _ y _ hxy => hinjt x y hxy), Finset.sum_filter]
      conv_lhs => rw [← F16.Glue.geometricRepresentation_apply_inv_apply cs t β, expand_apply cs t]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      beta_reduce
      rw [hinv]
      have hc : ∑ k, (σ t⁻¹ β) k * (F16.simpleRoot i : B →₀ ℝ) k = (σ t⁻¹ β) i := by
        simp [F16.simpleRoot, Finsupp.single_apply]
      rw [hc]
      by_cases hi : i ∈ J
      · rw [if_pos hi]
      · rw [if_neg hi, hsupp i hi, zero_smul]
  · intro D hD
    have h1 := simple_eq_frame cs J (PRINTBR.ncPar cs w) t he hkey D hD
    ext y
    rw [h1 y, memE y]

end Gen

end P2SSYSAux

namespace P2HITKAux

open P2SIMPTRAux P2SSYSAux

section Gen

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

theorem expand_form [Fintype B] (v w : B →₀ ℝ) : Bf v w = ∑ k, v k * Bf (F16.simpleRoot k) w := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show Finsupp.single k (v k) = v k • F16.simpleRoot k by simp [F16.simpleRoot], map_smul,
    LinearMap.smul_apply, smul_eq_mul]

include cs in
/-- The dual basis of the simple roots (W finite: the form is positive definite). -/
theorem exists_dual [Finite W] [Fintype B] [DecidableEq B] (i : B) :
    ∃ ω : B →₀ ℝ, ∀ k, Bf (F16.simpleRoot k) ω = if k = i then 1 else 0 := by
  have hinj : Function.Injective
      (LinearMap.pi (fun k => Bf (F16.simpleRoot k)) : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hk : ∀ k, Bf (F16.simpleRoot k) y = 0 := fun k => by simpa using congrFun hy k
    by_contra hne
    have hpos := F16.Glue.geometricForm_pos cs y hne
    rw [expand_form] at hpos
    simp [hk] at hpos
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  obtain ⟨ω, hω⟩ := hsurj (fun k => if k = i then (1 : ℝ) else 0)
  exact ⟨ω, fun k => by simpa using congrFun hω k⟩

theorem form_dual [Fintype B] [DecidableEq B] (i : B) (ω : B →₀ ℝ)
    (hω : ∀ k, Bf (F16.simpleRoot k) ω = if k = i then 1 else 0) (β : B →₀ ℝ) : Bf β ω = β i := by
  rw [expand_form]
  simp [hω]

/-- A root of `Π(ncPar w)` is orthogonal to `Fix(w)`. -/
theorem rootperp (w : W) (β : B →₀ ℝ) (hβ : β ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs w))
    (x : B →₀ ℝ) (hx : x ∈ PRINTBR.fixSp cs w) : Bf β x = 0 := by
  obtain ⟨⟨hroot, _⟩, t, ht, w', k, hw', rfl⟩ := hβ
  have ht' : PRINTBR.fixSp cs w ≤ PRINTBR.fixSp cs (w' * cs.simple k * w'⁻¹) := ht
  have h1 := (P2PARABAux.mem_fixSp cs _ x).1 (ht' hx)
  rw [F16.Glue.geometricRepresentation_conj_apply, hw'] at h1
  have h2 := sub_eq_self.1 h1
  rcases smul_eq_zero.1 h2 with h | h
  · linarith
  · exact absurd h (F16.Glue.root_ne_zero cs hroot)

/-- A root of `Π(ncPar v)` orthogonal to `ω` is a root of `Π(ncPar u)` when `Fix(u) = Fix(v) + ℝ ω`. -/
theorem transfer (u v : W) (ω : B →₀ ℝ) (hωu : ω ∈ PRINTBR.fixSp cs u)
    (hdec : ∀ x ∈ PRINTBR.fixSp cs u, ∃ y ∈ PRINTBR.fixSp cs v, ∃ c : ℝ, x = y + c • ω)
    (β : B →₀ ℝ) (hβ : β ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs v)) (h0 : Bf β ω = 0) :
    β ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs u) := by
  obtain ⟨hpos, t, ht, w', k, hw', rfl⟩ := hβ
  refine ⟨hpos, w' * cs.simple k * w'⁻¹, ?_, w', k, hw', rfl⟩
  show PRINTBR.fixSp cs u ≤ PRINTBR.fixSp cs (w' * cs.simple k * w'⁻¹)
  intro x hx
  obtain ⟨y, hy, c, rfl⟩ := hdec x hx
  have ht' : PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs (w' * cs.simple k * w'⁻¹) := ht
  have hy' := (P2PARABAux.mem_fixSp cs _ y).1 (ht' hy)
  rw [P2PARABAux.mem_fixSp, map_add, map_smul, hy', F16.Glue.geometricRepresentation_conj_apply, hw', h0]
  simp

/-- `Fix(s_b v) = Fix(v) + ℝ ω` when `ω` is fixed by `s_b v` and `B(α_b, ω) = 1`. -/
theorem decomp (b : B) (v : W) (ω : B →₀ ℝ) (hωb : Bf (F16.simpleRoot b) ω = 1)
    (hωu : ω ∈ PRINTBR.fixSp cs (cs.simple b * v)) :
    ∀ x ∈ PRINTBR.fixSp cs (cs.simple b * v), ∃ y ∈ PRINTBR.fixSp cs v, ∃ c : ℝ, x = y + c • ω := by
  intro x hx
  refine ⟨x - (Bf (F16.simpleRoot b) x) • ω, ?_, Bf (F16.simpleRoot b) x, by abel⟩
  rw [P2PARABAux.mem_fixSp] at hx hωu ⊢
  have hv : v = cs.simple b * (cs.simple b * v) := by
    rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have h0 : Bf (F16.simpleRoot b) (x - (Bf (F16.simpleRoot b) x) • ω) = 0 := by
    rw [map_sub, map_smul, hωb, smul_eq_mul, mul_one, sub_self]
  rw [hv, F16.Glue.geometricRepresentation_mul_apply, map_sub, map_smul, hx, hωu,
    F16.Glue.geometricRepresentation_simple_apply, h0]
  simp

theorem omega_fix_word (b : B) (ω : B →₀ ℝ) (hω : ∀ k, k ≠ b → Bf (F16.simpleRoot k) ω = 0) :
    ∀ r : List B, b ∉ r → σ (cs.wordProd r) ω = ω := by
  intro r
  induction r with
  | nil => intro _; rw [cs.wordProd_nil, F16.Glue.geometricRepresentation_one_apply]
  | cons i r ih =>
    intro hb
    rw [cs.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply, ih (fun h => hb (by simp [h])),
      F16.Glue.geometricRepresentation_simple_apply, hω i (fun h => hb (by simp [h]))]
    simp

theorem absOrd_ud (b : B) (r : List B) (v : W) (hv : PRINTBR.absOrd cs v (cs.wordProd (b :: r)))
    (hs : PRINTBR.absOrd cs (cs.simple b) v) :
    PRINTBR.absOrd cs (cs.simple b * v) (cs.wordProd r) := by
  unfold PRINTBR.absOrd at hv hs ⊢
  have hs1 := P2HITRAux.reflLen_simple cs b
  rw [cs.inv_simple] at hs
  have hc : cs.wordProd (b :: r) = cs.simple b * cs.wordProd r := cs.wordProd_cons b r
  have hq : (cs.simple b * v)⁻¹ * cs.wordProd r = v⁻¹ * cs.wordProd (b :: r) := by
    rw [hc, mul_inv_rev, cs.inv_simple, mul_assoc]
  have h1 := P2HITRAux.reflLen_mul_le cs (cs.simple b * v) ((cs.simple b * v)⁻¹ * cs.wordProd r)
  rw [mul_inv_cancel_left] at h1
  have h2 := P2HITRAux.reflLen_mul_le cs (cs.simple b) (cs.wordProd r)
  rw [← hc] at h2
  rw [hq] at h1 ⊢
  omega

/-- A vector orthogonal to `Fix(u)` lies in every submodule containing a simple system of `Π(ncPar u)`. -/
theorem perp_in [Fintype B] [DecidableEq B] [Finite W] (u : W) (D : Finset (B →₀ ℝ))
    (hD : P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs u) D) (S : Submodule ℝ (B →₀ ℝ)) (hDS : ∀ d ∈ D, d ∈ S)
    (y : B →₀ ℝ) (hy : ∀ x ∈ PRINTBR.fixSp cs u, Bf y x = 0) : y ∈ S := by
  obtain ⟨g, J, hP⟩ := P2PARABAux.hparab cs u
  obtain ⟨p, hp, hpD⟩ := hsimptr cs g J (PRINTBR.ncPar cs u) hP D hD
  have hpJ := (hP p).1 hp
  have huJ := (hP u).1 (show PRINTBR.fixSp cs u ≤ PRINTBR.fixSp cs u from le_refl _)
  have hconj : (p * g)⁻¹ * u * (p * g) ∈ F16.parabolic cs J := by
    rw [show (p * g)⁻¹ * u * (p * g) = (g⁻¹ * p * g)⁻¹ * (g⁻¹ * u * g) * (g⁻¹ * p * g) by group]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hpJ) huJ) hpJ
  have hcoord0 : ∀ i, i ∉ J → (σ (p * g)⁻¹ y) i = 0 := by
    intro i hi
    obtain ⟨ωi, hωi⟩ := exists_dual cs i
    have hfixJ : F16.parabolic cs J ≤ P2PARABAux.fixer cs {ωi} := by
      unfold F16.parabolic
      rw [Subgroup.closure_le]
      rintro _ ⟨j, hj, rfl⟩
      show ∀ z ∈ ({ωi} : Set (B →₀ ℝ)), σ (cs.simple j) z = z
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [F16.Glue.geometricRepresentation_simple_apply, hωi j, if_neg hji]
      simp
    have h1 : σ ((p * g)⁻¹ * u * (p * g)) ωi = ωi := hfixJ hconj ωi rfl
    have h2 : σ (p * g) ωi ∈ PRINTBR.fixSp cs u := by
      rw [P2PARABAux.mem_fixSp]
      calc σ u (σ (p * g) ωi) = σ (p * g) (σ ((p * g)⁻¹ * u * (p * g)) ωi) := by
            rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply,
              show p * g * ((p * g)⁻¹ * u * (p * g)) = u * (p * g) by group]
        _ = σ (p * g) ωi := by rw [h1]
    have h3 := hy _ h2
    rw [← form_inv cs (p * g), form_dual i ωi hωi] at h3
    exact h3
  rw [← F16.Glue.geometricRepresentation_apply_inv_apply cs (p * g) y, expand_apply cs (p * g)]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ J
  · exact Submodule.smul_mem _ _ (hDS _ ((hpD _).2 ⟨i, hi, rfl⟩))
  · rw [hcoord0 i hi, zero_smul]; exact Submodule.zero_mem _

theorem hitcone [Fintype B] [DecidableEq B] [Finite W] (b : B) (r : List B) (hl : P2BJVP.IsStdWord (b :: r))
    (v : W) (hv : PRINTBR.absOrd cs v (cs.wordProd (b :: r))) (hs : PRINTBR.absOrd cs (cs.simple b) v)
    (D : Finset (B →₀ ℝ)) (hD : P2BJV.IsSimpleSysOf cs (PRINTBR.ncPar cs (cs.simple b * v)) D)
    (γ : B →₀ ℝ) (hγ : γ ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs v)) :
    ∃ c : (B →₀ ℝ) → ℝ, (∀ d ∈ insert (F16.simpleRoot b) D, 0 ≤ c d) ∧
      γ = ∑ d ∈ insert (F16.simpleRoot b) D, c d • d := by
  classical
  obtain ⟨ω, hω⟩ := exists_dual cs b
  have hωb : Bf (F16.simpleRoot b) ω = 1 := by rw [hω b, if_pos rfl]
  have hωo : ∀ k, k ≠ b → Bf (F16.simpleRoot k) ω = 0 := fun k hk => by rw [hω k, if_neg hk]
  have hβω : ∀ β : B →₀ ℝ, Bf β ω = β b := form_dual b ω hω
  have hbr : b ∉ r := (List.nodup_cons.1 hl.1).1
  have hωd : ω ∈ PRINTBR.fixSp cs (cs.wordProd r) :=
    (P2PARABAux.mem_fixSp cs _ ω).2 (omega_fix_word cs b ω hωo r hbr)
  have hud := absOrd_ud cs b r v hv hs
  have hωu : ω ∈ PRINTBR.fixSp cs (cs.simple b * v) := by
    rw [HXP2INTAux.fixSp_eq_inf_of_absOrd cs hud] at hωd
    exact (Submodule.mem_inf.1 hωd).1
  have hvs := HXP2INTAux.fixSp_eq_inf_of_absOrd cs hs
  rw [cs.inv_simple] at hvs
  have hvu : PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs (cs.simple b * v) := by rw [hvs]; exact inf_le_right
  have hvb : PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs (cs.simple b) := by rw [hvs]; exact inf_le_left
  have hdec := decomp cs b v ω hωb hωu
  have hsub : ∀ β ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs (cs.simple b * v)),
      β ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs v) := by
    rintro β ⟨hp, t, ht, hr⟩
    exact ⟨hp, t, le_trans hvu ht, hr⟩
  obtain ⟨g, J, hP⟩ := P2PARABAux.hparab cs v
  obtain ⟨t, he, hkey⟩ := frame cs g J (PRINTBR.ncPar cs v) hP
  have hinv : ∀ j : B, σ t⁻¹ (σ t (F16.simpleRoot j)) = F16.simpleRoot j :=
    fun j => F16.Glue.geometricRepresentation_inv_apply_apply cs t _
  have hexp : ∀ β : B →₀ ℝ, β = ∑ i, (σ t⁻¹ β) i • σ t (F16.simpleRoot i) := fun β => by
    rw [← expand_apply cs t, F16.Glue.geometricRepresentation_apply_inv_apply]
  have hcoordexp : ∀ (β : B →₀ ℝ) (k : B), β k = ∑ i, (σ t⁻¹ β) i * (σ t (F16.simpleRoot i)) k := by
    intro β k
    conv_lhs => rw [hexp β]
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  have hαb : F16.simpleRoot b ∈ P2BJV.posRootsIn cs (PRINTBR.ncPar cs v) := by
    refine ⟨⟨⟨1, b, F16.Glue.geometricRepresentation_one_apply cs _⟩, ?_⟩, cs.simple b, hvb, 1, b,
      F16.Glue.geometricRepresentation_one_apply cs _, by group⟩
    intro i
    by_cases h : b = i <;> simp [F16.simpleRoot, Finsupp.single_apply, h]
  obtain ⟨hsuppb, hnnb⟩ := hkey _ hαb
  have hj0 : ∃ j0 ∈ J, σ t (F16.simpleRoot j0) = F16.simpleRoot b := by
    have hcoord := hcoordexp (F16.simpleRoot b)
    have hterm : ∀ k i, 0 ≤ (σ t⁻¹ (F16.simpleRoot b)) i * (σ t (F16.simpleRoot i)) k := by
      intro k i
      by_cases hi : i ∈ J
      · exact mul_nonneg (hnnb i) ((he i hi).1.2 k)
      · rw [hsuppb i hi, zero_mul]
    have h1 : ∑ i, (σ t⁻¹ (F16.simpleRoot b)) i * (σ t (F16.simpleRoot i)) b ≠ 0 := by
      rw [← hcoord b]; simp [F16.simpleRoot]
    obtain ⟨i, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hiJ : i ∈ J := by
      by_contra hiJ; apply hi0; rw [hsuppb i hiJ, zero_mul]
    have hc0 : (σ t⁻¹ (F16.simpleRoot b)) i ≠ 0 := fun h => hi0 (by rw [h, zero_mul])
    have hz : ∀ k, k ≠ b → (σ t (F16.simpleRoot i)) k = 0 := by
      intro k hk
      have h2 : ∑ i, (σ t⁻¹ (F16.simpleRoot b)) i * (σ t (F16.simpleRoot i)) k = 0 := by
        rw [← hcoord k]; simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hk]
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm k i)).1 h2 i (Finset.mem_univ _)
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hc0
      · exact h
    have hsm : σ t (F16.simpleRoot i) = (σ t (F16.simpleRoot i)) b • F16.simpleRoot b := by
      ext k
      by_cases hk : k = b
      · subst hk; simp [F16.simpleRoot]
      · rw [hz k hk]; simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hk]
    have hn : Bf (σ t (F16.simpleRoot i)) (σ t (F16.simpleRoot i)) = 1 := F16.Glue.geometricForm_root_self cs t i
    rw [hsm] at hn
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self] at hn
    have hb1 : (σ t (F16.simpleRoot i)) b = 1 := by nlinarith [(he i hiJ).1.2 b]
    exact ⟨i, hiJ, by rw [hsm, hb1, one_smul]⟩
  obtain ⟨j0, hj0J, hj0⟩ := hj0
  have hcrux : ∀ j ∈ J, j ≠ j0 → (σ t (F16.simpleRoot j)) b = 0 := by
    intro j hj hjj0
    by_contra hne
    obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ (B →₀ ℝ), ∀ y, y ∈ S ↔ (σ t⁻¹ y) j = 0 :=
      ⟨LinearMap.ker ((Finsupp.lapply j).comp (σ t⁻¹)), fun y => by simp⟩
    have hDS : ∀ d ∈ D, d ∈ S := by
      intro d hd
      have hdu := hD.1 (Finset.mem_coe.2 hd)
      have hdv := hsub d hdu
      obtain ⟨hsd, hnd⟩ := hkey d hdv
      have hdb : d b = 0 := by rw [← hβω d]; exact rootperp cs _ d hdu ω hωu
      have hc := hcoordexp d b
      rw [hdb] at hc
      have hterm : ∀ i, 0 ≤ (σ t⁻¹ d) i * (σ t (F16.simpleRoot i)) b := by
        intro i
        by_cases hi : i ∈ J
        · exact mul_nonneg (hnd i) ((he i hi).1.2 b)
        · rw [hsd i hi, zero_mul]
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)).1 hc.symm j (Finset.mem_univ _)
      rw [hS]
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h hne
    have hαS : F16.simpleRoot b ∈ S := by
      rw [hS, ← hj0, hinv]; simp [F16.simpleRoot, Finsupp.single_apply, hjj0, Ne.symm hjj0]
    have hperp : ∀ x ∈ PRINTBR.fixSp cs (cs.simple b * v),
        Bf (σ t (F16.simpleRoot j) - (σ t (F16.simpleRoot j)) b • F16.simpleRoot b) x = 0 := by
      intro x hx
      obtain ⟨y, hy, c, rfl⟩ := hdec x hx
      have h1 := rootperp cs v _ (he j hj) y hy
      have h2 := rootperp cs v _ hαb y hy
      have h3 : Bf (σ t (F16.simpleRoot j)) ω = (σ t (F16.simpleRoot j)) b := hβω _
      simp [h1, h2, h3, hωb]
      ring
    have he''S := perp_in cs (cs.simple b * v) D hD S hDS _ hperp
    have hejS : σ t (F16.simpleRoot j) ∈ S := by
      have h4 := S.add_mem he''S (S.smul_mem ((σ t (F16.simpleRoot j)) b) hαS)
      rwa [sub_add_cancel] at h4
    rw [hS, hinv] at hejS
    simp [F16.simpleRoot] at hejS
  have hcone : ∀ i, i ∈ J → i ≠ j0 → ∃ c : (B →₀ ℝ) → ℝ, (∀ d ∈ D, 0 ≤ c d) ∧
      σ t (F16.simpleRoot i) = ∑ d ∈ D, c d • d := by
    intro i hi hij
    have hu := transfer cs (cs.simple b * v) v ω hωu hdec _ (he i hi) (by rw [hβω]; exact hcrux i hi hij)
    exact hD.2.2 _ hu
  choose! cf hcf0 hcfeq using hcone
  have hbD : F16.simpleRoot b ∉ D := by
    intro h
    have h5 := rootperp cs _ _ (hD.1 (Finset.mem_coe.2 h)) ω hωu
    rw [hωb] at h5
    exact one_ne_zero h5
  obtain ⟨hsuppγ, hnnγ⟩ := hkey γ hγ
  refine ⟨fun d => if d = F16.simpleRoot b then (σ t⁻¹ γ) j0 else
      ∑ i, (if i ∈ J ∧ i ≠ j0 then (σ t⁻¹ γ) i * cf i d else 0), ?_, ?_⟩
  · intro d hd
    beta_reduce
    split_ifs with h
    · exact hnnγ j0
    · apply Finset.sum_nonneg
      intro i _
      split_ifs with h2
      · exact mul_nonneg (hnnγ i) (hcf0 i h2.1 h2.2 d ((Finset.mem_insert.1 hd).resolve_left h))
      · exact le_refl 0
  · rw [Finset.sum_insert hbD]
    beta_reduce
    rw [if_pos rfl]
    have hD' : ∑ d ∈ D, (if d = F16.simpleRoot b then (σ t⁻¹ γ) j0 else
        ∑ i, (if i ∈ J ∧ i ≠ j0 then (σ t⁻¹ γ) i * cf i d else 0)) • d =
        ∑ i, (if i ∈ J ∧ i ≠ j0 then (σ t⁻¹ γ) i • σ t (F16.simpleRoot i) else 0) := by
      rw [show (∑ d ∈ D, (if d = F16.simpleRoot b then (σ t⁻¹ γ) j0 else
          ∑ i, (if i ∈ J ∧ i ≠ j0 then (σ t⁻¹ γ) i * cf i d else 0)) • d) =
          ∑ d ∈ D, (∑ i, (if i ∈ J ∧ i ≠ j0 then (σ t⁻¹ γ) i * cf i d else 0)) • d from
        Finset.sum_congr rfl (fun d hd => by rw [if_neg (show d ≠ F16.simpleRoot b from fun h => hbD (h ▸ hd))])]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs with h2
      · rw [hcfeq i h2.1 h2.2, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [mul_smul]
      · simp
    rw [hD', ← hj0]
    conv_lhs => rw [hexp γ]
    rw [show (∑ i, (σ t⁻¹ γ) i • σ t (F16.simpleRoot i)) =
        ∑ i, ((if i = j0 then (σ t⁻¹ γ) i • σ t (F16.simpleRoot i) else 0) +
          (if i ∈ J ∧ i ≠ j0 then (σ t⁻¹ γ) i • σ t (F16.simpleRoot i) else 0)) from
      Finset.sum_congr rfl (fun i _ => by
        by_cases h1 : i = j0
        · subst h1; simp
        · by_cases h2 : i ∈ J
          · simp [h1, h2]
          · simp [h1, h2, hsuppγ i h2])]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

end Gen

end P2HITKAux

theorem P2HITK.unitProof_P2HITK : P2HITK.UNIT_P2HITK := by
  have hC : P2HITC.HITCONE := by
    intro B W _ _ _ _ M cs b r hl v hv hs D hD γ hγ
    exact P2HITKAux.hitcone cs b r hl v hv hs D hD γ hγ
  exact ⟨hC, fun B W _ _ _ _ M cs χ => P2INTCH.unitProof_P2INTCH (P2HITC.unitProof_P2HITC hC) B W M cs χ
    (fun w => P2PARABAux.hparab cs w) (fun g J P hP D hD => P2SIMPTRAux.hsimptr cs g J P hP D hD)⟩
