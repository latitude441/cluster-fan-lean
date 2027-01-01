/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152
public import Library.Steps.Dneb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SG5BR

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The standard simple roots of `D_n` in `ℝ^n` (0-based): `e_i - e_(i+1)` for `i + 1 < n`, and `e_(n-2) + e_(n-1)`. -/
def DSimple (n : ℕ) : Set (LCDNE.Vec n) :=
  {r | (∃ i j : Fin n, j.val = i.val + 1 ∧ r = Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ∨
    ∃ i j : Fin n, i.val + 2 = n ∧ j.val + 1 = n ∧ r = Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)}

/-- `W = W(D_n)` acting on `ℝ^n`: a linear isomorphism `T` of the reflection representation of `Q` onto `ℝ^n` that takes every
simple root to a standard simple root of `D_n` and carries the action of every `w` to that of a signed permutation with an even
number of entries `-1`. -/
def IsDModel (Q : CoxFactor) (n : ℕ) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] LCDNE.Vec n) : Prop :=
  (∀ i : Q.B, T (simpleRoot i) ∈ DSimple n) ∧
  ∀ w : Q.G, ∃ v : LCDNE.SPerm n, LCDNE.InD v ∧
    ∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v (T x)

/-- **The bridge D_n model <-> the count of odd branch components**: for `W = W(D_n)`, `n ≥ 4`, and `v` the signed permutation of
`w`, the number of odd branch components of `w` on the Coxeter side is the number of odd branch components of `v` in the model. -/
def BR : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Q : CoxFactor) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] LCDNE.Vec n), IsDModel Q n T →
    ∀ (w : Q.G) (v : LCDNE.SPerm n), (∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v (T x)) →
      RHOP.bw Q w = (LCDNE.OddComps v).ncard

/-- the bridge. -/
def UNIT_SG5BR : Prop := BR

end SG5BR

namespace HXSG5BRAux

open Finset F16 F18 HXRF
open scoped Matrix

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

variable {n : ℕ} {Q : CoxFactor}

private abbrev V (Q : CoxFactor) := Q.B →₀ ℝ
private abbrev E (n : ℕ) := LCDNE.Vec n
private noncomputable abbrev e {n : ℕ} (i : Fin n) : E n := Pi.single i (1 : ℝ)

private theorem simple_expansion (x : V Q) : ∑ i, x i • simpleRoot i = x :=
  (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr x

private theorem act_dot (v : LCDNE.SPerm n) (x y : E n) :
    dotProduct (LCDNE.act v x) (LCDNE.act v y) = dotProduct x y := by
  change (∑ k, ((v.ε (v.σ.symm k) : ℝ) * x (v.σ.symm k)) *
      ((v.ε (v.σ.symm k) : ℝ) * y (v.σ.symm k))) = ∑ k, x k * y k
  rw [← Equiv.sum_comp v.σ (fun k => ((v.ε (v.σ.symm k) : ℝ) * x (v.σ.symm k)) *
      ((v.ε (v.σ.symm k) : ℝ) * y (v.σ.symm k)))]
  apply Finset.sum_congr rfl
  intro i _
  rcases v.hε i with h | h <;> simp [h]

private theorem simple_length {a : E n} (ha : a ∈ SG5BR.DSimple n) : dotProduct a a = 2 := by
  rcases ha with ⟨i,j,h,rfl⟩ | ⟨i,j,hi,hj,rfl⟩
  · have hne : i ≠ j := by intro he; subst j; omega
    norm_num [dotProduct_sub, hne, Ne.symm hne]
  · have hne : i ≠ j := by intro he; subst j; omega
    norm_num [dotProduct_add, hne, Ne.symm hne]

variable {T : V Q ≃ₗ[ℝ] E n}

private theorem model_form_simple (h : SG5BR.IsDModel Q n T) (i : Q.B) (y : V Q) :
    dotProduct (T (simpleRoot i)) (T y) = 2 * bf Q (simpleRoot i) y := by
  obtain ⟨v, _, hv⟩ := h.2 (Q.cs.simple i)
  have hd := act_dot v (T (simpleRoot i)) (T y)
  rw [← hv, ← hv, F16.Glue.geometricRepresentation_simple_simpleRoot,
    F16.Glue.geometricRepresentation_simple_apply, map_neg, map_sub, map_smul,
    neg_dotProduct, dotProduct_sub, dotProduct_smul, simple_length (h.1 i), smul_eq_mul] at hd
  change -(_ - (2 * bf Q (simpleRoot i) y) * 2) = _ at hd
  linarith

private theorem model_form (h : SG5BR.IsDModel Q n T) (x y : V Q) :
    dotProduct (T x) (T y) = 2 * bf Q x y := by
  let B := (F16.CoxeterMatrix.geometricForm Q.M).flip y
  change dotProduct (T x) (T y) = 2 * B x
  rw [← simple_expansion x, map_sum, sum_dotProduct, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_dotProduct, smul_eq_mul, model_form_simple h]
  change x i * (2 * bf Q (simpleRoot i) y) = 2 * (x i * bf Q (simpleRoot i) y)
  ring

private noncomputable def delta {n : ℕ} (i : Fin n) : E n :=
  if h : i.val + 1 < n then e i - e ⟨i.val + 1, h⟩
  else e ⟨i.val - 1, by omega⟩ + e i

private theorem simple_lift (h : SG5BR.IsDModel Q n T) {a : E n} (ha : a ∈ SG5BR.DSimple n) :
    ∃ i : Q.B, T (simpleRoot i) = a := by
  have index {r : E n} (hr : r ∈ SG5BR.DSimple n) : ∃ k : Fin n, delta k = r := by
    rcases hr with ⟨i,j,hij,rfl⟩ | ⟨i,j,hi,hj,rfl⟩
    · refine ⟨i, ?_⟩
      have hlt : i.val + 1 < n := by omega
      have hj' : (⟨i.val + 1,hlt⟩ : Fin n) = j := Fin.ext hij.symm
      simp [delta, hlt, hj', e]
    · refine ⟨j, ?_⟩
      have hlt : ¬ j.val + 1 < n := by omega
      have hi' : (⟨j.val - 1, by omega⟩ : Fin n) = i := Fin.ext (by change j.val - 1 = i.val; omega)
      simp [delta, hlt, hi', e]
  choose f hf using fun i => index (h.1 i)
  have hcard : Fintype.card Q.B = n := by
    simpa [V, E, LCDNE.Vec] using T.finrank_eq
  have hf' : Function.Injective f := by
    intro i j hij
    apply F44.Vert.simpleRoot_injective
    apply T.injective
    rw [← hf i, ← hf j, hij]
  have hsur := ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf', by simpa using hcard⟩).surjective
  obtain ⟨k,hk⟩ := index ha
  obtain ⟨i,hi⟩ := hsur k
  exact ⟨i, (hf i).symm.trans (hi ▸ hk)⟩

private def Realizes (T : V Q ≃ₗ[ℝ] E n) (f : E n → E n) : Prop :=
  ∃ g : Q.G, ∀ x, T (grp Q g x) = f (T x)

private theorem realizes_id : Realizes T id :=
  ⟨1, fun x => congrArg T (F16.Glue.geometricRepresentation_one_apply Q.cs x)⟩

private theorem realizes_comp {f g : E n → E n} (hf : Realizes T f) (hg : Realizes T g) :
    Realizes T (f ∘ g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  refine ⟨u*v, fun x => ?_⟩
  change T (F16.CoxeterSystem.geometricRepresentation Q.cs (u*v) x) = _
  rw [F16.Glue.geometricRepresentation_mul_apply]
  exact (hu _).trans (congrArg f (hv x))

private def permute (p : Equiv.Perm (Fin n)) (x : E n) : E n := fun k => x (p.symm k)

private def flipSigns (s : Finset (Fin n)) (x : E n) : E n :=
  fun k => if k ∈ s then -x k else x k

private theorem realizes_reflection (h : SG5BR.IsDModel Q n T) {a : E n}
    (ha : a ∈ SG5BR.DSimple n) : Realizes T (fun y => y - dotProduct a y • a) := by
  obtain ⟨i,rfl⟩ := simple_lift h ha
  refine ⟨Q.cs.simple i, fun x => ?_⟩
  change T (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) x) = _
  dsimp only
  rw [F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, model_form_simple h]
  rfl

private theorem swap_reflection (i j : Fin n) (hne : i ≠ j) (x : E n) :
    x - dotProduct (e i - e j) x • (e i - e j) = permute (Equiv.swap i j) x := by
  rw [sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
  funext k
  by_cases hki : k = i
  · subst k; simp [e, permute, hne]
  by_cases hkj : k = j
  · subst k; simp [e, permute, hne.symm]
  · simp [e, permute, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem realizes_perm (h : SG5BR.IsDModel Q n T) (p : Equiv.Perm (Fin n)) :
    Realizes T (permute p) := by
  cases n with
  | zero =>
    have hp : p = 1 := Subsingleton.elim _ _
    subst p
    exact realizes_id
  | succ m =>
    let S : Submonoid (Equiv.Perm (Fin (m+1))) :=
      { carrier := {p | Realizes T (permute p)}
        one_mem' := realizes_id
        mul_mem' := fun {a b} ha hb => realizes_comp ha hb }
    change p ∈ S
    have htop : ⊤ ≤ S := by
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ m, Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      have hij : i.castSucc ≠ i.succ := by
        intro he; have he' := congrArg Fin.val he; simp at he'
      have ha : e i.castSucc - e i.succ ∈ SG5BR.DSimple (m+1) :=
        Or.inl ⟨_,_,rfl,rfl⟩
      change Realizes T (permute (Equiv.swap i.castSucc i.succ))
      simpa only [swap_reflection _ _ hij] using realizes_reflection h ha
    exact htop trivial

private theorem perm_pair {a b i j : Fin n} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ p : Equiv.Perm (Fin n), p a = i ∧ p b = j := by
  let u := Equiv.swap a i
  have hua : u a = i := Equiv.swap_apply_left _ _
  have hbi : u b ≠ i := fun hh => hab (u.injective (hua.trans hh.symm))
  refine ⟨Equiv.swap (u b) j * u, ?_, ?_⟩
  · simpa only [Equiv.Perm.mul_apply, hua] using Equiv.swap_apply_of_ne_of_ne hbi.symm hij
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private theorem permute_e (p : Equiv.Perm (Fin n)) (i : Fin n) : permute p (e i) = e (p i) := by
  funext k
  simp [permute, e, Pi.single_apply, Equiv.symm_apply_eq]

private theorem realizes_pair (hn : 4 ≤ n) (h : SG5BR.IsDModel Q n T) (i j : Fin n)
    (hij : i ≠ j) : Realizes T (flipSigns {i,j}) := by
  let a : Fin n := ⟨n-2, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have hab : a ≠ b := by intro he; have he' := congrArg Fin.val he; dsimp [a,b] at he'; omega
  have hs : e a + e b ∈ SG5BR.DSimple n :=
    Or.inr ⟨a,b,by dsimp [a]; omega,by dsimp [b]; omega,rfl⟩
  have base : Realizes T (flipSigns {a,b}) := by
    have hr := realizes_comp (realizes_reflection h hs) (realizes_perm h (Equiv.swap a b))
    have heq : (fun y => y - dotProduct (e a + e b) y • (e a + e b)) ∘
        permute (Equiv.swap a b) = flipSigns {a,b} := by
      funext x k
      simp only [Function.comp_apply, add_dotProduct, single_one_dotProduct]
      by_cases hka : k = a
      · subst k; simp [e, flipSigns, permute, hab]
      by_cases hkb : k = b
      · subst k; simp [e, flipSigns, permute, hab.symm]
      · simp [e, flipSigns, permute, hka, hkb,
          Equiv.swap_apply_of_ne_of_ne hka hkb]
    rwa [heq] at hr
  obtain ⟨p,ha,hb⟩ := perm_pair hab hij
  have hr := realizes_comp (realizes_perm h p) (realizes_comp base (realizes_perm h p⁻¹))
  have heq : permute p ∘ (flipSigns {a,b} ∘ permute p⁻¹) = flipSigns {i,j} := by
    funext x k
    have hcancel : (p⁻¹).symm (p.symm k) = k := p.apply_symm_apply k
    simp [permute, flipSigns, Equiv.symm_apply_eq, ha, hb, hcancel]
  rwa [heq] at hr

private theorem realizes_signs (hn : 4 ≤ n) (h : SG5BR.IsDModel Q n T) (s : Finset (Fin n))
    (hs : Even s.card) : Realizes T (flipSigns s) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hem : s = ∅
    · subst s
      have he : flipSigns (∅ : Finset (Fin n)) = id := by funext x k; simp [flipSigns]
      rw [he]; exact realizes_id
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    have hci := Finset.card_erase_add_one hi
    have hpos : 0 < (s.erase i).card := by rcases hs with ⟨k,hk⟩; omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    let d := (s.erase i).erase j
    have hd : d ⊂ s := (Finset.erase_ssubset hj).trans (Finset.erase_ssubset hi)
    have hcd := Finset.card_erase_add_one hj
    have hed : Even d.card := by
      rcases hs with ⟨k,hk⟩
      exact ⟨k-1, by dsimp [d]; omega⟩
    have hr := realizes_comp (realizes_pair hn h i j hne) (ih d hd hed)
    have heq : flipSigns {i,j} ∘ flipSigns d = flipSigns s := by
      funext x k
      by_cases hki : k = i
      · subst k; simp [flipSigns, d, hi]
      by_cases hkj : k = j
      · subst k; simp [flipSigns, d, (Finset.mem_erase.mp hj).2]
      · simp [flipSigns, d, hki, hkj]
    rwa [heq] at hr

private theorem realizes_signed (hn : 4 ≤ n) (h : SG5BR.IsDModel Q n T)
    (v : LCDNE.SPerm n) (hv : LCDNE.InD v) : Realizes T (LCDNE.act v) := by
  let s := univ.filter (fun i => v.ε i = -1)
  have hs := realizes_signs hn h s hv
  have hr := realizes_comp (realizes_perm h v.σ) hs
  have heq : permute v.σ ∘ flipSigns s = LCDNE.act v := by
    funext x k
    rcases v.hε (v.σ.symm k) with hh | hh <;> simp [permute, flipSigns, s, LCDNE.act, hh]
  rwa [heq] at hr

private theorem simple_positive {a : E n} (ha : a ∈ SG5BR.DSimple n) :
    a ∈ LCDNE.PosRoots n := by
  rcases ha with ⟨i,j,hh,rfl⟩ | ⟨i,j,hi,hj,rfl⟩
  · exact ⟨i,j,Fin.mk_lt_mk.mpr (by omega),-1,Or.inr rfl,by simp [sub_eq_add_neg]⟩
  · exact ⟨i,j,Fin.mk_lt_mk.mpr (by omega),1,Or.inl rfl,by simp⟩

private theorem positive_root {a : E n} (ha : a ∈ LCDNE.PosRoots n) : a ∈ LCDNE.Roots n := by
  obtain ⟨i,j,hij,t,ht,rfl⟩ := ha
  exact ⟨i,j,hij.ne,1,t,Or.inl rfl,ht,by simp⟩

private theorem act_roots (v : LCDNE.SPerm n) {r : E n} (hr : r ∈ LCDNE.Roots n) :
    LCDNE.act v r ∈ LCDNE.Roots n := by
  obtain ⟨i,j,hij,s,t,hs,ht,rfl⟩ := hr
  have signs (a : ℝ) (k : Fin n) (ha : a = 1 ∨ a = -1) :
      a * (v.ε k : ℝ) = 1 ∨ a * (v.ε k : ℝ) = -1 := by
    rcases ha with rfl | rfl <;> rcases v.hε k with h | h <;> simp [h]
  refine ⟨v.σ i,v.σ j,v.σ.injective.ne hij,_,_,signs _ i hs,signs _ j ht,?_⟩
  funext k
  obtain ⟨k,rfl⟩ := v.σ.surjective k
  by_cases hki : k = i
  · subst k
    simp [LCDNE.act, hij]
    ring
  by_cases hkj : k = j
  · subst k
    simp [LCDNE.act, hij.symm]
    ring
  · simp [LCDNE.act, hki, hkj]

private theorem roots_forward (h : SG5BR.IsDModel Q n T) {r : V Q} (hr : r ∈ roots Q.cs) :
    T r ∈ LCDNE.Roots n := by
  obtain ⟨g,i,rfl⟩ := hr
  obtain ⟨v,_,hv⟩ := h.2 g
  rw [hv]
  exact act_roots v (positive_root (simple_positive (h.1 i)))

private theorem lift_positive (hn : 4 ≤ n) (h : SG5BR.IsDModel Q n T) {r : E n}
    (hr : r ∈ LCDNE.PosRoots n) : ∃ x ∈ roots Q.cs, T x = r := by
  obtain ⟨i,j,hij,t,ht,rfl⟩ := hr
  let a : Fin n := ⟨n-2, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have ha : a.val+2 = n := by dsimp [a]; omega
  have hb : b.val+1 = n := by dsimp [b]; omega
  have hab : a ≠ b := by intro he; rw [he] at ha; omega
  obtain ⟨p,hpa,hpb⟩ := perm_pair hab hij.ne
  have hs : e a + t • e b ∈ SG5BR.DSimple n := by
    rcases ht with rfl | rfl
    · exact Or.inr ⟨a,b,ha,hb,by simp [e]⟩
    · exact Or.inl ⟨a,b,by omega,by simp [e, sub_eq_add_neg]⟩
  obtain ⟨l,hl⟩ := simple_lift h hs
  obtain ⟨g,hg⟩ := realizes_perm h p
  refine ⟨grp Q g (simpleRoot l), ⟨g,l,rfl⟩, ?_⟩
  rw [hg,hl]
  change permute p (e a) + t • permute p (e b) = _
  rw [permute_e, permute_e, hpa, hpb]

private theorem signed_positive_or_negative {r : E n} (hr : r ∈ LCDNE.Roots n) :
    r ∈ LCDNE.PosRoots n ∨ -r ∈ LCDNE.PosRoots n := by
  have ordered (i j : Fin n) (hij : i < j) (s t : ℝ) (hs : s = 1 ∨ s = -1)
      (ht : t = 1 ∨ t = -1) :
      s • e i + t • e j ∈ LCDNE.PosRoots n ∨ -(s • e i + t • e j) ∈ LCDNE.PosRoots n := by
    rcases hs with rfl | rfl
    · exact Or.inl ⟨i,j,hij,t,ht,by simp [e]⟩
    · right
      refine ⟨i,j,hij,-t,?_,?_⟩
      · rcases ht with rfl | rfl <;> simp
      · simp [e, add_comm]
  obtain ⟨i,j,hij,s,t,hs,ht,rfl⟩ := hr
  rcases lt_or_gt_of_ne hij with hh | hh
  · exact ordered i j hh s t hs ht
  · rw [add_comm]
    exact ordered j i hh t s ht hs

private def weight (n : ℕ) : E n := fun i => (n : ℝ) - (i.val : ℝ)

private theorem positive_weight {r : E n} (hr : r ∈ LCDNE.PosRoots n) :
    0 < dotProduct r (weight n) := by
  obtain ⟨i,j,hij,t,ht,rfl⟩ := hr
  rw [add_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct, smul_eq_mul]
  have h₁ : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  have h₂ : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  rcases ht with rfl | rfl <;> dsimp [weight] <;> linarith

private theorem nonneg_weight (h : SG5BR.IsDModel Q n T) (x : V Q) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ dotProduct (T x) (weight n) := by
  rw [← simple_expansion x, map_sum, sum_dotProduct]
  apply Finset.sum_nonneg
  intro i _
  rw [map_smul, smul_dotProduct, smul_eq_mul]
  exact mul_nonneg (hx i) (positive_weight (simple_positive (h.1 i))).le

private theorem positive_iff (hn : 4 ≤ n) (h : SG5BR.IsDModel Q n T) (x : V Q) :
    IsPosRoot Q x ↔ T x ∈ LCDNE.PosRoots n := by
  constructor
  · rintro ⟨hr,hx⟩
    rcases signed_positive_or_negative (roots_forward h hr) with hy | hy
    · exact hy
    · have hpos := positive_weight hy
      rw [neg_dotProduct] at hpos
      linarith [nonneg_weight h x hx]
  · intro hy
    obtain ⟨z,hz,he⟩ := lift_positive hn h hy
    have hr : x ∈ roots Q.cs := T.injective he ▸ hz
    refine ⟨hr, ?_⟩
    rcases (F8.root_nonneg_or_nonpos Q.cs x hr).1 with hp | hh
    · exact hp
    · have hneg := nonneg_weight h (-x) (fun i => neg_nonneg.mpr (hh i))
      rw [map_neg, neg_dotProduct] at hneg
      linarith [positive_weight hy]

private theorem form_zero (h : SG5BR.IsDModel Q n T) (x y : V Q) :
    LCDNE.dot (T x) (T y) = 0 ↔ bf Q x y = 0 := by
  change dotProduct (T x) (T y) = 0 ↔ _
  rw [model_form h]
  simp

private theorem joined_iff (h : SG5BR.IsDModel Q n T) (x y : V Q) :
    LCDNE.Jn (T x) (T y) ↔ DIMC.Jn Q x y := by
  exact and_congr (not_congr T.injective.eq_iff) (not_congr (form_zero h x y))

private theorem positive_subsystem (hn : 4 ≤ n) (h : SG5BR.IsDModel Q n T)
    {w : Q.G} {v : LCDNE.SPerm n} (hw : ∀ x, T (grp Q w x) = LCDNE.act v (T x)) :
    T '' (DIMC.PS Q 1 (DIMC.RP Q {x | grp Q w x = x ∨ grp Q w x = -x})) =
       LCDNE.Zr v ∩ LCDNE.PosRoots n := by
  have fixed (y : V Q) :
      (LCDNE.act v (T y) = T y ∨ LCDNE.act v (T y) = -(T y)) ↔
      (grp Q w y = y ∨ grp Q w y = -y) := by
    rw [← hw, ← map_neg, T.injective.eq_iff, T.injective.eq_iff]
  ext z
  obtain ⟨x,rfl⟩ := T.surjective z
  rw [T.injective.mem_set_image]
  change ((x ∈ roots Q.cs ∧ ∀ y, (grp Q w y = y ∨ grp Q w y = -y) → bf Q x y = 0) ∧
    IsPosRoot Q (grp Q (1:Q.G)⁻¹ x)) ↔ _
  have h1 : grp Q (1:Q.G)⁻¹ x = x := by
    rw [inv_one]; exact F16.Glue.geometricRepresentation_one_apply Q.cs x
  rw [h1]
  constructor
  · rintro ⟨⟨hr,ho⟩,hp⟩
    refine ⟨⟨roots_forward h hr, ?_⟩,(positive_iff hn h x).mp hp⟩
    intro z hz
    obtain ⟨y,rfl⟩ := T.surjective z
    exact (form_zero h x y).mpr (ho y ((fixed y).mp hz))
  · rintro ⟨⟨_,ho⟩,hp⟩
    have hx := (positive_iff hn h x).mpr hp
    exact ⟨⟨hx.1, fun y hy => (form_zero h x y).mp (ho (T y) ((fixed y).mpr hy))⟩,hx⟩

private theorem simple_subsystem (P : Set (V Q)) :
    T '' DIMC.Smp Q P = LCDNE.Smp (T '' P) := by
  have span_iff (A : Set (V Q)) (x : V Q) :
      T x ∈ Submodule.span NNReal (T '' A) ↔ x ∈ Submodule.span NNReal A :=
    Submodule.apply_mem_span_image_iff_mem_span
      (f := T.toLinearMap.restrictScalars NNReal) T.injective
  ext z
  obtain ⟨x,rfl⟩ := T.surjective z
  rw [T.injective.mem_set_image]
  change (x ∈ P ∧ x ∉ Submodule.span NNReal (P \ {x})) ↔
    (T x ∈ T '' P ∧ T x ∉ Submodule.span NNReal (T '' P \ {T x}))
  have hs : T '' (P \ {x}) = T '' P \ {T x} := by rw [Set.image_sdiff T.injective, Set.image_singleton]
  rw [T.injective.mem_set_image, ← hs, span_iff]

private def Component {α : Type*} (R : α → α → Prop) (Z C : Set α) : Prop :=
  C ⊆ Z ∧ C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ Z, R x y → y ∈ C) ∧
    ∀ D ⊆ C, D.Nonempty → (∀ x ∈ D, ∀ y ∈ C, R x y → y ∈ D) → D = C

private theorem image_component {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α ≃ β) (rel : ∀ x y, S (f x) (f y) ↔ R x y) {Z C : Set α}
    (hc : Component R Z C) : Component S (f '' Z) (f '' C) := by
  obtain ⟨hsub,hne,hcl,hmin⟩ := hc
  refine ⟨Set.image_mono hsub, hne.image f, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hr
    exact ⟨y,hcl x hx y hy ((rel x y).mp hr),rfl⟩
  · intro D hD hn hd
    obtain ⟨A,rfl⟩ := f.surjective.image_surjective D
    have he : A = C := hmin A (fun x hx => f.injective.mem_set_image.mp (hD ⟨x,hx,rfl⟩))
      (Set.image_nonempty.mp hn) (fun x hx y hy hr =>
        f.injective.mem_set_image.mp (hd (f x) ⟨x,hx,rfl⟩ (f y) ⟨y,hy,rfl⟩ ((rel x y).mpr hr)))
    rw [he]

private theorem component_iff (h : SG5BR.IsDModel Q n T) (Z C : Set (V Q)) :
    LCDNE.IsCompS (T '' Z) (T '' C) ↔ DIMC.IsCompS Q Z C := by
  let f := T.toEquiv
  change Component LCDNE.Jn (f '' Z) (f '' C) ↔ Component (DIMC.Jn Q) Z C
  have hr (x y) : LCDNE.Jn (f x) (f y) ↔ DIMC.Jn Q x y := joined_iff h x y
  constructor
  · intro hc
    have hs (x y) : DIMC.Jn Q (f.symm x) (f.symm y) ↔ LCDNE.Jn x y := by
      simpa only [Equiv.apply_symm_apply] using (hr (f.symm x) (f.symm y)).symm
    simpa only [f.symm_image_image] using image_component f.symm hs hc
  · exact image_component f hr

private theorem shape_iff (h : SG5BR.IsDModel Q n T) (Z C : Set (V Q)) (b : V Q) :
    LCDNE.OddShape (T '' Z) (T '' C) (T b) ↔ DIMC.OddShape Q Z C b := by
  have neigh : T '' {y | y ∈ C ∧ DIMC.Jn Q b y} = {y | y ∈ T '' C ∧ LCDNE.Jn (T b) y} := by
    ext z
    obtain ⟨y,rfl⟩ := T.surjective z
    simp only [T.injective.mem_set_image, Set.mem_ofPred_eq, joined_iff h]
  have remove : T '' (C \ {b}) = T '' C \ {T b} := by
    rw [Set.image_sdiff T.injective, Set.image_singleton]
  unfold LCDNE.OddShape DIMC.OddShape
  rw [component_iff h, T.injective.mem_set_image, ← neigh, Set.ncard_image_of_injective _ T.injective,
    ← remove]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro hall A ha
    simpa only [Set.ncard_image_of_injective _ T.injective] using
      hall (T '' A) ((component_iff h _ _).mpr ha)
  · intro hall D hd
    obtain ⟨A,rfl⟩ := T.surjective.image_surjective D
    rw [Set.ncard_image_of_injective _ T.injective]
    exact hall A ((component_iff h _ _).mp hd)

private theorem odd_at_iff (hn : 4 ≤ n) (h : SG5BR.IsDModel Q n T)
    {w : Q.G} {v : LCDNE.SPerm n} (hw : ∀ x, T (grp Q w x) = LCDNE.act v (T x))
    (Z C : Set (V Q)) (b : V Q) :
    LCDNE.OddAt (T '' Z) (T '' C) v (T b) ↔ DIMC.OddAt Q Z C w b := by
  constructor
  · rintro ⟨hs,u,hu,hfix,hact⟩
    obtain ⟨g,hg⟩ := realizes_signed hn h u hu
    refine ⟨(shape_iff h Z C b).mp hs,g,?_,?_⟩
    · intro x hx
      apply T.injective
      rw [hg]
      apply hfix
      rintro _ ⟨c,hc,rfl⟩
      exact (form_zero h c x).mpr (hx c hc)
    · intro c hc
      apply T.injective
      rw [hw,hg]
      exact hact _ ⟨c,hc,rfl⟩
  · rintro ⟨hs,g,hfix,hact⟩
    obtain ⟨u,hu,hg⟩ := h.2 g
    refine ⟨(shape_iff h Z C b).mpr hs,u,hu,?_,?_⟩
    · intro y hy
      obtain ⟨x,rfl⟩ := T.surjective y
      rw [← hg]
      apply congrArg T
      exact hfix x (fun c hc => (form_zero h c x).mp (hy _ ⟨c,hc,rfl⟩))
    · rintro _ ⟨c,hc,rfl⟩
      rw [← hw, ← hg]
      exact congrArg T (hact c hc)

theorem bridge (hn : 4 ≤ n) (h : SG5BR.IsDModel Q n T)
    {w : Q.G} {v : LCDNE.SPerm n} (hw : ∀ x, T (grp Q w x) = LCDNE.act v (T x)) :
    RHOP.bw Q w = (LCDNE.OddComps v).ncard := by
  have hz : T '' RHOP.Zs Q w = LCDNE.Smp (LCDNE.Zr v ∩ LCDNE.PosRoots n) := by
    rw [RHOP.Zs, simple_subsystem, positive_subsystem hn h hw]
  have comps : Set.image (Set.image T) (RHOP.oddComps Q w) = LCDNE.OddComps v := by
    ext D
    obtain ⟨C,rfl⟩ := T.surjective.image_surjective D
    rw [T.injective.image_injective.mem_set_image]
    change (∃ b, DIMC.OddAt Q (RHOP.Zs Q w) C w b) ↔
      ∃ b, LCDNE.OddAt (LCDNE.Smp (LCDNE.Zr v ∩ LCDNE.PosRoots n)) (T '' C) v b
    rw [← hz]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨T b,(odd_at_iff hn h hw _ _ _).mpr hb⟩
    · rintro ⟨z,hz'⟩
      obtain ⟨b,rfl⟩ := T.surjective z
      exact ⟨b,(odd_at_iff hn h hw _ _ _).mp hz'⟩
  rw [RHOP.bw, ← comps, Set.ncard_image_of_injective _ T.injective.image_injective]

end HXSG5BRAux

theorem SG5BR.unitProof_SG5BR : SG5BR.UNIT_SG5BR := by
  intro n hn Q T h w v hw
  exact HXSG5BRAux.bridge hn h hw
