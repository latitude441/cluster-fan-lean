/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1signrs.Part1
public import Library.Base016.Basic
public import Library.Base049.Basic
public import Library.StepsL3s.L3split
public import Library.Steps.P1fc1p
public import Library.Steps.Hxfussb
public import Library.Steps.O1b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace HXP1SIGNAux
namespace Foundation
section
namespace RSIDE

open F1 _root_.F16 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable def alt (Q : CoxFactor) : Bool → ℕ → Q.G
  | _, 0 => 1
  | e, k + 1 => Q.chi.prod e * alt Q (!e) k

noncomputable def xw (Q : CoxFactor) (F : F16.Refl) (s : ℕ) : Q.G := alt Q (!(HXU06.jcol F)) s

noncomputable def uw (Q : CoxFactor) (F : F16.Refl) (s : ℕ) : Q.G := alt Q (HXU06.jcol F) s

def InInv (Q : CoxFactor) (x : Q.G) (g : Q.B →₀ ℝ) : Prop :=
  IsPosRoot Q g ∧ IsNegRoot Q (grp Q x⁻¹ g)

def InSlice (Q : CoxFactor) (F : F16.Refl) (s : ℕ) (i : Q.B) (b : Q.B →₀ ℝ) : Prop :=
  (s = 0 ∧ ¬ InJ Q F i ∧ b = -simpleRoot i) ∨
  (1 ≤ s ∧ s ≤ Q.chi.order ∧ (InJ Q F i ↔ s % 2 = 1) ∧ b = grp Q (uw Q F (s - 1)) (simpleRoot i)) ∨
  (s = Q.chi.order + 1 ∧ ∃ j, InJ Q F j ∧ b = -simpleRoot j ∧ i = F16.opp Q.cs Set.univ j)

end RSIDE

namespace SLC

open F1 _root_.F16 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def SLC_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl),
    (∀ s t g, s ≤ t → t ≤ Q.chi.order → InInv Q (xw Q F s) g → InInv Q (xw Q F t) g) ∧
    (∀ g, IsPosRoot Q g → InInv Q (xw Q F Q.chi.order) g) ∧
    (∀ b, b ∈ aPos Q.cs ↔ ∃ s i, InSlice Q F s i b) ∧
    (∀ b, IsPosRoot Q b ↔ ∃ s i, 1 ≤ s ∧ s ≤ Q.chi.order ∧ InSlice Q F s i b) ∧
    (∀ b s i t k, InSlice Q F s i b → InSlice Q F t k b → s = t ∧ i = k)

def SLC_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (s : ℕ) (i : Q.B) (b : Q.B →₀ ℝ), InSlice Q F s i b →
    (s ≤ Q.chi.order → lam Q b = (epsJ F / 2) • grp Q (xw Q F s) (omegaV Q i)) ∧
    (1 ≤ s → lam Q b = (epsJ F / 2) • grp Q (xw Q F (s - 1)) (omegaV Q i))

def SLC_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl),
    (∀ k, k ≤ Q.chi.order → uw Q F k * F16.longest Q.cs Set.univ = xw Q F (Q.chi.order - k)) ∧
    (∀ s i b, s ≤ Q.chi.order → InSlice Q F s i b →
      InSlice Q F (Q.chi.order - s) (F16.opp Q.cs Set.univ i) (cKb Q F b)) ∧
    (∀ s i b, 1 ≤ s → InSlice Q F s i b →
      InSlice Q F (Q.chi.order + 2 - s) (F16.opp Q.cs Set.univ i) (grp Q (Q.chi.prod (HXU06.jcol F)) b))

def SLC_D : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (s : ℕ) (i : Q.B) (b g : Q.B →₀ ℝ), InSlice Q F s i b → IsPosRoot Q g →
    (s ≤ Q.chi.order → (InInv Q (xw Q F s) g → epsJ F * bf Q g (lam Q b) ≤ 0) ∧
      (¬ InInv Q (xw Q F s) g → 0 ≤ epsJ F * bf Q g (lam Q b))) ∧
    (s = Q.chi.order + 1 → epsJ F * bf Q g (lam Q b) ≤ 0)

def UNIT_SLC : Prop := SLC_A ∧ SLC_B ∧ SLC_C ∧ SLC_D

end SLC
end

section
namespace HXSLCAux

open F1 _root_.F16 F16 F18 HXRF RSIDE

open HXRF.U09b2Aux

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

def phase (e : Bool) (n : ℕ) : Bool := if n % 2 = 0 then e else !e

theorem phase_succ (e : Bool) (n : ℕ) : phase e (n+1) = phase (!e) n := by
  by_cases h : n % 2 = 0
  · simp [phase,h,show (n+1)%2 ≠ 0 by omega]
  · simp [phase,h,show (n+1)%2 = 0 by omega]

theorem phase_flip (e : Bool) (n : ℕ) : phase (!e) n = !(phase e n) := by
  by_cases h : n % 2 = 0 <;> simp [phase,h]

theorem alt_eq_aw (e : Bool) (n : ℕ) : alt Q e n = HXU06.U06oAux.aw Q e n := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => rw [alt,HXU06.U06oAux.aw_left,ih]

theorem alt_left (e : Bool) (n : ℕ) : alt Q e (n+1) = Q.chi.prod e * alt Q (!e) n := rfl

theorem alt_right (e : Bool) (n : ℕ) :
    alt Q e (n+1) = alt Q e n * Q.chi.prod (phase e n) := by
  induction n generalizing e with
  | zero => simp [alt,phase]
  | succ n ih =>
    rw [phase_succ,alt_left Q e (n+1),ih (!e),alt_left Q e n,mul_assoc]

theorem alt_long (e : Bool) : alt Q e Q.chi.order = longest Q.cs Set.univ := by
  rw [alt_eq_aw]
  exact F20.Glue.wordProd_awList_order Q.cs Q.irr (HXU06.U06oAux.colour20 Q) e

theorem alt_complement (e : Bool) (n : ℕ) (hn : n ≤ Q.chi.order) :
    alt Q e n * longest Q.cs Set.univ = alt Q (!e) (Q.chi.order-n) := by
  induction n generalizing e with
  | zero => simp [alt,alt_long]
  | succ n ih =>
    have hn' : Q.chi.order-n = (Q.chi.order-(n+1))+1 := by omega
    rw [alt_left Q e n,mul_assoc,ih (!e) (by omega),Bool.not_not,hn',alt_left,
      ← mul_assoc,colour_invol,one_mul]

noncomputable abbrev star (i : Q.B) := F16.opp Q.cs Set.univ i

theorem star_star (i : Q.B) : star Q (star Q i) = i := (F9.opp_univ_involutive Q.cs).1 i

theorem star_colour (i : Q.B) :
    Q.chi.colour (star Q i) = phase (Q.chi.colour i) Q.chi.order := by
  have cc := F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)
  by_cases hp : Q.chi.order % 2 = 0
  · exact (cc.1.mp (Nat.even_iff.mpr hp) i).trans (ite_eq_left hp).symm
  · have h := cc.2.1.mp (Nat.odd_iff.mpr (show Q.chi.order % 2 = 1 by omega)) i
    change Q.chi.colour (star Q i) ≠ Q.chi.colour i at h
    cases h₁ : Q.chi.colour (star Q i) <;> cases h₂ : Q.chi.colour i <;> simp_all [phase]

theorem phase_star (e : Bool) (n t : ℕ) (hp : (n+t)%2 = Q.chi.order%2) (i : Q.B)
    (hi : Q.chi.colour i = phase e n) : Q.chi.colour (star Q i) = phase e t := by
  rw [star_colour,hi]
  by_cases hn : n%2=0 <;> by_cases ht : t%2=0 <;>
    by_cases hh : Q.chi.order%2=0 <;> simp_all [phase] <;> omega

theorem inJ_col (F : Refl) (i : Q.B) : InJ Q F i ↔ Q.chi.colour i = HXU06.jcol F := by
  cases F <;> rfl

theorem slice_zero (F : Refl) (i : Q.B) (b : Q.B →₀ ℝ) :
    InSlice Q F 0 i b ↔ Q.chi.colour i = !(HXU06.jcol F) ∧ b = -simpleRoot i := by
  simp only [InSlice, inJ_col, false_and, true_and,
    Nat.zero_ne_add_one, or_false]
  cases Q.chi.colour i <;> cases HXU06.jcol F <;> simp

theorem slice_succ (F : Refl) (n : ℕ) (i : Q.B) (b : Q.B →₀ ℝ) :
    InSlice Q F (n+1) i b ↔ n ≤ Q.chi.order ∧
      Q.chi.colour i = phase (HXU06.jcol F) n ∧ b = grp Q (uw Q F n) (simpleRoot i) := by
  have hc : (InJ Q F i ↔ (n+1)%2=1) ↔ Q.chi.colour i = phase (HXU06.jcol F) n := by
    rw [inJ_col]
    by_cases h : n%2=0
    · simp [phase,h,show (n+1)%2=1 by omega]
    · cases Q.chi.colour i <;> cases HXU06.jcol F <;> simp [phase,h,show (n+1)%2=0 by omega]
  have hf (j : Q.B) : Q.chi.colour (star Q j) = phase (HXU06.jcol F) Q.chi.order ↔ InJ Q F j := by
    rw [star_colour,inJ_col]
    by_cases h : Q.chi.order%2=0 <;> simp [phase,h]
  have he (j : Q.B) : grp Q (uw Q F Q.chi.order) (simpleRoot j) = -simpleRoot (star Q j) := by
    rw [uw,alt_long]; exact F9.longest_simpleRoot Q.cs j
  simp only [InSlice,Nat.succ_ne_zero,false_and,false_or,Nat.succ_sub_one,
    Nat.succ_le_succ_iff,Nat.zero_le,true_and,hc,Nat.add_right_cancel_iff]
  constructor
  · rintro (⟨hn,hi,hb⟩ | ⟨rfl,j,hj,hb,rfl⟩)
    · exact ⟨by omega,hi,hb⟩
    · exact ⟨le_rfl,(hf _).2 hj,by rw [he,star_star,hb]⟩
  · rintro ⟨hn,hi,hb⟩
    obtain h | rfl := lt_or_eq_of_le hn
    · exact Or.inl ⟨by omega,hi,hb⟩
    · exact Or.inr ⟨rfl,star Q i,(hf _).1 (by rwa [star_star]),hb.trans (he _), (star_star Q i).symm⟩

noncomputable abbrev back (e : Bool) (n : ℕ) (g : Q.B →₀ ℝ) :=
  grp Q (alt Q e n)⁻¹ g

theorem back_succ (e : Bool) (n : ℕ) (g : Q.B →₀ ℝ) :
    back Q e (n+1) g = grp Q (Q.chi.prod (phase e n)) (back Q e n g) := by
  rw [back,alt_right,mul_inv_rev,prod_inv,group_mul]

theorem unback (e : Bool) (n : ℕ) (g v : Q.B →₀ ℝ) :
    back Q e n g = v ↔ g = grp Q (alt Q e n) v := by
  constructor
  · rintro rfl
    exact (F8.Bridge.geometricRepresentation_apply_inv_apply Q.cs _ _).symm
  · rintro rfl; exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs _ _

theorem prefix_pos (e : Bool) {n : ℕ} (hn : n < Q.chi.order) (i : Q.B)
    (hi : Q.chi.colour i = phase e n) :
    IsPosRoot Q (grp Q (alt Q e n) (simpleRoot i)) := by
  refine ⟨⟨_,i,rfl⟩,?_⟩
  rw [alt_eq_aw]
  exact HXU06.U06oAux.aw_nonneg Q e n hn i hi.symm

theorem back_root (e : Bool) (n : ℕ) {g : Q.B →₀ ℝ} (hg : IsPosRoot Q g) :
    back Q e n g ∈ roots Q.cs := F8.Bridge.geometricRepresentation_mem_roots Q.cs _ hg.1

theorem back_last (e : Bool) {g : Q.B →₀ ℝ} (hg : IsPosRoot Q g) :
    IsNegRoot Q (back Q e Q.chi.order g) := by
  unfold back
  rw [alt_long,show (longest Q.cs Set.univ)⁻¹ = longest Q.cs Set.univ from F20.Glue.longest_inv Q.cs]
  have h : grp Q (longest Q.cs Set.univ) g ∈
      (fun r => grp Q (longest Q.cs Set.univ) r) '' positiveRoots Q.cs := ⟨_,hg,rfl⟩
  change _ ∈ (fun β => F20.CoxeterSystem.geometricRepresentation Q.cs (F20.longest Q.cs Set.univ) β) '' F20.positiveRoots Q.cs at h
  rw [(F20.Glue.longest_roots_univ Q.cs).1] at h
  exact h

theorem neg_not_pos {g : Q.B →₀ ℝ} (h : IsNegRoot Q g) : ¬ IsNonneg g :=
  fun hp => (F8.root_nonneg_or_nonpos Q.cs g h.1).2 ⟨hp,h.2⟩

theorem persists (e : Bool) {g : Q.B →₀ ℝ} (hg : IsPosRoot Q g) {s t : ℕ}
    (hst : s ≤ t) (ht : t ≤ Q.chi.order) (hs : IsNegRoot Q (back Q e s g)) :
    IsNegRoot Q (back Q e t g) := by
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ n _ ih =>
    have hn := ih (by omega)
    have hr := back_root Q e (n+1) hg
    refine ⟨hr,(sign_root Q hr).resolve_left ?_⟩
    intro hnext
    have hp : IsPosRoot Q (-back Q e n g) :=
      ⟨(F16.Glue.neg_mem_roots_iff Q.cs _).2 hn.1,fun j => neg_nonneg.mpr (hn.2 j)⟩
    obtain ⟨i,hi,he⟩ := colour_cross Q (phase e n) _ hp (by
      intro h
      apply root_ne_zero' Q hr
      ext j
      have hj := h j
      rw [map_neg,← back_succ] at hj
      exact le_antisymm (neg_nonneg.mp (by simpa only [Finsupp.neg_apply] using hj)) (hnext j))
    have h := (unback Q e n g _).1 (neg_eq_iff_eq_neg.mp he)
    rw [map_neg] at h
    have p := prefix_pos Q e (by omega : n < Q.chi.order) i hi
    exact root_ne_zero' Q hg.1 (Finsupp.ext fun j => le_antisymm (by rw [h]; exact neg_nonpos.mpr (p.2 j)) (hg.2 j))

theorem cross_of_prefix (e : Bool) (n : ℕ) (i : Q.B) (g : Q.B →₀ ℝ)
    (hi : Q.chi.colour i = phase e n) (he : g = grp Q (alt Q e n) (simpleRoot i)) :
    IsNonneg (back Q e n g) ∧ IsNegRoot Q (back Q e (n+1) g) := by
  have h := (unback Q e n g _).2 he
  rw [back_succ,h,← hi,own_colour_neg]
  constructor
  · intro j; simp [simpleRoot,Finsupp.single_apply,apply_ite]
  · refine ⟨(F16.Glue.neg_mem_roots_iff Q.cs _).2 ⟨1,i,by simp⟩,?_⟩
    intro j; by_cases hj : i = j <;> simp [simpleRoot,hj]

theorem crossing_exists (e : Bool) {g : Q.B →₀ ℝ} (hg : IsPosRoot Q g) :
    ∃ n i, n < Q.chi.order ∧ Q.chi.colour i = phase e n ∧ g = grp Q (alt Q e n) (simpleRoot i) := by
  classical
  have ex : ∃ n, ¬ IsNonneg (back Q e n g) := ⟨_,neg_not_pos Q (back_last Q e hg)⟩
  let m := Nat.find ex
  have hm : ¬ IsNonneg (back Q e m g) := Nat.find_spec ex
  have hle : m ≤ Q.chi.order := Nat.find_min' ex (neg_not_pos Q (back_last Q e hg))
  have h0 : IsNonneg (back Q e 0 g) := by simpa [back,alt,grp] using (show IsNonneg g from hg.2)
  obtain ⟨n,hn⟩ : ∃ n, m = n+1 := Nat.exists_eq_succ_of_ne_zero (fun h => hm (h ▸ h0))
  have hp : IsNonneg (back Q e n g) := by
    by_contra h; have := Nat.find_min' ex h; change m ≤ n at this; omega
  rw [hn,back_succ] at hm
  obtain ⟨i,hi,he⟩ := colour_cross Q _ _ ⟨back_root Q e n hg,hp⟩ hm
  exact ⟨n,i,by omega,hi,(unback Q e n g _).1 he⟩

theorem simple_inj {i j : Q.B} (he : (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j) : i = j := by
  by_contra hn
  have := DFunLike.congr_fun he i
  simp [simpleRoot,hn] at this

theorem prefix_unique (e : Bool) {b : Q.B →₀ ℝ} {n m : ℕ} {i j : Q.B}
    (hn : n < Q.chi.order) (hm : m < Q.chi.order)
    (hi : Q.chi.colour i = phase e n) (hj : Q.chi.colour j = phase e m)
    (hb : b = grp Q (alt Q e n) (simpleRoot i)) (hb' : b = grp Q (alt Q e m) (simpleRoot j)) :
    n = m ∧ i = j := by
  have hg : IsPosRoot Q b := hb ▸ prefix_pos Q e hn i hi
  have c := cross_of_prefix Q e n i b hi hb
  have d := cross_of_prefix Q e m j b hj hb'
  have he : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · exact False.elim (neg_not_pos Q (persists Q e hg h hm.le c.2) d.1)
    · exact h
    · exact False.elim (neg_not_pos Q (persists Q e hg h hn.le d.2) c.1)
  subst m
  exact ⟨rfl,simple_inj Q (((unback Q e n b _).2 hb).symm.trans ((unback Q e n b _).2 hb'))⟩

theorem inner_pos (F : Refl) {s : ℕ} {i : Q.B} {b : Q.B →₀ ℝ}
    (hs : 1 ≤ s) (ht : s ≤ Q.chi.order) (hb : InSlice Q F s i b) : IsPosRoot Q b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  obtain ⟨_,hc,rfl⟩ := (slice_succ Q F n i b).1 hb
  exact prefix_pos Q _ (by omega) i hc

theorem positive_slices (F : Refl) (b : Q.B →₀ ℝ) :
    IsPosRoot Q b ↔ ∃ s i, 1 ≤ s ∧ s ≤ Q.chi.order ∧ InSlice Q F s i b := by
  constructor
  · intro hb
    obtain ⟨n,i,hn,hi,he⟩ := crossing_exists Q (HXU06.jcol F) hb
    exact ⟨n+1,i,by omega,by omega,(slice_succ Q F n i b).2 ⟨hn.le,hi,he⟩⟩
  · rintro ⟨s,i,hs,ht,hi⟩; exact inner_pos Q F hs ht hi

theorem negative_simple_not_pos (j : Q.B) : ¬ IsPosRoot Q (-simpleRoot j) := by
  intro h; have hj := h.2 j; norm_num [simpleRoot] at hj

theorem slice_label (F : Refl) {b : Q.B →₀ ℝ} {s : ℕ} {i : Q.B} (h : InSlice Q F s i b) :
    b ∈ aPos Q.cs := by
  apply (_root_.F16.mem_aPos Q.cs b).2
  rcases h with ⟨_,_,he⟩ | ⟨hl,hu,hc,he⟩ | ⟨_,j,_,he,_⟩
  · exact Or.inr ⟨_,he⟩
  · exact Or.inl (inner_pos Q F hl hu (Or.inr (Or.inl ⟨hl,hu,hc,he⟩)))
  · exact Or.inr ⟨_,he⟩

theorem neg_slice_cases (F : Refl) {j i : Q.B} {s : ℕ} (h : InSlice Q F s i (-simpleRoot j)) :
    (s = 0 ∧ ¬ InJ Q F j ∧ j = i) ∨
    (s = Q.chi.order+1 ∧ InJ Q F j ∧ i = star Q j) := by
  rcases h with ⟨hs,hi,he⟩ | ⟨hl,hu,hc,he⟩ | ⟨hs,k,hk,he,hi⟩
  · obtain rfl := simple_inj Q (neg_inj.mp he)
    exact Or.inl ⟨hs,hi,rfl⟩
  · exact False.elim (negative_simple_not_pos Q j (inner_pos Q F hl hu (Or.inr (Or.inl ⟨hl,hu,hc,he⟩))))
  · obtain rfl := simple_inj Q (neg_inj.mp he)
    exact Or.inr ⟨hs,hk,hi⟩

theorem pos_slice_bounds (F : Refl) {s : ℕ} {i : Q.B} {b : Q.B →₀ ℝ}
    (hg : IsPosRoot Q b) (h : InSlice Q F s i b) : 1 ≤ s ∧ s ≤ Q.chi.order := by
  rcases h with ⟨_,_,rfl⟩ | ⟨hl,hu,_⟩ | ⟨_,j,_,rfl,_⟩
  · exact False.elim (negative_simple_not_pos Q i hg)
  · exact ⟨hl,hu⟩
  · exact False.elim (negative_simple_not_pos Q j hg)

theorem slices_A : SLC.SLC_A := by
  intro Q F
  refine ⟨?_,?_,?_,positive_slices Q F,?_⟩
  · intro s t g hst ht h
    exact ⟨h.1,persists Q _ h.1 hst ht h.2⟩
  · intro g hg; exact ⟨hg,back_last Q _ hg⟩
  · intro b
    constructor
    · intro h
      rcases (_root_.F16.mem_aPos Q.cs b).1 h with hg | ⟨j,rfl⟩
      · obtain ⟨s,i,_,_,hs⟩ := (positive_slices Q F b).1 hg
        exact ⟨s,i,hs⟩
      · by_cases hj : InJ Q F j
        · exact ⟨_,_,Or.inr (Or.inr ⟨rfl,j,hj,rfl,rfl⟩)⟩
        · exact ⟨0,j,Or.inl ⟨rfl,hj,rfl⟩⟩
    · rintro ⟨s,i,h⟩; exact slice_label Q F h
  · intro b s i t j hs ht
    rcases (_root_.F16.mem_aPos Q.cs b).1 (slice_label Q F hs) with hg | ⟨k,rfl⟩
    · have a := pos_slice_bounds Q F hg hs
      have d := pos_slice_bounds Q F hg ht
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      obtain ⟨_,hi,he⟩ := (slice_succ Q F n i b).1 hs
      obtain ⟨_,hj,hf⟩ := (slice_succ Q F m j b).1 ht
      obtain ⟨rfl,rfl⟩ := prefix_unique Q _ (by omega : n < Q.chi.order) (by omega : m < Q.chi.order) hi hj he hf
      exact ⟨rfl,rfl⟩
    · rcases neg_slice_cases Q F hs with ⟨rfl,h,rfl⟩ | ⟨rfl,h,rfl⟩ <;>
        rcases neg_slice_cases Q F ht with ⟨rfl,h',rfl⟩ | ⟨rfl,h',rfl⟩ <;> simp_all

def weightSign (e : Bool) : ℝ := if e then 1 else -1

theorem sign_flip (e : Bool) : weightSign (!e) = -weightSign e := by
  cases e <;> norm_num [weightSign]

theorem eps_eq (F : Refl) : epsJ F = weightSign (HXU06.jcol F) := by cases F <;> rfl

theorem lam_simple (i : Q.B) :
    lam Q (simpleRoot i) = (weightSign (Q.chi.colour i) / 2) • omegaV Q i := by
  apply pair_ext Q
  intro j
  rw [lam_pair]
  change _ = (F16.CoxeterMatrix.geometricForm Q.M (_ • omegaV Q i)) (simpleRoot j)
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change _ = _ * bf Q (omegaV Q i) (simpleRoot j)
  rw [omegaV_spec Q i (omega_exists Q i) j]
  by_cases he : j = i
  · subst j; simp [weightSign,simpleRoot]
  · simp [simpleRoot,he]

theorem omega_fix (e : Bool) (i : Q.B) (hi : Q.chi.colour i ≠ e) :
    grp Q (Q.chi.prod e) (omegaV Q i) = omegaV Q i := by
  ext j
  rw [colour_act,omegaV_spec Q i (omega_exists Q i) j]
  by_cases hj : j = i
  · subst j; simp [hi]
  · simp [hj]

theorem prefix_lam (e : Bool) (n : ℕ) (i : Q.B) (hi : Q.chi.colour i = phase e n) :
    lam Q (grp Q (alt Q e n) (simpleRoot i)) =
      (weightSign e / 2) • grp Q (alt Q (!e) n) (omegaV Q i) := by
  induction n generalizing e with
  | zero =>
    change Q.chi.colour i = e at hi
    simpa [alt,grp,hi] using lam_simple Q i
  | succ n ih =>
    rw [phase_succ] at hi
    rw [alt_left Q e n,alt_left Q (!e) n,group_mul,group_mul,U07Aux.lam_block,
      ih (!e) hi,map_smul,sign_flip,neg_div,neg_smul,neg_neg]

theorem slices_B : SLC.SLC_B := by
  intro Q F s i b h
  cases s with
  | zero =>
    obtain ⟨hi,rfl⟩ := (slice_zero Q F i b).1 h
    constructor
    · intro _
      rw [HXU06.U06sAux.lam_neg,lam_simple,hi,sign_flip,eps_eq]
      simp [xw,alt,grp,neg_div]
    · omega
  | succ n =>
    obtain ⟨hn,hi,rfl⟩ := (slice_succ Q F n i b).1 h
    have hpre := prefix_lam Q _ n i hi
    rw [← eps_eq] at hpre
    refine ⟨?_,fun _ => hpre⟩
    intro _
    change _ = _ • grp Q (alt Q (!(HXU06.jcol F)) (n+1)) (omegaV Q i)
    rw [alt_right,group_mul,omega_fix]
    · exact hpre
    · rw [hi,phase_flip]; cases phase (HXU06.jcol F) n <;> decide

theorem signed_pair (F : Refl) (w : Q.G) (g : Q.B →₀ ℝ) (i : Q.B) :
    epsJ F * bf Q g ((epsJ F / 2) • grp Q w (omegaV Q i)) =
      (grp Q w⁻¹ g) i / 2 := by
  have hinv := U07Aux.form_invariant Q w (grp Q w⁻¹ g) (omegaV Q i)
  change bf Q (grp Q w (grp Q w⁻¹ g)) (grp Q w (omegaV Q i)) = _ at hinv
  rw [show grp Q w (grp Q w⁻¹ g) = g from F8.Bridge.geometricRepresentation_apply_inv_apply Q.cs w g] at hinv
  change bf Q g (grp Q w (omegaV Q i)) = bf Q (grp Q w⁻¹ g) (omegaV Q i) at hinv
  rw [omega_pair] at hinv
  unfold bf
  rw [map_smul,smul_eq_mul]
  change epsJ F * (_ * bf Q g (grp Q w (omegaV Q i))) = _
  rw [hinv]
  cases F <;> norm_num [epsJ] <;> ring

theorem slices_D : SLC.SLC_D := by
  intro Q F s i b g hs hg
  obtain ⟨hw,hp⟩ := slices_B Q F s i b hs
  constructor
  · intro ht
    rw [hw ht,signed_pair]
    constructor
    · intro h; exact div_nonpos_of_nonpos_of_nonneg (h.2.2 i) (by norm_num)
    · intro h
      have hr := back_root Q (!(HXU06.jcol F)) s hg
      have hn := (sign_root Q hr).resolve_right (fun hn => h ⟨hg,hr,hn⟩)
      exact div_nonneg (hn i) (by norm_num)
  · rintro rfl
    rw [hp (by omega),Nat.add_sub_cancel,signed_pair]
    exact div_nonpos_of_nonpos_of_nonneg ((back_last Q (!(HXU06.jcol F)) hg).2 i) (by norm_num)

theorem slice_signed (F : Refl) (s : ℕ) (i : Q.B) (b : Q.B →₀ ℝ) :
    InSlice Q F s i b ↔ s ≤ Q.chi.order+1 ∧ Q.chi.colour i = phase (!(HXU06.jcol F)) s ∧
      b = -grp Q (alt Q (HXU06.jcol F) s) (simpleRoot i) := by
  cases s with
  | zero => simp [slice_zero,phase,alt,grp]
  | succ n =>
    rw [slice_succ,phase_succ,Bool.not_not,Nat.succ_le_succ_iff]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro hi
    rw [alt_right,group_mul,← hi,own_colour_neg,map_neg,neg_neg]
    rfl

theorem complement_root (e : Bool) (n : ℕ) (hn : n ≤ Q.chi.order) (i : Q.B) :
    grp Q (alt Q e n) (simpleRoot i) =
      -grp Q (alt Q (!e) (Q.chi.order-n)) (simpleRoot (star Q i)) := by
  rw [← alt_complement Q e n hn,group_mul,
    show grp Q (longest Q.cs Set.univ) (simpleRoot (star Q i)) = -simpleRoot (star Q (star Q i)) from
      F9.longest_simpleRoot Q.cs _,star_star,map_neg,neg_neg]

theorem slices_C : SLC.SLC_C := by
  intro Q F
  let e := HXU06.jcol F
  refine ⟨fun k hk => alt_complement Q e k hk,?_,?_⟩
  · intro s i b hs hb
    have ⟨_,hi,_⟩ := (slice_signed Q F s i b).1 hb
    apply (slice_signed Q F _ _ _).2
    refine ⟨by omega,phase_star Q (!e) s _ (by omega) i hi,?_⟩
    have he : cKb Q F b = grp Q (alt Q (!e) s) (simpleRoot i) := by
      rw [cKb,show HXRF.cK Q F = Q.chi.prod (!e) by cases F <;> rfl]
      cases s with
      | zero =>
        obtain ⟨hc,rfl⟩ := (slice_zero Q F i b).1 hb
        change Q.chi.colour i = !e at hc
        rw [← hc,map_neg,own_colour_neg,neg_neg]
        simp [alt,grp]
      | succ n =>
        obtain ⟨_,_,rfl⟩ := (slice_succ Q F n i b).1 hb
        rw [alt_left Q (!e) n,Bool.not_not,group_mul]
        rfl
    rw [he,complement_root Q (!e) s hs,Bool.not_not]
  · intro s i b hs hb
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    obtain ⟨hn,hi,_⟩ := (slice_succ Q F n i b).1 hb
    obtain ⟨_,_,he⟩ := (slice_signed Q F (n+1) i b).1 hb
    rw [show Q.chi.order+2-(n+1) = (Q.chi.order-n)+1 by omega,slice_succ]
    refine ⟨by omega,phase_star Q e n _ (by omega) i hi,?_⟩
    rw [he,alt_left Q e n,group_mul,map_neg,U07Aux.block_involution,
      complement_root Q (!e) n hn,Bool.not_not,neg_neg]
    rfl

end HXSLCAux

theorem SLC.unitProof_SLC : SLC.UNIT_SLC := by
  exact ⟨HXSLCAux.slices_A, HXSLCAux.slices_B, HXSLCAux.slices_C, HXSLCAux.slices_D⟩
end

section
namespace F32

attribute [local instance high] Finset.decidableDforallFinset

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Coxeter

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

def parabolic (cs : CoxeterSystem M W) (J : Set B) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

export _root_.F26 (longest)

noncomputable def opp (cs : CoxeterSystem M W) (K : Set B) (i : B) : B :=
  @Classical.epsilon B ⟨i⟩ (fun j : B => longest cs K * cs.simple i * longest cs K = cs.simple j)

abbrev Bicolouring (cs : CoxeterSystem M W) := _root_.F26.Bicolouring cs

noncomputable abbrev Bicolouring.prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) : W :=
  _root_.F16.Bicolouring.prod (cs := cs) ⟨χ.colour, χ.comm⟩ b

noncomputable def Bicolouring.order [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ :=
  orderOf (χ.prod true * χ.prod false)

end Coxeter

section CoxeterAW

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def coxeterGraph (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

end CoxeterAW

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

export _root_.F9 (positiveRoots)

end Roots

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

export _root_.F26 (IsIrreducible)

end NewDefs

section CPF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) : Finset (B →₀ ℝ) :=
  letI : Fintype W := Fintype.ofFinite W
  ((Finset.univ : Finset (W × B)).image
      (fun p => CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2))).filter IsNonneg ∪
    (Finset.univ : Finset B).image (fun i => -simpleRoot i)

noncomputable abbrev Rphi [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  _root_.F16.Rphi (cs := cs) ⟨χ.colour, χ.comm⟩ a

end CPF

section NewF20

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def tauC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i then a
  else CoxeterSystem.geometricRepresentation cs (χ.prod e) a

noncomputable def qWalk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) : ℕ → B →₀ ℝ
  | 0 => -simpleRoot t
  | k + 1 => tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k)

noncomputable def tauOrbit [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Set (B →₀ ℝ) :=
  {b | ∃ l : List Bool, l.foldr (tauC χ) a = b}

end NewF20

end F32
end

section
namespace F32

namespace Glue

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def toF20 {cs : CoxeterSystem M W} (χ : F32.Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

section Transport

variable [Fintype B] {cs : CoxeterSystem M W}

theorem qWalk_eq (χ : F32.Bicolouring cs) : F32.qWalk χ = F20.qWalk (toF20 χ) := by
  funext t k
  induction k with
  | zero => rfl
  | succ k ih => simp only [F32.qWalk, F20.qWalk, ih]; rfl

theorem awList20_26 (χ : F20.Bicolouring cs) :
    F20.awList χ = F26.awList (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) := by
  funext e k
  induction k generalizing e with
  | zero => rfl
  | succ k ih => simp only [F20.awList, F26.awList, ih]; rfl

end Transport

theorem hsc20 [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ F20.roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (F20.coxeterGraph M).Adj i j) →
      ∃ k, β = F20.simpleRoot k ∨ β = -F20.simpleRoot k :=
  F26.hsc cs

theorem hred20 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : F20.IsIrreducible M)
    (χ : F20.Bicolouring cs) : ∀ e, cs.IsReduced (F20.awList χ e χ.order) := by
  rw [awList20_26]
  exact F26.hred cs hirr ⟨χ.colour, χ.comm⟩

end Glue

end F32
end

section
namespace F20

namespace OrbApi

attribute [local instance high] Finset.decidableDforallFinset

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem stepCol_succ (b : Bool) (k : ℕ) :
    (if (k + 1) % 2 = 0 then b else !b) = !(if k % 2 = 0 then b else !b) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h1 : ¬ (k + 1) % 2 = 0 := by omega
    rw [ite_eq_right h1, ite_eq_left h]
  · have h1 : (k + 1) % 2 = 0 := by omega
    have h2 : ¬ k % 2 = 0 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, Bool.not_not]

theorem stepCol_add_two (b : Bool) (k : ℕ) :
    (if (k + 1 + 1) % 2 = 0 then b else !b) = (if k % 2 = 0 then b else !b) := by
  rw [stepCol_succ, stepCol_succ, Bool.not_not]

theorem stepCol_stepCol (b : Bool) (k : ℕ) :
    (if k % 2 = 0 then (if k % 2 = 0 then b else !b) else !(if k % 2 = 0 then b else !b)) = b := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_left h, ite_eq_left h]
  · have h2 : ¬ k % 2 = 0 := by omega
    rw [ite_eq_right h2, ite_eq_right h2, Bool.not_not]

theorem bool_eq_not_of_ne {b c : Bool} (h : ¬ b = c) : b = !c := by
  revert h
  cases b <;> cases c <;> decide

theorem mem_classList_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B) :
    i ∈ classList χ e ↔ χ.colour i = e := by
  unfold classList
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

theorem awList_succ_right [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) :
    ∀ e : Bool, awList χ e (k + 1) = awList χ e k ++ classList χ (if k % 2 = 0 then e else !e) := by
  induction k with
  | zero =>
    intro e
    have h0 : (0 : ℕ) % 2 = 0 := rfl
    show classList χ e ++ [] = [] ++ classList χ (if 0 % 2 = 0 then e else !e)
    rw [ite_eq_left h0, List.append_nil, List.nil_append]
  | succ k ih =>
    intro e
    have hc : (if k % 2 = 0 then !e else !!e) = (if (k + 1) % 2 = 0 then e else !e) := by
      rw [stepCol_succ]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [ite_eq_left h, ite_eq_left h]
      · have h2 : ¬ k % 2 = 0 := by omega
        rw [ite_eq_right h2, ite_eq_right h2]
    show classList χ e ++ awList χ (!e) (k + 1) = (classList χ e ++ awList χ (!e) k) ++ _
    rw [ih (!e), hc, List.append_assoc]

theorem awList_prefix [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k n : ℕ)
    (hn : k ≤ n) : ∃ D, awList χ e n = awList χ e k ++ D := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨[], (List.append_nil _).symm⟩
  | succ n ih =>
    rcases Nat.lt_or_ge n k with h | h
    · obtain rfl : k = n + 1 := by omega
      exact ⟨[], (List.append_nil _).symm⟩
    · obtain ⟨D, hD⟩ := ih h
      exact ⟨D ++ classList χ (if n % 2 = 0 then e else !e), by
        rw [awList_succ_right, hD, List.append_assoc]⟩

theorem awList_split [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k n : ℕ)
    (hn : k < n) :
    ∃ D, awList χ e n = awList χ e k ++ (classList χ (if k % 2 = 0 then e else !e) ++ D) := by
  obtain ⟨D, hD⟩ := awList_prefix χ e (k + 1) n hn
  exact ⟨D, by rw [hD, awList_succ_right, List.append_assoc]⟩

theorem isReduced_awList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (e : Bool) (k : ℕ) (hk : k ≤ χ.order) :
    cs.length (cs.wordProd (awList χ e k)) = (awList χ e k).length := by
  obtain ⟨D, hD⟩ := awList_prefix χ e k χ.order hk
  have h := (hRED e).take (awList χ e k).length
  rw [hD, List.take_left' rfl] at h
  exact h

theorem commute_simple_wordProd (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) (l : List B)
    (hl : ∀ j ∈ l, χ.colour j = χ.colour t) : Commute (cs.simple t) (cs.wordProd l) := by
  induction l with
  | nil =>
    rw [CoxeterSystem.wordProd_nil]
    exact Commute.one_right _
  | cons a l ih =>
    rw [CoxeterSystem.wordProd_cons]
    have ha : χ.colour a = χ.colour t := hl a (by simp)
    exact (χ.comm t a ha.symm).mul_right (ih fun j hj => hl j (List.mem_cons_of_mem a hj))

theorem classList_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    ∃ l : List B, cs.wordProd (classList χ (χ.colour t)) = cs.simple t * cs.wordProd l ∧
      l.length + 1 = (classList χ (χ.colour t)).length := by
  have ht : t ∈ classList χ (χ.colour t) := (mem_classList_iff χ _ t).2 rfl
  obtain ⟨l1, l2, h12⟩ := List.append_of_mem ht
  have hc : Commute (cs.simple t) (cs.wordProd l1) := by
    apply commute_simple_wordProd cs χ t l1
    intro j hj
    have hj' : j ∈ classList χ (χ.colour t) := by
      rw [h12]
      exact List.mem_append_left _ hj
    exact (mem_classList_iff χ _ j).1 hj'
  refine ⟨l1 ++ l2, ?_, ?_⟩
  · rw [h12]
    simp only [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons]
    calc cs.wordProd l1 * (cs.simple t * cs.wordProd l2)
        = cs.wordProd l1 * cs.simple t * cs.wordProd l2 := (mul_assoc _ _ _).symm
      _ = cs.simple t * cs.wordProd l1 * cs.wordProd l2 := by rw [hc.eq]
      _ = cs.simple t * (cs.wordProd l1 * cs.wordProd l2) := mul_assoc _ _ _
  · rw [h12]
    simp only [List.length_append, List.length_cons]
    omega

theorem length_mul_le_of_root_eq (cs : CoxeterSystem M W) (x z : W) (a b : B)
    (h : CoxeterSystem.geometricRepresentation cs x (simpleRoot a) =
      CoxeterSystem.geometricRepresentation cs (x * cs.simple a * z) (simpleRoot b)) :
    cs.length (x * cs.simple a * z * cs.simple b) ≤ cs.length x + cs.length z := by
  have hc := Glue.conj_eq_of_root_eq cs h
  have key : x * cs.simple a * z * cs.simple b = x * z := by
    have h1 : x * cs.simple a * z * cs.simple b =
        x * cs.simple a * z * cs.simple b * (x * cs.simple a * z)⁻¹ * (x * cs.simple a * z) := by
      rw [inv_mul_cancel_right]
    rw [h1, ← hc]
    calc x * cs.simple a * x⁻¹ * (x * cs.simple a * z)
        = x * (cs.simple a * cs.simple a) * z := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = x * z := by rw [cs.simple_mul_simple_self, mul_one]
  rw [key]
  exact cs.length_mul_le x z

theorem length_le_mul_simple_of_mem (cs : CoxeterSystem M W) (y : W) (b : B)
    (h : CoxeterSystem.geometricRepresentation cs y (simpleRoot b) ∈ positiveRoots cs) :
    cs.length y ≤ cs.length (y * cs.simple b) := by
  rcases Nat.lt_or_ge (cs.length (y * cs.simple b)) (cs.length y) with hlt | hle
  · exfalso
    have h1 := Glue.nonpos_of_length_gt cs y b hlt
    apply Glue.root_ne_zero cs h.1
    ext l
    rw [Finsupp.zero_apply]
    exact le_antisymm (h1 l) (h.2 l)
  · exact hle

theorem awList_root_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (e : Bool) (t t' : B) (k k' : ℕ)
    (hkk : k < k') (hk' : k' ≤ χ.order) (hf : (if k % 2 = 0 then e else !e) = χ.colour t)
    (hpos : CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k')) (simpleRoot t') ∈
      positiveRoots cs) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k)) (simpleRoot t) ≠
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k')) (simpleRoot t') := by
  intro hroot
  obtain ⟨D, hD⟩ := awList_split χ e k k' hkk
  rw [hf] at hD
  obtain ⟨l, hl, hlen⟩ := classList_split cs χ t
  have hy : cs.wordProd (awList χ e k') =
      cs.wordProd (awList χ e k) * cs.simple t * (cs.wordProd l * cs.wordProd D) := by
    rw [hD, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_append, hl]
    simp only [mul_assoc]
  have hr : cs.length (cs.wordProd (awList χ e k')) = (awList χ e k').length :=
    isReduced_awList cs χ hRED e k' hk'
  have hlen' : (awList χ e k').length = (awList χ e k).length + (l.length + 1 + D.length) := by
    rw [hD]
    simp only [List.length_append]
    omega
  rw [hy] at hroot hpos hr
  have hA := length_mul_le_of_root_eq cs _ _ t t' hroot
  have hB := length_le_mul_simple_of_mem cs _ t' hpos
  have hlx := cs.length_wordProd_le (awList χ e k)
  have hlz := cs.length_mul_le (cs.wordProd l) (cs.wordProd D)
  have hl1 := cs.length_wordProd_le l
  have hl2 := cs.length_wordProd_le D
  omega

theorem neg_simpleRoot_inj (i j : B) : -simpleRoot i = -simpleRoot j ↔ i = j := by
  rw [neg_inj]
  exact Finsupp.single_left_inj one_ne_zero

theorem neg_simpleRoot_ne_of_nonneg (i : B) (β : B →₀ ℝ) (hβ : IsNonneg β) : -simpleRoot i ≠ β := by
  intro h
  have h1 := hβ i
  rw [← h, Finsupp.neg_apply, Glue.simpleRoot_apply_self] at h1
  norm_num at h1

theorem tauC_neg_simpleRoot_of_ne [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B)
    (hi : χ.colour i ≠ e) : tauC χ e (-simpleRoot i) = -simpleRoot i := by
  unfold tauC
  rw [ite_eq_left ⟨i, hi, rfl⟩]

theorem qWalk_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (k : ℕ) (hk : k < χ.order) : qWalk χ t (k + 1) ∈ positiveRoots cs := by
  have h := (PathApi.path_P cs hirr χ hRED hSC t).1 (k + 2) (by omega) (by omega)
  have e : k + 2 - 1 = k + 1 := by omega
  rw [e] at h
  exact h

theorem walk_end [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) : qWalk χ t (χ.order + 1) = -simpleRoot (opp cs Set.univ t) := by
  have h := (PathApi.path_P cs hirr χ hRED hSC t).2
  have e : χ.order + 2 - 1 = χ.order + 1 := by omega
  rw [e] at h
  exact h

theorem colour_opp_ne_stepCol_end [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) :
    χ.colour (opp cs Set.univ t) ≠ (if (χ.order + 1) % 2 = 0 then χ.colour t else !χ.colour t) := by
  obtain ⟨hev, hod, -, -⟩ := Glue.lemmaCC cs hirr χ
  rcases Nat.even_or_odd χ.order with h | h
  · have hc := hev.1 h t
    obtain ⟨r, hr⟩ := h
    have h1 : ¬ (χ.order + 1) % 2 = 0 := by omega
    rw [ite_eq_right h1, hc]
    cases χ.colour t <;> decide
  · have hc := hod.1 h t
    obtain ⟨r, hr⟩ := h
    have h1 : (χ.order + 1) % 2 = 0 := by omega
    rw [ite_eq_left h1]
    exact hc

theorem walk_end_succ [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) : qWalk χ t (χ.order + 1 + 1) = -simpleRoot (opp cs Set.univ t) := by
  show tauC χ (if (χ.order + 1) % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t (χ.order + 1)) = _
  rw [walk_end cs hirr χ hRED hSC t]
  exact tauC_neg_simpleRoot_of_ne χ _ _ (colour_opp_ne_stepCol_end cs hirr χ t)

theorem walk_cases [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (k : ℕ) (hk : k ≤ χ.order + 1) :
    (k = 0 ∧ qWalk χ t k = -simpleRoot t) ∨
      (k = χ.order + 1 ∧ qWalk χ t k = -simpleRoot (opp cs Set.univ t)) ∨
      (∃ m, k = m + 1 ∧ m < χ.order ∧ qWalk χ t k ∈ positiveRoots cs) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    exact Or.inl ⟨rfl, rfl⟩
  · rcases Nat.lt_or_ge k (χ.order + 1) with hlt | hge
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact Or.inr (Or.inr ⟨m, rfl, by omega, qWalk_pos cs hirr χ hRED hSC t m (by omega)⟩)
    · obtain rfl : k = χ.order + 1 := by omega
      exact Or.inr (Or.inl ⟨rfl, walk_end cs hirr χ hRED hSC t⟩)

theorem walk_same_e [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (k k' : ℕ) (hk : k < χ.order) (hk' : k' < χ.order)
    (he : (if k % 2 = 0 then χ.colour t else !χ.colour t) =
      (if k' % 2 = 0 then χ.colour t' else !χ.colour t'))
    (hq : qWalk χ t (k + 1) = qWalk χ t' (k' + 1)) : t' = t ∧ k = k' := by
  have hq1 := PathApi.qWalk_succ_eq cs χ hRED t k hk.le
  have hq2 := PathApi.qWalk_succ_eq cs χ hRED t' k' hk'.le
  have hP1 := qWalk_pos cs hirr χ hRED hSC t k hk
  have hP2 := qWalk_pos cs hirr χ hRED hSC t' k' hk'
  rw [hq1] at hP1
  rw [hq2] at hP2
  rw [hq1, hq2] at hq
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · rw [← he] at hP2 hq
    exact absurd hq (awList_root_ne cs χ hRED _ t t' k k' hlt hk'.le (stepCol_stepCol _ k) hP2)
  · rw [← he] at hq
    have h1 := Glue.geometricRepresentation_apply_injective cs _ hq
    exact ⟨((Finsupp.single_left_inj one_ne_zero).1 h1).symm, rfl⟩
  · rw [he] at hP1 hq
    exact absurd hq.symm (awList_root_ne cs χ hRED _ t' t k' k hgt hk.le (stepCol_stepCol _ k') hP1)

theorem stepCol_opp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) (k k'' : ℕ) (hkk : k + k'' + 1 = χ.order) :
    (if k'' % 2 = 0 then χ.colour (opp cs Set.univ t) else !χ.colour (opp cs Set.univ t)) =
      !(if k % 2 = 0 then χ.colour t else !χ.colour t) := by
  obtain ⟨hev, hod, -, -⟩ := Glue.lemmaCC cs hirr χ
  rcases Nat.even_or_odd χ.order with h | h
  · have hc := hev.1 h t
    obtain ⟨r, hr⟩ := h
    rw [hc]
    rcases Nat.mod_two_eq_zero_or_one k with h1 | h1
    · have h2 : ¬ k'' % 2 = 0 := by omega
      rw [ite_eq_right h2, ite_eq_left h1]
    · have h2 : k'' % 2 = 0 := by omega
      have h3 : ¬ k % 2 = 0 := by omega
      rw [ite_eq_left h2, ite_eq_right h3, Bool.not_not]
  · have hc : χ.colour (opp cs Set.univ t) = !χ.colour t := by
      have := hod.1 h t
      revert this
      cases χ.colour (opp cs Set.univ t) <;> cases χ.colour t <;> decide
    obtain ⟨r, hr⟩ := h
    rw [hc]
    rcases Nat.mod_two_eq_zero_or_one k with h1 | h1
    · have h2 : k'' % 2 = 0 := by omega
      rw [ite_eq_left h2, ite_eq_left h1]
    · have h2 : ¬ k'' % 2 = 0 := by omega
      have h3 : ¬ k % 2 = 0 := by omega
      rw [ite_eq_right h2, ite_eq_right h3]

theorem walk_pos_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (k k' : ℕ) (hk : k < χ.order) (hk' : k' < χ.order)
    (hq : qWalk χ t (k + 1) = qWalk χ t' (k' + 1)) :
    (t' = t ∧ k = k') ∨ (t' = opp cs Set.univ t ∧ k + k' + 1 = χ.order) := by
  by_cases he : (if k % 2 = 0 then χ.colour t else !χ.colour t) =
      (if k' % 2 = 0 then χ.colour t' else !χ.colour t')
  · exact Or.inl (walk_same_e cs hirr χ hRED hSC t t' k k' hk hk' he hq)
  · right
    have hinv := (Glue.opp_univ_involutive cs).1
    obtain ⟨k'', hk''⟩ : ∃ k'', k' + k'' + 1 = χ.order := ⟨χ.order - 1 - k', by omega⟩
    have htw := PathApi.twPath_b cs hirr χ hRED hSC (opp cs Set.univ t') (k' + 2) (by omega) (by omega)
    have e1 : χ.order + 3 - (k' + 2) - 1 = k'' + 1 := by omega
    have e2 : k' + 2 - 1 = k' + 1 := by omega
    rw [e1, e2, hinv t'] at htw
    have hq' : qWalk χ t (k + 1) = qWalk χ (opp cs Set.univ t') (k'' + 1) := hq.trans htw.symm
    have he' : (if k % 2 = 0 then χ.colour t else !χ.colour t) =
        (if k'' % 2 = 0 then χ.colour (opp cs Set.univ t') else !χ.colour (opp cs Set.univ t')) := by
      rw [stepCol_opp cs hirr χ t' k' k'' hk'']
      exact bool_eq_not_of_ne he
    obtain ⟨h3, h4⟩ := walk_same_e cs hirr χ hRED hSC t (opp cs Set.univ t') k k'' hk (by omega) he' hq'
    refine ⟨?_, by omega⟩
    rw [← h3, hinv t']

theorem walk_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (k k' : ℕ) (hk : k ≤ χ.order + 1) (hk' : k' ≤ χ.order + 1) :
    qWalk χ t k = qWalk χ t' k' ↔
      (t' = t ∧ k = k') ∨ (t' = opp cs Set.univ t ∧ k + k' = χ.order + 1) := by
  have hinv := (Glue.opp_univ_involutive cs).1
  constructor
  · intro hq
    rcases walk_cases cs hirr χ hRED hSC t k hk with ⟨h0, hv⟩ | ⟨h0, hv⟩ | ⟨m, hm, hmh, hv⟩ <;>
      rcases walk_cases cs hirr χ hRED hSC t' k' hk' with ⟨h0', hv'⟩ | ⟨h0', hv'⟩ | ⟨m', hm', hmh', hv'⟩
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      exact Or.inl ⟨hq.symm, by omega⟩
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      refine Or.inr ⟨?_, by omega⟩
      rw [hq, hinv t']
    · rw [hv] at hq
      exact absurd hq (neg_simpleRoot_ne_of_nonneg _ _ hv'.2)
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      exact Or.inr ⟨hq.symm, by omega⟩
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      exact Or.inl ⟨(hinv.injective hq).symm, by omega⟩
    · rw [hv] at hq
      exact absurd hq (neg_simpleRoot_ne_of_nonneg _ _ hv'.2)
    · rw [hv'] at hq
      exact absurd hq.symm (neg_simpleRoot_ne_of_nonneg _ _ hv.2)
    · rw [hv'] at hq
      exact absurd hq.symm (neg_simpleRoot_ne_of_nonneg _ _ hv.2)
    · subst hm hm'
      rcases walk_pos_eq cs hirr χ hRED hSC t t' m m' hmh hmh' hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hsum⟩)
    · rfl
    · have htw := PathApi.twPath_b cs hirr χ hRED hSC t (k' + 1) (by omega) (by omega)
      have e1 : χ.order + 3 - (k' + 1) - 1 = k := by omega
      have e2 : k' + 1 - 1 = k' := by omega
      rw [e1, e2] at htw
      exact htw

theorem Rphi_eq_tau [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Rphi χ a = tauC χ true (tauC χ false a) :=
  (TauApi.tau_eq cs χ).2.1 a

theorem Rphi_fwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) (k : ℕ)
    (hk : (if k % 2 = 0 then χ.colour t else !χ.colour t) = false) :
    Rphi χ (qWalk χ t k) = qWalk χ t (k + 1 + 1) := by
  have h2 : (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) = true := by
    rw [stepCol_succ, hk, Bool.not_false]
  rw [Rphi_eq_tau cs χ]
  show tauC χ true (tauC χ false (qWalk χ t k)) =
    tauC χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t)
      (tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k))
  rw [h2, hk]

theorem Rphi_bwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (k : ℕ) (hk : (if (k + 1 + 1) % 2 = 0 then χ.colour t else !χ.colour t) = true) :
    Rphi χ (qWalk χ t (k + 1 + 1)) = qWalk χ t k := by
  have h1 : (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) = false := by
    have h := stepCol_succ (χ.colour t) (k + 1)
    rw [hk] at h
    revert h
    cases (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) <;> decide
  have h0 : (if k % 2 = 0 then χ.colour t else !χ.colour t) = true :=
    (stepCol_add_two (χ.colour t) k).symm.trans hk
  rw [Rphi_eq_tau cs χ]
  have e1 := TauApi.qWalk_back cs χ hSC t (k + 1)
  rw [h1] at e1
  rw [e1]
  have e0 := TauApi.qWalk_back cs χ hSC t k
  rw [h0] at e0
  exact e0

theorem Rphi_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (ht : χ.colour t = false) : Rphi χ (qWalk χ t 1) = -simpleRoot t := by
  have e0 : tauC χ false (qWalk χ t 1) = qWalk χ t 0 := by
    have h := TauApi.qWalk_back cs χ hSC t 0
    have h00 : (0 : ℕ) % 2 = 0 := rfl
    rw [ite_eq_left h00, ht] at h
    exact h
  rw [Rphi_eq_tau cs χ, e0]
  have hne : χ.colour t ≠ true := by rw [ht]; decide
  exact tauC_neg_simpleRoot_of_ne χ true t hne

theorem lockstep_fwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (htt' : χ.colour t' = χ.colour t) (d : ℕ) :
    ∀ k, k + d = χ.order + 1 → (if k % 2 = 0 then χ.colour t else !χ.colour t) = false →
      ∃ n, (Rphi χ)^[n] (qWalk χ t k) = -simpleRoot (opp cs Set.univ t) ∧
        (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot (opp cs Set.univ t') := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hkd hk
    have hk' : (if k % 2 = 0 then χ.colour t' else !χ.colour t') = false := by rw [htt']; exact hk
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · rcases Nat.lt_or_ge d 1 with hd1 | hd1
      · obtain rfl : k = χ.order + 1 := by omega
        exact ⟨0, walk_end cs hirr χ hRED hSC t, walk_end cs hirr χ hRED hSC t'⟩
      · obtain rfl : k = χ.order := by omega
        refine ⟨1, ?_, ?_⟩
        · show Rphi χ (qWalk χ t χ.order) = _
          rw [Rphi_fwd cs χ t _ hk]
          exact walk_end_succ cs hirr χ hRED hSC t
        · show Rphi χ (qWalk χ t' χ.order) = _
          rw [Rphi_fwd cs χ t' _ hk']
          exact walk_end_succ cs hirr χ hRED hSC t'
    · have hk2 : (if (k + 1 + 1) % 2 = 0 then χ.colour t else !χ.colour t) = false :=
        (stepCol_add_two (χ.colour t) k).trans hk
      obtain ⟨n, h1, h2⟩ := ih (d - 2) (by omega) (k + 1 + 1) (by omega) hk2
      refine ⟨n + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, Rphi_fwd cs χ t k hk]
        exact h1
      · rw [Function.iterate_succ_apply, Rphi_fwd cs χ t' k hk']
        exact h2

theorem lockstep_bwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (htt' : χ.colour t' = χ.colour t) (k : ℕ) :
    (if k % 2 = 0 then χ.colour t else !χ.colour t) = true →
      ∃ n, (Rphi χ)^[n] (qWalk χ t k) = -simpleRoot t ∧ (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot t' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hk' : (if k % 2 = 0 then χ.colour t' else !χ.colour t') = true := by rw [htt']; exact hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk1 | hk1
      · obtain rfl : k = 0 := by omega
        exact ⟨0, rfl, rfl⟩
      · obtain rfl : k = 1 := by omega
        have h10 : ¬ (1 : ℕ) % 2 = 0 := by decide
        have ht : χ.colour t = false := by
          rw [ite_eq_right h10] at hk
          revert hk
          cases χ.colour t <;> decide
        have ht' : χ.colour t' = false := by rw [htt']; exact ht
        exact ⟨1, Rphi_one cs χ hSC t ht, Rphi_one cs χ hSC t' ht'⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + 1 := ⟨k - 2, by omega⟩
      have hm : (if m % 2 = 0 then χ.colour t else !χ.colour t) = true :=
        (stepCol_add_two (χ.colour t) m).symm.trans hk
      obtain ⟨n, h1, h2⟩ := ih m (by omega) hm
      refine ⟨n + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, Rphi_bwd cs χ hSC t m hk]
        exact h1
      · rw [Function.iterate_succ_apply, Rphi_bwd cs χ hSC t' m hk']
        exact h2

theorem lockstep [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (htt' : χ.colour t' = χ.colour t) (k : ℕ) (hk : k ≤ χ.order + 1) :
    ∃ n, ((Rphi χ)^[n] (qWalk χ t k) = -simpleRoot t ∧ (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot t') ∨
      ((Rphi χ)^[n] (qWalk χ t k) = -simpleRoot (opp cs Set.univ t) ∧
        (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot (opp cs Set.univ t')) := by
  cases hk0 : (if k % 2 = 0 then χ.colour t else !χ.colour t) with
  | false =>
    obtain ⟨n, h1, h2⟩ :=
      lockstep_fwd cs hirr χ hRED hSC t t' htt' (χ.order + 1 - k) k (by omega) hk0
    exact ⟨n, Or.inr ⟨h1, h2⟩⟩
  | true =>
    obtain ⟨n, h1, h2⟩ := lockstep_bwd cs χ hSC t t' htt' k hk0
    exact ⟨n, Or.inl ⟨h1, h2⟩⟩

theorem qWalk_mem_tauOrbit [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (k : ℕ) :
    ∃ l : List Bool, l.foldr (tauC χ) (-simpleRoot t) = qWalk χ t k := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨(if k % 2 = 0 then χ.colour t else !χ.colour t) :: l, ?_⟩
    show tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (l.foldr (tauC χ) (-simpleRoot t)) =
      tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k)
    rw [hl]

theorem tauC_walk_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (e : Bool) (k : ℕ) (hk : k ≤ χ.order + 1) :
    ∃ k', k' ≤ χ.order + 1 ∧ qWalk χ t k' = tauC χ e (qWalk χ t k) := by
  by_cases he : e = (if k % 2 = 0 then χ.colour t else !χ.colour t)
  · subst he
    rcases Nat.lt_or_ge k (χ.order + 1) with hlt | hge
    · exact ⟨k + 1, by omega, rfl⟩
    · obtain rfl : k = χ.order + 1 := by omega
      refine ⟨χ.order + 1, le_refl _, ?_⟩
      show qWalk χ t (χ.order + 1) = qWalk χ t (χ.order + 1 + 1)
      rw [walk_end_succ cs hirr χ hRED hSC t, walk_end cs hirr χ hRED hSC t]
  · have he' : e = !(if k % 2 = 0 then χ.colour t else !χ.colour t) := bool_eq_not_of_ne he
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      refine ⟨0, Nat.zero_le _, ?_⟩
      have h00 : (0 : ℕ) % 2 = 0 := rfl
      rw [ite_eq_left h00] at he'
      have hne : χ.colour t ≠ e := by
        rw [he']
        cases χ.colour t <;> decide
      exact (tauC_neg_simpleRoot_of_ne χ e t hne).symm
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      refine ⟨m, by omega, ?_⟩
      rw [he', stepCol_succ, Bool.not_not]
      exact (TauApi.qWalk_back cs χ hSC t m).symm

theorem tauOrbit_eq_walk [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) : tauOrbit χ (-simpleRoot t) = {b | ∃ k, k ≤ χ.order + 1 ∧ qWalk χ t k = b} := by
  ext b
  simp only [tauOrbit, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => exact ⟨0, Nat.zero_le _, rfl⟩
    | cons e l ih =>
      obtain ⟨k, hk, hkl⟩ := ih
      rw [List.foldr_cons, ← hkl]
      exact tauC_walk_mem cs hirr χ hRED hSC t e k hk
  · rintro ⟨k, -, rfl⟩
    exact qWalk_mem_tauOrbit χ t k

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  have horb := tauOrbit_eq_walk cs hirr χ hRED hSC t
  constructor
  · intro hne
    constructor
    · intro i hi j hj hij
      have hi' := Set.mem_Icc.mp hi
      have hj' := Set.mem_Icc.mp hj
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', j = k' + 1 := ⟨j - 1, by omega⟩
      have hq : qWalk χ t k = qWalk χ t k' := hij
      rcases (walk_eq_iff cs hirr χ hRED hSC t t k k' (by omega) (by omega)).1 hq with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]
      · exact absurd h.symm hne
    · rw [horb]
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k + 1, ⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel]⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨j - 1, by omega, rfl⟩
  · intro hfix
    have heven : Even χ.order := by
      rcases Nat.even_or_odd χ.order with h | h
      · exact h
      · exact absurd hfix ((PathApi.path_COR cs hirr χ).2.2.1 h t)
    have hpos : 0 < χ.order := (isOfFinOrder_of_finite _).orderOf_pos
    obtain ⟨m, hm⟩ := heven
    have hL : (χ.order + 2) / 2 = m + 1 := by omega
    have hfold : ∀ k, k ≤ χ.order + 1 → qWalk χ t (χ.order + 1 - k) = qWalk χ t k := by
      intro k hk
      have h := PathApi.twPath_b cs hirr χ hRED hSC t (k + 1) (by omega) (by omega)
      have e1 : χ.order + 3 - (k + 1) - 1 = χ.order + 1 - k := by omega
      have e2 : k + 1 - 1 = k := by omega
      rw [e1, e2, hfix] at h
      exact h
    refine ⟨⟨m, hm⟩, ?_, ?_, ?_⟩
    · rw [horb, hL]
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_or_ge k (m + 1) with hkm | hkm
        · exact ⟨k + 1, ⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel]⟩
        · refine ⟨χ.order + 1 - k + 1, ⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_sub_cancel]
          exact hfold k hk
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨j - 1, by omega, rfl⟩
    · rw [hL]
      exact (PathApi.path_P cs hirr χ hRED hSC t).1 (m + 1) (by omega) (by omega)
    · rw [hL]
      have hcol : (if (m + 1) % 2 = 1 then χ.colour t else !χ.colour t) =
          (if m % 2 = 0 then χ.colour t else !χ.colour t) := by
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · have h1 : (m + 1) % 2 = 1 := by omega
          rw [ite_eq_left h1, ite_eq_left h]
        · have h1 : ¬ (m + 1) % 2 = 1 := by omega
          have h2 : ¬ m % 2 = 0 := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
      rw [hcol, Nat.add_sub_cancel]
      have h := hfold m (by omega)
      have e : χ.order + 1 - m = m + 1 := by omega
      rw [e] at h
      exact h

theorem Rphi_orbit [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  intro a ha
  obtain ⟨t, j, hj1, hj2, rfl⟩ := PathApi.walk_cover cs hirr χ hRED hSC a ha
  obtain ⟨n, h | h⟩ := lockstep cs hirr χ hRED hSC t t rfl (j - 1) (by omega)
  · exact ⟨n, t, h.1⟩
  · exact ⟨n, opp cs Set.univ t, h.1⟩

end Exports

end OrbApi

end F20
end

section
namespace F20

attribute [local instance high] Finset.decidableDforallFinset

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tau_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a, Sphi χ a = tauC χ true a) ∧
      (∀ a, Rphi χ a = tauC χ true (tauC χ false a)) ∧
      (∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = tauC χ false a) ∧
      ∀ e, ∀ a ∈ aPos cs, tauC χ e (tauC χ e a) = a := by
  exact TauApi.tau_eq cs χ

theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact TauApi.tau_aPos cs χ hSC

theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  exact PathApi.path_P cs hirr χ hRED hSC t

theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  exact OrbApi.path_O cs hirr χ hRED hSC t

theorem path_E [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    (∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a) ∧
      ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  exact ⟨PathApi.walk_cover cs hirr χ hRED hSC, OrbApi.Rphi_orbit cs hirr χ hRED hSC⟩

end CORE

end F20
end

section
namespace F32

attribute [local instance high] Finset.decidableDforallFinset

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact F20.tau_aPos cs (Glue.toF20 χ) (Glue.hsc20 cs)

theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  simp only [Glue.qWalk_eq]
  exact F20.path_P cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs) t

theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  simp only [Glue.qWalk_eq]
  exact F20.path_O cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs) t

theorem path_E [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a) ∧
      ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  simp only [Glue.qWalk_eq]
  exact F20.path_E cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)

end CORE

end F32
end

section
namespace F49

open _root_.F49

namespace BaseApi

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tauOrbit_eq32 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    tauOrbit χ = F32.tauOrbit (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) := by
  rfl

theorem tau_eq16 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a, Sphi χ a = tauC χ true a) ∧
      (∀ a, Rphi χ a = tauC χ true (tauC χ false a)) ∧
      (∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = tauC χ false a) ∧
      ∀ e, ∀ a ∈ aPos cs, tauC χ e (tauC χ e a) = a := by
  exact F20.tau_eq cs (F20.Glue.ofF16 χ)

theorem tau_aPos16 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact F32.tau_aPos cs ⟨χ.colour, χ.comm⟩

end Exports

end BaseApi

end F49
end

section
namespace F49

open _root_.F49

namespace ParaApi

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem foldr_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (l : List Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : l.foldr (tauC χ) a ∈ aPos cs := by
  induction l with
  | nil => exact ha
  | cons x l ih => exact (BaseApi.tau_aPos16 cs χ).1 x _ ih

theorem foldr_reverse_foldr [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (l : List Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    l.reverse.foldr (tauC χ) (l.foldr (tauC χ) a) = a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, List.foldr_cons]
    rw [(BaseApi.tau_eq16 cs χ).2.2.2 x _ (foldr_mem_aPos cs χ l ha)]
    exact ih

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tauOrbit_eq_of_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∀ b ∈ tauOrbit χ a, tauOrbit χ b = tauOrbit χ a := by
  intro a ha b hb
  obtain ⟨l, rfl⟩ := hb
  ext c
  constructor
  · rintro ⟨l2, rfl⟩
    exact ⟨l2 ++ l, by rw [List.foldr_append]⟩
  · rintro ⟨l3, rfl⟩
    refine ⟨l3 ++ l.reverse, ?_⟩
    rw [List.foldr_append, foldr_reverse_foldr cs χ l ha]

end Exports

end ParaApi

end F49
end

section
namespace F49

open _root_.F49

namespace RotApi

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma negSimple_inj {i j : B} (h : -simpleRoot i = (-simpleRoot j : B →₀ ℝ)) : i = j :=
  Finsupp.single_left_injective one_ne_zero (neg_inj.1 h)

lemma qWalk_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (k : ℕ) :
    F32.qWalk (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t k ∈ tauOrbit χ (-simpleRoot t) := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨(if k % 2 = 0 then χ.colour t else !χ.colour t) :: l, ?_⟩
    rw [List.foldr_cons, hl]
    rfl

lemma not_nonneg_negSimple {j : B} {v : B →₀ ℝ} (hv : ∀ i, 0 ≤ v i) : v ≠ -simpleRoot j := by
  intro h
  have := hv j
  rw [h] at this
  norm_num [simpleRoot] at this

lemma orbit_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t j : B) :
    -simpleRoot j ∈ tauOrbit χ (-simpleRoot t) ↔ (j = t ∨ j = opp cs Set.univ t) := by
  have hO := F32.path_O cs hirr (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t
  have hP := F32.path_P cs hirr (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t
  have hQ : ∀ n, 1 ≤ n → n ≤ χ.order + 2 →
      F32.qWalk (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t (n - 1) = -simpleRoot j → (j = t ∨ j = opp cs Set.univ t) := by
    intro n h1 h2 hq
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have : n = 1 := by omega
      subst this
      left
      have h0 : (-simpleRoot t : B →₀ ℝ) = -simpleRoot j := hq
      exact (negSimple_inj h0).symm
    · rcases Nat.lt_or_ge n (χ.order + 2) with hn2 | hn2
      · exfalso
        have hpos := hP.1 n hn (by change n ≤ χ.order + 1; omega)
        exact not_nonneg_negSimple (fun i => hpos.2 i) hq
      · have : n = χ.order + 2 := by omega
        subst this
        right
        have h4 : (-simpleRoot (opp cs Set.univ t) : B →₀ ℝ) = -simpleRoot j := hP.2.symm.trans hq
        exact (negSimple_inj h4).symm
  rw [BaseApi.tauOrbit_eq32]
  have h0 := qWalk_mem χ t 0
  rw [BaseApi.tauOrbit_eq32] at h0
  constructor
  · intro hmem
    by_cases hι : opp cs Set.univ t = t
    · obtain ⟨_, hO2, _⟩ := hO.2 hι
      obtain ⟨n, hn, hq⟩ := (Set.ext_iff.1 hO2 (-simpleRoot j)).1 hmem
      exact hQ n hn.1 (by have := hn.2; change n ≤ (χ.order + 2) / 2 at this; omega) hq
    · have hO1 := (hO.1 hι).2
      obtain ⟨n, hn, hq⟩ := (Set.ext_iff.1 hO1 (-simpleRoot j)).1 hmem
      exact hQ n hn.1 hn.2 hq
  · rintro (h | h)
    · rw [h]; exact h0
    · by_cases hι : opp cs Set.univ t = t
      · rw [h, hι]; exact h0
      · have hO1 := (hO.1 hι).2
        rw [h]
        exact (Set.ext_iff.1 hO1 (-simpleRoot (opp cs Set.univ t))).2
          ⟨χ.order + 2, ⟨by omega, le_refl _⟩, hP.2⟩

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rot_neg_orbit [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    IsIrreducible M → ∀ a ∈ aPos cs, ∃ i, -simpleRoot i ∈ tauOrbit χ a ∧
      ∀ j, -simpleRoot j ∈ tauOrbit χ a ↔ (j = i ∨ j = opp cs Set.univ i) := by
  intro hirr a ha
  obtain ⟨t, j, hj1, hj2, hq⟩ := (F32.path_E cs hirr (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs)).1 a ha
  have hmem : a ∈ tauOrbit χ (-simpleRoot t) := by
    rw [← hq]
    exact qWalk_mem χ t (j - 1)
  have ht : (-simpleRoot t : B →₀ ℝ) ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨t, rfl⟩)
  have heq : tauOrbit χ a = tauOrbit χ (-simpleRoot t) :=
    ParaApi.tauOrbit_eq_of_mem cs χ _ ht a hmem
  refine ⟨t, ?_, ?_⟩
  · rw [heq]; exact (orbit_iff cs hirr χ t t).2 (Or.inl rfl)
  · intro j'
    rw [heq]
    exact orbit_iff cs hirr χ t j'

theorem rot_neg_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    IsIrreducible M → (∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) →
      ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a := by
  intro hirr hneg a ha
  have hopp : ∀ i, opp cs Set.univ i = i := by
    intro i
    have h1 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
        -simpleRoot (opp cs Set.univ i) := F20.Glue.longest_simpleRoot cs i
    rw [hneg] at h1
    exact (negSimple_inj h1).symm
  obtain ⟨i, hi, hall⟩ := rot_neg_orbit cs χ hirr a ha
  refine ⟨i, hi, ?_⟩
  intro j hj
  rcases (hall j).1 hj with h | h
  · exact h
  · rw [h, hopp]

end Exports

end RotApi

end F49
end

section
namespace F49

open _root_.F49

namespace C1Api

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rphi_eq_c [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : B →₀ ℝ)
    (h1 : ¬ ∃ i, χ.colour i = false ∧ x = simpleRoot i)
    (h2 : ¬ ∃ i, χ.colour i = true ∧ x = -simpleRoot i) :
    Rphi χ x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x := by
  rw [Rphi, ite_eq_right h1, ite_eq_right h2]

theorem rphi_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B)
    (hi : χ.colour i = false) : Rphi χ (simpleRoot i) = -simpleRoot i := by
  have h : ∃ j, χ.colour j = false ∧ simpleRoot i = simpleRoot j := ⟨i, hi, rfl⟩
  rw [Rphi, ite_eq_left h]

theorem iterate_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (k : ℕ) : (Rphi χ)^[k] a ∈ aPos cs :=
  (BaseApi.tau_aPos16 cs χ).2.mapsTo.iterate k ha

theorem iterate_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i)
    (k : ℕ) : (Rphi χ)^[k] a ∈ positiveRoots cs := by
  rcases (F16.mem_aPos cs _).1 (iterate_mem cs χ ha k) with h | ⟨i, hi⟩
  · exact h
  · exact absurd hi (hno k i)

theorem iterate_succ_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i) (k : ℕ) :
    (Rphi χ)^[k + 1] a =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) ((Rphi χ)^[k] a) := by
  rw [Function.iterate_succ_apply']
  apply rphi_eq_c
  · rintro ⟨j, hj, hx⟩
    apply hno (k + 1) j
    rw [Function.iterate_succ_apply', hx, rphi_white χ j hj]
  · rintro ⟨j, -, hx⟩
    exact hno k j hx

theorem sum_fixed (c : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (f : ℕ → B →₀ ℝ) (n : ℕ)
    (hcf : ∀ m, c (f m) = f (m + 1)) (hfn : f n = f 0) :
    c (∑ m ∈ Finset.range n, f m) = ∑ m ∈ Finset.range n, f m := by
  rw [map_sum]
  simp only [hcf]
  have h1 := Finset.sum_range_succ' f n
  have h2 := Finset.sum_range_succ f n
  rw [hfn] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem no_cycle [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i)
    {p q : ℕ} (hpq : p < q) (heq : (Rphi χ)^[p] a = (Rphi χ)^[q] a) : False := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + p := ⟨q - p, by omega⟩
  have hn : 0 < n := by omega
  have hcf : ∀ m, F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      ((Rphi χ)^[m + p] a) = (Rphi χ)^[(m + 1) + p] a := by
    intro m
    rw [show m + 1 + p = (m + p) + 1 by omega]
    exact (iterate_succ_eq cs χ hno (m + p)).symm
  have hfn : (Rphi χ)^[n + p] a = (Rphi χ)^[0 + p] a := by
    rw [zero_add, ← heq]
  have hcs := sum_fixed (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false))
    (fun m => (Rphi χ)^[m + p] a) n hcf hfn
  have hs0 : (∑ m ∈ Finset.range n, (Rphi χ)^[m + p] a) = 0 := F16.Glue.lemma0_fix cs χ _ hcs
  have hb : (Rphi χ)^[0 + p] a ∈ positiveRoots cs := iterate_pos cs χ ha hno (0 + p)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 (F16.Glue.root_ne_zero cs hb.1)
  have hj0 : ((Rphi χ)^[0 + p] a) j ≠ 0 := by simpa using hj
  have hpos : 0 < ((Rphi χ)^[0 + p] a) j := lt_of_le_of_ne (hb.2 j) (Ne.symm hj0)
  have hsj : 0 < (∑ m ∈ Finset.range n, (Rphi χ)^[m + p] a) j := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_pos' (fun m _ => (iterate_pos cs χ ha hno (m + p)).2 j)
      ⟨0, Finset.mem_range.2 hn, hpos⟩
  rw [hs0] at hsj
  simp at hsj

theorem exists_iterate_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i := by
  by_contra hcon
  have hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i := fun k i h => hcon ⟨k, i, h⟩
  obtain ⟨p, q, hpq, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨(Rphi χ)^[k] a, iterate_mem cs χ ha k⟩ : {x // x ∈ aPos cs}))
  have he' : (Rphi χ)^[p] a = (Rphi χ)^[q] a := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hpq with h | h
  · exact no_cycle cs χ ha hno h he'
  · exact no_cycle cs χ ha hno h he'.symm

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem iterate_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i := by
  intro a ha
  exact exists_iterate_neg cs χ ha

end Exports

end C1Api

end F49
end

section
namespace F49

open _root_.F49

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rot_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i) ∧
      (IsIrreducible M → ∀ a ∈ aPos cs, ∃ i, -simpleRoot i ∈ tauOrbit χ a ∧
        ∀ j, -simpleRoot j ∈ tauOrbit χ a ↔ (j = i ∨ j = opp cs Set.univ i)) ∧
      (IsIrreducible M → (∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) →
        ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a) := by
  exact ⟨C1Api.iterate_neg cs χ, RotApi.rot_neg_orbit cs χ, RotApi.rot_neg_unique cs χ⟩

end CORE2

end F49
end

section

namespace HXDSORAux

open F1 _root_.F16 F16 F18 HXRF F16.Glue

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

export _root_.HXFUSS (col)

theorem lam_col (d : Bool) (a : Q.B →₀ ℝ) :
    lam Q (col Q d a) = -(col Q (!d) (lam Q a)) := by
  cases d
  · exact U09b3Aux.lam_cKb Q .SR a
  · exact U09b3Aux.lam_cKb Q .S a

end HXDSORAux
end

section
end

end HXP1SIGNAux.Foundation

namespace HXP1SIGNAux.Swap

open F1 F16 FUSS P1OF

section Bridge

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (filter membership, any decidability instance) -/
theorem mem_filter_any' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

export _root_.P1F1 (swapC)

/-- (the swapped colouring) its class products are those of the other colour. -/
theorem swapC_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (swapC χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapC]
  cases h : χ.colour i <;> cases b <;> simp [h]

open Classical in

theorem RP_eq_Rphi_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : RP χ = Rphi (swapC χ) := by
  funext x
  have h1 : (∃ i, (swapC χ).colour i = false ∧ x = simpleRoot i) ↔ (∃ j, χ.colour j = true ∧ x = simpleRoot j) := by
    simp [swapC]
  have h2 : (∃ i, (swapC χ).colour i = true ∧ x = -simpleRoot i) ↔ (∃ i, χ.colour i = false ∧ x = -simpleRoot i) := by
    simp [swapC]
  unfold RP Rphi
  rw [swapC_prod, swapC_prod]
  by_cases a : ∃ j, χ.colour j = true ∧ x = simpleRoot j
  · rw [if_pos a, if_pos (h1.2 a)]
  · rw [if_neg a, if_neg (fun h => a (h1.1 h))]
    by_cases b : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
    · rw [if_pos b, if_pos (h2.2 b)]
    · rw [if_neg b, if_neg (fun h => b (h2.1 h))]
      rfl

theorem rotP_eq_rotM_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    rotP χ m = rotM (swapC χ) m := by
  funext a
  unfold rotP rotM
  rw [RP_eq_Rphi_swap]

theorem gammaP_eq_gammaM_swap [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    gammaP χ m = gammaM (swapC χ) m := by
  have h : CompatP χ m = CompatM (swapC χ) m := by
    funext a b
    unfold CompatP CompatM
    rw [rotP_eq_rotM_swap]
  ext f
  unfold gammaP gammaM
  rw [mem_filter_any', mem_filter_any', h]

end Bridge

end HXP1SIGNAux.Swap

namespace HXP1SIGNAux

open Foundation
open F1 _root_.F16 F18 _root_.HXRF FUSS P1OF

theorem bool_aux (x : Bool) (P : Prop) [Decidable P] :
    ((!x) = false ↔ P) ↔ x = decide P := by
  cases x <;> by_cases h : P <;> simp [h]

theorem positiveWall : P1SIGN.L72 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ
  classical
  refine ⟨fun _ => Or.inl rfl, ?_⟩
  intro C hC k hk hfree
  rw [one_smul]
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (Swap.swapC χ) hirr
  have hcodL : ∀ a ∈ labelsM cs m, HXFUSS.Cod Q m a (HXFUSS.code Q m a) := fun a ha => (HXFUSS.mem_labels Q m hm).1 ha
  -- step (1): clusters and coded faces
  have hclD : ∀ D, IsCl χ m D → (∀ a ∈ D, a ∈ labelsM cs m) ∧ HXFUSS.Face Q m true (D.image (HXFUSS.code Q m)) ∧
      Set.InjOn (HXFUSS.code Q m) ↑D ∧ (D.image (HXFUSS.code Q m)).card = Fintype.card Q.B := by
    intro D hD
    have h := hD.1
    rw [Swap.gammaP_eq_gammaM_swap] at h
    have h' : D ∈ gammaM Q.chi m := h
    obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 h'
    have hinj : Set.InjOn (HXFUSS.code Q m) ↑D := by
      intro a ha b hb he
      exact HXFUSS.cod_inj Q m (hcodL a (hlab a ha)) (by rw [he]; exact hcodL b (hlab b hb))
    refine ⟨hlab, hface, hinj, ?_⟩
    rw [Finset.card_image_of_injOn hinj]
    exact hD.2
  have hclI : ∀ D : Finset ((B →₀ ℝ) × ℕ), (∀ a ∈ D, a ∈ labelsM cs m) →
      HXFUSS.Face Q m true (D.image (HXFUSS.code Q m)) → D.card = Fintype.card B → IsCl χ m D := by
    intro D hl hF hc
    refine ⟨?_, hc⟩
    rw [Swap.gammaP_eq_gammaM_swap]
    show D ∈ gammaM Q.chi m
    exact (HXFUSS.mem_gamma Q m hm).2 ⟨hl, hF⟩
  -- step (2): positions
  have hord : Q.chi.order = χ.order := by
    show orderOf ((Swap.swapC χ).prod true * (Swap.swapC χ).prod false) = orderOf (χ.prod true * χ.prod false)
    rw [Swap.swapC_prod, Swap.swapC_prod]
    simp only [Bool.not_true, Bool.not_false]
    exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
  have hhh : HXFUSS.hh Q = χ.order := hord
  have halt : ∀ (k : ℕ) (e : Bool), (RSIDE.alt Q e k : W) = altProd (χ.prod (!e)) (χ.prod e) k := by
    intro k
    induction k with
    | zero => intro e; rfl
    | succ k ih =>
      intro e
      have h1 : RSIDE.alt Q e (k + 1) = Q.chi.prod e * RSIDE.alt Q (!e) k := rfl
      have h2 : (altProd (χ.prod (!e)) (χ.prod e) (k + 1) : W) = χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) k := rfl
      have h3 : Q.chi.prod e = χ.prod (!e) := Swap.swapC_prod χ e
      rw [h1, h2, h3, ih, Bool.not_not]
  have halt' : ∀ k : ℕ, (RSIDE.alt Q false k : W) = altProd (χ.prod true) (χ.prod false) k := fun k => halt k false
  have hgrp : ∀ (s : ℕ) (i : B), HXRF.grp Q (RSIDE.uw Q F16.Refl.S (s - 1)) (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) := by
    intro s i
    show CoxeterSystem.geometricRepresentation cs (RSIDE.alt Q false (s - 1)) (simpleRoot i) = _
    rw [halt']
  have hslAux : ∀ (s : ℕ) (i : B) (b : B →₀ ℝ), 1 ≤ s → s ≤ χ.order →
      (RSIDE.InSlice Q F16.Refl.S s i b ↔ (χ.colour i = decide (s % 2 = 1) ∧
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) = b)) := by
    intro s i b h1 h2
    unfold RSIDE.InSlice
    constructor
    · rintro (⟨h0, -⟩ | ⟨-, -, hJ, hb⟩ | ⟨h0, -⟩)
      · omega
      · refine ⟨(bool_aux _ _).1 (hJ : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩
        rw [hb, hgrp]
      · rw [hord] at h0
        omega
    · rintro ⟨hc, hb⟩
      refine Or.inr (Or.inl ⟨h1, by rw [hord]; exact h2, ((bool_aux _ _).2 hc : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩)
      rw [← hb, hgrp]
  have hslice : ∀ b : B →₀ ℝ, b ∈ positiveRoots cs → sliceOf χ b = HXFUSS.slc Q true b := by
    intro b hb
    obtain ⟨h1, h2, i, hi⟩ := HXFUSS.slc_spec Q hb true
    have hU := (SLC.unitProof_SLC.1 Q (HXFUSS.Fr true)).2.2.2.2
    have h2' : HXFUSS.slc Q true b ≤ χ.order := by rw [← hhh]; exact h2
    have hmem : InSlice χ (HXFUSS.slc Q true b) b := ⟨h1, h2', i, (hslAux _ i b h1 h2').1 hi⟩
    have hset : {s | InSlice χ s b} = {HXFUSS.slc Q true b} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs1, hs2, j, hj⟩
        exact (hU b s j _ i ((hslAux s j b hs1 hs2).2 hj) hi).1
      · rintro rfl
        exact hmem
    unfold sliceOf
    rw [hset, csInf_singleton]
  have hposb : ∀ a, HXFUSS.Cod Q m a (HXFUSS.code Q m a) → P1OF.pos χ m a = HXFUSS.pos Q true (HXFUSS.code Q m a) := by
    intro a ha
    rcases ha with ⟨h1, h2, h3, hx⟩ | ⟨i, hi, rfl, hx⟩ | ⟨j, hj, rfl, hx⟩
    · rw [hx]
      have hn : ∀ i, a.1 ≠ -simpleRoot i := fun i hi => HXFUSS.neg_not_pos Q i (by rw [← hi]; exact h1)
      unfold P1OF.pos HXFUSS.pos
      rw [if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi), if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi),
        if_neg (by omega), hslice a.1 h1, hhh]
    · rw [hx]
      have hχ : χ.colour i = false := by
        have h : (!χ.colour i) = true := hi
        revert h
        cases χ.colour i <;> simp
      have e1 : ∃ i', χ.colour i' = false ∧ (-simpleRoot i : B →₀ ℝ) = -simpleRoot i' := ⟨i, hχ, rfl⟩
      unfold P1OF.pos HXFUSS.pos
      dsimp only
      rw [if_pos e1]
      simp
    · rw [hx]
      have hχ : χ.colour j = true := by
        have h : (!χ.colour j) ≠ true := hj
        revert h
        cases χ.colour j <;> simp
      have e1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i' := by
        rintro ⟨i', hi', he⟩
        have hji := HXFUSS.simple_inj Q (neg_injective he)
        rw [hji] at hχ
        simp [hχ] at hi'
      have e2 : ∃ j', χ.colour j' = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot j' := ⟨j, hχ, rfl⟩
      unfold P1OF.pos HXFUSS.pos
      dsimp only
      rw [if_neg e1, if_pos e2, if_neg (by omega), HXFUSS.slc_fst Q hj, hhh, Nat.add_sub_cancel]
      ring
  obtain ⟨hlabD, hfaceD, hinjD, hcardD⟩ := hclD C hC
  have hmin : HXFUSS.Min Q m true (C.image (HXFUSS.code Q m)) (HXFUSS.code Q m k) := by
    intro l hl hlD hlt hF
    obtain ⟨a, hcl⟩ : ∃ a, HXFUSS.Cod Q m a l := ⟨_, HXFUSS.icode_cod Q m hl⟩
    have hcl' : HXFUSS.code Q m a = l := HXFUSS.cod_code Q m hcl
    have haL : a ∈ labelsM cs m := (HXFUSS.mem_labels Q m hm).2 (by rw [hcl']; exact hcl)
    have hkL : k ∈ labelsM cs m := hlabD k hk
    have hpa := hposb a (by rw [hcl']; exact hcl)
    have hpk := hposb k (hcodL k hkL)
    have hpos' : P1OF.pos χ m a < P1OF.pos χ m k := by rw [hpa, hpk, hcl']; exact hlt
    have haD : a ∉ C.erase k := fun h =>
      hlD (by rw [← hcl']; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase h))
    have hmine : IsCl χ m (insert a (C.erase k)) := by
      refine hclI _ ?_ ?_ ?_
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact haL
        · exact hlabD b (Finset.mem_of_mem_erase hb)
      · have heq : (insert a (C.erase k)).image (HXFUSS.code Q m) =
            insert l ((C.image (HXFUSS.code Q m)).erase (HXFUSS.code Q m k)) := by
          rw [Finset.image_insert, hcl']
          congr 1
          ext y
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨b, ⟨hbk, hb⟩, rfl⟩
            exact ⟨fun h => hbk (hinjD hb hk h), b, hb, rfl⟩
          · rintro ⟨hyk, b, hb, rfl⟩
            exact ⟨b, ⟨fun h => hyk (by rw [h]), hb⟩, rfl⟩
        rw [heq]
        convert hF using 2
      · have hpos : 0 < C.card := Finset.card_pos.2 ⟨k, hk⟩
        have hDc := hC.2
        rw [Finset.card_insert_of_notMem haD, Finset.card_erase_of_mem hk]
        omega
    apply no_earlier_exchange hρ hC hk hfree haL hpos'
    convert hmine
  obtain ⟨hlC, hFC, hiC, hcC⟩ := hclD C hC
  have hlam : ∀ (r v : B →₀ ℝ), bf Q r (HXRF.lam Q v) = -bf Q r (TWU.lamV χ v) := by
    intro r v
    rw [HXFUSS.bf_expand Q r (HXRF.lam Q v), HXFUSS.bf_expand Q r (TWU.lamV χ v), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := U09b2Aux.lam_pair Q v i
    have h2 : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i := by
      exact simple_lam_pair cs χ v i
    have h2' : bf Q (simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i / 2 := by
      change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWU.lamV χ v) = _
      linarith
    rw [HXFUSS.bf_comm Q (simpleRoot i), h1, h2']
    have hc : Q.chi.colour i = !χ.colour i := rfl
    rw [hc]
    unfold TWU.epsCol
    cases χ.colour i <;> simp <;> ring
  have hpair : ∀ a, HXFUSS.Cod Q m a (HXFUSS.code Q m a) → ∀ r : B →₀ ℝ,
      bf Q r (HXFUSS.vec Q m true (HXFUSS.code Q m a)) = bf Q r (lamL χ a) := by
    intro a hc r
    have hL (v : B →₀ ℝ) : bf Q r (HXFUSS.L Q true v) = bf Q r (TWU.lamV χ v) := by
      rw [HXFUSS.L, HXFUSS.bf_smul, hlam]
      simp [HXFUSS.sg]
    rcases hc with ⟨hp, h1, h2, he⟩ | ⟨i, hi, ha, he⟩ | ⟨j, hj, ha, he⟩
    · rw [he, HXFUSS.vec, if_pos ⟨h1, h2⟩]
      exact hL _
    · rw [he, ha]
      change bf Q r (if 1 ≤ 0 ∧ 0 ≤ m then HXFUSS.L Q true (simpleRoot i) else -HXFUSS.L Q true (simpleRoot i)) = bf Q r (TWU.lamV χ (-simpleRoot i))
      rw [if_neg (by omega), ← HXFUSS.L_neg, hL]
    · rw [he, ha]
      simp only [HXFUSS.vec, Nat.not_succ_le_self, and_false, if_false, lamL]
      rw [← HXFUSS.L_neg, hL]
  have hperpL (a) (hc : HXFUSS.Cod Q m a (HXFUSS.code Q m a)) (r : B →₀ ℝ) :
      (bf Q r (HXFUSS.vec Q m true (HXFUSS.code Q m a)) = 0 ↔ bf Q r (lamL χ a) = 0) := by
    rw [hpair a hc]
  have hwall : ∀ k ∈ C, wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0) ∧
      F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) ≠ 0 := by
    intro k hk
    obtain ⟨g, hgpos, hgo, _⟩ := HXFUSS.wall Q m hFC (Finset.mem_image_of_mem (HXFUSS.code Q m) hk)
    have hex : ∃ r : B →₀ ℝ, r ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 :=
      ⟨g, hgpos, fun a ha hak => (hperpL a (hcodL a (hlC a ha)) g).1
        (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hk h))⟩
    have hspec : wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0 :=
      Classical.epsilon_spec hex
    refine ⟨hspec.1, hspec.2, fun h0 => ?_⟩
    have hz : wallR cs (lamL χ) C k = 0 := by
      refine HXFUSS.perp_full Q m hFC hcC fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      refine (hperpL a (hcodL a (hlC a ha)) _).2 ?_
      by_cases hak : a = k
      · rw [hak]; exact h0
      · exact hspec.2 a ha hak
    exact F16.Glue.root_ne_zero cs hspec.1.1 hz
  obtain ⟨hr, horth, hn⟩ := hwall k hk
  let r := wallR cs (lamL χ) C k
  have hval := hpair k (hcodL k (hlC k hk)) r
  change 0 < bf Q r (lamL χ k)
  rw [← hval]
  apply HXFUSS.sign Q m hm _ true _ _ r hFC (Finset.mem_image_of_mem _ hk) rfl hmin hr
  · intro y hy hyk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [hpair b (hcodL b (hlC b hb))]
    exact horth b hb fun e => hyk (e ▸ rfl)
  · rw [hval]
    exact hn

end HXP1SIGNAux

theorem P1SIGN.unitProof_P1SIGN : P1SIGN.UNIT_P1SIGN := by
  exact HXP1SIGNAux.positiveWall

