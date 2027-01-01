/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cap11e
public import Library.Steps.Cap11f
public import Library.Steps.Cap11g
public import Library.Steps.Cap12bo
public import Library.Steps.Cap14a
public import Library.Steps.Cap14p
public import Library.Steps.P1blk
public import Library.Steps.Cap11cx
public import Library.Steps.P1l61

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7P28

open F16 FUSS P1OF

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- `deg_C(a)`: the number of completions of `C \ a` before `a` (a completion is a label `a'` with `(C \ a) ∪ {a'}` a cluster; before means a smaller `ρ`). -/
noncomputable def degC (Q : F18.CoxFactor) (m : ℕ) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (C : Finset ((Q.B →₀ ℝ) × ℕ))
    (a : (Q.B →₀ ℝ) × ℕ) : ℕ :=
  ((labelsM Q.cs m).filter fun a' => IsCl Q.chi m (insert a' (C.erase a)) ∧ ρ a' < ρ a).card

open Classical in
/-- `D_{≥j}(C) = {a ∈ C : deg_C(a) ≥ j}`. -/
noncomputable def Dge (Q : F18.CoxFactor) (m : ℕ) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (j : ℕ) :
    Finset ((Q.B →₀ ℝ) × ℕ) :=
  C.filter fun a => j ≤ degC Q m ρ C a

/-- `γ = c_{J'} c_J` (`J` the colour `true`, `J'` the colour `false`). -/
noncomputable def gamJ (Q : F18.CoxFactor) : Q.G := Q.chi.prod false * Q.chi.prod true

/-- `x(a) = c_{J'} λ(a)`. -/
noncomputable def xOf (Q : F18.CoxFactor) (a : (Q.B →₀ ℝ) × ℕ) : Q.B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (lamL Q.chi a)

/-- `u` is `u(f)`: the product of the reflections of the labels of `f`, taken in the order of `ρ`. -/
def IsU (Q : F18.CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (u : Q.G) : Prop :=
  ∃ (l : List ((Q.B →₀ ℝ) × ℕ)) (ts : List Q.G), l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ f) ∧
    l.Pairwise (fun a b => ρ a < ρ b) ∧
    List.Forall₂ (fun a t => P1BLK.IsReflIn Q.cs a.1 t) l ts ∧ u = ts.prod

/-- `u = FK_j(C) = γ u(D_{≥j}(C))⁻¹`. -/
def IsFK (Q : F18.CoxFactor) (m : ℕ) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (j : ℕ) (u : Q.G) : Prop :=
  ∃ v : Q.G, IsU Q ρ (Dge Q m ρ C j) v ∧ u = gamJ Q * v⁻¹

/-- Property (I) for the cluster `C`: if `a` precedes `b` in `C` and `deg_C(a) > deg_C(b)`, then `t_a` and `t_b` commute. -/
def PropI (Q : F18.CoxFactor) (m : ℕ) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (C : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ρ a < ρ b → degC Q m ρ C b < degC Q m ρ C a →
    ∀ ta tb : Q.G, P1BLK.IsReflIn Q.cs a.1 ta → P1BLK.IsReflIn Q.cs b.1 tb → ta * tb = tb * ta

/-- **Proposition 2.8 of the earlier paper on parabolic geometry and homology, Exchange degrees, given (I); clauses (i) to (iii).** -/
def UNIT_P7P28 : Prop :=
  ∀ (Q : F18.CoxFactor) (m : ℕ), 1 ≤ m → ∀ ρ : (Q.B →₀ ℝ) × ℕ → ℕ, IsLabOrd Q.cs Q.chi m ρ →
    ∀ C : Finset ((Q.B →₀ ℝ) × ℕ), IsCl Q.chi m C → PropI Q m ρ C →
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        (∃ u, IsFK Q m ρ C j u) ∧
        ∀ u : Q.G, IsFK Q m ρ C j u →
          -- (i) FK_j(C) is the compression of γ to the span of the labels of degree below j
          (∀ x : Q.B →₀ ℝ,
            x - CoxeterSystem.geometricRepresentation Q.cs u x ∈
                Submodule.span ℝ ((C.filter fun a => degC Q m ρ C a < j).image Prod.fst : Set (Q.B →₀ ℝ)) ∧
            ∀ w ∈ Submodule.span ℝ ((C.filter fun a => degC Q m ρ C a < j).image Prod.fst : Set (Q.B →₀ ℝ)),
              CAP11CX.Eform Q.cs (gamJ Q) (x - CoxeterSystem.geometricRepresentation Q.cs u x) w =
                CoxeterMatrix.geometricForm Q.M x w) ∧
          -- (ii) Fix FK_j(C) = span x(D_{≥j}(C))
          (∀ v : Q.B →₀ ℝ, CoxeterSystem.geometricRepresentation Q.cs u v = v ↔
            v ∈ Submodule.span ℝ ((Dge Q m ρ C j).image (xOf Q) : Set (Q.B →₀ ℝ))) ∧

          (j < m → ∀ u' : Q.G, IsFK Q m ρ C (j + 1) u' → PRINTBR.absOrd Q.cs u u') ∧
          (j = m → PRINTBR.absOrd Q.cs u (gamJ Q))

end P7P28

namespace HXP7P28Aux

open F16 F18 FUSS P1OF P7P28

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

private theorem orderedLabels {A : Type} (f : Finset A) (ρ : A → ℕ)
    (hinj : Set.InjOn ρ (f : Set A)) :
    let l := f.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b))
    (∀ a, a ∈ l ↔ a ∈ f) ∧ l.Nodup ∧ l.Pairwise (fun a b => ρ a < ρ b) := by
  let l := f.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b))
  have hp : l.Perm f.toList := List.mergeSort_perm _ _
  have hm (a : A) : a ∈ l ↔ a ∈ f := hp.mem_iff.trans Finset.mem_toList
  have hn : l.Nodup := hp.nodup_iff.mpr f.nodup_toList
  have ho : l.Pairwise (fun a b => ρ a ≤ ρ b) := by
    simpa [l] using List.pairwise_mergeSort (le := fun a b => decide (ρ a ≤ ρ b))
      (by simpa using (fun a b c => @le_trans ℕ _ (ρ a) (ρ b) (ρ c)))
      (by simpa using (fun a b => le_total (ρ a) (ρ b))) f.toList
  refine ⟨hm, hn, (ho.and hn).imp_of_mem ?_⟩
  intro a b ha hb h
  exact h.1.lt_of_ne fun he => h.2 (hinj ((hm a).mp ha) ((hm b).mp hb) he)

private theorem ordered_eq {A : Type} (ρ : A → ℕ) {l₁ l₂ : List A}
    (hn₁ : l₁.Nodup) (hn₂ : l₂.Nodup) (h₁ : l₁.Pairwise (fun a b => ρ a < ρ b))
    (h₂ : l₂.Pairwise (fun a b => ρ a < ρ b)) (hm : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => (h.not_ge h'.le).elim) h₁ h₂
    ((List.perm_ext_iff_of_nodup hn₁ hn₂).mpr hm)

private theorem partition_prod {A G : Type} [Monoid G] (t : A → G) (p : A → Bool)
    (l : List A) (h : l.Pairwise (fun a b => p a = false → p b = true → Commute (t a) (t b))) :
    (l.map t).prod = ((l.filter p).map t).prod * ((l.filter (fun a => !p a)).map t).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    have hc (hp : p a = false) : Commute (t a) ((l.filter p).map t).prod := by
      apply Commute.list_prod_right
      intro w hw
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
      exact ha b (List.mem_filter.mp hb).1 hp (List.mem_filter.mp hb).2
    cases hp : p a
    · simp [hp, ih hl, ← mul_assoc, (hc hp).eq]
    · simp [hp, ih hl, mul_assoc]

section Geometry

variable (Q : CoxFactor)

local notation "V" => Q.B →₀ ℝ
local notation "L" => (Q.B →₀ ℝ) × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation Q.cs
local notation "G" => CoxeterMatrix.geometricForm Q.M
local notation "γ" => gamJ Q
local notation "E" => CAP11CX.Eform Q.cs γ
local notation "t" => (fun a : L => rootRefl Q.cs (Prod.fst a))

private theorem root_of_label {m : ℕ} {a : L} (ha : a ∈ labelsM Q.cs m) : a.1 ∈ roots Q.cs := by
  classical
  have hp : a.1 ∈ aPos Q.cs := (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
  rcases (F16.mem_aPos Q.cs a.1).mp hp with h | ⟨i, hi⟩
  · exact h.1
  · rw [hi]
    exact (F16.Glue.neg_mem_roots_iff Q.cs _).mpr (F16.Glue.simpleRoot_mem_roots Q.cs i)

private theorem root_norm {r : V} (hr : r ∈ roots Q.cs) : G r r = 1 := by
  obtain ⟨g, i, rfl⟩ := hr
  exact F16.Glue.geometricForm_root_self Q.cs g i

private theorem refl_spec {a : L} (ha : a.1 ∈ roots Q.cs) : P1BLK.IsReflIn Q.cs a.1 (t a) := by
  intro x
  rw [root_norm Q ha, div_one]
  exact F44.Vert.rootRefl_apply Q.cs ha x

private theorem reflection_eq {a : L} {u : Q.G} (hu : P1BLK.IsReflIn Q.cs a.1 u)
    (ha : a.1 ∈ roots Q.cs) : u = t a := by
  apply F16.Glue.geometricRepresentation_injective Q.cs
  exact LinearMap.ext fun x => (hu x).trans (refl_spec Q ha x).symm

private theorem reflection_list_eq {l : List L} {ts : List Q.G}
    (h : List.Forall₂ (fun a u => P1BLK.IsReflIn Q.cs a.1 u) l ts)
    (hr : ∀ a ∈ l, a.1 ∈ roots Q.cs) : ts = l.map t := by
  induction h with
  | nil => rfl
  | @cons a u l ts hu _ ih =>
    rw [List.map_cons, reflection_eq Q hu (hr a List.mem_cons_self),
      ih (fun b hb => hr b (List.mem_cons_of_mem a hb))]

private theorem isU_iff {ρ : L → ℕ} {f : Finset L} {l : List L}
    (hm : ∀ a, a ∈ l ↔ a ∈ f) (hn : l.Nodup) (ho : l.Pairwise (fun a b => ρ a < ρ b))
    (hr : ∀ a ∈ l, a.1 ∈ roots Q.cs) (u : Q.G) : IsU Q ρ f u ↔ u = (l.map t).prod := by
  constructor
  · rintro ⟨l', ts, hn', hm', ho', hr', rfl⟩
    have he := ordered_eq ρ hn' hn ho' ho (fun a => (hm' a).trans (hm a).symm)
    subst l'
    rw [reflection_list_eq Q hr' hr]
  · intro he
    refine ⟨l, l.map t, hn, hm, ho, ?_, he⟩
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun a ha => refl_spec Q (hr a ha)

private theorem gam_isCoxElt : CAP12CW.IsCoxElt Q.cs γ := by
  classical
  let f := fun b : Bool => (Finset.univ : Finset Q.B).filter fun i => Q.chi.colour i = b
  have hp (b : Bool) : Q.chi.prod b = ((f b).toList.map Q.cs.simple).prod := by
    unfold Bicolouring.prod
    have hf : (f b).toList.toFinset = f b := Finset.toList_toFinset _
    refine (Finset.noncommProd_congr hf.symm (fun _ _ => rfl) _).trans ?_
    exact Finset.noncommProd_toFinset _ _ _ (f b).nodup_toList
  refine ⟨(f false).toList ++ (f true).toList, List.nodup_append.mpr ⟨(f false).nodup_toList,
    (f true).nodup_toList, ?_⟩, ?_, ?_⟩
  · intro i hi j hj hij
    subst j
    have hfalse : Q.chi.colour i = false := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    have htrue : Q.chi.colour i = true := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    simp [hfalse] at htrue
  · intro i
    cases hi : Q.chi.colour i <;> simp [f, hi]
  · simp only [gamJ, hp, List.map_append, List.prod_append]

private theorem gam_length
    (hγ : IsUnit ((LinearMap.id : Module.End ℝ V) - σ γ)) :
    PRINTBR.reflLen Q.cs γ = Fintype.card Q.B := by
  have hinj := ((Module.End.isUnit_iff _).mp hγ).1
  have hbot : PRINTBR.fixSp Q.cs γ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hfix := HXPRINTBR.mem_fix.mp hv
    apply (Submodule.mem_bot ℝ).mpr
    apply hinj
    simp only [LinearMap.sub_apply, LinearMap.id_apply, hfix, sub_self, map_zero]
  have hlen := CARTER.unitProof_CARTER.2.1 Q.B Q.G Q.M Q.cs γ
  rw [hbot, finrank_bot, add_zero] at hlen
  exact hlen

private theorem wall_pairing (hγ : IsUnit ((LinearMap.id : Module.End ℝ V) - σ γ))
    (x : V) (a : L) : E x a.1 = G x (xOf Q a) := by
  let A := (LinearMap.id : Module.End ℝ V) - σ γ
  obtain ⟨y, rfl⟩ := ((Module.End.isUnit_iff A).mp hγ).2 x
  let v := TWU.lamV Q.chi a.1
  let S := σ (Q.chi.prod false)
  let T := σ (Q.chi.prod true)
  have ht : T (T v) = v := HXPRINTBR.invol Q.cs Q.chi true v
  have hS : G (S (T y)) (S v) = G (T y) v :=
    F16.Glue.geometricForm_geometricRepresentation Q.cs (Q.chi.prod false) (T y) v
  have hT : G (T y) v = G y (T v) := by
    have h : G (T y) (T (T v)) = G y (T v) :=
      F16.Glue.geometricForm_geometricRepresentation Q.cs (Q.chi.prod true) y (T v)
    rwa [ht] at h
  have hy : A y = y - S (T y) := by
    change y - σ (Q.chi.prod false * Q.chi.prod true) y = _
    rw [F16.Glue.geometricRepresentation_mul_apply]
  have hv : S v - T v = a.1 := HXP1L61Aux.colour_difference Q.cs Q.chi a.1
  change G ((Ring.inverse A * A) y) a.1 = G (A y) (S v)
  rw [Ring.inverse_mul_cancel A hγ, Module.End.one_apply, hy, map_sub, LinearMap.sub_apply,
    hS, hT, ← map_sub, hv]

private theorem word_length_le (l : List L) (hr : ∀ a ∈ l, a.1 ∈ roots Q.cs) :
    PRINTBR.reflLen Q.cs (l.map t).prod ≤ l.length := by
  have hs (u : Q.G) (hu : u ∈ l.map t) : Q.cs.IsReflection u := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨g, i, hi⟩ := hr a ha
    have hex : ∃ v, IsRootReflection Q.cs a.1 v := ⟨_, g, i, hi, rfl⟩
    obtain ⟨g', i', _, he⟩ := Classical.epsilon_spec hex
    exact ⟨g', i', he⟩
  have h := F9.Carter.reflLength_le_length Q.cs (l.map t) hs rfl
  rw [List.length_map] at h
  exact h

private theorem length_mul_le (u v : Q.G) :
    PRINTBR.reflLen Q.cs (u * v) ≤ PRINTBR.reflLen Q.cs u + PRINTBR.reflLen Q.cs v := by
  obtain ⟨l, hl, hrl, hpl⟩ := F9.Carter.exists_list_reflLength Q.cs u
  obtain ⟨k, hk, hrk, hpk⟩ := F9.Carter.exists_list_reflLength Q.cs v
  have hr : ∀ w ∈ l ++ k, Q.cs.IsReflection w := by
    intro w hw
    exact (List.mem_append.mp hw).elim (hrl w) (hrk w)
  have hp : (l ++ k).prod = u * v := by rw [List.prod_append, hpl, hpk]
  have h := F9.Carter.reflLength_le_length Q.cs (l ++ k) hr hp
  rw [List.length_append, hl, hk] at h
  exact h

private theorem linear_eq_on_span {s : Set V} (F H : V →ₗ[ℝ] ℝ)
    (h : ∀ a ∈ s, F a = H a) {w : V} (hw : w ∈ Submodule.span ℝ s) : F w = H w := by
  have hle : Submodule.span ℝ s ≤ LinearMap.ker (F - H) :=
    Submodule.span_le.mpr fun a ha => by simp [LinearMap.mem_ker, h a ha]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hw))

local notation "spanRoots[" l "]" => Submodule.span ℝ (Prod.fst '' Set.ofPred (fun a : L => a ∈ l))

private theorem compression (hsym : ∀ x y : V, E x y + E y x = G x y)
    (l : List L) (hr : ∀ a ∈ l, a.1 ∈ roots Q.cs)
    (ho : l.Pairwise (fun a b => E a.1 b.1 = 0)) (x : V) :
    x - σ (l.map t).prod x ∈ spanRoots[l] ∧
      ∀ w ∈ spanRoots[l], E (x - σ (l.map t).prod x) w = G x w := by
  induction l with
  | nil => simp [CAP11CX.Eform]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp ho
    have ht := ih (fun b hb => hr b (List.mem_cons_of_mem a hb)) hl
    have hnorm := root_norm Q (hr a List.mem_cons_self)
    have hdiag : E a.1 a.1 = 1 / 2 := by linarith only [hsym a.1 a.1, hnorm]
    have hz (w : V) (hw : w ∈ spanRoots[l]) : E a.1 w = 0 :=
      linear_eq_on_span Q (G (CAP11CX.Bres Q.cs γ a.1)) 0 (by
        rintro _ ⟨b, hb, rfl⟩
        exact ha b hb) hw
    let y := σ (l.map t).prod x
    let c := 2 * G a.1 y
    have hd : x - σ ((a :: l).map t).prod x = (x - y) + c • a.1 := by
      rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
        F44.Vert.rootRefl_apply Q.cs (hr a List.mem_cons_self)]
      change x - (y - c • a.1) = _
      abel
    rw [hd]
    have htail : spanRoots[l] ≤ spanRoots[a :: l] := Submodule.span_mono (by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨b, List.mem_cons_of_mem a hb, rfl⟩)
    refine ⟨(spanRoots[a :: l]).add_mem (htail ht.1)
      ((spanRoots[a :: l]).smul_mem c (Submodule.subset_span ⟨a, List.mem_cons_self, rfl⟩)), ?_⟩
    have he (w : V) : E ((x - y) + c • a.1) w = E (x - y) w + c * E a.1 w := by
      simp only [CAP11CX.Eform, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    intro w hw
    apply linear_eq_on_span Q (G (CAP11CX.Bres Q.cs γ ((x - y) + c • a.1))) (G x) ?_ hw
    rintro _ ⟨b, hb, rfl⟩
    change E ((x - y) + c • a.1) b.1 = G x b.1
    rw [he]
    rcases List.mem_cons.mp hb with rfl | hb
    · have h := hsym (x - y) b.1
      rw [hz _ ht.1, add_zero, map_sub, LinearMap.sub_apply] at h
      rw [h, hdiag, F16.Glue.geometricForm_comm y b.1]
      dsimp only [c]
      ring
    · have hb' : b.1 ∈ spanRoots[l] := Submodule.subset_span ⟨b, hb, rfl⟩
      rw [hz _ hb', mul_zero, add_zero, ht.2 _ hb']

set_option maxHeartbeats 1500000 in
private theorem unit (m : ℕ) (hm : 1 ≤ m) (ρ : L → ℕ) (hρ : IsLabOrd Q.cs Q.chi m ρ)
    (C : Finset L) (hC : IsCl Q.chi m C) (hI : PropI Q m ρ C) (j : ℕ) :
    (∃ u, IsFK Q m ρ C j u) ∧
    ∀ u : Q.G, IsFK Q m ρ C j u →
      (∀ x : V,
        x - σ u x ∈ Submodule.span ℝ ((C.filter fun a => degC Q m ρ C a < j).image Prod.fst : Set V) ∧
        ∀ w ∈ Submodule.span ℝ ((C.filter fun a => degC Q m ρ C a < j).image Prod.fst : Set V),
          E (x - σ u x) w = G x w) ∧
      (∀ v : V, σ u v = v ↔ v ∈ Submodule.span ℝ ((Dge Q m ρ C j).image (xOf Q) : Set V)) ∧
      (j < m → ∀ u' : Q.G, IsFK Q m ρ C (j + 1) u' → PRINTBR.absOrd Q.cs u u') ∧
      (j = m → PRINTBR.absOrd Q.cs u γ) := by
  classical
  have hface := hC.1
  unfold gammaP at hface
  rw [HXP1L61Aux.P1MKB.mem_filter_any'] at hface
  have hlabels := Finset.mem_powerset.mp hface.1
  let l := C.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b))
  obtain ⟨hmem, hnodup, hord⟩ := orderedLabels C ρ (hρ.1.mono hlabels)
  change (∀ a, a ∈ l ↔ a ∈ C) at hmem
  change l.Nodup at hnodup
  change l.Pairwise (fun a b => ρ a < ρ b) at hord
  have hr (a : L) (ha : a ∈ l) := root_of_label Q (hlabels ((hmem a).mp ha))
  have hsubface {f : Finset L} (hf : f ⊆ C) : f ∈ gammaP Q.chi m := by
    unfold gammaP
    rw [HXP1L61Aux.P1MKB.mem_filter_any']
    exact ⟨Finset.mem_powerset.mpr (hf.trans hlabels), fun a ha b hb => hface.2 a (hf ha) b (hf hb)⟩
  have hprod := P1L61.unitProof_P1L61 Q.B Q.G Q.M Q.cs Q.irr Q.chi m hm ρ hρ
  have hfull : (l.map t).prod = γ := (hprod C hC.1).2 hC
  have hγwall := CAP11CX.unitProof_CAP11CX Q.B Q.G Q.M Q.cs γ (gam_isCoxElt Q)
  have hpair := HXP1L61Aux.face_pairing Q.cs Q.irr Q.chi m hm ρ hρ hC.1
  have htri (a : L) (ha : a ∈ C) (b : L) (hb : b ∈ C) (hab : ρ a < ρ b) : E a.1 b.1 = 0 :=
    (wall_pairing Q hγwall.1 a.1 b).trans (hpair a ha b hb hab)
  have hlenγ := gam_length Q hγwall.1
  have hlenc : l.length = Fintype.card Q.B := by
    have hp : l.Perm C.toList := List.mergeSort_perm _ _
    simpa using hp.length_eq.trans (by simpa using hC.2 : C.toList.length = Fintype.card Q.B)
  let d := degC Q m ρ C
  let below (k : ℕ) (a : L) : Bool := decide (d a < k)
  let low (k : ℕ) := l.filter (below k)
  let high (k : ℕ) := l.filter (fun a => !below k a)
  let p (k : ℕ) := ((low k).map t).prod
  let s (k : ℕ) := ((high k).map t).prod
  have hlow (k : ℕ) (a : L) : a ∈ low k ↔ a ∈ C.filter (fun b => d b < k) := by
    simp [low, below, hmem]
  have hhigh (k : ℕ) (a : L) : a ∈ high k ↔ a ∈ Dge Q m ρ C k := by
    simp [high, below, hmem, Dge, d]
  have hloSub (k : ℕ) {a : L} (ha : a ∈ low k) : a ∈ l := (List.mem_filter.mp ha).1
  have hhiSub (k : ℕ) {a : L} (ha : a ∈ high k) : a ∈ l := (List.mem_filter.mp ha).1
  have hcomm (k : ℕ) : l.Pairwise (fun a b =>
      below k a = false → below k b = true → Commute (t a) (t b)) := by
    apply hord.imp_of_mem
    intro a b ha hb hab hka hkb
    have hge : k ≤ d a := by simpa [below] using hka
    have hlt : d b < k := by simpa [below] using hkb
    exact hI a ((hmem a).mp ha) b ((hmem b).mp hb) hab (hlt.trans_le hge) (t a) (t b)
      (refl_spec Q (hr a ha)) (refl_spec Q (hr b hb))
  have hsplit (k : ℕ) : γ = p k * s k := hfull.symm.trans (partition_prod t (below k) l (hcomm k))
  have hfk (k : ℕ) (u : Q.G) : IsFK Q m ρ C k u ↔ u = p k := by
    have hu (v : Q.G) := isU_iff Q (hhigh k) (hnodup.filter _) (hord.filter _)
      (fun a ha => hr a (hhiSub k ha)) v
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [(hu v).mp hv, hsplit k]
      simp [s, mul_assoc]
    · rintro rfl
      refine ⟨s k, (hu (s k)).mpr rfl, ?_⟩
      rw [hsplit k, mul_inv_cancel_right]
  have hlengths (k : ℕ) : PRINTBR.reflLen Q.cs (p k) = (low k).length ∧
      PRINTBR.reflLen Q.cs (s k) = (high k).length := by
    have hle := length_mul_le Q (p k) (s k)
    rw [← hsplit k, hlenγ] at hle
    have hpl := word_length_le Q (low k) (fun a ha => hr a (hloSub k ha))
    have hsl := word_length_le Q (high k) (fun a ha => hr a (hhiSub k ha))
    have hsum : l.length = (low k).length + (high k).length := List.length_eq_length_filter_add _
    change PRINTBR.reflLen Q.cs (p k) ≤ (low k).length at hpl
    change PRINTBR.reflLen Q.cs (s k) ≤ (high k).length at hsl
    omega
  refine ⟨⟨p j, (hfk j (p j)).mpr rfl⟩, ?_⟩
  intro u hu
  rw [(hfk j u).mp hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hset : Prod.fst '' {a : L | a ∈ low j} =
        ((C.filter fun a => d a < j).image Prod.fst : Set V) := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, hlow, Finset.mem_coe, Finset.mem_image]
    have ht := (hord.filter (below j)).imp_of_mem fun ha hb hab =>
      htri _ ((hmem _).mp (hloSub j ha)) _ ((hmem _).mp (hloSub j hb)) hab
    intro x
    simpa only [hset] using compression Q (fun x y => (hγwall.2 x y).1) (low j)
      (fun a ha => hr a (hloSub j ha)) ht x
  · let f := Dge Q m ρ C j
    let X := Submodule.span ℝ (f.image (xOf Q) : Set V)
    have hf : f ⊆ C := Finset.filter_subset _ _
    obtain ⟨hsMem, hsNodup, hsOrd⟩ := orderedLabels f ρ (hρ.1.mono (hf.trans hlabels))
    have hsEq : s j = P1L61.uf Q.cs ρ f := congrArg (fun k : List L => (k.map t).prod)
      (ordered_eq ρ (hnodup.filter _) hsNodup (hord.filter _) hsOrd
        (fun a => (hhigh j a).trans (hsMem a).symm))
    have hcomp : p j = γ * (P1L61.uf Q.cs ρ f)⁻¹ := by
      rw [← hsEq, hsplit j, mul_inv_cancel_right]
    have hfix : X ≤ PRINTBR.fixSp Q.cs (p j) := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      apply HXPRINTBR.mem_fix.mpr
      rw [hcomp]
      exact (hprod f (hsubface hf)).1 a ha
    have hi := HXP1L61Aux.independent_of_ordered_pairing Q.cs Q.chi m ρ hρ f (hsubface hf)
      (HXP1L61Aux.face_pairing Q.cs Q.irr Q.chi m hm ρ hρ (hsubface hf))
    have hxRange : Set.range (fun a : f => xOf Q a.val) = (f.image (xOf Q) : Set V) := by
      ext v
      constructor
      · rintro ⟨a, rfl⟩
        exact Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩
      · intro hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨⟨a, ha⟩, rfl⟩
    have hXdim := finrank_span_eq_card hi
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (fun a : f => xOf Q a.val))) = _ at hXdim
    rw [hxRange, Fintype.card_coe] at hXdim
    have hcd : (high j).toFinset = f := by
      ext a
      exact List.mem_toFinset.trans (hhigh j a)
    have hhighLen : (high j).length = f.card := by
      rw [← hcd, List.toFinset_card_of_nodup (hnodup.filter _)]
    have hdim := CARTER.unitProof_CARTER.2.1 Q.B Q.G Q.M Q.cs (p j)
    have hsum : l.length = (low j).length + (high j).length := List.length_eq_length_filter_add _
    have heq : X = PRINTBR.fixSp Q.cs (p j) := Submodule.eq_of_le_of_finrank_le hfix (by
      change _ ≤ Module.finrank ℝ (Submodule.span ℝ (f.image (xOf Q) : Set V))
      rw [hXdim]
      have hpl := (hlengths j).1
      omega)
    intro v
    change σ (p j) v = v ↔ v ∈ X
    rw [heq]
    exact HXPRINTBR.mem_fix.symm
  · intro _ u' hu'
    rw [(hfk (j + 1) u').mp hu']
    let mid := (low (j + 1)).filter (fun a => !below j a)
    have hsel : (low (j + 1)).filter (below j) = low j := by
      simp only [low, List.filter_filter]
      congr 1
      funext a
      by_cases ha : d a < j
      · simp [below, ha, Nat.lt_succ_of_lt ha]
      · simp [below, ha]
    have hp : p (j + 1) = p j * (mid.map t).prod := by
      have hs := partition_prod t (below j) (low (j + 1)) ((hcomm j).filter _)
      rw [hsel] at hs
      exact hs
    have hmidLen := word_length_le Q mid (fun a ha => hr a (hloSub _ (List.mem_filter.mp ha).1))
    have hsum := List.length_eq_length_filter_add (l := low (j + 1)) (below j)
    rw [hsel] at hsum
    change (low (j + 1)).length = (low j).length + mid.length at hsum
    have hle := length_mul_le Q (p j) (mid.map t).prod
    rw [← hp] at hle
    have hcancel : (p j)⁻¹ * p (j + 1) = (mid.map t).prod := by rw [hp, inv_mul_cancel_left]
    unfold PRINTBR.absOrd
    rw [hcancel]
    have hj := (hlengths j).1
    have hj' := (hlengths (j + 1)).1
    omega
  · intro _
    have hcancel : (p j)⁻¹ * γ = s j := by rw [hsplit j, inv_mul_cancel_left]
    unfold PRINTBR.absOrd
    rw [hcancel, (hlengths j).1, (hlengths j).2, hlenγ, ← hlenc]
    exact (List.length_eq_length_filter_add (below j)).symm

end Geometry

end HXP7P28Aux

theorem P7P28.unitProof_P7P28 : P7P28.UNIT_P7P28 := by
  intro Q m hm ρ hρ C hC hI j _ _
  exact HXP7P28Aux.unit Q m hm ρ hρ C hC hI j
