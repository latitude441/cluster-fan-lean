/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P7p28
public import Library.Steps.P1l41
public import Library.Steps.P1l42
public import Library.Steps.P1l22

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open F16 FUSS P1OF
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace PaperVII

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Property (I) of the earlier paper on parabolic geometry and homology, Section 2, in the full generalized cluster complex. -/
def PropertyI : Prop :=
  ∀ (Q : F18.CoxFactor) (m : ℕ), 1 ≤ m →
    ∀ ρ : ((Q.B →₀ ℝ) × ℕ) → ℕ, IsLabOrd Q.cs Q.chi m ρ →
      ∀ C : Finset ((Q.B →₀ ℝ) × ℕ), IsCl Q.chi m C →
        ∀ a ∈ C, ∀ b ∈ C, ρ a < ρ b →
          P7P28.degC Q m ρ C b < P7P28.degC Q m ρ C a →
            ∀ ta tb : Q.G, P1BLK.IsReflIn Q.cs a.1 ta → P1BLK.IsReflIn Q.cs b.1 tb →
              ta * tb = tb * ta

noncomputable section

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
variable {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (χ : Bicolouring cs) {m : ℕ}

local notation "V" => B →₀ ℝ
local notation "Label" => V × ℕ
local notation "G" => CoxeterMatrix.geometricForm M
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "E" => P1L42.E χ
local notation "H" => P1L41.H χ m
local notation "χ'" => P1L41.swapC χ
local notation "p" => pos χ m
local notation "p'" => pos χ' m
local notation "Λ" => labelsM cs m
local notation "g" => wallR cs (lamL χ)

private theorem label_pos_zero (hirr : IsIrreducible M) {a : Label} (ha : a ∈ Λ) :
    p a = 0 ↔ ∃ i : B, χ.colour i = false ∧ a = (-simpleRoot i, 1) := by
  rcases a with ⟨x,k⟩
  obtain ⟨_, _, hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (HXP1L41Aux.label_iff m x k).1 ha
  · have hp : sliceOf χ x > 0 := by
      obtain ⟨n, hn, hl⟩ := HXP1L41Aux.layer_exists χ hirr true hx
      rw [HXP1L41Aux.slice_value χ hirr hn hl]
      omega
    constructor
    · rw [HXP1L41Aux.pos_pos χ m hx.2]
      omega
    · rintro ⟨i, _, hi⟩
      have h : x = -simpleRoot i := congrArg Prod.fst hi
      exact (HXP1L41Aux.not_isNonneg_neg_simpleRoot i (h ▸ hx.2)).elim
  · constructor
    · intro hz
      refine ⟨i, ?_, rfl⟩
      rw [HXP1L41Aux.pos_neg] at hz
      cases hi : χ.colour i <;> simp_all
    · rintro ⟨j, hj, he⟩
      rw [he]
      exact P1F1.pos_negK χ m 1 j hj

private theorem pos_le_last (hirr : IsIrreducible M) {a : Label} (ha : a ∈ Λ) :
    p a ≤ m * χ.order + 1 := by
  rcases a with ⟨x,k⟩
  obtain ⟨_, hk, hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (HXP1L41Aux.label_iff m x k).1 ha
  · obtain ⟨n, hn, hl⟩ := HXP1L41Aux.layer_exists χ hirr true hx
    rw [HXP1L41Aux.pos_pos χ m hx.2, HXP1L41Aux.slice_value χ hirr hn hl]
    calc
      n + 1 + (k - 1) * χ.order ≤ χ.order + (m - 1) * χ.order :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))
      _ ≤ m * χ.order + 1 := by
        have h : (1 + (m - 1)) * χ.order ≤ m * χ.order :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h
        omega
  · rw [HXP1L41Aux.pos_neg]
    split <;> omega

private theorem step_pos (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {a : Label} (ha : a ∈ Λ) (hp : 0 < p a) :
    p' (H a) + 1 = p a := by
  rw [HXP1L41Aux.halfStep_pos_pred χ hirr m hm a ha hp]
  omega

private theorem step_cluster (hm : 1 ≤ m) {C : Finset Label} (hC : IsCl χ m C) :
    IsCl χ' m (C.image H) :=
  (HXP1T51BAux.halfStep_cluster_iff χ hm (HXP1T51BAux.P1MIN3.cl_sub_labels hC)).2 hC

private theorem ordered_pairing (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {C : Finset Label} (hC : IsCl χ m C)
    {a b : Label} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) (hab : p a ≤ p b) :
    E a.1 b.1 = 0 := by
  let Q := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr
  have hχ : P1F1.swapC Q.chi = χ := HXP1L61Aux.P1MKB.swap_twice χ
  obtain ⟨hlabels, hcompat⟩ := (HXP1T51BAux.face_iff χ).1 hC.1
  have hc := hcompat a ha b hb hne
  have hc' : CompatP (P1F1.swapC Q.chi) m a b := by rwa [hχ]
  have hp' : pos (P1F1.swapC Q.chi) m a ≤ pos (P1F1.swapC Q.chi) m b := by rwa [hχ]
  have h := HXP1L61Aux.Coded.earlier_pair Q hm (hlabels ha) (hlabels hb) hne hc' hp'
  change P1L42.E (P1F1.swapC Q.chi) a.1 b.1 = 0 at h
  rwa [hχ] at h

private theorem lam_symmetric (x y : V) :
    G x (TWU.lamV χ y) = G y (TWU.lamV χ x) := by
  have expand (u v : V) : 2 * G u (TWU.lamV χ v) = ∑ i, u i * (v i * TWU.epsCol χ i) := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, add_mul, mul_add, ha, hb, Finset.sum_add_distrib]
    | single i t =>
      have he : Finsupp.single i t = t • simpleRoot i := by simp [simpleRoot]
      conv_lhs => rw [he, LinearMap.BilinForm.smul_left, mul_left_comm, HXP1L42Aux.lam_pair]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
  have h : 2 * G x (TWU.lamV χ y) = 2 * G y (TWU.lamV χ x) := by
    rw [expand, expand]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

private theorem simple_lam_zero (i : B) (a : Label) :
    G (simpleRoot i) (lamL χ a) = 0 ↔ a.1 i = 0 := by
  have h := HXP1L42Aux.lam_pair χ a.1 i
  change 2 * G (simpleRoot i) (lamL χ a) = _ at h
  cases hi : χ.colour i <;> simp [TWU.epsCol, hi] at h <;>
    constructor <;> intro hz <;> linarith

private theorem form_white (i : B) (hi : χ.colour i = false) (v : V) :
    E (simpleRoot i) v = v i / 2 := by
  have h := HXP1L42Aux.lam_pair χ v i
  simp [TWU.epsCol, hi] at h
  have his := HXP1L41Aux.prod_simpleRoot_self cs χ (e := false) (t := i) hi
  have hs := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false)
    (simpleRoot i) (TWU.lamV χ v)
  rw [his] at hs
  change G (-simpleRoot i) (σ (χ.prod false) (TWU.lamV χ v)) = _ at hs
  simp only [map_neg, LinearMap.neg_apply] at hs
  change G (simpleRoot i) (σ (χ.prod false) (TWU.lamV χ v)) = v i / 2
  linarith

private theorem wall_data (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {C : Finset Label} (hC : IsCl χ m C) {a : Label} (ha : a ∈ C) :
    g C a ∈ positiveRoots cs ∧ (∀ b ∈ C, b ≠ a → G (g C a) (lamL χ b) = 0) ∧
      G (g C a) (lamL χ a) ≠ 0 :=
  P1MIN2.l44_proved B W M cs hirr χ m hm C hC a ha

private theorem wall_unique (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {C : Finset Label} (hC : IsCl χ m C) {a : Label} (ha : a ∈ C)
    {r : V} (hr : r ∈ positiveRoots cs) (ho : ∀ b ∈ C, b ≠ a → G r (lamL χ b) = 0) :
    r = g C a :=
  (P1L44S.unitProof_P1L44S B W M cs hirr χ m hm).2.1 C hC a ha r hr ho

private theorem wall_symm (x y : V) : E x y + E y x = G x y := by
  let S := σ (χ.prod false)
  let T := σ (χ.prod true)
  let D := S - T
  let lam := TWU.lamV χ
  have hd (v : V) : D (lam v) = v := HXP1L61Aux.colour_difference cs χ v
  have hdi : Function.Injective D := LinearMap.injective_iff_surjective.mpr
    (fun v => ⟨lam v, hd v⟩)
  have hs (v : V) : S (S v) = v := HXPRINTBR.invol cs χ false v
  have ht (v : V) : T (T v) = v := HXPRINTBR.invol cs χ true v
  have hl : lam (S y) = -(T (lam y)) := by
    apply hdi
    rw [hd]
    have h := congrArg (fun v => S v) (hd y)
    change S (S (lam y) - T (lam y)) = S y at h
    rw [map_sub, hs] at h
    change S y = S (-T (lam y)) - T (-T (lam y))
    rw [map_neg, map_neg, ht, neg_sub_neg, h]
  have he : G y (S (lam x)) = -(G x (T (lam y))) := by
    have h := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) y (S (lam x))
    change G (S y) (S (S (lam x))) = _ at h
    rw [hs, lam_symmetric χ] at h
    change G x (lam (S y)) = _ at h
    rw [hl, map_neg] at h
    exact h.symm
  change G x (S (lam y)) + G y (S (lam x)) = _
  rw [he, ← sub_eq_add_neg, ← map_sub]
  exact congrArg (G x) (hd y)

private theorem label_root {a : Label} (ha : a ∈ Λ) : a.1 ∈ roots cs := by
  rcases ((HXP1L41Aux.label_iff m a.1 a.2).1 ha).2.2 with hr | ⟨⟨i, hi⟩, _⟩
  · exact hr.1
  · rw [hi, F16.Glue.neg_mem_roots_iff]
    exact F16.Glue.simpleRoot_mem_roots cs i

private theorem form_diag (x : V) (hx : x ∈ roots cs) : E x x ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hx
  have h := wall_symm χ (σ w (simpleRoot i)) (σ w (simpleRoot i))
  rw [F16.Glue.geometricForm_root_self cs] at h
  linarith

private theorem step_label (hirr : IsIrreducible M) (hm : 1 ≤ m) {a : Label} (ha : a ∈ Λ) :
    H a ∈ Λ :=
  (P1L41.unitProof_P1L41 B W M cs hirr χ m hm).1 a ha

private theorem step_inj (hm : 1 ≤ m) : Set.InjOn H (↑Λ : Set Label) :=
  HXP1T51BAux.halfStep_injOn χ hm

private theorem step_erase (hm : 1 ≤ m) {C : Finset Label} (hC : C ⊆ Λ) {a : Label} (ha : a ∈ Λ) :
    (C.erase a).image H = (C.image H).erase (H a) := by
  ext b
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨c, ⟨hne, hc⟩, rfl⟩
    exact ⟨fun he => hne (step_inj χ hm (hC hc) ha he), c, hc, rfl⟩
  · rintro ⟨hne, c, hc, rfl⟩
    exact ⟨c, ⟨fun he => hne (congrArg H he), hc⟩, rfl⟩

private theorem step_completion (hm : 1 ≤ m) {C : Finset Label} (hC : C ⊆ Λ)
    {a c : Label} (ha : a ∈ Λ) (hc : c ∈ Λ) :
    IsCl χ' m (insert (H c) ((C.image H).erase (H a))) ↔
      IsCl χ m (insert c (C.erase a)) := by
  rw [← step_erase χ hm hC ha, ← Finset.image_insert]
  exact HXP1T51BAux.halfStep_cluster_iff χ hm
    (Finset.insert_subset_iff.mpr ⟨hc, (Finset.erase_subset a C).trans hC⟩)

private theorem negative_label (hm : 1 ≤ m) (i : B) :
    ((-simpleRoot i, 1) : Label) ∈ Λ :=
  (HXP1L41Aux.label_iff m _ _).2 ⟨le_rfl, hm, Or.inr ⟨⟨i, rfl⟩, rfl⟩⟩

private theorem zero_completion (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {C : Finset Label} (hC : IsCl χ m C) {a : Label} (ha : a ∈ C)
    (i : B) (hi : χ.colour i = false) :
    IsCl χ m (insert (-simpleRoot i, 1) (C.erase a)) ↔ g C a = simpleRoot i := by
  let n : Label := (-simpleRoot i, 1)
  let R := C.erase a
  change IsCl χ m (insert n R) ↔ _
  have hcard : R.card = C.card - 1 := Finset.card_erase_of_mem ha
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨a,ha⟩
  have neg_coeff (b : Label) : G (simpleRoot i) (lamL χ b) = 0 ↔ b.1 i = 0 :=
    simple_lam_zero χ i b
  constructor
  · intro hD
    have hout : n ∉ R := by
      intro h
      have hd := hD.2
      rw [Finset.insert_eq_of_mem h, hcard, ← hC.2] at hd
      omega
    symm
    apply wall_unique χ hirr hm hC ha (HXP1L41Aux.simpleRoot_mem_positiveRoots cs i)
    intro b hb hba
    have hbR : b ∈ R := Finset.mem_erase.mpr ⟨hba,hb⟩
    have hn : p n = 0 := P1F1.pos_negK χ m 1 i hi
    have h := ordered_pairing χ hirr hm hD (Finset.mem_insert_self n R)
      (Finset.mem_insert_of_mem hbR) (fun he => hout (he ▸ hbR)) (by rw [hn]; omega)
    have h' : E (simpleRoot i) b.1 = 0 := by
      simpa only [n, P1L42.E, map_neg, LinearMap.neg_apply, neg_eq_zero] using h
    rw [form_white χ i hi] at h'
    exact (neg_coeff b).2 (by linarith)
  · intro he
    have hsupp (b : Label) (hb : b ∈ R) : b.1 i = 0 := by
      obtain ⟨hne,hbC⟩ := Finset.mem_erase.mp hb
      apply (neg_coeff b).1
      rw [← he]
      exact (wall_data χ hirr hm hC ha).2.1 b hbC hne
    have hout : n ∉ R := by
      intro hn
      simpa [n, F16.Glue.simpleRoot_apply_self] using hsupp n hn
    obtain ⟨hlabels, hcompat⟩ := (HXP1T51BAux.face_iff χ).1 hC.1
    have hsub : R ⊆ C := Finset.erase_subset _ _
    have hface : R ∈ gammaP χ m := (HXP1T51BAux.face_iff χ).2
      ⟨hsub.trans hlabels, fun a ha b hb => hcompat a (hsub ha) b (hsub hb)⟩
    refine ⟨HXP1L22Aux.insert_neg_of_supported_face cs hirr χ m hm i R hout hsupp hface, ?_⟩
    rw [Finset.card_insert_of_notMem hout, hcard, ← hC.2]
    omega

private theorem zero_wall (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label}
    (hC : IsCl χ m C) {a : Label} (ha : a ∈ C) (hz : p a = 0) :
    ∃ i : B, χ.colour i = false ∧ a = (-simpleRoot i, 1) ∧ g C a = simpleRoot i := by
  obtain ⟨i, hi, rfl⟩ := (label_pos_zero χ hirr
    (HXP1T51BAux.P1MIN3.cl_sub_labels hC ha)).1 hz
  exact ⟨i, hi, rfl, (zero_completion χ hirr hm hC ha i hi).1 (by rwa [Finset.insert_erase ha])⟩

private theorem no_tied_completion_aux (hirr : IsIrreducible M) (hm : 1 ≤ m) (n : ℕ) :
    ∀ (χ : Bicolouring cs) {C : Finset Label}, IsCl χ m C → ∀ {a c : Label},
      a ∈ C → c ∈ Λ → IsCl χ m (insert c (C.erase a)) →
        pos χ m a < n → pos χ m c = pos χ m a → c = a := by
  induction n with
  | zero => intro χ C hC a c ha hc hD hn he; omega
  | succ n ih =>
    intro χ C hC a c ha hc hD hn he
    have hsub := HXP1T51BAux.P1MIN3.cl_sub_labels hC
    by_cases hz : pos χ m a = 0
    · obtain ⟨i, hi, rfl, hgi⟩ := zero_wall χ hirr hm hC ha hz
      obtain ⟨j, hj, rfl⟩ := (label_pos_zero χ hirr hc).1 (he.trans hz)
      have hgj := (zero_completion χ hirr hm hC ha j hj).1 hD
      have hij : simpleRoot j = simpleRoot i := hgj.symm.trans hgi
      have : j = i := HXP1T51BAux.Half.simple_inj hij
      subst j
      rfl
    · let H₀ := P1L41.H χ m
      let χ₁ := P1L41.swapC χ
      have hap := Nat.pos_of_ne_zero hz
      have hcp : 0 < pos χ m c := he.symm ▸ hap
      have hpa : pos χ₁ m (H₀ a) + 1 = pos χ m a :=
        step_pos χ hirr hm (hsub ha) hap
      have hpc : pos χ₁ m (H₀ c) + 1 = pos χ m c :=
        step_pos χ hirr hm hc hcp
      have hlt : pos χ₁ m (H₀ a) < n := by
        apply Nat.lt_of_succ_lt_succ
        change pos χ₁ m (H₀ a) + 1 < n + 1
        rwa [hpa]
      have he' : pos χ₁ m (H₀ c) = pos χ₁ m (H₀ a) :=
        Nat.add_right_cancel (hpc.trans (he.trans hpa.symm))
      have himage : H₀ c = H₀ a := ih χ₁ (step_cluster χ hm hC)
        (Finset.mem_image_of_mem H₀ ha) (step_label χ hirr hm hc)
        ((step_completion χ hm hsub (hsub ha) hc).2 hD) hlt he'
      exact step_inj χ hm hc (hsub ha) himage

private theorem no_tied_completion (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {C : Finset Label} (hC : IsCl χ m C) {a c : Label} (ha : a ∈ C)
    (hc : c ∈ Λ) (hD : IsCl χ m (insert c (C.erase a))) (he : p c = p a) :
    c = a :=
  no_tied_completion_aux hirr hm (p a + 1) χ hC ha hc hD (Nat.lt_succ_self _) he

private def hit (χ : Bicolouring cs) (C : Finset Label) (a : Label) : Prop :=
  ∃ i : B, χ.colour i = false ∧ wallR cs (lamL χ) C a = simpleRoot i

private def earlier (χ : Bicolouring cs) (m : ℕ) (C : Finset Label) (a : Label) : Finset Label :=
  (labelsM cs m).filter fun b => IsCl χ m (insert b (C.erase a)) ∧ pos χ m b < pos χ m a

private def degree (χ : Bicolouring cs) (m : ℕ) (C : Finset Label) (a : Label) : ℕ :=
  (earlier χ m C a).card

private theorem degree_at_zero {C : Finset Label} {a : Label} (hz : p a = 0) :
    degree χ m C a = 0 := by
  simp [degree, earlier, hz]

private theorem zero_hits_count (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {C : Finset Label} (hC : IsCl χ m C) {a : Label} (ha : a ∈ C) (hap : 0 < p a) :
    ((earlier χ m C a).filter (fun b => p b = 0)).card = if hit χ C a then 1 else 0 := by
  by_cases hh : hit χ C a
  · obtain ⟨i, hi, hgi⟩ := hh
    rw [ite_eq_left ⟨i, hi, hgi⟩]
    have hset : (earlier χ m C a).filter (fun b => p b = 0) = {(-simpleRoot i, 1)} := by
      ext b
      simp only [earlier, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hb, hD, _⟩, hz⟩
        obtain ⟨j, hj, rfl⟩ := (label_pos_zero χ hirr hb).1 hz
        have hgj := (zero_completion χ hirr hm hC ha j hj).1 hD
        have hji : j = i := HXP1T51BAux.Half.simple_inj (hgj.symm.trans hgi)
        rw [hji]
      · rintro rfl
        have hpz : p (-simpleRoot i, 1) = 0 := P1F1.pos_negK χ m 1 i hi
        exact ⟨⟨negative_label (cs := cs) hm i, (zero_completion χ hirr hm hC ha i hi).2 hgi,
          by simpa only [hpz] using hap⟩, hpz⟩
    rw [hset, Finset.card_singleton]
  · rw [ite_eq_right hh, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨⟨hb, hD, _⟩, hz⟩ := (show (b ∈ Λ ∧
      IsCl χ m (insert b (C.erase a)) ∧ p b < p a) ∧ p b = 0 by
        simpa only [earlier, Finset.mem_filter] using hb)
    obtain ⟨i, hi, rfl⟩ := (label_pos_zero χ hirr hb).1 hz
    exact hh ⟨i, hi, (zero_completion χ hirr hm hC ha i hi).1 hD⟩

private theorem step_earlier (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {a b : Label} (ha : a ∈ Λ) (hb : b ∈ Λ) (hap : 0 < p a) :
    p' (H b) < p' (H a) ↔ p b ≠ 0 ∧ p b < p a := by
  have hs := step_pos χ hirr hm ha hap
  by_cases hbz : p b = 0
  · have hw := HXP1L41Aux.halfStep_pos_zero χ hirr m b hb hbz
    have hx := pos_le_last χ hirr ha
    rw [hw]
    simp [hbz]
    omega
  · have hw := step_pos χ hirr hm hb (Nat.pos_of_ne_zero hbz)
    omega

private theorem degree_step (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label}
    (hC : IsCl χ m C) {a : Label} (ha : a ∈ C) (hap : 0 < p a) :
    degree χ m C a =
      degree χ' m (C.image H) (H a) + (if hit χ C a then 1 else 0) := by
  let L := earlier χ m C a
  have hsub := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hL : L ⊆ Λ := Finset.filter_subset _ _
  have himage : (L.filter (fun b => ¬ p b = 0)).image H =
      earlier χ' m (C.image H) (H a) := by
    ext z
    simp only [L, earlier, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨b, ⟨⟨hb, hD, hba⟩, hbz⟩, rfl⟩
      exact ⟨step_label χ hirr hm hb, (step_completion χ hm hsub (hsub ha) hb).2 hD,
        (step_earlier χ hirr hm (hsub ha) hb hap).2 ⟨hbz, hba⟩⟩
    · rintro ⟨hz, hD, hza⟩
      obtain ⟨b, hb, he⟩ := HXP1T51BAux.Half.halfStep_onto χ m hm hz
      change H b = z at he
      subst z
      obtain ⟨hbz, hba⟩ := (step_earlier χ hirr hm (hsub ha) hb hap).1 hza
      exact ⟨b, ⟨⟨hb, (step_completion χ hm hsub (hsub ha) hb).1 hD, hba⟩, hbz⟩, rfl⟩
  have hcard : (L.filter (fun b => ¬ p b = 0)).card =
      degree χ' m (C.image H) (H a) := by
    rw [degree, ← himage]
    exact (Finset.card_image_of_injOn ((step_inj χ hm).mono
      ((Finset.filter_subset _ L).trans hL))).symm
  have h := Finset.card_filter_add_card_filter_not (s := L) (fun b => p b = 0)
  rw [zero_hits_count χ hirr hm hC ha hap, hcard] at h
  change L.card = _
  omega

private theorem ordered_degree (Q : F18.CoxFactor) {m : ℕ} (hm : 1 ≤ m)
    {ρ : ((Q.B →₀ ℝ) × ℕ) → ℕ} (hρ : IsLabOrd Q.cs Q.chi m ρ)
    {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : IsCl Q.chi m C) {a} (ha : a ∈ C) :
    P7P28.degC Q m ρ C a = degree Q.chi m C a := by
  unfold P7P28.degC degree earlier
  congr 1
  ext b
  simp only [Finset.mem_filter]
  have haL := HXP1T51BAux.P1MIN3.cl_sub_labels hC ha
  constructor
  · rintro ⟨hb, hD, hr⟩
    have hle := P1F1.labOrd_pos_le hρ hb haL hr
    have hne : pos Q.chi m b ≠ pos Q.chi m a := fun he =>
      hr.ne (congrArg ρ (no_tied_completion Q.chi Q.irr hm hC ha hb hD he))
    exact ⟨hb, hD, lt_of_le_of_ne hle hne⟩
  · rintro ⟨hb, hD, hr⟩
    exact ⟨hb, hD, hρ.2 b hb a haL hr⟩

private theorem orthogonal_to_cluster (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {C : Finset Label} (hC : IsCl χ m C) (hn : C.Nonempty) {v : V}
    (hv : ∀ b ∈ C, G v (lamL χ b) = 0) : v = 0 := by
  let _ : Nonempty C := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  have hli := (P1L44S.unitProof_P1L44S B W M cs hirr χ m hm).1 C hC.1
  have hspan : Submodule.span ℝ (Set.range (fun a : C => lamL χ (a : Label))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_coe, hC.2, Module.finrank_finsupp_self])
  have hker : Submodule.span ℝ (Set.range (fun a : C => lamL χ (a : Label))) ≤ (G v).ker :=
    Submodule.span_le.mpr (by
      rintro _ ⟨a, rfl⟩
      exact LinearMap.mem_ker.mpr (hv a a.property))
  rw [hspan] at hker
  by_contra hne
  exact (F16.Glue.geometricForm_pos cs v hne).ne' (LinearMap.mem_ker.mp (hker Submodule.mem_top))

private theorem dual_expansion (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label}
    (hC : IsCl χ m C) (hn : C.Nonempty) (v : V) :
    v = ∑ k ∈ C, (G v (lamL χ k) / G (g C k) (lamL χ k)) • g C k := by
  apply sub_eq_zero.mp
  apply orthogonal_to_cluster χ hirr hm hC hn
  intro b hb
  have hof := fun k hk => wall_data χ hirr hm hC (a := k) hk
  simp only [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem b hb]
  · have hne := (hof b hb).2.2
    rw [div_mul_cancel₀ _ hne, sub_self]
  · intro j hj hne
    rw [(hof j hj).2.1 b hb hne.symm, mul_zero]

/-- The entrywise product identity between the Wall forms of the cluster and its dual. -/
private theorem dual_product (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label}
    (hC : IsCl χ m C) {a : Label} (ha : a ∈ C) (b : Label) :
    (∑ k ∈ C, (E a.1 k.1 / G (g C k) (lamL χ k)) * E (g C k) (g C b)) =
      G (g C b) (lamL χ a) := by
  let S := σ (χ.prod false)
  have hS (u v : V) : G (S u) v = G u (S v) := by
    have h := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) u (S v)
    change G (S u) (S (S v)) = _ at h
    rwa [show S (S v) = v from HXPRINTBR.invol cs χ false v] at h
  have hex := dual_expansion χ hirr hm hC ⟨a,ha⟩ (S a.1)
  have he := congrArg (fun x => E x (g C b)) hex.symm
  have hcoeff (k : Label) : G (S a.1) (lamL χ k) = E a.1 k.1 := hS _ _
  simp only [hcoeff] at he
  change G (∑ k ∈ C, (E a.1 k.1 / G (g C k) (lamL χ k)) • g C k)
      (S (TWU.lamV χ (g C b))) = G (S a.1) (S (TWU.lamV χ (g C b))) at he
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at he
  rw [F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false), lam_symmetric χ] at he
  exact he

private theorem dual_triangular (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {C : Finset Label} (hC : IsCl χ m C) {a b : Label} (ha : a ∈ C) (hb : b ∈ C)
    (hne : a ≠ b) (hab : p a ≤ p b) : E (g C a) (g C b) = 0 := by
  suffices aux : ∀ n (a : Label), a ∈ C → a ≠ b → p a ≤ p b → p a < n →
      E (g C a) (g C b) = 0 from aux _ a ha hne hab (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro a ha hne hab hpa; omega
  | succ n ih =>
    intro a ha hne hab hpa
    have hz (k : Label) (hk : k ∈ C) (hka : k ≠ a) :
        (E a.1 k.1 / G (g C k) (lamL χ k)) * E (g C k) (g C b) = 0 := by
      by_cases h : p a ≤ p k
      · rw [ordered_pairing χ hirr hm hC ha hk hka.symm h, zero_div, zero_mul]
      · rw [ih k hk (fun hkb => h (hkb ▸ hab)) (by omega) (by omega), mul_zero]
    have h := dual_product χ hirr hm hC ha b
    rw [Finset.sum_eq_single_of_mem a ha hz, (wall_data χ hirr hm hC hb).2.1 a ha hne] at h
    have hdiag := form_diag χ a.1 (label_root (HXP1T51BAux.P1MIN3.cl_sub_labels hC ha))
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero hdiag (wall_data χ hirr hm hC ha).2.2)

private theorem wall_step (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label}
    (hC : IsCl χ m C) {a : Label} (ha : a ∈ C) (hap : 0 < p a) :
    wallR cs (lamL χ') (C.image H) (H a) =
      let r := σ (P1L41C.xiF χ C) (g C a)
      if hit χ C a then -r else r := by
  let ξ := P1L41C.xiF χ C
  let r := σ ξ (g C a)
  let S : Finset B := Finset.univ.filter
    (fun i => χ.colour i = false ∧ ∀ b ∈ C, b.1 ≠ -simpleRoot i)
  have hcolour (i : B) (hi : i ∈ S) : χ.colour i = false := (Finset.mem_filter.mp hi).2.1
  have hcomm : (↑S : Set B).Pairwise (Function.onFun Commute cs.simple) :=
    fun i hi j hj _ => χ.comm i j ((hcolour i hi).trans (hcolour j hj).symm)
  have hξ : ξ = S.noncommProd cs.simple hcomm := by
    unfold ξ P1L41C.xiF
    refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
    ext i
    simp [S]
  have hr := wall_data χ hirr hm hC ha
  have hroot : r ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs ξ hr.1.1
  have hc' := step_cluster χ hm hC
  have ha' : H a ∈ C.image H := Finset.mem_image_of_mem H ha
  have horth (b : Label) (hb : b ∈ C.image H) (hne : b ≠ H a) :
      G r (lamL χ' b) = 0 := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    have ho := hr.2.1 c hc (fun he => hne (congrArg H he))
    have h := F16.Glue.geometricForm_geometricRepresentation cs ξ (g C a) (lamL χ c)
    change G r (σ ξ (lamL χ c)) = _ at h
    rcases HXP1L41CAux.halfStep χ hirr hm hC.1 hc with hl | hl
    · change lamL χ' (H c) = σ ξ (lamL χ c) at hl
      rw [hl, h, ho]
    · change lamL χ' (H c) = -(σ ξ (lamL χ c)) at hl
      rw [hl, map_neg, h, ho, neg_zero]
  dsimp only
  by_cases hh : hit χ C a
  · rw [ite_eq_left hh]
    obtain ⟨i, hi, hgi⟩ := hh
    have hiS : i ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, ?_⟩
      intro b hb he
      have hbp : p b = 0 := by
        have hpair : b = (-simpleRoot i, b.2) := Prod.ext he rfl
        rw [hpair]
        exact P1F1.pos_negK χ m b.2 i hi
      have hba : b ≠ a := by
        intro e
        rw [e] at hbp
        omega
      have hz := hr.2.1 b hb hba
      rw [hgi] at hz
      have hh := (simple_lam_zero χ i b).mp hz
      simp [he, F16.Glue.simpleRoot_apply_self] at hh
    have hs : r = -simpleRoot i := by
      change σ ξ (g C a) = _
      rw [hξ, hgi, HXP1L41Aux.noncommProd_apply cs χ false _ S hcolour hcomm,
        Finset.sum_eq_single_of_mem i hiS]
      · rw [F16.Glue.geometricForm_simpleRoot_self]
        module
      · intro j hj hji
        rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji ((hcolour j hj).trans hi.symm)]
        simp
    have hp' : -r ∈ positiveRoots cs := by
      rw [hs, neg_neg]
      exact HXP1L41Aux.simpleRoot_mem_positiveRoots cs i
    symm
    apply wall_unique χ' hirr hm hc' ha' hp'
    intro b hb hne
    simp only [map_neg, LinearMap.neg_apply, horth b hb hne, neg_zero]
  · rw [ite_eq_right hh]
    have hp' : r ∈ positiveRoots cs := by
      refine ⟨hroot, ?_⟩
      by_contra hneg
      let Q := F18.CoxFactor.mk B M W cs χ hirr
      have hneg' : ¬ ∀ i : B, 0 ≤ σ (S.noncommProd cs.simple hcomm) (g C a) i := by
        rw [← hξ]
        exact hneg
      obtain ⟨i, hi, hg⟩ := HXP1L61Aux.Coded.product_cross Q false S hcolour hcomm
        (g C a) hr.1 hneg'
      exact hh ⟨i, hcolour i hi, hg⟩
    exact (wall_unique χ' hirr hm hc' ha' hp' horth).symm

private theorem wall_pair_step (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label}
    (hC : IsCl χ m C) {a b : Label} (ha : a ∈ C) (hb : b ∈ C)
    (hap : 0 < p a) (hbp : 0 < p b) :
    G (wallR cs (lamL χ') (C.image H) (H a)) (wallR cs (lamL χ') (C.image H) (H b)) =
      if (hit χ C a ↔ hit χ C b) then G (g C a) (g C b) else -G (g C a) (g C b) := by
  rw [wall_step χ hirr hm hC ha hap, wall_step χ hirr hm hC hb hbp]
  by_cases h₁ : hit χ C a <;> by_cases h₂ : hit χ C b <;>
    simp [h₁, h₂, map_neg, LinearMap.neg_apply, F16.Glue.geometricForm_geometricRepresentation]

private theorem simple_form_nonpos (i : B) {v : V} (hv : v ∈ positiveRoots cs) (hz : v i = 0) :
    G (simpleRoot i) v ≤ 0 := by
  have hne : v ≠ simpleRoot i := by
    intro h
    simp [h, F16.Glue.simpleRoot_apply_self] at hz
  have h := (HXP1L41Aux.simple_apply_mem_positiveRoots cs i hv hne).1.2 i
  rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    F16.Glue.simpleRoot_apply_self, smul_eq_mul, hz, mul_one] at h
  linarith

private theorem left_hit_negative (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label}
    (hC : IsCl χ m C) {a b : Label} (ha : a ∈ C) (hb : b ∈ C) (hab : p a < p b)
    (hn : G (g C a) (g C b) ≠ 0) (hh : hit χ C a) : G (g C a) (g C b) < 0 := by
  obtain ⟨i, hi, he⟩ := hh
  have he' := dual_triangular χ hirr hm hC ha hb (fun e => hab.ne (congrArg p e)) hab.le
  rw [he, form_white χ i hi] at he'
  rw [he] at hn ⊢
  exact lt_of_le_of_ne (simple_form_nonpos i (wall_data χ hirr hm hC hb).1 (by linarith)) hn

private theorem right_hit_positive (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label}
    (hC : IsCl χ m C) {a b : Label} (ha : a ∈ C) (hb : b ∈ C) (hab : p a < p b)
    (hn : G (g C a) (g C b) ≠ 0) (hh : hit χ C b) : 0 < G (g C a) (g C b) := by
  obtain ⟨i, hi, he⟩ := hh
  have he' := dual_triangular χ hirr hm hC ha hb (fun e => hab.ne (congrArg p e)) hab.le
  have hw := wall_symm χ (g C a) (g C b)
  rw [he', he, zero_add, form_white χ i hi] at hw
  have hp := (wall_data χ hirr hm hC ha).1.2 i
  rw [he] at hn ⊢
  exact lt_of_le_of_ne (by linarith) hn.symm

/-- The sign records whose next wall hit comes first. -/
private theorem wall_degree_aux (hirr : IsIrreducible M) (hm : 1 ≤ m) (n : ℕ) :
    ∀ (χ : Bicolouring cs) {C : Finset Label}, IsCl χ m C → ∀ {a b : Label},
      a ∈ C → b ∈ C → pos χ m a < n → pos χ m a < pos χ m b →
      G (wallR cs (lamL χ) C a) (wallR cs (lamL χ) C b) ≠ 0 →
      degree χ m C a + (if 0 < G (wallR cs (lamL χ) C a) (wallR cs (lamL χ) C b) then 1 else 0)
        ≤ degree χ m C b := by
  induction n with
  | zero => intro χ C hC a b ha hb hn; omega
  | succ n ih =>
    intro χ C hC a b ha hb hn hab hnz
    by_cases hza : pos χ m a = 0
    · obtain ⟨i, hi, _, hg⟩ := zero_wall χ hirr hm hC ha hza
      have hneg := left_hit_negative χ hirr hm hC ha hb hab hnz ⟨i,hi,hg⟩
      rw [degree_at_zero χ hza, ite_eq_right (not_lt_of_ge hneg.le)]
      exact Nat.zero_le _
    · let H₀ := P1L41.H χ m
      let χ₁ := P1L41.swapC χ
      let C₁ := C.image H₀
      let g₁ := wallR cs (lamL χ₁) C₁
      have hap := Nat.pos_of_ne_zero hza
      have hbp := lt_trans hap hab
      have hCsub := HXP1T51BAux.P1MIN3.cl_sub_labels hC
      have hpa : pos χ₁ m (H₀ a) + 1 = pos χ m a :=
        step_pos χ hirr hm (hCsub ha) hap
      have hpb : pos χ₁ m (H₀ b) + 1 = pos χ m b :=
        step_pos χ hirr hm (hCsub hb) hbp
      have hda : degree χ m C a = degree χ₁ m C₁ (H₀ a) + (if hit χ C a then 1 else 0) :=
        degree_step χ hirr hm hC ha hap
      have hdb : degree χ m C b = degree χ₁ m C₁ (H₀ b) + (if hit χ C b then 1 else 0) :=
        degree_step χ hirr hm hC hb hbp
      have hturn : G (g₁ (H₀ a)) (g₁ (H₀ b)) =
          (if hit χ C a ↔ hit χ C b then G (wallR cs (lamL χ) C a) (wallR cs (lamL χ) C b)
          else -G (wallR cs (lamL χ) C a) (wallR cs (lamL χ) C b)) :=
        wall_pair_step χ hirr hm hC ha hb hap hbp
      have descend : G (g₁ (H₀ a)) (g₁ (H₀ b)) ≠ 0 →
          degree χ₁ m C₁ (H₀ a) + (if 0 < G (g₁ (H₀ a)) (g₁ (H₀ b)) then 1 else 0) ≤
            degree χ₁ m C₁ (H₀ b) := by
        intro h'
        exact ih χ₁ (step_cluster χ hm hC) (Finset.mem_image_of_mem H₀ ha)
          (Finset.mem_image_of_mem H₀ hb) (by omega) (by omega) h'
      by_cases hA : hit χ C a
      · have hneg := left_hit_negative χ hirr hm hC ha hb hab hnz hA
        have hB : ¬ hit χ C b := fun h => hneg.not_gt
          (right_hit_positive χ hirr hm hC ha hb hab hnz h)
        simp only [hA, hB, iff_false, not_true_eq_false, ite_false, ite_true] at hturn hda hdb
        have hpos' : 0 < G (g₁ (H₀ a)) (g₁ (H₀ b)) := by
          rw [hturn]
          exact neg_pos.mpr hneg
        have hrec := descend hpos'.ne'
        rw [ite_eq_left hpos'] at hrec
        rw [ite_eq_right (not_lt_of_ge hneg.le)]
        omega
      · by_cases hB : hit χ C b
        · have hpos := right_hit_positive χ hirr hm hC ha hb hab hnz hB
          simp only [hA, hB, false_iff, not_true_eq_false, ite_false, ite_true] at hturn hda hdb
          have hneg' : G (g₁ (H₀ a)) (g₁ (H₀ b)) < 0 := by
            rw [hturn]
            exact neg_neg_of_pos hpos
          have hrec := descend hneg'.ne
          rw [ite_eq_right (not_lt_of_ge hneg'.le)] at hrec
          rw [ite_eq_left hpos]
          omega
        · simp only [hA, hB, iff_self, ite_true, ite_false] at hturn hda hdb
          have hnz' : G (g₁ (H₀ a)) (g₁ (H₀ b)) ≠ 0 := by rwa [hturn]
          have hrec := descend hnz'
          rw [hturn] at hrec
          omega

private theorem wall_degree (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label}
    (hC : IsCl χ m C) {a b : Label} (ha : a ∈ C) (hb : b ∈ C) (hab : p a < p b)
    (hnz : G (g C a) (g C b) ≠ 0) : degree χ m C a ≤ degree χ m C b := by
  have h := wall_degree_aux hirr hm (p a + 1) χ hC ha hb (Nat.lt_succ_self _) hab hnz
  omega

private theorem label_pairing_of_descent (hirr : IsIrreducible M) (hm : 1 ≤ m) {C : Finset Label}
    (hC : IsCl χ m C) {a b : Label} (ha : a ∈ C) (hb : b ∈ C) (hab : p a < p b)
    (hd : degree χ m C b < degree χ m C a) : E b.1 a.1 = 0 := by
  suffices aux : ∀ n (a : Label), a ∈ C → p a < p b → p b - p a < n →
      degree χ m C b < degree χ m C a → E b.1 a.1 = 0 from
    aux _ a ha hab (Nat.lt_succ_self _) hd
  intro n
  induction n with
  | zero => intro a ha hab hn hd; omega
  | succ n ih =>
    intro a ha hab hn hd
    have hz (k : Label) (hk : k ∈ C) (hka : k ≠ a) :
        (E b.1 k.1 / G (g C k) (lamL χ k)) * E (g C k) (g C a) = 0 := by
      by_cases hpk : p k ≤ p a
      · rw [dual_triangular χ hirr hm hC hk ha hka hpk, mul_zero]
      · have hak : p a < p k := lt_of_not_ge hpk
        by_cases hg : G (g C a) (g C k) = 0
        · have hs := wall_symm χ (g C a) (g C k)
          rw [dual_triangular χ hirr hm hC ha hk hka.symm hak.le, hg, zero_add] at hs
          rw [hs, mul_zero]
        · have hdk := lt_of_lt_of_le hd (wall_degree χ hirr hm hC ha hk hak hg)
          have hkb : k ≠ b := fun he => hdk.ne (congrArg (degree χ m C) he).symm
          have hpair : E b.1 k.1 = 0 := by
            by_cases hle : p b ≤ p k
            · exact ordered_pairing χ hirr hm hC hb hk hkb.symm hle
            · exact ih k hk (by omega) (by omega) hdk
          rw [hpair, zero_div, zero_mul]
    have h := dual_product χ hirr hm hC hb a
    have hba : b ≠ a := fun he => hab.ne (congrArg p he.symm)
    have hw := wall_data χ hirr hm hC ha
    rw [Finset.sum_eq_single_of_mem a ha hz, hw.2.1 b hb hba] at h
    by_contra he
    exact (mul_ne_zero (div_ne_zero he hw.2.2) (form_diag χ _ hw.1.1)) h

private theorem orthogonal_reflections_commute {x y : V} {s t : W}
    (hs : P1BLK.IsReflIn cs x s) (ht : P1BLK.IsReflIn cs y t) (hxy : G x y = 0) :
    s * t = t * s := by
  have hyx : G y x = 0 := by rwa [F16.Glue.geometricForm_comm]
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro v
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    hs (σ t v), ht (σ s v), ht v, hs v]
  simp only [map_sub, map_smul, smul_eq_mul, hxy, hyx, mul_zero, sub_zero]
  abel

theorem propertyI : PropertyI := by
  intro Q m hm ρ hρ C hC a ha b hb hab hd ta tb hta htb
  rw [ordered_degree Q hm hρ hC ha, ordered_degree Q hm hρ hC hb] at hd
  have hc := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hp := P1F1.labOrd_pos_le hρ (hc ha) (hc hb) hab
  have hne : a ≠ b := fun e => hab.ne (congrArg ρ e)
  have he := ordered_pairing Q.chi Q.irr hm hC ha hb hne hp
  have he' : P1L42.E Q.chi b.1 a.1 = 0 := by
    rcases hp.lt_or_eq with hlt | heq
    · exact label_pairing_of_descent Q.chi Q.irr hm hC ha hb hlt hd
    · exact ordered_pairing Q.chi Q.irr hm hC hb ha hne.symm heq.ge
  exact orthogonal_reflections_commute hta htb (by
    have h := wall_symm Q.chi a.1 b.1
    simpa only [he, he', add_zero] using h.symm)

end
end PaperVII
