/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Hxfussb
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section ModDelB

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## B. The rotated windows: `k` half-steps, their frames, codes and signs -/

section Turn

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- The sign of one half-step at a coded label. -/
noncomputable def sgn (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : ℝ := if x.2 = 0 ∨ (Fst Q d x.1 ∧ 2 ≤ x.2 ∧ x.2 ≤ m) then -1 else 1

/-- The turn of the library with its signs written out. -/
theorem turnS {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) : ∃ w : Q.G, (∀ x, grp Q w (grp Q w x) = x) ∧
    (∀ r, IsPosRoot Q r → (∀ i, Q.chi.colour i = d → r = simpleRoot i → (simpleRoot i, 0) ∈ C) → IsPosRoot Q (grp Q w r)) ∧
    (1 ≤ m → ∀ x ∈ C, vec Q m (!d) (H Q m d x) = sgn Q m d x • grp Q w (vec Q m d x)) := by
  let I := Finset.univ.filter fun i : Q.B => Q.chi.colour i = d ∧ (simpleRoot i, 0) ∉ C
  have hI (i : Q.B) (hi : i ∈ I) : Q.chi.colour i = d := (Finset.mem_filter.1 hi).2.1
  have comm : (↑I : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
    fun i hi j hj _ => Q.chi.comm i j ((hI i hi).trans (hI j hj).symm)
  let w := I.noncommProd Q.cs.simple comm
  have act (x : Q.B →₀ ℝ) : grp Q w x = x - ∑ i ∈ I, (2 * bf Q x (simpleRoot i)) • simpleRoot i :=
    U09b2Aux.colour_sum Q d I hI comm x
  have orth (i j : Q.B) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
    geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hij ((hI i hi).trans (hI j hj).symm)
  have flip (x : Q.B →₀ ℝ) (j : Q.B) (hj : j ∈ I) : bf Q (grp Q w x) (simpleRoot j) = -bf Q x (simpleRoot j) := by
    rw [act, sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm, bf_comm Q _ (∑ i ∈ I, _), bf_sum, Finset.sum_eq_single j]
    · rw [smul_bf, show bf Q (simpleRoot j) (simpleRoot j) = 1 from geometricForm_simpleRoot_self _]
      ring
    · intro i hi hij
      rw [smul_bf, orth i j hi hj hij, mul_zero]
    · exact fun h => (h hj).elim
  have invol (x : Q.B →₀ ℝ) : grp Q w (grp Q w x) = x := by
    rw [act (grp Q w x), Finset.sum_congr rfl (fun j hj => by rw [flip x j hj]), act x]
    simp
  have fixL (y : Q.B →₀ ℝ) (h : ∀ i ∈ I, y i = 0) : grp Q w (L Q d y) = L Q d y := by
    rw [act, Finset.sum_eq_zero, sub_zero]
    intro i hi
    rw [bf_comm, L_pair, ite_eq_left (hI i hi), h i hi]
    simp
  have fixFst {j : Q.B} (hj : Q.chi.colour j ≠ d) : grp Q w (L Q d (simpleRoot j)) = L Q d (simpleRoot j) :=
    fixL _ fun i hi => simple_ne Q fun he => hj (he ▸ hI i hi)
  have full {b : Q.B →₀ ℝ} {c : ℕ} (hb : (b, c) ∈ C) (hc : 1 ≤ c) : col Q d (L Q d b) = grp Q w (L Q d b) := by
    have hp : grp Q (Q.chi.prod d) (L Q d b) = L Q d b -
        ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d), (2 * bf Q (L Q d b) (simpleRoot i)) • simpleRoot i :=
      U09b2Aux.colour_sum Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ _
    change grp Q (Q.chi.prod d) (L Q d b) = _
    rw [hp, act]
    congr 1
    symm
    apply Finset.sum_subset
    · exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hI i hi⟩
    · intro i hi hiI
      have hid := (Finset.mem_filter.1 hi).2
      have hif : (simpleRoot i, 0) ∈ C := by
        by_contra hn
        exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ _, hid, hn⟩)
      have h0 := (vec_perp Q m _ _).1 (zero_perp Q m hid hC hif hb (fun he => by have := congrArg Prod.snd he; dsimp only at this; omega))
      rw [bf_comm, h0]
      simp
  refine ⟨w, invol, ?_, ?_⟩
  · intro r hr h
    refine ⟨root_grp Q w hr.1, ?_⟩
    by_contra hneg
    obtain ⟨i, hi, he⟩ := U09b2Aux.product_cross Q d I hI comm r hr hneg
    exact (Finset.mem_filter.1 hi).2.2 (h i (hI i hi) he)
  · intro hm x hx
    rcases lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · rw [H_zero]
      have hfix : grp Q w (L Q d (simpleRoot i)) = L Q d (simpleRoot i) :=
        fixL _ fun l hl => simple_ne Q fun he => (Finset.mem_filter.1 hl).2.2 (he ▸ hx)
      have hs : sgn Q m d (simpleRoot i, 0) = -1 := ite_eq_left (Or.inl rfl)
      rw [hs]
      unfold vec
      rw [ite_eq_right (by simp), ite_eq_right (by simp), map_neg, hfix, L_not]
      simp
    · rw [H_fst Q m hj h1]
      have hF : Fst Q d (simpleRoot j) := ⟨j, hj, rfl⟩
      by_cases hc1 : c = 1
      · subst hc1
        have hs : sgn Q m d (simpleRoot j, 1) = 1 := ite_eq_right (by dsimp only; rintro (h | ⟨_, h, _⟩) <;> omega)
        rw [hs]
        unfold vec
        rw [ite_eq_right (by simp), ite_eq_left ⟨le_rfl, hm⟩, L_not, fixFst hj]
        simp
      · by_cases hc2 : c = m + 1
        · subst hc2
          have hs : sgn Q m d (simpleRoot j, m + 1) = 1 := ite_eq_right (by dsimp only; rintro (h | ⟨_, _, h⟩) <;> omega)
          rw [hs]
          unfold vec
          rw [ite_eq_left (by dsimp only; omega), ite_eq_right (by dsimp only; omega), L_not, map_neg, fixFst hj]
          simp
        · have hs : sgn Q m d (simpleRoot j, c) = -1 := ite_eq_left (Or.inr ⟨hF, by dsimp only; omega, by dsimp only; omega⟩)
          rw [hs]
          unfold vec
          rw [ite_eq_left (by dsimp only; omega), ite_eq_left (by dsimp only; omega), L_not, fixFst hj]
          simp
    · rw [H_ord Q m hf h1]
      have hs : sgn Q m d (b, c) = 1 := ite_eq_right (by
        dsimp only
        rintro (h | ⟨h, _⟩)
        · omega
        · exact hf h)
      rw [hs]
      unfold vec
      rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩, L_col, full hx h1, one_smul]

/-- The frame after `k` half-steps. -/
def fr : ℕ → Bool
  | 0 => true
  | k + 1 => !fr k

/-- The code of a label after `k` half-steps. -/
noncomputable def ph : ℕ → (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ
  | 0 => code Q m
  | k + 1 => fun a => H Q m (fr k) (ph k a)

/-- The label of a code after `k` half-steps. -/
noncomputable def ps : ℕ → (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ
  | 0 => icode Q m
  | k + 1 => fun x => ps k (Hi Q m (fr k) x)

/-- The sign of a label after `k` half-steps. -/
noncomputable def ep : ℕ → (Q.B →₀ ℝ) × ℕ → ℝ
  | 0 => fun _ => -1
  | k + 1 => fun a => ep k a * sgn Q m (fr k) (ph Q m k a)

/-- The vector of a label, read in the frame after `k` half-steps. -/
noncomputable def Yk (k : ℕ) (a : (Q.B →₀ ℝ) × ℕ) : Q.B →₀ ℝ := ep Q m k a • vec Q m (fr k) (ph Q m k a)

theorem sgn_sq (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : sgn Q m d x * sgn Q m d x = 1 := by
  unfold sgn; split <;> norm_num

theorem ep_sq (k : ℕ) (a : (Q.B →₀ ℝ) × ℕ) : ep Q m k a * ep Q m k a = 1 := by
  induction k with
  | zero => simp [ep]
  | succ k ih =>
    change ep Q m k a * sgn Q m (fr k) (ph Q m k a) * (ep Q m k a * sgn Q m (fr k) (ph Q m k a)) = 1
    have := sgn_sq Q m (fr k) (ph Q m k a)
    calc _ = (ep Q m k a * ep Q m k a) * (sgn Q m (fr k) (ph Q m k a) * sgn Q m (fr k) (ph Q m k a)) := by ring
      _ = 1 := by rw [ih, this, one_mul]

theorem lab_k (hm : 1 ≤ m) (k : ℕ) {a : (Q.B →₀ ℝ) × ℕ} (ha : a ∈ labelsM Q.cs m) : Lab Q m (fr k) (ph Q m k a) ∧ ps Q m k (ph Q m k a) = a := by
  induction k with
  | zero =>
    have h := (mem_labels Q m hm).1 ha
    exact ⟨cod_lab Q m h, cod_icode Q m h⟩
  | succ k ih =>
    refine ⟨H_mem Q m ih.1, ?_⟩
    change ps Q m k (Hi Q m (fr k) (H Q m (fr k) (ph Q m k a))) = a
    rw [Hi_H Q m ih.1, ih.2]

theorem lab_k' (hm : 1 ≤ m) (k : ℕ) : ∀ x, Lab Q m (fr k) x → ps Q m k x ∈ labelsM Q.cs m ∧ ph Q m k (ps Q m k x) = x := by
  induction k with
  | zero =>
    intro x hx
    have h := icode_cod Q m hx
    have h' : code Q m (icode Q m x) = x := cod_code Q m h
    exact ⟨(mem_labels Q m hm).2 (by change Cod Q m (icode Q m x) (code Q m (icode Q m x)); rw [h']; exact h), h'⟩
  | succ k ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := Hi_spec Q m (d := fr k) hx
    obtain ⟨h3, h4⟩ := ih _ h1
    refine ⟨h3, ?_⟩
    change H Q m (fr k) (ph Q m k (ps Q m k (Hi Q m (fr k) x))) = x
    rw [h4, h2]

theorem face_k (hm : 1 ≤ m) (k : ℕ) (f : Finset ((Q.B →₀ ℝ) × ℕ)) :
    f ∈ gammaM Q.chi m ↔ (∀ a ∈ f, a ∈ labelsM Q.cs m) ∧ Face Q m (fr k) (f.image (ph Q m k)) := by
  induction k with
  | zero => exact mem_gamma Q m hm
  | succ k ih =>
    rw [ih]
    refine and_congr_right fun hl => ?_
    have he : f.image (ph Q m (k + 1)) = (f.image (ph Q m k)).image (H Q m (fr k)) := by
      rw [Finset.image_image]
      rfl
    rw [he]
    refine face_H Q m fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact (lab_k Q m hm k (hl a ha)).1

theorem sheet_congr {y y' : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {z z' : Q.G} {f : Finset ((Q.B →₀ ℝ) × ℕ)} (h : ∀ a ∈ f, grp Q z (y a) = grp Q z' (y' a)) :
    sheetFace Q y z f = sheetFace Q y' z' f := by
  unfold sheetFace
  exact Finset.image_congr fun a ha => by simp only [h a ha]

theorem mem_cpf_sheet (s : Finset (FussVtx Q.B)) :
    s ∈ cpfM Q.cs Q.chi m ↔ ∃ f ∈ gammaM Q.chi m, ∃ z, s = sheetFace Q (fun a => lam Q a.1) z f := by
  rw [mem_cpfM]
  constructor
  · rintro ⟨f, hf, u, h⟩
    refine ⟨f, hf, u * (cw Q)⁻¹, ?_⟩
    rw [← Finset.coe_inj, ← h, sheet_coe]
    refine Set.image_congr fun a _ => congrArg (FussVtx.mk a.1 a.2) ?_
    rw [grp_mul]
    exact congrArg (grp Q u) (geometricRepresentation_inv_apply_apply Q.cs (cw Q) _).symm
  · rintro ⟨f, hf, z, rfl⟩
    refine ⟨f, hf, z * cw Q, ?_⟩
    rw [sheet_coe]
    refine Set.image_congr fun a _ => congrArg (FussVtx.mk a.1 a.2) ?_
    exact grp_mul Q z (cw Q) _

theorem Yk_zero (hm : 1 ≤ m) {a : (Q.B →₀ ℝ) × ℕ} (ha : a ∈ labelsM Q.cs m) : Yk Q m 0 a = lam Q a.1 := by
  have h := (mem_labels Q m hm).1 ha
  change (-1 : ℝ) • vec Q m true (code Q m a) = lam Q a.1
  generalize code Q m a = x at h
  have hn (i : Q.B) : lam Q (-simpleRoot i) = -lam Q (simpleRoot i) := (HXU06.U06dAux.lamE Q).map_neg (simpleRoot i)
  have hL (v : Q.B →₀ ℝ) : L Q true v = -lam Q v := by unfold L; simp [sg]
  rcases h with ⟨_, h1, h2, rfl⟩ | ⟨i, _, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩
  · unfold vec
    rw [ite_eq_left ⟨h1, h2⟩, hL]
    simp
  · unfold vec
    rw [ite_eq_right (by simp), hL, hn]
    simp
  · unfold vec
    rw [ite_eq_right (by simp), hL, hn]
    simp

/-- The complex in the frame after `k` half-steps: the same faces. -/
theorem sheet_k (hm : 1 ≤ m) (k : ℕ) (s : Finset (FussVtx Q.B)) :
    s ∈ cpfM Q.cs Q.chi m ↔ ∃ f ∈ gammaM Q.chi m, ∃ z, s = sheetFace Q (Yk Q m k) z f := by
  induction k with
  | zero =>
    rw [mem_cpf_sheet]
    refine exists_congr fun f => and_congr_right fun hf => exists_congr fun z => ?_
    rw [sheet_congr Q (y' := Yk Q m 0) (z' := z) fun a ha => by rw [Yk_zero Q m hm (((face_k Q m hm 0 f).1 hf).1 a ha)]]
  | succ k ih =>
    rw [ih]
    refine exists_congr fun f => and_congr_right fun hf => ?_
    obtain ⟨hl, hF⟩ := (face_k Q m hm k f).1 hf
    obtain ⟨w, hw, -, hv⟩ := turnS Q m hF
    have hY : ∀ a ∈ f, Yk Q m (k + 1) a = grp Q w (Yk Q m k a) := by
      intro a ha
      change (ep Q m k a * sgn Q m (fr k) (ph Q m k a)) • vec Q m (!fr k) (H Q m (fr k) (ph Q m k a)) = grp Q w (ep Q m k a • vec Q m (fr k) (ph Q m k a))
      rw [hv hm _ (Finset.mem_image_of_mem _ ha), smul_smul, mul_assoc, sgn_sq, mul_one, map_smul]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z * w, sheet_congr Q fun a ha => by rw [hY a ha, grp_mul, hw]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z * w, sheet_congr Q fun a ha => by rw [hY a ha, grp_mul]⟩

end Turn

end QGFlats

end ModDelB

section ModRankTwoProjection

/-! # The circulant graph on `h (m h + 2)` points with the steps `±(1 + k h)`, `0 ≤ k ≤ m`, determines the residue mod `m h + 2` (hand proof: section (b2) of the block at the head) -/

open SimpleGraph

namespace RankTwoProjection

/-- The steps `1 + k h`, `0 ≤ k ≤ m`. -/
def steps (h m : ℕ) : Set (ZMod (h * (m * h + 2))) := {x | ∃ k ≤ m, x = ((1 + k * h : ℕ) : ZMod (h * (m * h + 2)))}

/-- The circulant graph on `h (m h + 2)` points with steps `±(1 + k h)`. -/
abbrev graph (h m : ℕ) : SimpleGraph (ZMod (h * (m * h + 2))) := circulantGraph (steps h m)

/-- The projection to the labels, `ZMod (h (m h + 2)) → ZMod (m h + 2)`. -/
def label (h m : ℕ) : ZMod (h * (m * h + 2)) →+* ZMod (m * h + 2) :=
  ZMod.castHom (Dvd.intro_left _ rfl) _

/-- The projection to `ZMod h`. -/
def res (h m : ℕ) : ZMod (h * (m * h + 2)) →+* ZMod h :=
  ZMod.castHom (Dvd.intro _ rfl) _

variable {h m : ℕ}

/-- `u k = 1 + k h`. -/
def u (h m k : ℕ) : ZMod (h * (m * h + 2)) := ((1 + k * h : ℕ) : ZMod (h * (m * h + 2)))

lemma res_u (k : ℕ) : res h m (u h m k) = 1 := by
  simp [res, u]

lemma cast_ne {n : ℕ} (h0 : 0 < n) (h1 : n < h * (m * h + 2)) :
    ((n : ℕ) : ZMod (h * (m * h + 2))) ≠ 0 := by
  intro e
  rw [ZMod.natCast_eq_zero_iff] at e
  exact absurd (Nat.le_of_dvd h0 e) (by omega)

lemma u_ne (hh : 3 ≤ h) {k : ℕ} (hk : k ≤ m) : u h m k ≠ 0 := by
  refine cast_ne (by omega) ?_
  have h1 := Nat.mul_le_mul_right h hk
  have h2 := Nat.mul_le_mul_right (m * h + 2) hh
  have h3 := Nat.zero_le (m * h)
  linarith

lemma adj_iff (hh : 3 ≤ h) {x y : ZMod (h * (m * h + 2))} :
    (graph h m).Adj x y ↔ ∃ k ≤ m, y - x = u h m k ∨ y - x = - u h m k := by
  constructor
  · rintro ⟨_, ⟨k, hk, e⟩ | ⟨k, hk, e⟩⟩
    · exact ⟨k, hk, Or.inr (by rw [← neg_sub x y, e]; rfl)⟩
    · exact ⟨k, hk, Or.inl e⟩
  · rintro ⟨k, hk, e | e⟩
    · refine ⟨fun c => u_ne hh hk ?_, Or.inr ⟨k, hk, e⟩⟩
      rw [← e, c, sub_self]
    · refine ⟨fun c => u_ne hh hk ?_, Or.inl ⟨k, hk, ?_⟩⟩
      · rw [← neg_eq_zero, ← e, c, sub_self]
      · rw [← neg_sub y x, e, neg_neg]; rfl

/-- No sum of four steps vanishes. -/
lemma four_ne (hh : 3 ≤ h) {i j k l : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m) (hl : l ≤ m) :
    u h m i + u h m j ≠ - (u h m k + u h m l) := by
  intro e
  have e' : (((4 + (i + j + k + l) * h : ℕ)) : ZMod (h * (m * h + 2))) = 0 := by
    have : u h m i + u h m j + (u h m k + u h m l) = 0 := by rw [e]; ring
    rw [← this]; simp only [u]; push_cast; ring
  rw [ZMod.natCast_eq_zero_iff] at e'
  have hd : h ∣ 4 := by
    have h1 : h ∣ 4 + (i + j + k + l) * h := (Dvd.intro _ rfl : h ∣ h * (m * h + 2)).trans e'
    exact (Nat.dvd_add_left (Dvd.intro_left _ rfl)).1 h1
  have h4 : h = 4 := by
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases h
    · omega
    · rfl
  subst h4
  have := Nat.le_of_dvd (by omega) e'
  omega

/-- Two steps whose sum is not divisible by `h` have the same sign, and the sign depends only on the sum. -/
lemma same_sign (hh : 3 ≤ h) {d : ZMod (h * (m * h + 2))} (hd : res h m d ≠ 0) :
    ∃ e : ZMod (h * (m * h + 2)), (e = 1 ∨ e = -1) ∧
      ∀ s t, (∃ k ≤ m, s = u h m k ∨ s = - u h m k) → (∃ k ≤ m, t = u h m k ∨ t = - u h m k) → s + t = d →
        (∃ i ≤ m, s = e * u h m i) ∧ ∃ j ≤ m, t = e * u h m j := by
  by_cases H : ∃ i ≤ m, ∃ j ≤ m, d = u h m i + u h m j
  · obtain ⟨i, hi, j, hj, rfl⟩ := H
    refine ⟨1, Or.inl rfl, ?_⟩
    rintro s t ⟨k, hk, rfl | rfl⟩ ⟨l, hl, rfl | rfl⟩ e
    · exact ⟨⟨k, hk, by ring⟩, l, hl, by ring⟩
    · exact absurd (by rw [← e]; simp [res_u]) hd
    · exact absurd (by rw [← e]; simp [res_u]) hd
    · exact absurd (by rw [← e]; ring) (four_ne hh hi hj hk hl)
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rintro s t ⟨k, hk, rfl | rfl⟩ ⟨l, hl, rfl | rfl⟩ e
    · exact absurd ⟨k, hk, l, hl, e.symm⟩ H
    · exact absurd (by rw [← e]; simp [res_u]) hd
    · exact absurd (by rw [← e]; simp [res_u]) hd
    · exact ⟨⟨k, hk, by ring⟩, l, hl, by ring⟩

lemma u_inj (hh : 3 ≤ h) {i j : ℕ} (hi : i ≤ 2 * m) (hj : j ≤ 2 * m) (hij : u h m i = u h m j) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi hij.symm (by omega)).symm
  by_contra hne
  have e : (((j - i) * h : ℕ) : ZMod (h * (m * h + 2))) = 0 := by
    have h1 : u h m j = u h m i + (((j - i) * h : ℕ) : ZMod (h * (m * h + 2))) := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
      simp only [u, Nat.add_sub_cancel_left]; push_cast; ring
    rw [hij] at h1
    exact (left_eq_add.1 h1)
  refine cast_ne (Nat.mul_pos (by omega) (by omega)) ?_ e
  rw [mul_comm]
  refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
  nlinarith [Nat.sub_le j i]

lemma common_subset (hh : 3 ≤ h) {a b : ZMod (h * (m * h + 2))} (hd : res h m a ≠ res h m b) :
    ∃ e : ZMod (h * (m * h + 2)), (e = 1 ∨ e = -1) ∧
      ((graph h m).commonNeighbors a b ⊆ (fun i => a + e * u h m i) '' (Finset.range (m + 1) : Set ℕ)) ∧
      ∀ i, a + e * u h m i ∈ (graph h m).commonNeighbors a b → i ≤ m → ∃ j ≤ m, b - a = e * (u h m i + u h m j) := by
  have hd' : res h m (b - a) ≠ 0 := by
    rw [map_sub]; exact sub_ne_zero.2 (Ne.symm hd)
  obtain ⟨e, he, H⟩ := same_sign hh hd'
  have key : ∀ x ∈ (graph h m).commonNeighbors a b,
      (∃ i ≤ m, x - a = e * u h m i) ∧ ∃ j ≤ m, b - x = e * u h m j := by
    intro x hx
    rw [mem_commonNeighbors] at hx
    refine H _ _ ((adj_iff hh).1 hx.1) ((adj_iff hh).1 hx.2.symm) (by ring)
  refine ⟨e, he, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨i, hi, e1⟩, _⟩ := key x hx
    exact ⟨i, by simpa using Nat.lt_succ_of_le hi, by simp only [← e1]; ring⟩
  · intro i hx _
    obtain ⟨_, j, hj, e2⟩ := key _ hx
    exact ⟨j, hj, by linear_combination e2⟩

lemma card_le (hh : 3 ≤ h) {a b : ZMod (h * (m * h + 2))} (hd : res h m a ≠ res h m b) :
    ((graph h m).commonNeighbors a b).ncard ≤ m + 1 := by
  obtain ⟨e, _, H, _⟩ := common_subset hh hd
  calc _ ≤ ((fun i => a + e * u h m i) '' (Finset.range (m + 1) : Set ℕ)).ncard :=
        Set.ncard_le_ncard H ((Finset.finite_toSet _).image _)
    _ ≤ (Finset.range (m + 1) : Set ℕ).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = m + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

/-- Equality forces the difference `±(m h + 2)`. -/
lemma diff_of_card (hh : 3 ≤ h) {a b : ZMod (h * (m * h + 2))} (hd : res h m a ≠ res h m b)
    (hc : m + 1 ≤ ((graph h m).commonNeighbors a b).ncard) :
    b - a = ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2))) ∨ b - a = - ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2))) := by
  obtain ⟨e, he, H, H2⟩ := common_subset hh hd
  have fin := (Finset.finite_toSet (Finset.range (m + 1))).image (fun i => a + e * u h m i)
  have eqs := Set.eq_of_subset_of_ncard_le H (le_trans (by
    calc _ ≤ (Finset.range (m + 1) : Set ℕ).ncard := Set.ncard_image_le (Finset.finite_toSet _)
      _ = m + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]) hc) fin
  obtain ⟨j, hj, e1⟩ := H2 0 (by rw [eqs]; exact ⟨0, by simp, rfl⟩) (Nat.zero_le _)
  obtain ⟨l, hl, e2⟩ := H2 m (by rw [eqs]; exact ⟨m, by simp, rfl⟩) le_rfl
  have e3 : u h m 0 + u h m j = u h m m + u h m l := by
    have := e1.symm.trans e2
    rcases he with rfl | rfl
    · linear_combination this
    · linear_combination -this
  have e4 : u h m j = u h m (m + l) := by
    have : u h m 0 + u h m (m + l) = u h m m + u h m l := by simp only [u]; push_cast; ring
    exact add_left_cancel (e3.trans this.symm)
  have e5 := u_inj hh (by omega) (by omega) e4
  have hjm : j = m := by omega
  subst hjm
  have e6 : u h j 0 + u h j j = ((j * h + 2 : ℕ) : ZMod (h * (j * h + 2))) := by
    simp only [u]; push_cast; ring
  rw [e6] at e1
  rcases he with rfl | rfl
  · exact Or.inl (by rw [e1, one_mul])
  · exact Or.inr (by rw [e1, neg_one_mul])

lemma label_eq_of_diff {a b : ZMod (h * (m * h + 2))}
    (e : b - a = ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2))) ∨ b - a = - ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2)))) :
    label h m a = label h m b := by
  have e7 : label h m (b - a) = 0 := by
    rcases e with e | e
    · rw [e, map_natCast, ZMod.natCast_self]
    · rw [e, map_neg, map_natCast, ZMod.natCast_self, neg_zero]
  rw [map_sub, sub_eq_zero] at e7
  exact e7.symm

lemma label_eq_of_card (hh : 3 ≤ h) {a b : ZMod (h * (m * h + 2))} (hd : res h m a ≠ res h m b)
    (hc : m + 1 ≤ ((graph h m).commonNeighbors a b).ncard) : label h m a = label h m b :=
  label_eq_of_diff (diff_of_card hh hd hc)

lemma card_ge (S : Finset ℕ) {A : Set (ZMod (h * (m * h + 2)))} (hA : A.Finite) (f : ℕ → ZMod (h * (m * h + 2)))
    (hf : Set.InjOn f S) (hS : ∀ i ∈ S, f i ∈ A) : S.card ≤ A.ncard := by
  rw [← Set.ncard_coe_finset, ← hf.ncard_image]
  exact Set.ncard_le_ncard (by rintro _ ⟨i, hi, rfl⟩; exact hS i hi) hA

lemma neZero (hh : 3 ≤ h) : NeZero (h * (m * h + 2)) := ⟨by positivity⟩

/-- `a` and `a + (m h + 2)` have at least `m + 1` common neighbours. -/
lemma card_label (hh : 3 ≤ h) (a : ZMod (h * (m * h + 2))) :
    m + 1 ≤ ((graph h m).commonNeighbors a (a + ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2))))).ncard := by
  have := neZero (m := m) hh
  have := card_ge (Finset.range (m + 1)) (Set.toFinite _) (fun i => a + u h m i)
    (A := (graph h m).commonNeighbors a (a + ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2)))))
    (by
      intro i hi j hj e
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact u_inj hh (by omega) (by omega) (add_left_cancel e))
    (by
      intro i hi
      have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
      rw [mem_commonNeighbors]
      refine ⟨(adj_iff hh).2 ⟨i, hi', Or.inl (by ring)⟩, (adj_iff hh).2 ⟨m - i, by omega, Or.inr ?_⟩⟩
      have : u h m i + u h m (m - i) = ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2))) := by
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hi'
        simp only [u, Nat.add_sub_cancel_left]; push_cast; ring
      rw [← this]; ring)
  simpa using this

/-- `a` and `a + h` have at least `2 m` common neighbours. -/
lemma card_res (hh : 3 ≤ h) (a : ZMod (h * (m * h + 2))) :
    2 * m ≤ ((graph h m).commonNeighbors a (a + (h : ZMod (h * (m * h + 2))))).ncard := by
  have := neZero (m := m) hh
  have := card_ge (Finset.range (2 * m)) (Set.toFinite _)
    (fun i => if i < m then a + u h m (i + 1) else a - u h m (i - m))
    (A := (graph h m).commonNeighbors a (a + (h : ZMod (h * (m * h + 2)))))
    (by
      have sgn : ∀ i j, a + u h m i ≠ a - u h m j := by
        intro i j e
        have e' : res h m (a + u h m i) = res h m (a - u h m j) := by rw [e]
        simp only [map_add, map_sub, res_u] at e'
        have e2 : ((2 : ℕ) : ZMod h) = 0 := by
          push_cast; linear_combination e'
        rw [ZMod.natCast_eq_zero_iff] at e2
        exact absurd (Nat.le_of_dvd (by norm_num) e2) (by omega)
      intro i hi j hj e
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      dsimp only at e
      split_ifs at e with h1 h2 h2
      · have := u_inj hh (by omega) (by omega) (add_left_cancel e); omega
      · exact absurd e (sgn _ _)
      · exact absurd e.symm (sgn _ _)
      · have := u_inj hh (by omega) (by omega) (sub_right_injective e); omega)
    (by
      intro i hi
      have hi' : i < 2 * m := by simpa using hi
      have step : ∀ k, u h m (k + 1) = u h m k + (h : ZMod (h * (m * h + 2))) := by
        intro k; simp only [u]; push_cast; ring
      rw [mem_commonNeighbors]
      split_ifs with h1
      · refine ⟨(adj_iff hh).2 ⟨i + 1, by omega, Or.inl (by ring)⟩, (adj_iff hh).2 ⟨i, by omega, Or.inl ?_⟩⟩
        rw [step]; ring
      · refine ⟨(adj_iff hh).2 ⟨i - m, by omega, Or.inr (by ring)⟩,
          (adj_iff hh).2 ⟨i - m + 1, by omega, Or.inr ?_⟩⟩
        rw [step]; ring)
  simpa using this

lemma card_map (φ : graph h m ≃g graph h m) (a b : ZMod (h * (m * h + 2))) :
    ((graph h m).commonNeighbors (φ a) (φ b)).ncard = ((graph h m).commonNeighbors a b).ncard := by
  rw [← Set.ncard_image_of_injective ((graph h m).commonNeighbors a b) φ.injective]
  congr 1
  ext x
  constructor
  · intro hx
    refine ⟨φ.symm x, ?_, by simp⟩
    rw [mem_commonNeighbors] at hx ⊢
    exact ⟨φ.map_adj_iff.1 (by simpa using hx.1), φ.map_adj_iff.1 (by simpa using hx.2)⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_commonNeighbors] at hy ⊢
    exact ⟨φ.map_adj_iff.2 hy.1, φ.map_adj_iff.2 hy.2⟩

/-- Points with one image differ by a multiple. -/
lemma exists_mul {N q : ℕ} [NeZero N] (hq : q ∣ N) {a b : ZMod N}
    (e : ZMod.castHom hq (ZMod q) a = ZMod.castHom hq (ZMod q) b) : ∃ n : ℕ, b = a + n * (q : ZMod N) := by
  have e1 : ZMod.castHom hq (ZMod q) (b - a) = 0 := by rw [map_sub, e, sub_self]
  rw [← ZMod.natCast_zmod_val (b - a), map_natCast, ZMod.natCast_eq_zero_iff] at e1
  obtain ⟨n, hn⟩ := e1
  refine ⟨n, ?_⟩
  have : b - a = ((q * n : ℕ) : ZMod N) := by rw [← hn, ZMod.natCast_zmod_val]
  rw [← sub_add_cancel b a, this]; push_cast; ring

lemma res_map (hh : 3 ≤ h) (hm : 2 ≤ m) (φ : graph h m ≃g graph h m) {a b : ZMod (h * (m * h + 2))}
    (e : res h m a = res h m b) : res h m (φ a) = res h m (φ b) := by
  have := neZero (m := m) hh
  obtain ⟨n, rfl⟩ := exists_mul _ e
  clear e
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih]
    by_contra hne
    have h1 := card_le hh hne
    rw [card_map] at h1
    have h2 := card_res (m := m) hh (a + n * (h : ZMod (h * (m * h + 2))))
    have h3 : a + ((n + 1 : ℕ) : ZMod (h * (m * h + 2))) * (h : ZMod (h * (m * h + 2)))
        = a + n * (h : ZMod (h * (m * h + 2))) + h := by push_cast; ring
    rw [h3] at h1
    omega

lemma label_map (hh : 3 ≤ h) (hm : 2 ≤ m) (φ : graph h m ≃g graph h m) {a b : ZMod (h * (m * h + 2))}
    (e : label h m a = label h m b) : label h m (φ a) = label h m (φ b) := by
  have := neZero (m := m) hh
  obtain ⟨n, rfl⟩ := exists_mul _ e
  clear e
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih]
    set c := a + n * ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2))) with hc
    have h3 : a + ((n + 1 : ℕ) : ZMod (h * (m * h + 2))) * ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2)))
        = c + ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2))) := by rw [hc]; push_cast; ring
    rw [h3]
    clear h3 hc
    clear_value c
    refine label_eq_of_card hh ?_ ?_
    · intro e1
      have e2 := res_map hh hm φ.symm e1
      simp only [RelIso.symm_apply_apply] at e2
      rw [map_add, map_natCast, left_eq_add] at e2
      have e3 : ((2 : ℕ) : ZMod h) = 0 := by rw [← e2]; push_cast; simp
      rw [ZMod.natCast_eq_zero_iff] at e3
      exact absurd (Nat.le_of_dvd (by norm_num) e3) (by omega)
    · rw [card_map]
      exact card_label hh c

/-! ### The case `m = 1` -/

lemma res_nat (n : ℕ) : res h m (n : ZMod (h * (m * h + 2))) = n := by rw [map_natCast]

lemma res_p : res h m ((m * h + 2 : ℕ) : ZMod (h * (m * h + 2))) = 2 := by
  rw [map_natCast]; push_cast; simp

lemma two_ne (hh : 3 ≤ h) : (2 : ZMod h) ≠ 0 := by
  intro e
  have e3 : ((2 : ℕ) : ZMod h) = 0 := by exact_mod_cast e
  rw [ZMod.natCast_eq_zero_iff] at e3
  exact absurd (Nat.le_of_dvd (by norm_num) e3) (by omega)

/-- At `m = 1` two points with difference `2 u_k` have exactly one common neighbour. -/
lemma single (hh : 3 ≤ h) {k : ℕ} (hk : k ≤ 1) (a : ZMod (h * (1 * h + 2))) :
    ((graph h 1).commonNeighbors a (a + (u h 1 k + u h 1 k))).ncard = 1 := by
  have hd : res h 1 a ≠ res h 1 (a + (u h 1 k + u h 1 k)) := by
    intro e
    rw [map_add, left_eq_add, map_add, res_u, one_add_one_eq_two] at e
    exact two_ne hh e
  obtain ⟨e, he, H, H2⟩ := common_subset hh hd
  rw [Set.ncard_eq_one]
  refine ⟨a + u h 1 k, Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · rw [mem_commonNeighbors]
    exact ⟨(adj_iff hh).2 ⟨k, hk, Or.inl (by ring)⟩, (adj_iff hh).2 ⟨k, hk, Or.inr (by ring)⟩⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := H hx
    have hi' : i ≤ 1 := by simpa [Nat.lt_succ_iff] using hi
    obtain ⟨j, hj, e1⟩ := H2 i hx hi'
    rw [add_sub_cancel_left] at e1
    rcases he with rfl | rfl
    · have e2 : u h 1 (k + k) = u h 1 (i + j) := by
        have x1 : u h 1 (k + k) + 1 = u h 1 k + u h 1 k := by simp only [u]; push_cast; ring
        have x2 : u h 1 (i + j) + 1 = u h 1 i + u h 1 j := by simp only [u]; push_cast; ring
        exact add_right_cancel (x1.trans ((e1.trans (one_mul _)).trans x2.symm))
      have := u_inj hh (by omega) (by omega) e2
      have hik : i = k := by omega
      subst hik; simp
    · exact absurd (by rw [e1]; ring) (four_ne hh hk hk hi' hj)

/-- `T a b`: two different points with at least two common neighbours. -/
def T (a b : ZMod (h * (1 * h + 2))) : Prop := a ≠ b ∧ 2 ≤ ((graph h 1).commonNeighbors a b).ncard

lemma T_map (φ : graph h 1 ≃g graph h 1) {a b : ZMod (h * (1 * h + 2))} (t : T a b) : T (φ a) (φ b) :=
  ⟨fun e => t.1 (φ.injective e), by rw [card_map]; exact t.2⟩

/-- The four differences. -/
lemma T_diff (hh : 3 ≤ h) {a b : ZMod (h * (1 * h + 2))} (t : T a b) :
    (b - a = (h : ZMod (h * (1 * h + 2))) ∨ b - a = -(h : ZMod (h * (1 * h + 2)))) ∨
    (b - a = ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) ∨ b - a = -((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2)))) := by
  by_cases hr : res h 1 a = res h 1 b
  · left
    obtain ⟨x, hx⟩ : ((graph h 1).commonNeighbors a b).Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero ?_
      have := t.2
      omega
    rw [mem_commonNeighbors] at hx
    obtain ⟨i, hi, e1⟩ := (adj_iff hh).1 hx.1
    obtain ⟨j, hj, e2⟩ := (adj_iff hh).1 hx.2
    have key : b - a = (x - a) - (x - b) := by ring
    have hr' : res h 1 (x - a) = res h 1 (x - b) := by rw [map_sub, map_sub, hr]
    have h11 : (1 : ZMod h) ≠ -1 := by
      intro e; exact two_ne hh (by linear_combination e)
    have hu : ∀ i ≤ 1, u h 1 i = 1 ∨ u h 1 i = 1 + (h : ZMod (h * (1 * h + 2))) := by
      intro i hi
      interval_cases i
      · left; simp [u]
      · right; simp [u]
    have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm t.1)
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] at hr' key
    · rcases hu i hi with h1 | h1 <;> rcases hu j hj with h2 | h2 <;> rw [h1, h2] at key
      · exact absurd (by rw [key]; ring) hne
      · right; rw [key]; ring
      · left; rw [key]; ring
      · exact absurd (by rw [key]; ring) hne
    · rw [map_neg, res_u, res_u] at hr'; exact absurd hr' h11
    · rw [map_neg, res_u, res_u] at hr'; exact absurd hr'.symm h11
    · rcases hu i hi with h1 | h1 <;> rcases hu j hj with h2 | h2 <;> rw [h1, h2] at key
      · exact absurd (by rw [key]; ring) hne
      · left; rw [key]; ring
      · right; rw [key]; ring
      · exact absurd (by rw [key]; ring) hne
  · right
    exact diff_of_card hh hr t.2

lemma p_ne (hh : 3 ≤ h) : ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) ≠ 0 := by
  intro e
  have := congrArg (res h 1) e
  rw [res_p, map_zero] at this
  exact two_ne hh this

lemma T_p (hh : 3 ≤ h) (a : ZMod (h * (1 * h + 2))) : T a (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2)))) :=
  ⟨fun e => p_ne hh (left_eq_add.1 e), card_label hh a⟩

/-- The two points `a ± (h + 2)` do not have exactly one common neighbour. -/
lemma opp_ne_one (hh : 3 ≤ h) (a : ZMod (h * (1 * h + 2))) :
    ((graph h 1).commonNeighbors a
      (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))))).ncard ≠ 1 := by
  intro H
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 H
  set p := ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) with hp
  have mx : x ∈ (graph h 1).commonNeighbors a (a + p + p) := by rw [hx]; rfl
  rw [mem_commonNeighbors] at mx
  have my : a + p + p + a - x ∈ (graph h 1).commonNeighbors a (a + p + p) := by
    rw [mem_commonNeighbors]
    obtain ⟨i, hi, e1⟩ := (adj_iff hh).1 mx.1
    obtain ⟨j, hj, e2⟩ := (adj_iff hh).1 mx.2
    refine ⟨(adj_iff hh).2 ⟨j, hj, ?_⟩, (adj_iff hh).2 ⟨i, hi, ?_⟩⟩
    · rcases e2 with e2 | e2
      · right; linear_combination -e2
      · left; linear_combination -e2
    · rcases e1 with e1 | e1
      · right; linear_combination -e1
      · left; linear_combination -e1
  rw [hx, Set.mem_singleton_iff] at my
  obtain ⟨i, hi, e1⟩ := (adj_iff hh).1 mx.1
  rcases e1 with e1 | e1
  · have e3 : (2 : ZMod (h * (1 * h + 2))) * (p - u h 1 i) = 0 := by rw [← e1]; linear_combination my
    have e4 := congrArg (res h 1) e3
    rw [map_mul, map_sub, res_u, hp, res_p, map_zero, map_ofNat] at e4
    exact two_ne hh (by linear_combination e4)
  · have e3 : ((6 + 2 * (1 + i) * h : ℕ) : ZMod (h * (1 * h + 2))) = 0 := by
      have : (2 : ZMod (h * (1 * h + 2))) * (p + u h 1 i) = 0 := by
        rw [← neg_eq_iff_eq_neg.2 e1]; linear_combination my
      rw [← this, hp]; simp only [u]; push_cast; ring
    rw [ZMod.natCast_eq_zero_iff] at e3
    have h6 : h ∣ 6 := by
      have h1 : h ∣ 6 + 2 * (1 + i) * h := (Dvd.intro _ rfl : h ∣ h * (1 * h + 2)).trans e3
      exact (Nat.dvd_add_left (Dvd.intro_left _ rfl)).1 h1
    have := Nat.le_of_dvd (by norm_num) h6
    interval_cases h <;> interval_cases i <;> omega

/-- Consecutive steps of an automorphism along a line of difference `h + 2` agree. -/
lemma straight (hh : 3 ≤ h) (φ : graph h 1 ≃g graph h 1) (a : ZMod (h * (1 * h + 2))) :
    φ (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))))
        - φ (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))))
      = φ (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2)))) - φ a := by
  have t1 := T_diff hh (T_map φ (T_p hh a))
  have t2 := T_diff hh (T_map φ (T_p hh (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))))))
  have hne := opp_ne_one hh a
  rw [← card_map φ] at hne
  have hdis : φ (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2)))) ≠ φ a := by
    intro e
    have e1 := φ.injective e
    have e2 : ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) = 0 := by
      linear_combination e1
    have e3 : ((2 * (1 * h + 2) : ℕ) : ZMod (h * (1 * h + 2))) = 0 := by rw [← e2]; push_cast; ring
    rw [ZMod.natCast_eq_zero_iff] at e3
    have := Nat.le_of_dvd (by omega) e3
    nlinarith
  set x := φ a
  set y := φ (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))))
  set z := φ (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))))
  have p0 : ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) = h + 2 := by push_cast; ring
  have u0 : u h 1 0 = 1 := by simp [u]
  have u1 : u h 1 1 = 1 + (h : ZMod (h * (1 * h + 2))) := by simp [u]
  rw [p0] at t1 t2
  -- if the difference of `z` and `x` is `± 2 u_k` there is exactly one common neighbour
  have bad : ∀ k ≤ 1, z - x = u h 1 k + u h 1 k ∨ z - x = -(u h 1 k + u h 1 k) → False := by
    rintro k hk (e | e)
    · apply hne
      rw [show z = x + (u h 1 k + u h 1 k) by rw [← e]; ring]
      exact single hh hk x
    · apply hne
      rw [commonNeighbors_symm, show x = z + (u h 1 k + u h 1 k) by linear_combination -e]
      exact single hh hk z
  have b0 := bad 0 (by norm_num)
  have b1 := bad 1 le_rfl
  rw [u0] at b0
  rw [u1] at b1
  have hz : z - x = (z - y) + (y - x) := by ring
  rcases t1 with (t1 | t1) | (t1 | t1) <;> rcases t2 with (t2 | t2) | (t2 | t2) <;> rw [t1, t2] at hz
  · rw [t1, t2]
  · exact absurd (sub_eq_zero.1 (by rw [hz]; ring)) hdis
  · exact (b1 (Or.inl (by rw [hz]; ring))).elim
  · exact (b0 (Or.inr (by rw [hz]; ring))).elim
  · exact absurd (sub_eq_zero.1 (by rw [hz]; ring)) hdis
  · rw [t1, t2]
  · exact (b0 (Or.inl (by rw [hz]; ring))).elim
  · exact (b1 (Or.inr (by rw [hz]; ring))).elim
  · exact (b1 (Or.inl (by rw [hz]; ring))).elim
  · exact (b0 (Or.inl (by rw [hz]; ring))).elim
  · rw [t1, t2]
  · exact absurd (sub_eq_zero.1 (by rw [hz]; ring)) hdis
  · exact (b0 (Or.inr (by rw [hz]; ring))).elim
  · exact (b1 (Or.inr (by rw [hz]; ring))).elim
  · exact absurd (sub_eq_zero.1 (by rw [hz]; ring)) hdis
  · rw [t1, t2]

lemma along (hh : 3 ≤ h) (φ : graph h 1 ≃g graph h 1) (a : ZMod (h * (1 * h + 2))) (n : ℕ) :
    φ (a + n * ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2)))) =
      φ a + n * (φ (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2)))) - φ a) ∧
    φ (a + (n + 1 : ℕ) * ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2)))) =
      φ a + (n + 1 : ℕ) * (φ (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2)))) - φ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have s := straight hh φ (a + n * ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))))
    rw [show a + n * ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2)))
        = a + (n + 1 : ℕ) * ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) by push_cast; ring,
      show a + (n + 1 : ℕ) * ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2)))
        = a + (n + 1 + 1 : ℕ) * ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) by push_cast; ring, ih.1, ih.2] at s
    rw [sub_eq_iff_eq_add.1 s]; push_cast; ring

lemma label_step_one (hh : 3 ≤ h) (φ : graph h 1 ≃g graph h 1) (a : ZMod (h * (1 * h + 2))) :
    label h 1 (φ a) = label h 1 (φ (a + ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))))) := by
  rcases T_diff hh (T_map φ (T_p hh a)) with e | e
  · exfalso
    have s := (along hh φ a h).1
    have hp0 : (h : ZMod (h * (1 * h + 2))) * ((1 * h + 2 : ℕ) : ZMod (h * (1 * h + 2))) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_self]
    rw [hp0, add_zero, left_eq_add] at s
    have hh0 : ((h * h : ℕ) : ZMod (h * (1 * h + 2))) = 0 := by
      push_cast
      rcases e with e | e <;> rw [e] at s
      · exact s
      · linear_combination -s
    rw [ZMod.natCast_eq_zero_iff] at hh0
    have := Nat.le_of_dvd (by positivity) hh0
    nlinarith
  · exact label_eq_of_diff e

lemma label_map_one (hh : 3 ≤ h) (φ : graph h 1 ≃g graph h 1) {a b : ZMod (h * (1 * h + 2))}
    (e : label h 1 a = label h 1 b) : label h 1 (φ a) = label h 1 (φ b) := by
  have := neZero (m := 1) hh
  obtain ⟨n, rfl⟩ := exists_mul _ e
  clear e
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, label_step_one hh φ]
    congr 2
    push_cast; ring

/-- **The rank two complex determines its labels.**  For `h ≥ 3` and `m ≥ 1` every automorphism of the circulant graph
on `h (m h + 2)` points with steps `±(1 + k h)`, `0 ≤ k ≤ m`, permutes the fibres of the projection to `ZMod (m h + 2)`. -/
theorem automorphism_preserves_labels (h m : ℕ) (hh : 3 ≤ h) (hm : 1 ≤ m) (φ : graph h m ≃g graph h m)
    (a b : ZMod (h * (m * h + 2))) : label h m (φ a) = label h m (φ b) ↔ label h m a = label h m b := by
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · obtain rfl : m = 1 := by omega
    refine ⟨fun e => ?_, label_map_one hh φ⟩
    simpa using label_map_one hh φ.symm e
  · refine ⟨fun e => ?_, label_map hh h2 φ⟩
    simpa using label_map hh h2 φ.symm e

/-- `h = 2`, `m = 1`: the swap of `0` and `2` is an automorphism of the graph on 8 points and breaks the fibre `{0, 4}`. -/
theorem fails_at_two : ∃ φ : circulantGraph (steps 2 1) ≃g circulantGraph (steps 2 1),
    ∃ a b : ZMod (2 * (1 * 2 + 2)), ZMod.castHom (Dvd.intro_left 2 rfl : (1 * 2 + 2) ∣ 2 * (1 * 2 + 2)) (ZMod (1 * 2 + 2)) a
        = ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod (1 * 2 + 2)) b ∧
      ZMod.castHom (Dvd.intro_left 2 rfl : (1 * 2 + 2) ∣ 2 * (1 * 2 + 2)) (ZMod (1 * 2 + 2)) (φ a)
        ≠ ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod (1 * 2 + 2)) (φ b) := by
  have hs : ∀ x : ZMod 8, x ∈ steps 2 1 ↔ x = 1 ∨ x = 3 := by
    intro x
    constructor
    · rintro ⟨k, hk, rfl⟩
      interval_cases k
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
  have hr : ∀ a b : ZMod 8, (Equiv.swap (0 : ZMod 8) 2 a ≠ Equiv.swap (0 : ZMod 8) 2 b ∧
      ((Equiv.swap (0 : ZMod 8) 2 a - Equiv.swap (0 : ZMod 8) 2 b = 1 ∨ Equiv.swap (0 : ZMod 8) 2 a - Equiv.swap (0 : ZMod 8) 2 b = 3) ∨
       (Equiv.swap (0 : ZMod 8) 2 b - Equiv.swap (0 : ZMod 8) 2 a = 1 ∨ Equiv.swap (0 : ZMod 8) 2 b - Equiv.swap (0 : ZMod 8) 2 a = 3))) ↔
      (a ≠ b ∧ ((a - b = 1 ∨ a - b = 3) ∨ (b - a = 1 ∨ b - a = 3))) := by decide
  have hr' : ∀ a b : ZMod 8, (circulantGraph (steps 2 1)).Adj (Equiv.swap (0 : ZMod 8) 2 a) (Equiv.swap (0 : ZMod 8) 2 b) ↔
      (circulantGraph (steps 2 1)).Adj a b := by
    intro a b
    rw [circulantGraph_adj, circulantGraph_adj]
    have := hr a b
    rw [← hs, ← hs, ← hs, ← hs] at this
    exact this
  exact ⟨⟨Equiv.swap (0 : ZMod 8) 2, fun {a b} => hr' a b⟩, (0 : ZMod 8), (4 : ZMod 8), by decide, by
    change ZMod.castHom _ (ZMod 4) (Equiv.swap (0 : ZMod 8) 2 0) ≠ ZMod.castHom _ (ZMod 4) (Equiv.swap (0 : ZMod 8) 2 4)
    decide⟩

end RankTwoProjection

end ModRankTwoProjection

section ModW2

/-! # The rank two Fuss parking complex determines its labels -/

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section RankTwo

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- One simple root of each colour, and no other. -/
def Two (i0 : Bool → Q.B) : Prop := ∀ d j, Q.chi.colour j = d ↔ j = i0 d

variable {Q m} {i0 : Bool → Q.B} (h2 : Two Q i0)
include h2

theorem col0 (d : Bool) : Q.chi.colour (i0 d) = d := (h2 d _).2 rfl

theorem all_two (j : Q.B) : ∀ d, j = i0 d ∨ j = i0 (!d) := by
  intro d
  by_cases h : Q.chi.colour j = d
  · exact Or.inl ((h2 d j).1 h)
  · refine Or.inr ((h2 (!d) j).1 ?_)
    cases d <;> cases hc : Q.chi.colour j <;> simp_all

theorem ext_two (d : Bool) {x y : Q.B →₀ ℝ} (h : x (i0 d) = y (i0 d)) (h' : x (i0 (!d)) = y (i0 (!d))) : x = y := by
  ext j
  rcases all_two h2 j d with rfl | rfl
  · exact h
  · exact h'

/-- A positive root without the coordinate of the colour `d` is the simple root of the other colour. -/
theorem root_zero {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : b (i0 d) = 0) : b = simpleRoot (i0 (!d)) := by
  have hne : i0 (!d) ≠ i0 d := fun h => by have := col0 h2 d; rw [← h, col0 h2] at this; cases d <;> simp at this
  have e : b = b (i0 (!d)) • simpleRoot (i0 (!d)) := by
    refine ext_two h2 d ?_ ?_
    · rw [h, Finsupp.smul_apply, simple_ne Q hne, smul_zero]
    · rw [Finsupp.smul_apply, simple_self Q, smul_eq_mul, mul_one]
  have h1 : bf Q b b = 1 := F73.RootApi.form_root_self Q.cs hb.1
  have h3 : bf Q (simpleRoot (i0 (!d))) (simpleRoot (i0 (!d))) = 1 := F73.RootApi.form_root_self Q.cs (simple_pos Q _).1
  rw [e, smul_bf, bf_smul, h3, mul_one] at h1
  have h4 : 0 ≤ b (i0 (!d)) := hb.2 _
  have h5 : b (i0 (!d)) = 1 := by nlinarith
  rw [e, h5, one_smul]

theorem lab_zero {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (h : pos Q d x = 0) : x = (simpleRoot (i0 d), 0) := by
  have h0 := (pos_zero Q m hx).1 h
  rcases hx with ⟨_, h1, _⟩ | ⟨_, i, hi, he⟩ | ⟨h1, _⟩
  · omega
  · rw [← (h2 d i).1 hi, ← he, ← h0]
  · omega

/-- One label at each position. -/
theorem pos_inj : ∀ (n : ℕ) (d : Bool) (x y : (Q.B →₀ ℝ) × ℕ), Lab Q m d x → Lab Q m d y → pos Q d x = n → pos Q d y = n → x = y := by
  intro n
  induction n with
  | zero => intro d x y hx hy h1 h3; rw [lab_zero h2 hx h1, lab_zero h2 hy h3]
  | succ n ih =>
    intro d x y hx hy h1 h3
    have hx0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m hx).2 h; omega
    have hy0 : y.2 ≠ 0 := fun h => by have := (pos_zero Q m hy).2 h; omega
    have e1 := pos_H Q m hx hx0
    have e2 := pos_H Q m hy hy0
    exact H_inj Q m hx hy (ih (!d) _ _ (H_mem Q m hx) (H_mem Q m hy) (by omega) (by omega))

theorem pos_ex : ∀ (n : ℕ) (d : Bool), n ≤ m * hh Q + 1 → ∃ x, Lab Q m d x ∧ pos Q d x = n := by
  intro n
  induction n with
  | zero => intro d _; exact ⟨(simpleRoot (i0 d), 0), zero_lab Q m (col0 h2 d), (pos_zero Q m (zero_lab Q m (col0 h2 d))).2 rfl⟩
  | succ n ih =>
    intro d hn
    obtain ⟨y, hy, hyn⟩ := ih (!d) (by omega)
    obtain ⟨h3, h4⟩ := Hi_spec Q m (d := d) hy
    refine ⟨_, h3, ?_⟩
    have h0 : (Hi Q m d y).2 ≠ 0 := by
      intro h0
      have h5 : y.2 = m + 1 := by rw [← h4]; unfold H; rw [ite_eq_left h0]
      have := pos_last Q m hy h5
      omega
    have := pos_H Q m h3 h0
    rw [h4] at this
    omega

/-- Compatibility is a congruence of the positions. -/
theorem rel_pos : ∀ (n : ℕ) (d : Bool) (x y : (Q.B →₀ ℝ) × ℕ), Lab Q m d x → Lab Q m d y → pos Q d x = n → n < pos Q d y →
    (Rel Q d x y ↔ ∃ r, pos Q d y = n + 1 + r * hh Q) := by
  intro n
  induction n with
  | zero =>
    intro d x y hx hy h1 h3
    obtain rfl := lab_zero h2 hx h1
    have hne : y ≠ (simpleRoot (i0 d), 0) := by rintro rfl; omega
    have hy0 : y.2 ≠ 0 := fun h => by have := (pos_zero Q m hy).2 h; omega
    have hc : Q.chi.colour (i0 (!d)) ≠ d := by rw [col0 h2]; cases d <;> simp
    have hpos : ∀ c, c ≠ 0 → pos Q d (simpleRoot (i0 (!d)), c) = 0 + 1 + (c - 1) * hh Q := fun c hc0 => by
      unfold pos
      dsimp only
      rw [ite_eq_right hc0, slc_fst Q hc]
    rw [rel_zero Q m (col0 h2 d) hy hne]
    constructor
    · intro h
      have := root_zero h2 (lab_pos Q m hy) h
      refine ⟨y.2 - 1, ?_⟩
      rw [← hpos y.2 hy0, ← this]
    · rintro ⟨r, hr⟩
      have hle := pos_le Q m hy
      have hh1 := hh_pos Q
      have hrm : r ≤ m := by
        by_contra hn
        have : (m + 1) * hh Q ≤ r * hh Q := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at this
        omega
      have hl : Lab Q m d (simpleRoot (i0 (!d)), r + 1) := by
        rcases Nat.lt_or_ge r m with h | h
        · exact Or.inl ⟨simple_pos Q _, by simp, by simpa using h⟩
        · exact Or.inr (Or.inr ⟨by simp; omega, _, hc, rfl⟩)
      have e := pos_inj h2 _ d y _ hy hl rfl (by rw [hpos _ (by omega), hr, Nat.add_sub_cancel])
      rw [e]
      exact simple_ne Q fun h => hc (by rw [h, col0 h2])
  | succ n ih =>
    intro d x y hx hy h1 h3
    have hx0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m hx).2 h; omega
    have hy0 : y.2 ≠ 0 := fun h => by have := (pos_zero Q m hy).2 h; omega
    have e1 := pos_H Q m hx hx0
    have e2 := pos_H Q m hy hy0
    rw [H_rel Q m hx hy (by rintro rfl; omega), ih (!d) _ _ (H_mem Q m hx) (H_mem Q m hy) (by omega) (by omega)]
    exact exists_congr fun r => by omega

/-- The product of the simple reflections of a colour is one simple reflection. -/
theorem prod_two (d : Bool) : Q.chi.prod d = Q.cs.simple (i0 d) := by
  unfold Bicolouring.prod
  have : (Finset.univ.filter fun i => Q.chi.colour i = d) = {i0 d} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton, h2 d j]
    simp
  exact (Finset.noncommProd_congr this (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)

omit h2 in
theorem prod_sq' (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 := F49.BaseApi.prod_mul_self16 Q.cs Q.chi d

omit h2 in
theorem grp_mul (u v : Q.G) (x : Q.B →₀ ℝ) : grp Q (u * v) x = grp Q u (grp Q v x) := F16.Glue.geometricRepresentation_mul_apply Q.cs u v x

omit h2 in
theorem grp_one (x : Q.B →₀ ℝ) : grp Q 1 x = x := F16.Glue.geometricRepresentation_one_apply Q.cs x

omit h2 in
theorem grp_faithful {u : Q.G} (h : ∀ x, grp Q u x = x) : u = 1 :=
  F16.Glue.geometricRepresentation_injective Q.cs (LinearMap.ext fun x => (h x).trans (grp_one x).symm)

/-- The reflection that fixes the weight at the position `n`. -/
noncomputable def An (Q : CoxFactor) (d : Bool) (n : ℕ) : Q.G := (Q.chi.prod d * Q.chi.prod (!d)) ^ n * Q.chi.prod (!d)

omit h2 in
theorem An_succ (d : Bool) (n : ℕ) : Q.chi.prod d * An Q (!d) n * Q.chi.prod d = An Q d (n + 1) := by
  unfold An
  rw [Bool.not_not]
  have key : ∀ n : ℕ, Q.chi.prod d * (Q.chi.prod (!d) * Q.chi.prod d) ^ n = (Q.chi.prod d * Q.chi.prod (!d)) ^ n * Q.chi.prod d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, pow_succ]; group
  rw [← mul_assoc, key, pow_succ]
  have h1 := prod_sq' (Q := Q) d
  have h3 := prod_sq' (Q := Q) (!d)
  calc _ = (Q.chi.prod d * Q.chi.prod (!d)) ^ n * (Q.chi.prod d * Q.chi.prod d) * Q.chi.prod d := by group
    _ = (Q.chi.prod d * Q.chi.prod (!d)) ^ n * Q.chi.prod d * (Q.chi.prod (!d) * Q.chi.prod (!d)) := by rw [h1, h3, mul_one, mul_one]
    _ = _ := by group

/-- One half-step reflects the weight. -/
theorem L_step {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (h0 : x.2 ≠ 0) :
    L Q (!d) (H Q m d x).1 = col Q d (L Q d x.1) ∨ L Q (!d) (H Q m d x).1 = -col Q d (L Q d x.1) := by
  rcases lab_cases Q m hx with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h3, rfl⟩ | ⟨b, c, hb, hf, h1, h3, rfl⟩
  · exact (h0 rfl).elim
  · rw [H_fst Q m hj h1]
    have e := L_col Q d (simpleRoot j)
    rw [col_simple Q (ne_iff.1 hj), L_neg, L_not, neg_neg] at e
    right
    rw [← e, L_not]
  · rw [H_ord Q m hf h1]
    exact Or.inl (L_col Q d b)

/-- The stabilizer of a weight. -/
theorem stab : ∀ (n : ℕ) (d : Bool) (x : (Q.B →₀ ℝ) × ℕ), Lab Q m d x → pos Q d x = n → ∀ w : Q.G, grp Q w (L Q d x.1) = L Q d x.1 ↔ w = 1 ∨ w = An Q d n := by
  intro n
  induction n with
  | zero =>
    intro d x hx h w
    obtain rfl := lab_zero h2 hx h
    set v := L Q d (simpleRoot (i0 d)) with hv
    have hvg : ∀ g, bf Q g v = -(g (i0 d) / 2) := fun g => by rw [hv, L_simple, ite_eq_left (col0 h2 d)]
    have hne : i0 (!d) ≠ i0 d := fun h => by have := col0 h2 d; rw [← h, col0 h2] at this; cases d <;> simp at this
    have hs1 : col Q (!d) (simpleRoot (i0 (!d))) = -simpleRoot (i0 (!d)) := col_simple Q (col0 h2 _)
    have hs2 : col Q (!d) v = v := by
      have h1 : ∀ g, bf Q g (col Q (!d) v - v) = 0 := by
        intro g
        rw [sub_eq_add_neg, bf_add, bf_neg, ← bf_col, hvg, hvg, col_other Q (by rw [col0 h2]; cases d <;> simp)]
        ring
      have h3 := h1 (col Q (!d) v - v)
      by_contra hn
      exact (F16.Glue.geometricForm_pos Q.cs _ (sub_ne_zero.2 hn)).ne' h3
    have hvi : v (i0 d) ≠ 0 := by
      intro h0
      have h1 := hvg v
      rw [h0] at h1
      have hv0 : v ≠ 0 := by
        intro hv0
        have := hvg (simpleRoot (i0 d))
        rw [simple_self Q, hv0, show bf Q (simpleRoot (i0 d)) 0 = 0 from map_zero _] at this
        norm_num at this
      exact (F16.Glue.geometricForm_pos Q.cs _ hv0).ne' (h1.trans (by norm_num))
    -- an element that fixes `v` and the simple root is trivial
    have triv : ∀ u : Q.G, grp Q u v = v → grp Q u (simpleRoot (i0 (!d))) = simpleRoot (i0 (!d)) → u = 1 := by
      intro u h1 h3
      refine grp_faithful fun x => ?_
      have hxx : x = (x (i0 d) / v (i0 d)) • v + (x (i0 (!d)) - x (i0 d) / v (i0 d) * v (i0 (!d))) • simpleRoot (i0 (!d)) := by
        refine ext_two h2 d ?_ ?_
        · rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, simple_ne Q hne, smul_eq_mul, smul_eq_mul, mul_zero, _root_.add_zero, div_mul_cancel₀ _ hvi]
        · rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, simple_self Q, smul_eq_mul, smul_eq_mul]; ring
      conv_lhs => rw [hxx]
      rw [map_add, map_smul, map_smul, h1, h3, ← hxx]
    have hAn : An Q d 0 = Q.chi.prod (!d) := by unfold An; rw [pow_zero, one_mul]
    rw [hAn]
    change grp Q w v = v ↔ _
    constructor
    · intro hw
      set r := grp Q w (simpleRoot (i0 (!d))) with hr
      have h3 : r (i0 d) = 0 := by
        have h4 := hvg r
        have h5 := hvg (simpleRoot (i0 (!d)))
        rw [simple_ne Q hne] at h5
        have h6 : bf Q r v = bf Q (simpleRoot (i0 (!d))) v := by conv_lhs => rw [hr, ← hw]; exact bf_grp Q w _ _
        rw [h6, h5] at h4
        linarith
      rcases sign_root Q (root_grp Q w (simple_pos Q (i0 (!d))).1) with hp | hp
      · exact Or.inl (triv w hw (root_zero h2 hp h3))
      · right
        have h4 : -r = simpleRoot (i0 (!d)) := root_zero h2 hp (by rw [Finsupp.neg_apply]; exact neg_eq_zero.2 h3)
        have h5 := triv (Q.chi.prod (!d) * w) (by rw [grp_mul, hw]; exact hs2) (by
          rw [grp_mul]
          change col Q (!d) r = _
          rw [show r = -simpleRoot (i0 (!d)) by rw [← h4, neg_neg], map_neg, hs1, neg_neg])
        have h6 := prod_sq' (Q := Q) (!d)
        calc w = Q.chi.prod (!d) * Q.chi.prod (!d) * w := by rw [h6, one_mul]
          _ = _ := by rw [mul_assoc, h5, mul_one]
    · rintro (rfl | rfl)
      · exact grp_one _
      · exact hs2
  | succ n ih =>
    intro d x hx h w
    have hx0 : x.2 ≠ 0 := fun h' => by have := (pos_zero Q m hx).2 h'; omega
    have e1 := pos_H Q m hx hx0
    have key := ih (!d) _ (H_mem Q m hx) (by omega) (Q.chi.prod d * w * Q.chi.prod d)
    have key : grp Q (Q.chi.prod d * w * Q.chi.prod d) (col Q d (L Q d x.1)) = col Q d (L Q d x.1) ↔ Q.chi.prod d * w * Q.chi.prod d = 1 ∨ Q.chi.prod d * w * Q.chi.prod d = An Q (!d) n := by
      rw [← key]
      rcases L_step h2 hx hx0 with h | h
      · rw [h]
      · rw [h, map_neg, neg_inj]
    have hcc : ∀ y, col Q d (col Q d y) = y := col_col Q d
    have h3 : grp Q (Q.chi.prod d * w * Q.chi.prod d) (col Q d (L Q d x.1)) = col Q d (L Q d x.1) ↔ grp Q w (L Q d x.1) = L Q d x.1 := by
      rw [grp_mul, grp_mul]
      change col Q d (grp Q w (col Q d (col Q d (L Q d x.1)))) = col Q d (L Q d x.1) ↔ _
      rw [hcc]
      constructor
      · intro h4
        have := congrArg (col Q d) h4
        rwa [hcc, hcc] at this
      · intro h4; rw [h4]
    have hs := prod_sq' (Q := Q) d
    rw [← h3, key, ← An_succ]
    refine or_congr ⟨fun h4 => ?_, fun h4 => ?_⟩ ⟨fun h4 => ?_, fun h4 => ?_⟩
    · calc w = (Q.chi.prod d * Q.chi.prod d) * w * (Q.chi.prod d * Q.chi.prod d) := by rw [hs, one_mul, mul_one]
        _ = Q.chi.prod d * (Q.chi.prod d * w * Q.chi.prod d) * Q.chi.prod d := by group
        _ = 1 := by rw [h4, mul_one, hs]
    · rw [h4, mul_one, hs]
    · calc w = (Q.chi.prod d * Q.chi.prod d) * w * (Q.chi.prod d * Q.chi.prod d) := by rw [hs, one_mul, mul_one]
        _ = Q.chi.prod d * (Q.chi.prod d * w * Q.chi.prod d) * Q.chi.prod d := by group
        _ = _ := by rw [h4]
    · rw [h4]
      calc _ = (Q.chi.prod d * Q.chi.prod d) * An Q (!d) n * (Q.chi.prod d * Q.chi.prod d) := by group
        _ = _ := by rw [hs, one_mul, mul_one]

end RankTwo

end QGFlats

end ModW2

section ModW3

/-! # The rank two Fuss parking complex is the circulant graph; its automorphisms keep the labels -/

namespace QGFlats

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

/-- Each simplicial automorphism of `CPF^(m)(W)` maps two
vertices over one label to two vertices over one label, and two vertices over different labels to two vertices over different labels. -/
def UNIT_W2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → 3 ≤ χ.order → ∀ φ : FussVtx B → FussVtx B, F18.IsSimpAut (cpfM cs χ m) φ →
      ∀ v ∈ verts (cpfM cs χ m), ∀ w ∈ verts (cpfM cs χ m),
        ((φ v).root = (φ w).root ∧ (φ v).colour = (φ w).colour) ↔ (v.root = w.root ∧ v.colour = w.colour)

/-- Division with remainder is unique. -/
theorem div_uniq {p j t l k : ℕ} (hj : j < p) (ht : t < p) (h : j + p * l = t + p * k) : j = t ∧ l = k := by
  have h1 : j = t := by
    have := congrArg (· % p) h
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt ht] using this
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

theorem cast_cases {N a b : ℕ} (ha : a < N) (hb : b < 2 * N) (h : ((a : ℕ) : ZMod N) = ((b : ℕ) : ZMod N)) : b = a ∨ b = a + N := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  have h1 : a % N = b % N := h
  rw [Nat.mod_eq_of_lt ha] at h1
  rcases Nat.lt_or_ge b N with h3 | h3
  · left; rw [Nat.mod_eq_of_lt h3] at h1; exact h1.symm
  · right
    rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h1
    omega

open RankTwoProjection in
/-- The adjacency in coordinates. -/
theorem arith {h m : ℕ} (hh : 3 ≤ h) {i j k l : ℕ} (hi : i < m * h + 2) (hj : j < m * h + 2) (hk : k < h) (hl : l < h) (hij : i < j) :
    ((∃ r, j = i + 1 + r * h) ∧ (k = l ∨ (k + i) ≡ (l + j) [MOD h])) ↔
      ∃ q ≤ m, (((j + (m * h + 2) * l : ℕ) : ZMod (h * (m * h + 2))) - ((i + (m * h + 2) * k : ℕ) : ZMod (h * (m * h + 2))) = u h m q ∨
        ((j + (m * h + 2) * l : ℕ) : ZMod (h * (m * h + 2))) - ((i + (m * h + 2) * k : ℕ) : ZMod (h * (m * h + 2))) = -u h m q) := by
  set p := m * h + 2 with hp
  have hN : ((h * p : ℕ) : ZMod (h * p)) = 0 := ZMod.natCast_self _
  have bound : ∀ {a c : ℕ}, a < p → c < h → a + p * c < h * p := by
    intro a c ha hc
    calc a + p * c < p + p * c := by omega
      _ = p * (c + 1) := by ring
      _ ≤ p * h := Nat.mul_le_mul_left _ hc
      _ = h * p := Nat.mul_comm _ _
  have hub : ∀ q, q ≤ m → 1 + q * h < p := fun q hq => by
    have := Nat.mul_le_mul_right h hq
    omega
  have hpN : p ≤ h * p := by nlinarith
  constructor
  · rintro ⟨⟨r, rfl⟩, hc⟩
    have hrm : r ≤ m := by
      by_contra hn
      have : (m + 1) * h ≤ r * h := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this
      omega
    rcases hc with rfl | hc
    · refine ⟨r, hrm, Or.inl ?_⟩
      unfold u
      push_cast
      ring
    · refine ⟨m - r, by omega, Or.inr ?_⟩
      have hkl : k = l + 1 ∨ (k = 0 ∧ l + 1 = h) := by
        have h1 : k ≡ l + 1 [MOD h] := by
          have h3 : k + i ≡ (l + 1) + i [MOD h] := by
            refine hc.trans ?_
            rw [show l + (i + 1 + r * h) = (l + 1 + i) + r * h by ring]
            exact Nat.ModEq.symm (by unfold Nat.ModEq; rw [Nat.add_mul_mod_self_right])
          exact Nat.ModEq.add_right_cancel' i h3
        rcases Nat.lt_or_ge (l + 1) h with h3 | h3
        · left; exact Nat.ModEq.eq_of_lt_of_lt h1 hk h3
        · right
          have h4 : l + 1 = h := by omega
          refine ⟨?_, h4⟩
          rw [h4] at h1
          have : k % h = h % h := h1
          rwa [Nat.mod_self, Nat.mod_eq_of_lt hk] at this
      have hmr : r * h + (m - r) * h = m * h := by rw [← Nat.add_mul]; congr 1; omega
      have key : (i + 1 + r * h + p * l) + (1 + (m - r) * h) = i + p * (l + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [eq_neg_iff_add_eq_zero]
      unfold u
      have e : (((i + 1 + r * h + p * l : ℕ) : ZMod (h * p)) + ((1 + (m - r) * h : ℕ) : ZMod (h * p))) = ((i + p * (l + 1) : ℕ) : ZMod (h * p)) := by
        rw [← Nat.cast_add, key]
      have e2 : ((i + p * (l + 1) : ℕ) : ZMod (h * p)) = ((i + p * k : ℕ) : ZMod (h * p)) := by
        rcases hkl with rfl | ⟨rfl, h3⟩
        · rfl
        · rw [h3, Nat.cast_add, Nat.mul_comm p h, hN]; simp
      calc _ = (((i + 1 + r * h + p * l : ℕ) : ZMod (h * p)) + ((1 + (m - r) * h : ℕ) : ZMod (h * p))) - ((i + p * k : ℕ) : ZMod (h * p)) := by ring
        _ = 0 := by rw [e, e2, sub_self]
  · rintro ⟨q, hq, hz | hz⟩
    · -- a forward step
      have h1 : ((j + p * l : ℕ) : ZMod (h * p)) = ((i + p * k + (1 + q * h) : ℕ) : ZMod (h * p)) := by
        rw [sub_eq_iff_eq_add] at hz
        rw [hz]; unfold u; push_cast; simp only [hp]; push_cast; ring
      have hb := hub q hq
      have b1 := bound hj hl
      have b2 := bound hi hk
      rcases Nat.lt_or_ge (i + (1 + q * h)) p with hs | hs
      · rcases cast_cases b1 (by omega) h1 with h3 | h3
        · obtain ⟨e1, e2⟩ := div_uniq hj hs (show j + p * l = i + (1 + q * h) + p * k by omega)
          exact ⟨⟨q, by omega⟩, Or.inl e2.symm⟩
        · obtain ⟨e1, e2⟩ := div_uniq hj hs (show j + p * (l + h) = i + (1 + q * h) + p * k by rw [Nat.mul_add, Nat.mul_comm p h]; omega)
          omega
      · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hs
        rcases cast_cases b1 (by omega) h1 with h3 | h3
        · obtain ⟨e1, e2⟩ := div_uniq hj (show t < p by omega) (show j + p * l = t + p * (k + 1) by rw [Nat.mul_add, mul_one]; omega)
          omega
        · obtain ⟨e1, e2⟩ := div_uniq hj (show t < p by omega) (show j + p * (l + h) = t + p * (k + 1) by rw [Nat.mul_add, Nat.mul_add, mul_one, Nat.mul_comm p h]; omega)
          omega
    · -- a backward step
      have h1 : ((i + p * k : ℕ) : ZMod (h * p)) = ((j + p * l + (1 + q * h) : ℕ) : ZMod (h * p)) := by
        rw [sub_eq_iff_eq_add] at hz
        have : ((j + p * l + (1 + q * h) : ℕ) : ZMod (h * p)) = ((j + p * l : ℕ) : ZMod (h * p)) + u h m q := by unfold u; push_cast; ring
        rw [this, hz]; ring
      have hb := hub q hq
      have b1 := bound hj hl
      have b2 := bound hi hk
      have hmr : q * h + (m - q) * h = m * h := by rw [← Nat.add_mul]; congr 1; omega
      rcases Nat.lt_or_ge (j + (1 + q * h)) p with hs | hs
      · rcases cast_cases b2 (by omega) h1 with h3 | h3
        · obtain ⟨e1, e2⟩ := div_uniq hi hs (show i + p * k = j + (1 + q * h) + p * l by omega)
          omega
        · obtain ⟨e1, e2⟩ := div_uniq hi hs (show i + p * (k + h) = j + (1 + q * h) + p * l by rw [Nat.mul_add, Nat.mul_comm p h]; omega)
          omega
      · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hs
        have fin : i = t → (k = l + 1 ∨ k + h = l + 1) → (∃ r, j = i + 1 + r * h) ∧ (k = l ∨ (k + i) ≡ (l + j) [MOD h]) := by
          intro e1 e2
          have e3 : j = i + 1 + (m - q) * h := by omega
          refine ⟨⟨m - q, e3⟩, Or.inr ?_⟩
          rw [e3, show l + (i + 1 + (m - q) * h) = (l + 1 + i) + (m - q) * h by ring]
          unfold Nat.ModEq
          rw [Nat.add_mul_mod_self_right]
          rcases e2 with e2 | e2
          · rw [e2]
          · rw [← e2, show k + h + i = k + i + h by ring, Nat.add_mod_right]
        rcases cast_cases b2 (by omega) h1 with h3 | h3
        · obtain ⟨e1, e2⟩ := div_uniq hi (show t < p by omega) (show i + p * k = t + p * (l + 1) by rw [Nat.mul_add, mul_one]; omega)
          exact fin e1 (Or.inl e2)
        · obtain ⟨e1, e2⟩ := div_uniq hi (show t < p by omega) (show i + p * (k + h) = t + p * (l + 1) by rw [Nat.mul_add, Nat.mul_add, mul_one, Nat.mul_comm p h]; omega)
          exact fin e1 (Or.inr e2)

end QGFlats

end ModW3

section ModW4

/-! # The vertices in coordinates, and the theorem in rank two -/

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Coord

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- The rotation of the plane. -/
noncomputable def rr (Q : CoxFactor) : Q.G := Q.chi.prod true * Q.chi.prod false

theorem conj_rr (k : ℤ) : Q.chi.prod false * rr Q ^ k = rr Q ^ (-k) * Q.chi.prod false := by
  have h1 := prod_sq' (Q := Q) true
  have h3 := prod_sq' (Q := Q) false
  have e1 : Q.chi.prod false * rr Q * (Q.chi.prod false)⁻¹ = (rr Q)⁻¹ := by
    have i1 : (Q.chi.prod true)⁻¹ = Q.chi.prod true := inv_eq_of_mul_eq_one_left h1
    have i3 : (Q.chi.prod false)⁻¹ = Q.chi.prod false := inv_eq_of_mul_eq_one_left h3
    unfold rr
    rw [mul_inv_rev, i1, i3, mul_assoc, mul_assoc, h3, mul_one]
  have e2 : Q.chi.prod false * rr Q ^ k * (Q.chi.prod false)⁻¹ = rr Q ^ (-k) := by
    rw [← conj_zpow, e1, inv_zpow, zpow_neg]
  rw [← e2]; group

variable {Q m} {i0 : Bool → Q.B} (h2 : Two Q i0)

include h2 in
theorem elems (w : Q.G) : ∃ k : ℤ, w = rr Q ^ k ∨ w = rr Q ^ k * Q.chi.prod false := by
  have h3 := prod_sq' (Q := Q) false
  have hb : ∀ u : Q.G, (∃ k : ℤ, u = rr Q ^ k ∨ u = rr Q ^ k * Q.chi.prod false) → ∃ k : ℤ, Q.chi.prod false * u = rr Q ^ k ∨ Q.chi.prod false * u = rr Q ^ k * Q.chi.prod false := by
    rintro u ⟨k, rfl | rfl⟩
    · exact ⟨-k, Or.inr (conj_rr Q k)⟩
    · exact ⟨-k, Or.inl (by rw [← mul_assoc, conj_rr, mul_assoc, h3, mul_one])⟩
  have hr : ∀ u : Q.G, (∃ k : ℤ, u = rr Q ^ k ∨ u = rr Q ^ k * Q.chi.prod false) → ∃ k : ℤ, rr Q * u = rr Q ^ k ∨ rr Q * u = rr Q ^ k * Q.chi.prod false := by
    rintro u ⟨k, rfl | rfl⟩
    · exact ⟨1 + k, Or.inl (by rw [zpow_add, zpow_one])⟩
    · exact ⟨1 + k, Or.inr (by rw [zpow_add, zpow_one, mul_assoc])⟩
  induction w using Q.cs.simple_induction_left with
  | one => exact ⟨0, Or.inl (zpow_zero _).symm⟩
  | mul_simple_left w i ih =>
    rcases all_two h2 i false with h | h
    · rw [h, ← prod_two h2]; exact hb w ih
    · rw [h, ← prod_two h2]
      have : Q.chi.prod (!false) * w = rr Q * (Q.chi.prod false * w) := by unfold rr; rw [mul_assoc, ← mul_assoc (Q.chi.prod false), h3, one_mul]; rfl
      rw [this]
      exact hr _ (hb w ih)

theorem not_refl (hh3 : 3 ≤ hh Q) (k l : ℤ) : rr Q ^ k ≠ rr Q ^ l * Q.chi.prod false := by
  intro h
  have hb : Q.chi.prod false = rr Q ^ (k - l) := by rw [show k - l = -l + k by ring, zpow_add, h]; group
  have h1 := conj_rr Q 1
  rw [hb, ← zpow_add, ← zpow_add] at h1
  have h3 : rr Q ^ (2 : ℤ) = 1 := by
    have : rr Q ^ (2 : ℤ) = rr Q ^ (k - l + 1) * (rr Q ^ (-1 + (k - l)))⁻¹ := by rw [← zpow_neg, ← zpow_add]; congr 1; ring
    rw [this, h1, mul_inv_cancel]
  have h4 : orderOf (rr Q) ∣ 2 := orderOf_dvd_of_pow_eq_one (by exact_mod_cast h3)
  have h5 : orderOf (rr Q) = hh Q := rfl
  rw [h5] at h4
  have := Nat.le_of_dvd (by norm_num) h4
  omega

include h2 in
/-- The stabilizer of the point of a label. -/
theorem stabY {a : (Q.B →₀ ℝ) × ℕ} (hm : 1 ≤ m) (ha : a ∈ labelsM Q.cs m) (w : Q.G) :
    grp Q w (Yk Q m 0 a) = Yk Q m 0 a ↔ w = 1 ∨ w = rr Q ^ (pos Q true (code Q m a)) * Q.chi.prod false := by
  have hl := (lab_k Q m hm 0 ha).1
  have key := stab h2 _ true (code Q m a) hl rfl w
  change grp Q w ((-1 : ℝ) • vec Q m true (code Q m a)) = (-1 : ℝ) • vec Q m true (code Q m a) ↔ _
  change _ ↔ w = 1 ∨ w = An Q true _
  rw [← key]
  unfold vec
  split
  · rw [neg_one_smul, map_neg, neg_inj]
  · rw [neg_one_smul, neg_neg]

include h2 in
theorem ptY {a : (Q.B →₀ ℝ) × ℕ} (hm : 1 ≤ m) (ha : a ∈ labelsM Q.cs m) (w : Q.G) (k : ℤ) :
    grp Q w (Yk Q m 0 a) = grp Q (rr Q ^ k) (Yk Q m 0 a) ↔ w = rr Q ^ k ∨ w = rr Q ^ (k + pos Q true (code Q m a)) * Q.chi.prod false := by
  have h1 : grp Q w (Yk Q m 0 a) = grp Q (rr Q ^ k) (Yk Q m 0 a) ↔ grp Q ((rr Q ^ k)⁻¹ * w) (Yk Q m 0 a) = Yk Q m 0 a := by
    rw [grp_mul]
    constructor
    · intro h; rw [h, ← grp_mul, inv_mul_cancel, grp_one]
    · intro h
      have := congrArg (grp Q (rr Q ^ k)) h
      rwa [← grp_mul, mul_inv_cancel, grp_one] at this
  rw [h1, stabY h2 hm ha]
  refine or_congr ?_ ?_
  · rw [inv_mul_eq_one]; exact eq_comm
  · rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, zpow_add, zpow_natCast]

theorem vert_iff (hm : 1 ≤ m) (v : FussVtx Q.B) : v ∈ verts (cpfM Q.cs Q.chi m) ↔ (v.root, v.colour) ∈ labelsM Q.cs m ∧ ∃ w, v.pt = grp Q w (Yk Q m 0 (v.root, v.colour)) := by
  constructor
  · intro hv
    obtain ⟨s, hs, hvs⟩ : ∃ s ∈ cpfM Q.cs Q.chi m, v ∈ s := by
      unfold verts at hv
      have := (Finset.mem_filter.1 hv).2
      exact ⟨_, this, Finset.mem_singleton_self v⟩
    obtain ⟨f, hf, z, rfl⟩ := (sheet_k Q m hm 0 s).1 hs
    obtain ⟨h1, h3⟩ := (mem_sheet Q).1 hvs
    exact ⟨((face_k Q m hm 0 f).1 hf).1 _ h1, z, h3⟩
  · rintro ⟨h1, w, h3⟩
    have hf : {(v.root, v.colour)} ∈ gammaM Q.chi m := (face_k Q m hm 0 _).2 ⟨fun a ha => by rw [Finset.mem_singleton.1 ha]; exact h1, by
      rw [Finset.image_singleton]
      refine ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact (lab_k Q m hm 0 h1).1, fun x hx y hy hne => ?_⟩
      rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hne
      exact (hne rfl).elim⟩
    have hs := (sheet_k Q m hm 0 _).2 ⟨_, hf, w, rfl⟩
    have e : sheetFace Q (Yk Q m 0) w {(v.root, v.colour)} = {v} := by
      unfold sheetFace
      rw [Finset.image_singleton, ← h3]
    rw [e] at hs
    unfold verts
    exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, hs, Finset.mem_singleton_self v⟩, hs⟩

include h2 in
/-- The edges in coordinates. -/
theorem edge_iff (hm : 1 ≤ m) (hh3 : 3 ≤ hh Q) {v w : FussVtx Q.B} (hv : (v.root, v.colour) ∈ labelsM Q.cs m) (hw : (w.root, w.colour) ∈ labelsM Q.cs m) {k l : ℕ}
    (hvk : v.pt = grp Q (rr Q ^ (k : ℤ)) (Yk Q m 0 (v.root, v.colour))) (hwl : w.pt = grp Q (rr Q ^ (l : ℤ)) (Yk Q m 0 (w.root, w.colour)))
    (hlt : pos Q true (code Q m (v.root, v.colour)) < pos Q true (code Q m (w.root, w.colour))) :
    {v, w} ∈ cpfM Q.cs Q.chi m ↔ (∃ r, pos Q true (code Q m (w.root, w.colour)) = pos Q true (code Q m (v.root, v.colour)) + 1 + r * hh Q) ∧
      (k ≡ l [MOD hh Q] ∨ (k + pos Q true (code Q m (v.root, v.colour))) ≡ (l + pos Q true (code Q m (w.root, w.colour))) [MOD hh Q]) := by
  set a := (v.root, v.colour) with ha
  set b := (w.root, w.colour) with hb
  have la := (lab_k Q m hm 0 hv).1
  have lb := (lab_k Q m hm 0 hw).1
  have hrel := rel_pos h2 _ true (code Q m a) (code Q m b) la lb rfl hlt
  have hne : code Q m a ≠ code Q m b := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have ord : ∀ x y : ℕ, rr Q ^ (x : ℤ) = rr Q ^ (y : ℤ) ↔ x ≡ y [MOD hh Q] := fun x y => by
    rw [zpow_natCast, zpow_natCast, pow_eq_pow_iff_modEq]; rfl
  rw [← hrel]
  constructor
  · intro hs
    obtain ⟨f, hf, z, he⟩ := (sheet_k Q m hm 0 _).1 hs
    obtain ⟨v1, v2⟩ := (mem_sheet Q).1 (he ▸ Finset.mem_insert_self v {w})
    obtain ⟨w1, w2⟩ := (mem_sheet Q).1 (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hF := ((face_k Q m hm 0 f).1 hf).2
    refine ⟨hF.2 _ (Finset.mem_image_of_mem _ v1) _ (Finset.mem_image_of_mem _ w1) hne, ?_⟩
    have e1 := (ptY h2 hm hv z k).1 (v2.symm.trans hvk)
    have e2 := (ptY h2 hm hw z l).1 (w2.symm.trans hwl)
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · left; rw [← ord, ← e1, ← e2]
    · exact (not_refl hh3 _ _ (e1.symm.trans e2)).elim
    · exact (not_refl hh3 _ _ (e2.symm.trans e1)).elim
    · right
      rw [← ord]
      push_cast
      exact mul_right_cancel (e1.symm.trans e2)
  · rintro ⟨hr, hc⟩
    obtain ⟨z, z1, z2⟩ : ∃ z : Q.G, v.pt = grp Q z (Yk Q m 0 a) ∧ w.pt = grp Q z (Yk Q m 0 b) := by
      rcases hc with hc | hc
      · refine ⟨rr Q ^ (k : ℤ), hvk, ?_⟩
        rw [(ord k l).2 hc]; exact hwl
      · refine ⟨rr Q ^ ((k : ℤ) + (pos Q true (code Q m a) : ℕ)) * Q.chi.prod false, hvk.trans ((ptY h2 hm hv _ k).2 (Or.inr rfl)).symm, hwl.trans ((ptY h2 hm hw _ l).2 (Or.inr ?_)).symm⟩
        have := (ord _ _).2 hc
        push_cast at this
        rw [this]
    have hf : {a, b} ∈ gammaM Q.chi m := by
      refine (face_k Q m hm 0 _).2 ⟨fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hv
        · rw [Finset.mem_singleton.1 hx]; exact hw
      · rw [Finset.image_insert, Finset.image_singleton]
        refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact la
          · rw [Finset.mem_singleton.1 hx]; exact lb
        · rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
          · exact (hxy rfl).elim
          · rw [Finset.mem_singleton.1 hy]; exact hr
          · rw [Finset.mem_singleton.1 hx]; exact rel_symm Q hr
          · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact (hxy rfl).elim
    refine (sheet_k Q m hm 0 _).2 ⟨_, hf, z, ?_⟩
    unfold sheetFace
    rw [Finset.image_insert, Finset.image_singleton]
    have ev : v = ⟨a.1, a.2, grp Q z (Yk Q m 0 a)⟩ := by rw [← z1]
    have ew : w = ⟨b.1, b.2, grp Q z (Yk Q m 0 b)⟩ := by rw [← z2]
    rw [← ev, ← ew]

end Coord

end QGFlats

end ModW4

section ModW5

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- The theorem for a factor of rank two. -/
theorem w2 (Q : CoxFactor) {i0 : Bool → Q.B} (h2 : Two Q i0) (m : ℕ) (hm : 1 ≤ m) (hh3 : 3 ≤ hh Q) (φ : FussVtx Q.B → FussVtx Q.B) (hφ : IsSimpAut (cpfM Q.cs Q.chi m) φ) :
    ∀ v ∈ verts (cpfM Q.cs Q.chi m), ∀ w ∈ verts (cpfM Q.cs Q.chi m),
      ((φ v).root = (φ w).root ∧ (φ v).colour = (φ w).colour) ↔ (v.root = w.root ∧ v.colour = w.colour) := by
  set h := hh Q with hh
  set p := m * h + 2 with hp
  have hp0 : 0 < p := by omega
  have : NeZero (h * p) := ⟨by positivity⟩
  -- the labels
  have hex : ∀ i : ℕ, ∃ a : (Q.B →₀ ℝ) × ℕ, i < p → a ∈ labelsM Q.cs m ∧ pos Q true (code Q m a) = i := by
    intro i
    by_cases hi : i < p
    · obtain ⟨x, hx, hxi⟩ := pos_ex (m := m) h2 i true (show i ≤ m * h + 1 by omega)
      obtain ⟨e1, e2⟩ := lab_k' Q m hm 0 x hx
      exact ⟨_, fun _ => ⟨e1, by change pos Q true (ph Q m 0 _) = i; rw [e2, hxi]⟩⟩
    · exact ⟨(0, 0), fun h => (hi h).elim⟩
  choose L hL using hex
  have hLu : ∀ a ∈ labelsM Q.cs m, pos Q true (code Q m a) < p ∧ L (pos Q true (code Q m a)) = a := by
    intro a ha
    have la := (lab_k Q m hm 0 ha)
    have h1 : pos Q true (code Q m a) ≤ m * h + 1 := pos_le Q m la.1
    have h3 : pos Q true (code Q m a) < p := by omega
    obtain ⟨b1, b2⟩ := hL _ h3
    have lb := lab_k Q m hm 0 b1
    have e := pos_inj h2 _ true _ _ lb.1 la.1 b2 rfl
    exact ⟨h3, lb.2.symm.trans ((congrArg (ps Q m 0) e).trans la.2)⟩
  let X : ZMod (h * p) → FussVtx Q.B := fun z => ⟨(L (z.val % p)).1, (L (z.val % p)).2, grp Q (rr Q ^ ((z.val / p : ℕ) : ℤ)) (Yk Q m 0 (L (z.val % p)))⟩
  have hmod : ∀ z : ZMod (h * p), z.val % p < p := fun z => Nat.mod_lt _ hp0
  have hdiv : ∀ z : ZMod (h * p), z.val / p < h := fun z => Nat.div_lt_of_lt_mul (lt_of_lt_of_eq z.val_lt (Nat.mul_comm _ _))
  have hlab : ∀ z, ((X z).root, (X z).colour) = L (z.val % p) := fun z => rfl
  have hXv : ∀ z, X z ∈ verts (cpfM Q.cs Q.chi m) := fun z => (vert_iff hm _).2 ⟨(hL _ (hmod z)).1, _, rfl⟩
  have ord : ∀ x y : ℕ, rr Q ^ (x : ℤ) = rr Q ^ (y : ℤ) ↔ x ≡ y [MOD h] := fun x y => by
    rw [zpow_natCast, zpow_natCast, pow_eq_pow_iff_modEq]; rfl
  have hXl : ∀ z z', ((X z).root = (X z').root ∧ (X z).colour = (X z').colour) ↔ z.val % p = z'.val % p := by
    intro z z'
    constructor
    · rintro ⟨e1, e2⟩
      have e : L (z.val % p) = L (z'.val % p) := Prod.ext e1 e2
      rw [← (hL _ (hmod z)).2, e, (hL _ (hmod z')).2]
    · intro e
      have : L (z.val % p) = L (z'.val % p) := by rw [e]
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hXi : Function.Injective X := by
    intro z z' e
    have e1 := (hXl z z').1 ⟨congrArg FussVtx.root e, congrArg FussVtx.colour e⟩
    have e2 : grp Q (rr Q ^ ((z.val / p : ℕ) : ℤ)) (Yk Q m 0 (L (z.val % p))) = grp Q (rr Q ^ ((z'.val / p : ℕ) : ℤ)) (Yk Q m 0 (L (z.val % p))) := by
      have := congrArg FussVtx.pt e
      change grp Q _ (Yk Q m 0 (L (z.val % p))) = grp Q _ (Yk Q m 0 (L (z'.val % p))) at this
      rwa [← e1] at this
    have e3 : z.val / p = z'.val / p := by
      rcases (ptY h2 hm (hL _ (hmod z)).1 _ _).1 e2 with e3 | e3
      · exact Nat.ModEq.eq_of_lt_of_lt ((ord _ _).1 e3) (hdiv z) (hdiv z')
      · exact (not_refl hh3 _ _ e3).elim
    apply ZMod.val_injective
    rw [← Nat.mod_add_div z.val p, ← Nat.mod_add_div z'.val p, e1, e3]
  have hXs : ∀ v ∈ verts (cpfM Q.cs Q.chi m), ∃ z, X z = v := by
    intro v hv
    obtain ⟨h1, w, h3⟩ := (vert_iff hm v).1 hv
    obtain ⟨n1, n2⟩ := hLu _ h1
    set n := pos Q true (code Q m (v.root, v.colour)) with hn
    obtain ⟨k, hk⟩ : ∃ k : ℤ, grp Q w (Yk Q m 0 (v.root, v.colour)) = grp Q (rr Q ^ k) (Yk Q m 0 (v.root, v.colour)) := by
      obtain ⟨k, hk | hk⟩ := elems h2 w
      · exact ⟨k, by rw [hk]⟩
      · refine ⟨k - n, (ptY h2 hm h1 _ _).2 (Or.inr ?_)⟩
        rw [hk]; congr 2; ring
    have hhp : 0 < h := by omega
    obtain ⟨k', hk', hkk⟩ : ∃ k' : ℕ, k' < h ∧ rr Q ^ k = rr Q ^ (k' : ℤ) := by
      have h4 : (0 : ℤ) ≤ k % (h : ℤ) := Int.emod_nonneg _ (by omega)
      have h5 : k % (h : ℤ) < h := Int.emod_lt_of_pos _ (by omega)
      refine ⟨(k % (h : ℤ)).toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg h4]
      exact (zpow_mod_orderOf (rr Q) k).symm
    have hlt : n + p * k' < h * p := by
      calc n + p * k' < p + p * k' := by omega
        _ = p * (k' + 1) := by ring
        _ ≤ p * h := Nat.mul_le_mul_left _ hk'
        _ = h * p := Nat.mul_comm _ _
    refine ⟨((n + p * k' : ℕ) : ZMod (h * p)), ?_⟩
    have hval : ((n + p * k' : ℕ) : ZMod (h * p)).val = n + p * k' := ZMod.val_cast_of_lt hlt
    have q1 : (n + p * k') % p = n := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt n1]
    have q2 : (n + p * k') / p = k' := by rw [Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt n1, Nat.zero_add]
    change (⟨(L (_ % p)).1, (L (_ % p)).2, grp Q (rr Q ^ ((_ / p : ℕ) : ℤ)) (Yk Q m 0 (L (_ % p)))⟩ : FussVtx Q.B) = v
    rw [hval, q1, q2, n2, ← hkk, ← hk, ← h3]
  -- the label of the graph
  have hgl : ∀ z z' : ZMod (h * p), RankTwoProjection.label h m z = RankTwoProjection.label h m z' ↔ z.val % p = z'.val % p := by
    intro z z'
    have e : ∀ z : ZMod (h * p), RankTwoProjection.label h m z = ((z.val : ℕ) : ZMod p) := fun z => by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast _ _
    rw [e, e, ZMod.natCast_eq_natCast_iff]
    rfl
  have hval : ∀ z : ZMod (h * p), ((z.val % p + (m * h + 2) * (z.val / p) : ℕ) : ZMod (h * (m * h + 2))) = z := fun z => by
    rw [show z.val % p + (m * h + 2) * (z.val / p) = z.val from Nat.mod_add_div _ _]
    exact ZMod.natCast_zmod_val z
  have adj1 : ∀ z z' : ZMod (h * p), z.val % p < z'.val % p → ({X z, X z'} ∈ cpfM Q.cs Q.chi m ↔ (RankTwoProjection.graph h m).Adj z z') := by
    intro z z' hlt
    have b1 := hL _ (hmod z)
    have b2 := hL _ (hmod z')
    have e := edge_iff h2 hm hh3 (v := X z) (w := X z') b1.1 b2.1 (k := z.val / p) (l := z'.val / p) rfl rfl (by
      rw [hlab, hlab, b1.2, b2.2]; exact hlt)
    rw [hlab, hlab, b1.2, b2.2] at e
    have a := arith (h := h) (m := m) hh3 (hmod z) (hmod z') (hdiv z) (hdiv z') hlt
    rw [hval, hval] at a
    rw [e, RankTwoProjection.adj_iff hh3, ← a]
    refine and_congr_right fun _ => or_congr_left ?_
    exact ⟨fun h => Nat.ModEq.eq_of_lt_of_lt h (hdiv z) (hdiv z'), fun h => by rw [h]⟩
  have adj : ∀ z z' : ZMod (h * p), z ≠ z' → ({X z, X z'} ∈ cpfM Q.cs Q.chi m ↔ (RankTwoProjection.graph h m).Adj z z') := by
    intro z z' hne
    rcases lt_trichotomy (z.val % p) (z'.val % p) with hl | hl | hl
    · exact adj1 z z' hl
    · constructor
      · intro hs
        exfalso
        obtain ⟨f, hf, u, he⟩ := (sheet_k Q m hm 0 _).1 hs
        obtain ⟨_, v2⟩ := (mem_sheet Q).1 (he ▸ Finset.mem_insert_self (X z) {X z'})
        obtain ⟨_, w2⟩ := (mem_sheet Q).1 (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (X z')))
        have hr := (hXl z z').2 hl
        apply hne
        apply hXi
        have e3 : (X z).pt = (X z').pt := by rw [v2, w2, hlab, hlab, hl]
        have hext : ∀ a b : FussVtx Q.B, a.root = b.root → a.colour = b.colour → a.pt = b.pt → a = b := by
          rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2 h3
          simp only at h1 h2 h3
          rw [h1, h2, h3]
        exact hext _ _ hr.1 hr.2 e3
      · intro ha
        exfalso
        obtain ⟨q, hq, h1⟩ := (RankTwoProjection.adj_iff hh3).1 ha
        have h3 : RankTwoProjection.label h m (z' - z) = 0 := by rw [map_sub, (hgl z' z).2 hl.symm, sub_self]
        have h4 : RankTwoProjection.label h m (RankTwoProjection.u h m q) = 0 := by
          rcases h1 with h1 | h1
          · rw [← h1]; exact h3
          · rw [h1, map_neg, neg_eq_zero] at h3; exact h3
        have h5 : RankTwoProjection.label h m (RankTwoProjection.u h m q) = ((1 + q * h : ℕ) : ZMod p) := map_natCast _ _
        rw [h5, ZMod.natCast_eq_zero_iff] at h4
        have h6 := Nat.le_of_dvd (by omega) h4
        have := Nat.mul_le_mul_right h hq
        omega
    · rw [Finset.pair_comm, adj1 z' z hl]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
  -- the automorphism of the graph
  obtain ⟨⟨b1, b2, _⟩, b3⟩ := hφ
  choose f hf using fun z => hXs (φ (X z)) (b1 (hXv z))
  have hfi : Function.Injective f := fun z z' e => hXi (b2 (hXv z) (hXv z') (by rw [← hf, ← hf, e]))
  have hadj : ∀ z z', (RankTwoProjection.graph h m).Adj (f z) (f z') ↔ (RankTwoProjection.graph h m).Adj z z' := by
    intro z z'
    by_cases hne : z = z'
    · subst hne
      exact ⟨fun h => (h.ne rfl).elim, fun h => (h.ne rfl).elim⟩
    rw [← adj _ _ hne, ← adj _ _ (fun h => hne (hfi h)), hf, hf]
    have h1 : ({X z, X z'} : Finset (FussVtx Q.B)).image φ = {φ (X z), φ (X z')} := by rw [Finset.image_insert, Finset.image_singleton]
    rw [b3 {X z, X z'} (by
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hXv z
      · rw [Finset.mem_singleton.1 hv]; exact hXv z'), h1]
  let g : RankTwoProjection.graph h m ≃g RankTwoProjection.graph h m := ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi), fun {a b} => hadj a b⟩
  intro v hv w hw
  obtain ⟨z, rfl⟩ := hXs v hv
  obtain ⟨z', rfl⟩ := hXs w hw
  have key := RankTwoProjection.automorphism_preserves_labels h m hh3 hm g z z'
  rw [hgl, hgl] at key
  rw [← hf, ← hf, hXl, hXl]
  exact key

end QGFlats

open QGFlats in
theorem QGFlats.unitProof_W2 : QGFlats.UNIT_W2 := by
  intro B W _ _ M _ _ cs hirr hc χ m hm hh3 φ hφ
  classical
  let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hirr⟩
  -- both colours occur
  have hboth : ∀ d : Bool, ∃ i, χ.colour i = d := by
    intro d
    by_contra! hn
    have h1 : χ.prod d = 1 := by
      unfold F16.Bicolouring.prod
      have : (Finset.univ.filter fun i => χ.colour i = d) = ∅ := Finset.filter_eq_empty_iff.2 fun i _ => hn i
      exact (Finset.noncommProd_congr this (fun _ _ => rfl) _).trans (Finset.noncommProd_empty _ _)
    have h3 : (χ.prod true * χ.prod false) ^ 2 = 1 := by
      have h4 := F49.BaseApi.prod_mul_self16 cs χ true
      have h5 := F49.BaseApi.prod_mul_self16 cs χ false
      cases d
      · rw [h1, mul_one, pow_two, h4]
      · rw [h1, one_mul, pow_two, h5]
    have h6 : χ.order ∣ 2 := orderOf_dvd_of_pow_eq_one h3
    have := Nat.le_of_dvd (by norm_num) h6
    omega
  choose i0 hi0 using hboth
  have h2 : Two Q i0 := by
    intro d j
    constructor
    · intro hj
      by_contra hne
      have hne2 : i0 (!d) ≠ i0 d := fun h => by have := hi0 d; rw [← h, hi0] at this; cases d <;> simp at this
      have hne3 : j ≠ i0 (!d) := fun h => by rw [h] at hj; have := (hi0 (!d)).symm.trans hj; cases d <;> simp at this
      have h3 : ({j, i0 d, i0 (!d)} : Finset B).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, hne, hne3, hne2.symm, rfl⟩
      have h4 := Finset.card_le_univ ({j, i0 d, i0 (!d)} : Finset B)
      omega
    · rintro rfl; exact hi0 d
  exact w2 Q h2 m hm hh3 φ hφ

end ModW5
