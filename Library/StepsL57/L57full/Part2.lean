/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL57.L57full.Part1
public import Library.Base011.Iso
public import Library.Base002.Main
public import Library.StepsL57.Identc1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- Two realised pairs exchanged by the twist, on two distinct compatible almost positive roots, form a vertex of `K(p)`. -/
theorem vertex_pair {M : ℕ} (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) (a b : Vec) (hab : a ≠ b) (ha : a ∈ AP (M : ℤ))
    (hb : b ∈ AP (M : ℤ)) (hd : d a b = 0 ∧ d b a = 0) (la lb : QVec) (hla : IsLam (M : ℤ) a la)
    (hlb : IsLam (M : ℤ) b lb) (g : SPerm (2 * M)) (hg : g ∈ WD (2 * M))
    (h1 : twist M p (a, spAct g la) = (b, spAct g lb)) (h2 : twist M p (b, spAct g lb) = (a, spAct g la)) :
    IsKVertex M d p {(a, spAct g la), (b, spAct g lb)} := by
  have hit : ∀ k : ℕ, (twist M p)^[k] (a, spAct g la) = if k % 2 = 0 then (a, spAct g la) else (b, spAct g lb) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hk : k % 2 = 0
      · rw [if_pos hk, if_neg (by omega), h1]
      · rw [if_neg hk, if_pos (by omega), h2]
  have hne : (a, spAct g la) ≠ (b, spAct g lb) := fun h => hab (congrArg Prod.fst h)
  refine ⟨⟨(a, spAct g la), by simp, ?_⟩, ?_, ?_, ?_⟩
  · ext w
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, torbit, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, by rw [hit]; rfl⟩
    · rintro ⟨k, rfl⟩
      rw [hit]
      split_ifs
      · left; rfl
      · right; rfl
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  · intro v hv u hu hvu
    simp only [mem_insert, mem_singleton] at hv hu
    rcases hv with rfl | rfl <;> rcases hu with rfl | rfl
    · exact absurd rfl hvu
    · exact ⟨hab, ha, hb, hd.1, hd.2⟩
    · exact ⟨Ne.symm hab, hb, ha, hd.2, hd.1⟩
    · exact absurd rfl hvu
  · refine ⟨g, hg, fun v hv => ?_⟩
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨la, hla, rfl⟩
    · exact ⟨lb, hlb, rfl⟩

/-- every carrier is internally compatible. -/
lemma carrier_comp {M : ℤ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg M d) (L : Lab) (hL : LabValid M L)
    (a b : Vec) (ha : a ∈ carrier M L) (hb : b ∈ carrier M L) (hab : a ≠ b) : d a b = 0 ∧ d b a = 0 := by
  have hI := ((((unitProof_C1 M hM).2 d hd).1 (carrier M L)).mpr ⟨L, hL, rfl⟩).2
  exact ⟨hI a ha b hb hab, hI b hb a ha (Ne.symm hab)⟩

/-- `N_M`: `g ∈ W(D_n)` with `p (g λ_1) = g λ_2` and `p (g λ_2) = g λ_1` gives a vertex. -/
theorem vertex_NM {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) (p : SPerm (2 * M))
    (g : SPerm (2 * M)) (hg : g ∈ WD (2 * M)) (h1 : spAct p (spAct g (rowNa M)) = spAct g (rowNb M))
    (h2 : spAct p (spAct g (rowNb M)) = spAct g (rowNa M)) :
    IsKVertex M d p {(- asimp M (2 * M - 1), spAct g (rowNa M)), (- asimp M (2 * M), spAct g (rowNb M))} := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hab : - asimp (M : ℤ) (2 * M - 1) ≠ - asimp (M : ℤ) (2 * M) := by
    intro h; have := congrFun h (2 * (M : ℤ)); simp only [Pi.neg_apply, asimp_ev] at this; split_ifs at this <;> omega
  have hc : carrier (M : ℤ) (.N M) = {- asimp (M : ℤ) (2 * M - 1), - asimp (M : ℤ) (2 * M)} := by
    simp only [carrier, lt_irrefl, ↓reduceIte]
  apply vertex_pair d p _ _ hab (Or.inr ⟨2 * M - 1, by omega, by omega, rfl⟩) (Or.inr ⟨2 * M, by omega, le_rfl, rfl⟩)
    (carrier_comp hM' hd (.N M) ⟨by omega, le_rfl⟩ _ _ (by rw [hc]; simp) (by rw [hc]; simp) hab)
    _ _ (lam_Na hM') (lam_Nb hM') g hg
  · rw [(twist_carriers M hM p _).2.1, h1]
  · rw [(twist_carriers M hM p _).2.2.1, h2]

/-- `U_1`: `g ∈ W(D_n)` with `-p (g λ_1) = g λ_2` and `-p (g λ_2) = g λ_1` gives a vertex. -/
theorem vertex_U1 {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) (p : SPerm (2 * M))
    (g : SPerm (2 * M)) (hg : g ∈ WD (2 * M)) (h1 : - spAct p (spAct g (rowU1 M (-1))) = spAct g (rowU1 M 1))
    (h2 : - spAct p (spAct g (rowU1 M 1)) = spAct g (rowU1 M (-1))) :
    IsKVertex M d p {(e 1 - e (2 * M), spAct g (rowU1 M (-1))), (e 1 + e (2 * M), spAct g (rowU1 M 1))} := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hab : e 1 - e (2 * (M : ℤ)) ≠ e 1 + e (2 * (M : ℤ)) := by
    intro h; have := congrFun h (2 * (M : ℤ)); simp only [Pi.sub_apply, Pi.add_apply, e] at this
    split_ifs at this <;> omega
  have hc : carrier (M : ℤ) (.U 1) = {e 1 - e (2 * (M : ℤ)), e 1 + e (2 * (M : ℤ))} := by
    simp only [carrier, lt_irrefl, ↓reduceIte]
  apply vertex_pair d p _ _ hab (Or.inl ⟨1, 2 * M, le_rfl, by omega, le_rfl, Or.inl rfl⟩)
    (Or.inl ⟨1, 2 * M, le_rfl, by omega, le_rfl, Or.inr rfl⟩)
    (carrier_comp hM' hd (.U 1) ⟨le_rfl, by omega⟩ _ _ (by rw [hc]; simp) (by rw [hc]; simp) hab)
    _ _ (lam_U1m hM') (lam_U1p hM') g hg
  · rw [(twist_carriers M hM p _).2.2.2.2.1, h1]
  · rw [(twist_carriers M hM p _).2.2.2.2.2.1, h2]

/-- `P_ab`: `g ∈ W(D_n)` with `-p (g λ_α) = g λ_β` and `-p (g λ_β) = g λ_α` gives a vertex. -/
theorem vertex_P {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) (p : SPerm (2 * M)) (a b : ℤ)
    (ha1 : 1 ≤ a) (hab' : a ≤ b) (hb : b ≤ M - 1)
    (g : SPerm (2 * M)) (hg : g ∈ WD (2 * M)) (h1 : - spAct p (spAct g (rowPa a b)) = spAct g (rowPb a b))
    (h2 : - spAct p (spAct g (rowPb a b)) = spAct g (rowPa a b)) :
    IsKVertex M d p {(e (max 1 (2 * a - 2)) - e (2 * b), spAct g (rowPa a b)),
      (e (2 * a - 1) - e (2 * b + 1), spAct g (rowPb a b))} := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hab : e (max 1 (2 * a - 2)) - e (2 * b) ≠ e (2 * a - 1) - e (2 * b + 1) := by
    intro h; have := congrFun h (2 * b + 1); simp only [Pi.sub_apply, e] at this
    split_ifs at this <;> omega
  have hc : carrier (M : ℤ) (.P a b) = {e (max 1 (2 * a - 2)) - e (2 * b), e (2 * a - 1) - e (2 * b + 1)} := rfl
  apply vertex_pair d p _ _ hab (Or.inl ⟨max 1 (2 * a - 2), 2 * b, by omega, by omega, by omega, Or.inl rfl⟩)
    (Or.inl ⟨2 * a - 1, 2 * b + 1, by omega, by omega, by omega, Or.inl rfl⟩)
    (carrier_comp hM' hd (.P a b) ⟨ha1, hab', hb⟩ _ _ (by rw [hc]; simp) (by rw [hc]; simp) hab)
    _ _ (lam_Pa hM' a b ha1 hab' hb) (lam_Pb hM' a b ha1 hab' hb) g hg
  · rw [((twist_carriers M hM p _).2.2.2.2.2.2 a b ha1 hab' hb).1, h1]
  · rw [((twist_carriers M hM p _).2.2.2.2.2.2 a b ha1 hab' hb).2, h2]

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

lemma ap_fin {M : ℤ} {a : Vec} (h : a ∈ AP M) : a ∈ L57K.APfin M := by
  unfold L57K.APfin
  rcases h with ⟨x, y, h1, h2, h3, h4⟩ | ⟨k, h1, h2, rfl⟩
  · apply mem_union_left
    rw [mem_biUnion]
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_Icc]; omega
    · rcases h4 with rfl | rfl <;> simp
  · apply mem_union_right
    rw [mem_image]
    exact ⟨k, by simp only [mem_Icc]; omega, rfl⟩

/-- Every vertex of `K(p)` lies in the finite pair universe. -/
lemma kvert_sub_pairs {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) : O ⊆ pairs M := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  intro w hw
  obtain ⟨g, hg, hg'⟩ := hO.2.2.2
  obtain ⟨l, hl, hwl⟩ := hg' w hw
  unfold pairs
  rw [mem_image]
  refine ⟨(w.1, g), mem_product.mpr ⟨ap_fin (hO.2.1 w hw), hg⟩, ?_⟩
  rw [lamv_eq hM' hl, ← hwl]

theorem mem_Kverts {M : ℕ} (hM : 2 ≤ M) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) (O : Finset (Vec × QVec)) :
    O ∈ Kverts M d p ↔ IsKVertex M d p O := by
  unfold Kverts
  rw [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨kvert_sub_pairs hM h, h⟩⟩

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

lemma tsgn_prod_pm {n : ℕ} (b : Fin n → Bool) (s : Finset (Fin n)) :
    ∏ y ∈ s, tsgn (b y) = 1 ∨ ∏ y ∈ s, tsgn (b y) = -1 := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    rcases ih with h | h <;> rw [h] <;> unfold tsgn <;> split_ifs <;> norm_num

lemma mem_supp {n : ℕ} (V : QVec) (x : Fin n) : x ∈ supp n V ↔ V ((x : ℤ) + 1) ≠ 0 := by
  simp only [supp, mem_filter, mem_univ, true_and]

/-- The matching lemma for one `±1` row. -/
theorem realise_row {n : ℕ} (u V : QVec) (hu : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → u s = 0)
    (hV : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → V s = 0)
    (hu1 : ∀ x : Fin n, u ((x : ℤ) + 1) = 0 ∨ u ((x : ℤ) + 1) = 1 ∨ u ((x : ℤ) + 1) = -1)
    (hV1 : ∀ x : Fin n, V ((x : ℤ) + 1) = 0 ∨ V ((x : ℤ) + 1) = 1 ∨ V ((x : ℤ) + 1) = -1)
    (hcard : (supp n u).card = (supp n V).card) (x0 : Fin n) (hx0 : x0 ∉ supp n u) :
    ∃ g ∈ WD n, spAct g u = V := by
  let A := supp n u
  let B := supp n V
  let e : {x // x ∈ A} ≃ {x // x ∈ B} := Fintype.equivOfCardEq (by simpa using hcard)
  let σ : Equiv.Perm (Fin n) := e.extendSubtype
  let t' : Fin n → Bool := fun x => if x ∈ A then decide (V ((σ x : ℤ) + 1) = u ((x : ℤ) + 1)) else true
  let P : ℚ := ∏ y ∈ univ.erase x0, tsgn (t' y)
  let t : Fin n → Bool := fun x => if x = x0 then decide (P = 1) else t' x
  have hσA : ∀ x, x ∈ A → σ x ∈ B := fun x hx => e.extendSubtype_mem x hx
  have hσA' : ∀ x, x ∉ A → σ x ∉ B := fun x hx => e.extendSubtype_not_mem x hx
  refine ⟨(σ, t), ?_, ?_⟩
  · simp only [WD, mem_filter, mem_univ, true_and]
    rw [← mul_prod_erase univ _ (mem_univ x0)]
    have hP : ∏ y ∈ univ.erase x0, tsgn (t y) = P := by
      apply prod_congr rfl
      intro y hy
      have : y ≠ x0 := ne_of_mem_erase hy
      simp only [t, if_neg this]
    rw [hP]
    simp only [t, if_pos rfl]
    rcases tsgn_prod_pm t' (univ.erase x0) with h | h
    · have : P = 1 := h
      rw [this]; simp [tsgn]
    · have : P = -1 := h
      rw [this]; simp [tsgn]; norm_num
  · apply ext_perm σ _ _ (fun s hs => spAct_out _ u s hs) hV
    intro i
    rw [spAct_at]
    by_cases hi : i ∈ A
    · have hne : i ≠ x0 := fun h => hx0 (h ▸ hi)
      have hu0 : u ((i : ℤ) + 1) ≠ 0 := (mem_supp u i).mp hi
      have hV0 : V ((σ i : ℤ) + 1) ≠ 0 := (mem_supp V (σ i)).mp (hσA i hi)
      show u ((i : ℤ) + 1) * tsgn (t i) = V ((σ i : ℤ) + 1)
      simp only [t, if_neg hne, t', if_pos hi]
      by_cases heq : V ((σ i : ℤ) + 1) = u ((i : ℤ) + 1)
      · simp [heq, tsgn]
      · simp only [heq, decide_false, tsgn, Bool.false_eq_true, ↓reduceIte]
        rcases hu1 i with h1 | h1 | h1 <;> rcases hV1 (σ i) with h2 | h2 | h2 <;>
          simp_all <;> norm_num
    · have hu0 : u ((i : ℤ) + 1) = 0 := by
        by_contra h; exact hi ((mem_supp u i).mpr h)
      have hV0 : V ((σ i : ℤ) + 1) = 0 := by
        by_contra h; exact hσA' i hi ((mem_supp V (σ i)).mpr h)
      show u ((i : ℤ) + 1) * tsgn (t i) = V ((σ i : ℤ) + 1)
      rw [hu0, hV0, zero_mul]

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- A rational vector from a function on the axes `Fin n` (`x ↦` axis `x + 1`; zero off the axes). -/
def ofFin (n : ℕ) (f : Fin n → ℚ) : QVec := fun z => if h : 1 ≤ z ∧ z ≤ n then f ⟨(z - 1).toNat, by omega⟩ else 0

lemma ofFin_at {n : ℕ} (f : Fin n → ℚ) (y : Fin n) : ofFin n f ((y : ℤ) + 1) = f y := by
  unfold ofFin
  rw [dif_pos (by have := y.isLt; omega)]
  congr 1
  ext; simp

lemma ofFin_out {n : ℕ} (f : Fin n → ℚ) (z : ℤ) (hz : ¬ (1 ≤ z ∧ z ≤ n)) : ofFin n f z = 0 := by
  unfold ofFin; rw [dif_neg hz]

/-- The row value `ε^j ∏_(m<j) t_(π^m b) s` at the `j`-th iterate of the base `b`. -/
def wrow {n : ℕ} (p : SPerm n) (ε : ℚ) (b : Fin n) (s : ℚ) (j : ℕ) : ℚ :=
  ε ^ j * (∏ m ∈ range j, tsgn (p.2 ((⇑p.1)^[m] b))) * s

lemma wrow_succ {n : ℕ} (p : SPerm n) (ε : ℚ) (b : Fin n) (s : ℚ) (j : ℕ) :
    wrow p ε b s (j + 1) = ε * tsgn (p.2 ((⇑p.1)^[j] b)) * wrow p ε b s j := by
  unfold wrow; rw [prod_range_succ, pow_succ]; ring

lemma wrow_pm {n : ℕ} (p : SPerm n) (ε : ℚ) (hε : ε = 1 ∨ ε = -1) (b : Fin n) (s : ℚ) (hs : s = 1 ∨ s = -1)
    (j : ℕ) : wrow p ε b s j = 1 ∨ wrow p ε b s j = -1 := by
  induction j with
  | zero => simp only [wrow, pow_zero, range_zero, prod_empty, one_mul]; exact hs
  | succ j ih =>
    rw [wrow_succ]
    unfold tsgn
    rcases hε with rfl | rfl <;> rcases ih with h | h <;> rw [h] <;> split_ifs <;> norm_num

/-- Periodicity of the row values along a cycle that meets the cycle sign condition. -/
lemma wrow_mod {n : ℕ} (p : SPerm n) (ε : ℚ) (b : Fin n) (s : ℚ)
    (hcl : ε ^ (Function.minimalPeriod p.1 b) *
      ∏ m ∈ range (Function.minimalPeriod p.1 b), tsgn (p.2 ((⇑p.1)^[m] b)) = 1) (j : ℕ) :
    wrow p ε b s j = wrow p ε b s (j % Function.minimalPeriod p.1 b) := by
  set mp := Function.minimalPeriod p.1 b
  have hper : ∀ i, wrow p ε b s (i + mp) = wrow p ε b s i := by
    intro i
    induction i with
    | zero =>
      rw [zero_add]
      unfold wrow
      rw [hcl, pow_zero, range_zero, prod_empty]
      ring
    | succ i ih =>
      rw [show i + 1 + mp = (i + mp) + 1 by ring, wrow_succ, wrow_succ, ih, Function.iterate_add_minimalPeriod_eq]
  have hq : ∀ q r, wrow p ε b s (r + mp * q) = wrow p ε b s r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [show r + mp * (q + 1) = (r + mp * q) + mp by ring, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div j mp]
  exact hq _ _

theorem target_row {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (ε : ℚ) (hε : ε = 1 ∨ ε = -1) (S : Finset (Fin t))
    (hS : ∀ C ∈ S, ε ^ (L C) * ∏ y ∈ cyc C, tsgn (p.2 y) = 1) (b : Fin t → Fin n) (hb : ∀ C, b C ∈ cyc C)
    (s : Fin t → ℚ) (hs : ∀ C, s C = 1 ∨ s C = -1) :
    ∃ X : QVec, (∀ z : ℤ, ¬ (1 ≤ z ∧ z ≤ (n : ℤ)) → X z = 0) ∧
      (∀ y : Fin n, X ((p.1 y : ℤ) + 1) = ε * tsgn (p.2 y) * X ((y : ℤ) + 1)) ∧
      (∀ y : Fin n, X ((y : ℤ) + 1) = 0 ∨ X ((y : ℤ) + 1) = 1 ∨ X ((y : ℤ) + 1) = -1) ∧
      cycSupp cyc X = S ∧ (∀ C ∈ S, X ((b C : ℤ) + 1) = s C) := by
  choose c hc using hE.2.1
  have hcu : ∀ C x, x ∈ cyc C → c x = C := by
    intro C x hx
    by_contra hne
    exact absurd (hc x) (disjoint_left.mp (hE.1 C (c x) (Ne.symm hne)) hx)
  have horb : ∀ C y, y ∈ cyc C ↔ ∃ k : ℕ, (⇑p.1)^[k] (b C) = y := by
    intro C y
    rw [(hE.2.2.1 C).2 (b C) (hb C)]
    simp only [mem_filter, mem_univ, true_and]
  choose kk hkk using fun y => (horb (c y) y).mp (hc y)
  have hL : ∀ C, L C = Function.minimalPeriod p.1 (b C) := by
    intro C
    rw [hE.2.2.2.1 C, (hE.2.2.1 C).2 (b C) (hb C), orbit_image, card_image_of_injOn (orbit_injOn p.1 (b C)),
      card_range]
  have hwd : ∀ C ∈ S, ∀ a a' : ℕ, (⇑p.1)^[a] (b C) = (⇑p.1)^[a'] (b C) →
      wrow p ε (b C) (s C) a = wrow p ε (b C) (s C) a' := by
    intro C hC a a' h
    have hcl : ε ^ (Function.minimalPeriod p.1 (b C)) *
        ∏ m ∈ range (Function.minimalPeriod p.1 (b C)), tsgn (p.2 ((⇑p.1)^[m] (b C))) = 1 := by
      have := hS C hC
      rw [(cycle_prod hE C (b C) (hb C) (fun y => tsgn (p.2 y))).2, hL C] at this
      exact this
    rw [wrow_mod p ε (b C) (s C) hcl a, wrow_mod p ε (b C) (s C) hcl a']
    congr 1
    have hpos := perm_period_pos p.1 (b C)
    rw [← Function.iterate_mod_minimalPeriod_eq, ← Function.iterate_mod_minimalPeriod_eq (n := a')] at h
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)).mp h
  let F : Fin n → ℚ := fun y => if c y ∈ S then wrow p ε (b (c y)) (s (c y)) (kk y) else 0
  have hF : ∀ y (j : ℕ), (⇑p.1)^[j] (b (c y)) = y → F y = if c y ∈ S then wrow p ε (b (c y)) (s (c y)) j else 0 := by
    intro y j hj
    simp only [F]
    split_ifs with hS'
    · exact hwd (c y) hS' _ _ ((hkk y).trans hj.symm)
    · rfl
  have hFpm : ∀ y, F y ≠ 0 ↔ c y ∈ S := by
    intro y
    simp only [F]
    split_ifs with h
    · simp only [h, iff_true]
      rcases wrow_pm p ε hε (b (c y)) (s (c y)) (hs _) (kk y) with h' | h' <;> rw [h'] <;> norm_num
    · simp [h]
  refine ⟨ofFin n F, fun z hz => ofFin_out F z hz, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [ofFin_at, ofFin_at]
    have hcy : c (p.1 y) = c y := by
      apply hcu
      rw [horb]
      exact ⟨kk y + 1, by rw [Function.iterate_succ_apply', hkk y]⟩
    have h1 := hF (p.1 y) (kk y + 1) (by rw [hcy, Function.iterate_succ_apply', hkk y])
    rw [h1, hcy]
    simp only [F]
    split_ifs
    · rw [wrow_succ, hkk y]
    · ring
  · intro y
    rw [ofFin_at]
    simp only [F]
    split_ifs
    · rcases wrow_pm p ε hε (b (c y)) (s (c y)) (hs _) (kk y) with h' | h' <;> simp [h']
    · left; rfl
  · ext C
    simp only [cycSupp, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, hX⟩
      rw [ofFin_at] at hX
      rw [← hcu C x hx]
      exact (hFpm x).mp hX
    · intro hC
      refine ⟨b C, hb C, ?_⟩
      rw [ofFin_at, hFpm, hcu C (b C) (hb C)]
      exact hC
  · intro C hC
    rw [ofFin_at]
    have hcb := hcu C (b C) (hb C)
    have h1 := hF (b C) 0 (by rw [hcb]; rfl)
    rw [h1, hcb, if_pos hC]
    simp [wrow]

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- A left support `S ⊆ A ∪ E` of weight `2i - 1` (`i < M`) with base signs is the label of an `N_i` vertex. -/
theorem exists_vertex_N {M : ℕ} (hM : 2 ≤ M) (d : Vec → Vec → ℤ) {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (S : Finset (Fin t)) (hSp : S ⊆ AI.setP L pos ∪ AI.setE L pos) (i : ℤ) (h1 : 1 ≤ i) (h2 : i < M)
    (hw : (AI.wt L S : ℤ) = 2 * i - 1) (b : Fin t → Fin (2 * M)) (hb : ∀ C, b C ∈ cyc C) (s : Fin t → ℚ)
    (hs : ∀ C, s C = 1 ∨ s C = -1) :
    ∃ g ∈ WD (2 * M), IsKVertex M d p {(- asimp M (2 * i - 1), spAct g (rowN i))} ∧
      cycSupp cyc (- spAct g (rowN i)) = S ∧ ∀ C ∈ S, (- spAct g (rowN i)) ((b C : ℤ) + 1) = s C := by
  have hS : ∀ C ∈ S, (1 : ℚ) ^ (L C) * ∏ y ∈ cyc C, tsgn (p.2 y) = 1 := by
    intro C hC
    have hpos : pos C = true := by
      have := hSp hC
      simp only [AI.setP, AI.setE, mem_union, mem_filter, mem_univ, true_and, AI.IsP, AI.IsE] at this
      tauto
    rw [one_pow, one_mul]; exact (hE.2.2.2.2 C).mp hpos
  obtain ⟨X, hXout, hXrow, hXpm, hXS, hXb⟩ := target_row hE 1 (Or.inl rfl) S hS b hb s hs
  have hwt := wt_cycSupp hE 1 one_ne_zero X hXrow
  rw [hXS] at hwt
  let u : QVec := - rowN i
  have hu : ∀ z : ℤ, ¬ (1 ≤ z ∧ z ≤ ((2 * M : ℕ) : ℤ)) → u z = 0 := by
    intro z hz; simp only [u, Pi.neg_apply, rowN]; rw [if_neg (by omega), neg_zero]
  have hu1 : ∀ x : Fin (2 * M), u ((x : ℤ) + 1) = 0 ∨ u ((x : ℤ) + 1) = 1 ∨ u ((x : ℤ) + 1) = -1 := by
    intro x; simp only [u, Pi.neg_apply, rowN]; split_ifs <;> norm_num
  have hcu : (supp (2 * M) u).card = (2 * i - 1).toNat := by
    apply card_supp_prefix _ _ (by omega)
    intro x
    simp only [u, Pi.neg_apply, rowN]
    split_ifs <;> simp <;> omega
  have hx0 : (⟨2 * M - 1, by omega⟩ : Fin (2 * M)) ∉ supp (2 * M) u := by
    rw [mem_supp]; simp only [u, Pi.neg_apply, rowN, ne_eq, not_not]
    rw [if_neg (by push_cast; omega), neg_zero]
  obtain ⟨g, hg, hgX⟩ := realise_row u X hu hXout hu1 hXpm (by rw [hcu]; omega) _ hx0
  have hgr : spAct g (rowN i) = - X := by
    rw [show rowN i = - u by simp [u], spAct_neg, hgX]
  have hpX : spAct p X = X := by
    have := (row_eq_iff p 1 (by norm_num) X hXout).mpr hXrow
    rwa [one_smul] at this
  refine ⟨g, hg, vertex_N hM d p i h1 h2 g hg (by rw [hgr, spAct_neg, hpX]), ?_, ?_⟩
  · rw [hgr, neg_neg]; exact hXS
  · intro C hC; rw [hgr, neg_neg]; exact hXb C hC

/-- A right support `S ⊆ B ∪ E` of weight `n - 2j + 1` (`j ≥ 2`) with base signs is the label of a `U_j` vertex. -/
theorem exists_vertex_U {M : ℕ} (hM : 2 ≤ M) (d : Vec → Vec → ℤ) {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (S : Finset (Fin t)) (hSp : S ⊆ AI.setM L pos ∪ AI.setE L pos) (j : ℤ) (h1 : 2 ≤ j) (h2 : j ≤ M)
    (hw : (AI.wt L S : ℤ) = 2 * M - 2 * j + 1) (b : Fin t → Fin (2 * M)) (hb : ∀ C, b C ∈ cyc C) (s : Fin t → ℚ)
    (hs : ∀ C, s C = 1 ∨ s C = -1) :
    ∃ g ∈ WD (2 * M), IsKVertex M d p {(e (2 * j - 2) + e (2 * j - 1), spAct g (rowU M j))} ∧
      cycSupp cyc (spAct g (rowU M j)) = S ∧ ∀ C ∈ S, (spAct g (rowU M j)) ((b C : ℤ) + 1) = s C := by
  have hS : ∀ C ∈ S, (-1 : ℚ) ^ (L C) * ∏ y ∈ cyc C, tsgn (p.2 y) = 1 := by
    intro C hC
    have := hSp hC
    simp only [AI.setM, AI.setE, mem_union, mem_filter, mem_univ, true_and, AI.IsM, AI.IsE] at this
    have hp := hE.2.2.2.2 C
    rcases this with ⟨hpos, hodd⟩ | ⟨hpos, hev⟩
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
      rcases tsgn_prod_pm p.2 (cyc C) with h | h
      · exact absurd (hp.mpr h) (by rw [hpos]; decide)
      · rw [h]; norm_num
    · rw [Even.neg_one_pow (Nat.even_iff.mpr hev), one_mul]; exact hp.mp hpos
  obtain ⟨X, hXout, hXrow, hXpm, hXS, hXb⟩ := target_row hE (-1) (Or.inr rfl) S hS b hb s hs
  have hwt := wt_cycSupp hE (-1) (by norm_num) X hXrow
  rw [hXS] at hwt
  let u : QVec := rowU M j
  have hu : ∀ z : ℤ, ¬ (1 ≤ z ∧ z ≤ ((2 * M : ℕ) : ℤ)) → u z = 0 := by
    intro z hz; simp only [u, rowU]; rw [if_neg (by omega)]
  have hu1 : ∀ x : Fin (2 * M), u ((x : ℤ) + 1) = 0 ∨ u ((x : ℤ) + 1) = 1 ∨ u ((x : ℤ) + 1) = -1 := by
    intro x; simp only [u, rowU]; split_ifs <;> norm_num
  have hcu : (supp (2 * M) u).card = (2 * (M : ℤ) - 1).toNat - (2 * j - 2).toNat := by
    apply card_supp_interval _ _ _ (by omega) (by omega)
    intro x
    simp only [u, rowU]
    split_ifs <;> simp <;> omega
  have hx0 : (⟨2 * M - 1, by omega⟩ : Fin (2 * M)) ∉ supp (2 * M) u := by
    rw [mem_supp]; simp only [u, rowU, ne_eq, not_not]
    rw [if_neg (by push_cast; omega)]
  obtain ⟨g, hg, hgX⟩ := realise_row u X hu hXout hu1 hXpm (by rw [hcu]; omega) _ hx0
  have hgX' : spAct g (rowU M j) = X := hgX
  have hpX : spAct p X = - X := by
    have := (row_eq_iff p (-1) (by norm_num) X hXout).mpr hXrow
    rwa [neg_one_smul] at this
  refine ⟨g, hg, vertex_U hM d p j h1 h2 g hg (by rw [hgX', hpX]), ?_, ?_⟩
  · rw [hgX']; exact hXS
  · intro C hC; rw [hgX']; exact hXb C hC

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- A row with `X(π x) = ε t_x X(x)` is determined by its supported cycles and its values at the cycle bases. -/
theorem row_unique {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (ε : ℚ) (X X' : QVec)
    (hX0 : ∀ z : ℤ, ¬ (1 ≤ z ∧ z ≤ (n : ℤ)) → X z = 0) (hX0' : ∀ z : ℤ, ¬ (1 ≤ z ∧ z ≤ (n : ℤ)) → X' z = 0)
    (hX : ∀ i : Fin n, X ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * X ((i : ℤ) + 1))
    (hX' : ∀ i : Fin n, X' ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * X' ((i : ℤ) + 1))
    (hS : cycSupp cyc X = cycSupp cyc X') (b : Fin t → Fin n) (hb : ∀ C, b C ∈ cyc C)
    (hbase : ∀ C ∈ cycSupp cyc X, X ((b C : ℤ) + 1) = X' ((b C : ℤ) + 1)) : X = X' := by
  apply ext_perm (Equiv.refl _) X X' hX0 hX0'
  intro x
  show X ((x : ℤ) + 1) = X' ((x : ℤ) + 1)
  obtain ⟨C, hC⟩ := hE.2.1 x
  have hx := hC
  rw [(hE.2.2.1 C).2 (b C) (hb C)] at hx
  simp only [mem_filter, mem_univ, true_and] at hx
  obtain ⟨k, rfl⟩ := hx
  by_cases hCS : C ∈ cycSupp cyc X
  · exact prop_unique p ε X X' hX hX' (b C) (hbase C hCS) k
  · have h1 : X (((⇑p.1)^[k] (b C) : Fin n) + 1) = 0 := by
      by_contra h; exact hCS (by simp only [cycSupp, mem_filter, mem_univ, true_and]; exact ⟨_, hC, h⟩)
    have h2 : X' (((⇑p.1)^[k] (b C) : Fin n) + 1) = 0 := by
      by_contra h
      rw [hS] at hCS
      exact hCS (by simp only [cycSupp, mem_filter, mem_univ, true_and]; exact ⟨_, hC, h⟩)
    rw [h1, h2]

/-- In a vertex containing a pair whose root is fixed by `σ`, every pair has that root. -/
lemma roots_fixed {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {a : Vec} {y : QVec} (hay : (a, y) ∈ O) (hσ : sig (M : ℤ) a = a) :
    ∀ w ∈ O, w.1 = a := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨⟨v, hv, hOv⟩, hcpf⟩ := hO
  have hR : Prod.fst '' (O : Set (Vec × QVec)) = orbit (M : ℤ) v.1 := by rw [hOv, torbit_roots]
  obtain ⟨g, hg, hvg⟩ := Phi_surj hM' (hcpf.1 v hv)
  rw [← hvg, orbit_Phi hM' hg] at hR
  have ha : a ∈ ({Phi (M : ℤ) g, Phi (M : ℤ) (sg g)} : Set Vec) := by rw [← hR]; exact ⟨(a, y), hay, rfl⟩
  have heq : Phi (M : ℤ) g = a ∧ Phi (M : ℤ) (sg g) = a := by
    rcases ha with ha | ha
    · refine ⟨ha.symm, ?_⟩
      rw [← sig_Phi hM' hg, ← ha]; exact hσ
    · have ha' : a = Phi (M : ℤ) (sg g) := ha
      refine ⟨?_, ha'.symm⟩
      have := sig_Phi hM' (valid_sg hg)
      rw [sg_sg, ← ha', hσ] at this
      exact this.symm
  intro w hw
  have : w.1 ∈ ({Phi (M : ℤ) g, Phi (M : ℤ) (sg g)} : Set Vec) := by rw [← hR]; exact ⟨w, hw, rfl⟩
  rcases this with h | h
  · rw [h, heq.1]
  · rw [show w.1 = Phi (M : ℤ) (sg g) from h, heq.2]

/-- A vertex over a `σ`-fixed root is the single pair. -/
lemma vertex_single {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {a : Vec} {y : QVec} (hay : (a, y) ∈ O) (hσ : sig (M : ℤ) a = a) : O = {(a, y)} := by
  ext w
  rw [mem_singleton]
  constructor
  · intro hw
    exact (cpf_attach hM hO.2).1 w hw (a, y) hay (roots_fixed hM hO hay hσ w hw)
  · rintro rfl; exact hay

/-- Two `N_i` vertices (`i < M`) with the same left support and the same base signs are equal. -/
theorem vertex_unique_N {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O O' : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) (hO' : IsKVertex M d p O') {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ}
    {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos) (i : ℤ) (h1 : 1 ≤ i) (h2 : i < M) (y y' : QVec)
    (hy : (- asimp M (2 * i - 1), y) ∈ O) (hy' : (- asimp M (2 * i - 1), y') ∈ O')
    (hS : cycSupp cyc (- y) = cycSupp cyc (- y')) (b : Fin t → Fin (2 * M)) (hb : ∀ C, b C ∈ cyc C)
    (hbase : ∀ C ∈ cycSupp cyc (- y), (- y) ((b C : ℤ) + 1) = (- y') ((b C : ℤ) + 1)) : O = O' := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hrow : ∀ (Q : Finset (Vec × QVec)) (z : QVec), IsKVertex M d p Q → (- asimp M (2 * i - 1), z) ∈ Q →
      (∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (- z) s = 0) ∧
      ∀ x : Fin (2 * M), (- z) ((p.1 x : ℤ) + 1) = 1 * tsgn (p.2 x) * (- z) ((x : ℤ) + 1) := by
    intro Q z hQ hz
    obtain ⟨g, -, hg⟩ := kvert_realiser hM hQ
    have hzg : z = spAct g (rowN i) := hg _ hz _ (lam_N hM' i h1 h2)
    have hcl : spAct p z = z := (closure M hM d p Q hQ).1 i z h1 h2 hz
    have hsup : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (- z) s = 0 := by
      intro s hs; rw [Pi.neg_apply, hzg, spAct_out g _ s hs, neg_zero]
    exact ⟨hsup, (row_eq_iff p 1 (by norm_num) (- z) hsup).mp (by rw [spAct_neg, hcl, one_smul])⟩
  obtain ⟨hs1, hr1⟩ := hrow O y hO hy
  obtain ⟨hs2, hr2⟩ := hrow O' y' hO' hy'
  have hyy : - y = - y' := row_unique hE 1 (- y) (- y') hs1 hs2 hr1 hr2 hS b hb hbase
  have hσ := sig_N hM' i h1 h2
  rw [vertex_single hM hO hy hσ, vertex_single hM hO' hy' hσ, neg_injective hyy]

/-- Two `U_j` vertices (`j ≥ 2`) with the same right support and the same base signs are equal. -/
theorem vertex_unique_U {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O O' : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) (hO' : IsKVertex M d p O') {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ}
    {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos) (j : ℤ) (h1 : 2 ≤ j) (h2 : j ≤ M) (y y' : QVec)
    (hy : (e (2 * j - 2) + e (2 * j - 1), y) ∈ O) (hy' : (e (2 * j - 2) + e (2 * j - 1), y') ∈ O')
    (hS : cycSupp cyc y = cycSupp cyc y') (b : Fin t → Fin (2 * M)) (hb : ∀ C, b C ∈ cyc C)
    (hbase : ∀ C ∈ cycSupp cyc y, y ((b C : ℤ) + 1) = y' ((b C : ℤ) + 1)) : O = O' := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hrow : ∀ (Q : Finset (Vec × QVec)) (z : QVec), IsKVertex M d p Q → (e (2 * j - 2) + e (2 * j - 1), z) ∈ Q →
      (∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → z s = 0) ∧
      ∀ x : Fin (2 * M), z ((p.1 x : ℤ) + 1) = -1 * tsgn (p.2 x) * z ((x : ℤ) + 1) := by
    intro Q z hQ hz
    obtain ⟨g, -, hg⟩ := kvert_realiser hM hQ
    have hzg : z = spAct g (rowU M j) := hg _ hz _ (lam_U hM' j h1 h2)
    have hcl : - spAct p z = z := (closure M hM d p Q hQ).2.2.1 j z h1 h2 hz
    have hsup : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → z s = 0 := by
      intro s hs; rw [hzg, spAct_out g _ s hs]
    exact ⟨hsup, (row_eq_iff p (-1) (by norm_num) z hsup).mp
      (by rw [neg_one_smul, ← neg_neg (spAct p z), hcl])⟩
  obtain ⟨hs1, hr1⟩ := hrow O y hO hy
  obtain ⟨hs2, hr2⟩ := hrow O' y' hO' hy'
  have hyy : y = y' := row_unique hE (-1) y y' hs1 hs2 hr1 hr2 hS b hb hbase
  have hσ := sig_U hM' j h1 h2
  rw [vertex_single hM hO hy hσ, vertex_single hM hO' hy' hσ, hyy]

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

lemma spAct_eQ {n : ℕ} (g : SPerm n) (x : Fin n) :
    spAct g (eQ ((x : ℤ) + 1)) = tsgn (g.2 x) • eQ ((g.1 x : ℤ) + 1) := by
  unfold spAct
  rw [sum_eq_single x]
  · simp [eQ]
  · intro i _ hi
    have : eQ ((x : ℤ) + 1) ((i : ℤ) + 1) = 0 := by
      simp only [eQ]; rw [if_neg]; intro h; exact hi (Fin.ext (by omega))
    rw [this, zero_mul, zero_smul]
  · intro h; exact absurd (mem_univ x) h

/-- The cycles of an enumeration have total length `n`. -/
lemma sum_L {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) : AI.wt L univ = n := by
  have h1 : (univ : Finset (Fin n)) = univ.biUnion cyc := by
    ext x; simp only [mem_univ, mem_biUnion, true_and, true_iff]; exact hE.2.1 x
  have h2 := congrArg Finset.card h1
  rw [card_univ, Fintype.card_fin, card_biUnion (fun i _ j _ hij => hE.1 i j hij)] at h2
  rw [h2]; unfold AI.wt; exact sum_congr rfl (fun i _ => hE.2.2.2.1 i)

/-- A row with `p X = X` supported on the positive cycles of `S`, of weight `n - 1`: the one missing axis is a fixed point of
`π` with sign `-1` (when the sign product of `p` is `-1`). -/
lemma missing_axis {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (hp : ∏ i : Fin n, tsgn (p.2 i) = -1) (X : QVec)
    (hX : ∀ i : Fin n, X ((p.1 i : ℤ) + 1) = 1 * tsgn (p.2 i) * X ((i : ℤ) + 1))
    (hpos : ∀ C ∈ cycSupp cyc X, pos C = true) (hw : AI.wt L (cycSupp cyc X) + 1 = n) :
    ∃ y : Fin n, supp n X = univ.erase y ∧ p.1 y = y ∧ p.2 y = false := by
  have hsupp := supp_eq_biUnion hE 1 one_ne_zero X hX
  have hcard : (supp n X).card + 1 = n := by have := wt_cycSupp hE 1 one_ne_zero X hX; omega
  have hlt : (supp n X).card < (univ : Finset (Fin n)).card := by rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hse : supp n X = univ.erase y := by
    apply eq_of_subset_of_card_le
    · intro x hx; rw [mem_erase]; exact ⟨fun h => hy (h ▸ hx), mem_univ x⟩
    · rw [card_erase_of_mem (mem_univ y), card_univ, Fintype.card_fin]; omega
  refine ⟨y, hse, ?_, ?_⟩
  · by_contra hne
    have : p.1 y ∈ supp n X := by rw [hse, mem_erase]; exact ⟨hne, mem_univ _⟩
    rw [mem_supp, prop_supp p 1 one_ne_zero X hX y] at this
    exact hy ((mem_supp X y).mpr this)
  · have hprod : ∏ x ∈ supp n X, tsgn (p.2 x) = 1 := by
      rw [hsupp, prod_biUnion (fun i _ j _ hij => hE.1 i j hij)]
      apply prod_eq_one
      intro C hC
      exact (hE.2.2.2.2 C).mp (hpos C hC)
    rw [← mul_prod_erase univ _ (mem_univ y), ← hse, hprod, mul_one] at hp
    unfold tsgn at hp
    cases h : p.2 y
    · rfl
    · rw [h] at hp; norm_num at hp

/-- `N_M` is realised: a left support `S ⊆ A ∪ E` of weight `n - 1` with base signs is the label of an `N_M` vertex, when the
sign product of `p` is `-1`. -/
theorem exists_vertex_NM {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    (hp : ∏ i : Fin (2 * M), tsgn (p.2 i) = -1) {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (S : Finset (Fin t)) (hSp : S ⊆ AI.setP L pos ∪ AI.setE L pos) (hw : (AI.wt L S : ℤ) = 2 * M - 1)
    (b : Fin t → Fin (2 * M)) (hb : ∀ C, b C ∈ cyc C) (s : Fin t → ℚ) (hs : ∀ C, s C = 1 ∨ s C = -1) :
    ∃ g ∈ WD (2 * M),
      IsKVertex M d p {(- asimp M (2 * M - 1), spAct g (rowNa M)), (- asimp M (2 * M), spAct g (rowNb M))} ∧
      cycSupp cyc (- (spAct g (rowNa M) + spAct g (rowNb M))) = S ∧
      ∀ C ∈ S, (- (spAct g (rowNa M) + spAct g (rowNb M))) ((b C : ℤ) + 1) = s C := by
  have hposS : ∀ C ∈ S, pos C = true := by
    intro C hC
    have := hSp hC
    simp only [AI.setP, AI.setE, mem_union, mem_filter, mem_univ, true_and, AI.IsP, AI.IsE] at this
    tauto
  have hS : ∀ C ∈ S, (1 : ℚ) ^ (L C) * ∏ y ∈ cyc C, tsgn (p.2 y) = 1 := by
    intro C hC; rw [one_pow, one_mul]; exact (hE.2.2.2.2 C).mp (hposS C hC)
  obtain ⟨X, hXout, hXrow, hXpm, hXS, hXb⟩ := target_row hE 1 (Or.inl rfl) S hS b hb s hs
  obtain ⟨ys, hys, hpy, hty⟩ := missing_axis hE hp X hXrow (by rw [hXS]; exact hposS) (by rw [hXS]; omega)
  let u : QVec := fun z => if 1 ≤ z ∧ z ≤ 2 * (M : ℤ) - 1 then 1 else 0
  have hu : ∀ z : ℤ, ¬ (1 ≤ z ∧ z ≤ ((2 * M : ℕ) : ℤ)) → u z = 0 := by
    intro z hz; simp only [u]; rw [if_neg (by omega)]
  have hu1 : ∀ x : Fin (2 * M), u ((x : ℤ) + 1) = 0 ∨ u ((x : ℤ) + 1) = 1 ∨ u ((x : ℤ) + 1) = -1 := by
    intro x; simp only [u]; split_ifs <;> norm_num
  have hcu : (supp (2 * M) u).card = 2 * M - 1 := by
    apply card_supp_prefix _ _ (by omega)
    intro x; simp only [u]; split_ifs <;> simp <;> omega
  have hcX : (supp (2 * M) X).card = 2 * M - 1 := by
    rw [hys, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let x0 : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
  have hx0 : x0 ∉ supp (2 * M) u := by
    rw [mem_supp]; simp only [u, x0, ne_eq, not_not]; rw [if_neg (by push_cast; omega)]
  obtain ⟨g, hg, hgX⟩ := realise_row u X hu hXout hu1 hXpm (by rw [hcu, hcX]) x0 hx0
  have hgx0 : g.1 x0 = ys := by
    by_contra hne
    have hm : g.1 x0 ∈ supp (2 * M) X := by rw [hys, mem_erase]; exact ⟨hne, mem_univ _⟩
    rw [mem_supp, ← hgX, spAct_at] at hm
    apply hm
    simp only [u, x0]; rw [if_neg (by push_cast; omega), zero_mul]
  have hx0ax : ((x0 : Fin (2 * M)) : ℤ) + 1 = 2 * (M : ℤ) := by simp only [x0]; push_cast; omega
  let z : QVec := spAct g (eQ (2 * (M : ℤ)))
  have hz : z = tsgn (g.2 x0) • eQ ((ys : ℤ) + 1) := by
    simp only [z]; rw [← hx0ax, spAct_eQ, hgx0]
  have hpX : spAct p X = X := by
    have := (row_eq_iff p 1 (by norm_num) X hXout).mpr hXrow
    rwa [one_smul] at this
  have hpz : spAct p z = - z := by
    rw [hz, spAct_smul, spAct_eQ, hpy, hty]
    simp only [tsgn, Bool.false_eq_true, ↓reduceIte, smul_smul]
    rw [← neg_smul]; congr 1; ring
  have hNa : rowNa M = (-1 / 2 : ℚ) • u + (1 / 2 : ℚ) • eQ (2 * (M : ℤ)) := by
    funext w; simp only [rowNa, u, eQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hNb : rowNb M = (-1 / 2 : ℚ) • u - (1 / 2 : ℚ) • eQ (2 * (M : ℤ)) := by
    funext w; simp only [rowNb, u, eQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hy1 : spAct g (rowNa M) = (-1 / 2 : ℚ) • X + (1 / 2 : ℚ) • z := by
    rw [hNa, spAct_add, spAct_smul, spAct_smul, hgX]
  have hy2 : spAct g (rowNb M) = (-1 / 2 : ℚ) • X - (1 / 2 : ℚ) • z := by
    rw [hNb, spAct_sub, spAct_smul, spAct_smul, hgX]
  have hsum : - (spAct g (rowNa M) + spAct g (rowNb M)) = X := by
    rw [hy1, hy2]; funext w; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨g, hg, vertex_NM hM hd p g hg ?_ ?_, by rw [hsum]; exact hXS, fun C hC => by rw [hsum]; exact hXb C hC⟩
  · rw [hy1, hy2, spAct_add, spAct_smul, spAct_smul, hpX, hpz]
    funext w; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  · rw [hy1, hy2, spAct_sub, spAct_smul, spAct_smul, hpX, hpz]
    funext w; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- A cycle with `(-1)^|C| ∏_C t = 1` has `∏_C t = (-1)^|C|`. -/
lemma prod_of_cond (q P : ℚ) (hq : q ^ 2 = 1) (h : q * P = 1) : P = q := by
  linear_combination q * h - P * hq

/-- A row with `-p X = X` on the cycles of its support, of weight `n - 1` with `n` even: the one missing axis is a fixed point
of `π` with sign `+1` (when the sign product of `p` is `-1`). -/
lemma missing_axis_R {M t : ℕ} {p : SPerm (2 * M)} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ}
    {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos) (hp : ∏ i : Fin (2 * M), tsgn (p.2 i) = -1) (X : QVec)
    (hX : ∀ i : Fin (2 * M), X ((p.1 i : ℤ) + 1) = -1 * tsgn (p.2 i) * X ((i : ℤ) + 1))
    (hcond : ∀ C ∈ cycSupp cyc X, (-1 : ℚ) ^ (L C) * ∏ y ∈ cyc C, tsgn (p.2 y) = 1)
    (hw : AI.wt L (cycSupp cyc X) + 1 = 2 * M) :
    ∃ y : Fin (2 * M), supp (2 * M) X = univ.erase y ∧ p.1 y = y ∧ p.2 y = true := by
  have hε : (-1 : ℚ) ≠ 0 := by norm_num
  have hsupp := supp_eq_biUnion hE (-1) hε X hX
  have hcard : (supp (2 * M) X).card + 1 = 2 * M := by have := wt_cycSupp hE (-1) hε X hX; omega
  have hlt : (supp (2 * M) X).card < (univ : Finset (Fin (2 * M))).card := by
    rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hse : supp (2 * M) X = univ.erase y := by
    apply eq_of_subset_of_card_le
    · intro x hx; rw [mem_erase]; exact ⟨fun h => hy (h ▸ hx), mem_univ x⟩
    · rw [card_erase_of_mem (mem_univ y), card_univ, Fintype.card_fin]; omega
  refine ⟨y, hse, ?_, ?_⟩
  · by_contra hne
    have : p.1 y ∈ supp (2 * M) X := by rw [hse, mem_erase]; exact ⟨hne, mem_univ _⟩
    rw [mem_supp, prop_supp p (-1) hε X hX y] at this
    exact hy ((mem_supp X y).mpr this)
  · have hprod : ∏ x ∈ supp (2 * M) X, tsgn (p.2 x) = -1 := by
      rw [hsupp, prod_biUnion (fun i _ j _ hij => hE.1 i j hij)]
      have h1 : ∀ C ∈ cycSupp cyc X, ∏ y ∈ cyc C, tsgn (p.2 y) = (-1 : ℚ) ^ (L C) := by
        intro C hC
        apply prod_of_cond _ _ (by rw [← pow_mul, mul_comm, pow_mul]; norm_num) (hcond C hC)
      rw [prod_congr rfl h1, prod_pow_eq_pow_sum]
      have hodd : Odd (∑ C ∈ cycSupp cyc X, L C) := by
        have : ∑ C ∈ cycSupp cyc X, L C = AI.wt L (cycSupp cyc X) := rfl
        rw [this]; exact ⟨M - 1, by omega⟩
      exact hodd.neg_one_pow
    rw [← mul_prod_erase univ _ (mem_univ y), ← hse, hprod] at hp
    unfold tsgn at hp
    cases h : p.2 y
    · rw [h] at hp; norm_num at hp
    · rfl

/-- `U_1` is realised: a right support `S ⊆ B ∪ E` of weight `n - 1` with base signs is the label of a `U_1` vertex, when the
sign product of `p` is `-1`. -/
theorem exists_vertex_U1 {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    (hp : ∏ i : Fin (2 * M), tsgn (p.2 i) = -1) {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (S : Finset (Fin t)) (hSp : S ⊆ AI.setM L pos ∪ AI.setE L pos) (hw : (AI.wt L S : ℤ) = 2 * M - 1)
    (b : Fin t → Fin (2 * M)) (hb : ∀ C, b C ∈ cyc C) (s : Fin t → ℚ) (hs : ∀ C, s C = 1 ∨ s C = -1) :
    ∃ g ∈ WD (2 * M),
      IsKVertex M d p {(e 1 - e (2 * M), spAct g (rowU1 M (-1))), (e 1 + e (2 * M), spAct g (rowU1 M 1))} ∧
      cycSupp cyc (spAct g (rowU1 M (-1)) + spAct g (rowU1 M 1)) = S ∧
      ∀ C ∈ S, (spAct g (rowU1 M (-1)) + spAct g (rowU1 M 1)) ((b C : ℤ) + 1) = s C := by
  have hS : ∀ C ∈ S, (-1 : ℚ) ^ (L C) * ∏ y ∈ cyc C, tsgn (p.2 y) = 1 := by
    intro C hC
    have := hSp hC
    simp only [AI.setM, AI.setE, mem_union, mem_filter, mem_univ, true_and, AI.IsM, AI.IsE] at this
    have hp' := hE.2.2.2.2 C
    rcases this with ⟨hpos, hodd⟩ | ⟨hpos, hev⟩
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
      rcases tsgn_prod_pm p.2 (cyc C) with h | h
      · exact absurd (hp'.mpr h) (by rw [hpos]; decide)
      · rw [h]; norm_num
    · rw [Even.neg_one_pow (Nat.even_iff.mpr hev), one_mul]; exact hp'.mp hpos
  obtain ⟨X, hXout, hXrow, hXpm, hXS, hXb⟩ := target_row hE (-1) (Or.inr rfl) S hS b hb s hs
  obtain ⟨ys, hys, hpy, hty⟩ := missing_axis_R hE hp X hXrow (by rw [hXS]; exact hS) (by rw [hXS]; omega)
  let u : QVec := fun z => if 1 ≤ z ∧ z ≤ 2 * (M : ℤ) - 1 then (if z % 2 = 1 then 1 else -1) else 0
  have hu : ∀ z : ℤ, ¬ (1 ≤ z ∧ z ≤ ((2 * M : ℕ) : ℤ)) → u z = 0 := by
    intro z hz; simp only [u]; rw [if_neg (by omega)]
  have hu1 : ∀ x : Fin (2 * M), u ((x : ℤ) + 1) = 0 ∨ u ((x : ℤ) + 1) = 1 ∨ u ((x : ℤ) + 1) = -1 := by
    intro x; simp only [u]; split_ifs <;> norm_num
  have hcu : (supp (2 * M) u).card = 2 * M - 1 := by
    apply card_supp_prefix _ _ (by omega)
    intro x; simp only [u]; split_ifs <;> simp <;> omega
  have hcX : (supp (2 * M) X).card = 2 * M - 1 := by
    rw [hys, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let x0 : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
  have hx0 : x0 ∉ supp (2 * M) u := by
    rw [mem_supp]; simp only [u, x0, ne_eq, not_not]; rw [if_neg (by push_cast; omega)]
  obtain ⟨g, hg, hgX⟩ := realise_row u X hu hXout hu1 hXpm (by rw [hcu, hcX]) x0 hx0
  have hgx0 : g.1 x0 = ys := by
    by_contra hne
    have hm : g.1 x0 ∈ supp (2 * M) X := by rw [hys, mem_erase]; exact ⟨hne, mem_univ _⟩
    rw [mem_supp, ← hgX, spAct_at] at hm
    apply hm
    simp only [u, x0]; rw [if_neg (by push_cast; omega), zero_mul]
  have hx0ax : ((x0 : Fin (2 * M)) : ℤ) + 1 = 2 * (M : ℤ) := by simp only [x0]; push_cast; omega
  let z : QVec := spAct g (eQ (2 * (M : ℤ)))
  have hz : z = tsgn (g.2 x0) • eQ ((ys : ℤ) + 1) := by
    simp only [z]; rw [← hx0ax, spAct_eQ, hgx0]
  have hpX : spAct p X = - X := by
    have := (row_eq_iff p (-1) (by norm_num) X hXout).mpr hXrow
    rwa [neg_one_smul] at this
  have hpz : spAct p z = z := by
    rw [hz, spAct_smul, spAct_eQ, hpy, hty]
    simp [tsgn]
  have hUm : rowU1 M (-1) = (1 / 2 : ℚ) • u - (1 / 2 : ℚ) • eQ (2 * (M : ℤ)) := by
    funext w; simp only [rowU1, u, eQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hUp : rowU1 M 1 = (1 / 2 : ℚ) • u + (1 / 2 : ℚ) • eQ (2 * (M : ℤ)) := by
    funext w; simp only [rowU1, u, eQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hy1 : spAct g (rowU1 M (-1)) = (1 / 2 : ℚ) • X - (1 / 2 : ℚ) • z := by
    rw [hUm, spAct_sub, spAct_smul, spAct_smul, hgX]
  have hy2 : spAct g (rowU1 M 1) = (1 / 2 : ℚ) • X + (1 / 2 : ℚ) • z := by
    rw [hUp, spAct_add, spAct_smul, spAct_smul, hgX]
  have hsum : spAct g (rowU1 M (-1)) + spAct g (rowU1 M 1) = X := by
    rw [hy1, hy2]; funext w; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨g, hg, vertex_U1 hM hd p g hg ?_ ?_, by rw [hsum]; exact hXS, fun C hC => by rw [hsum]; exact hXb C hC⟩
  · rw [hy1, hy2, spAct_sub, spAct_smul, spAct_smul, hpX, hpz]
    funext w; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  · rw [hy1, hy2, spAct_add, spAct_smul, spAct_smul, hpX, hpz]
    funext w; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The product of the axis values of `g V` is that of `V` times the sign product of `g`. -/
lemma prod_spAct {n : ℕ} (g : SPerm n) (V : QVec) :
    ∏ x : Fin n, spAct g V ((x : ℤ) + 1) = (∏ x : Fin n, V ((x : ℤ) + 1)) * ∏ x : Fin n, tsgn (g.2 x) := by
  have h := Equiv.prod_comp g.1 (fun x : Fin n => spAct g V ((x : ℤ) + 1))
  refine h.symm.trans ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun x _ => spAct_at g V x)

lemma tsgn_ne0 (b : Bool) : tsgn b ≠ 0 := by unfold tsgn; split_ifs <;> norm_num

/-- Spin rows: if `R + R'` vanishes exactly at the axis `x0` and `R = (R + R')/2` off `x0`, two elements of `W(D_n)` that agree
on `R + R'` agree on `R`. -/
theorem spin_row_unique {n : ℕ} (R R' : QVec) (x0 : Fin n)
    (hS0 : (R + R') ((x0 : ℤ) + 1) = 0) (hS1 : ∀ w : Fin n, w ≠ x0 → (R + R') ((w : ℤ) + 1) ≠ 0)
    (hR : ∀ w : Fin n, w ≠ x0 → R ((w : ℤ) + 1) = (R + R') ((w : ℤ) + 1) / 2)
    (g1 g2 : SPerm n) (hg1 : g1 ∈ WD n) (hg2 : g2 ∈ WD n)
    (hX : spAct g1 (R + R') = spAct g2 (R + R')) : spAct g1 R = spAct g2 R := by
  have hW1 : ∏ x, tsgn (g1.2 x) = 1 := by simpa [WD] using hg1
  have hW2 : ∏ x, tsgn (g2.2 x) = 1 := by simpa [WD] using hg2
  have hX1 : ∀ w : Fin n, spAct g1 (R + R') ((g1.1 w : ℤ) + 1) = (R + R') ((w : ℤ) + 1) * tsgn (g1.2 w) :=
    fun w => spAct_at g1 _ w
  have hX2 : ∀ w : Fin n, spAct g1 (R + R') ((g2.1 w : ℤ) + 1) = (R + R') ((w : ℤ) + 1) * tsgn (g2.2 w) :=
    fun w => by rw [hX]; exact spAct_at g2 _ w
  have hys2 : g2.1 x0 = g1.1 x0 := by
    by_contra hne
    have hw : g1.1 (g1.1.symm (g2.1 x0)) = g2.1 x0 := g1.1.apply_symm_apply _
    have hwx : g1.1.symm (g2.1 x0) ≠ x0 := by intro h; apply hne; rw [← hw, h]
    have := hX1 (g1.1.symm (g2.1 x0))
    rw [hw, hX2 x0, hS0, zero_mul] at this
    exact mul_ne_zero (hS1 _ hwx) (tsgn_ne0 _) this.symm
  have hoff : ∀ g : SPerm n, g.1 x0 = g1.1 x0 →
      (∀ w : Fin n, spAct g1 (R + R') ((g.1 w : ℤ) + 1) = (R + R') ((w : ℤ) + 1) * tsgn (g.2 w)) →
      ∀ x : Fin n, x ≠ g1.1 x0 → spAct g R ((x : ℤ) + 1) = spAct g1 (R + R') ((x : ℤ) + 1) / 2 := by
    intro g hg hXg x hx
    have hw : g.1 (g.1.symm x) = x := g.1.apply_symm_apply x
    have hwx : g.1.symm x ≠ x0 := by intro h; apply hx; rw [← hw, h, hg]
    rw [← hw, spAct_at, hXg, hR _ hwx]; ring
  have hXne : ∀ x : Fin n, x ≠ g1.1 x0 → spAct g1 (R + R') ((x : ℤ) + 1) ≠ 0 := by
    intro x hx
    have hw : g1.1 (g1.1.symm x) = x := g1.1.apply_symm_apply x
    have hwx : g1.1.symm x ≠ x0 := by intro h; apply hx; rw [← hw, h]
    rw [← hw, hX1]; exact mul_ne_zero (hS1 _ hwx) (tsgn_ne0 _)
  have hA := hoff g1 rfl hX1
  have hB := hoff g2 hys2 hX2
  have hP : ∏ x : Fin n, spAct g1 R ((x : ℤ) + 1) = ∏ x : Fin n, spAct g2 R ((x : ℤ) + 1) := by
    rw [prod_spAct, prod_spAct, hW1, hW2]
  rw [← mul_prod_erase univ _ (mem_univ (g1.1 x0)), ← mul_prod_erase univ _ (mem_univ (g1.1 x0))] at hP
  have hEq : ∏ x ∈ univ.erase (g1.1 x0), spAct g1 R ((x : ℤ) + 1) =
      ∏ x ∈ univ.erase (g1.1 x0), spAct g2 R ((x : ℤ) + 1) :=
    prod_congr rfl (fun x hx => by rw [hA x (ne_of_mem_erase hx), hB x (ne_of_mem_erase hx)])
  have hEne : ∏ x ∈ univ.erase (g1.1 x0), spAct g2 R ((x : ℤ) + 1) ≠ 0 := by
    rw [← hEq, prod_ne_zero_iff]
    intro x hx
    rw [hA x (ne_of_mem_erase hx)]
    exact div_ne_zero (hXne x (ne_of_mem_erase hx)) two_ne_zero
  rw [hEq] at hP
  have hys : spAct g1 R ((g1.1 x0 : ℤ) + 1) = spAct g2 R ((g1.1 x0 : ℤ) + 1) := mul_right_cancel₀ hEne hP
  apply ext_perm (Equiv.refl _) _ _ (fun s hs => spAct_out g1 R s hs) (fun s hs => spAct_out g2 R s hs)
  intro x
  show spAct g1 R ((x : ℤ) + 1) = spAct g2 R ((x : ℤ) + 1)
  by_cases hx : x = g1.1 x0
  · rw [hx]; exact hys
  · rw [hA x hx, hB x hx]

/-- In a vertex containing `(a, y)`, every root is `a` or `σ a`. -/
lemma roots_pair {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {a : Vec} {y : QVec} (hay : (a, y) ∈ O) :
    ∀ w ∈ O, w.1 = a ∨ w.1 = sig (M : ℤ) a := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨⟨v, hv, hOv⟩, hcpf⟩ := hO
  have hR : Prod.fst '' (O : Set (Vec × QVec)) = orbit (M : ℤ) v.1 := by rw [hOv, torbit_roots]
  obtain ⟨g, hg, hvg⟩ := Phi_surj hM' (hcpf.1 v hv)
  rw [← hvg, orbit_Phi hM' hg] at hR
  have ha : a ∈ ({Phi (M : ℤ) g, Phi (M : ℤ) (sg g)} : Set Vec) := by rw [← hR]; exact ⟨(a, y), hay, rfl⟩
  intro w hw
  have hw' : w.1 ∈ ({Phi (M : ℤ) g, Phi (M : ℤ) (sg g)} : Set Vec) := by rw [← hR]; exact ⟨w, hw, rfl⟩
  have hs2 : sig (M : ℤ) (Phi (M : ℤ) (sg g)) = Phi (M : ℤ) g := by
    have := sig_Phi hM' (valid_sg hg); rwa [sg_sg] at this
  rcases ha with ha | ha
  · rcases hw' with h | h
    · left; rw [h, ha]
    · right; rw [show w.1 = Phi (M : ℤ) (sg g) from h, ha, sig_Phi hM' hg]
  · have ha' : a = Phi (M : ℤ) (sg g) := ha
    rcases hw' with h | h
    · right; rw [h, ha', hs2]
    · left; rw [show w.1 = Phi (M : ℤ) (sg g) from h, ha']

/-- A vertex containing `(a, y)` and `(σ a, y')` is that pair. -/
lemma vertex_pair_eq {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {a : Vec} {y y' : QVec} (hay : (a, y) ∈ O) (hay' : (sig (M : ℤ) a, y') ∈ O) :
    O = {(a, y), (sig (M : ℤ) a, y')} := by
  ext w
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hw
    rcases roots_pair hM hO hay w hw with h | h
    · left; exact (cpf_attach hM hO.2).1 w hw (a, y) hay h
    · right; exact (cpf_attach hM hO.2).1 w hw _ hay' h
  · rintro (rfl | rfl) <;> assumption

/-- Two `N_M` vertices with the same left support and the same base signs are equal. -/
theorem vertex_unique_NM {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O O' : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) (hO' : IsKVertex M d p O') {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ}
    {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos) (y1 y1' y2 y2' : QVec)
    (hy1 : (- asimp M (2 * M - 1), y1) ∈ O) (hy1' : (- asimp M (2 * M), y1') ∈ O)
    (hy2 : (- asimp M (2 * M - 1), y2) ∈ O') (hy2' : (- asimp M (2 * M), y2') ∈ O')
    (hS : cycSupp cyc (- (y1 + y1')) = cycSupp cyc (- (y2 + y2'))) (b : Fin t → Fin (2 * M)) (hb : ∀ C, b C ∈ cyc C)
    (hbase : ∀ C ∈ cycSupp cyc (- (y1 + y1')), (- (y1 + y1')) ((b C : ℤ) + 1) = (- (y2 + y2')) ((b C : ℤ) + 1)) :
    O = O' := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hrow : ∀ (Q : Finset (Vec × QVec)) (z z' : QVec), IsKVertex M d p Q → (- asimp M (2 * M - 1), z) ∈ Q →
      (- asimp M (2 * M), z') ∈ Q →
      ∃ g ∈ WD (2 * M), z = spAct g (rowNa M) ∧ z' = spAct g (rowNb M) ∧
      (∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (- (z + z')) s = 0) ∧
      ∀ x : Fin (2 * M), (- (z + z')) ((p.1 x : ℤ) + 1) = 1 * tsgn (p.2 x) * (- (z + z')) ((x : ℤ) + 1) := by
    intro Q z z' hQ hz hz'
    obtain ⟨g, hgW, hg⟩ := kvert_realiser hM hQ
    have hzg : z = spAct g (rowNa M) := hg _ hz _ (lam_Na hM')
    have hzg' : z' = spAct g (rowNb M) := hg _ hz' _ (lam_Nb hM')
    obtain ⟨hc1, hc2⟩ := (closure M hM d p Q hQ).2.1 z z' hz hz'
    have hsup : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (- (z + z')) s = 0 := by
      intro s hs
      rw [Pi.neg_apply, Pi.add_apply, hzg, hzg', spAct_out g _ s hs, spAct_out g _ s hs, add_zero, neg_zero]
    refine ⟨g, hgW, hzg, hzg', hsup, (row_eq_iff p 1 (by norm_num) _ hsup).mp ?_⟩
    rw [one_smul, spAct_neg, spAct_add, hc1, hc2, add_comm]
  obtain ⟨g1, hg1, h1a, h1b, hs1, hr1⟩ := hrow O y1 y1' hO hy1 hy1'
  obtain ⟨g2, hg2, h2a, h2b, hs2, hr2⟩ := hrow O' y2 y2' hO' hy2 hy2'
  have hsum : y1 + y1' = y2 + y2' := neg_injective (row_unique hE 1 _ _ hs1 hs2 hr1 hr2 hS b hb hbase)
  let x0 : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
  have hx0 : ((x0 : Fin (2 * M)) : ℤ) + 1 = 2 * (M : ℤ) := by simp only [x0]; push_cast; omega
  have hoffx : ∀ w : Fin (2 * M), w ≠ x0 → 1 ≤ (w : ℤ) + 1 ∧ (w : ℤ) + 1 ≤ 2 * (M : ℤ) - 1 := by
    intro w hw
    have h1 := w.isLt
    have h2 : (w : ℕ) ≠ 2 * M - 1 := fun h => hw (Fin.ext h)
    omega
  have hy : y1 = y2 := by
    rw [h1a, h2a]
    apply spin_row_unique (rowNa M) (rowNb M) x0
    · rw [hx0]; simp only [Pi.add_apply, rowNa, rowNb]; split_ifs <;> first | (exfalso; omega) | norm_num
    · intro w hw
      have := hoffx w hw
      simp only [Pi.add_apply, rowNa, rowNb]; rw [if_pos this, if_pos this]; norm_num
    · intro w hw
      have := hoffx w hw
      simp only [Pi.add_apply, rowNa, rowNb]; rw [if_pos this, if_pos this]; norm_num
    · exact hg1
    · exact hg2
    · rw [spAct_add, spAct_add, ← h1a, ← h1b, ← h2a, ← h2b, hsum]
  have hy' : y1' = y2' := by
    have : y1' = (y1 + y1') - y1 := by abel
    rw [this, hsum, hy]; abel
  have hσ := sig_Na hM'
  rw [vertex_pair_eq hM hO hy1 (by rw [hσ]; exact hy1'), vertex_pair_eq hM hO' hy2 (by rw [hσ]; exact hy2'), hy, hy']

/-- Two `U_1` vertices with the same right support and the same base signs are equal. -/
theorem vertex_unique_U1 {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O O' : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) (hO' : IsKVertex M d p O') {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ}
    {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos) (y1 y1' y2 y2' : QVec)
    (hy1 : (e 1 - e (2 * M), y1) ∈ O) (hy1' : (e 1 + e (2 * M), y1') ∈ O)
    (hy2 : (e 1 - e (2 * M), y2) ∈ O') (hy2' : (e 1 + e (2 * M), y2') ∈ O')
    (hS : cycSupp cyc (y1 + y1') = cycSupp cyc (y2 + y2')) (b : Fin t → Fin (2 * M)) (hb : ∀ C, b C ∈ cyc C)
    (hbase : ∀ C ∈ cycSupp cyc (y1 + y1'), (y1 + y1') ((b C : ℤ) + 1) = (y2 + y2') ((b C : ℤ) + 1)) :
    O = O' := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hrow : ∀ (Q : Finset (Vec × QVec)) (z z' : QVec), IsKVertex M d p Q → (e 1 - e (2 * M), z) ∈ Q →
      (e 1 + e (2 * M), z') ∈ Q →
      ∃ g ∈ WD (2 * M), z = spAct g (rowU1 M (-1)) ∧ z' = spAct g (rowU1 M 1) ∧
      (∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (z + z') s = 0) ∧
      ∀ x : Fin (2 * M), (z + z') ((p.1 x : ℤ) + 1) = -1 * tsgn (p.2 x) * (z + z') ((x : ℤ) + 1) := by
    intro Q z z' hQ hz hz'
    obtain ⟨g, hgW, hg⟩ := kvert_realiser hM hQ
    have hzg : z = spAct g (rowU1 M (-1)) := hg _ hz _ (lam_U1m hM')
    have hzg' : z' = spAct g (rowU1 M 1) := hg _ hz' _ (lam_U1p hM')
    obtain ⟨hc1, hc2⟩ := (closure M hM d p Q hQ).2.2.2.1 z z' hz hz'
    have hsup : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (z + z') s = 0 := by
      intro s hs
      rw [Pi.add_apply, hzg, hzg', spAct_out g _ s hs, spAct_out g _ s hs, add_zero]
    refine ⟨g, hgW, hzg, hzg', hsup, (row_eq_iff p (-1) (by norm_num) _ hsup).mp ?_⟩
    have e1 : spAct p z = - z' := by rw [← hc1, neg_neg]
    have e2 : spAct p z' = - z := by rw [← hc2, neg_neg]
    rw [spAct_add, e1, e2, neg_one_smul]; abel
  obtain ⟨g1, hg1, h1a, h1b, hs1, hr1⟩ := hrow O y1 y1' hO hy1 hy1'
  obtain ⟨g2, hg2, h2a, h2b, hs2, hr2⟩ := hrow O' y2 y2' hO' hy2 hy2'
  have hsum : y1 + y1' = y2 + y2' := row_unique hE (-1) _ _ hs1 hs2 hr1 hr2 hS b hb hbase
  let x0 : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
  have hx0 : ((x0 : Fin (2 * M)) : ℤ) + 1 = 2 * (M : ℤ) := by simp only [x0]; push_cast; omega
  have hoffx : ∀ w : Fin (2 * M), w ≠ x0 → 1 ≤ (w : ℤ) + 1 ∧ (w : ℤ) + 1 ≤ 2 * (M : ℤ) - 1 := by
    intro w hw
    have h1 := w.isLt
    have h2 : (w : ℕ) ≠ 2 * M - 1 := fun h => hw (Fin.ext h)
    omega
  have hy : y1 = y2 := by
    rw [h1a, h2a]
    apply spin_row_unique (rowU1 M (-1)) (rowU1 M 1) x0
    · rw [hx0]; simp only [Pi.add_apply, rowU1]; split_ifs <;> first | (exfalso; omega) | norm_num
    · intro w hw
      have := hoffx w hw
      simp only [Pi.add_apply, rowU1]; rw [if_pos this, if_pos this]; split_ifs <;> norm_num
    · intro w hw
      have := hoffx w hw
      simp only [Pi.add_apply, rowU1]; rw [if_pos this, if_pos this]; split_ifs <;> norm_num
    · exact hg1
    · exact hg2
    · rw [spAct_add, spAct_add, ← h1a, ← h1b, ← h2a, ← h2b, hsum]
  have hy' : y1' = y2' := by
    have : y1' = (y1 + y1') - y1 := by abel
    rw [this, hsum, hy]; abel
  have hσ := sig_U1m hM'
  rw [vertex_pair_eq hM hO hy1 (by rw [hσ]; exact hy1'), vertex_pair_eq hM hO' hy2 (by rw [hσ]; exact hy2'), hy, hy']

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- A permutation carrying the fibres of one class function onto the fibres of another, when the fibres have equal sizes. -/
lemma perm_of_fibres {n : ℕ} {K : Type} [Fintype K] [DecidableEq K] (c d : Fin n → K)
    (h : ∀ k, (univ.filter (fun x => c x = k)).card = (univ.filter (fun x => d x = k)).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x, d (σ x) = c x := by
  have e : ∀ k, {x // c x = k} ≃ {x // d x = k} := fun k =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h k)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv d))
  refine ⟨σ, fun x => ?_⟩
  exact (e (c x) ⟨x, rfl⟩).2

/-- The class of an axis for two rows: `1` on the support of the first, `2` on the support of the second off the first,
`0` elsewhere. -/
def cls2 (n : ℕ) (u u' : QVec) (x : Fin n) : Fin 3 :=
  if x ∈ supp n u then 1 else if x ∈ supp n u' then 2 else 0

lemma cls2_eq {n : ℕ} (u u' : QVec) (hd : ∀ x, x ∈ supp n u → x ∉ supp n u') (x : Fin n) :
    (cls2 n u u' x = 1 ↔ x ∈ supp n u) ∧ (cls2 n u u' x = 2 ↔ x ∈ supp n u') ∧
    (cls2 n u u' x = 0 ↔ ¬ (x ∈ supp n u ∨ x ∈ supp n u')) := by
  unfold cls2
  by_cases h1 : x ∈ supp n u
  · have h2 := hd x h1
    rw [if_pos h1]
    exact ⟨⟨fun _ => h1, fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd (Or.inl h1) h⟩⟩
  · rw [if_neg h1]
    by_cases h2 : x ∈ supp n u'
    · rw [if_pos h2]
      exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h h1⟩, ⟨fun _ => h2, fun _ => rfl⟩,
        ⟨fun h => absurd h (by decide), fun h => absurd (Or.inr h2) h⟩⟩
    · rw [if_neg h2]
      exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h h1⟩, ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩,
        ⟨fun _ => fun h => h.elim h1 h2, fun _ => rfl⟩⟩

lemma cls2_fib {n : ℕ} (u u' : QVec) (hd : ∀ x, x ∈ supp n u → x ∉ supp n u') :
    univ.filter (fun x => cls2 n u u' x = 1) = supp n u ∧
    univ.filter (fun x => cls2 n u u' x = 2) = supp n u' ∧
    univ.filter (fun x => cls2 n u u' x = 0) = (supp n u ∪ supp n u')ᶜ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> rw [mem_filter]
  · exact ⟨fun h => (cls2_eq u u' hd x).1.mp h.2, fun h => ⟨mem_univ x, (cls2_eq u u' hd x).1.mpr h⟩⟩
  · exact ⟨fun h => (cls2_eq u u' hd x).2.1.mp h.2, fun h => ⟨mem_univ x, (cls2_eq u u' hd x).2.1.mpr h⟩⟩
  · rw [mem_compl, mem_union]
    exact ⟨fun h => (cls2_eq u u' hd x).2.2.mp h.2, fun h => ⟨mem_univ x, (cls2_eq u u' hd x).2.2.mpr h⟩⟩

/-- The two-row matching lemma. -/
theorem realise_pair {n : ℕ} (u u' V V' : QVec)
    (hu : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → u s = 0) (hu' : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → u' s = 0)
    (hV : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → V s = 0) (hV' : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → V' s = 0)
    (hu1 : ∀ x : Fin n, u ((x : ℤ) + 1) = 0 ∨ u ((x : ℤ) + 1) = 1 ∨ u ((x : ℤ) + 1) = -1)
    (hu1' : ∀ x : Fin n, u' ((x : ℤ) + 1) = 0 ∨ u' ((x : ℤ) + 1) = 1 ∨ u' ((x : ℤ) + 1) = -1)
    (hV1 : ∀ x : Fin n, V ((x : ℤ) + 1) = 0 ∨ V ((x : ℤ) + 1) = 1 ∨ V ((x : ℤ) + 1) = -1)
    (hV1' : ∀ x : Fin n, V' ((x : ℤ) + 1) = 0 ∨ V' ((x : ℤ) + 1) = 1 ∨ V' ((x : ℤ) + 1) = -1)
    (hdu : ∀ x : Fin n, u ((x : ℤ) + 1) = 0 ∨ u' ((x : ℤ) + 1) = 0)
    (hdV : ∀ x : Fin n, V ((x : ℤ) + 1) = 0 ∨ V' ((x : ℤ) + 1) = 0)
    (hcard : (supp n u).card = (supp n V).card) (hcard' : (supp n u').card = (supp n V').card)
    (x0 : Fin n) (hx0 : x0 ∉ supp n u) (hx0' : x0 ∉ supp n u') :
    ∃ g ∈ WD n, spAct g u = V ∧ spAct g u' = V' := by
  have hdu' : ∀ x, x ∈ supp n u → x ∉ supp n u' := by
    intro x h h'; rw [mem_supp] at h h'; rcases hdu x with h0 | h0 <;> contradiction
  have hdV' : ∀ x, x ∈ supp n V → x ∉ supp n V' := by
    intro x h h'; rw [mem_supp] at h h'; rcases hdV x with h0 | h0 <;> contradiction
  obtain ⟨fu1, fu2, fu0⟩ := cls2_fib u u' hdu'
  obtain ⟨fV1, fV2, fV0⟩ := cls2_fib V V' hdV'
  have hfib : ∀ k : Fin 3, (univ.filter (fun x => cls2 n u u' x = k)).card =
      (univ.filter (fun x => cls2 n V V' x = k)).card := by
    intro k
    have hk3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases hk3 k with rfl | rfl | rfl
    · rw [fu0, fV0, card_compl, card_compl, card_union_of_disjoint (disjoint_left.mpr hdu'),
        card_union_of_disjoint (disjoint_left.mpr hdV'), hcard, hcard']
    · rw [fu1, fV1, hcard]
    · rw [fu2, fV2, hcard']
  obtain ⟨σ, hσ⟩ := perm_of_fibres (cls2 n u u') (cls2 n V V') hfib
  have hσ1 : ∀ x, x ∈ supp n u → σ x ∈ supp n V := by
    intro x hx
    exact (cls2_eq V V' hdV' (σ x)).1.mp (by rw [hσ x]; exact (cls2_eq u u' hdu' x).1.mpr hx)
  have hσ2 : ∀ x, x ∉ supp n u → x ∈ supp n u' → σ x ∉ supp n V ∧ σ x ∈ supp n V' := by
    intro x hx hx'
    have h2 : cls2 n V V' (σ x) = 2 := by rw [hσ x]; exact (cls2_eq u u' hdu' x).2.1.mpr hx'
    refine ⟨fun h => ?_, (cls2_eq V V' hdV' (σ x)).2.1.mp h2⟩
    have h1 := (cls2_eq V V' hdV' (σ x)).1.mpr h
    rw [h1] at h2; exact absurd h2 (by decide)
  have hσ0 : ∀ x, x ∉ supp n u → x ∉ supp n u' → σ x ∉ supp n V ∧ σ x ∉ supp n V' := by
    intro x hx hx'
    have h0 : cls2 n V V' (σ x) = 0 := by
      rw [hσ x]; exact (cls2_eq u u' hdu' x).2.2.mpr (fun h => h.elim hx hx')
    have := (cls2_eq V V' hdV' (σ x)).2.2.mp h0
    exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
  let t' : Fin n → Bool := fun x =>
    if x ∈ supp n u then decide (V ((σ x : ℤ) + 1) = u ((x : ℤ) + 1))
    else if x ∈ supp n u' then decide (V' ((σ x : ℤ) + 1) = u' ((x : ℤ) + 1)) else true
  let P : ℚ := ∏ y ∈ univ.erase x0, tsgn (t' y)
  let t : Fin n → Bool := fun x => if x = x0 then decide (P = 1) else t' x
  have hsgn : ∀ (a b : ℚ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → a * tsgn (decide (b = a)) = b := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [tsgn] <;> norm_num
  have hpm : ∀ (W : QVec), (∀ x : Fin n, W ((x : ℤ) + 1) = 0 ∨ W ((x : ℤ) + 1) = 1 ∨ W ((x : ℤ) + 1) = -1) →
      ∀ x : Fin n, x ∈ supp n W → W ((x : ℤ) + 1) = 1 ∨ W ((x : ℤ) + 1) = -1 := by
    intro W hW x hx
    rw [mem_supp] at hx
    rcases hW x with h | h | h
    · exact absurd h hx
    · left; exact h
    · right; exact h
  refine ⟨(σ, t), ?_, ?_, ?_⟩
  · simp only [WD, mem_filter, mem_univ, true_and]
    rw [← mul_prod_erase univ _ (mem_univ x0)]
    have hP : ∏ y ∈ univ.erase x0, tsgn (t y) = P := by
      apply prod_congr rfl
      intro y hy
      have : y ≠ x0 := ne_of_mem_erase hy
      simp only [t, if_neg this]
    rw [hP]
    simp only [t, if_pos rfl]
    rcases tsgn_prod_pm t' (univ.erase x0) with h | h
    · have : P = 1 := h
      rw [this]; simp [tsgn]
    · have : P = -1 := h
      rw [this]; simp [tsgn]; norm_num
  · apply ext_perm σ _ _ (fun s hs => spAct_out _ u s hs) hV
    intro i
    rw [spAct_at]
    show u ((i : ℤ) + 1) * tsgn (t i) = V ((σ i : ℤ) + 1)
    by_cases hi : i ∈ supp n u
    · have hne : i ≠ x0 := fun h => hx0 (h ▸ hi)
      simp only [t, if_neg hne, t', if_pos hi]
      exact hsgn _ _ (hpm u hu1 i hi) (hpm V hV1 _ (hσ1 i hi))
    · have hu0 : u ((i : ℤ) + 1) = 0 := by
        by_contra h; exact hi ((mem_supp u i).mpr h)
      rw [hu0, zero_mul]
      by_cases hi' : i ∈ supp n u'
      · have := (hσ2 i hi hi').1
        rw [mem_supp, not_not] at this; exact this.symm
      · have := (hσ0 i hi hi').1
        rw [mem_supp, not_not] at this; exact this.symm
  · apply ext_perm σ _ _ (fun s hs => spAct_out _ u' s hs) hV'
    intro i
    rw [spAct_at]
    show u' ((i : ℤ) + 1) * tsgn (t i) = V' ((σ i : ℤ) + 1)
    by_cases hi : i ∈ supp n u
    · have hu0 : u' ((i : ℤ) + 1) = 0 := by
        by_contra h; exact hdu' i hi ((mem_supp u' i).mpr h)
      have hV0 : V' ((σ i : ℤ) + 1) = 0 := by
        by_contra h; exact hdV' _ (hσ1 i hi) ((mem_supp V' _).mpr h)
      rw [hu0, hV0, zero_mul]
    · by_cases hi' : i ∈ supp n u'
      · have hne : i ≠ x0 := fun h => hx0' (h ▸ hi')
        simp only [t, if_neg hne, t', if_neg hi, if_pos hi']
        exact hsgn _ _ (hpm u' hu1' i hi') (hpm V' hV1' _ (hσ2 i hi hi').2)
      · have hu0 : u' ((i : ℤ) + 1) = 0 := by
          by_contra h; exact hi' ((mem_supp u' i).mpr h)
        have := (hσ0 i hi hi').2
        rw [mem_supp, not_not] at this
        rw [hu0, this, zero_mul]

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The five value patterns of two `±1` rows with the same support at one axis. -/
lemma xy_cases (x y : ℚ) (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) (hxy : x ≠ 0 ↔ y ≠ 0) :
    (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨ (x = -1 ∧ y = -1) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    revert hxy <;> norm_num

lemma mem_supp_Pa {n : ℕ} (a b : ℤ) (x : Fin n) :
    x ∈ supp n (rowPa a b) ↔ (2 * a - 1 ≤ (x : ℤ) + 1 ∧ (x : ℤ) + 1 ≤ 2 * b ∧ ((x : ℤ) + 1) % 2 = 1) := by
  rw [mem_supp]; unfold rowPa
  by_cases h : 2 * a - 1 ≤ (x : ℤ) + 1 ∧ (x : ℤ) + 1 ≤ 2 * b ∧ ((x : ℤ) + 1) % 2 = 1
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · rw [if_neg h]; exact ⟨fun h0 => absurd rfl h0, fun h' => absurd h' h⟩

lemma mem_supp_Pb {n : ℕ} (a b : ℤ) (x : Fin n) :
    x ∈ supp n (rowPb a b) ↔ (2 * a - 1 ≤ (x : ℤ) + 1 ∧ (x : ℤ) + 1 ≤ 2 * b ∧ ((x : ℤ) + 1) % 2 = 0) := by
  rw [mem_supp]; unfold rowPb
  by_cases h : 2 * a - 1 ≤ (x : ℤ) + 1 ∧ (x : ℤ) + 1 ≤ 2 * b ∧ ((x : ℤ) + 1) % 2 = 0
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => by norm_num⟩
  · rw [if_neg h]; exact ⟨fun h0 => absurd rfl h0, fun h' => absurd h' h⟩

/-- The odd axes and the even axes of `T_ab` are equally many. -/
lemma card_Pa_Pb {M : ℕ} (a b : ℤ) (h1 : 1 ≤ a) (h3 : b ≤ M - 1) :
    (supp (2 * M) (rowPa a b)).card = (supp (2 * M) (rowPb a b)).card := by
  refine Finset.card_bij (s := supp (2 * M) (rowPa a b)) (t := supp (2 * M) (rowPb a b))
    (fun (x : Fin (2 * M)) (hx : x ∈ supp (2 * M) (rowPa a b)) =>
      (⟨(x : ℕ) + 1, by have := (mem_supp_Pa a b x).mp hx; omega⟩ : Fin (2 * M))) ?_ ?_ ?_
  · intro x hx
    have := (mem_supp_Pa a b x).mp hx
    rw [mem_supp_Pb]
    simp only [Fin.val_mk]
    push_cast
    omega
  · intro x hx y hy h
    have := congrArg Fin.val h
    simp only [Fin.val_mk] at this
    exact Fin.ext (by omega)
  · intro y hy
    have := (mem_supp_Pb a b y).mp hy
    refine ⟨⟨(y : ℕ) - 1, by omega⟩, ?_, ?_⟩
    · rw [mem_supp_Pa]
      simp only [Fin.val_mk]
      have hy1 : 1 ≤ (y : ℕ) := by omega
      push_cast [hy1]
      omega
    · exact Fin.ext (by simp only [Fin.val_mk]; omega)

/-- The support of `rowPa - rowPb` is `T_ab`, of size `2(b - a + 1)`, and splits into the two supports. -/
lemma card_Pa_add {M : ℕ} (a b : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ M - 1) :
    (supp (2 * M) (rowPa a b)).card + (supp (2 * M) (rowPb a b)).card = (2 * b).toNat - (2 * a - 2).toNat := by
  have hU : supp (2 * M) (rowPa a b - rowPb a b) = supp (2 * M) (rowPa a b) ∪ supp (2 * M) (rowPb a b) := by
    ext x
    simp only [mem_union, mem_supp, rowPa, rowPb, Pi.sub_apply]
    split_ifs <;> norm_num <;> omega
  have hD : Disjoint (supp (2 * M) (rowPa a b)) (supp (2 * M) (rowPb a b)) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_supp_Pa] at hx
    rw [mem_supp_Pb] at hx'
    omega
  rw [← card_union_of_disjoint hD, ← hU]
  apply card_supp_interval _ _ _ (by omega) (by omega)
  intro x
  simp only [rowPa, rowPb, Pi.sub_apply]
  split_ifs <;> norm_num <;> omega

/-- Every mixed label is realised by a `P_ab` vertex. -/
theorem exists_vertex_P {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (S : Finset (Fin t)) (hSE : S ⊆ AI.setE L pos) (a b : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ M - 1)
    (hw : (AI.wt L S : ℤ) = 2 * (b - a + 1)) (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C)
    (sf sg : Fin t → ℚ) (hsf : ∀ C, sf C = 1 ∨ sf C = -1) (hsg : ∀ C, sg C = 1 ∨ sg C = -1) :
    ∃ g ∈ WD (2 * M), IsKVertex M d p {(e (max 1 (2 * a - 2)) - e (2 * b), spAct g (rowPa a b)),
        (e (2 * a - 1) - e (2 * b + 1), spAct g (rowPb a b))} ∧
      cycSupp cyc (spAct g (rowPa a b) - spAct g (rowPb a b)) = S ∧
      ∀ C ∈ S, (spAct g (rowPa a b) - spAct g (rowPb a b)) ((bs C : ℤ) + 1) = sf C ∧
        (spAct g (rowPa a b) + spAct g (rowPb a b)) ((bs C : ℤ) + 1) = sg C := by
  have hEC : ∀ C ∈ S, pos C = true ∧ L C % 2 = 0 := by
    intro C hC
    have := hSE hC
    simpa only [AI.setE, mem_filter, mem_univ, true_and, AI.IsE] using this
  have hSX : ∀ C ∈ S, (1 : ℚ) ^ (L C) * ∏ y ∈ cyc C, tsgn (p.2 y) = 1 := by
    intro C hC
    rw [one_pow, one_mul]; exact (hE.2.2.2.2 C).mp (hEC C hC).1
  have hSY : ∀ C ∈ S, (-1 : ℚ) ^ (L C) * ∏ y ∈ cyc C, tsgn (p.2 y) = 1 := by
    intro C hC
    rw [Even.neg_one_pow (Nat.even_iff.mpr (hEC C hC).2), one_mul]; exact (hE.2.2.2.2 C).mp (hEC C hC).1
  obtain ⟨X, hXout, hXrow, hXpm, hXS, hXb⟩ := target_row hE 1 (Or.inl rfl) S hSX bs hb sf hsf
  obtain ⟨Y, hYout, hYrow, hYpm, hYS, hYb⟩ := target_row hE (-1) (Or.inr rfl) S hSY bs hb sg hsg
  have hsXY : supp (2 * M) X = supp (2 * M) Y := by
    rw [supp_eq_biUnion hE 1 one_ne_zero X hXrow, supp_eq_biUnion hE (-1) (by norm_num) Y hYrow, hXS, hYS]
  have hiff : ∀ x : Fin (2 * M), X ((x : ℤ) + 1) ≠ 0 ↔ Y ((x : ℤ) + 1) ≠ 0 := by
    intro x
    rw [← mem_supp, ← mem_supp, hsXY]
  have hcase : ∀ x : Fin (2 * M), (X ((x : ℤ) + 1) = 0 ∧ Y ((x : ℤ) + 1) = 0) ∨
      (X ((x : ℤ) + 1) = 1 ∧ Y ((x : ℤ) + 1) = 1) ∨ (X ((x : ℤ) + 1) = 1 ∧ Y ((x : ℤ) + 1) = -1) ∨
      (X ((x : ℤ) + 1) = -1 ∧ Y ((x : ℤ) + 1) = 1) ∨ (X ((x : ℤ) + 1) = -1 ∧ Y ((x : ℤ) + 1) = -1) :=
    fun x => xy_cases _ _ (hXpm x) (hYpm x) (hiff x)
  let V : QVec := (1 / 2 : ℚ) • (X + Y)
  let V' : QVec := (1 / 2 : ℚ) • (Y - X)
  have hVa : ∀ z, V z = (X z + Y z) / 2 := by intro z; simp only [V, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hVa' : ∀ z, V' z = (Y z - X z) / 2 := by intro z; simp only [V', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hXV : X = V - V' := by funext z; rw [Pi.sub_apply, hVa, hVa']; ring
  have hYV : Y = V + V' := by funext z; rw [Pi.add_apply, hVa, hVa']; ring
  have hVout : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → V s = 0 := by
    intro s hs; rw [hVa, hXout s hs, hYout s hs]; norm_num
  have hVout' : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → V' s = 0 := by
    intro s hs; rw [hVa', hXout s hs, hYout s hs]; norm_num
  have hV1 : ∀ x : Fin (2 * M), V ((x : ℤ) + 1) = 0 ∨ V ((x : ℤ) + 1) = 1 ∨ V ((x : ℤ) + 1) = -1 := by
    intro x; rw [hVa]
    rcases hcase x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
  have hV1' : ∀ x : Fin (2 * M), V' ((x : ℤ) + 1) = 0 ∨ V' ((x : ℤ) + 1) = 1 ∨ V' ((x : ℤ) + 1) = -1 := by
    intro x; rw [hVa']
    rcases hcase x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
  have hdV : ∀ x : Fin (2 * M), V ((x : ℤ) + 1) = 0 ∨ V' ((x : ℤ) + 1) = 0 := by
    intro x; rw [hVa, hVa']
    rcases hcase x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
  -- the row equations `p X = X`, `p Y = -Y` give `p V = -V'` and `p V' = -V`
  have hpX : spAct p X = X := by
    have := (row_eq_iff p 1 (by norm_num) X hXout).mpr hXrow
    rwa [one_smul] at this
  have hpY : spAct p Y = - Y := by
    have := (row_eq_iff p (-1) (by norm_num) Y hYout).mpr hYrow
    rwa [neg_one_smul] at this
  have hpV : spAct p V = - V' := by
    simp only [V, V']
    rw [spAct_smul, spAct_add, hpX, hpY]
    funext z; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hpV' : spAct p V' = - V := by
    simp only [V, V']
    rw [spAct_smul, spAct_sub, hpX, hpY]
    funext z; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]; ring
  -- the two classes have equal sizes, half the support of `X`
  have hcVV : (supp (2 * M) V').card = (supp (2 * M) V).card := by
    rw [← supp_neg, ← hpV, card_supp_spAct]
  have hUX : supp (2 * M) X = supp (2 * M) V ∪ supp (2 * M) V' := by
    ext x
    rw [mem_union, mem_supp, mem_supp, mem_supp, hVa, hVa']
    rcases hcase x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
  have hDV : Disjoint (supp (2 * M) V) (supp (2 * M) V') := by
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_supp] at hx hx'
    rcases hdV x with h | h <;> contradiction
  have hwX := wt_cycSupp hE 1 one_ne_zero X hXrow
  rw [hXS, hUX, card_union_of_disjoint hDV, hcVV] at hwX
  have hPP := card_Pa_Pb (M := M) a b h1 h3
  have hPA := card_Pa_add (M := M) a b h1 h2 h3
  have hcV : (supp (2 * M) (rowPa a b)).card = (supp (2 * M) V).card := by omega
  have hcV' : (supp (2 * M) (rowPb a b)).card = (supp (2 * M) V').card := by omega
  -- the free axis `n`
  let x0 : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
  have hx0v : ((x0 : Fin (2 * M)) : ℤ) + 1 = 2 * (M : ℤ) := by simp only [x0]; push_cast; omega
  have hx0 : x0 ∉ supp (2 * M) (rowPa a b) := by
    rw [mem_supp_Pa, hx0v]; omega
  have hx0' : x0 ∉ supp (2 * M) (rowPb a b) := by
    rw [mem_supp_Pb, hx0v]; omega
  have hPaout : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → rowPa a b s = 0 := by
    intro s hs; simp only [rowPa]; rw [if_neg (by push_cast at hs; omega)]
  have hPbout : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → rowPb a b s = 0 := by
    intro s hs; simp only [rowPb]; rw [if_neg (by push_cast at hs; omega)]
  have hPa1 : ∀ x : Fin (2 * M), rowPa a b ((x : ℤ) + 1) = 0 ∨ rowPa a b ((x : ℤ) + 1) = 1 ∨
      rowPa a b ((x : ℤ) + 1) = -1 := by
    intro x; simp only [rowPa]; split_ifs <;> norm_num
  have hPb1 : ∀ x : Fin (2 * M), rowPb a b ((x : ℤ) + 1) = 0 ∨ rowPb a b ((x : ℤ) + 1) = 1 ∨
      rowPb a b ((x : ℤ) + 1) = -1 := by
    intro x; simp only [rowPb]; split_ifs <;> norm_num
  have hPd : ∀ x : Fin (2 * M), rowPa a b ((x : ℤ) + 1) = 0 ∨ rowPb a b ((x : ℤ) + 1) = 0 := by
    intro x; simp only [rowPa, rowPb]; split_ifs <;> first | (left; rfl) | (right; rfl) | (exfalso; omega)
  obtain ⟨g, hg, hgV, hgV'⟩ := realise_pair (rowPa a b) (rowPb a b) V V' hPaout hPbout hVout hVout' hPa1 hPb1
    hV1 hV1' hPd hdV hcV hcV' x0 hx0 hx0'
  refine ⟨g, hg, vertex_P hM hd p a b h1 h2 h3 g hg ?_ ?_, ?_, ?_⟩
  · rw [hgV, hgV', hpV, neg_neg]
  · rw [hgV, hgV', hpV', neg_neg]
  · rw [hgV, hgV', ← hXV]; exact hXS
  · intro C hC
    rw [hgV, hgV', ← hXV, ← hYV]
    exact ⟨hXb C hC, hYb C hC⟩

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The rows of a `P_ab` vertex: supports on the axes, `X(π x) = t_x X(x)`, `Y(π x) = -t_x Y(x)`. -/
lemma rows_P {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) (a b : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ M - 1) (y y' : QVec)
    (hy : (e (max 1 (2 * a - 2)) - e (2 * b), y) ∈ O) (hy' : (e (2 * a - 1) - e (2 * b + 1), y') ∈ O) :
    (∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (y - y') s = 0) ∧
    (∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (y + y') s = 0) ∧
    (∀ x : Fin (2 * M), (y - y') ((p.1 x : ℤ) + 1) = 1 * tsgn (p.2 x) * (y - y') ((x : ℤ) + 1)) ∧
    (∀ x : Fin (2 * M), (y + y') ((p.1 x : ℤ) + 1) = -1 * tsgn (p.2 x) * (y + y') ((x : ℤ) + 1)) := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨g, -, hg⟩ := kvert_realiser hM hO
  have hyg : y = spAct g (rowPa a b) := hg _ hy _ (lam_Pa hM' a b h1 h2 h3)
  have hyg' : y' = spAct g (rowPb a b) := hg _ hy' _ (lam_Pb hM' a b h1 h2 h3)
  have hcl := (closure M hM d p O hO).2.2.2.2 a b y y' h1 h2 h3 hy hy'
  have hX : spAct p (y - y') = (1 : ℚ) • (y - y') := by
    rw [spAct_sub, one_smul, ← neg_neg (spAct p y), ← neg_neg (spAct p y'), hcl.1, hcl.2]; abel
  have hY : spAct p (y + y') = (-1 : ℚ) • (y + y') := by
    rw [spAct_add, neg_one_smul, ← neg_neg (spAct p y), ← neg_neg (spAct p y'), hcl.1, hcl.2]; abel
  have hsupX : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (y - y') s = 0 := by
    intro s hs; rw [Pi.sub_apply, hyg, hyg', spAct_out g _ s hs, spAct_out g _ s hs, sub_zero]
  have hsupY : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (y + y') s = 0 := by
    intro s hs; rw [Pi.add_apply, hyg, hyg', spAct_out g _ s hs, spAct_out g _ s hs, add_zero]
  exact ⟨hsupX, hsupY, (row_eq_iff p 1 (by norm_num) _ hsupX).mp hX, (row_eq_iff p (-1) (by norm_num) _ hsupY).mp hY⟩

/-- Two `P_ab` vertices with the same mixed support and the same left and right base signs are equal. -/
theorem vertex_unique_P {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O O' : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) (hO' : IsKVertex M d p O') {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ}
    {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos) (a b : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ M - 1)
    (y1 y1' y2 y2' : QVec)
    (hy1 : (e (max 1 (2 * a - 2)) - e (2 * b), y1) ∈ O) (hy1' : (e (2 * a - 1) - e (2 * b + 1), y1') ∈ O)
    (hy2 : (e (max 1 (2 * a - 2)) - e (2 * b), y2) ∈ O') (hy2' : (e (2 * a - 1) - e (2 * b + 1), y2') ∈ O')
    (hS : cycSupp cyc (y1 - y1') = cycSupp cyc (y2 - y2')) (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C)
    (hbX : ∀ C ∈ cycSupp cyc (y1 - y1'), (y1 - y1') ((bs C : ℤ) + 1) = (y2 - y2') ((bs C : ℤ) + 1))
    (hbY : ∀ C ∈ cycSupp cyc (y1 - y1'), (y1 + y1') ((bs C : ℤ) + 1) = (y2 + y2') ((bs C : ℤ) + 1)) :
    O = O' := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨hs1X, hs1Y, hr1X, hr1Y⟩ := rows_P hM hO a b h1 h2 h3 y1 y1' hy1 hy1'
  obtain ⟨hs2X, hs2Y, hr2X, hr2Y⟩ := rows_P hM hO' a b h1 h2 h3 y2 y2' hy2 hy2'
  have hm1 := (mixed_P hM hO hE a b h1 h2 h3 y1 y1' hy1 hy1').1
  have hm2 := (mixed_P hM hO' hE a b h1 h2 h3 y2 y2' hy2 hy2').1
  have hX : y1 - y1' = y2 - y2' := row_unique hE 1 _ _ hs1X hs2X hr1X hr2X hS bs hb hbX
  have hSY : cycSupp cyc (y1 + y1') = cycSupp cyc (y2 + y2') := by rw [hm1, hm2, hS]
  have hY : y1 + y1' = y2 + y2' :=
    row_unique hE (-1) _ _ hs1Y hs2Y hr1Y hr2Y hSY bs hb (by rw [hm1]; exact hbY)
  have hy : y1 = y2 := by
    funext z
    have hx := congrFun hX z
    have hy := congrFun hY z
    simp only [Pi.sub_apply, Pi.add_apply] at hx hy
    linarith
  have hy' : y1' = y2' := by
    funext z
    have hx := congrFun hX z
    have hy := congrFun hY z
    simp only [Pi.sub_apply, Pi.add_apply] at hx hy
    linarith
  have hσ := sig_Pa hM' a b h1 h2 h3
  rw [vertex_pair_eq hM hO hy1 (by rw [hσ]; exact hy1'), vertex_pair_eq hM hO' hy2 (by rw [hσ]; exact hy2'), hy, hy']

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The base sign of an optional sign: `+1` for `some true`, `-1` otherwise. -/
def sgnQ (o : Option Bool) : ℚ := if o = some true then 1 else -1

lemma sgnQ_pm (o : Option Bool) : sgnQ o = 1 ∨ sgnQ o = -1 := by
  unfold sgnQ; split_ifs <;> simp

/-- `HasLabel O x`: the vertex `O` carries the label `x` (rows `X = -y` on `N_i`, `X = -(y + y')` on `N_M`, `Y = y` on `U_j`,
`Y = y + y'` on `U_1`, `X = y_α - y_β` and `Y = y_α + y_β` on `P_ab` with the interval `[a, b]` of the label; supported cycles
the label's support; the row values at the base axes `bs C` are the label's signs). -/
def HasLabel (M : ℕ) {t : ℕ} (cyc : Fin t → Finset (Fin (2 * M))) (bs : Fin t → Fin (2 * M))
    (O : Finset (Vec × QVec)) : L57J.Lab t (2 * M) → Prop
  | Sum.inl (S, f) => ∃ X : QVec,
      ((∃ i : ℤ, 1 ≤ i ∧ i < (M : ℤ) ∧ ∃ y, (- asimp (M : ℤ) (2 * i - 1), y) ∈ O ∧ X = - y) ∨
        (∃ y y', (- asimp (M : ℤ) (2 * (M : ℤ) - 1), y) ∈ O ∧ (- asimp (M : ℤ) (2 * (M : ℤ)), y') ∈ O ∧ X = - (y + y'))) ∧
      cycSupp cyc X = S ∧ ∀ C ∈ S, X ((bs C : ℤ) + 1) = sgnQ (f C)
  | Sum.inr (Sum.inl (S, g)) => ∃ Y : QVec,
      ((∃ j : ℤ, 2 ≤ j ∧ j ≤ (M : ℤ) ∧ ∃ y, (e (2 * j - 2) + e (2 * j - 1), y) ∈ O ∧ Y = y) ∨
        (∃ y y', (e 1 - e (2 * (M : ℤ)), y) ∈ O ∧ (e 1 + e (2 * (M : ℤ)), y') ∈ O ∧ Y = y + y')) ∧
      cycSupp cyc Y = S ∧ ∀ C ∈ S, Y ((bs C : ℤ) + 1) = sgnQ (g C)
  | Sum.inr (Sum.inr (S, f, g, a, b)) => ∃ y y' : QVec,
      (e (max 1 (2 * ((a : ℕ) : ℤ) - 2)) - e (2 * ((b : ℕ) : ℤ)), y) ∈ O ∧
      (e (2 * ((a : ℕ) : ℤ) - 1) - e (2 * ((b : ℕ) : ℤ) + 1), y') ∈ O ∧
      cycSupp cyc (y - y') = S ∧
      ∀ C ∈ S, (y - y') ((bs C : ℤ) + 1) = sgnQ (f C) ∧ (y + y') ((bs C : ℤ) + 1) = sgnQ (g C)

/-- A support inside `E` has even weight. -/
lemma wt_even_E {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (S : Finset (Fin t)) (hS : S ⊆ AI.setE L pos) :
    AI.wt L S % 2 = 0 := by
  have h0 : ∀ C ∈ S, L C % 2 = 0 := by
    intro C hC
    have := hS hC
    simp only [AI.setE, mem_filter, mem_univ, true_and, AI.IsE] at this
    exact this.2
  unfold AI.wt
  rw [Finset.sum_nat_mod, Finset.sum_eq_zero h0, Nat.zero_mod]

/-- Every label of `J_(1,1)` is carried by a vertex of `K(p)`. -/
theorem label_realised {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    (hp : ∏ i : Fin (2 * M), tsgn (p.2 i) = -1) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ}
    {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos) (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C)
    (x : L57J.Lab t (2 * M)) (hx : L57J.IsLabel (2 * M) L pos x) :
    ∃ O ∈ Kverts M d p, HasLabel M cyc bs O x := by
  rcases x with ⟨S, f⟩ | ⟨S, g⟩ | ⟨S, f, g, a, b⟩
  · obtain ⟨-, hwle, hsub, hodd, -⟩ := hx
    by_cases hlt : AI.wt L S < 2 * M - 1
    · obtain ⟨g, -, hv, hS, hbv⟩ := exists_vertex_N hM d hE S hsub ((AI.wt L S + 1) / 2 : ℕ) (by omega) (by omega)
        (by omega) bs hb (fun C => sgnQ (f C)) (fun C => sgnQ_pm _)
      refine ⟨_, (mem_Kverts hM d p _).mpr hv, - spAct g (rowN ((AI.wt L S + 1) / 2 : ℕ)),
        Or.inl ⟨((AI.wt L S + 1) / 2 : ℕ), by omega, by omega, _, mem_singleton_self _, rfl⟩, hS, hbv⟩
    · obtain ⟨g, -, hv, hS, hbv⟩ := exists_vertex_NM hM hd hp hE S hsub (by omega) bs hb (fun C => sgnQ (f C))
        (fun C => sgnQ_pm _)
      refine ⟨_, (mem_Kverts hM d p _).mpr hv, _, Or.inr ⟨_, _, mem_insert_self _ _,
        mem_insert_of_mem (mem_singleton_self _), rfl⟩, hS, hbv⟩
  · obtain ⟨hne, hwle, hsub, hodd, -⟩ := hx
    have hw1 : 1 ≤ AI.wt L S := by omega
    by_cases hlt : AI.wt L S < 2 * M - 1
    · obtain ⟨g', -, hv, hS, hbv⟩ := exists_vertex_U hM d hE S hsub ((M : ℤ) + 1 - ((AI.wt L S + 1) / 2 : ℕ))
        (by omega) (by omega) (by omega) bs hb (fun C => sgnQ (g C)) (fun C => sgnQ_pm _)
      refine ⟨_, (mem_Kverts hM d p _).mpr hv, _,
        Or.inl ⟨(M : ℤ) + 1 - ((AI.wt L S + 1) / 2 : ℕ), by omega, by omega, _, mem_singleton_self _, rfl⟩, hS, hbv⟩
    · obtain ⟨g', -, hv, hS, hbv⟩ := exists_vertex_U1 hM hd hp hE S hsub (by omega) bs hb (fun C => sgnQ (g C))
        (fun C => sgnQ_pm _)
      refine ⟨_, (mem_Kverts hM d p _).mpr hv, _, Or.inr ⟨_, _, mem_insert_self _ _,
        mem_insert_of_mem (mem_singleton_self _), rfl⟩, hS, hbv⟩
  · obtain ⟨-, hsub, -, -, ha1, hab, hbM, hwab⟩ := hx
    have hev := wt_even_E L pos S hsub
    obtain ⟨g', -, hv, hS, hbv⟩ := exists_vertex_P hM hd hE S hsub ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) (by omega) (by omega)
      (by omega) (by omega) bs hb (fun C => sgnQ (f C)) (fun C => sgnQ (g C)) (fun C => sgnQ_pm _) (fun C => sgnQ_pm _)
    exact ⟨_, (mem_Kverts hM d p _).mpr hv, _, _, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), hS, hbv⟩

/-- Two vertices of `K(p)` carrying the same label are equal. -/
theorem label_inj {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C) (x : L57J.Lab t (2 * M)) (hx : L57J.IsLabel (2 * M) L pos x)
    (O O' : Finset (Vec × QVec))
    (hO : O ∈ Kverts M d p) (hO' : O' ∈ Kverts M d p) (h : HasLabel M cyc bs O x) (h' : HasLabel M cyc bs O' x) :
    O = O' := by
  rw [mem_Kverts hM] at hO hO'
  rcases x with ⟨S, f⟩ | ⟨S, g⟩ | ⟨S, f, g, a, b⟩
  · obtain ⟨X, hX | hX, hXS, hXb⟩ := h <;> obtain ⟨X', hX' | hX', hXS', hXb'⟩ := h'
    · obtain ⟨i, h1, h2, y, hy, rfl⟩ := hX
      obtain ⟨i', h1', h2', y', hy', rfl⟩ := hX'
      have hw := (left_N hM hO hE i h1 h2 y hy).2.1
      have hw' := (left_N hM hO' hE i' h1' h2' y' hy').2.1
      rw [hXS] at hw; rw [hXS'] at hw'
      have hii : i' = i := by omega
      subst hii
      exact vertex_unique_N hM hO hO' hE i' h1 h2 y y' hy hy' (by rw [hXS, hXS']) bs hb
        (fun C hC => by rw [hXS] at hC; rw [hXb C hC, hXb' C hC])
    · obtain ⟨i, h1, h2, y, hy, rfl⟩ := hX
      obtain ⟨y1, y1', hy1, hy1', rfl⟩ := hX'
      have hw := (left_N hM hO hE i h1 h2 y hy).2.1
      have hw' := (left_NM hM hO' hE y1 y1' hy1 hy1').2.1
      rw [hXS] at hw; rw [hXS'] at hw'
      omega
    · obtain ⟨y1, y1', hy1, hy1', rfl⟩ := hX
      obtain ⟨i, h1, h2, y, hy, rfl⟩ := hX'
      have hw := (left_N hM hO' hE i h1 h2 y hy).2.1
      have hw' := (left_NM hM hO hE y1 y1' hy1 hy1').2.1
      rw [hXS'] at hw; rw [hXS] at hw'
      omega
    · obtain ⟨y1, y1', hy1, hy1', rfl⟩ := hX
      obtain ⟨y2, y2', hy2, hy2', rfl⟩ := hX'
      exact vertex_unique_NM hM hO hO' hE y1 y1' y2 y2' hy1 hy1' hy2 hy2' (by rw [hXS, hXS']) bs hb
        (fun C hC => by rw [hXS] at hC; rw [hXb C hC, hXb' C hC])
  · obtain ⟨Y, hY | hY, hYS, hYb⟩ := h <;> obtain ⟨Y', hY' | hY', hYS', hYb'⟩ := h'
    · obtain ⟨j, h1, h2, y, hy, hYy⟩ := hY
      rw [hYy] at hYS hYb
      obtain ⟨j', h1', h2', y', hy', hYy'⟩ := hY'
      rw [hYy'] at hYS' hYb'
      have hw := (right_U hM hO hE j h1 h2 y hy).2.1
      have hw' := (right_U hM hO' hE j' h1' h2' y' hy').2.1
      rw [hYS] at hw; rw [hYS'] at hw'
      have hjj : j' = j := by omega
      subst hjj
      exact vertex_unique_U hM hO hO' hE j' h1 h2 y y' hy hy' (by rw [hYS, hYS']) bs hb
        (fun C hC => by rw [hYS] at hC; rw [hYb C hC, hYb' C hC])
    · obtain ⟨j, h1, h2, y, hy, hYy⟩ := hY
      rw [hYy] at hYS hYb
      obtain ⟨y1, y1', hy1, hy1', rfl⟩ := hY'
      have hw := (right_U hM hO hE j h1 h2 y hy).2.1
      have hw' := (right_U1 hM hO' hE y1 y1' hy1 hy1').2.1
      rw [hYS] at hw; rw [hYS'] at hw'
      omega
    · obtain ⟨y1, y1', hy1, hy1', rfl⟩ := hY
      obtain ⟨j, h1, h2, y, hy, hYy⟩ := hY'
      rw [hYy] at hYS' hYb'
      have hw := (right_U hM hO' hE j h1 h2 y hy).2.1
      have hw' := (right_U1 hM hO hE y1 y1' hy1 hy1').2.1
      rw [hYS'] at hw; rw [hYS] at hw'
      omega
    · obtain ⟨y1, y1', hy1, hy1', rfl⟩ := hY
      obtain ⟨y2, y2', hy2, hy2', rfl⟩ := hY'
      exact vertex_unique_U1 hM hO hO' hE y1 y1' y2 y2' hy1 hy1' hy2 hy2' (by rw [hYS, hYS']) bs hb
        (fun C hC => by rw [hYS] at hC; rw [hYb C hC, hYb' C hC])
  · obtain ⟨y1, y1', hy1, hy1', hS1, hb1⟩ := h
    obtain ⟨y2, y2', hy2, hy2', hS2, hb2⟩ := h'
    obtain ⟨-, -, -, -, ha1, hab, hbM, -⟩ := hx
    have h1 : 1 ≤ ((a : ℕ) : ℤ) := by omega
    have h2 : ((a : ℕ) : ℤ) ≤ ((b : ℕ) : ℤ) := by omega
    have h3 : ((b : ℕ) : ℤ) ≤ (M : ℤ) - 1 := by omega
    exact vertex_unique_P hM hO hO' hE _ _ h1 h2 h3 y1 y1' y2 y2' hy1 hy1' hy2 hy2' (by rw [hS1, hS2]) bs hb
      (fun C hC => by rw [hS1] at hC; rw [(hb1 C hC).1, (hb2 C hC).1])
      (fun C hC => by rw [hS1] at hC; rw [(hb1 C hC).2, (hb2 C hC).2])

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- Evaluate a vector identity at one coordinate and decide it. -/
local macro "vtac " h:term:max c:term:max : tactic =>
  `(tactic| (have hc := congrFun $h $c; simp only [asimp_ev, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, L57C1.e] at hc; all_goals first | omega | (split_ifs at hc <;> omega)))

/-- The image of a row with values in `{0, 1, -1}` has values in `{0, 1, -1}`. -/
lemma spAct_pm {n : ℕ} (g : SPerm n) (u : QVec)
    (hu : ∀ x : Fin n, u ((x : ℤ) + 1) = 0 ∨ u ((x : ℤ) + 1) = 1 ∨ u ((x : ℤ) + 1) = -1) (x : Fin n) :
    spAct g u ((x : ℤ) + 1) = 0 ∨ spAct g u ((x : ℤ) + 1) = 1 ∨ spAct g u ((x : ℤ) + 1) = -1 := by
  have h := spAct_at g u (g.1.symm x)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  rcases hu (g.1.symm x) with h' | h' | h' <;> rw [h'] <;> unfold tsgn <;> split_ifs <;> norm_num

/-- The signs of a row read at the base axes, on a set `S` of cycles. -/
def sgnOf {n t : ℕ} (bs : Fin t → Fin n) (X : QVec) (S : Finset (Fin t)) : Fin t → Option Bool :=
  fun C => if C ∈ S then some (decide (X ((bs C : ℤ) + 1) = 1)) else none

lemma dom_sgnOf {n t : ℕ} (bs : Fin t → Fin n) (X : QVec) (S : Finset (Fin t)) : AI.dom (sgnOf bs X S) = S := by
  ext C
  unfold AI.dom
  rw [mem_filter]
  unfold sgnOf
  by_cases h : C ∈ S
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => ⟨mem_univ _, by simp⟩⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd rfl h'.2, fun h' => absurd h' h⟩

/-- On a supported cycle the row value at the base axis is the sign read there. -/
lemma read_sign {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (ε : ℚ) (hε : ε ≠ 0) (X : QVec)
    (h : ∀ i : Fin n, X ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * X ((i : ℤ) + 1))
    (hpm : ∀ x : Fin n, X ((x : ℤ) + 1) = 0 ∨ X ((x : ℤ) + 1) = 1 ∨ X ((x : ℤ) + 1) = -1)
    (bs : Fin t → Fin n) (hb : ∀ C, bs C ∈ cyc C) (S : Finset (Fin t)) (hS : cycSupp cyc X = S) :
    ∀ C ∈ S, X ((bs C : ℤ) + 1) = sgnQ (sgnOf bs X S C) := by
  intro C hC
  have hin := cyc_sub_supp hE ε hε X h C (by rw [hS]; exact hC) (hb C)
  rw [mem_supp] at hin
  simp only [sgnOf, if_pos hC, sgnQ]
  rcases hpm (bs C) with h0 | h0 | h0
  · exact absurd h0 hin
  · rw [h0]; simp
  · rw [h0]; norm_num

/-- Two sign functions with domain `S` and the same base signs are equal. -/
lemma opt_eq {t : ℕ} (f f' : Fin t → Option Bool) (S : Finset (Fin t)) (hf : AI.dom f = S) (hf' : AI.dom f' = S)
    (h : ∀ C ∈ S, sgnQ (f C) = sgnQ (f' C)) : f = f' := by
  funext C
  have hd : ∀ (g : Fin t → Option Bool), AI.dom g = S → (g C ≠ none ↔ C ∈ S) := by
    intro g hg
    rw [← hg]; unfold AI.dom; rw [mem_filter]; exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  by_cases hC : C ∈ S
  · have h1 := (hd f hf).mpr hC
    have h2 := (hd f' hf').mpr hC
    have h3 := h C hC
    cases hv : f C with
    | none => exact absurd hv h1
    | some v =>
      cases hv' : f' C with
      | none => exact absurd hv' h2
      | some v' =>
        rw [hv, hv'] at h3
        cases v <;> cases v' <;> simp [sgnQ] at h3 ⊢ <;> norm_num at h3
  · have h1 : f C = none := by by_contra h0; exact hC ((hd f hf).mp h0)
    have h2 : f' C = none := by by_contra h0; exact hC ((hd f' hf').mp h0)
    rw [h1, h2]

/-- The attachment of a root in a vertex is unique. -/
lemma att_eq {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {α : Vec} {y y' : QVec} (hy : (α, y) ∈ O) (hy' : (α, y') ∈ O) : y = y' :=
  congrArg Prod.snd ((cpf_attach hM hO.2).1 _ hy _ hy' rfl)

/-! ## The carrier is read off from one root -/

lemma kind_N {M : ℤ} (hM : 2 ≤ M) (LL : L57C1.Lab) (hLL : LabValid M LL) (i : ℤ) (h1 : 1 ≤ i) (h2 : i < M)
    (h : - asimp M (2 * i - 1) ∈ carrier M LL) : LL = .N i := by
  rcases LL with k | k | ⟨a, b⟩
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    split_ifs at h with hk
    · have h' := Set.mem_singleton_iff.mp h
      have : k = i := by vtac h' (2 * i - 1)
      rw [this]
    · rcases Set.mem_insert_iff.mp h with h' | h'
      · exfalso; vtac h' (2 * i - 1)
      · have h'' := Set.mem_singleton_iff.mp h'
        exfalso; vtac h'' (2 * i - 1)
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    split_ifs at h with hk
    · exact absurd (Set.mem_singleton_iff.mp h).symm (posp_ne (by omega) (by omega) _)
    · rcases Set.mem_insert_iff.mp h with h' | h'
      · exact absurd h'.symm (posm_ne (by omega) (by omega) _)
      · exact absurd (Set.mem_singleton_iff.mp h').symm (posp_ne (by omega) (by omega) _)
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    rcases Set.mem_insert_iff.mp h with h' | h'
    · exact absurd h'.symm (posm_ne (by omega) (by omega) _)
    · exact absurd (Set.mem_singleton_iff.mp h').symm (posm_ne (by omega) (by omega) _)

lemma kind_NM {M : ℤ} (hM : 2 ≤ M) (LL : L57C1.Lab) (hLL : LabValid M LL)
    (h : - asimp M (2 * M - 1) ∈ carrier M LL) : LL = .N M := by
  rcases LL with k | k | ⟨a, b⟩
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    split_ifs at h with hk
    · have h' := Set.mem_singleton_iff.mp h
      exfalso; vtac h' (2 * M - 1)
    · have : k = M := by omega
      rw [this]
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    split_ifs at h with hk
    · exact absurd (Set.mem_singleton_iff.mp h).symm (posp_ne (by omega) (by omega) _)
    · rcases Set.mem_insert_iff.mp h with h' | h'
      · exact absurd h'.symm (posm_ne (by omega) (by omega) _)
      · exact absurd (Set.mem_singleton_iff.mp h').symm (posp_ne (by omega) (by omega) _)
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    rcases Set.mem_insert_iff.mp h with h' | h'
    · exact absurd h'.symm (posm_ne (by omega) (by omega) _)
    · exact absurd (Set.mem_singleton_iff.mp h').symm (posm_ne (by omega) (by omega) _)

lemma kind_U {M : ℤ} (hM : 2 ≤ M) (LL : L57C1.Lab) (hLL : LabValid M LL) (j : ℤ) (h1 : 2 ≤ j) (h2 : j ≤ M)
    (h : e (2 * j - 2) + e (2 * j - 1) ∈ carrier M LL) : LL = .U j := by
  rcases LL with k | k | ⟨a, b⟩
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    split_ifs at h with hk
    · exact absurd (Set.mem_singleton_iff.mp h) (posp_ne (by omega) (by omega) _)
    · rcases Set.mem_insert_iff.mp h with h' | h'
      · exact absurd h' (posp_ne (by omega) (by omega) _)
      · exact absurd (Set.mem_singleton_iff.mp h') (posp_ne (by omega) (by omega) _)
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    split_ifs at h with hk
    · have h' := Set.mem_singleton_iff.mp h
      have : k = j := by vtac h' (2 * j - 1)
      rw [this]
    · rcases Set.mem_insert_iff.mp h with h' | h'
      · exfalso; vtac h' (2 * M)
      · have h'' := Set.mem_singleton_iff.mp h'
        exfalso; vtac h'' (2 * M)
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    rcases Set.mem_insert_iff.mp h with h' | h'
    · exfalso; vtac h' (2 * b)
    · have h'' := Set.mem_singleton_iff.mp h'
      exfalso; vtac h'' (2 * b + 1)

lemma kind_U1 {M : ℤ} (hM : 2 ≤ M) (LL : L57C1.Lab) (hLL : LabValid M LL)
    (h : e 1 - e (2 * M) ∈ carrier M LL) : LL = .U 1 := by
  rcases LL with k | k | ⟨a, b⟩
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    split_ifs at h with hk
    · exact absurd (Set.mem_singleton_iff.mp h) (posm_ne (by omega) (by omega) _)
    · rcases Set.mem_insert_iff.mp h with h' | h'
      · exact absurd h' (posm_ne (by omega) (by omega) _)
      · exact absurd (Set.mem_singleton_iff.mp h') (posm_ne (by omega) (by omega) _)
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    split_ifs at h with hk
    · have h' := Set.mem_singleton_iff.mp h
      exfalso; vtac h' (2 * M)
    · have : k = 1 := by omega
      rw [this]
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    rcases Set.mem_insert_iff.mp h with h' | h'
    · exfalso; vtac h' (2 * M)
    · have h'' := Set.mem_singleton_iff.mp h'
      exfalso; vtac h'' (2 * M)

lemma kind_P {M : ℤ} (hM : 2 ≤ M) (LL : L57C1.Lab) (hLL : LabValid M LL) (a b : ℤ) (h1 : 1 ≤ a) (h2 : a ≤ b)
    (h3 : b ≤ M - 1) (h : e (max 1 (2 * a - 2)) - e (2 * b) ∈ carrier M LL) : LL = .P a b := by
  rcases LL with k | k | ⟨a', b'⟩
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    split_ifs at h with hk
    · exact absurd (Set.mem_singleton_iff.mp h) (posm_ne (by omega) (by omega) _)
    · rcases Set.mem_insert_iff.mp h with h' | h'
      · exact absurd h' (posm_ne (by omega) (by omega) _)
      · exact absurd (Set.mem_singleton_iff.mp h') (posm_ne (by omega) (by omega) _)
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    split_ifs at h with hk
    · have h' := Set.mem_singleton_iff.mp h
      exfalso; vtac h' (2 * b)
    · rcases Set.mem_insert_iff.mp h with h' | h'
      · exfalso; vtac h' (2 * M)
      · have h'' := Set.mem_singleton_iff.mp h'
        exfalso; vtac h'' (2 * M)
  · simp only [LabValid] at hLL
    simp only [carrier] at h
    rcases Set.mem_insert_iff.mp h with h' | h'
    · have hb : b' = b := by vtac h' (2 * b)
      subst hb
      have ha : a' = a := by vtac h' (max 1 (2 * a - 2))
      rw [ha]
    · have h'' := Set.mem_singleton_iff.mp h'
      exfalso; vtac h'' (2 * b)

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- Every vertex of `K(p)` carries a label of `J_(1,1)`. -/
theorem vertex_label {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C) (O : Finset (Vec × QVec)) (hO : O ∈ Kverts M d p) :
    ∃ x : L57J.Lab t (2 * M), L57J.IsLabel (2 * M) L pos x ∧ HasLabel M cyc bs O x := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  rw [mem_Kverts hM] at hO
  obtain ⟨LL, hLL, g, hg, -, hcar⟩ := kvert_form hM hd hO
  rcases LL with i | j | ⟨a, b⟩
  · obtain ⟨h1, h2⟩ := hLL
    by_cases hi : i < (M : ℤ)
    · have hy := hcar (- asimp (M : ℤ) (2 * i - 1)) (by simp only [carrier, if_pos hi]; exact Set.mem_singleton _)
      rw [lamv_eq hM' (lam_N hM' i h1 hi)] at hy
      obtain ⟨y, hyd⟩ : ∃ y, y = spAct g (rowN i) := ⟨_, rfl⟩
      rw [← hyd] at hy
      have hcl : spAct p y = y := (closure M hM d p O hO).1 i y h1 hi hy
      have hX0 : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (- y) s = 0 := by
        intro s hs; rw [Pi.neg_apply, hyd, spAct_out g _ s hs, neg_zero]
      have hrow := (row_eq_iff p 1 (by norm_num) (- y) hX0).mp (by rw [spAct_neg, hcl, one_smul])
      have hpm : ∀ x : Fin (2 * M), (- y) ((x : ℤ) + 1) = 0 ∨ (- y) ((x : ℤ) + 1) = 1 ∨
          (- y) ((x : ℤ) + 1) = -1 := by
        rw [hyd, ← spAct_neg]
        exact spAct_pm g _ (fun x => by simp only [Pi.neg_apply, rowN]; split_ifs <;> norm_num)
      exact ⟨Sum.inl (cycSupp cyc (- y), sgnOf bs (- y) (cycSupp cyc (- y))),
        (label_N hM hO hE i h1 hi y hy _ (dom_sgnOf _ _ _)).1, - y, Or.inl ⟨i, h1, hi, y, hy, rfl⟩, rfl,
        read_sign hE 1 one_ne_zero _ hrow hpm bs hb _ rfl⟩
    · have hy := hcar (- asimp (M : ℤ) (2 * (M : ℤ) - 1))
        (by simp only [carrier, if_neg hi]; exact Set.mem_insert _ _)
      have hy' := hcar (- asimp (M : ℤ) (2 * (M : ℤ)))
        (by simp only [carrier, if_neg hi]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [lamv_eq hM' (lam_Na hM')] at hy
      rw [lamv_eq hM' (lam_Nb hM')] at hy'
      obtain ⟨y, hyd⟩ : ∃ y, y = spAct g (rowNa M) := ⟨_, rfl⟩
      obtain ⟨y', hyd'⟩ : ∃ y', y' = spAct g (rowNb M) := ⟨_, rfl⟩
      rw [← hyd] at hy
      rw [← hyd'] at hy'
      have hcl := (closure M hM d p O hO).2.1 y y' hy hy'
      have hX0 : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (- (y + y')) s = 0 := by
        intro s hs; rw [Pi.neg_apply, Pi.add_apply, hyd, hyd', spAct_out g _ s hs, spAct_out g _ s hs, add_zero, neg_zero]
      have hrow := (row_eq_iff p 1 (by norm_num) (- (y + y')) hX0).mp
        (by rw [spAct_neg, spAct_add, hcl.1, hcl.2, one_smul, add_comm])
      have hpm : ∀ x : Fin (2 * M), (- (y + y')) ((x : ℤ) + 1) = 0 ∨ (- (y + y')) ((x : ℤ) + 1) = 1 ∨
          (- (y + y')) ((x : ℤ) + 1) = -1 := by
        rw [hyd, hyd', ← spAct_add, ← spAct_neg]
        exact spAct_pm g _ (fun x => by simp only [Pi.neg_apply, Pi.add_apply, rowNa, rowNb]; split_ifs <;> norm_num)
      exact ⟨Sum.inl (cycSupp cyc (- (y + y')), sgnOf bs (- (y + y')) (cycSupp cyc (- (y + y')))),
        (label_NM hM hO hE y y' hy hy' _ (dom_sgnOf _ _ _)).1, - (y + y'), Or.inr ⟨y, y', hy, hy', rfl⟩, rfl,
        read_sign hE 1 one_ne_zero _ hrow hpm bs hb _ rfl⟩
  · obtain ⟨h1, h2⟩ := hLL
    by_cases hj : 1 < j
    · have hy := hcar (e (2 * j - 2) + e (2 * j - 1)) (by simp only [carrier, if_pos hj]; exact Set.mem_singleton _)
      rw [lamv_eq hM' (lam_U hM' j (by omega) h2)] at hy
      obtain ⟨y, hyd⟩ : ∃ y, y = spAct g (rowU M j) := ⟨_, rfl⟩
      rw [← hyd] at hy
      have hcl : - spAct p y = y := (closure M hM d p O hO).2.2.1 j y (by omega) h2 hy
      have hX0 : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → y s = 0 := by
        intro s hs; rw [hyd, spAct_out g _ s hs]
      have hrow := (row_eq_iff p (-1) (by norm_num) y hX0).mp (by rw [neg_one_smul]; exact neg_eq_iff_eq_neg.mp hcl)
      have hpm : ∀ x : Fin (2 * M), y ((x : ℤ) + 1) = 0 ∨ y ((x : ℤ) + 1) = 1 ∨ y ((x : ℤ) + 1) = -1 := by
        rw [hyd]
        exact spAct_pm g _ (fun x => by simp only [rowU]; split_ifs <;> norm_num)
      exact ⟨Sum.inr (Sum.inl (cycSupp cyc y, sgnOf bs y (cycSupp cyc y))),
        (label_U hM hO hE j (by omega) h2 y hy _ (dom_sgnOf _ _ _)).1, y, Or.inl ⟨j, by omega, h2, y, hy, rfl⟩, rfl,
        read_sign hE (-1) (by norm_num) _ hrow hpm bs hb _ rfl⟩
    · have hy := hcar (e 1 - e (2 * (M : ℤ))) (by simp only [carrier, if_neg hj]; exact Set.mem_insert _ _)
      have hy' := hcar (e 1 + e (2 * (M : ℤ)))
        (by simp only [carrier, if_neg hj]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [lamv_eq hM' (lam_U1m hM')] at hy
      rw [lamv_eq hM' (lam_U1p hM')] at hy'
      obtain ⟨y, hyd⟩ : ∃ y, y = spAct g (rowU1 M (-1)) := ⟨_, rfl⟩
      obtain ⟨y', hyd'⟩ : ∃ y', y' = spAct g (rowU1 M 1) := ⟨_, rfl⟩
      rw [← hyd] at hy
      rw [← hyd'] at hy'
      have hcl := (closure M hM d p O hO).2.2.2.1 y y' hy hy'
      have hX0 : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (y + y') s = 0 := by
        intro s hs; rw [Pi.add_apply, hyd, hyd', spAct_out g _ s hs, spAct_out g _ s hs, add_zero]
      have hrow := (row_eq_iff p (-1) (by norm_num) (y + y') hX0).mp
        (by rw [spAct_add, neg_eq_iff_eq_neg.mp hcl.1, neg_eq_iff_eq_neg.mp hcl.2, neg_one_smul]; abel)
      have hpm : ∀ x : Fin (2 * M), (y + y') ((x : ℤ) + 1) = 0 ∨ (y + y') ((x : ℤ) + 1) = 1 ∨
          (y + y') ((x : ℤ) + 1) = -1 := by
        rw [hyd, hyd', ← spAct_add]
        exact spAct_pm g _ (fun x => by simp only [Pi.add_apply, rowU1]; split_ifs <;> norm_num)
      exact ⟨Sum.inr (Sum.inl (cycSupp cyc (y + y'), sgnOf bs (y + y') (cycSupp cyc (y + y')))),
        (label_U1 hM hO hE y y' hy hy' _ (dom_sgnOf _ _ _)).1, y + y', Or.inr ⟨y, y', hy, hy', rfl⟩, rfl,
        read_sign hE (-1) (by norm_num) _ hrow hpm bs hb _ rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hLL
    obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = a' := ⟨a.toNat, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = b' := ⟨b.toNat, by omega⟩
    have hy := hcar (e (max 1 (2 * (a' : ℤ) - 2)) - e (2 * (b' : ℤ))) (by simp only [carrier]; exact Set.mem_insert _ _)
    have hy' := hcar (e (2 * (a' : ℤ) - 1) - e (2 * (b' : ℤ) + 1))
      (by simp only [carrier]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [lamv_eq hM' (lam_Pa hM' _ _ h1 h2 h3)] at hy
    rw [lamv_eq hM' (lam_Pb hM' _ _ h1 h2 h3)] at hy'
    obtain ⟨y, hyd⟩ : ∃ y, y = spAct g (rowPa (a' : ℤ) (b' : ℤ)) := ⟨_, rfl⟩
    obtain ⟨y', hyd'⟩ : ∃ y', y' = spAct g (rowPb (a' : ℤ) (b' : ℤ)) := ⟨_, rfl⟩
    rw [← hyd] at hy
    rw [← hyd'] at hy'
    obtain ⟨-, -, hrX, hrY⟩ := rows_P hM hO _ _ h1 h2 h3 y y' hy hy'
    have hSY := (mixed_P hM hO hE _ _ h1 h2 h3 y y' hy hy').1
    have hpmX : ∀ x : Fin (2 * M), (y - y') ((x : ℤ) + 1) = 0 ∨ (y - y') ((x : ℤ) + 1) = 1 ∨
        (y - y') ((x : ℤ) + 1) = -1 := by
      rw [hyd, hyd', ← spAct_sub]
      exact spAct_pm g _ (fun x => by simp only [Pi.sub_apply, rowPa, rowPb]; split_ifs <;> (try norm_num) <;> omega)
    have hpmY : ∀ x : Fin (2 * M), (y + y') ((x : ℤ) + 1) = 0 ∨ (y + y') ((x : ℤ) + 1) = 1 ∨
        (y + y') ((x : ℤ) + 1) = -1 := by
      rw [hyd, hyd', ← spAct_add]
      exact spAct_pm g _ (fun x => by simp only [Pi.add_apply, rowPa, rowPb]; split_ifs <;> (try norm_num) <;> omega)
    have hlab := label_P hM hO hE a' b' (by omega) (by omega) (by omega) y y' hy hy'
      (sgnOf bs (y - y') (cycSupp cyc (y - y'))) (sgnOf bs (y + y') (cycSupp cyc (y - y')))
      (dom_sgnOf _ _ _) (dom_sgnOf _ _ _)
    refine ⟨Sum.inr (Sum.inr (cycSupp cyc (y - y'), sgnOf bs (y - y') (cycSupp cyc (y - y')),
      sgnOf bs (y + y') (cycSupp cyc (y - y')), ⟨a', by omega⟩, ⟨b', by omega⟩)), hlab, y, y', hy, hy', rfl, ?_⟩
    intro C hC
    exact ⟨read_sign hE 1 one_ne_zero _ hrX hpmX bs hb _ rfl C hC,
      read_sign hE (-1) (by norm_num) _ hrY hpmY bs hb _ hSY C hC⟩

/-- A vertex of `K(p)` carries at most one label of `J_(1,1)`. -/
theorem vertex_label_unique {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (bs : Fin t → Fin (2 * M)) (O : Finset (Vec × QVec)) (hO : O ∈ Kverts M d p)
    (x x' : L57J.Lab t (2 * M)) (hx : L57J.IsLabel (2 * M) L pos x) (hx' : L57J.IsLabel (2 * M) L pos x')
    (h : HasLabel M cyc bs O x) (h' : HasLabel M cyc bs O x') : x = x' := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  rw [mem_Kverts hM] at hO
  obtain ⟨LL, hLL, g, hg, hform, -⟩ := kvert_form hM hd hO
  have hr : ∀ {α : Vec} {y : QVec}, (α, y) ∈ O → α ∈ carrier (M : ℤ) LL := fun hy => (hform _ hy).1
  have lk : ∀ S f, HasLabel M cyc bs O (Sum.inl (S, f)) → ∃ k, LL = .N k := by
    rintro S f ⟨X, ⟨i, h1, h2, y, hy, -⟩ | ⟨y1, y1', hy1, -, -⟩, -, -⟩
    · exact ⟨i, kind_N hM' LL hLL i h1 h2 (hr hy)⟩
    · exact ⟨M, kind_NM hM' LL hLL (hr hy1)⟩
  have rk : ∀ S g, HasLabel M cyc bs O (Sum.inr (Sum.inl (S, g))) → ∃ k, LL = .U k := by
    rintro S g ⟨Y, ⟨j, h1, h2, y, hy, -⟩ | ⟨y1, y1', hy1, -, -⟩, -, -⟩
    · exact ⟨j, kind_U hM' LL hLL j h1 h2 (hr hy)⟩
    · exact ⟨1, kind_U1 hM' LL hLL (hr hy1)⟩
  have mk : ∀ S f g (a b : Fin (2 * M / 2)), L57J.IsLabel (2 * M) L pos (Sum.inr (Sum.inr (S, f, g, a, b))) →
      HasLabel M cyc bs O (Sum.inr (Sum.inr (S, f, g, a, b))) → LL = .P ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) := by
    rintro S f g a b ⟨-, -, -, -, ha1, hab, hbM, -⟩ ⟨y, y', hy, -, -, -⟩
    exact kind_P hM' LL hLL _ _ (by omega) (by omega) (by omega) (hr hy)
  rcases x with ⟨S, f⟩ | ⟨S, g⟩ | ⟨S, f, g, a, b⟩ <;> rcases x' with ⟨S', f'⟩ | ⟨S', g'⟩ | ⟨S', f', g', a', b'⟩
  · -- left, left
    obtain ⟨X, hX, hXS, hXb⟩ := h
    obtain ⟨X', hX', hXS', hXb'⟩ := h'
    have hXX : X = X' := by
      rcases hX with ⟨i, h1, h2, y, hy, rfl⟩ | ⟨y1, y1', hy1, hy1', rfl⟩ <;>
        rcases hX' with ⟨i', h1', h2', z, hz, rfl⟩ | ⟨z1, z1', hz1, hz1', rfl⟩
      · have e1 := kind_N hM' LL hLL i h1 h2 (hr hy)
        have e2 := kind_N hM' LL hLL i' h1' h2' (hr hz)
        rw [e1] at e2
        injection e2 with e3
        subst e3
        rw [att_eq hM hO hy hz]
      · have e1 := kind_N hM' LL hLL i h1 h2 (hr hy)
        have e2 := kind_NM hM' LL hLL (hr hz1)
        rw [e1] at e2
        injection e2 with e3
        omega
      · have e1 := kind_N hM' LL hLL i' h1' h2' (hr hz)
        have e2 := kind_NM hM' LL hLL (hr hy1)
        rw [e1] at e2
        injection e2 with e3
        omega
      · rw [att_eq hM hO hy1 hz1, att_eq hM hO hy1' hz1']
    have hSS : S = S' := by rw [← hXS, ← hXS', hXX]
    subst hSS
    have hff : f = f' := opt_eq f f' S hx.2.2.2.2 hx'.2.2.2.2
      (fun C hC => by rw [← hXb C hC, ← hXb' C hC, hXX])
    rw [hff]
  · obtain ⟨k, hk⟩ := lk S f h
    obtain ⟨k', hk'⟩ := rk S' g' h'
    rw [hk] at hk'; cases hk'
  · obtain ⟨k, hk⟩ := lk S f h
    have hk' := mk S' f' g' a' b' hx' h'
    rw [hk] at hk'; cases hk'
  · obtain ⟨k, hk⟩ := rk S g h
    obtain ⟨k', hk'⟩ := lk S' f' h'
    rw [hk] at hk'; cases hk'
  · -- right, right
    obtain ⟨Y, hY, hYS, hYb⟩ := h
    obtain ⟨Y', hY', hYS', hYb'⟩ := h'
    have hYY : Y = Y' := by
      rcases hY with ⟨j, h1, h2, y, hy, hYy⟩ | ⟨y1, y1', hy1, hy1', rfl⟩ <;>
        rcases hY' with ⟨j', h1', h2', z, hz, hYz⟩ | ⟨z1, z1', hz1, hz1', rfl⟩
      · have e1 := kind_U hM' LL hLL j h1 h2 (hr hy)
        have e2 := kind_U hM' LL hLL j' h1' h2' (hr hz)
        rw [e1] at e2
        injection e2 with e3
        subst e3
        rw [hYy, hYz, att_eq hM hO hy hz]
      · have e1 := kind_U hM' LL hLL j h1 h2 (hr hy)
        have e2 := kind_U1 hM' LL hLL (hr hz1)
        rw [e1] at e2
        injection e2 with e3
        omega
      · have e1 := kind_U hM' LL hLL j' h1' h2' (hr hz)
        have e2 := kind_U1 hM' LL hLL (hr hy1)
        rw [e1] at e2
        injection e2 with e3
        omega
      · rw [att_eq hM hO hy1 hz1, att_eq hM hO hy1' hz1']
    have hSS : S = S' := by rw [← hYS, ← hYS', hYY]
    subst hSS
    have hgg : g = g' := opt_eq g g' S hx.2.2.2.2 hx'.2.2.2.2
      (fun C hC => by rw [← hYb C hC, ← hYb' C hC, hYY])
    rw [hgg]
  · obtain ⟨k, hk⟩ := rk S g h
    have hk' := mk S' f' g' a' b' hx' h'
    rw [hk] at hk'; cases hk'
  · have hk := mk S f g a b hx h
    obtain ⟨k', hk'⟩ := lk S' f' h'
    rw [hk] at hk'; cases hk'
  · have hk := mk S f g a b hx h
    obtain ⟨k', hk'⟩ := rk S' g' h'
    rw [hk] at hk'; cases hk'
  · -- mixed, mixed
    have hk := mk S f g a b hx h
    have hk' := mk S' f' g' a' b' hx' h'
    rw [hk] at hk'
    injection hk' with ea eb
    have haa : a = a' := Fin.ext (by exact_mod_cast ea)
    have hbb : b = b' := Fin.ext (by exact_mod_cast eb)
    subst haa
    subst hbb
    obtain ⟨y1, y1', hy1, hy1', hS1, hb1⟩ := h
    obtain ⟨y2, y2', hy2, hy2', hS2, hb2⟩ := h'
    have e1 := att_eq hM hO hy1 hy2
    have e2 := att_eq hM hO hy1' hy2'
    subst e1
    subst e2
    have hSS : S = S' := by rw [← hS1, ← hS2]
    subst hSS
    have hff : f = f' := opt_eq f f' S hx.2.2.1 hx'.2.2.1
      (fun C hC => by rw [← (hb1 C hC).1, ← (hb2 C hC).1])
    have hgg : g = g' := opt_eq g g' S hx.2.2.2.1 hx'.2.2.2.1
      (fun C hC => by rw [← (hb1 C hC).2, ← (hb2 C hC).2])
    rw [hff, hgg]

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The faces of `K(p)`: sets of vertices whose union is a CPF face. -/
lemma mem_Kp {M : ℕ} (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) (s : Finset (Finset (Vec × QVec))) :
    s ∈ Kp M d p ↔ s ⊆ Kverts M d p ∧ IsCPF M d (s.biUnion id) := by
  unfold Kp; rw [mem_filter, mem_powerset]

/-- A face of `K(p)` has one common realiser. -/
lemma face_realiser {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {s : Finset (Finset (Vec × QVec))}
    (hs : s ∈ Kp M d p) :
    ∃ g ∈ WD (2 * M), ∀ O ∈ s, ∀ w ∈ O, ∀ l : QVec, IsLam (M : ℤ) w.1 l → w.2 = spAct g l := by
  obtain ⟨-, hc⟩ := (mem_Kp d p s).mp hs
  obtain ⟨g, hg, h⟩ := (cpf_attach hM hc).2
  exact ⟨g, hg, fun O hO w hw l hl => h w (mem_biUnion.mpr ⟨O, hO, hw⟩) l hl⟩

/-- Two pairs of a face with distinct roots carry compatible roots. -/
lemma face_compat {M : ℕ} {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {s : Finset (Finset (Vec × QVec))}
    (hs : s ∈ Kp M d p) {O O' : Finset (Vec × QVec)} (hO : O ∈ s) (hO' : O' ∈ s) {v u : Vec × QVec} (hv : v ∈ O)
    (hu : u ∈ O') (hne : v.1 ≠ u.1) : d v.1 u.1 = 0 ∧ d u.1 v.1 = 0 := by
  obtain ⟨-, hc⟩ := (mem_Kp d p s).mp hs
  have := hc.2.1 v (mem_biUnion.mpr ⟨O, hO, hv⟩) u (mem_biUnion.mpr ⟨O', hO', hu⟩)
    (fun h => hne (congrArg Prod.fst h))
  exact ⟨this.2.2.2.1, this.2.2.2.2⟩

theorem face_noncross {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    {s : Finset (Finset (Vec × QVec))} (hs : s ∈ Kp M d p) {O O' : Finset (Vec × QVec)} (hO : O ∈ s) (hO' : O' ∈ s)
    (hne : O ≠ O') (LL LL' : L57C1.Lab) (hLL : LabValid (M : ℤ) LL) (hLL' : LabValid (M : ℤ) LL')
    (hcar : ∀ α ∈ carrier (M : ℤ) LL, ∃ y, (α, y) ∈ O) (hcar' : ∀ α ∈ carrier (M : ℤ) LL', ∃ y, (α, y) ∈ O')
    (hroots : ∀ w ∈ O, w.1 ∈ carrier (M : ℤ) LL) (hroots' : ∀ w ∈ O', w.1 ∈ carrier (M : ℤ) LL') :
    carrier (M : ℤ) LL ≠ carrier (M : ℤ) LL' ∧ ¬ Cross (diag (M : ℤ) LL) (diag (M : ℤ) LL') := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨g, -, hg⟩ := face_realiser hM hs
  obtain ⟨-, hc⟩ := (mem_Kp d p s).mp hs
  have hlam : ∀ Q ∈ s, ∀ w ∈ Q, ∃ l, IsLam (M : ℤ) w.1 l := by
    intro Q hQ w hw
    obtain ⟨g', -, h'⟩ := hc.2.2
    obtain ⟨l, hl, -⟩ := h' w (mem_biUnion.mpr ⟨Q, hQ, hw⟩)
    exact ⟨l, hl⟩
  have hsub : ∀ (Q Q' : Finset (Vec × QVec)), Q ∈ s → Q' ∈ s → (∀ w ∈ Q, ∃ y, (w.1, y) ∈ Q') → Q ⊆ Q' := by
    intro Q Q' hQ hQ' h w hw
    obtain ⟨y, hy⟩ := h w hw
    obtain ⟨l, hl⟩ := hlam Q hQ w hw
    have e1 := hg Q hQ w hw l hl
    have e2 := hg Q' hQ' (w.1, y) hy l hl
    have : w = (w.1, y) := Prod.ext rfl (e1.trans e2.symm)
    rw [this]; exact hy
  have hcne : carrier (M : ℤ) LL ≠ carrier (M : ℤ) LL' := by
    intro heq
    apply hne
    apply Finset.Subset.antisymm
    · exact hsub O O' hO hO' (fun w hw => hcar' w.1 (heq ▸ hroots w hw))
    · exact hsub O' O hO' hO (fun w hw => hcar w.1 (heq.symm ▸ hroots' w hw))
  refine ⟨hcne, ?_⟩
  have hmut : MutComp d (carrier (M : ℤ) LL) (carrier (M : ℤ) LL') := by
    intro α hα β hβ hab
    obtain ⟨y, hy⟩ := hcar α hα
    obtain ⟨y', hy'⟩ := hcar' β hβ
    exact face_compat hs hO hO' hy hy' hab
  exact (((L57C1.c1 (M : ℤ) hM').2 d hd).2 LL LL' hLL hLL' hcne).mp hmut

/-- A common realiser keeps equal values where the smaller source row is supported. -/
lemma spAct_eq_of {n : ℕ} (g : SPerm n) (u u' : QVec)
    (hsub : ∀ z : Fin n, u ((z : ℤ) + 1) ≠ 0 → u' ((z : ℤ) + 1) = u ((z : ℤ) + 1)) (x : Fin n)
    (hx : spAct g u ((x : ℤ) + 1) ≠ 0) : spAct g u' ((x : ℤ) + 1) = spAct g u ((x : ℤ) + 1) := by
  have hz : g.1 (g.1.symm x) = x := g.1.apply_symm_apply x
  rw [← hz] at hx ⊢
  rw [spAct_at] at hx
  rw [spAct_at, spAct_at]
  rw [hsub _ (left_ne_zero_of_mul hx)]

/-- Row inclusion transported by a common realiser: the supported cycles are included and the base values agree. -/
theorem transport_sub {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (g : SPerm n) (u u' : QVec)
    (hsub : ∀ z : Fin n, u ((z : ℤ) + 1) ≠ 0 → u' ((z : ℤ) + 1) = u ((z : ℤ) + 1)) (ε : ℚ) (hε : ε ≠ 0)
    (hrow : ∀ i : Fin n, spAct g u ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * spAct g u ((i : ℤ) + 1))
    (bs : Fin t → Fin n) (hb : ∀ C, bs C ∈ cyc C) :
    cycSupp cyc (spAct g u) ⊆ cycSupp cyc (spAct g u') ∧
      ∀ C ∈ cycSupp cyc (spAct g u), spAct g u ((bs C : ℤ) + 1) = spAct g u' ((bs C : ℤ) + 1) := by
  refine ⟨fun C hC => ?_, fun C hC => ?_⟩
  · simp only [cycSupp, mem_filter, mem_univ, true_and] at hC ⊢
    obtain ⟨x, hx, hX⟩ := hC
    exact ⟨x, hx, by rw [spAct_eq_of g u u' hsub x hX]; exact hX⟩
  · have hin := cyc_sub_supp hE ε hε _ hrow C hC (hb C)
    rw [mem_supp] at hin
    exact (spAct_eq_of g u u' hsub _ hin).symm

/-- Disjoint source supports transported by a common realiser give disjoint supported cycles. -/
theorem transport_disj {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (g : SPerm n) (u u' : QVec)
    (hdis : ∀ z : Fin n, u ((z : ℤ) + 1) = 0 ∨ u' ((z : ℤ) + 1) = 0) (ε ε' : ℚ) (hε : ε ≠ 0) (hε' : ε' ≠ 0)
    (hrow : ∀ i : Fin n, spAct g u ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * spAct g u ((i : ℤ) + 1))
    (hrow' : ∀ i : Fin n, spAct g u' ((p.1 i : ℤ) + 1) = ε' * tsgn (p.2 i) * spAct g u' ((i : ℤ) + 1)) :
    Disjoint (cycSupp cyc (spAct g u)) (cycSupp cyc (spAct g u')) := by
  rw [disjoint_left]
  intro C hC hC'
  obtain ⟨x, hx⟩ := (hE.2.2.1 C).1
  have h1 := cyc_sub_supp hE ε hε _ hrow C hC hx
  have h2 := cyc_sub_supp hE ε' hε' _ hrow' C hC' hx
  rw [mem_supp, spAct_ne] at h1 h2
  rcases hdis (g.1.symm x) with h | h
  · exact h1 h
  · exact h2 h

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The indicator row of the axes `l..r`. -/
def ind (l r : ℤ) : QVec := fun t => if l ≤ t ∧ t ≤ r then 1 else 0

/-- The alternating row on the axes `l..r` (`+1` at odd axes, `-1` at even axes). -/
def alt (l r : ℤ) : QVec := fun t => if l ≤ t ∧ t ≤ r then (if t % 2 = 1 then 1 else -1) else 0

lemma src_N (i : ℤ) : - rowN i = ind 1 (2 * i - 1) := by
  funext t; simp only [Pi.neg_apply, rowN, ind]; split_ifs <;> norm_num

lemma src_NM (M : ℤ) : - (rowNa M + rowNb M) = ind 1 (2 * M - 1) := by
  funext t; simp only [Pi.neg_apply, Pi.add_apply, rowNa, rowNb, ind]; split_ifs <;> (try norm_num) <;> omega

lemma src_U (M j : ℤ) : rowU M j = alt (2 * j - 1) (2 * M - 1) := by
  funext t; simp only [rowU, alt]

lemma src_U1 (M : ℤ) : rowU1 M (-1) + rowU1 M 1 = alt 1 (2 * M - 1) := by
  funext t; simp only [Pi.add_apply, rowU1, alt]; split_ifs <;> (try norm_num) <;> omega

lemma src_PX (a b : ℤ) : rowPa a b - rowPb a b = ind (2 * a - 1) (2 * b) := by
  funext t; simp only [Pi.sub_apply, rowPa, rowPb, ind]; split_ifs <;> (try norm_num) <;> omega

lemma src_PY (a b : ℤ) : rowPa a b + rowPb a b = alt (2 * a - 1) (2 * b) := by
  funext t; simp only [Pi.add_apply, rowPa, rowPb, alt]; split_ifs <;> (try norm_num) <;> omega

lemma ind_out {n : ℕ} (l r : ℤ) (hl : 1 ≤ l) (hr : r ≤ n) :
    ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → ind l r s = 0 := by
  intro s hs; simp only [ind]; rw [if_neg (by omega)]

lemma alt_out {n : ℕ} (l r : ℤ) (hl : 1 ≤ l) (hr : r ≤ n) :
    ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → alt l r s = 0 := by
  intro s hs; simp only [alt]; rw [if_neg (by omega)]

lemma card_ind {n : ℕ} (l r : ℤ) (hl : 1 ≤ l) (hlr : l ≤ r + 1) (hr : r ≤ n) :
    ((supp n (ind l r)).card : ℤ) = r - l + 1 := by
  have := card_supp_interval n (l - 1).toNat r.toNat (by omega) (by omega) (ind l r) (by
    intro x; simp only [ind]; split_ifs <;> simp <;> omega)
  rw [this]; omega

lemma card_alt {n : ℕ} (l r : ℤ) (hl : 1 ≤ l) (hlr : l ≤ r + 1) (hr : r ≤ n) :
    ((supp n (alt l r)).card : ℤ) = r - l + 1 := by
  have := card_supp_interval n (l - 1).toNat r.toNat (by omega) (by omega) (alt l r) (by
    intro x; simp only [alt]; split_ifs <;> simp <;> omega)
  rw [this]; omega

/-- The vertex data of a labelled vertex. -/
lemma vdata {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    {O : Finset (Vec × QVec)} (hO : IsKVertex M d p O) :
    ∃ LL : L57C1.Lab, LabValid (M : ℤ) LL ∧ (∀ α ∈ carrier (M : ℤ) LL, ∃ y, (α, y) ∈ O) ∧
      (∀ w ∈ O, w.1 ∈ carrier (M : ℤ) LL) := by
  obtain ⟨LL, hLL, g, -, hform, hcar⟩ := kvert_form hM hd hO
  exact ⟨LL, hLL, fun α hα => ⟨_, hcar α hα⟩, fun w hw => (hform w hw).1⟩

/-- A vertex with a left label, inside a face with common realiser `g`. -/
lemma leftdata {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} (bs : Fin t → Fin (2 * M))
    (g : SPerm (2 * M)) (hg : ∀ w ∈ O, ∀ l : QVec, IsLam (M : ℤ) w.1 l → w.2 = spAct g l)
    (LL : L57C1.Lab) (hLL : LabValid (M : ℤ) LL) (hroots : ∀ w ∈ O, w.1 ∈ carrier (M : ℤ) LL)
    (S : Finset (Fin t)) (f : Fin t → Option Bool) (h : HasLabel M cyc bs O (Sum.inl (S, f))) :
    ∃ k : ℤ, 1 ≤ k ∧ k ≤ M ∧ LL = .N k ∧ cycSupp cyc (spAct g (ind 1 (2 * k - 1))) = S ∧
      (∀ C ∈ S, spAct g (ind 1 (2 * k - 1)) ((bs C : ℤ) + 1) = sgnQ (f C)) ∧
      ∀ x : Fin (2 * M), spAct g (ind 1 (2 * k - 1)) ((p.1 x : ℤ) + 1) =
        1 * tsgn (p.2 x) * spAct g (ind 1 (2 * k - 1)) ((x : ℤ) + 1) := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨X, ⟨i, h1, h2, y, hy, rfl⟩ | ⟨y, y', hy, hy', rfl⟩, hXS, hXb⟩ := h
  · have hyg : y = spAct g (rowN i) := hg _ hy _ (lam_N hM' i h1 h2)
    have hXg : - y = spAct g (ind 1 (2 * i - 1)) := by rw [hyg, ← spAct_neg, src_N]
    have hcl : spAct p y = y := (closure M hM d p O hO).1 i y h1 h2 hy
    have hX0 : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (- y) s = 0 := by
      intro s hs; rw [hXg, spAct_out g _ s hs]
    have hrow := (row_eq_iff p 1 (by norm_num) (- y) hX0).mp (by rw [spAct_neg, hcl, one_smul])
    rw [hXg] at hXS hXb hrow
    exact ⟨i, h1, h2.le, kind_N hM' LL hLL i h1 h2 (hroots _ hy), hXS, hXb, hrow⟩
  · have hyg : y = spAct g (rowNa M) := hg _ hy _ (lam_Na hM')
    have hyg' : y' = spAct g (rowNb M) := hg _ hy' _ (lam_Nb hM')
    have hXg : - (y + y') = spAct g (ind 1 (2 * (M : ℤ) - 1)) := by
      rw [hyg, hyg', ← spAct_add, ← spAct_neg, src_NM]
    have hcl := (closure M hM d p O hO).2.1 y y' hy hy'
    have hX0 : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (- (y + y')) s = 0 := by
      intro s hs; rw [hXg, spAct_out g _ s hs]
    have hrow := (row_eq_iff p 1 (by norm_num) (- (y + y')) hX0).mp
      (by rw [spAct_neg, spAct_add, hcl.1, hcl.2, one_smul, add_comm])
    rw [hXg] at hXS hXb hrow
    exact ⟨M, by omega, le_refl _, kind_NM hM' LL hLL (hroots _ hy), hXS, hXb, hrow⟩

/-- A vertex with a right label, inside a face with common realiser `g`. -/
lemma rightdata {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} (bs : Fin t → Fin (2 * M))
    (g : SPerm (2 * M)) (hg : ∀ w ∈ O, ∀ l : QVec, IsLam (M : ℤ) w.1 l → w.2 = spAct g l)
    (LL : L57C1.Lab) (hLL : LabValid (M : ℤ) LL) (hroots : ∀ w ∈ O, w.1 ∈ carrier (M : ℤ) LL)
    (S : Finset (Fin t)) (f : Fin t → Option Bool) (h : HasLabel M cyc bs O (Sum.inr (Sum.inl (S, f)))) :
    ∃ k : ℤ, 1 ≤ k ∧ k ≤ M ∧ LL = .U k ∧ cycSupp cyc (spAct g (alt (2 * k - 1) (2 * M - 1))) = S ∧
      (∀ C ∈ S, spAct g (alt (2 * k - 1) (2 * M - 1)) ((bs C : ℤ) + 1) = sgnQ (f C)) ∧
      ∀ x : Fin (2 * M), spAct g (alt (2 * k - 1) (2 * M - 1)) ((p.1 x : ℤ) + 1) =
        -1 * tsgn (p.2 x) * spAct g (alt (2 * k - 1) (2 * M - 1)) ((x : ℤ) + 1) := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨X, ⟨j, h1, h2, y, hy, hXy⟩ | ⟨y, y', hy, hy', rfl⟩, hXS, hXb⟩ := h
  · rw [hXy] at hXS hXb
    have hyg0 : y = spAct g (rowU M j) := hg _ hy _ (lam_U hM' j h1 h2)
    have hyg : y = spAct g (alt (2 * j - 1) (2 * M - 1)) := by rw [hyg0, src_U]
    have hcl : - spAct p y = y := (closure M hM d p O hO).2.2.1 j y h1 h2 hy
    have hX0 : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → y s = 0 := by
      intro s hs; rw [hyg, spAct_out g _ s hs]
    have hrow := (row_eq_iff p (-1) (by norm_num) y hX0).mp (by rw [neg_one_smul]; exact neg_eq_iff_eq_neg.mp hcl)
    rw [hyg] at hXS hXb hrow
    exact ⟨j, by omega, h2, kind_U hM' LL hLL j h1 h2 (hroots _ hy), hXS, hXb, hrow⟩
  · have hyg : y = spAct g (rowU1 M (-1)) := hg _ hy _ (lam_U1m hM')
    have hyg' : y' = spAct g (rowU1 M 1) := hg _ hy' _ (lam_U1p hM')
    have hXg : y + y' = spAct g (alt (2 * 1 - 1) (2 * (M : ℤ) - 1)) := by
      rw [hyg, hyg', ← spAct_add, src_U1]; norm_num
    have hcl := (closure M hM d p O hO).2.2.2.1 y y' hy hy'
    have hX0 : ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ ((2 * M : ℕ) : ℤ)) → (y + y') s = 0 := by
      intro s hs; rw [hXg, spAct_out g _ s hs]
    have hrow := (row_eq_iff p (-1) (by norm_num) (y + y') hX0).mp
      (by rw [spAct_add, neg_eq_iff_eq_neg.mp hcl.1, neg_eq_iff_eq_neg.mp hcl.2, neg_one_smul]; abel)
    rw [hXg] at hXS hXb hrow
    exact ⟨1, le_refl _, by omega, kind_U1 hM' LL hLL (hroots _ hy), hXS, hXb, hrow⟩

/-- A vertex with a mixed label, inside a face with common realiser `g`. -/
lemma mixeddata {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (bs : Fin t → Fin (2 * M))
    (g : SPerm (2 * M)) (hg : ∀ w ∈ O, ∀ l : QVec, IsLam (M : ℤ) w.1 l → w.2 = spAct g l)
    (LL : L57C1.Lab) (hLL : LabValid (M : ℤ) LL) (hroots : ∀ w ∈ O, w.1 ∈ carrier (M : ℤ) LL)
    (S : Finset (Fin t)) (f f' : Fin t → Option Bool) (a b : Fin (2 * M / 2))
    (hx : L57J.IsLabel (2 * M) L pos (Sum.inr (Sum.inr (S, f, f', a, b))))
    (h : HasLabel M cyc bs O (Sum.inr (Sum.inr (S, f, f', a, b)))) :
    1 ≤ ((a : ℕ) : ℤ) ∧ ((a : ℕ) : ℤ) ≤ ((b : ℕ) : ℤ) ∧ ((b : ℕ) : ℤ) ≤ (M : ℤ) - 1 ∧
    LL = .P ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) ∧
    cycSupp cyc (spAct g (ind (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ)))) = S ∧
    cycSupp cyc (spAct g (alt (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ)))) = S ∧
    (∀ C ∈ S, spAct g (ind (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ))) ((bs C : ℤ) + 1) = sgnQ (f C) ∧
      spAct g (alt (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ))) ((bs C : ℤ) + 1) = sgnQ (f' C)) ∧
    (∀ x : Fin (2 * M), spAct g (ind (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ))) ((p.1 x : ℤ) + 1) =
        1 * tsgn (p.2 x) * spAct g (ind (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ))) ((x : ℤ) + 1)) ∧
    (∀ x : Fin (2 * M), spAct g (alt (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ))) ((p.1 x : ℤ) + 1) =
        -1 * tsgn (p.2 x) * spAct g (alt (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ))) ((x : ℤ) + 1)) := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨-, -, -, -, ha1, hab, hbM, -⟩ := hx
  have h1 : 1 ≤ ((a : ℕ) : ℤ) := by omega
  have h2 : ((a : ℕ) : ℤ) ≤ ((b : ℕ) : ℤ) := by omega
  have h3 : ((b : ℕ) : ℤ) ≤ (M : ℤ) - 1 := by omega
  obtain ⟨y, y', hy, hy', hS, hsg⟩ := h
  have hyg : y = spAct g (rowPa _ _) := hg _ hy _ (lam_Pa hM' _ _ h1 h2 h3)
  have hyg' : y' = spAct g (rowPb _ _) := hg _ hy' _ (lam_Pb hM' _ _ h1 h2 h3)
  have hXg : y - y' = spAct g (ind (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ))) := by
    rw [hyg, hyg', ← spAct_sub, src_PX]
  have hYg : y + y' = spAct g (alt (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ))) := by
    rw [hyg, hyg', ← spAct_add, src_PY]
  obtain ⟨-, -, hrX, hrY⟩ := rows_P hM hO _ _ h1 h2 h3 y y' hy hy'
  have hSY := (mixed_P hM hO hE _ _ h1 h2 h3 y y' hy hy').1
  rw [hXg] at hS hrX hSY
  rw [hYg] at hrY hSY
  refine ⟨h1, h2, h3, kind_P hM' LL hLL _ _ h1 h2 h3 (hroots _ hy), hS, hSY.trans hS, ?_, hrX, hrY⟩
  intro C hC
  have := hsg C hC
  rw [hXg, hYg] at this
  exact this

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

lemma mem_dom {t : ℕ} {f : Fin t → Option Bool} {S : Finset (Fin t)} (hf : AI.dom f = S) {C : Fin t} (hC : C ∈ S) :
    f C ≠ none := by
  rw [← hf] at hC; unfold AI.dom at hC; exact (mem_filter.mp hC).2

lemma opt_pt (o o' : Option Bool) (h : o ≠ none) (h' : o' ≠ none) (e : sgnQ o = sgnQ o') : o = o' := by
  cases o with
  | none => exact absurd rfl h
  | some v =>
    cases o' with
    | none => exact absurd rfl h'
    | some v' => cases v <;> cases v' <;> simp [sgnQ] at e ⊢ <;> norm_num at e

/-- A row inclusion under a common realiser gives an inclusion of supports with restricting signs. -/
lemma nest {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (g : SPerm n) (u u' : QVec)
    (hsub : ∀ z : Fin n, u ((z : ℤ) + 1) ≠ 0 → u' ((z : ℤ) + 1) = u ((z : ℤ) + 1)) (ε : ℚ) (hε : ε ≠ 0)
    (hrow : ∀ i : Fin n, spAct g u ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * spAct g u ((i : ℤ) + 1))
    (bs : Fin t → Fin n) (hb : ∀ C, bs C ∈ cyc C) (S S' : Finset (Fin t)) (f f' : Fin t → Option Bool)
    (hS : cycSupp cyc (spAct g u) = S) (hS' : cycSupp cyc (spAct g u') = S')
    (hsg : ∀ C ∈ S, spAct g u ((bs C : ℤ) + 1) = sgnQ (f C))
    (hsg' : ∀ C ∈ S', spAct g u' ((bs C : ℤ) + 1) = sgnQ (f' C)) (hf : AI.dom f = S) (hf' : AI.dom f' = S') :
    S ⊆ S' ∧ ∀ C ∈ S, f' C = f C := by
  obtain ⟨h1, h2⟩ := transport_sub hE g u u' hsub ε hε hrow bs hb
  rw [hS, hS'] at h1
  refine ⟨h1, fun C hC => opt_pt _ _ (mem_dom hf' (h1 hC)) (mem_dom hf hC) ?_⟩
  rw [← hsg' C (h1 hC), ← hsg C hC]
  exact (h2 C (by rw [hS]; exact hC)).symm

/-- The weight of a support read from a row. -/
lemma wt_row {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (g : SPerm n) (u : QVec) (ε : ℚ) (hε : ε ≠ 0)
    (hrow : ∀ i : Fin n, spAct g u ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * spAct g u ((i : ℤ) + 1))
    (S : Finset (Fin t)) (hS : cycSupp cyc (spAct g u) = S) : AI.wt L S = (supp n u).card := by
  rw [← hS, wt_cycSupp hE ε hε _ hrow, card_supp_spAct]

/-- The kind of a label: left `0`, right `1`, mixed `2`. -/
def kindIdx {t n : ℕ} : L57J.Lab t n → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- Face transport, ordered by kind. -/
theorem face_labels_ord {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C) {s : Finset (Finset (Vec × QVec))} (hs : s ∈ Kp M d p)
    {O O' : Finset (Vec × QVec)} (hO : O ∈ s) (hO' : O' ∈ s) (hne : O ≠ O') (x x' : L57J.Lab t (2 * M))
    (hx : L57J.IsLabel (2 * M) L pos x) (hx' : L57J.IsLabel (2 * M) L pos x')
    (h : HasLabel M cyc bs O x) (h' : HasLabel M cyc bs O' x') (hord : kindIdx x ≤ kindIdx x') :
    L57J.LabCompat (2 * M) L x x' := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  obtain ⟨g, -, hg⟩ := face_realiser hM hs
  have hOv : IsKVertex M d p O := (mem_Kverts hM d p O).mp (((mem_Kp d p s).mp hs).1 hO)
  have hOv' : IsKVertex M d p O' := (mem_Kverts hM d p O').mp (((mem_Kp d p s).mp hs).1 hO')
  obtain ⟨LL, hLL, hcar, hroots⟩ := vdata hM hd hOv
  obtain ⟨LL', hLL', hcar', hroots'⟩ := vdata hM hd hOv'
  obtain ⟨hcne, hnc⟩ := face_noncross hM hd hs hO hO' hne LL LL' hLL hLL' hcar hcar' hroots hroots'
  have hg1 := hg O hO
  have hg2 := hg O' hO'
  rcases x with ⟨S, f⟩ | ⟨S, f⟩ | ⟨S, f, f2, a, b⟩ <;> rcases x' with ⟨S', f'⟩ | ⟨S', f'⟩ | ⟨S', f', f2', c, e⟩ <;>
    simp only [kindIdx] at hord <;> (try (exfalso; omega))
  · -- left, left
    obtain ⟨k, hk1, hk2, hLk, hS, hsg, hrow⟩ := leftdata hM hOv bs g hg1 LL hLL hroots S f h
    obtain ⟨k', hk1', hk2', hLk', hS', hsg', hrow'⟩ := leftdata hM hOv' bs g hg2 LL' hLL' hroots' S' f' h'
    subst hLk hLk'
    have hkk : k ≠ k' := fun hh => hcne (by rw [hh])
    have hw := wt_row hE g _ 1 one_ne_zero hrow S hS
    have hw' := wt_row hE g _ 1 one_ne_zero hrow' S' hS'
    have hc := card_ind (n := 2 * M) 1 (2 * k - 1) (le_refl _) (by omega) (by push_cast; omega)
    have hc' := card_ind (n := 2 * M) 1 (2 * k' - 1) (le_refl _) (by omega) (by push_cast; omega)
    rcases lt_or_gt_of_ne hkk with hlt | hgt
    · left
      obtain ⟨hsub, hsig⟩ := nest hE g _ _ (fun z hz => by simp only [ind] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | omega | simp at hz)
        1 one_ne_zero hrow bs hb S S' f f' hS hS' hsg hsg' hx.2.2.2.2 hx'.2.2.2.2
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hh => ?_⟩, hsig⟩
      rw [hh] at hw; omega
    · right
      obtain ⟨hsub, hsig⟩ := nest hE g _ _ (fun z hz => by simp only [ind] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | omega | simp at hz)
        1 one_ne_zero hrow' bs hb S' S f' f hS' hS hsg' hsg hx'.2.2.2.2 hx.2.2.2.2
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hh => ?_⟩, hsig⟩
      rw [hh] at hw'; omega
  · -- left, right
    obtain ⟨k, hk1, hk2, hLk, hS, hsg, hrow⟩ := leftdata hM hOv bs g hg1 LL hLL hroots S f h
    obtain ⟨j, hj1, hj2, hLj, hS', hsg', hrow'⟩ := rightdata hM hOv' bs g hg2 LL' hLL' hroots' S' f' h'
    subst hLk hLj
    simp only [L57C1.Cross, L57C1.diag] at hnc
    have hkj : k < j := by omega
    have hw := wt_row hE g _ 1 one_ne_zero hrow S hS
    have hw' := wt_row hE g _ (-1) (by norm_num) hrow' S' hS'
    have hc := card_ind (n := 2 * M) 1 (2 * k - 1) (le_refl _) (by omega) (by push_cast; omega)
    have hc' := card_alt (n := 2 * M) (2 * j - 1) (2 * M - 1) (by omega) (by omega) (by push_cast; omega)
    refine ⟨?_, ?_⟩
    · rw [← hS, ← hS']
      exact transport_disj hE g _ _ (fun z => by simp only [ind, alt]; split_ifs <;> first | (left; rfl) | (right; rfl) | omega)
        1 (-1) one_ne_zero (by norm_num) hrow hrow'
    · have : ((AI.wt L S + AI.wt L S' : ℕ) : ℤ) < ((2 * M : ℕ) : ℤ) := by push_cast; rw [hw, hw']; omega
      exact_mod_cast this
  · -- left, mixed
    obtain ⟨k, hk1, hk2, hLk, hS, hsg, hrow⟩ := leftdata hM hOv bs g hg1 LL hLL hroots S f h
    obtain ⟨ha1, hab, hbM, hLP, hSX, hSY, hsgP, hrX, hrY⟩ := mixeddata hM hOv' hE bs g hg2 LL' hLL' hroots' S' f' f2' c e hx' h'
    subst hLk hLP
    simp only [L57C1.Cross, L57C1.diag] at hnc
    have hw := wt_row hE g _ 1 one_ne_zero hrow S hS
    have hc := card_ind (n := 2 * M) 1 (2 * k - 1) (le_refl _) (by omega) (by push_cast; omega)
    have hidx : (L57J.leftIdx L S : ℤ) = k := by
      unfold L57J.leftIdx; rw [hw]; omega
    by_cases hka : k < ((c : ℕ) : ℤ)
    · left
      refine ⟨?_, by omega⟩
      rw [← hS, ← hSX]
      exact transport_disj hE g _ _ (fun z => by simp only [ind]; split_ifs <;> first | (left; rfl) | (right; rfl) | omega)
        1 1 one_ne_zero one_ne_zero hrow hrX
    · right
      obtain ⟨hsub, hsig⟩ := nest hE g _ _ (fun z hz => by simp only [ind] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | omega | simp at hz)
        1 one_ne_zero hrX bs hb S' S f' f hSX hS (fun C hC => (hsgP C hC).1) hsg hx'.2.2.1 hx.2.2.2.2
      exact ⟨hsub, hsig, by omega⟩
  · -- right, right
    obtain ⟨j, hj1, hj2, hLj, hS, hsg, hrow⟩ := rightdata hM hOv bs g hg1 LL hLL hroots S f h
    obtain ⟨j', hj1', hj2', hLj', hS', hsg', hrow'⟩ := rightdata hM hOv' bs g hg2 LL' hLL' hroots' S' f' h'
    subst hLj hLj'
    have hjj : j ≠ j' := fun hh => hcne (by rw [hh])
    have hw := wt_row hE g _ (-1) (by norm_num) hrow S hS
    have hw' := wt_row hE g _ (-1) (by norm_num) hrow' S' hS'
    have hc := card_alt (n := 2 * M) (2 * j - 1) (2 * M - 1) (by omega) (by omega) (by push_cast; omega)
    have hc' := card_alt (n := 2 * M) (2 * j' - 1) (2 * M - 1) (by omega) (by omega) (by push_cast; omega)
    rcases lt_or_gt_of_ne hjj with hlt | hgt
    · right
      obtain ⟨hsub, hsig⟩ := nest hE g _ _ (fun z hz => by simp only [alt] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | omega | simp at hz)
        (-1) (by norm_num) hrow' bs hb S' S f' f hS' hS hsg' hsg hx'.2.2.2.2 hx.2.2.2.2
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hh => ?_⟩, hsig⟩
      rw [hh] at hw'; omega
    · left
      obtain ⟨hsub, hsig⟩ := nest hE g _ _ (fun z hz => by simp only [alt] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | omega | simp at hz)
        (-1) (by norm_num) hrow bs hb S S' f f' hS hS' hsg hsg' hx.2.2.2.2 hx'.2.2.2.2
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hh => ?_⟩, hsig⟩
      rw [hh] at hw; omega
  · -- right, mixed
    obtain ⟨j, hj1, hj2, hLj, hS, hsg, hrow⟩ := rightdata hM hOv bs g hg1 LL hLL hroots S f h
    obtain ⟨ha1, hab, hbM, hLP, hSX, hSY, hsgP, hrX, hrY⟩ := mixeddata hM hOv' hE bs g hg2 LL' hLL' hroots' S' f' f2' c e hx' h'
    subst hLj hLP
    simp only [L57C1.Cross, L57C1.diag] at hnc
    have hw := wt_row hE g _ (-1) (by norm_num) hrow S hS
    have hc := card_alt (n := 2 * M) (2 * j - 1) (2 * M - 1) (by omega) (by omega) (by push_cast; omega)
    have hidx : (L57J.rightIdx (2 * M) L S : ℤ) = j := by
      unfold L57J.rightIdx; rw [hw]; omega
    by_cases hja : j ≤ ((c : ℕ) : ℤ)
    · left
      obtain ⟨hsub, hsig⟩ := nest hE g _ _ (fun z hz => by simp only [alt] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | omega | simp at hz)
        (-1) (by norm_num) hrY bs hb S' S f2' f hSY hS (fun C hC => (hsgP C hC).2) hsg hx'.2.2.2.1 hx.2.2.2.2
      exact ⟨hsub, fun C hC => (hsig C hC), by omega⟩
    · right
      refine ⟨?_, by omega⟩
      rw [← hS, ← hSY]
      exact transport_disj hE g _ _ (fun z => by simp only [alt]; split_ifs <;> first | (left; rfl) | (right; rfl) | omega)
        (-1) (-1) (by norm_num) (by norm_num) hrow hrY
  · -- mixed, mixed
    obtain ⟨ha1, hab, hbM, hLP, hSX, hSY, hsgP, hrX, hrY⟩ := mixeddata hM hOv hE bs g hg1 LL hLL hroots S f f2 a b hx h
    obtain ⟨hc1, hce, heM, hLP', hSX', hSY', hsgP', hrX', hrY'⟩ :=
      mixeddata hM hOv' hE bs g hg2 LL' hLL' hroots' S' f' f2' c e hx' h'
    subst hLP hLP'
    simp only [L57C1.Cross, L57C1.diag] at hnc
    have hpair : (a, b) ≠ (c, e) := by
      intro hh
      apply hcne
      rw [Prod.mk.injEq] at hh
      rw [hh.1, hh.2]
    have hpair' : ¬ (((a : ℕ) : ℤ) = ((c : ℕ) : ℤ) ∧ ((b : ℕ) : ℤ) = ((e : ℕ) : ℤ)) := by
      rintro ⟨h1, h2⟩
      exact hpair (by rw [Fin.ext (by exact_mod_cast h1 : (a : ℕ) = c), Fin.ext (by exact_mod_cast h2 : (b : ℕ) = e)])
    have hw := wt_row hE g _ 1 one_ne_zero hrX S hSX
    have hw' := wt_row hE g _ 1 one_ne_zero hrX' S' hSX'
    have hcd := card_ind (n := 2 * M) (2 * ((a : ℕ) : ℤ) - 1) (2 * ((b : ℕ) : ℤ)) (by omega) (by omega) (by push_cast; omega)
    have hcd' := card_ind (n := 2 * M) (2 * ((c : ℕ) : ℤ) - 1) (2 * ((e : ℕ) : ℤ)) (by omega) (by omega) (by push_cast; omega)
    have htri : (((c : ℕ) : ℤ) ≤ ((a : ℕ) : ℤ) ∧ ((b : ℕ) : ℤ) ≤ ((e : ℕ) : ℤ)) ∨
        (((a : ℕ) : ℤ) ≤ ((c : ℕ) : ℤ) ∧ ((e : ℕ) : ℤ) ≤ ((b : ℕ) : ℤ)) ∨
        ((b : ℕ) : ℤ) + 2 ≤ ((c : ℕ) : ℤ) ∨ ((e : ℕ) : ℤ) + 2 ≤ ((a : ℕ) : ℤ) := by omega
    rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h3
    · left
      obtain ⟨hsub, hsig⟩ := nest hE g _ _ (fun z hz => by simp only [ind] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | omega | simp at hz)
        1 one_ne_zero hrX bs hb S S' f f' hSX hSX' (fun C hC => (hsgP C hC).1) (fun C hC => (hsgP' C hC).1)
        hx.2.2.1 hx'.2.2.1
      obtain ⟨-, hsig2⟩ := nest hE g _ _ (fun z hz => by simp only [alt] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | omega | simp at hz)
        (-1) (by norm_num) hrY bs hb S S' f2 f2' hSY hSY' (fun C hC => (hsgP C hC).2) (fun C hC => (hsgP' C hC).2)
        hx.2.2.2.1 hx'.2.2.2.1
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hh => ?_⟩, by omega, by omega, hpair,
        fun C hC => ⟨hsig C hC, hsig2 C hC⟩⟩
      rw [hh] at hw; omega
    · right; left
      obtain ⟨hsub, hsig⟩ := nest hE g _ _ (fun z hz => by simp only [ind] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | omega | simp at hz)
        1 one_ne_zero hrX' bs hb S' S f' f hSX' hSX (fun C hC => (hsgP' C hC).1) (fun C hC => (hsgP C hC).1)
        hx'.2.2.1 hx.2.2.1
      obtain ⟨-, hsig2⟩ := nest hE g _ _ (fun z hz => by simp only [alt] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | omega | simp at hz)
        (-1) (by norm_num) hrY' bs hb S' S f2' f2 hSY' hSY (fun C hC => (hsgP' C hC).2) (fun C hC => (hsgP C hC).2)
        hx'.2.2.2.1 hx.2.2.2.1
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hh => ?_⟩, by omega, by omega, hpair,
        fun C hC => ⟨hsig C hC, hsig2 C hC⟩⟩
      rw [hh] at hw'; omega
    · right; right
      refine ⟨?_, ((b : ℕ) + 1), Or.inl ⟨by omega, by omega⟩⟩
      rw [← hSX, ← hSX']
      exact transport_disj hE g _ _ (fun z => by simp only [ind]; split_ifs <;> first | (left; rfl) | (right; rfl) | omega)
        1 1 one_ne_zero one_ne_zero hrX hrX'
    · right; right
      refine ⟨?_, ((e : ℕ) + 1), Or.inr ⟨by omega, by omega⟩⟩
      rw [← hSX, ← hSX']
      exact transport_disj hE g _ _ (fun z => by simp only [ind]; split_ifs <;> first | (left; rfl) | (right; rfl) | omega)
        1 1 one_ne_zero one_ne_zero hrX hrX'

/-- Every face of `K(p)` gives pairwise compatible labels. -/
theorem face_labels {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C) {s : Finset (Finset (Vec × QVec))} (hs : s ∈ Kp M d p)
    {O O' : Finset (Vec × QVec)} (hO : O ∈ s) (hO' : O' ∈ s) (hne : O ≠ O') (x x' : L57J.Lab t (2 * M))
    (hx : L57J.IsLabel (2 * M) L pos x) (hx' : L57J.IsLabel (2 * M) L pos x')
    (h : HasLabel M cyc bs O x) (h' : HasLabel M cyc bs O' x') : L57J.LabCompat (2 * M) L x x' := by
  by_cases hord : kindIdx x ≤ kindIdx x'
  · exact face_labels_ord hM hd hE bs hb hs hO hO' hne x x' hx hx' h h' hord
  · have := face_labels_ord hM hd hE bs hb hs hO' hO (Ne.symm hne) x' x hx' hx h' h (by omega)
    rcases x with ⟨S, f⟩ | ⟨S, f⟩ | ⟨S, f, f2, a, b⟩ <;> rcases x' with ⟨S', f'⟩ | ⟨S', f'⟩ | ⟨S', f', f2', c, e⟩ <;>
      simp only [kindIdx] at hord <;> first | omega | exact this

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

lemma mem_J11' {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (s : Finset (L57J.Lab t n)) :
    s ∈ L57J.J11 n L pos ↔ L57J.IsJFace n L pos s := by
  unfold L57J.J11; simp only [mem_filter, mem_univ, true_and]

lemma mem_filter_any {β : Type*} (P : β → Prop) (inst : DecidablePred P) (S : Finset β) (y : β) :
    y ∈ @Finset.filter β P inst S ↔ y ∈ S ∧ P y := @Finset.mem_filter β P inst S y

lemma mem_biUnion_any {α β : Type*} (inst : DecidableEq β) (S : Finset α) (T : α → Finset β) (y : β) :
    y ∈ @Finset.biUnion α β inst S T ↔ ∃ a ∈ S, y ∈ T a := by
  letI := inst; exact Finset.mem_biUnion

lemma vertsK {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (p : SPerm (2 * M)) [LinearOrder (Finset (Vec × QVec))]
    (O : Finset (Vec × QVec)) : O ∈ F11.verts (Kp M d p) ↔ O ∈ Kverts M d p := by
  unfold F11.verts
  rw [mem_filter_any, mem_biUnion_any]
  constructor
  · rintro ⟨-, h⟩
    exact ((mem_Kp d p _).mp h).1 (mem_singleton_self O)
  · intro h
    have hs : ({O} : Finset (Finset (Vec × QVec))) ∈ Kp M d p := by
      rw [mem_Kp]
      refine ⟨singleton_subset_iff.mpr h, ?_⟩
      rw [singleton_biUnion]
      exact ((mem_Kverts hM d p O).mp h).2
    exact ⟨⟨{O}, hs, mem_singleton_self O⟩, hs⟩

lemma vertsJ {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} [LinearOrder (L57J.Lab t n)] (x : L57J.Lab t n) :
    x ∈ F11.verts (L57J.J11 n L pos) ↔ L57J.IsLabel n L pos x := by
  unfold F11.verts
  rw [mem_filter_any, mem_biUnion_any]
  constructor
  · rintro ⟨-, h⟩
    exact ((mem_J11' _).mp h).1 x (mem_singleton_self x)
  · intro h
    have hs : ({x} : Finset (L57J.Lab t n)) ∈ L57J.J11 n L pos := by
      rw [mem_J11']
      refine ⟨fun y hy => by rw [mem_singleton.mp hy]; exact h, fun y hy z hz hyz => ?_⟩
      exact absurd ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm) hyz
    exact ⟨⟨{x}, hs, mem_singleton_self x⟩, hs⟩

/-- a set of vertices of `K(p)` whose labels are pairwise compatible has a CPF union. -/
def FaceRealStatement (M : ℕ) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) {t : ℕ} (cyc : Fin t → Finset (Fin (2 * M)))
    (L : Fin t → ℕ) (pos : Fin t → Bool) (bs : Fin t → Fin (2 * M)) : Prop :=
  ∀ s : Finset (Finset (Vec × QVec)), s ⊆ Kverts M d p →
    (∀ O ∈ s, ∀ O' ∈ s, O ≠ O' → ∀ x x' : L57J.Lab t (2 * M), L57J.IsLabel (2 * M) L pos x →
      L57J.IsLabel (2 * M) L pos x' → HasLabel M cyc bs O x → HasLabel M cyc bs O' x' → L57J.LabCompat (2 * M) L x x') →
    IsCPF M d (s.biUnion id)

set_option maxHeartbeats 1600000 in
/-- The stitch: the
SimpIso goal is elaborated slowly. -/
theorem ident_of_faceReal {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    (hp : ∏ i : Fin (2 * M), tsgn (p.2 i) = -1) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ}
    {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos) (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C)
    [LinearOrder (Finset (Vec × QVec))] [LinearOrder (L57J.Lab t (2 * M))]
    (H : FaceRealStatement M d p cyc L pos bs) : F11.SimpIso (Kp M d p) (L57J.J11 (2 * M) L pos) := by
  have lab : ∀ O : F11.verts (Kp M d p), ∃ x, L57J.IsLabel (2 * M) L pos x ∧ HasLabel M cyc bs O.1 x :=
    fun O => vertex_label hM hd hE bs hb O.1 ((vertsK hM (d := d) p O.1).mp O.2)
  let F : F11.verts (Kp M d p) → F11.verts (L57J.J11 (2 * M) L pos) :=
    fun O => ⟨(lab O).choose, (vertsJ _).mpr (lab O).choose_spec.1⟩
  have hF : Function.Bijective F := by
    refine ⟨fun O O' h => ?_, fun x => ?_⟩
    · have h1 := (lab O).choose_spec
      have h2 := (lab O').choose_spec
      have he : (lab O).choose = (lab O').choose := congrArg Subtype.val h
      have h1' : HasLabel M cyc bs O.1 (lab O').choose := by rw [← he]; exact h1.2
      exact Subtype.ext (label_inj hM hE bs hb _ h2.1 O.1 O'.1 ((vertsK hM (d := d) p _).mp O.2) ((vertsK hM (d := d) p _).mp O'.2) h1' h2.2)
    · obtain ⟨O, hO, hOx⟩ := label_realised hM hd hp hE bs hb x.1 ((vertsJ _).mp x.2)
      refine ⟨⟨O, (vertsK hM (d := d) p O).mpr hO⟩, Subtype.ext ?_⟩
      have h1 := (lab ⟨O, (vertsK hM (d := d) p O).mpr hO⟩).choose_spec
      exact vertex_label_unique hM hd bs O hO _ _ h1.1 ((vertsJ _).mp x.2) h1.2 hOx
  refine ⟨Equiv.ofBijective F hF, fun s hs O hO => ?_, fun s hs x hx => ?_, fun s => ?_⟩
  · exact (vertsK hM (d := d) p O).mpr (((mem_Kp d p s).mp hs).1 hO)
  · exact (vertsJ x).mpr (((mem_J11' _).mp hs).1 x hx)
  · rw [mem_J11']
    constructor
    · intro hK
      have hsub := ((mem_Kp d p _).mp hK).1
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · obtain ⟨w, -, rfl⟩ := mem_map.1 hx
        exact (vertsJ _).mp w.2
      · obtain ⟨w1, hw1, rfl⟩ := mem_map.1 hx
        obtain ⟨a1, ha1, rfl⟩ := mem_map.1 hw1
        obtain ⟨w2, hw2, rfl⟩ := mem_map.1 hy
        obtain ⟨a2, ha2, rfl⟩ := mem_map.1 hw2
        have hne : a1 ≠ a2 := fun h => hxy (by rw [h])
        have hne' : a1.1 ≠ a2.1 := fun h => hne (Subtype.ext h)
        have m1 := mem_map_of_mem (Function.Embedding.subtype (· ∈ F11.verts (Kp M d p))) ha1
        have m2 := mem_map_of_mem (Function.Embedding.subtype (· ∈ F11.verts (Kp M d p))) ha2
        exact face_labels hM hd hE bs hb hK m1 m2 hne' _ _ (lab a1).choose_spec.1 (lab a2).choose_spec.1
          (lab a1).choose_spec.2 (lab a2).choose_spec.2
    · rintro ⟨-, hp2⟩
      have hsub : s.map (Function.Embedding.subtype (· ∈ F11.verts (Kp M d p))) ⊆ Kverts M d p := by
        intro O hO
        obtain ⟨w, -, rfl⟩ := mem_map.1 hO
        exact (vertsK hM (d := d) p _).mp w.2
      rw [mem_Kp]
      refine ⟨hsub, H _ hsub ?_⟩
      intro O hO O' hO' hne x x' hx hx' h h'
      obtain ⟨a1, ha1, rfl⟩ := mem_map.1 hO
      obtain ⟨a2, ha2, rfl⟩ := mem_map.1 hO'
      have e1 : x = (lab a1).choose := vertex_label_unique hM hd bs a1.1 ((vertsK hM (d := d) p _).mp a1.2) _ _ hx
        (lab a1).choose_spec.1 h (lab a1).choose_spec.2
      have e2 : x' = (lab a2).choose := vertex_label_unique hM hd bs a2.1 ((vertsK hM (d := d) p _).mp a2.2) _ _ hx'
        (lab a2).choose_spec.1 h' (lab a2).choose_spec.2
      rw [e1, e2]
      have hne2 : a1 ≠ a2 := fun hh => hne (by rw [hh])
      have m1 := mem_map_of_mem (Function.Embedding.subtype (· ∈ F11.verts (L57J.J11 (2 * M) L pos)))
        (mem_map_of_mem (Equiv.ofBijective F hF).toEmbedding ha1)
      have m2 := mem_map_of_mem (Function.Embedding.subtype (· ∈ F11.verts (L57J.J11 (2 * M) L pos)))
        (mem_map_of_mem (Equiv.ofBijective F hF).toEmbedding ha2)
      exact hp2 _ m1 _ m2 (fun hh => hne2 ((Equiv.ofBijective F hF).injective (Subtype.ext hh)))

theorem ident_of_faceReal_all
    (H : ∀ (M : ℕ), 2 ≤ M → ∀ p : SPerm (2 * M), ∏ i : Fin (2 * M), tsgn (p.2 i) = -1 →
      ∀ d : Vec → Vec → ℤ, IsDeg (M : ℤ) d → ∀ (t : ℕ) (cyc : Fin t → Finset (Fin (2 * M))) (L : Fin t → ℕ)
        (pos : Fin t → Bool), IsCycleEnum p cyc L pos → ∀ bs : Fin t → Fin (2 * M), (∀ C, bs C ∈ cyc C) →
          FaceRealStatement M d p cyc L pos bs) : IdentStatement := by
  intro M hM p hp d hd t cyc L pos hE _ _
  have hbs : ∀ C : Fin t, ∃ x, x ∈ cyc C := fun C => (hE.2.2.1 C).1
  exact ident_of_faceReal hM hd hp hE (fun C => (hbs C).choose) (fun C => (hbs C).choose_spec)
    (H M hM p hp d hd t cyc L pos hE _ (fun C => (hbs C).choose_spec))

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The carrier named by a label: left index `i ↦ N_i`, right index `j ↦ U_j`, mixed `(a, b) ↦ P_ab`. -/
def labCar (M : ℕ) {t : ℕ} (L : Fin t → ℕ) : L57J.Lab t (2 * M) → L57C1.Lab
  | Sum.inl (S, _) => .N ((L57J.leftIdx L S : ℕ) : ℤ)
  | Sum.inr (Sum.inl (S, _)) => .U ((L57J.rightIdx (2 * M) L S : ℕ) : ℤ)
  | Sum.inr (Sum.inr (_, _, _, a, b)) => .P ((a : ℕ) : ℤ) ((b : ℕ) : ℤ)

/-- Compatible labels have non-crossing diagonals. -/
theorem nocross {M t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (x x' : L57J.Lab t (2 * M))
    (hx : L57J.IsLabel (2 * M) L pos x) (hx' : L57J.IsLabel (2 * M) L pos x') (h : L57J.LabCompat (2 * M) L x x') :
    ¬ L57C1.Cross (L57C1.diag (M : ℤ) (labCar M L x)) (L57C1.diag (M : ℤ) (labCar M L x')) := by
  rcases x with ⟨S, f⟩ | ⟨S, f⟩ | ⟨S, f, f2, a, b⟩ <;> rcases x' with ⟨S', f'⟩ | ⟨S', f'⟩ | ⟨S', f', f2', c, e⟩ <;>
    simp only [labCar, L57C1.diag, L57C1.Cross, L57J.LabCompat, L57J.leftIdx, L57J.rightIdx, L57J.IsLabel,
      L57J.IsLeftLabel, L57J.IsRightLabel, L57J.IsMixedLabel] at hx hx' h ⊢
  · omega
  · obtain ⟨-, h⟩ := h; omega
  · rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ <;> omega
  · obtain ⟨-, h⟩ := h; omega
  · omega
  · rcases h with ⟨-, -, h⟩ | ⟨-, h⟩ <;> omega
  · rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ <;> omega
  · rcases h with ⟨-, -, h⟩ | ⟨-, h⟩ <;> omega
  · rcases h with ⟨-, h1, h2, -, -⟩ | ⟨-, h1, h2, -, -⟩ | ⟨-, k, hk⟩ <;> omega

/-- The carrier of a labelled vertex is the carrier its label names. -/
theorem car_of_label {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {O : Finset (Vec × QVec)}
    (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (bs : Fin t → Fin (2 * M))
    (g : SPerm (2 * M)) (hg : ∀ w ∈ O, ∀ l : QVec, IsLam (M : ℤ) w.1 l → w.2 = spAct g l)
    (LL : L57C1.Lab) (hLL : LabValid (M : ℤ) LL) (hroots : ∀ w ∈ O, w.1 ∈ carrier (M : ℤ) LL)
    (x : L57J.Lab t (2 * M)) (hx : L57J.IsLabel (2 * M) L pos x) (h : HasLabel M cyc bs O x) : LL = labCar M L x := by
  rcases x with ⟨S, f⟩ | ⟨S, f⟩ | ⟨S, f, f2, a, b⟩
  · obtain ⟨k, hk1, hk2, hLk, hS, -, hrow⟩ := leftdata hM hO bs g hg LL hLL hroots S f h
    have hw := wt_row hE g _ 1 one_ne_zero hrow S hS
    have hc := card_ind (n := 2 * M) 1 (2 * k - 1) (le_refl _) (by omega) (by push_cast; omega)
    rw [hLk]; simp only [labCar, L57J.leftIdx]; rw [hw]; congr 1; omega
  · obtain ⟨j, hj1, hj2, hLj, hS, -, hrow⟩ := rightdata hM hO bs g hg LL hLL hroots S f h
    have hw := wt_row hE g _ (-1) (by norm_num) hrow S hS
    have hc := card_alt (n := 2 * M) (2 * j - 1) (2 * M - 1) (by omega) (by omega) (by push_cast; omega)
    rw [hLj]; simp only [labCar, L57J.rightIdx]; rw [hw]; congr 1; omega
  · obtain ⟨-, -, -, hLP, -⟩ := mixeddata hM hO hE bs g hg LL hLL hroots S f f2 a b hx h
    rw [hLP]; rfl

/-- one signed permutation realises all vertices of a set with pairwise compatible labels. -/
def CommonRealStatement (M : ℕ) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) {t : ℕ} (cyc : Fin t → Finset (Fin (2 * M)))
    (L : Fin t → ℕ) (pos : Fin t → Bool) (bs : Fin t → Fin (2 * M)) : Prop :=
  ∀ s : Finset (Finset (Vec × QVec)), s ⊆ Kverts M d p →
    (∀ O ∈ s, ∀ O' ∈ s, O ≠ O' → ∀ x x' : L57J.Lab t (2 * M), L57J.IsLabel (2 * M) L pos x →
      L57J.IsLabel (2 * M) L pos x' → HasLabel M cyc bs O x → HasLabel M cyc bs O' x' → L57J.LabCompat (2 * M) L x x') →
    ∃ g ∈ WD (2 * M), ∀ O ∈ s, ∀ w ∈ O, ∀ l : QVec, IsLam (M : ℤ) w.1 l → w.2 = spAct g l

theorem faceReal_of_common {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C) (H : CommonRealStatement M d p cyc L pos bs) :
    FaceRealStatement M d p cyc L pos bs := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  intro s hs hcomp
  obtain ⟨g, hgW, hg⟩ := H s hs hcomp
  have hv : ∀ O ∈ s, IsKVertex M d p O := fun O hO => (mem_Kverts hM d p O).mp (hs hO)
  have hlam : ∀ O ∈ s, ∀ w ∈ O, ∃ l, IsLam (M : ℤ) w.1 l := by
    intro O hO w hw
    obtain ⟨g', -, h'⟩ := (hv O hO).2.2.2
    obtain ⟨l, hl, -⟩ := h' w hw
    exact ⟨l, hl⟩
  refine ⟨fun v hv' => ?_, fun v hv' u hu hvu => ?_, ⟨g, hgW, fun v hv' => ?_⟩⟩
  · obtain ⟨O, hO, hvO⟩ := mem_biUnion.mp hv'
    exact (hv O hO).2.1 v hvO
  · obtain ⟨O, hO, hvO⟩ := mem_biUnion.mp hv'
    obtain ⟨O', hO', huO⟩ := mem_biUnion.mp hu
    by_cases hOO : O = O'
    · subst hOO
      exact (hv O hO).2.2.1 v hvO u huO hvu
    · have hne1 : v.1 ≠ u.1 := by
        intro h1
        obtain ⟨l, hl⟩ := hlam O hO v hvO
        apply hvu
        refine Prod.ext h1 ?_
        rw [hg O hO v hvO l hl, hg O' hO' u huO l (h1 ▸ hl)]
      refine ⟨hne1, (hv O hO).2.1 v hvO, (hv O' hO').2.1 u huO, ?_⟩
      obtain ⟨LL, hLL, hcar, hroots⟩ := vdata hM hd (hv O hO)
      obtain ⟨LL', hLL', hcar', hroots'⟩ := vdata hM hd (hv O' hO')
      have hsub : ∀ (Q Q' : Finset (Vec × QVec)), Q ∈ s → Q' ∈ s → (∀ w ∈ Q, ∃ y, (w.1, y) ∈ Q') → Q ⊆ Q' := by
        intro Q Q' hQ hQ' h w hw
        obtain ⟨y, hy⟩ := h w hw
        obtain ⟨l, hl⟩ := hlam Q hQ w hw
        have e1 := hg Q hQ w hw l hl
        have e2 := hg Q' hQ' (w.1, y) hy l hl
        have : w = (w.1, y) := Prod.ext rfl (e1.trans e2.symm)
        rw [this]; exact hy
      have hcne : carrier (M : ℤ) LL ≠ carrier (M : ℤ) LL' := by
        intro heq
        apply hOO
        apply Finset.Subset.antisymm
        · exact hsub O O' hO hO' (fun w hw => hcar' w.1 (heq ▸ hroots w hw))
        · exact hsub O' O hO' hO (fun w hw => hcar w.1 (heq.symm ▸ hroots' w hw))
      obtain ⟨x, hx, hxO⟩ := vertex_label hM hd hE bs hb O (hs hO)
      obtain ⟨x', hx', hxO'⟩ := vertex_label hM hd hE bs hb O' (hs hO')
      have hc := hcomp O hO O' hO' hOO x x' hx hx' hxO hxO'
      have e1 := car_of_label hM (hv O hO) hE bs g (hg O hO) LL hLL hroots x hx hxO
      have e2 := car_of_label hM (hv O' hO') hE bs g (hg O' hO') LL' hLL' hroots' x' hx' hxO'
      have hnc := nocross x x' hx hx' hc
      rw [← e1, ← e2] at hnc
      have hmut := (((L57C1.c1 (M : ℤ) hM').2 d hd).2 LL LL' hLL hLL' hcne).mpr hnc
      exact hmut v.1 (hroots v hvO) u.1 (hroots' u huO) hne1
  · obtain ⟨O, hO, hvO⟩ := mem_biUnion.mp hv'
    obtain ⟨l, hl⟩ := hlam O hO v hvO
    exact ⟨l, hl, hg O hO v hvO l hl⟩

theorem ident_of_common_all
    (H : ∀ (M : ℕ), 2 ≤ M → ∀ p : SPerm (2 * M), ∏ i : Fin (2 * M), tsgn (p.2 i) = -1 →
      ∀ d : Vec → Vec → ℤ, IsDeg (M : ℤ) d → ∀ (t : ℕ) (cyc : Fin t → Finset (Fin (2 * M))) (L : Fin t → ℕ)
        (pos : Fin t → Bool), IsCycleEnum p cyc L pos → ∀ bs : Fin t → Fin (2 * M), (∀ C, bs C ∈ cyc C) →
          CommonRealStatement M d p cyc L pos bs) : IdentStatement :=
  ident_of_faceReal_all (fun M hM p hp d hd t cyc L pos hE bs hb =>
    faceReal_of_common hM hd hE bs hb (H M hM p hp d hd t cyc L pos hE bs hb))

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The family matching lemma. -/
theorem realise_family {n m : ℕ} (u V : Fin m → QVec)
    (hu : ∀ k, ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → u k s = 0)
    (hV : ∀ k, ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → V k s = 0)
    {K : Type} [Fintype K] [DecidableEq K] (c c' : Fin n → K)
    (hfib : ∀ q, (univ.filter (fun x => c x = q)).card = (univ.filter (fun x => c' x = q)).card)
    (hmatch : ∀ x y : Fin n, c' y = c x → ∃ ε : Bool, ∀ k, V k ((y : ℤ) + 1) = u k ((x : ℤ) + 1) * tsgn ε)
    (x0 : Fin n) (hx0 : ∀ k, u k ((x0 : ℤ) + 1) = 0) :
    ∃ g ∈ WD n, ∀ k, spAct g (u k) = V k := by
  obtain ⟨σ, hσ⟩ := perm_of_fibres c c' hfib
  have hm : ∀ x, ∃ ε : Bool, ∀ k, V k ((σ x : ℤ) + 1) = u k ((x : ℤ) + 1) * tsgn ε := fun x => hmatch x (σ x) (hσ x)
  let t' : Fin n → Bool := fun x => (hm x).choose
  let P : ℚ := ∏ y ∈ univ.erase x0, tsgn (t' y)
  let t : Fin n → Bool := fun x => if x = x0 then decide (P = 1) else t' x
  refine ⟨(σ, t), ?_, fun k => ?_⟩
  · simp only [WD, mem_filter, mem_univ, true_and]
    rw [← mul_prod_erase univ _ (mem_univ x0)]
    have hP : ∏ y ∈ univ.erase x0, tsgn (t y) = P := by
      apply prod_congr rfl
      intro y hy
      have : y ≠ x0 := ne_of_mem_erase hy
      simp only [t, if_neg this]
    rw [hP]
    simp only [t, if_pos rfl]
    rcases tsgn_prod_pm t' (univ.erase x0) with h | h
    · have : P = 1 := h
      rw [this]; simp [tsgn]
    · have : P = -1 := h
      rw [this]; simp [tsgn]; norm_num
  · apply ext_perm σ _ _ (fun s hs => spAct_out _ (u k) s hs) (hV k)
    intro i
    rw [spAct_at]
    show u k ((i : ℤ) + 1) * tsgn (t i) = V k ((σ i : ℤ) + 1)
    by_cases hi : i = x0
    · subst hi
      obtain ⟨ε, hε⟩ := hm i
      rw [hε k, hx0 k, zero_mul, zero_mul]
    · simp only [t, if_neg hi]
      exact ((hm i).choose_spec k).symm

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- Agreement of `g` and `g'` on the role rows of a carrier. -/
def AgreeRows (M : ℕ) (g g' : SPerm (2 * M)) : L57C1.Lab → Prop
  | .N i => spAct g (ind 1 (2 * i - 1)) = spAct g' (ind 1 (2 * i - 1))
  | .U j => spAct g (alt (2 * j - 1) (2 * (M : ℤ) - 1)) = spAct g' (alt (2 * j - 1) (2 * (M : ℤ) - 1))
  | .P a b => spAct g (ind (2 * a - 1) (2 * b)) = spAct g' (ind (2 * a - 1) (2 * b)) ∧
      spAct g (alt (2 * a - 1) (2 * b)) = spAct g' (alt (2 * a - 1) (2 * b))

/-- Role-row agreement gives agreement on every `λ_α` of the carrier. -/
theorem agree_lamv {M : ℕ} (hM : 2 ≤ M) (g g' : SPerm (2 * M)) (hg : g ∈ WD (2 * M)) (hg' : g' ∈ WD (2 * M))
    (LL : L57C1.Lab) (hLL : LabValid (M : ℤ) LL) (h : AgreeRows M g g' LL) :
    ∀ α ∈ carrier (M : ℤ) LL, spAct g (lamv (M : ℤ) α) = spAct g' (lamv (M : ℤ) α) := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hx0 : 2 * M - 1 < 2 * M := by omega
  let x0 : Fin (2 * M) := ⟨2 * M - 1, hx0⟩
  have hx0v : ((x0 : ℕ) : ℤ) + 1 = 2 * (M : ℤ) := by simp only [x0]; omega
  have hne : ∀ w : Fin (2 * M), w ≠ x0 → (1 ≤ (w : ℤ) + 1 ∧ (w : ℤ) + 1 ≤ 2 * (M : ℤ) - 1) := by
    intro w hw
    have h1 : (w : ℕ) ≠ 2 * M - 1 := fun hh => hw (Fin.ext hh)
    have := w.2
    omega
  intro α hα
  rcases LL with i | j | ⟨a, b⟩
  · simp only [AgreeRows] at h
    simp only [carrier] at hα
    simp only [LabValid] at hLL
    by_cases hi : i < (M : ℤ)
    · rw [if_pos hi, Set.mem_singleton_iff] at hα
      subst hα
      rw [lamv_eq hM' (lam_N hM' i hLL.1 hi)]
      have e1 : rowN i = - ind 1 (2 * i - 1) := by rw [← src_N, neg_neg]
      rw [e1, spAct_neg, spAct_neg, h]
    · rw [if_neg hi] at hα
      have hiM : i = (M : ℤ) := by omega
      subst hiM
      have hsum : rowNa (M : ℤ) + rowNb (M : ℤ) = - ind 1 (2 * (M : ℤ) - 1) := by rw [← src_NM, neg_neg]
      have hX : spAct g (rowNa (M : ℤ) + rowNb (M : ℤ)) = spAct g' (rowNa (M : ℤ) + rowNb (M : ℤ)) := by
        rw [hsum, spAct_neg, spAct_neg, h]
      have hS0 : (rowNa (M : ℤ) + rowNb (M : ℤ)) (((x0 : ℕ) : ℤ) + 1) = 0 := by
        rw [hx0v]; simp only [Pi.add_apply, rowNa, rowNb]
        split_ifs <;> (try norm_num) <;> omega
      have hS1 : ∀ w : Fin (2 * M), w ≠ x0 → (rowNa (M : ℤ) + rowNb (M : ℤ)) (((w : ℕ) : ℤ) + 1) ≠ 0 := by
        intro w hw
        have := hne w hw
        simp only [Pi.add_apply, rowNa, rowNb]
        split_ifs <;> (try norm_num) <;> omega
      have hRa : ∀ w : Fin (2 * M), w ≠ x0 → rowNa (M : ℤ) (((w : ℕ) : ℤ) + 1) =
          (rowNa (M : ℤ) + rowNb (M : ℤ)) (((w : ℕ) : ℤ) + 1) / 2 := by
        intro w hw
        have := hne w hw
        simp only [Pi.add_apply, rowNa, rowNb]
        split_ifs <;> (try norm_num) <;> omega
      have hRb : ∀ w : Fin (2 * M), w ≠ x0 → rowNb (M : ℤ) (((w : ℕ) : ℤ) + 1) =
          (rowNb (M : ℤ) + rowNa (M : ℤ)) (((w : ℕ) : ℤ) + 1) / 2 := by
        intro w hw
        have := hne w hw
        simp only [Pi.add_apply, rowNa, rowNb]
        split_ifs <;> (try norm_num) <;> omega
      have hA := spin_row_unique (rowNa (M : ℤ)) (rowNb (M : ℤ)) x0 hS0 hS1 hRa g g' hg hg' hX
      have hB := spin_row_unique (rowNb (M : ℤ)) (rowNa (M : ℤ)) x0 (by rw [add_comm]; exact hS0)
        (fun w hw => by rw [add_comm]; exact hS1 w hw) hRb g g' hg hg' (by rw [add_comm]; exact hX)
      rcases hα with rfl | hα
      · rw [lamv_eq hM' (lam_Na hM')]; exact hA
      · rw [Set.mem_singleton_iff] at hα; subst hα
        rw [lamv_eq hM' (lam_Nb hM')]; exact hB
  · simp only [AgreeRows] at h
    simp only [carrier] at hα
    simp only [LabValid] at hLL
    by_cases hj : 1 < j
    · rw [if_pos hj, Set.mem_singleton_iff] at hα
      subst hα
      rw [lamv_eq hM' (lam_U hM' j (by omega) hLL.2), src_U]
      exact h
    · rw [if_neg hj] at hα
      have hj1 : j = 1 := by omega
      subst hj1
      have hsum : rowU1 (M : ℤ) (-1) + rowU1 (M : ℤ) 1 = alt (2 * 1 - 1) (2 * (M : ℤ) - 1) := by
        rw [src_U1]; norm_num
      have hX : spAct g (rowU1 (M : ℤ) (-1) + rowU1 (M : ℤ) 1) = spAct g' (rowU1 (M : ℤ) (-1) + rowU1 (M : ℤ) 1) := by
        rw [hsum]; exact h
      have hS0 : (rowU1 (M : ℤ) (-1) + rowU1 (M : ℤ) 1) (((x0 : ℕ) : ℤ) + 1) = 0 := by
        rw [hx0v]; simp only [Pi.add_apply, rowU1]
        split_ifs <;> (try norm_num) <;> omega
      have hS1 : ∀ w : Fin (2 * M), w ≠ x0 → (rowU1 (M : ℤ) (-1) + rowU1 (M : ℤ) 1) (((w : ℕ) : ℤ) + 1) ≠ 0 := by
        intro w hw
        have := hne w hw
        simp only [Pi.add_apply, rowU1]
        split_ifs <;> (try norm_num) <;> omega
      have hRa : ∀ w : Fin (2 * M), w ≠ x0 → rowU1 (M : ℤ) (-1) (((w : ℕ) : ℤ) + 1) =
          (rowU1 (M : ℤ) (-1) + rowU1 (M : ℤ) 1) (((w : ℕ) : ℤ) + 1) / 2 := by
        intro w hw
        have := hne w hw
        simp only [Pi.add_apply, rowU1]
        split_ifs <;> (try norm_num) <;> omega
      have hRb : ∀ w : Fin (2 * M), w ≠ x0 → rowU1 (M : ℤ) 1 (((w : ℕ) : ℤ) + 1) =
          (rowU1 (M : ℤ) 1 + rowU1 (M : ℤ) (-1)) (((w : ℕ) : ℤ) + 1) / 2 := by
        intro w hw
        have := hne w hw
        simp only [Pi.add_apply, rowU1]
        split_ifs <;> (try norm_num) <;> omega
      have hA := spin_row_unique (rowU1 (M : ℤ) (-1)) (rowU1 (M : ℤ) 1) x0 hS0 hS1 hRa g g' hg hg' hX
      have hB := spin_row_unique (rowU1 (M : ℤ) 1) (rowU1 (M : ℤ) (-1)) x0 (by rw [add_comm]; exact hS0)
        (fun w hw => by rw [add_comm]; exact hS1 w hw) hRb g g' hg hg' (by rw [add_comm]; exact hX)
      rcases hα with rfl | hα
      · rw [lamv_eq hM' (lam_U1m hM')]; exact hA
      · rw [Set.mem_singleton_iff] at hα; subst hα
        rw [lamv_eq hM' (lam_U1p hM')]; exact hB
  · obtain ⟨hI, hA⟩ := h
    simp only [carrier] at hα
    simp only [LabValid] at hLL
    obtain ⟨h1, h2, h3⟩ := hLL
    have ePa : rowPa a b = (1 / 2 : ℚ) • (ind (2 * a - 1) (2 * b) + alt (2 * a - 1) (2 * b)) := by
      rw [← src_PX, ← src_PY]; funext t
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    have ePb : rowPb a b = (1 / 2 : ℚ) • (alt (2 * a - 1) (2 * b) - ind (2 * a - 1) (2 * b)) := by
      rw [← src_PX, ← src_PY]; funext t
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    rcases hα with rfl | hα
    · rw [lamv_eq hM' (lam_Pa hM' a b h1 h2 h3), ePa, spAct_smul, spAct_smul, spAct_add, spAct_add, hI, hA]
    · rw [Set.mem_singleton_iff] at hα; subst hα
      rw [lamv_eq hM' (lam_Pb hM' a b h1 h2 h3), ePb, spAct_smul, spAct_smul, spAct_sub, spAct_sub, hI, hA]

/-- one `g ∈ W(D_n)` that agrees, on the role rows of each vertex's carrier, with
every realiser of that vertex (a statement about rows only: the laminar residual matching). -/
def RowRealStatement (M : ℕ) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) {t : ℕ} (cyc : Fin t → Finset (Fin (2 * M)))
    (L : Fin t → ℕ) (pos : Fin t → Bool) (bs : Fin t → Fin (2 * M)) : Prop :=
  ∀ s : Finset (Finset (Vec × QVec)), s ⊆ Kverts M d p →
    (∀ O ∈ s, ∀ O' ∈ s, O ≠ O' → ∀ x x' : L57J.Lab t (2 * M), L57J.IsLabel (2 * M) L pos x →
      L57J.IsLabel (2 * M) L pos x' → HasLabel M cyc bs O x → HasLabel M cyc bs O' x' → L57J.LabCompat (2 * M) L x x') →
    ∃ g ∈ WD (2 * M), ∀ O ∈ s, ∀ (LL : L57C1.Lab) (g' : SPerm (2 * M)), LabValid (M : ℤ) LL → g' ∈ WD (2 * M) →
      (∀ w ∈ O, w.1 ∈ carrier (M : ℤ) LL ∧ w.2 = spAct g' (lamv (M : ℤ) w.1)) → AgreeRows M g g' LL

/-- The common realiser from the row statement. -/
theorem common_of_rows {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (bs : Fin t → Fin (2 * M))
    (H : RowRealStatement M d p cyc L pos bs) : CommonRealStatement M d p cyc L pos bs := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  intro s hs hcomp
  obtain ⟨g, hgW, hg⟩ := H s hs hcomp
  refine ⟨g, hgW, fun O hO w hw l hl => ?_⟩
  obtain ⟨LL, hLL, g', hg', hform, -⟩ := kvert_form hM hd ((mem_Kverts hM d p O).mp (hs hO))
  have hag := agree_lamv hM g g' hgW hg' LL hLL (hg O hO LL g' hLL hg' hform)
  rw [(hform w hw).2, ← hag w.1 (hform w hw).1, lamv_eq hM' hl]

theorem ident_of_rows_all
    (H : ∀ (M : ℕ), 2 ≤ M → ∀ p : SPerm (2 * M), ∏ i : Fin (2 * M), tsgn (p.2 i) = -1 →
      ∀ d : Vec → Vec → ℤ, IsDeg (M : ℤ) d → ∀ (t : ℕ) (cyc : Fin t → Finset (Fin (2 * M))) (L : Fin t → ℕ)
        (pos : Fin t → Bool), IsCycleEnum p cyc L pos → ∀ bs : Fin t → Fin (2 * M), (∀ C, bs C ∈ cyc C) →
          RowRealStatement M d p cyc L pos bs) : IdentStatement :=
  ident_of_common_all (fun M hM p hp d hd t cyc L pos hE bs hb =>
    common_of_rows hM hd bs (H M hM p hp d hd t cyc L pos hE bs hb))

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The sum over the axes whose pattern contains `B`, split by the pattern. -/
lemma sum_pattern_fib {m : ℕ} {Z : Type} [Fintype Z] (A : Z → Finset (Fin m)) (w : Z → ℤ) (B : Finset (Fin m)) :
    ∑ x ∈ univ.filter (fun x => B ⊆ A x), w x =
      ∑ C ∈ univ.filter (fun C => B ⊆ C), ∑ x ∈ univ.filter (fun x => A x = C), w x := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun x => B ⊆ A x)) (t := univ.filter (fun C => B ⊆ C)) (g := A)
    (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx)]
  apply sum_congr rfl
  intro C hC
  simp only [mem_filter, mem_univ, true_and] at hC
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨by rw [h]; exact hC, h⟩

/-- Splitting off the pattern `B` itself. -/
lemma sum_supset_split {m : ℕ} (B : Finset (Fin m)) (F : Finset (Fin m) → ℤ) :
    ∑ C ∈ univ.filter (fun C => B ⊆ C), F C = F B + ∑ C ∈ univ.filter (fun C => B ⊂ C), F C := by
  rw [← add_sum_erase _ _ (show B ∈ univ.filter (fun C => B ⊆ C) by simp)]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext C
  simp only [mem_erase, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h2, h1⟩; exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, fun e => h2 e.symm⟩
  · intro h; exact ⟨fun e => h.ne e.symm, h.1⟩

/-- Pattern-sum inversion: sums over "pattern contains `B`" determine the sums over each exact pattern. -/
theorem pattern_sum_eq {m : ℕ} {X Y : Type} [Fintype X] [Fintype Y] (A : X → Finset (Fin m)) (A' : Y → Finset (Fin m))
    (w : X → ℤ) (w' : Y → ℤ)
    (h : ∀ B : Finset (Fin m),
      ∑ x ∈ univ.filter (fun x => B ⊆ A x), w x = ∑ y ∈ univ.filter (fun y => B ⊆ A' y), w' y)
    (B : Finset (Fin m)) :
    ∑ x ∈ univ.filter (fun x => A x = B), w x = ∑ y ∈ univ.filter (fun y => A' y = B), w' y := by
  suffices H : ∀ k : ℕ, ∀ B : Finset (Fin m), m + 1 - B.card = k →
      ∑ x ∈ univ.filter (fun x => A x = B), w x = ∑ y ∈ univ.filter (fun y => A' y = B), w' y from H _ B rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro B hk
    have e1 := sum_pattern_fib A w B
    have e2 := sum_pattern_fib A' w' B
    rw [sum_supset_split B] at e1 e2
    have e3 : ∑ C ∈ univ.filter (fun C => B ⊂ C), ∑ x ∈ univ.filter (fun x => A x = C), w x =
        ∑ C ∈ univ.filter (fun C => B ⊂ C), ∑ y ∈ univ.filter (fun y => A' y = C), w' y := by
      apply sum_congr rfl
      intro C hC
      have hBC : B ⊂ C := (mem_filter.mp hC).2
      have h1 := card_lt_card hBC
      have h2 : C.card ≤ m := by simpa using card_le_univ C
      exact ih (m + 1 - C.card) (by omega) C rfl
    have := h B
    linarith

/-- Realising a family of rows by support patterns. -/
theorem realise_pattern {n m : ℕ} (u V : Fin m → QVec)
    (hu : ∀ k, ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → u k s = 0)
    (hV : ∀ k, ∀ s : ℤ, ¬ (1 ≤ s ∧ s ≤ (n : ℤ)) → V k s = 0)
    (hcount : ∀ B : Finset (Fin m), (univ.filter (fun x : Fin n => ∀ k ∈ B, u k ((x : ℤ) + 1) ≠ 0)).card =
      (univ.filter (fun y : Fin n => ∀ k ∈ B, V k ((y : ℤ) + 1) ≠ 0)).card)
    (hval : ∀ x y : Fin n, (∀ k, u k ((x : ℤ) + 1) ≠ 0 ↔ V k ((y : ℤ) + 1) ≠ 0) →
      ∃ ε : Bool, ∀ k, V k ((y : ℤ) + 1) = u k ((x : ℤ) + 1) * tsgn ε)
    (x0 : Fin n) (hx0 : ∀ k, u k ((x0 : ℤ) + 1) = 0) :
    ∃ g ∈ WD n, ∀ k, spAct g (u k) = V k := by
  let A : Fin n → Finset (Fin m) := fun x => univ.filter (fun k => u k ((x : ℤ) + 1) ≠ 0)
  let A' : Fin n → Finset (Fin m) := fun y => univ.filter (fun k => V k ((y : ℤ) + 1) ≠ 0)
  have hsub : ∀ (B : Finset (Fin m)) (x : Fin n), B ⊆ A x ↔ ∀ k ∈ B, u k ((x : ℤ) + 1) ≠ 0 := by
    intro B x; simp only [A, subset_iff, mem_filter, mem_univ, true_and]
  have hsub' : ∀ (B : Finset (Fin m)) (y : Fin n), B ⊆ A' y ↔ ∀ k ∈ B, V k ((y : ℤ) + 1) ≠ 0 := by
    intro B y; simp only [A', subset_iff, mem_filter, mem_univ, true_and]
  have hfib : ∀ q, (univ.filter (fun x => A x = q)).card = (univ.filter (fun y => A' y = q)).card := by
    intro q
    have := pattern_sum_eq A A' (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) (fun B => by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      have e1 : univ.filter (fun x => B ⊆ A x) = univ.filter (fun x : Fin n => ∀ k ∈ B, u k ((x : ℤ) + 1) ≠ 0) :=
        filter_congr (fun x _ => hsub B x)
      have e2 : univ.filter (fun y => B ⊆ A' y) = univ.filter (fun y : Fin n => ∀ k ∈ B, V k ((y : ℤ) + 1) ≠ 0) :=
        filter_congr (fun y _ => hsub' B y)
      rw [e1, e2, hcount B]) q
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  refine realise_family u V hu hV A A' hfib (fun x y hxy => hval x y (fun k => ?_)) x0 hx0
  have h1 : k ∈ A x ↔ k ∈ A' y := by rw [hxy]
  simp only [A, A', mem_filter, mem_univ, true_and] at h1
  exact h1

/-- The axes where every row of `insert l B` is nonzero. -/
lemma filter_insert_rows {n m : ℕ} (W : Fin m → QVec) (l : Fin m) (B : Finset (Fin m)) :
    univ.filter (fun x : Fin n => ∀ k ∈ insert l B, W k ((x : ℤ) + 1) ≠ 0) =
      supp n (W l) ∩ univ.filter (fun x : Fin n => ∀ k ∈ B, W k ((x : ℤ) + 1) ≠ 0) := by
  ext x
  simp only [supp, mem_inter, mem_filter, mem_univ, true_and, forall_mem_insert]

/-- Counts from an intersection-closed support family. -/
theorem count_of_closure {n m : ℕ} (u V : Fin m → QVec)
    (hsize : ∀ k, (supp n (u k)).card = (supp n (V k)).card)
    (hpair : ∀ k l, (Disjoint (supp n (u k)) (supp n (u l)) ∧ Disjoint (supp n (V k)) (supp n (V l))) ∨
      ∃ r, supp n (u k) ∩ supp n (u l) = supp n (u r) ∧ supp n (V k) ∩ supp n (V l) = supp n (V r))
    (B : Finset (Fin m)) :
    (univ.filter (fun x : Fin n => ∀ k ∈ B, u k ((x : ℤ) + 1) ≠ 0)).card =
      (univ.filter (fun y : Fin n => ∀ k ∈ B, V k ((y : ℤ) + 1) ≠ 0)).card := by
  have key : ∀ B : Finset (Fin m),
      (univ.filter (fun x : Fin n => ∀ k ∈ B, u k ((x : ℤ) + 1) ≠ 0) = ∅ ∧
        univ.filter (fun y : Fin n => ∀ k ∈ B, V k ((y : ℤ) + 1) ≠ 0) = ∅) ∨
      B = ∅ ∨
      ∃ r, univ.filter (fun x : Fin n => ∀ k ∈ B, u k ((x : ℤ) + 1) ≠ 0) = supp n (u r) ∧
        univ.filter (fun y : Fin n => ∀ k ∈ B, V k ((y : ℤ) + 1) ≠ 0) = supp n (V r) := by
    intro B
    refine Finset.induction_on B (Or.inr (Or.inl rfl)) ?_
    intro l B _ ih
    rw [filter_insert_rows u l B, filter_insert_rows V l B]
    rcases ih with ⟨h1, h2⟩ | h0 | ⟨r, h1, h2⟩
    · left; rw [h1, h2]; simp
    · subst h0
      right; right
      refine ⟨l, ?_, ?_⟩
      · ext x; simp
      · ext x; simp
    · rw [h1, h2]
      rcases hpair l r with ⟨d1, d2⟩ | ⟨r', e1, e2⟩
      · left; exact ⟨disjoint_iff_inter_eq_empty.mp d1, disjoint_iff_inter_eq_empty.mp d2⟩
      · right; right; exact ⟨r', e1, e2⟩
  rcases key B with ⟨h1, h2⟩ | h0 | ⟨r, h1, h2⟩
  · rw [h1, h2]
  · subst h0; simp
  · rw [h1, h2]; exact hsize r

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The roles of a row: the interval row, the alternating row, the half row of a mixed carrier. -/
inductive Role where
  | I
  | A
  | H
  deriving DecidableEq

instance : Fintype Role where
  elems := {Role.I, Role.A, Role.H}
  complete := fun r => by cases r <;> simp

/-- The source rows of a carrier by role (`0` where the carrier has no row of that role). -/
def srcRow (M : ℕ) : L57C1.Lab → Role → QVec
  | .N i, .I => ind 1 (2 * i - 1)
  | .U j, .A => alt (2 * j - 1) (2 * (M : ℤ) - 1)
  | .P a b, .I => ind (2 * a - 1) (2 * b)
  | .P a b, .A => alt (2 * a - 1) (2 * b)
  | .P a b, .H => rowPa a b
  | _, _ => 0

lemma srcRow_zero {M : ℕ} (LL : L57C1.Lab) (hLL : LabValid (M : ℤ) LL) (r : Role) (s : ℤ)
    (hs : ¬ (1 ≤ s ∧ s ≤ 2 * (M : ℤ) - 1)) : srcRow M LL r s = 0 := by
  rcases LL with i | j | ⟨a, b⟩ <;> cases r <;> simp only [srcRow, LabValid] at hLL ⊢ <;>
    first
    | rfl
    | (simp only [ind, alt, rowPa]; split_ifs <;> first | rfl | (exfalso; omega))

lemma srcRow_pm (M : ℕ) (LL : L57C1.Lab) (r : Role) (s : ℤ) :
    srcRow M LL r s = 0 ∨ srcRow M LL r s = 1 ∨ srcRow M LL r s = -1 := by
  rcases LL with i | j | ⟨a, b⟩ <;> cases r <;> simp only [srcRow, ind, alt, rowPa, Pi.zero_apply] <;>
    (try split_ifs) <;> simp

/-- A datum of a vertex: a valid carrier, a realiser in `W(D_n)`, every pair over the carrier with attachment `g λ`, every
carrier root present. -/
def IsDatum (M : ℕ) (O : Finset (Vec × QVec)) (LL : L57C1.Lab) (g : SPerm (2 * M)) : Prop :=
  LabValid (M : ℤ) LL ∧ g ∈ WD (2 * M) ∧ (∀ w ∈ O, w.1 ∈ carrier (M : ℤ) LL ∧ w.2 = spAct g (lamv (M : ℤ) w.1)) ∧
    (∀ α ∈ carrier (M : ℤ) LL, (α, spAct g (lamv (M : ℤ) α)) ∈ O)

/-- Agreement on every `λ` of the carrier gives agreement on the role rows. -/
lemma agree_of_lamv {M : ℕ} (hM : 2 ≤ M) (g g' : SPerm (2 * M)) (LL : L57C1.Lab) (hLL : LabValid (M : ℤ) LL)
    (h : ∀ α ∈ carrier (M : ℤ) LL, spAct g (lamv (M : ℤ) α) = spAct g' (lamv (M : ℤ) α)) : AgreeRows M g g' LL := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  rcases LL with i | j | ⟨a, b⟩
  · simp only [LabValid] at hLL
    simp only [AgreeRows]
    by_cases hi : i < (M : ℤ)
    · have h1 := h (- asimp (M : ℤ) (2 * i - 1)) (by simp [carrier, hi])
      rw [lamv_eq hM' (lam_N hM' i hLL.1 hi)] at h1
      rw [← src_N, spAct_neg, spAct_neg, h1]
    · have hiM : i = (M : ℤ) := by omega
      subst hiM
      have h1 := h (- asimp (M : ℤ) (2 * (M : ℤ) - 1)) (by simp [carrier])
      have h2 := h (- asimp (M : ℤ) (2 * (M : ℤ))) (by simp [carrier])
      rw [lamv_eq hM' (lam_Na hM')] at h1
      rw [lamv_eq hM' (lam_Nb hM')] at h2
      rw [← src_NM, spAct_neg, spAct_neg, spAct_add, spAct_add, h1, h2]
  · simp only [LabValid] at hLL
    simp only [AgreeRows]
    by_cases hj : 1 < j
    · have h1 := h (e (2 * j - 2) + e (2 * j - 1)) (by simp [carrier, hj])
      rw [lamv_eq hM' (lam_U hM' j (by omega) hLL.2), src_U] at h1
      exact h1
    · have hj1 : j = 1 := by omega
      subst hj1
      have h1 := h (e 1 - e (2 * (M : ℤ))) (by simp [carrier])
      have h2 := h (e 1 + e (2 * (M : ℤ))) (by simp [carrier])
      rw [lamv_eq hM' (lam_U1m hM')] at h1
      rw [lamv_eq hM' (lam_U1p hM')] at h2
      have hsum : alt (2 * 1 - 1) (2 * (M : ℤ) - 1) = rowU1 (M : ℤ) (-1) + rowU1 (M : ℤ) 1 := by
        rw [src_U1]; norm_num
      rw [hsum, spAct_add, spAct_add, h1, h2]
  · simp only [LabValid] at hLL
    obtain ⟨h1, h2, h3⟩ := hLL
    simp only [AgreeRows]
    have ha := h _ (show e (max 1 (2 * a - 2)) - e (2 * b) ∈ carrier (M : ℤ) (.P a b) from Set.mem_insert _ _)
    have hb := h _ (show e (2 * a - 1) - e (2 * b + 1) ∈ carrier (M : ℤ) (.P a b) from
      Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [lamv_eq hM' (lam_Pa hM' a b h1 h2 h3)] at ha
    rw [lamv_eq hM' (lam_Pb hM' a b h1 h2 h3)] at hb
    refine ⟨?_, ?_⟩
    · rw [← src_PX, spAct_sub, spAct_sub, ha, hb]
    · rw [← src_PY, spAct_add, spAct_add, ha, hb]

/-- The carrier of a vertex is unique. -/
lemma carrier_unique {M : ℕ} (hM : 2 ≤ M) {O : Finset (Vec × QVec)} (LL LL' : L57C1.Lab) (hLL : LabValid (M : ℤ) LL)
    (hLL' : LabValid (M : ℤ) LL') (h : ∀ α ∈ carrier (M : ℤ) LL, ∃ y, (α, y) ∈ O)
    (h' : ∀ w ∈ O, w.1 ∈ carrier (M : ℤ) LL') : LL' = LL := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  rcases LL with i | j | ⟨a, b⟩
  · simp only [LabValid] at hLL
    by_cases hi : i < (M : ℤ)
    · obtain ⟨y, hy⟩ := h (- asimp (M : ℤ) (2 * i - 1)) (by simp [carrier, hi])
      exact kind_N hM' LL' hLL' i hLL.1 hi (h' _ hy)
    · have hiM : i = (M : ℤ) := by omega
      subst hiM
      obtain ⟨y, hy⟩ := h (- asimp (M : ℤ) (2 * (M : ℤ) - 1)) (by simp [carrier])
      exact kind_NM hM' LL' hLL' (h' _ hy)
  · simp only [LabValid] at hLL
    by_cases hj : 1 < j
    · obtain ⟨y, hy⟩ := h (e (2 * j - 2) + e (2 * j - 1)) (by simp [carrier, hj])
      exact kind_U hM' LL' hLL' j (by omega) hLL.2 (h' _ hy)
    · have hj1 : j = 1 := by omega
      subst hj1
      obtain ⟨y, hy⟩ := h (e 1 - e (2 * (M : ℤ))) (by simp [carrier])
      exact kind_U1 hM' LL' hLL' (h' _ hy)
  · simp only [LabValid] at hLL
    obtain ⟨h1, h2, h3⟩ := hLL
    obtain ⟨y, hy⟩ := h _ (show e (max 1 (2 * a - 2)) - e (2 * b) ∈ carrier (M : ℤ) (.P a b) from Set.mem_insert _ _)
    exact kind_P hM' LL' hLL' a b h1 h2 h3 (h' _ hy)

/-- Agreement on the source rows of the carrier, then on the role rows. -/
lemma agree_src {M : ℕ} (g g2 g' : SPerm (2 * M)) (LL : L57C1.Lab)
    (h : ∀ r : Role, spAct g (srcRow M LL r) = spAct g2 (srcRow M LL r)) (h2 : AgreeRows M g2 g' LL) :
    AgreeRows M g g' LL := by
  rcases LL with i | j | ⟨a, b⟩
  · have e1 := h .I
    simp only [srcRow] at e1
    simp only [AgreeRows] at h2 ⊢
    rw [e1, h2]
  · have e1 := h .A
    simp only [srcRow] at e1
    simp only [AgreeRows] at h2 ⊢
    rw [e1, h2]
  · have e1 := h .I
    have e2 := h .A
    simp only [srcRow] at e1 e2
    simp only [AgreeRows] at h2 ⊢
    exact ⟨e1.trans h2.1, e2.trans h2.2⟩

/-- The two-vertex statement: For two vertices of `K(p)` (the same
vertex allowed) whose labels are compatible when the vertices differ, and data `(LL, g)`, `(LL', g')` of them, and roles
`r`, `r'`: (a) the source supports of `srcRow LL r` and `srcRow LL' r'` are disjoint and their images under `g`, `g'` are
disjoint, or their intersections are, on both sides at once, the support of one role row of one of the two vertices (with its
own realiser); (b) at a source axis `x` and a target axis `y` with the same support pattern on all role rows of the two
vertices, where both rows are nonzero, the products of the two values agree. -/
def PairStatement (M : ℕ) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) {t : ℕ} (cyc : Fin t → Finset (Fin (2 * M)))
    (L : Fin t → ℕ) (pos : Fin t → Bool) (bs : Fin t → Fin (2 * M)) : Prop :=
  ∀ O ∈ Kverts M d p, ∀ O' ∈ Kverts M d p,
    (O ≠ O' → ∀ x x' : L57J.Lab t (2 * M), L57J.IsLabel (2 * M) L pos x → L57J.IsLabel (2 * M) L pos x' →
      HasLabel M cyc bs O x → HasLabel M cyc bs O' x' → L57J.LabCompat (2 * M) L x x') →
    ∀ (LL LL' : L57C1.Lab) (g g' : SPerm (2 * M)), IsDatum M O LL g → IsDatum M O' LL' g' →
    ∀ r r' : Role,
      ((Disjoint (supp (2 * M) (srcRow M LL r)) (supp (2 * M) (srcRow M LL' r')) ∧
          Disjoint (supp (2 * M) (spAct g (srcRow M LL r))) (supp (2 * M) (spAct g' (srcRow M LL' r')))) ∨
        (∃ r'' : Role,
          supp (2 * M) (srcRow M LL r) ∩ supp (2 * M) (srcRow M LL' r') = supp (2 * M) (srcRow M LL r'') ∧
          supp (2 * M) (spAct g (srcRow M LL r)) ∩ supp (2 * M) (spAct g' (srcRow M LL' r')) =
            supp (2 * M) (spAct g (srcRow M LL r''))) ∨
        (∃ r'' : Role,
          supp (2 * M) (srcRow M LL r) ∩ supp (2 * M) (srcRow M LL' r') = supp (2 * M) (srcRow M LL' r'') ∧
          supp (2 * M) (spAct g (srcRow M LL r)) ∩ supp (2 * M) (spAct g' (srcRow M LL' r')) =
            supp (2 * M) (spAct g' (srcRow M LL' r'')))) ∧
      ∀ x y : Fin (2 * M),
        (∀ r'' : Role, (srcRow M LL r'' ((x : ℤ) + 1) ≠ 0 ↔ spAct g (srcRow M LL r'') ((y : ℤ) + 1) ≠ 0) ∧
          (srcRow M LL' r'' ((x : ℤ) + 1) ≠ 0 ↔ spAct g' (srcRow M LL' r'') ((y : ℤ) + 1) ≠ 0)) →
        srcRow M LL r ((x : ℤ) + 1) ≠ 0 → srcRow M LL' r' ((x : ℤ) + 1) ≠ 0 →
        spAct g (srcRow M LL r) ((y : ℤ) + 1) ≠ 0 → spAct g' (srcRow M LL' r') ((y : ℤ) + 1) ≠ 0 →
        srcRow M LL r ((x : ℤ) + 1) * srcRow M LL' r' ((x : ℤ) + 1) =
          spAct g (srcRow M LL r) ((y : ℤ) + 1) * spAct g' (srcRow M LL' r') ((y : ℤ) + 1)

lemma sq_of_pm {q : ℚ} (h : q = 0 ∨ q = 1 ∨ q = -1) (h0 : q ≠ 0) : q * q = 1 := by
  rcases h with h | h | h
  · exact absurd h h0
  · rw [h]; norm_num
  · rw [h]; norm_num

/-- RowRealStatement from the two-vertex statement. -/
theorem rowReal_of_pair {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (bs : Fin t → Fin (2 * M))
    (H : PairStatement M d p cyc L pos bs) : RowRealStatement M d p cyc L pos bs := by
  intro s hs hcomp
  have hdat : ∀ O ∈ s, ∃ LL : L57C1.Lab, ∃ g : SPerm (2 * M), IsDatum M O LL g := by
    intro O hO
    obtain ⟨LL, hLL, g, hg, hform, hcar⟩ := kvert_form hM hd ((mem_Kverts hM d p O).mp (hs hO))
    exact ⟨LL, g, hLL, hg, hform, hcar⟩
  choose LLf gf hD using hdat
  let ι := {O // O ∈ s} × Role
  let e := Fintype.equivFin ι
  let U : ι → QVec := fun i => srcRow M (LLf i.1.1 i.1.2) i.2
  let W : ι → QVec := fun i => spAct (gf i.1.1 i.1.2) (srcRow M (LLf i.1.1 i.1.2) i.2)
  let u : Fin (Fintype.card ι) → QVec := fun k => U (e.symm k)
  let V : Fin (Fintype.card ι) → QVec := fun k => W (e.symm k)
  have hidx : ∀ i : ι, u (e i) = U i ∧ V (e i) = W i := fun i =>
    ⟨by simp only [u, Equiv.symm_apply_apply], by simp only [V, Equiv.symm_apply_apply]⟩
  have hPk := fun (k l : Fin (Fintype.card ι)) =>
    H (e.symm k).1.1 (hs (e.symm k).1.2) (e.symm l).1.1 (hs (e.symm l).1.2)
      (fun hne x x' hx hx' hOx hOx' => hcomp _ (e.symm k).1.2 _ (e.symm l).1.2 hne x x' hx hx' hOx hOx')
      _ _ _ _ (hD _ (e.symm k).1.2) (hD _ (e.symm l).1.2) (e.symm k).2 (e.symm l).2
  have hu : ∀ k, ∀ s' : ℤ, ¬ (1 ≤ s' ∧ s' ≤ ((2 * M : ℕ) : ℤ)) → u k s' = 0 := by
    intro k s' hs'
    exact srcRow_zero _ (hD _ (e.symm k).1.2).1 _ s' (by push_cast at hs'; omega)
  have hV : ∀ k, ∀ s' : ℤ, ¬ (1 ≤ s' ∧ s' ≤ ((2 * M : ℕ) : ℤ)) → V k s' = 0 := by
    intro k s' hs'
    exact spAct_out _ _ s' hs'
  have hpmu : ∀ k (z : ℤ), u k z = 0 ∨ u k z = 1 ∨ u k z = -1 := fun k z => srcRow_pm M _ _ z
  have hpmV : ∀ k (y : Fin (2 * M)), V k ((y : ℤ) + 1) = 0 ∨ V k ((y : ℤ) + 1) = 1 ∨ V k ((y : ℤ) + 1) = -1 :=
    fun k y => spAct_pm _ _ (fun z => srcRow_pm M _ _ _) y
  have hcount := count_of_closure (n := 2 * M) u V (fun k => (card_supp_spAct _ _).symm) (fun k l => by
    rcases (hPk k l).1 with h1 | ⟨r'', h1, h2⟩ | ⟨r'', h1, h2⟩
    · exact Or.inl h1
    · right
      refine ⟨e ((e.symm k).1, r''), ?_, ?_⟩
      · rw [(hidx _).1]; exact h1
      · rw [(hidx _).2]; exact h2
    · right
      refine ⟨e ((e.symm l).1, r''), ?_, ?_⟩
      · rw [(hidx _).1]; exact h1
      · rw [(hidx _).2]; exact h2)
  have hval : ∀ x y : Fin (2 * M), (∀ k, u k ((x : ℤ) + 1) ≠ 0 ↔ V k ((y : ℤ) + 1) ≠ 0) →
      ∃ ε : Bool, ∀ k, V k ((y : ℤ) + 1) = u k ((x : ℤ) + 1) * tsgn ε := by
    intro x y hxy
    have hpat : ∀ k : Fin (Fintype.card ι), ∀ r'' : Role,
        (srcRow M (LLf (e.symm k).1.1 (e.symm k).1.2) r'' ((x : ℤ) + 1) ≠ 0 ↔
          spAct (gf (e.symm k).1.1 (e.symm k).1.2) (srcRow M (LLf (e.symm k).1.1 (e.symm k).1.2) r'') ((y : ℤ) + 1) ≠ 0) := by
      intro k r''
      have := hxy (e ((e.symm k).1, r''))
      rw [(hidx _).1, (hidx _).2] at this
      exact this
    by_cases hA : ∃ k0, u k0 ((x : ℤ) + 1) ≠ 0
    · obtain ⟨k0, hk0⟩ := hA
      have hb0 : V k0 ((y : ℤ) + 1) ≠ 0 := (hxy k0).mp hk0
      have hb2 : V k0 ((y : ℤ) + 1) * V k0 ((y : ℤ) + 1) = 1 := sq_of_pm (hpmV k0 y) hb0
      have hab : u k0 ((x : ℤ) + 1) * V k0 ((y : ℤ) + 1) = 1 ∨ u k0 ((x : ℤ) + 1) * V k0 ((y : ℤ) + 1) = -1 := by
        rcases hpmu k0 ((x : ℤ) + 1) with h | h | h
        · exact absurd h hk0
        · rcases hpmV k0 y with h' | h' | h'
          · exact absurd h' hb0
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
        · rcases hpmV k0 y with h' | h' | h'
          · exact absurd h' hb0
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
      refine ⟨decide (u k0 ((x : ℤ) + 1) * V k0 ((y : ℤ) + 1) = 1), fun k => ?_⟩
      have hts : tsgn (decide (u k0 ((x : ℤ) + 1) * V k0 ((y : ℤ) + 1) = 1)) =
          u k0 ((x : ℤ) + 1) * V k0 ((y : ℤ) + 1) := by
        rcases hab with h | h
        · rw [h]; norm_num [tsgn]
        · rw [h]; norm_num [tsgn]
      rw [hts]
      by_cases hk : u k ((x : ℤ) + 1) = 0
      · have : V k ((y : ℤ) + 1) = 0 := by
          by_contra hc; exact ((hxy k).mpr hc) hk
        rw [this, hk, zero_mul]
      · have hbk : V k ((y : ℤ) + 1) ≠ 0 := (hxy k).mp hk
        have hprod' : u k ((x : ℤ) + 1) * u k0 ((x : ℤ) + 1) = V k ((y : ℤ) + 1) * V k0 ((y : ℤ) + 1) :=
          (hPk k k0).2 x y (fun r'' => ⟨hpat k r'', hpat k0 r''⟩) hk hk0 hbk hb0
        calc V k ((y : ℤ) + 1) = V k ((y : ℤ) + 1) * (V k0 ((y : ℤ) + 1) * V k0 ((y : ℤ) + 1)) := by
              rw [hb2, mul_one]
          _ = (u k ((x : ℤ) + 1) * u k0 ((x : ℤ) + 1)) * V k0 ((y : ℤ) + 1) := by rw [hprod']; ring
          _ = u k ((x : ℤ) + 1) * (u k0 ((x : ℤ) + 1) * V k0 ((y : ℤ) + 1)) := by ring
    · push_neg at hA
      refine ⟨true, fun k => ?_⟩
      have h0 := hA k
      have : V k ((y : ℤ) + 1) = 0 := by
        by_contra hc; exact ((hxy k).mpr hc) h0
      rw [this, h0, zero_mul]
  have hx0 : 2 * M - 1 < 2 * M := by omega
  obtain ⟨g, hgW, hg⟩ := realise_pattern u V hu hV hcount hval ⟨2 * M - 1, hx0⟩
    (fun k => srcRow_zero _ (hD _ (e.symm k).1.2).1 _ _
      (show ¬ (1 ≤ ((2 * M - 1 : ℕ) : ℤ) + 1 ∧ ((2 * M - 1 : ℕ) : ℤ) + 1 ≤ 2 * (M : ℤ) - 1) by omega))
  refine ⟨g, hgW, fun O hO LL g' hLL hg' hform => ?_⟩
  have hD0 := hD O hO
  have hLLe : LL = LLf O hO := carrier_unique hM _ LL hD0.1 hLL (fun α hα => ⟨_, hD0.2.2.2 α hα⟩)
    (fun w hw => (hform w hw).1)
  subst hLLe
  have hrows : ∀ r : Role, spAct g (srcRow M (LLf O hO) r) = spAct (gf O hO) (srcRow M (LLf O hO) r) := by
    intro r
    have := hg (e (⟨O, hO⟩, r))
    rw [(hidx _).1, (hidx _).2] at this
    exact this
  refine agree_src g (gf O hO) g' _ hrows (agree_of_lamv hM _ _ _ hLL (fun α hα => ?_))
  have hw := hD0.2.2.2 α hα
  exact (hform _ hw).2

theorem ident_of_pair_all
    (H : ∀ (M : ℕ), 2 ≤ M → ∀ p : SPerm (2 * M), ∏ i : Fin (2 * M), tsgn (p.2 i) = -1 →
      ∀ d : Vec → Vec → ℤ, IsDeg (M : ℤ) d → ∀ (t : ℕ) (cyc : Fin t → Finset (Fin (2 * M))) (L : Fin t → ℕ)
        (pos : Fin t → Bool), IsCycleEnum p cyc L pos → ∀ bs : Fin t → Fin (2 * M), (∀ C, bs C ∈ cyc C) →
          PairStatement M d p cyc L pos bs) : IdentStatement :=
  ident_of_rows_all (fun M hM p hp d hd t cyc L pos hE bs hb => rowReal_of_pair hM hd bs (H M hM p hp d hd t cyc L pos hE bs hb))

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

lemma tsgn_sq (b : Bool) : tsgn b * tsgn b = 1 := by cases b <;> norm_num [tsgn]

lemma alt_ne_iff (l r z : ℤ) : alt l r z ≠ 0 ↔ ind l r z ≠ 0 := by
  simp only [alt, ind]; split_ifs <;> norm_num

lemma pa_ind (a b z : ℤ) (h : rowPa a b z ≠ 0) : ind (2 * a - 1) (2 * b) z ≠ 0 := by
  simp only [rowPa, ind] at h ⊢
  split_ifs at h ⊢ <;> first | (norm_num at h; done) | (norm_num; done) | (exfalso; omega)

lemma src_close (M : ℕ) (LL : L57C1.Lab) (r r' : Role) :
    (∀ z : ℤ, srcRow M LL r z = 0 ∨ srcRow M LL r' z = 0) ∨
      ∃ r'' : Role, ∀ z : ℤ, (srcRow M LL r z ≠ 0 ∧ srcRow M LL r' z ≠ 0 ↔ srcRow M LL r'' z ≠ 0) := by
  by_cases hrr : r = r'
  · subst hrr; right; exact ⟨r, fun z => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩⟩
  have hIA : ∀ a b z : ℤ, ind (2 * a - 1) (2 * b) z ≠ 0 ∧ alt (2 * a - 1) (2 * b) z ≠ 0 ↔ ind (2 * a - 1) (2 * b) z ≠ 0 :=
    fun a b z => ⟨fun h => h.1, fun h => ⟨h, (alt_ne_iff _ _ _).mpr h⟩⟩
  have hAI : ∀ a b z : ℤ, alt (2 * a - 1) (2 * b) z ≠ 0 ∧ ind (2 * a - 1) (2 * b) z ≠ 0 ↔ ind (2 * a - 1) (2 * b) z ≠ 0 :=
    fun a b z => ⟨fun h => h.2, fun h => ⟨(alt_ne_iff _ _ _).mpr h, h⟩⟩
  have hIH : ∀ a b z : ℤ, ind (2 * a - 1) (2 * b) z ≠ 0 ∧ rowPa a b z ≠ 0 ↔ rowPa a b z ≠ 0 :=
    fun a b z => ⟨fun h => h.2, fun h => ⟨pa_ind a b z h, h⟩⟩
  have hHI : ∀ a b z : ℤ, rowPa a b z ≠ 0 ∧ ind (2 * a - 1) (2 * b) z ≠ 0 ↔ rowPa a b z ≠ 0 :=
    fun a b z => ⟨fun h => h.1, fun h => ⟨h, pa_ind a b z h⟩⟩
  have hAH : ∀ a b z : ℤ, alt (2 * a - 1) (2 * b) z ≠ 0 ∧ rowPa a b z ≠ 0 ↔ rowPa a b z ≠ 0 :=
    fun a b z => ⟨fun h => h.2, fun h => ⟨(alt_ne_iff _ _ _).mpr (pa_ind a b z h), h⟩⟩
  have hHA : ∀ a b z : ℤ, rowPa a b z ≠ 0 ∧ alt (2 * a - 1) (2 * b) z ≠ 0 ↔ rowPa a b z ≠ 0 :=
    fun a b z => ⟨fun h => h.1, fun h => ⟨h, (alt_ne_iff _ _ _).mpr (pa_ind a b z h)⟩⟩
  rcases LL with i | j | ⟨a, b⟩ <;> cases r <;> cases r' <;> (try exact absurd rfl hrr) <;>
    first
    | (left; intro z; simp [srcRow]; done)
    | exact Or.inr ⟨.I, fun z => hIA a b z⟩
    | exact Or.inr ⟨.I, fun z => hAI a b z⟩
    | exact Or.inr ⟨.H, fun z => hIH a b z⟩
    | exact Or.inr ⟨.H, fun z => hHI a b z⟩
    | exact Or.inr ⟨.H, fun z => hAH a b z⟩
    | exact Or.inr ⟨.H, fun z => hHA a b z⟩

lemma src_val_P (a b z z' : ℤ) (hI : ind (2 * a - 1) (2 * b) z ≠ 0 ↔ ind (2 * a - 1) (2 * b) z' ≠ 0)
    (hH : rowPa a b z ≠ 0 ↔ rowPa a b z' ≠ 0) :
    ind (2 * a - 1) (2 * b) z = ind (2 * a - 1) (2 * b) z' ∧ alt (2 * a - 1) (2 * b) z = alt (2 * a - 1) (2 * b) z' ∧
      rowPa a b z = rowPa a b z' := by
  simp only [ind, alt, rowPa] at hI hH ⊢
  split_ifs at hI hH ⊢ <;>
    first | (norm_num at hI; done) | (norm_num at hH; done) | (norm_num; done) | (exfalso; omega)

lemma ind_sq (l r z : ℤ) (h : ind l r z ≠ 0) : ind l r z * ind l r z = 1 := by
  simp only [ind] at h ⊢; split_ifs at h ⊢ <;> first | (norm_num at h; done) | norm_num

lemma alt_sq (l r z : ℤ) (h : alt l r z ≠ 0) : alt l r z * alt l r z = 1 := by
  simp only [alt] at h ⊢; split_ifs at h ⊢ <;> first | (norm_num at h; done) | norm_num

lemma src_prod (M : ℕ) (LL : L57C1.Lab) (r r' : Role) (z z' : ℤ)
    (hpat : ∀ r'' : Role, srcRow M LL r'' z ≠ 0 ↔ srcRow M LL r'' z' ≠ 0)
    (h1 : srcRow M LL r z ≠ 0) (h2 : srcRow M LL r' z ≠ 0) :
    srcRow M LL r z * srcRow M LL r' z = srcRow M LL r z' * srcRow M LL r' z' := by
  rcases LL with i | j | ⟨a, b⟩
  · have h1' : srcRow M (.N i) r z' ≠ 0 := (hpat r).mp h1
    have h2' : srcRow M (.N i) r' z' ≠ 0 := (hpat r').mp h2
    cases r <;> cases r' <;>
      first
      | (exfalso; simp [srcRow] at h1; done)
      | (exfalso; simp [srcRow] at h2; done)
      | (simp only [srcRow] at h1 h1' ⊢; rw [ind_sq _ _ _ h1, ind_sq _ _ _ h1'])
  · have h1' : srcRow M (.U j) r z' ≠ 0 := (hpat r).mp h1
    have h2' : srcRow M (.U j) r' z' ≠ 0 := (hpat r').mp h2
    cases r <;> cases r' <;>
      first
      | (exfalso; simp [srcRow] at h1; done)
      | (exfalso; simp [srcRow] at h2; done)
      | (simp only [srcRow] at h1 h1' ⊢; rw [alt_sq _ _ _ h1, alt_sq _ _ _ h1'])
  · obtain ⟨e1, e2, e3⟩ := src_val_P a b z z' (hpat .I) (hpat .H)
    have hv : ∀ r'' : Role, srcRow M (.P a b) r'' z = srcRow M (.P a b) r'' z' := by
      intro r''; cases r'' <;> simp only [srcRow] <;> assumption
    rw [hv r, hv r']

/-- One carrier under one realiser: closure and product. -/
theorem sameV (M : ℕ) (LL : L57C1.Lab) (g : SPerm (2 * M)) (r r' : Role) :
    ((Disjoint (supp (2 * M) (srcRow M LL r)) (supp (2 * M) (srcRow M LL r')) ∧
        Disjoint (supp (2 * M) (spAct g (srcRow M LL r))) (supp (2 * M) (spAct g (srcRow M LL r')))) ∨
      ∃ r'' : Role, supp (2 * M) (srcRow M LL r) ∩ supp (2 * M) (srcRow M LL r') = supp (2 * M) (srcRow M LL r'') ∧
        supp (2 * M) (spAct g (srcRow M LL r)) ∩ supp (2 * M) (spAct g (srcRow M LL r')) =
          supp (2 * M) (spAct g (srcRow M LL r''))) ∧
    ∀ x y : Fin (2 * M), (∀ r'' : Role, srcRow M LL r'' ((x : ℤ) + 1) ≠ 0 ↔ spAct g (srcRow M LL r'') ((y : ℤ) + 1) ≠ 0) →
      srcRow M LL r ((x : ℤ) + 1) ≠ 0 → srcRow M LL r' ((x : ℤ) + 1) ≠ 0 →
      srcRow M LL r ((x : ℤ) + 1) * srcRow M LL r' ((x : ℤ) + 1) =
        spAct g (srcRow M LL r) ((y : ℤ) + 1) * spAct g (srcRow M LL r') ((y : ℤ) + 1) := by
  refine ⟨?_, ?_⟩
  · rcases src_close M LL r r' with h | ⟨r'', h⟩
    · left
      have hd : Disjoint (supp (2 * M) (srcRow M LL r)) (supp (2 * M) (srcRow M LL r')) := by
        rw [disjoint_left]
        intro z hz hz'
        rw [mem_supp] at hz hz'
        rcases h ((z : ℤ) + 1) with h0 | h0
        · exact hz h0
        · exact hz' h0
      refine ⟨hd, ?_⟩
      rw [supp_spAct, supp_spAct, disjoint_map]; exact hd
    · right
      have he : supp (2 * M) (srcRow M LL r) ∩ supp (2 * M) (srcRow M LL r') = supp (2 * M) (srcRow M LL r'') := by
        ext z; rw [mem_inter, mem_supp, mem_supp, mem_supp]; exact h _
      refine ⟨r'', he, ?_⟩
      rw [supp_spAct, supp_spAct, supp_spAct, ← map_inter, he]
  · intro x y hpat h1 h2
    have hy : g.1 (g.1.symm y) = y := g.1.apply_symm_apply y
    have hV : ∀ r'' : Role, spAct g (srcRow M LL r'') ((y : ℤ) + 1) =
        srcRow M LL r'' (((g.1.symm y : Fin (2 * M)) : ℤ) + 1) * tsgn (g.2 (g.1.symm y)) := by
      intro r''
      have := spAct_at g (srcRow M LL r'') (g.1.symm y)
      rw [hy] at this
      exact this
    have hpat' : ∀ r'' : Role, srcRow M LL r'' ((x : ℤ) + 1) ≠ 0 ↔
        srcRow M LL r'' (((g.1.symm y : Fin (2 * M)) : ℤ) + 1) ≠ 0 := by
      intro r''
      rw [hpat r'', hV r'']
      constructor
      · intro h h0; exact h (by rw [h0, zero_mul])
      · intro h; exact mul_ne_zero h (tsgn_ne _)
    rw [hV r, hV r', src_prod M LL r r' _ _ hpat' h1 h2]
    have := tsgn_sq (g.2 (g.1.symm y))
    linear_combination (-(srcRow M LL r (((g.1.symm y : Fin (2 * M)) : ℤ) + 1) *
      srcRow M LL r' (((g.1.symm y : Fin (2 * M)) : ℤ) + 1))) * this

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- The two vertices are disjoint: on each side, at every axis one of any two role rows vanishes. -/
def DisRel (M : ℕ) (LL LL' : L57C1.Lab) (g g' : SPerm (2 * M)) : Prop :=
  ∀ r r' : Role, ∀ z : ℤ, (srcRow M LL r z = 0 ∨ srcRow M LL' r' z = 0) ∧
    (spAct g (srcRow M LL r) z = 0 ∨ spAct g' (srcRow M LL' r') z = 0)

/-- The first vertex lies inside the second: every present role row of the second agrees with the same role row of the first
wherever some role row of the first is nonzero, on both sides. -/
def SubRel (M : ℕ) (LL LL' : L57C1.Lab) (g g' : SPerm (2 * M)) : Prop :=
  ∀ r' : Role, srcRow M LL' r' = 0 ∨
    ((∀ z : ℤ, (∃ r, srcRow M LL r z ≠ 0) → srcRow M LL' r' z = srcRow M LL r' z) ∧
     (∀ y : ℤ, (∃ r, spAct g (srcRow M LL r) y ≠ 0) → spAct g' (srcRow M LL' r') y = spAct g (srcRow M LL r') y))

/-- The body of PairStatement for two data and two roles. -/
def PairBody (M : ℕ) (LL LL' : L57C1.Lab) (g g' : SPerm (2 * M)) (r r' : Role) : Prop :=
  ((Disjoint (supp (2 * M) (srcRow M LL r)) (supp (2 * M) (srcRow M LL' r')) ∧
      Disjoint (supp (2 * M) (spAct g (srcRow M LL r))) (supp (2 * M) (spAct g' (srcRow M LL' r')))) ∨
    (∃ r'' : Role,
      supp (2 * M) (srcRow M LL r) ∩ supp (2 * M) (srcRow M LL' r') = supp (2 * M) (srcRow M LL r'') ∧
      supp (2 * M) (spAct g (srcRow M LL r)) ∩ supp (2 * M) (spAct g' (srcRow M LL' r')) =
        supp (2 * M) (spAct g (srcRow M LL r''))) ∨
    (∃ r'' : Role,
      supp (2 * M) (srcRow M LL r) ∩ supp (2 * M) (srcRow M LL' r') = supp (2 * M) (srcRow M LL' r'') ∧
      supp (2 * M) (spAct g (srcRow M LL r)) ∩ supp (2 * M) (spAct g' (srcRow M LL' r')) =
        supp (2 * M) (spAct g' (srcRow M LL' r'')))) ∧
  ∀ x y : Fin (2 * M),
    (∀ r'' : Role, (srcRow M LL r'' ((x : ℤ) + 1) ≠ 0 ↔ spAct g (srcRow M LL r'') ((y : ℤ) + 1) ≠ 0) ∧
      (srcRow M LL' r'' ((x : ℤ) + 1) ≠ 0 ↔ spAct g' (srcRow M LL' r'') ((y : ℤ) + 1) ≠ 0)) →
    srcRow M LL r ((x : ℤ) + 1) ≠ 0 → srcRow M LL' r' ((x : ℤ) + 1) ≠ 0 →
    spAct g (srcRow M LL r) ((y : ℤ) + 1) ≠ 0 → spAct g' (srcRow M LL' r') ((y : ℤ) + 1) ≠ 0 →
    srcRow M LL r ((x : ℤ) + 1) * srcRow M LL' r' ((x : ℤ) + 1) =
      spAct g (srcRow M LL r) ((y : ℤ) + 1) * spAct g' (srcRow M LL' r') ((y : ℤ) + 1)

lemma supp_zero (n : ℕ) : supp n (0 : QVec) = ∅ := by
  ext x; simp [supp]

lemma spAct_zero {n : ℕ} (g : SPerm n) : spAct g (0 : QVec) = 0 := by
  have := spAct_smul g 0 (0 : QVec)
  rw [zero_smul, zero_smul] at this
  exact this

lemma body_swap {M : ℕ} {LL LL' : L57C1.Lab} {g g' : SPerm (2 * M)} {r r' : Role}
    (h : PairBody M LL' LL g' g r' r) : PairBody M LL LL' g g' r r' := by
  obtain ⟨hc, hp⟩ := h
  refine ⟨?_, ?_⟩
  · rcases hc with ⟨d1, d2⟩ | ⟨r'', e1, e2⟩ | ⟨r'', e1, e2⟩
    · exact Or.inl ⟨d1.symm, d2.symm⟩
    · right; right; exact ⟨r'', by rw [inter_comm]; exact e1, by rw [inter_comm]; exact e2⟩
    · right; left; exact ⟨r'', by rw [inter_comm]; exact e1, by rw [inter_comm]; exact e2⟩
  · intro x y hpat h1 h2 h3 h4
    rw [mul_comm, mul_comm (spAct g _ _)]
    exact hp x y (fun r'' => ⟨(hpat r'').2, (hpat r'').1⟩) h2 h1 h4 h3

lemma body_of_dis {M : ℕ} {LL LL' : L57C1.Lab} {g g' : SPerm (2 * M)} (h : DisRel M LL LL' g g') (r r' : Role) :
    PairBody M LL LL' g g' r r' := by
  refine ⟨Or.inl ⟨?_, ?_⟩, ?_⟩
  · rw [disjoint_left]; intro z hz hz'; rw [mem_supp] at hz hz'
    rcases (h r r' ((z : ℤ) + 1)).1 with h0 | h0
    · exact hz h0
    · exact hz' h0
  · rw [disjoint_left]; intro z hz hz'; rw [mem_supp] at hz hz'
    rcases (h r r' ((z : ℤ) + 1)).2 with h0 | h0
    · exact hz h0
    · exact hz' h0
  · intro x y _ h1 h2 _ _
    rcases (h r r' ((x : ℤ) + 1)).1 with h0 | h0
    · exact absurd h0 h1
    · exact absurd h0 h2

lemma body_of_sub {M : ℕ} {LL LL' : L57C1.Lab} {g g' : SPerm (2 * M)} (h : SubRel M LL LL' g g') (r r' : Role) :
    PairBody M LL LL' g g' r r' := by
  rcases h r' with h0 | ⟨hs, ht⟩
  · refine ⟨Or.inl ⟨?_, ?_⟩, ?_⟩
    · rw [h0, supp_zero]; exact disjoint_empty_right _
    · rw [h0, spAct_zero, supp_zero]; exact disjoint_empty_right _
    · intro x y _ _ h2 _ _
      rw [h0] at h2; exact absurd rfl h2
  · have es : supp (2 * M) (srcRow M LL r) ∩ supp (2 * M) (srcRow M LL' r') =
        supp (2 * M) (srcRow M LL r) ∩ supp (2 * M) (srcRow M LL r') := by
      ext z; simp only [mem_inter, mem_supp]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hs _ ⟨r, h1⟩]; exact h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hs _ ⟨r, h1⟩]; exact h2⟩
    have et : supp (2 * M) (spAct g (srcRow M LL r)) ∩ supp (2 * M) (spAct g' (srcRow M LL' r')) =
        supp (2 * M) (spAct g (srcRow M LL r)) ∩ supp (2 * M) (spAct g (srcRow M LL r')) := by
      ext z; simp only [mem_inter, mem_supp]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← ht _ ⟨r, h1⟩]; exact h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [ht _ ⟨r, h1⟩]; exact h2⟩
    obtain ⟨hc, hp⟩ := sameV M LL g r r'
    refine ⟨?_, ?_⟩
    · rcases hc with ⟨d1, d2⟩ | ⟨r'', e1, e2⟩
      · left
        refine ⟨?_, ?_⟩
        · rw [disjoint_iff_inter_eq_empty, es, ← disjoint_iff_inter_eq_empty]; exact d1
        · rw [disjoint_iff_inter_eq_empty, et, ← disjoint_iff_inter_eq_empty]; exact d2
      · right; left; exact ⟨r'', by rw [es]; exact e1, by rw [et]; exact e2⟩
    · intro x y hpat h1 h2 h3 h4
      have e1 := hs _ ⟨r, h1⟩
      have e2 := ht _ ⟨r, h3⟩
      rw [e1] at h2 ⊢
      rw [e2] at h4 ⊢
      exact hp x y (fun r'' => (hpat r'').1) h1 h2

lemma rowPa_half (a b : ℤ) : rowPa a b = (1 / 2 : ℚ) • (ind (2 * a - 1) (2 * b) + alt (2 * a - 1) (2 * b)) := by
  rw [← src_PX, ← src_PY]; funext t
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- Two data of one vertex give the same target role rows. -/
lemma datum_rows {M : ℕ} (hM : 2 ≤ M) {O : Finset (Vec × QVec)} {LL : L57C1.Lab} {g g' : SPerm (2 * M)}
    (hD : IsDatum M O LL g) (hD' : IsDatum M O LL g') (r : Role) :
    spAct g' (srcRow M LL r) = spAct g (srcRow M LL r) := by
  have hag := agree_of_lamv hM g g' LL hD.1 (fun α hα => (hD'.2.2.1 _ (hD.2.2.2 α hα)).2)
  rcases LL with i | j | ⟨a, b⟩ <;> cases r <;> simp only [srcRow, AgreeRows] at hag ⊢ <;>
    first
    | exact hag.symm
    | exact hag.1.symm
    | exact hag.2.symm
    | rw [spAct_zero, spAct_zero]
    | rw [rowPa_half, spAct_smul, spAct_smul, spAct_add, spAct_add, hag.1, hag.2]

/-- What is left of PairStatement after this layer: two distinct vertices with compatible labels are disjoint or one lies
inside the other (on both sides at once). -/
def RelStatement (M : ℕ) (d : Vec → Vec → ℤ) (p : SPerm (2 * M)) {t : ℕ} (cyc : Fin t → Finset (Fin (2 * M)))
    (L : Fin t → ℕ) (pos : Fin t → Bool) (bs : Fin t → Fin (2 * M)) : Prop :=
  ∀ O ∈ Kverts M d p, ∀ O' ∈ Kverts M d p, O ≠ O' →
    (∀ x x' : L57J.Lab t (2 * M), L57J.IsLabel (2 * M) L pos x → L57J.IsLabel (2 * M) L pos x' →
      HasLabel M cyc bs O x → HasLabel M cyc bs O' x' → L57J.LabCompat (2 * M) L x x') →
    ∀ (LL LL' : L57C1.Lab) (g g' : SPerm (2 * M)), IsDatum M O LL g → IsDatum M O' LL' g' →
      DisRel M LL LL' g g' ∨ SubRel M LL LL' g g' ∨ SubRel M LL' LL g' g

/-- PairStatement from RelStatement. -/
theorem pair_of_rel {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} {bs : Fin t → Fin (2 * M)}
    (H : RelStatement M d p cyc L pos bs) : PairStatement M d p cyc L pos bs := by
  intro O hO O' hO' hcomp LL LL' g g' hD hD' r r'
  show PairBody M LL LL' g g' r r'
  by_cases hOO : O = O'
  · subst hOO
    have hLL : LL' = LL := carrier_unique hM LL LL' hD.1 hD'.1 (fun α hα => ⟨_, hD.2.2.2 α hα⟩)
      (fun w hw => (hD'.2.2.1 w hw).1)
    subst hLL
    have hrow := datum_rows hM hD hD'
    obtain ⟨hc, hp⟩ := sameV M LL' g r r'
    refine ⟨?_, ?_⟩
    · simp only [hrow]
      rcases hc with h | ⟨r'', e1, e2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨r'', e1, e2⟩)
    · intro x y hpat h1 h2 h3 h4
      rw [hrow] at h4 ⊢
      exact hp x y (fun r'' => (hpat r'').1) h1 h2
  · rcases H O hO O' hO' hOO (hcomp hOO) LL LL' g g' hD hD' with h | h | h
    · exact body_of_dis h r r'
    · exact body_of_sub h r r'
    · exact body_swap (body_of_sub h r' r)

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- Left end of the source interval of a carrier. -/
def lo : L57C1.Lab → ℤ
  | .N _ => 1
  | .U j => 2 * j - 1
  | .P a _ => 2 * a - 1

/-- Right end of the source interval of a carrier. -/
def hi (M : ℕ) : L57C1.Lab → ℤ
  | .N i => 2 * i - 1
  | .U _ => 2 * (M : ℤ) - 1
  | .P _ b => 2 * b

/-- The roles present on a carrier. -/
def pres : L57C1.Lab → Role → Prop
  | .N _, .I => True
  | .U _, .A => True
  | .P _ _, _ => True
  | _, _ => False

/-- The kinds that may lie inside one another (a pure carrier only inside one of its own role; a mixed one anywhere). -/
def kindOK : L57C1.Lab → L57C1.Lab → Prop
  | .N _, .N _ => True
  | .U _, .U _ => True
  | .P _ _, _ => True
  | _, _ => False

/-- The row-equation multiplier of a role. -/
def roleEps : Role → ℚ
  | .I => 1
  | _ => -1

/-- The support of a label. -/
def labS {t n : ℕ} : L57J.Lab t n → Finset (Fin t)
  | Sum.inl (S, _) => S
  | Sum.inr (Sum.inl (S, _)) => S
  | Sum.inr (Sum.inr (S, _, _, _, _)) => S

/-- The signs of a label in a role. -/
def labSg {t n : ℕ} : L57J.Lab t n → Role → Fin t → Option Bool
  | Sum.inl (_, f), .I => f
  | Sum.inr (Sum.inl (_, g)), .A => g
  | Sum.inr (Sum.inr (_, f, _, _, _)), .I => f
  | Sum.inr (Sum.inr (_, _, g, _, _)), .A => g
  | _, _ => fun _ => none

lemma srcRow_np {M : ℕ} {LL : L57C1.Lab} {r : Role} (h : ¬ pres LL r) : srcRow M LL r = 0 := by
  rcases LL with i | j | ⟨a, b⟩ <;> cases r <;> simp only [pres, not_true_eq_false] at h <;> rfl

lemma pres_of_kind {LL LL' : L57C1.Lab} (hk : kindOK LL LL') {r : Role} (h : pres LL' r) : pres LL r := by
  rcases LL with i | j | ⟨a, b⟩ <;> rcases LL' with i' | j' | ⟨a', b'⟩ <;> cases r <;>
    simp only [kindOK, pres] at hk h ⊢

lemma src_int (M : ℕ) (LL : L57C1.Lab) (hLL : LabValid (M : ℤ) LL) (r : Role) (z : ℤ) (h : srcRow M LL r z ≠ 0) :
    lo LL ≤ z ∧ z ≤ hi M LL := by
  rcases LL with i | j | ⟨a, b⟩ <;> cases r <;> simp only [srcRow, lo, hi, ind, alt, rowPa, Pi.zero_apply, LabValid] at h hLL ⊢ <;>
    first
    | exact absurd rfl h
    | (split_ifs at h <;> first | omega | exact absurd rfl h)

lemma src_sub (M : ℕ) (LL LL' : L57C1.Lab) (hk : kindOK LL LL') (h1 : lo LL' ≤ lo LL) (h2 : hi M LL ≤ hi M LL')
    (r' : Role) (hp : pres LL' r') (z : ℤ) (hz1 : lo LL ≤ z) (hz2 : z ≤ hi M LL) :
    srcRow M LL' r' z = srcRow M LL r' z := by
  rcases LL with i | j | ⟨a, b⟩ <;> rcases LL' with i' | j' | ⟨a', b'⟩ <;> cases r' <;>
    simp only [kindOK, pres] at hk hp <;> simp only [lo, hi] at h1 h2 hz1 hz2 <;>
    simp only [srcRow, ind, alt, rowPa] <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- The primary role of a carrier: present, and nonzero wherever some role row is. -/
def prim : L57C1.Lab → Role
  | .U _ => .A
  | _ => .I

lemma prim_of (M : ℕ) (LL : L57C1.Lab) (r : Role) (z : ℤ) (h : srcRow M LL r z ≠ 0) : srcRow M LL (prim LL) z ≠ 0 := by
  rcases LL with i | j | ⟨a, b⟩ <;> cases r <;> simp only [srcRow, prim, Pi.zero_apply] at h ⊢ <;>
    first
    | exact h
    | exact absurd rfl h
    | exact (alt_ne_iff _ _ _).mp h
    | exact pa_ind _ _ _ h

lemma pres_prim (LL : L57C1.Lab) : pres LL (prim LL) := by
  rcases LL with i | j | ⟨a, b⟩ <;> simp [pres, prim]

lemma prim_ne_H (LL : L57C1.Lab) : prim LL ≠ .H := by
  rcases LL with i | j | ⟨a, b⟩ <;> simp [prim]

/-- A present role other than `H` is nonzero exactly where the primary role is. -/
lemma pres_iff (M : ℕ) (LL : L57C1.Lab) (r : Role) (hp : pres LL r) (hr : r ≠ .H) (z : ℤ) :
    srcRow M LL r z ≠ 0 ↔ srcRow M LL (prim LL) z ≠ 0 := by
  rcases LL with i | j | ⟨a, b⟩ <;> cases r <;> simp only [pres, prim, ne_eq, eq_self_iff_true, not_true_eq_false] at hp hr ⊢ <;>
    first
    | exact Iff.rfl
    | exact alt_ne_iff _ _ _

lemma tr_ne {n : ℕ} (g : SPerm n) (u v : QVec) (huv : ∀ z : ℤ, u z ≠ 0 → v z ≠ 0) (y : Fin n)
    (h : spAct g u ((y : ℤ) + 1) ≠ 0) : spAct g v ((y : ℤ) + 1) ≠ 0 := by
  rw [spAct_ne] at h ⊢; exact huv _ h

/-- Row restriction on the target side: two rows with the same row equation that agree at the base axis of every cycle of
the first agree wherever the first is nonzero. -/
lemma row_restrict {n t : ℕ} {p : SPerm n} {cyc : Fin t → Finset (Fin n)} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hE : IsCycleEnum p cyc L pos) (bs : Fin t → Fin n) (hb : ∀ C, bs C ∈ cyc C) (ε : ℚ) (Z Z' : QVec)
    (h1 : ∀ i : Fin n, Z ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * Z ((i : ℤ) + 1))
    (h2 : ∀ i : Fin n, Z' ((p.1 i : ℤ) + 1) = ε * tsgn (p.2 i) * Z' ((i : ℤ) + 1))
    (hbase : ∀ C ∈ cycSupp cyc Z, Z' ((bs C : ℤ) + 1) = Z ((bs C : ℤ) + 1))
    (y : Fin n) (hy : Z ((y : ℤ) + 1) ≠ 0) : Z' ((y : ℤ) + 1) = Z ((y : ℤ) + 1) := by
  obtain ⟨C, hC⟩ := hE.2.1 y
  have hCZ : C ∈ cycSupp cyc Z := by
    simp only [cycSupp, mem_filter, mem_univ, true_and]; exact ⟨y, hC, hy⟩
  rw [(hE.2.2.1 C).2 (bs C) (hb C)] at hC
  simp only [mem_filter, mem_univ, true_and] at hC
  obtain ⟨k, hk⟩ := hC
  rw [← hk]
  exact prop_unique p ε Z' Z h2 h1 (bs C) (hbase C hCZ) k

/-- The cycle of a nonzero axis of a row lies in its supported cycles. -/
lemma mem_cycSupp_of {n t : ℕ} {cyc : Fin t → Finset (Fin n)} (Z : QVec) (C : Fin t) (y : Fin n) (hC : y ∈ cyc C)
    (hy : Z ((y : ℤ) + 1) ≠ 0) : C ∈ cycSupp cyc Z := by
  simp only [cycSupp, mem_filter, mem_univ, true_and]; exact ⟨y, hC, hy⟩

/-- The target role rows of a labelled vertex, read from its label. -/
lemma tdata {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    {O : Finset (Vec × QVec)} (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ}
    {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos) (bs : Fin t → Fin (2 * M)) {LL : L57C1.Lab}
    {g : SPerm (2 * M)} (hD : IsDatum M O LL g) {x : L57J.Lab t (2 * M)} (hx : L57J.IsLabel (2 * M) L pos x)
    (h : HasLabel M cyc bs O x) :
    LL = labCar M L x ∧
    ∀ r : Role, pres LL r → r ≠ .H →
      cycSupp cyc (spAct g (srcRow M LL r)) = labS x ∧
      (∀ C ∈ labS x, spAct g (srcRow M LL r) ((bs C : ℤ) + 1) = sgnQ (labSg x r C)) ∧
      ∀ i : Fin (2 * M), spAct g (srcRow M LL r) ((p.1 i : ℤ) + 1) =
        roleEps r * tsgn (p.2 i) * spAct g (srcRow M LL r) ((i : ℤ) + 1) := by
  have hM' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hg : ∀ w ∈ O, ∀ l : QVec, IsLam (M : ℤ) w.1 l → w.2 = spAct g l := by
    intro w hw l hl
    rw [(hD.2.2.1 w hw).2, lamv_eq hM' hl]
  have hroots : ∀ w ∈ O, w.1 ∈ carrier (M : ℤ) LL := fun w hw => (hD.2.2.1 w hw).1
  refine ⟨car_of_label hM hO hE bs g hg LL hD.1 hroots x hx h, ?_⟩
  rcases x with ⟨S, f⟩ | ⟨S, f⟩ | ⟨S, f, f2, a, b⟩
  · obtain ⟨k, -, -, hLk, hS, hbv, hrow⟩ := leftdata hM hO bs g hg LL hD.1 hroots S f h
    subst hLk
    intro r hp hr
    cases r <;> simp only [pres] at hp
    exact ⟨hS, hbv, hrow⟩
  · obtain ⟨k, -, -, hLk, hS, hbv, hrow⟩ := rightdata hM hO bs g hg LL hD.1 hroots S f h
    subst hLk
    intro r hp hr
    cases r <;> simp only [pres] at hp
    exact ⟨hS, hbv, hrow⟩
  · obtain ⟨-, -, -, hLP, hSX, hSY, hbv, hrX, hrY⟩ := mixeddata hM hO hE bs g hg LL hD.1 hroots S f f2 a b hx h
    subst hLP
    intro r hp hr
    cases r
    · exact ⟨hSX, fun C hC => (hbv C hC).1, hrX⟩
    · exact ⟨hSY, fun C hC => (hbv C hC).2, hrY⟩
    · exact absurd rfl hr

/-- A nonzero target role row puts the cycle in the label support. -/
lemma cyc_in_labS {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    {O : Finset (Vec × QVec)} (hO : IsKVertex M d p O) {t : ℕ} {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ}
    {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos) (bs : Fin t → Fin (2 * M)) {LL : L57C1.Lab}
    {g : SPerm (2 * M)} (hD : IsDatum M O LL g) {x : L57J.Lab t (2 * M)} (hx : L57J.IsLabel (2 * M) L pos x)
    (h : HasLabel M cyc bs O x) (r : Role) (y : Fin (2 * M)) (hy : spAct g (srcRow M LL r) ((y : ℤ) + 1) ≠ 0)
    (C : Fin t) (hC : y ∈ cyc C) : C ∈ labS x := by
  have hP := tr_ne g _ _ (prim_of M LL r) y hy
  rw [← ((tdata hM hd hO hE bs hD hx h).2 (prim LL) (pres_prim LL) (prim_ne_H LL)).1]
  exact mem_cycSupp_of _ C y hC hP

/-- DisRel from disjoint label supports and disjoint source intervals. -/
theorem dis_of {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    {O O' : Finset (Vec × QVec)} (hO : IsKVertex M d p O) (hO' : IsKVertex M d p O') {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (bs : Fin t → Fin (2 * M)) {LL LL' : L57C1.Lab} {g g' : SPerm (2 * M)} (hD : IsDatum M O LL g)
    (hD' : IsDatum M O' LL' g') {x x' : L57J.Lab t (2 * M)} (hx : L57J.IsLabel (2 * M) L pos x)
    (hx' : L57J.IsLabel (2 * M) L pos x') (h : HasLabel M cyc bs O x) (h' : HasLabel M cyc bs O' x')
    (hS : Disjoint (labS x) (labS x')) (hI : hi M LL < lo LL' ∨ hi M LL' < lo LL) : DisRel M LL LL' g g' := by
  intro r r' z
  refine ⟨?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have e1 := src_int M LL hD.1 r z hc.1
    have e2 := src_int M LL' hD'.1 r' z hc.2
    omega
  · by_contra hc
    push_neg at hc
    have hz : 1 ≤ z ∧ z ≤ ((2 * M : ℕ) : ℤ) := by
      by_contra hz; exact hc.1 (spAct_out g _ z hz)
    obtain ⟨y, rfl⟩ : ∃ y : Fin (2 * M), z = (y : ℤ) + 1 :=
      ⟨⟨(z - 1).toNat, by push_cast at hz; omega⟩, by show z = (((z - 1).toNat : ℕ) : ℤ) + 1; omega⟩
    obtain ⟨C, hC⟩ := hE.2.1 y
    have c1 := cyc_in_labS hM hd hO hE bs hD hx h r y hc.1 C hC
    have c2 := cyc_in_labS hM hd hO' hE bs hD' hx' h' r' y hc.2 C hC
    exact disjoint_left.mp hS c1 c2

/-- SubRel from an included label support with restricting signs, an included source interval and a compatible kind. -/
theorem sub_of {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)}
    {O O' : Finset (Vec × QVec)} (hO : IsKVertex M d p O) (hO' : IsKVertex M d p O') {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C) {LL LL' : L57C1.Lab} {g g' : SPerm (2 * M)}
    (hD : IsDatum M O LL g) (hD' : IsDatum M O' LL' g') {x x' : L57J.Lab t (2 * M)} (hx : L57J.IsLabel (2 * M) L pos x)
    (hx' : L57J.IsLabel (2 * M) L pos x') (h : HasLabel M cyc bs O x) (h' : HasLabel M cyc bs O' x')
    (hk : kindOK LL LL') (hlo : lo LL' ≤ lo LL) (hhi : hi M LL ≤ hi M LL') (hS : labS x ⊆ labS x')
    (hsg : ∀ r : Role, r ≠ .H → pres LL' r → ∀ C ∈ labS x, labSg x' r C = labSg x r C) :
    SubRel M LL LL' g g' := by
  have T := (tdata hM hd hO hE bs hD hx h).2
  have T' := (tdata hM hd hO' hE bs hD' hx' h').2
  -- target agreement for the roles I and A
  have hIA : ∀ r' : Role, r' ≠ .H → pres LL' r' → ∀ y : Fin (2 * M),
      (∃ r, spAct g (srcRow M LL r) ((y : ℤ) + 1) ≠ 0) →
      spAct g' (srcRow M LL' r') ((y : ℤ) + 1) = spAct g (srcRow M LL r') ((y : ℤ) + 1) := by
    intro r' hr' hp' y ⟨r, hr⟩
    have hp := pres_of_kind hk hp'
    obtain ⟨C, hC⟩ := hE.2.1 y
    have hCx := cyc_in_labS hM hd hO hE bs hD hx h r y hr C hC
    obtain ⟨hS1, hB1, hR1⟩ := T r' hp hr'
    obtain ⟨hS2, hB2, hR2⟩ := T' r' hp' hr'
    have hy : spAct g (srcRow M LL r') ((y : ℤ) + 1) ≠ 0 := by
      have := cyc_sub_supp hE (roleEps r') (by cases r' <;> simp [roleEps]) _ hR1 C (by rw [hS1]; exact hCx) hC
      rw [mem_supp] at this; exact this
    refine row_restrict hE bs hb (roleEps r') _ _ hR1 hR2 (fun C' hC' => ?_) y hy
    rw [hS1] at hC'
    rw [hB2 C' (hS hC'), hB1 C' hC', hsg r' hr' hp' C' hC']
  intro r'
  by_cases hp' : pres LL' r'
  · right
    refine ⟨fun z ⟨r, hr⟩ => src_sub M LL LL' hk hlo hhi r' hp' z (src_int M LL hD.1 r z hr).1
      (src_int M LL hD.1 r z hr).2, ?_⟩
    intro z ⟨r, hr⟩
    have hz : 1 ≤ z ∧ z ≤ ((2 * M : ℕ) : ℤ) := by
      by_contra hz; exact hr (spAct_out g _ z hz)
    obtain ⟨y, rfl⟩ : ∃ y : Fin (2 * M), z = (y : ℤ) + 1 :=
      ⟨⟨(z - 1).toNat, by push_cast at hz; omega⟩, by show z = (((z - 1).toNat : ℕ) : ℤ) + 1; omega⟩
    by_cases hrH : r' = .H
    · subst hrH
      have hpP : pres LL .H := pres_of_kind hk hp'
      have eI := hIA .I (by simp) (by rcases LL' with i | j | ⟨a, b⟩ <;> simp [pres] at hp' ⊢) y ⟨r, hr⟩
      have eA := hIA .A (by simp) (by rcases LL' with i | j | ⟨a, b⟩ <;> simp [pres] at hp' ⊢) y ⟨r, hr⟩
      rcases LL' with i' | j' | ⟨a', b'⟩ <;> simp only [pres] at hp'
      rcases LL with i | j | ⟨a, b⟩ <;> simp only [pres] at hpP
      simp only [srcRow] at eI eA ⊢
      rw [rowPa_half, rowPa_half, spAct_smul, spAct_smul, spAct_add, spAct_add]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [eI, eA]
    · exact hIA r' hrH hp' y ⟨r, hr⟩
  · left; exact srcRow_np hp'

end L57ID2

end

open Classical

noncomputable section

namespace L57ID2

open L57C1 L57K L57ID Finset

/-- RelStatement holds for every instance. -/
theorem rel_holds {M : ℕ} (hM : 2 ≤ M) {d : Vec → Vec → ℤ} (hd : IsDeg (M : ℤ) d) {p : SPerm (2 * M)} {t : ℕ}
    {cyc : Fin t → Finset (Fin (2 * M))} {L : Fin t → ℕ} {pos : Fin t → Bool} (hE : IsCycleEnum p cyc L pos)
    (bs : Fin t → Fin (2 * M)) (hb : ∀ C, bs C ∈ cyc C) : RelStatement M d p cyc L pos bs := by
  intro O hO O' hO' _ hcomp LL LL' g g' hD hD'
  have hOv := (mem_Kverts hM d p O).mp hO
  have hOv' := (mem_Kverts hM d p O').mp hO'
  obtain ⟨x, hx, hOx⟩ := vertex_label hM hd hE bs hb O hO
  obtain ⟨x', hx', hOx'⟩ := vertex_label hM hd hE bs hb O' hO'
  have hc := hcomp x x' hx hx' hOx hOx'
  have hL := (tdata hM hd hOv hE bs hD hx hOx).1
  have hL' := (tdata hM hd hOv' hE bs hD' hx' hOx').1
  have DIS := dis_of hM hd hOv hOv' hE bs hD hD' hx hx' hOx hOx'
  have SUB := sub_of hM hd hOv hOv' hE bs hb hD hD' hx hx' hOx hOx'
  have SUP := sub_of hM hd hOv' hOv hE bs hb hD' hD hx' hx hOx' hOx
  have wmono : ∀ S S' : Finset (Fin t), S ⊆ S' → AI.wt L S ≤ AI.wt L S' := fun S S' h => sum_le_sum_of_subset h
  subst hL hL'
  rcases x with ⟨S, f⟩ | ⟨S, f⟩ | ⟨S, f, f2, a, b⟩ <;> rcases x' with ⟨S', f'⟩ | ⟨S', f'⟩ | ⟨S', f', f2', c, e⟩ <;>
    simp only [L57J.LabCompat] at hc <;>
    simp only [L57J.IsLabel, L57J.IsLeftLabel, L57J.IsRightLabel, L57J.IsMixedLabel] at hx hx'
  · -- left, left
    obtain ⟨-, hw1, -, ho1, -⟩ := hx
    obtain ⟨-, hw2, -, ho2, -⟩ := hx'
    rcases hc with ⟨hss, hsg⟩ | ⟨hss, hsg⟩
    · have := wmono S S' hss.1
      refine Or.inr (Or.inl (SUB trivial (by simp [labCar, lo]) ?_ hss.1 ?_))
      · simp only [labCar, hi, L57J.leftIdx]; omega
      · intro r hr hp C hC; cases r <;> simp only [labCar, pres] at hp; exact hsg C hC
    · have := wmono S' S hss.1
      refine Or.inr (Or.inr (SUP trivial (by simp [labCar, lo]) ?_ hss.1 ?_))
      · simp only [labCar, hi, L57J.leftIdx]; omega
      · intro r hr hp C hC; cases r <;> simp only [labCar, pres] at hp; exact hsg C hC
  · -- left, right
    obtain ⟨-, hw1, -, ho1, -⟩ := hx
    obtain ⟨-, hw2, -, ho2, -⟩ := hx'
    refine Or.inl (DIS hc.1 (Or.inl ?_))
    have := hc.2
    simp only [labCar, hi, lo, L57J.leftIdx, L57J.rightIdx]; omega
  · -- left, mixed
    obtain ⟨-, hw1, -, ho1, -⟩ := hx
    obtain ⟨-, -, -, -, hc1, hce, heM, -⟩ := hx'
    rcases hc with ⟨hdis, hlt⟩ | ⟨hsub, hsg, hlt⟩
    · refine Or.inl (DIS hdis (Or.inl ?_))
      simp only [labCar, hi, lo, L57J.leftIdx] at hlt ⊢; omega
    · refine Or.inr (Or.inr (SUP trivial ?_ ?_ hsub ?_))
      · simp only [labCar, lo]; omega
      · simp only [labCar, hi, L57J.leftIdx] at hlt ⊢; omega
      · intro r hr hp C hC; cases r <;> simp only [labCar, pres] at hp; exact hsg C hC
  · -- right, left
    obtain ⟨-, hw1, -, ho1, -⟩ := hx
    obtain ⟨-, hw2, -, ho2, -⟩ := hx'
    refine Or.inl (DIS hc.1.symm (Or.inr ?_))
    have := hc.2
    simp only [labCar, hi, lo, L57J.leftIdx, L57J.rightIdx]; omega
  · -- right, right
    obtain ⟨-, hw1, -, ho1, -⟩ := hx
    obtain ⟨-, hw2, -, ho2, -⟩ := hx'
    rcases hc with ⟨hss, hsg⟩ | ⟨hss, hsg⟩
    · have := wmono S S' hss.1
      refine Or.inr (Or.inl (SUB trivial ?_ (by simp [labCar, hi]) hss.1 ?_))
      · simp only [labCar, lo, L57J.rightIdx]; omega
      · intro r hr hp C hC; cases r <;> simp only [labCar, pres] at hp; exact hsg C hC
    · have := wmono S' S hss.1
      refine Or.inr (Or.inr (SUP trivial ?_ (by simp [labCar, hi]) hss.1 ?_))
      · simp only [labCar, lo, L57J.rightIdx]; omega
      · intro r hr hp C hC; cases r <;> simp only [labCar, pres] at hp; exact hsg C hC
  · -- right, mixed
    obtain ⟨-, hw1, -, ho1, -⟩ := hx
    obtain ⟨-, -, -, -, hc1, hce, heM, -⟩ := hx'
    rcases hc with ⟨hsub, hsg, hle⟩ | ⟨hdis, hle⟩
    · refine Or.inr (Or.inr (SUP trivial ?_ ?_ hsub ?_))
      · simp only [labCar, lo, L57J.rightIdx] at hle ⊢; omega
      · simp only [labCar, hi]; omega
      · intro r hr hp C hC; cases r <;> simp only [labCar, pres] at hp; exact hsg C hC
    · refine Or.inl (DIS hdis (Or.inr ?_))
      simp only [labCar, hi, lo, L57J.rightIdx] at hle ⊢; omega
  · -- mixed, left
    obtain ⟨-, -, -, -, ha1, hab, hbM, -⟩ := hx
    obtain ⟨-, hw2, -, ho2, -⟩ := hx'
    rcases hc with ⟨hdis, hlt⟩ | ⟨hsub, hsg, hlt⟩
    · refine Or.inl (DIS hdis.symm (Or.inr ?_))
      simp only [labCar, hi, lo, L57J.leftIdx] at hlt ⊢; omega
    · refine Or.inr (Or.inl (SUB trivial ?_ ?_ hsub ?_))
      · simp only [labCar, lo]; omega
      · simp only [labCar, hi, L57J.leftIdx] at hlt ⊢; omega
      · intro r hr hp C hC; cases r <;> simp only [labCar, pres] at hp; exact hsg C hC
  · -- mixed, right
    obtain ⟨-, -, -, -, ha1, hab, hbM, -⟩ := hx
    obtain ⟨-, hw2, -, ho2, -⟩ := hx'
    rcases hc with ⟨hsub, hsg, hle⟩ | ⟨hdis, hle⟩
    · refine Or.inr (Or.inl (SUB trivial ?_ ?_ hsub ?_))
      · simp only [labCar, lo, L57J.rightIdx] at hle ⊢; omega
      · simp only [labCar, hi]; omega
      · intro r hr hp C hC; cases r <;> simp only [labCar, pres] at hp; exact hsg C hC
    · refine Or.inl (DIS hdis.symm (Or.inl ?_))
      simp only [labCar, hi, lo, L57J.rightIdx] at hle ⊢; omega
  · -- mixed, mixed
    obtain ⟨-, -, -, -, ha1, hab, hbM, -⟩ := hx
    obtain ⟨-, -, -, -, hc1, hce, heM, -⟩ := hx'
    rcases hc with ⟨hss, hca, hbe, -, hsg⟩ | ⟨hss, hac, heb, -, hsg⟩ | ⟨hdis, k, hk⟩
    · refine Or.inr (Or.inl (SUB trivial ?_ ?_ hss.1 ?_))
      · simp only [labCar, lo]; omega
      · simp only [labCar, hi]; omega
      · intro r hr hp C hC
        cases r
        · exact (hsg C hC).1
        · exact (hsg C hC).2
        · exact absurd rfl hr
    · refine Or.inr (Or.inr (SUP trivial ?_ ?_ hss.1 ?_))
      · simp only [labCar, lo]; omega
      · simp only [labCar, hi]; omega
      · intro r hr hp C hC
        cases r
        · exact (hsg C hC).1
        · exact (hsg C hC).2
        · exact absurd rfl hr
    · refine Or.inl (DIS hdis ?_)
      simp only [labCar, hi, lo]
      rcases hk with hk | hk
      · left; omega
      · right; omega

theorem ident_holds : IdentStatement :=
  ident_of_pair_all (fun _ hM _ _ _ hd _ _ _ _ hE bs hb => pair_of_rel hM (rel_holds hM hd hE bs hb))

end L57ID2

end

theorem L57ID.unitProof_C2 : L57ID.IdentStatement := L57ID2.ident_holds

namespace L57J

open F1 Classical

/-- For every even n >= 4 and every signed cycle type with an odd number of negative cycles, lambda is a bijection from the labels of J_(1,1)(A, B, E, Z) onto the valid vertices of Alloc_int(n, T), and two distinct labels are label-compatible exactly when their images are vertex-compatible; hence lambda is an isomorphism of simplicial complexes. -/
def Relabelling : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool), AI.ValidType n L pos →
    (∀ x : Lab t n, IsLabel n L pos x → AI.ValidVertex n L pos (lam n L x)) ∧
    (∀ x y : Lab t n, IsLabel n L pos x → IsLabel n L pos y → lam n L x = lam n L y → x = y) ∧
    (∀ v : AI.AV t (n / 2), AI.ValidVertex n L pos v → ∃ x : Lab t n, IsLabel n L pos x ∧ lam n L x = v) ∧
    (∀ x y : Lab t n, IsLabel n L pos x → IsLabel n L pos y → x ≠ y →
      (LabCompat n L x y ↔ AI.Compatible (lam n L x) (lam n L y))) ∧
    (∀ [LinearOrder (Lab t n)] [LinearOrder (AI.AV t (n / 2))],
      F11.SimpIso (J11 n L pos) (AI.alloc n L pos))

end L57J

namespace TwistedCore

open Classical F1 L57K L57C1

/-- “for even n >= 4 and every type with an odd number of negative cycles, all even, and a positive even cycle, the complex whose vertices are the left vertices [0, h+1] (0 <= h <= m-2) carrying a set inside A u E of weight 2h+1 with one X sign per member and the blocks [u+1, v+1] (0 <= u < v <= m-1) carrying a set inside E of half-weight v-u with one X and one Y sign per member, and whose faces are the sets of vertices with distinct, nested or disjoint closed intervals, disjoint sets on disjoint intervals, inner set inside outer, signs agreeing on common coordinates, is Cohen-Macaulay over Z.” -/
def OpenBVertex (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (v : AI.AV t (n / 2)) : Prop :=
  (∃ h : ℕ, h ≤ n / 2 - 2 ∧ AI.lo v = 0 ∧ AI.hi v = h + 1 ∧
    AI.prim v ⊆ AI.setP L pos ∪ AI.setE L pos ∧ AI.wt L (AI.prim v) = 2 * h + 1 ∧
    AI.dom (AI.fX v) = AI.prim v ∧ AI.dom (AI.fY v) = ∅) ∨
  (∃ u w : ℕ, u < w ∧ w ≤ n / 2 - 1 ∧ AI.lo v = u + 1 ∧ AI.hi v = w + 1 ∧
    AI.prim v ⊆ AI.setE L pos ∧ AI.wt L (AI.prim v) = 2 * (w - u) ∧
    AI.dom (AI.fX v) = AI.prim v ∧ AI.dom (AI.fY v) = AI.prim v)

/-- “whose faces are the sets of vertices with distinct, nested or disjoint closed intervals, disjoint sets on disjoint intervals, inner set inside outer, signs agreeing on common coordinates” -/
noncomputable def openBComplex (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) :
    Finset (Finset (AI.AV t (n / 2))) :=
  Finset.univ.filter fun s => (∀ v ∈ s, OpenBVertex n L pos v) ∧
    ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AI.Compatible v u

/-- “for even n >= 4 and every type with an odd number of negative cycles, all even, and a positive even cycle, the complex whose vertices are the left vertices [0, h+1] (0 <= h <= m-2) carrying a set inside A u E of weight 2h+1 with one X sign per member and the blocks [u+1, v+1] (0 <= u < v <= m-1) carrying a set inside E of half-weight v-u with one X and one Y sign per member, and whose faces are the sets of vertices with distinct, nested or disjoint closed intervals, disjoint sets on disjoint intervals, inner set inside outer, signs agreeing on common coordinates, is Cohen-Macaulay over Z.” -/
def OpenBTheorem : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (AI.AV t (n / 2))],
    AI.ValidType n L pos → AI.setM L pos = ∅ → (AI.setE L pos).Nonempty →
      IsCM (openBComplex n L pos)

def OpenATheorem : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (AI.AV t (n / 2))],
    AI.OpenA n L pos → IsCM (AI.alloc n L pos)

def UNIT_CORECM : Prop :=
  ∀ (_ident : L57ID.IdentStatement) (_relabelling : L57J.Relabelling)
    (_openB : OpenBTheorem) (_openA : OpenATheorem),
  ∀ (M : ℕ), 2 ≤ M → ∀ p : SPerm (2 * M), (∏ i : Fin (2 * M), tsgn (p.2 i)) = -1 →
    ∀ d : Vec → Vec → ℤ, IsDeg (M : ℤ) d →
      ∀ (t : ℕ) (cyc : Fin t → Finset (Fin (2 * M))) (L : Fin t → ℕ) (pos : Fin t → Bool),
        L57ID.IsCycleEnum p cyc L pos → (AI.setE L pos).Nonempty →
        ∀ [LinearOrder (Finset (Vec × QVec))] [LinearOrder (L57J.Lab t (2 * M))]
          [LinearOrder (AI.AV t (2 * M / 2))],
          IsCM (Kp M d p) ∧ IsCM (AI.alloc (2 * M) L pos) ∧ IsCM (L57J.J11 (2 * M) L pos)

end TwistedCore

open TwistedCore

namespace HXCORECMAux

open L57K

theorem signProduct {α : Type*} (s : Finset α) (b : α → Bool) :
    (∏ i ∈ s, tsgn (b i)) = (-1 : ℚ) ^ (s.filter (fun i => b i = false)).card := by
  classical
  calc
    _ = ∏ i ∈ s, (if b i = false then (-1 : ℚ) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      cases b i <;> rfl
    _ = ∏ _i ∈ s.filter (fun i => b i = false), (-1 : ℚ) := by
      rw [Finset.prod_filter]
    _ = _ := Finset.prod_const _

theorem validTypeOfEnum {M t : ℕ} (hM : 2 ≤ M) {p : SPerm (2 * M)}
    (hp : (∏ x, tsgn (p.2 x)) = -1) {cyc : Fin t → Finset (Fin (2 * M))}
    {L : Fin t → ℕ} {pos : Fin t → Bool} (he : L57ID.IsCycleEnum p cyc L pos) :
    AI.ValidType (2 * M) L pos := by
  classical
  obtain ⟨hdis, hcover, hnonempty, hlen, hsign⟩ := he
  have hd : (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint cyc :=
    fun i _ j _ hij => hdis i j hij
  have hu : Finset.univ.biUnion cyc = Finset.univ := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcover x
  refine ⟨fun i => by rw [hlen i]; exact (hnonempty i).1.card_pos, by omega, by omega, ?_, ?_⟩
  · unfold AI.wt
    simp_rw [hlen]
    rw [← Finset.card_biUnion hd, hu]
    simp
  · have hcycle (i : Fin t) : tsgn (pos i) = ∏ x ∈ cyc i, tsgn (p.2 x) := by
      have hcases : (∏ x ∈ cyc i, tsgn (p.2 x)) = 1 ∨
          (∏ x ∈ cyc i, tsgn (p.2 x)) = -1 := by
        rw [signProduct, neg_one_pow_eq_ite]
        split <;> simp
      by_cases h : pos i = true
      · simpa [tsgn, h] using ((hsign i).mp h).symm
      · have hneg := hcases.resolve_left (fun hx => h ((hsign i).mpr hx))
        simpa [tsgn, h] using hneg.symm
    have hall : (∏ i, tsgn (pos i)) = -1 := by
      calc
        _ = ∏ i, ∏ x ∈ cyc i, tsgn (p.2 x) := Finset.prod_congr rfl (fun i _ => hcycle i)
        _ = ∏ x ∈ Finset.univ.biUnion cyc, tsgn (p.2 x) := (Finset.prod_biUnion hd).symm
        _ = -1 := by rw [hu]; exact hp
    have splitNeg : Finset.univ.filter (fun i => pos i = false) =
        AI.setM L pos ∪ AI.setN L pos := by
      apply Finset.ext
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        AI.setM, AI.setN, AI.IsM, AI.IsN]
      by_cases h : pos i = false <;> simp [h] <;> omega
    have disNeg : Disjoint (AI.setM L pos) (AI.setN L pos) := by
      apply Finset.disjoint_left.mpr
      intro i hm hn
      have hm' := (Finset.mem_filter.mp hm).2
      have hn' := (Finset.mem_filter.mp hn).2
      exact (by omega : L i % 2 = 1 → L i % 2 = 0 → False) hm'.2 hn'.2
    rw [signProduct, splitNeg, Finset.card_union_of_disjoint disNeg] at hall
    exact Nat.not_even_iff.mp fun h => (by norm_num : (1 : ℚ) ≠ -1)
      (h.neg_one_pow.symm.trans hall)

theorem evenWeight {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
    {S : Finset (Fin t)} (hS : S ⊆ AI.setE L pos) : 2 ∣ AI.wt L S := by
  apply Finset.dvd_sum
  intro i hi
  have he : AI.IsE L pos i := (Finset.mem_filter.mp (hS hi)).2
  exact Nat.dvd_of_mod_eq_zero he.2

theorem validVertex_iff_openB {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hm : 2 ≤ n / 2) (hB : AI.setM L pos = ∅) (v : AI.AV t (n / 2)) :
    AI.ValidVertex n L pos v ↔ OpenBVertex n L pos v := by
  classical
  constructor
  · rintro ⟨⟨hlt, hle, hfull⟩, hwt, hleft, hright, hblock, hspin, _⟩
    have hr : AI.hi v ≠ n / 2 + 1 := by
      intro h
      have hs := (hright h).1
      rw [hB, Finset.empty_union] at hs
      obtain ⟨k, hk⟩ := evenWeight hs
      rw [AI.cap, if_neg (by omega : ¬ (0 < AI.lo v ∧ AI.hi v < n / 2 + 1))] at hwt
      omega
    by_cases hl : AI.lo v = 0
    · have htop : AI.hi v ≠ n / 2 := by
        intro h
        obtain ⟨i, hi, _⟩ := (hspin ⟨hl, h⟩).2
        simp [hB] at hi
      obtain ⟨hs, hx, hy⟩ := hleft hl
      simp [AI.cap, hl] at hwt
      exact Or.inl ⟨AI.hi v - 1, by omega, hl, by omega, hs, by omega, hx, hy⟩
    · have hb : 0 < AI.lo v ∧ AI.hi v < n / 2 + 1 := by omega
      obtain ⟨hs, hx, hy⟩ := hblock hb
      rw [AI.cap, if_pos hb] at hwt
      exact Or.inr ⟨AI.lo v - 1, AI.hi v - 1, by omega, by omega, by omega, by omega,
        hs, by omega, hx, hy⟩
  · rintro (⟨h, hh, ha, hb, hs, hw, hx, hy⟩ | ⟨u, w, huw, hwM, ha, hb, hs, hw, hx, hy⟩)
    · simp only [AI.ValidVertex, AI.IsInterval, AI.IsLeft, AI.IsRight, AI.IsBlock,
        AI.IsLeftSpin, AI.IsRightSpin, ha, hb]
      refine ⟨⟨by omega, by omega, by omega⟩, ?_, fun _ => ⟨hs, hx, hy⟩, ?_, ?_, ?_, ?_⟩
      · simp [AI.cap] <;> omega
      all_goals intro hbad; exfalso; omega
    · simp only [AI.ValidVertex, AI.IsInterval, AI.IsLeft, AI.IsRight, AI.IsBlock,
        AI.IsLeftSpin, AI.IsRightSpin, ha, hb]
      refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, fun _ => ⟨hs, hx, hy⟩, ?_, ?_⟩
      · rw [AI.cap, if_pos ⟨by omega, by omega⟩]
        omega
      all_goals intro hbad; exfalso; omega

theorem alloc_eq_openB {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (hm : 2 ≤ n / 2) (hB : AI.setM L pos = ∅) :
    AI.alloc n L pos = openBComplex n L pos := by
  classical
  apply Finset.ext
  intro s
  simp only [AI.alloc, openBComplex, Finset.mem_filter, Finset.mem_univ, true_and,
    AI.IsAllocFace, validVertex_iff_openB hm hB]

end HXCORECMAux

theorem unitProof_CORECM : UNIT_CORECM := by
  intro ident relabel openB openA M hM p hp d hd t cyc L pos he hE ordK ordJ ordA
  classical
  have ht := HXCORECMAux.validTypeOfEnum hM hp he
  have halloc : F1.IsCM (AI.alloc (2 * M) L pos) := by
    by_cases hB : AI.setM L pos = ∅
    · rw [HXCORECMAux.alloc_eq_openB (n := 2 * M) (by omega) hB]
      exact openB _ _ L pos ht hB hE
    · exact openA _ _ L pos ⟨ht, hE.card_pos, (Finset.nonempty_iff_ne_empty.mpr hB).card_pos⟩
  have isoJ : F11.SimpIso (L57J.J11 (2 * M) L pos) (AI.alloc (2 * M) L pos) :=
    (relabel _ _ L pos ht).2.2.2.2
  have hlabel := (F11.Iso.siFacts.isCM _ _ _ _ isoJ).mpr halloc
  have isoK : F11.SimpIso (L57K.Kp M d p) (L57J.J11 (2 * M) L pos) :=
    ident M hM p hp d hd t cyc L pos he
  exact ⟨(F11.Iso.siFacts.isCM _ _ _ _ isoK).mpr hlabel, halloc, hlabel⟩

namespace LSL57CORE

open Classical F1 L57K L57C1

def ALLOC : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) [LinearOrder (AI.AV t (n / 2))],
    AI.OpenA n L pos → IsCM (AI.alloc n L pos)

def UNIT_L57CORE : Prop :=
  ALLOC →
  ∀ (M : ℕ), 2 ≤ M → ∀ p : SPerm (2 * M), (∏ i : Fin (2 * M), tsgn (p.2 i)) = -1 →
    ∀ d : Vec → Vec → ℤ, IsDeg (M : ℤ) d →
      ∀ (t : ℕ) (cyc : Fin t → Finset (Fin (2 * M))) (L : Fin t → ℕ) (pos : Fin t → Bool),
        L57ID.IsCycleEnum p cyc L pos → (AI.setE L pos).Nonempty →
        ∀ [LinearOrder (Finset (Vec × QVec))] [LinearOrder (L57J.Lab t (2 * M))]
          [LinearOrder (AI.AV t (2 * M / 2))],
          IsCM (Kp M d p) ∧ IsCM (AI.alloc (2 * M) L pos) ∧ IsCM (L57J.J11 (2 * M) L pos)

end LSL57CORE

namespace HXL57COREAux

end HXL57COREAux

theorem LSL57CORE.unitProof_L57CORE : LSL57CORE.UNIT_L57CORE := by
  intro hA M hM p hp d hd t cyc L pos he hE _ _ _
  have hRel : L57J.Relabelling := by
    intro n t L pos hT
    obtain ⟨h1, h2, h3, h4, h5⟩ := L57J.unitProof_C3 n t L pos hT
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro _ _
    exact h5.1
  have hB : TwistedCore.OpenBTheorem := by
    intro n t L pos _ hT hM hE
    have hm : 2 ≤ n / 2 := by have h4 := hT.2.1; omega
    rw [← HXCORECMAux.alloc_eq_openB hm hM]
    exact (HF20B.unitProof_OPENBCM n t L pos hT (by simp [hM]) (Finset.card_pos.mpr hE)).1
  exact unitProof_CORECM L57ID.unitProof_C2 hRel hB hA M hM p hp d hd t cyc L pos he hE

-- are byte-equal to the lines above) =====

def UNIT_FACETKEY : Prop := GLUA.KEYINJ

namespace HXFACETKEYAux

namespace LQ92Aux

open AST
open Classical

variable {t : ℕ}

theorem mem_dom {f : Fin t → Option Bool} {C : Fin t} : C ∈ AST.dom f ↔ f C ≠ none := by
  simp [AST.dom]

/-- Membership in a filter whose decidability instance is taken from the goal. -/
theorem mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {S : Finset α} {a : α} (h1 : a ∈ S) (h2 : p a) :
    a ∈ @Finset.filter α p inst S := Finset.mem_filter.2 ⟨h1, h2⟩

theorem dom_restr (S : Finset (Fin t)) (f : Fin t → Option Bool) : AST.dom (AST.restr S f) = S ∩ AST.dom f := by
  ext C
  rw [mem_dom, Finset.mem_inter, mem_dom]
  unfold AST.restr
  split_ifs with h <;> simp [h]

/-- Parity of a weight: the number of odd-length cycles. -/
theorem wt_mod2 (L : Fin t → ℕ) (A : Finset (Fin t)) :
    (∑ C ∈ A, L C) % 2 = (A.filter (fun C => L C % 2 = 1)).card % 2 := by
  rw [Finset.sum_nat_mod]
  have h : ∑ C ∈ A, L C % 2 = ∑ C ∈ A, (if L C % 2 = 1 then 1 else 0) :=
    Finset.sum_congr rfl (fun C _ => by split_ifs <;> omega)
  rw [h, Finset.sum_boole]
  simp

end LQ92Aux

namespace LQ92Aux

open AST
open Classical

section Bound

variable {t m : ℕ}

theorem cap_le (a b : ℕ) : AST.cap m a b ≤ 2 * (b - a) := by
  unfold AST.cap; split_ifs <;> omega

theorem cap_ge (a b : ℕ) : 2 * (b - a) - 1 ≤ AST.cap m a b := by
  unfold AST.cap; split_ifs <;> omega

/-- The members of `K` strictly inside `v`. -/
noncomputable def insideSet (K : Finset (AV t m)) (v : AV t m) : Finset (AV t m) :=
  K.filter (fun u => u ≠ v ∧ AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u))

/-- The members of `K` inside no other member of `K`. -/
noncomputable def maxOf (K : Finset (AV t m)) : Finset (AV t m) :=
  K.filter (fun u => ∀ w ∈ K, w ≠ u → ¬ AST.Sub (AST.lo w) (AST.hi w) (AST.lo u) (AST.hi u))

/-- The residual of `v` in `K`: its primary set minus the primary sets of the members strictly inside it. -/
noncomputable def residV (K : Finset (AV t m)) (v : AV t m) : Finset (Fin t) :=
  AST.prim v \ (insideSet K v).biUnion AST.prim

theorem resid_sub (K : Finset (AV t m)) (v : AV t m) : residV K v ⊆ AST.prim v := Finset.sdiff_subset

/-- Cells: strictly separated proper sub-intervals of `[a, b]` leave a cell uncovered. -/
theorem sum_len_le (K : Finset (AV t m)) (a b : ℕ)
    (hsub : ∀ u ∈ K, a ≤ AST.lo u ∧ AST.hi u ≤ b) (hlt : ∀ u ∈ K, AST.lo u < AST.hi u)
    (hne : ∀ u ∈ K, (AST.lo u, AST.hi u) ≠ (a, b))
    (hperp : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → AST.Perp (AST.lo u) (AST.hi u) (AST.lo u') (AST.hi u'))
    (hK : K.Nonempty) : ∑ u ∈ K, (AST.hi u - AST.lo u) + 1 ≤ b - a := by
  have hdisj : (K : Set (AV t m)).PairwiseDisjoint (fun u => Finset.Ico (AST.lo u) (AST.hi u)) := by
    intro u hu u' hu' huu'
    have hp := hperp u (Finset.mem_coe.1 hu) u' (Finset.mem_coe.1 hu') huu'
    unfold AST.Perp at hp
    show Disjoint (Finset.Ico (AST.lo u) (AST.hi u)) (Finset.Ico (AST.lo u') (AST.hi u'))
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_Ico] at hx hx'
    omega
  have hcard : (K.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u))).card = ∑ u ∈ K, (AST.hi u - AST.lo u) := by
    rw [Finset.card_biUnion hdisj]
    simp
  obtain ⟨u0, hu0⟩ := hK
  obtain ⟨c, hc, hcn⟩ : ∃ c, c ∈ Finset.Ico a b ∧ c ∉ K.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u)) := by
    have h0 := hsub u0 hu0
    have h1 := hlt u0 hu0
    have h2 := hne u0 hu0
    by_cases hb : AST.hi u0 < b
    · refine ⟨AST.hi u0, by rw [Finset.mem_Ico]; omega, ?_⟩
      rw [Finset.mem_biUnion]
      rintro ⟨u, hu, hx⟩
      rw [Finset.mem_Ico] at hx
      by_cases huu : u0 = u
      · subst huu; omega
      · have hp := hperp u0 hu0 u hu huu; unfold AST.Perp at hp; omega
    · have hb' : AST.hi u0 = b := by omega
      have ha : a < AST.lo u0 := by
        by_contra hh
        have e : (AST.lo u0, AST.hi u0) = (a, b) := by rw [show AST.lo u0 = a by omega, hb']
        exact h2 e
      refine ⟨AST.lo u0 - 1, by rw [Finset.mem_Ico]; omega, ?_⟩
      rw [Finset.mem_biUnion]
      rintro ⟨u, hu, hx⟩
      rw [Finset.mem_Ico] at hx
      by_cases huu : u0 = u
      · subst huu; omega
      · have hp := hperp u0 hu0 u hu huu
        have h3 := hsub u hu
        have h4 := hlt u hu
        unfold AST.Perp at hp
        omega
  have hsubset : K.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u)) ⊆ (Finset.Ico a b).erase c := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨fun h => hcn (h ▸ hx), ?_⟩
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.1 hx
    have := hsub u hu
    rw [Finset.mem_Ico] at hxu ⊢
    omega
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_erase_of_mem hc, Nat.card_Ico, hcard] at hle
  have hcb := Finset.mem_Ico.1 hc
  omega

theorem exists_maxOf (s K : Finset (AV t m)) (hK : K ⊆ s) (hlt : ∀ u ∈ s, AST.lo u < AST.hi u)
    (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u) (u : AV t m) (hu : u ∈ K) :
    ∃ w ∈ maxOf K, AST.Sub (AST.lo w) (AST.hi w) (AST.lo u) (AST.hi u) := by
  have hne : (K.filter (fun w => AST.Sub (AST.lo w) (AST.hi w) (AST.lo u) (AST.hi u))).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨hu, by unfold AST.Sub; omega⟩⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image _ (fun w => AST.hi w - AST.lo w) hne
  obtain ⟨hwK, hwu⟩ := Finset.mem_filter.1 hw
  refine ⟨w, Finset.mem_filter.2 ⟨hwK, ?_⟩, hwu⟩
  intro w' hw' hne' hsub
  have hw'u : AST.Sub (AST.lo w') (AST.hi w') (AST.lo u) (AST.hi u) := by
    unfold AST.Sub at hsub hwu ⊢; omega
  have h1 := hmax w' (Finset.mem_filter.2 ⟨hw', hw'u⟩)
  have h2 := (hcomp w' (hK hw') w (hK hwK) hne').1
  have h3 := hlt w (hK hwK)
  unfold AST.Sub at hsub
  have e1 : AST.lo w' = AST.lo w := by omega
  have e2 : AST.hi w' = AST.hi w := by omega
  exact h2 (by rw [e1, e2])

theorem maxOf_perp (s K : Finset (AV t m)) (hK : K ⊆ s) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    (u w : AV t m) (hu : u ∈ maxOf K) (hw : w ∈ maxOf K) (hne : u ≠ w) :
    AST.Perp (AST.lo u) (AST.hi u) (AST.lo w) (AST.hi w) := by
  obtain ⟨huK, hum⟩ := Finset.mem_filter.1 hu
  obtain ⟨hwK, hwm⟩ := Finset.mem_filter.1 hw
  rcases (hcomp u (hK huK) w (hK hwK) hne).2.1 with h | h | h
  · exact h
  · exact absurd h (hwm u huK hne)
  · exact absurd h (hum w hwK (Ne.symm hne))

theorem maxOf_disj (s K : Finset (AV t m)) (hK : K ⊆ s) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u) :
    ((maxOf K : Finset (AV t m)) : Set (AV t m)).PairwiseDisjoint AST.prim := by
  intro u hu w hw hne
  have hu' := Finset.mem_coe.1 hu
  have hw' := Finset.mem_coe.1 hw
  have hp := maxOf_perp s K hK hcomp u w hu' hw' hne
  exact (hcomp u (hK (Finset.mem_filter.1 hu').1) w (hK (Finset.mem_filter.1 hw').1) hne).2.2.1 hp

theorem resid_disj (s : Finset (AV t m)) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    (v u : AV t m) (hv : v ∈ s) (hu : u ∈ s) (hne : v ≠ u) : Disjoint (residV s v) (residV s u) := by
  rcases (hcomp v hv u hu hne).2.1 with h | h | h
  · exact Finset.disjoint_of_subset_left (resid_sub _ _)
      (Finset.disjoint_of_subset_right (resid_sub _ _) ((hcomp v hv u hu hne).2.2.1 h))
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have hu' : u ∈ insideSet s v := Finset.mem_filter.2 ⟨hu, Ne.symm hne, h⟩
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_biUnion.2 ⟨u, hu', resid_sub _ _ hx'⟩)
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have hv' : v ∈ insideSet s u := Finset.mem_filter.2 ⟨hv, hne, h⟩
    exact (Finset.mem_sdiff.1 hx').2 (Finset.mem_biUnion.2 ⟨v, hv', resid_sub _ _ hx⟩)

theorem resid_nonempty {n : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (s : Finset (AV t (n / 2)))
    (hval : ∀ v ∈ s, AST.ValidVertex n L pos v) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    (v : AV t (n / 2)) (hv : v ∈ s) : (residV s v).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hR
  have hsubI : insideSet s v ⊆ s := Finset.filter_subset _ _
  have hlt : ∀ u ∈ s, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  have hcov : AST.prim v ⊆ (maxOf (insideSet s v)).biUnion AST.prim := by
    intro x hx
    by_contra hx'
    have hxr : x ∈ residV s v := by
      unfold residV
      rw [Finset.mem_sdiff]
      refine ⟨hx, ?_⟩
      intro hxin
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.1 hxin
      obtain ⟨w, hw, hwu⟩ := exists_maxOf s (insideSet s v) hsubI hlt hcomp u hu
      apply hx'
      refine Finset.mem_biUnion.2 ⟨w, hw, ?_⟩
      have hwK := (Finset.mem_filter.1 hw).1
      by_cases hwu' : w = u
      · subst hwu'; exact hxu
      · exact (hcomp u (hsubI hu) w (hsubI hwK) (Ne.symm hwu')).2.2.2.1 hwu hxu
    rw [hR] at hxr
    simp at hxr
  have hw1 : AST.wt L (AST.prim v) ≤ ∑ u ∈ maxOf (insideSet s v), AST.wt L (AST.prim u) := by
    unfold AST.wt
    rw [← Finset.sum_biUnion (maxOf_disj s (insideSet s v) hsubI hcomp)]
    exact Finset.sum_le_sum_of_subset hcov
  have hw2 : ∑ u ∈ maxOf (insideSet s v), AST.wt L (AST.prim u) ≤
      ∑ u ∈ maxOf (insideSet s v), 2 * (AST.hi u - AST.lo u) := by
    apply Finset.sum_le_sum
    intro u hu
    have hu2 := hsubI (Finset.mem_filter.1 hu).1
    rw [(hval u hu2).2.1]
    exact cap_le _ _
  have hwv : 2 * (AST.hi v - AST.lo v) - 1 ≤ AST.wt L (AST.prim v) := by
    rw [(hval v hv).2.1]; exact cap_ge _ _
  have hltv := hlt v hv
  rcases (maxOf (insideSet s v)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty] at hw1
    omega
  · have hsl := sum_len_le (maxOf (insideSet s v)) (AST.lo v) (AST.hi v)
      (fun u hu => (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2.2)
      (fun u hu => hlt u (hsubI (Finset.mem_filter.1 hu).1))
      (fun u hu => (hcomp u (hsubI (Finset.mem_filter.1 hu).1) v hv (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2.1).1)
      (fun u hu w hw hne' => maxOf_perp s (insideSet s v) hsubI hcomp u w hu hw hne') hne
    rw [← Finset.mul_sum] at hw2
    omega

theorem oddP' {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {v : AV t (n / 2)} (hv : AST.ValidVertex n L pos v)
    (h0 : AST.lo v = 0) : (AST.setP L pos ∩ AST.prim v).card % 2 = 1 := by
  obtain ⟨hI, hw, hl, -, -, -, -⟩ := hv
  have hk := (hl h0).1
  have hfilt : (AST.prim v).filter (fun C => L C % 2 = 1) = AST.setP L pos ∩ AST.prim v := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_inter, AST.setP, Finset.mem_univ, true_and, AST.IsP]
    constructor
    · rintro ⟨hC, hodd⟩
      have h' := hk hC
      simp only [Finset.mem_union, AST.setP, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP,
        AST.IsE] at h'
      rcases h' with h' | h'
      · exact ⟨h', hC⟩
      · exact absurd h'.2 (by omega)
    · rintro ⟨h', hC⟩; exact ⟨hC, h'.2⟩
  have hpar := wt_mod2 L (AST.prim v)
  rw [hfilt] at hpar
  unfold AST.wt at hw
  rw [hw] at hpar
  have hcap : AST.cap (n / 2) (AST.lo v) (AST.hi v) = 2 * (AST.hi v - AST.lo v) - 1 := by
    unfold AST.cap; split_ifs with h <;> omega
  rw [hcap] at hpar
  unfold AST.IsInterval at hI
  omega

theorem oddM' {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {v : AV t (n / 2)} (hv : AST.ValidVertex n L pos v)
    (h0 : AST.hi v = n / 2 + 1) : (AST.setM L pos ∩ AST.prim v).card % 2 = 1 := by
  obtain ⟨hI, hw, -, hr, -, -, -⟩ := hv
  have hk := (hr h0).1
  have hfilt : (AST.prim v).filter (fun C => L C % 2 = 1) = AST.setM L pos ∩ AST.prim v := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_inter, AST.setM, Finset.mem_univ, true_and, AST.IsM]
    constructor
    · rintro ⟨hC, hodd⟩
      have h' := hk hC
      simp only [Finset.mem_union, AST.setM, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsM,
        AST.IsE] at h'
      rcases h' with h' | h'
      · exact ⟨h', hC⟩
      · exact absurd h'.2 (by omega)
    · rintro ⟨h', hC⟩; exact ⟨hC, h'.2⟩
  have hpar := wt_mod2 L (AST.prim v)
  rw [hfilt] at hpar
  unfold AST.wt at hw
  rw [hw] at hpar
  unfold AST.IsInterval at hI
  have hcap : AST.cap (n / 2) (AST.lo v) (AST.hi v) = 2 * (AST.hi v - AST.lo v) - 1 := by
    unfold AST.cap; split_ifs with h <;> omega
  rw [hcap] at hpar
  omega

/-- The label of a vertex: an even cycle of its residual, else the size class of its odd part. -/
noncomputable def lab (L : Fin t → ℕ) (pos : Fin t → Bool) (s : Finset (AV t m)) (v : AV t m) : Fin t ⊕ ℕ ⊕ ℕ :=
  if h : ∃ C ∈ residV s v, C ∈ AST.setE L pos then Sum.inl (Classical.choose h)
  else if AST.lo v = 0 then Sum.inr (Sum.inl ((AST.setP L pos ∩ AST.prim v).card / 2))
  else Sum.inr (Sum.inr ((AST.setM L pos ∩ AST.prim v).card / 2))

theorem lab_inl {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t m)} {v : AV t m} {C : Fin t}
    (h : lab L pos s v = Sum.inl C) : C ∈ residV s v ∧ C ∈ AST.setE L pos := by
  unfold lab at h
  by_cases h1 : ∃ C ∈ residV s v, C ∈ AST.setE L pos
  · rw [dif_pos h1] at h
    obtain ⟨hm, hE⟩ := Classical.choose_spec h1
    cases h
    exact ⟨hm, hE⟩
  · rw [dif_neg h1] at h
    by_cases h2 : AST.lo v = 0
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h; cases h

theorem lab_inrl {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t m)} {v : AV t m} {i : ℕ}
    (h : lab L pos s v = Sum.inr (Sum.inl i)) :
    (¬ ∃ C ∈ residV s v, C ∈ AST.setE L pos) ∧ AST.lo v = 0 ∧ i = (AST.setP L pos ∩ AST.prim v).card / 2 := by
  unfold lab at h
  by_cases h1 : ∃ C ∈ residV s v, C ∈ AST.setE L pos
  · rw [dif_pos h1] at h; cases h
  · rw [dif_neg h1] at h
    by_cases h2 : AST.lo v = 0
    · rw [if_pos h2] at h; cases h; exact ⟨h1, h2, rfl⟩
    · rw [if_neg h2] at h; cases h

theorem lab_inrr {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t m)} {v : AV t m} {i : ℕ}
    (h : lab L pos s v = Sum.inr (Sum.inr i)) :
    (¬ ∃ C ∈ residV s v, C ∈ AST.setE L pos) ∧ AST.lo v ≠ 0 ∧ i = (AST.setM L pos ∩ AST.prim v).card / 2 := by
  unfold lab at h
  by_cases h1 : ∃ C ∈ residV s v, C ∈ AST.setE L pos
  · rw [dif_pos h1] at h; cases h
  · rw [dif_neg h1] at h
    by_cases h2 : AST.lo v = 0
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h; cases h; exact ⟨h1, h2, rfl⟩

theorem right_of_noE {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t (n / 2))}
    (hval : ∀ v ∈ s, AST.ValidVertex n L pos v) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    {v : AV t (n / 2)} (hv : v ∈ s) (hE : ¬ ∃ C ∈ residV s v, C ∈ AST.setE L pos) (h0 : AST.lo v ≠ 0) :
    AST.hi v = n / 2 + 1 := by
  by_contra hh
  have hI := (hval v hv).1
  unfold AST.IsInterval at hI
  have hblock : AST.IsBlock (n / 2) (AST.lo v) (AST.hi v) := by unfold AST.IsBlock; omega
  have hsubE := ((hval v hv).2.2.2.2.1 hblock).1
  obtain ⟨x, hx⟩ := resid_nonempty L pos s hval hcomp v hv
  exact hE ⟨x, hx, hsubE (resid_sub _ _ hx)⟩

theorem side_inj {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t (n / 2))}
    (hval : ∀ v ∈ s, AST.ValidVertex n L pos v) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    (X : Finset (Fin t)) {v u : AV t (n / 2)} (hv : v ∈ s) (hu : u ∈ s) (hne : v ≠ u)
    (hnest : AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∨ AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v))
    (hxv : ∃ x ∈ residV s v, x ∈ X) (hxu : ∃ x ∈ residV s u, x ∈ X)
    (hcard : (X ∩ AST.prim v).card = (X ∩ AST.prim u).card) : False := by
  have hc := hcomp v hv u hu hne
  rcases hnest with h | h
  · have hsub : X ∩ AST.prim u ⊆ X ∩ AST.prim v := fun x hx => by
      rw [Finset.mem_inter] at hx ⊢; exact ⟨hx.1, hc.2.2.2.2.1 h hx.2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨x, hx, hxX⟩ := hxv
    have hm : x ∈ X ∩ AST.prim v := Finset.mem_inter.2 ⟨hxX, resid_sub _ _ hx⟩
    rw [← heq] at hm
    have hu' : u ∈ insideSet s v := Finset.mem_filter.2 ⟨hu, Ne.symm hne, h⟩
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_biUnion.2 ⟨u, hu', (Finset.mem_inter.1 hm).2⟩)
  · have hsub : X ∩ AST.prim v ⊆ X ∩ AST.prim u := fun x hx => by
      rw [Finset.mem_inter] at hx ⊢; exact ⟨hx.1, hc.2.2.2.1 h hx.2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨x, hx, hxX⟩ := hxu
    have hm : x ∈ X ∩ AST.prim u := Finset.mem_inter.2 ⟨hxX, resid_sub _ _ hx⟩
    rw [← heq] at hm
    have hv' : v ∈ insideSet s u := Finset.mem_filter.2 ⟨hv, hne, h⟩
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_biUnion.2 ⟨v, hv', (Finset.mem_inter.1 hm).2⟩)

theorem resid_odd {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {s : Finset (AV t (n / 2))}
    (hval : ∀ v ∈ s, AST.ValidVertex n L pos v) (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → AST.Compatible v u)
    {v : AV t (n / 2)} (hv : v ∈ s) (hE : ¬ ∃ C ∈ residV s v, C ∈ AST.setE L pos) :
    (AST.lo v = 0 → ∃ x ∈ residV s v, x ∈ AST.setP L pos) ∧
    (AST.hi v = n / 2 + 1 → ∃ x ∈ residV s v, x ∈ AST.setM L pos) := by
  obtain ⟨x, hx⟩ := resid_nonempty L pos s hval hcomp v hv
  refine ⟨fun h0 => ⟨x, hx, ?_⟩, fun h0 => ⟨x, hx, ?_⟩⟩
  · rcases Finset.mem_union.1 (((hval v hv).2.2.1 h0).1 (resid_sub _ _ hx)) with h | h
    · exact h
    · exact absurd ⟨x, hx, h⟩ hE
  · rcases Finset.mem_union.1 (((hval v hv).2.2.2.1 h0).1 (resid_sub _ _ hx)) with h | h
    · exact h
    · exact absurd ⟨x, hx, h⟩ hE

/-- every face of `Alloc` has at most `R(T)` vertices. -/
theorem bound : AST.Bound23 := by
  intro n t L pos hA r hr
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hr).2
  have hlt : ∀ u ∈ r, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  let Λ : Finset (Fin t ⊕ ℕ ⊕ ℕ) := (AST.setE L pos).disjSum
    ((Finset.range (((AST.setP L pos).card + 1) / 2)).disjSum (Finset.range (((AST.setM L pos).card + 1) / 2)))
  have hΛ : Λ.card = (AST.setE L pos).card + (((AST.setP L pos).card + 1) / 2 + ((AST.setM L pos).card + 1) / 2) := by
    simp only [Λ, Finset.card_disjSum, Finset.card_range]
  have hmaps : ∀ v ∈ r, lab L pos r v ∈ Λ := by
    intro v hv
    cases hl : lab L pos r v with
    | inl C => exact Finset.inl_mem_disjSum.2 (lab_inl hl).2
    | inr y =>
      refine Finset.inr_mem_disjSum.2 ?_
      cases y with
      | inl i =>
        refine Finset.inl_mem_disjSum.2 (Finset.mem_range.2 ?_)
        obtain ⟨-, h0, hi⟩ := lab_inrl hl
        have o := oddP' (hval v hv) h0
        have := Finset.card_le_card (Finset.inter_subset_left : AST.setP L pos ∩ AST.prim v ⊆ AST.setP L pos)
        omega
      | inr i =>
        refine Finset.inr_mem_disjSum.2 (Finset.mem_range.2 ?_)
        obtain ⟨hE, h0, hi⟩ := lab_inrr hl
        have o := oddM' (hval v hv) (right_of_noE hval hcomp hv hE h0)
        have := Finset.card_le_card (Finset.inter_subset_left : AST.setM L pos ∩ AST.prim v ⊆ AST.setM L pos)
        omega
  have hinj : Set.InjOn (lab L pos r) (r : Set (AV t (n / 2))) := by
    intro v hv u hu h
    have hv' : v ∈ r := Finset.mem_coe.1 hv
    have hu' : u ∈ r := Finset.mem_coe.1 hu
    by_contra hne
    cases hl : lab L pos r v with
    | inl C =>
      rw [hl] at h
      exact Finset.disjoint_left.1 (resid_disj r hcomp v u hv' hu' hne) (lab_inl hl).1 (lab_inl h.symm).1
    | inr y =>
      rw [hl] at h
      cases y with
      | inl i =>
        obtain ⟨hEv, h0v, hiv⟩ := lab_inrl hl
        obtain ⟨hEu, h0u, hiu⟩ := lab_inrl h.symm
        have ov := oddP' (hval v hv') h0v
        have ou := oddP' (hval u hu') h0u
        have hnest : AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∨
            AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v) := by
          rcases (hcomp v hv' u hu' hne).2.1 with hp | hp | hp
          · unfold AST.Perp at hp; have := hlt v hv'; have := hlt u hu'; omega
          · exact Or.inl hp
          · exact Or.inr hp
        exact side_inj hval hcomp (AST.setP L pos) hv' hu' hne hnest ((resid_odd hval hcomp hv' hEv).1 h0v)
          ((resid_odd hval hcomp hu' hEu).1 h0u) (by omega)
      | inr i =>
        obtain ⟨hEv, h0v, hiv⟩ := lab_inrr hl
        obtain ⟨hEu, h0u, hiu⟩ := lab_inrr h.symm
        have hRv := right_of_noE hval hcomp hv' hEv h0v
        have hRu := right_of_noE hval hcomp hu' hEu h0u
        have ov := oddM' (hval v hv') hRv
        have ou := oddM' (hval u hu') hRu
        have hnest : AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∨
            AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v) := by
          rcases (hcomp v hv' u hu' hne).2.1 with hp | hp | hp
          · unfold AST.Perp at hp; have := hlt v hv'; have := hlt u hu'; omega
          · exact Or.inl hp
          · exact Or.inr hp
        exact side_inj hval hcomp (AST.setM L pos) hv' hu' hne hnest ((resid_odd hval hcomp hv' hEv).2 hRv)
          ((resid_odd hval hcomp hu' hEu).2 hRu) (by omega)
  have himg : r.image (lab L pos r) ⊆ Λ := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact hmaps v hv
  have hcimg : (r.image (lab L pos r)).card = r.card := Finset.card_image_of_injOn hinj
  have hle := Finset.card_le_card himg
  rw [hcimg, hΛ] at hle
  unfold AST.facetCard AST.gam
  split_ifs with hN
  swap
  · omega
  -- the case `N = ∅`: one label is unused
  by_contra hcon
  have himgeq : r.image (lab L pos r) = Λ := Finset.eq_of_subset_of_card_le himg (by rw [hcimg, hΛ]; omega)
  obtain ⟨hVT, hk1, hq1⟩ := hA
  obtain ⟨hLpos, hn4, hneven, hwtn, hparity⟩ := hVT
  have hNc : (AST.setN L pos).card = 0 := by rw [hN]; rfl
  have hqodd : (AST.setM L pos).card % 2 = 1 := by omega
  have hpq : ((AST.setP L pos).card + (AST.setM L pos).card) % 2 = 0 := by
    have h1 := wt_mod2 L Finset.univ
    have h2 : (Finset.univ.filter (fun C => L C % 2 = 1)) = AST.setP L pos ∪ AST.setM L pos := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, AST.setP, AST.setM, AST.IsP, AST.IsM]
      cases hpc : pos C <;> simp
    have h3 : Disjoint (AST.setP L pos) (AST.setM L pos) := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      simp only [AST.setP, AST.setM, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP, AST.IsM] at h1 h2
      rw [h1.1] at h2
      exact absurd h2.1 (by decide)
    rw [h2, Finset.card_union_of_disjoint h3] at h1
    unfold AST.wt at hwtn
    rw [hwtn] at h1
    omega
  have hpodd : (AST.setP L pos).card % 2 = 1 := by omega
  -- a left vertex holding all of P, a right vertex holding all of M
  obtain ⟨vL, hvL, hlvL⟩ : ∃ v ∈ r, lab L pos r v = Sum.inr (Sum.inl (((AST.setP L pos).card + 1) / 2 - 1)) := by
    have hm : (Sum.inr (Sum.inl (((AST.setP L pos).card + 1) / 2 - 1)) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Λ := by
      refine Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 (Finset.mem_range.2 ?_))
      omega
    rw [← himgeq] at hm
    exact Finset.mem_image.1 hm
  obtain ⟨vR, hvR, hlvR⟩ : ∃ v ∈ r, lab L pos r v = Sum.inr (Sum.inr (((AST.setM L pos).card + 1) / 2 - 1)) := by
    have hm : (Sum.inr (Sum.inr (((AST.setM L pos).card + 1) / 2 - 1)) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Λ := by
      refine Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_range.2 ?_))
      omega
    rw [← himgeq] at hm
    exact Finset.mem_image.1 hm
  obtain ⟨-, h0L, hiL⟩ := lab_inrl hlvL
  obtain ⟨hER, h0R, hiR⟩ := lab_inrr hlvR
  have hRR := right_of_noE hval hcomp hvR hER h0R
  have hPL : AST.setP L pos ⊆ AST.prim vL := by
    have o := oddP' (hval vL hvL) h0L
    have hc := Finset.card_le_card (Finset.inter_subset_left : AST.setP L pos ∩ AST.prim vL ⊆ AST.setP L pos)
    have heq : AST.setP L pos ∩ AST.prim vL = AST.setP L pos :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    intro x hx
    rw [← heq] at hx
    exact (Finset.mem_inter.1 hx).2
  have hMR : AST.setM L pos ⊆ AST.prim vR := by
    have o := oddM' (hval vR hvR) hRR
    have hc := Finset.card_le_card (Finset.inter_subset_left : AST.setM L pos ∩ AST.prim vR ⊆ AST.setM L pos)
    have heq : AST.setM L pos ∩ AST.prim vR = AST.setM L pos :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    intro x hx
    rw [← heq] at hx
    exact (Finset.mem_inter.1 hx).2
  have hall : ∀ C : Fin t, ∃ v ∈ r, C ∈ AST.prim v := by
    intro C
    by_cases hCe : L C % 2 = 0
    · cases hpc : pos C
      · exfalso
        have hCN : C ∈ AST.setN L pos := by simp [AST.setN, AST.IsN, hpc, hCe]
        rw [hN] at hCN
        simp at hCN
      · have hCE : C ∈ AST.setE L pos := by simp [AST.setE, AST.IsE, hpc, hCe]
        have hm : (Sum.inl C : Fin t ⊕ ℕ ⊕ ℕ) ∈ Λ := Finset.inl_mem_disjSum.2 hCE
        rw [← himgeq] at hm
        obtain ⟨v, hv, hlv⟩ := Finset.mem_image.1 hm
        exact ⟨v, hv, resid_sub _ _ (lab_inl hlv).1⟩
    · have hCo : L C % 2 = 1 := by omega
      cases hpc : pos C
      · exact ⟨vR, hvR, hMR (by simp [AST.setM, AST.IsM, hpc, hCo])⟩
      · exact ⟨vL, hvL, hPL (by simp [AST.setP, AST.IsP, hpc, hCo])⟩
  -- the maximal vertices
  have hsubr : r ⊆ r := Finset.Subset.refl r
  obtain ⟨wL, hwL, hwLs⟩ := exists_maxOf r r hsubr hlt hcomp vL hvL
  obtain ⟨wR, hwR, hwRs⟩ := exists_maxOf r r hsubr hlt hcomp vR hvR
  have hwLr := (Finset.mem_filter.1 hwL).1
  have hwRr := (Finset.mem_filter.1 hwR).1
  have hloL : AST.lo wL = 0 := by unfold AST.Sub at hwLs; omega
  have hhiR : AST.hi wR = n / 2 + 1 := by
    have := (hval wR hwRr).1
    unfold AST.Sub at hwRs
    unfold AST.IsInterval at this
    omega
  have hLR : wL ≠ wR := by
    intro h
    rw [← h] at hhiR
    have := (hval wL hwLr).1
    unfold AST.IsInterval at this
    omega
  have hcov : (Finset.univ : Finset (Fin t)) ⊆ (maxOf r).biUnion AST.prim := by
    intro C _
    obtain ⟨v, hv, hCv⟩ := hall C
    obtain ⟨w, hw, hwv⟩ := exists_maxOf r r hsubr hlt hcomp v hv
    refine Finset.mem_biUnion.2 ⟨w, hw, ?_⟩
    by_cases hwv' : w = v
    · subst hwv'; exact hCv
    · exact (hcomp v hv w (Finset.mem_filter.1 hw).1 (Ne.symm hwv')).2.2.2.1 hwv hCv
  have hW : AST.wt L Finset.univ ≤ ∑ u ∈ maxOf r, AST.wt L (AST.prim u) := by
    unfold AST.wt
    rw [← Finset.sum_biUnion (maxOf_disj r r hsubr hcomp)]
    exact Finset.sum_le_sum_of_subset hcov
  rw [hwtn] at hW
  have hwtL : AST.wt L (AST.prim wL) + 1 ≤ 2 * (AST.hi wL - AST.lo wL) := by
    rw [(hval wL hwLr).2.1]
    have := hlt wL hwLr
    unfold AST.cap; split_ifs with h <;> omega
  have hwtR : AST.wt L (AST.prim wR) + 1 ≤ 2 * (AST.hi wR - AST.lo wR) := by
    rw [(hval wR hwRr).2.1]
    have := hlt wR hwRr
    unfold AST.cap; split_ifs with h <;> omega
  have hwR' : wR ∈ (maxOf r).erase wL := Finset.mem_erase.2 ⟨Ne.symm hLR, hwR⟩
  have hsplitW := Finset.add_sum_erase (maxOf r) (fun u => AST.wt L (AST.prim u)) hwL
  have hsplitW2 := Finset.add_sum_erase ((maxOf r).erase wL) (fun u => AST.wt L (AST.prim u)) hwR'
  have hsplitL := Finset.add_sum_erase (maxOf r) (fun u => AST.hi u - AST.lo u) hwL
  have hsplitL2 := Finset.add_sum_erase ((maxOf r).erase wL) (fun u => AST.hi u - AST.lo u) hwR'
  have hrest : ∑ u ∈ ((maxOf r).erase wL).erase wR, AST.wt L (AST.prim u) ≤
      ∑ u ∈ ((maxOf r).erase wL).erase wR, 2 * (AST.hi u - AST.lo u) := by
    apply Finset.sum_le_sum
    intro u hu
    have hu' : u ∈ r := (Finset.mem_filter.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).1
    rw [(hval u hu').2.1]
    exact cap_le _ _
  rw [← Finset.mul_sum] at hrest
  have hsl := sum_len_le (maxOf r) 0 (n / 2 + 1)
    (fun u hu => by
      have := (hval u (Finset.mem_filter.1 hu).1).1
      unfold AST.IsInterval at this
      omega)
    (fun u hu => hlt u (Finset.mem_filter.1 hu).1)
    (fun u hu h => by
      have := (hval u (Finset.mem_filter.1 hu).1).1
      unfold AST.IsInterval at this
      rw [Prod.mk.injEq] at h
      omega)
    (fun u hu w hw hne' => maxOf_perp r r hsubr hcomp u w hu hw hne') ⟨wL, hwL⟩
  omega

end Bound

end LQ92Aux

namespace LQ92Red

open AST

theorem of_mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {S : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p inst S) : a ∈ S := (Finset.mem_filter.1 h).1

end LQ92Red

namespace LQ92PC

open AST
open Classical

section Kit

variable {t m : ℕ}

theorem compat_symm {v u : AV t m} (h : AST.Compatible v u) : AST.Compatible u v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun e => h1 e.symm, ?_, ?_, h5, h4, fun C a b => (h6 C b a).symm, fun C a b => (h7 C b a).symm⟩
  · unfold AST.Lam at *
    rcases h2 with h | h | h
    · left; unfold AST.Perp at *; omega
    · right; right; exact h
    · right; left; exact h
  · intro hp
    exact (h3 (by unfold AST.Perp at *; omega)).symm

theorem chain_agree {S : Finset (Fin t)} (c : AST.MaxChainOn S) (i j : Fin ((S.card + 1) / 2)) :
    AST.Agree (c.mem i) (c.mem j) := by
  intro C hi hj
  rcases le_total i j with h | h
  · exact (c.mono i j h C hi).symm
  · exact c.mono j i h C hj

theorem pq_even {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (hA : AST.OpenA n L pos) :
    ((AST.setP L pos).card + (AST.setM L pos).card) % 2 = 0 := by
  obtain ⟨⟨hLpos, hn4, hneven, hwtn, hpar⟩, hk1, hq1⟩ := hA
  have h1 := LQ92Aux.wt_mod2 L Finset.univ
  have h2 : (Finset.univ.filter (fun C => L C % 2 = 1)) = AST.setP L pos ∪ AST.setM L pos := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, AST.setP, AST.setM, AST.IsP, AST.IsM]
    cases hpc : pos C <;> simp
  have h3 : Disjoint (AST.setP L pos) (AST.setM L pos) := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    simp only [AST.setP, AST.setM, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP, AST.IsM] at h1 h2
    rw [h1.1] at h2
    exact absurd h2.1 (by decide)
  rw [h2, Finset.card_union_of_disjoint h3] at h1
  unfold AST.wt at hwtn
  rw [hwtn] at h1
  omega

/-- The weight left outside a set of weight `n - 1` is one cycle of length one or nothing. -/
theorem out_one {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (hA : AST.OpenA n L pos) {S : Finset (Fin t)}
    (hw : AST.wt L S = 2 * (n / 2) - 1) : ∑ x ∈ Finset.univ \ S, L x = 1 := by
  obtain ⟨⟨hLpos, hn4, hneven, hwtn, hpar⟩, hk1, hq1⟩ := hA
  have hsplit := Finset.sum_sdiff (f := L) (Finset.subset_univ S)
  unfold AST.wt at hw hwtn
  omega

theorem out_le {L : Fin t → ℕ} {S : Finset (Fin t)} (h1 : ∑ x ∈ Finset.univ \ S, L x = 1) {C : Fin t} (hC : C ∉ S) :
    L C ≤ 1 := by
  rw [← h1]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hC⟩)

theorem out_two {L : Fin t → ℕ} {S : Finset (Fin t)} (h1 : ∑ x ∈ Finset.univ \ S, L x = 1) (hL : ∀ C, 0 < L C)
    {C D : Fin t} (hC : C ∉ S) (hD : D ∉ S) : C = D := by
  by_contra hne
  have hsub : ({C, D} : Finset (Fin t)) ⊆ Finset.univ \ S := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hC⟩
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hD⟩
  have := Finset.sum_le_sum_of_subset (f := L) hsub
  rw [Finset.sum_pair hne, h1] at this
  have := hL C
  have := hL D
  omega

/-- Spin clauses are automatic (1.3): a left set of weight `n - 1` leaves `N` empty and `M` one cycle of length one. -/
theorem spin_left {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (hA : AST.OpenA n L pos) {S : Finset (Fin t)}
    (hS : S ⊆ AST.setP L pos ∪ AST.setE L pos) (hw : AST.wt L S = 2 * (n / 2) - 1) :
    AST.setN L pos = ∅ ∧ ∃ C₀, AST.setM L pos = {C₀} ∧ L C₀ = 1 := by
  have h1 := out_one hA hw
  have hL := hA.1.1
  have hq1 := hA.2.2
  have hnotS : ∀ C, (C ∈ AST.setM L pos ∨ C ∈ AST.setN L pos) → C ∉ S := by
    intro C hC hCS
    have := hS hCS
    simp only [Finset.mem_union, AST.setP, AST.setE, AST.setM, AST.setN, Finset.mem_filter, Finset.mem_univ, true_and,
      AST.IsP, AST.IsE, AST.IsM, AST.IsN] at this hC
    rcases hC with h | h <;> rcases this with h' | h' <;> exact absurd (h.1.symm.trans h'.1) (by decide)
  refine ⟨?_, ?_⟩
  · by_contra hne
    obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hle := out_le h1 (hnotS C (Or.inr hC))
    simp only [AST.setN, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsN] at hC
    have := hL C
    omega
  · obtain ⟨C₀, hC₀⟩ := Finset.card_pos.1 (by omega : 0 < (AST.setM L pos).card)
    refine ⟨C₀, ?_, ?_⟩
    · apply Finset.eq_singleton_iff_unique_mem.2
      exact ⟨hC₀, fun C hC => out_two h1 hL (hnotS C (Or.inl hC)) (hnotS C₀ (Or.inl hC₀))⟩
    · have := out_le h1 (hnotS C₀ (Or.inl hC₀))
      have := hL C₀
      omega

theorem spin_right {n : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (hA : AST.OpenA n L pos) {S : Finset (Fin t)}
    (hS : S ⊆ AST.setM L pos ∪ AST.setE L pos) (hw : AST.wt L S = 2 * (n / 2) - 1) :
    AST.setN L pos = ∅ ∧ ∃ C₀, AST.setP L pos = {C₀} ∧ L C₀ = 1 := by
  have h1 := out_one hA hw
  have hL := hA.1.1
  have hpar := hA.1.2.2.2.2
  have hpq := pq_even hA
  have hnotS : ∀ C, (C ∈ AST.setP L pos ∨ C ∈ AST.setN L pos) → C ∉ S := by
    intro C hC hCS
    have := hS hCS
    simp only [Finset.mem_union, AST.setP, AST.setE, AST.setM, AST.setN, Finset.mem_filter, Finset.mem_univ, true_and,
      AST.IsP, AST.IsE, AST.IsM, AST.IsN] at this hC
    rcases hC with h | h <;> rcases this with h' | h'
    · exact absurd (h.1.symm.trans h'.1) (by decide)
    · exact absurd h'.2 (by omega)
    · exact absurd h'.2 (by omega)
    · exact absurd (h.1.symm.trans h'.1) (by decide)
  have hN : AST.setN L pos = ∅ := by
    by_contra hne
    obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hle := out_le h1 (hnotS C (Or.inr hC))
    simp only [AST.setN, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsN] at hC
    have := hL C
    omega
  refine ⟨hN, ?_⟩
  have hp1 : 0 < (AST.setP L pos).card := by
    rw [hN, Finset.card_empty] at hpar
    omega
  obtain ⟨C₀, hC₀⟩ := Finset.card_pos.1 hp1
  refine ⟨C₀, ?_, ?_⟩
  · apply Finset.eq_singleton_iff_unique_mem.2
    exact ⟨hC₀, fun C hC => out_two h1 hL (hnotS C (Or.inl hC)) (hnotS C₀ (Or.inl hC₀))⟩
  · have := out_le h1 (hnotS C₀ (Or.inl hC₀))
    have := hL C₀
    omega

end Kit

end LQ92PC
namespace LQ92PC

open AST
open Classical

section Add

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- Kind of a valid vertex: its primary set lies in `P ∪ E` unless it is right, in `M ∪ E` unless it is left, in `E` if a block. -/
theorem prim_PE {v : AV t (n / 2)} (hv : AST.ValidVertex n L pos v) (h : AST.hi v ≠ n / 2 + 1) :
    AST.prim v ⊆ AST.setP L pos ∪ AST.setE L pos := by
  by_cases h0 : AST.lo v = 0
  · exact (hv.2.2.1 h0).1
  · have hI := hv.1
    unfold AST.IsInterval at hI
    have hb := (hv.2.2.2.2.1 (by unfold AST.IsBlock; omega)).1
    exact hb.trans Finset.subset_union_right

theorem prim_ME {v : AV t (n / 2)} (hv : AST.ValidVertex n L pos v) (h : AST.lo v ≠ 0) :
    AST.prim v ⊆ AST.setM L pos ∪ AST.setE L pos := by
  by_cases h0 : AST.hi v = n / 2 + 1
  · exact (hv.2.2.2.1 h0).1
  · have hI := hv.1
    unfold AST.IsInterval at hI
    have hb := (hv.2.2.2.2.1 (by unfold AST.IsBlock; omega)).1
    exact hb.trans Finset.subset_union_right

theorem prim_E {v : AV t (n / 2)} (hv : AST.ValidVertex n L pos v) (h0 : AST.lo v ≠ 0) (h : AST.hi v ≠ n / 2 + 1) :
    AST.prim v ⊆ AST.setE L pos := by
  have hI := hv.1
  unfold AST.IsInterval at hI
  exact (hv.2.2.2.2.1 (by unfold AST.IsBlock; omega)).1

theorem PE_disj {C : Fin t} (h1 : C ∈ AST.setP L pos) (h2 : C ∈ AST.setE L pos) : False := by
  simp only [AST.setP, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP, AST.IsE] at h1 h2
  omega

theorem ME_disj {C : Fin t} (h1 : C ∈ AST.setM L pos) (h2 : C ∈ AST.setE L pos) : False := by
  simp only [AST.setM, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsM, AST.IsE] at h1 h2
  rw [h1.1] at h2
  exact absurd h2.1 (by decide)

theorem PM_disj {C : Fin t} (h1 : C ∈ AST.setP L pos) (h2 : C ∈ AST.setM L pos) : False := by
  simp only [AST.setM, AST.setP, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsM, AST.IsP] at h1 h2
  rw [h1.1] at h2
  exact absurd h2.1 (by decide)

theorem of_mem_filter_pred {α : Type*} {p : α → Prop} {inst : DecidablePred p} {S : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p inst S) : p a := (Finset.mem_filter.1 h).2

/-- The recorded `X`-sign of a face vertex at a cycle of `P` is a member of the left chain. -/
theorem fX_P {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {x : AV t (n / 2)} (hx : x ∈ F)
    {C : Fin t} (hCP : C ∈ AST.setP L pos) (hC : AST.fX x C ≠ none) : ∃ j, AST.fX x C = cL.mem j C := by
  have hval := (Finset.mem_filter.1 (LQ92Red.of_mem_filter' hF)).2.1 x hx
  have hpc := of_mem_filter_pred hF x hx
  have hCd : C ∈ AST.dom (AST.fX x) := LQ92Aux.mem_dom.2 hC
  by_cases h0 : AST.lo x = 0
  · obtain ⟨j, hj⟩ := hpc.1 h0
    refine ⟨j, ?_⟩
    rw [hj]
    simp only [AST.restr]
    rw [if_pos hCP]
  · exfalso
    by_cases h1 : AST.hi x = n / 2 + 1
    · rw [(hval.2.2.2.1 h1).2.1] at hCd
      simp at hCd
    · have hI := hval.1
      unfold AST.IsInterval at hI
      have hb := hval.2.2.2.2.1 (by unfold AST.IsBlock; omega)
      rw [hb.2.1] at hCd
      exact PE_disj hCP (hb.1 hCd)

theorem fY_M {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {x : AV t (n / 2)} (hx : x ∈ F)
    {C : Fin t} (hCM : C ∈ AST.setM L pos) (hC : AST.fY x C ≠ none) : ∃ j, AST.fY x C = cR.mem j C := by
  have hval := (Finset.mem_filter.1 (LQ92Red.of_mem_filter' hF)).2.1 x hx
  have hpc := of_mem_filter_pred hF x hx
  have hCd : C ∈ AST.dom (AST.fY x) := LQ92Aux.mem_dom.2 hC
  by_cases h1 : AST.hi x = n / 2 + 1
  · obtain ⟨j, hj⟩ := hpc.2.1 h1
    refine ⟨j, ?_⟩
    rw [hj]
    simp only [AST.restr]
    rw [if_pos hCM]
  · exfalso
    by_cases h0 : AST.lo x = 0
    · rw [(hval.2.2.1 h0).2.2] at hCd
      simp at hCd
    · have hI := hval.1
      unfold AST.IsInterval at hI
      have hb := hval.2.2.2.2.1 (by unfold AST.IsBlock; omega)
      rw [hb.2.2] at hCd
      exact ME_disj hCM (hb.1 hCd)

/-- The new vertex of the split lemma (step 9), from its interval, primary set and the two sign sources. -/
noncomputable def newV (α β : ℕ) (hα : α < n / 2 + 2) (hβ : β < n / 2 + 2) (SJ : Finset (Fin t))
    (σL σR : Fin t → Option Bool) (gX gY : Fin t → Bool) : AV t (n / 2) :=
  (⟨α, hα⟩, ⟨β, hβ⟩, SJ,
    fun C => if C ∈ SJ ∧ β ≠ n / 2 + 1 then (if C ∈ AST.setP L pos then σL C else some (gX C)) else none,
    fun C => if C ∈ SJ ∧ α ≠ 0 then (if C ∈ AST.setM L pos then σR C else some (gY C)) else none)

end Add

end LQ92PC
namespace LQ92PC

open AST
open Classical

section Add2

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- A node with interval `[a, b]`, primary set `S` and children `K` (strictly separated, inside
`[a, b]`, with primary sets inside `S`), such that every face vertex contains the node, lies under a child, or is disjoint from it;
a new interval `[α, β]` properly inside `[a, b]`, holding an own cell `c` of the node, that adopts or avoids every child; a set `A` of
residual cycles of the right kind; sign sources for its footprints; the weight condition. Then the new vertex extends the face
inside the piece. -/
theorem add_vertex (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    (a b : ℕ) (S : Finset (Fin t)) (K : Finset (AV t (n / 2)))
    (hb : b ≤ n / 2 + 1) (hK : K ⊆ F)
    (hKin : ∀ k ∈ K, AST.Sub a b (AST.lo k) (AST.hi k) ∧ AST.prim k ⊆ S)
    (hcls : ∀ x ∈ F, (AST.Sub (AST.lo x) (AST.hi x) a b ∧ S ⊆ AST.prim x) ∨
      (∃ k ∈ K, AST.Sub (AST.lo k) (AST.hi k) (AST.lo x) (AST.hi x) ∧ AST.prim x ⊆ AST.prim k) ∨
      (AST.Perp (AST.lo x) (AST.hi x) a b ∧ Disjoint (AST.prim x) S))
    (α β : ℕ) (hα : a ≤ α) (hαβ : α < β) (hβ : β ≤ b) (hne : (α, β) ≠ (a, b))
    (c : ℕ) (hc1 : α ≤ c) (hc2 : c < β) (hc3 : ∀ k ∈ K, ¬ (AST.lo k ≤ c ∧ c < AST.hi k))
    (hadopt : ∀ k ∈ K, AST.Sub α β (AST.lo k) (AST.hi k) ∨ AST.Perp (AST.lo k) (AST.hi k) α β)
    (A : Finset (Fin t)) (hAS : A ⊆ S) (hAK : ∀ k ∈ K, Disjoint A (AST.prim k))
    (hAL : α = 0 → A ⊆ AST.setP L pos ∪ AST.setE L pos)
    (hAR : β = n / 2 + 1 → A ⊆ AST.setM L pos ∪ AST.setE L pos)
    (hAB : α ≠ 0 → β ≠ n / 2 + 1 → A ⊆ AST.setE L pos)
    (σL σR : Fin t → Option Bool)
    (hσL : α = 0 → σL ∈ Set.range cL.mem ∧
      AST.dom σL = (A ∪ (K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k))).biUnion AST.prim) ∩ AST.setP L pos)
    (hσR : β = n / 2 + 1 → σR ∈ Set.range cR.mem ∧
      AST.dom σR = (A ∪ (K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k))).biUnion AST.prim) ∩ AST.setM L pos)
    (hw : AST.wt L (A ∪ (K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k))).biUnion AST.prim) = AST.cap (n / 2) α β) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  have hpc := of_mem_filter_pred hF
  set Kad := K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k)) with hKad
  set SJ := A ∪ Kad.biUnion AST.prim with hSJ
  have hKv : ∀ k ∈ K, AST.ValidVertex n L pos k := fun k hk => hval k (hK hk)
  have hKlt : ∀ k ∈ K, AST.lo k < AST.hi k := fun k hk => (hKv k hk).1.1
  have hnotfull : ¬ (α = 0 ∧ β = n / 2 + 1) := by
    rintro ⟨h1, h2⟩
    exact hne (by rw [show a = α by omega, show b = β by omega])
  -- the primary set lies in S and is a disjoint union
  have hSJS : SJ ⊆ S := by
    intro C hC
    rcases Finset.mem_union.1 hC with h | h
    · exact hAS h
    · obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 h
      exact (hKin k (Finset.mem_filter.1 hk).1).2 hCk
  -- kinds of the primary set
  have hSJL : β ≠ n / 2 + 1 → α = 0 → SJ ⊆ AST.setP L pos ∪ AST.setE L pos := by
    intro hbm h0 C hC
    rcases Finset.mem_union.1 hC with h | h
    · exact hAL h0 h
    · obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 h
      obtain ⟨hkK, hks⟩ := Finset.mem_filter.1 hk
      unfold AST.Sub at hks
      exact prim_PE (hKv k hkK) (by omega) hCk
  have hSJR : α ≠ 0 → β = n / 2 + 1 → SJ ⊆ AST.setM L pos ∪ AST.setE L pos := by
    intro h0 hbm C hC
    rcases Finset.mem_union.1 hC with h | h
    · exact hAR hbm h
    · obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 h
      obtain ⟨hkK, hks⟩ := Finset.mem_filter.1 hk
      unfold AST.Sub at hks
      exact prim_ME (hKv k hkK) (by omega) hCk
  have hSJB : α ≠ 0 → β ≠ n / 2 + 1 → SJ ⊆ AST.setE L pos := by
    intro h0 hbm C hC
    rcases Finset.mem_union.1 hC with h | h
    · exact hAB h0 hbm h
    · obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 h
      obtain ⟨hkK, hks⟩ := Finset.mem_filter.1 hk
      unfold AST.Sub at hks
      exact prim_E (hKv k hkK) (by omega) (by omega) hCk
  have hSJnotPE : β ≠ n / 2 + 1 → SJ ⊆ AST.setP L pos ∪ AST.setE L pos := by
    intro hbm
    by_cases h0 : α = 0
    · exact hSJL hbm h0
    · exact (hSJB h0 hbm).trans Finset.subset_union_right
  have hSJnotME : α ≠ 0 → SJ ⊆ AST.setM L pos ∪ AST.setE L pos := by
    intro h0
    by_cases hbm : β = n / 2 + 1
    · exact hSJR h0 hbm
    · exact (hSJB h0 hbm).trans Finset.subset_union_right
  let v : AV t (n / 2) := newV (L := L) (pos := pos) α β (by omega) (by omega) SJ σL σR gX gY
  have hlo : AST.lo v = α := rfl
  have hhi : AST.hi v = β := rfl
  have hprim : AST.prim v = SJ := rfl
  have hfX : ∀ C, AST.fX v C = if C ∈ SJ ∧ β ≠ n / 2 + 1 then (if C ∈ AST.setP L pos then σL C else some (gX C)) else none :=
    fun C => rfl
  have hfY : ∀ C, AST.fY v C = if C ∈ SJ ∧ α ≠ 0 then (if C ∈ AST.setM L pos then σR C else some (gY C)) else none :=
    fun C => rfl
  -- the domains
  have hdomX : β ≠ n / 2 + 1 → AST.dom (AST.fX v) = SJ := by
    intro hbm
    ext C
    rw [LQ92Aux.mem_dom, hfX]
    by_cases hC : C ∈ SJ
    · rw [if_pos ⟨hC, hbm⟩]
      by_cases hP : C ∈ AST.setP L pos
      · rw [if_pos hP]
        have h0 : α = 0 := by
          by_contra h0
          exact PE_disj hP (hSJB h0 hbm hC)
        have := (hσL h0).2
        have hm : C ∈ AST.dom σL := by rw [this]; exact Finset.mem_inter.2 ⟨hC, hP⟩
        exact ⟨fun _ => hC, fun _ => LQ92Aux.mem_dom.1 hm⟩
      · rw [if_neg hP]; simp [hC]
    · rw [if_neg (fun h => hC h.1)]; simp [hC]
  have hdomY : α ≠ 0 → AST.dom (AST.fY v) = SJ := by
    intro h0
    ext C
    rw [LQ92Aux.mem_dom, hfY]
    by_cases hC : C ∈ SJ
    · rw [if_pos ⟨hC, h0⟩]
      by_cases hM : C ∈ AST.setM L pos
      · rw [if_pos hM]
        have hbm : β = n / 2 + 1 := by
          by_contra hbm
          exact ME_disj hM (hSJB h0 hbm hC)
        have := (hσR hbm).2
        have hm : C ∈ AST.dom σR := by rw [this]; exact Finset.mem_inter.2 ⟨hC, hM⟩
        exact ⟨fun _ => hC, fun _ => LQ92Aux.mem_dom.1 hm⟩
      · rw [if_neg hM]; simp [hC]
    · rw [if_neg (fun h => hC h.1)]; simp [hC]
  have hdomX0 : β = n / 2 + 1 → AST.dom (AST.fX v) = ∅ := by
    intro hbm; ext C; rw [LQ92Aux.mem_dom, hfX, if_neg (fun h => h.2 hbm)]; simp
  have hdomY0 : α = 0 → AST.dom (AST.fY v) = ∅ := by
    intro h0; ext C; rw [LQ92Aux.mem_dom, hfY, if_neg (fun h => h.2 h0)]; simp
  -- validity
  have hvalid : AST.ValidVertex n L pos v := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold AST.IsInterval; rw [hlo, hhi]; omega
    · rw [hprim, hlo, hhi]; exact hw
    · intro h0
      rw [hlo] at h0
      have hbm : β ≠ n / 2 + 1 := fun h => hnotfull ⟨h0, h⟩
      exact ⟨hSJL hbm h0, hdomX hbm, hdomY0 h0⟩
    · intro hbm
      rw [hhi] at hbm
      have h0 : α ≠ 0 := fun h => hnotfull ⟨h, hbm⟩
      exact ⟨hSJR h0 hbm, hdomX0 hbm, hdomY h0⟩
    · intro hblk
      unfold AST.IsBlock at hblk
      rw [hlo, hhi] at hblk
      exact ⟨hSJB (by omega) (by omega), hdomX (by omega), hdomY (by omega)⟩
    · intro hsp
      unfold AST.IsLeftSpin at hsp
      rw [hlo, hhi] at hsp
      apply spin_left hA (hSJL (by omega) hsp.1)
      rw [hw, hsp.1, hsp.2]
      unfold AST.cap
      split_ifs with h <;> omega
    · intro hsp
      unfold AST.IsRightSpin at hsp
      rw [hlo, hhi] at hsp
      apply spin_right hA (hSJR (by omega) hsp.2)
      rw [hw, hsp.1, hsp.2]
      unfold AST.cap
      split_ifs with h <;> omega
  -- signs agree with every face vertex
  have hagX : ∀ x ∈ F, AST.Agree (AST.fX v) (AST.fX x) := by
    intro x hx C h1 h2
    rw [hfX] at h1 ⊢
    by_cases hc : C ∈ SJ ∧ β ≠ n / 2 + 1
    · rw [if_pos hc] at h1 ⊢
      rcases Finset.mem_union.1 (hSJnotPE hc.2 hc.1) with hP | hE
      · rw [if_pos hP] at h1 ⊢
        have h0 : α = 0 := by
          by_contra h0
          exact PE_disj hP (hSJB h0 hc.2 hc.1)
        obtain ⟨⟨i, hi⟩, -⟩ := hσL h0
        obtain ⟨j, hj⟩ := fX_P hF hx hP h2
        rw [← hi, hj]
        rw [← hi] at h1
        rw [hj] at h2
        exact chain_agree cL i j C h1 h2
      · have hnP : C ∉ AST.setP L pos := fun hP => PE_disj hP hE
        rw [if_neg hnP]
        exact ((hpc x hx).2.2.1 C hE h2).symm
    · rw [if_neg hc] at h1; exact absurd rfl h1
  have hagY : ∀ x ∈ F, AST.Agree (AST.fY v) (AST.fY x) := by
    intro x hx C h1 h2
    rw [hfY] at h1 ⊢
    by_cases hc : C ∈ SJ ∧ α ≠ 0
    · rw [if_pos hc] at h1 ⊢
      rcases Finset.mem_union.1 (hSJnotME hc.2 hc.1) with hM | hE
      · rw [if_pos hM] at h1 ⊢
        have hbm : β = n / 2 + 1 := by
          by_contra hbm
          exact ME_disj hM (hSJB hc.2 hbm hc.1)
        obtain ⟨⟨i, hi⟩, -⟩ := hσR hbm
        obtain ⟨j, hj⟩ := fY_M hF hx hM h2
        rw [← hi, hj]
        rw [← hi] at h1
        rw [hj] at h2
        exact chain_agree cR i j C h1 h2
      · have hnM : C ∉ AST.setM L pos := fun hM => ME_disj hM hE
        rw [if_neg hnM]
        exact ((hpc x hx).2.2.2 C hE h2).symm
    · rw [if_neg hc] at h1; exact absurd rfl h1
  -- compatibility with every face vertex
  have hne2 : α ≠ a ∨ β ≠ b := by
    by_contra h; push_neg at h; exact hne (by rw [h.1, h.2])
  have hcompv : ∀ x ∈ F, AST.Compatible v x := by
    intro x hx
    have hxlt := (hval x hx).1.1
    have hagx := hagX x hx
    have hagy := hagY x hx
    rcases hcls x hx with ⟨h1, h1s⟩ | ⟨k, hk, h1, hxk⟩ | ⟨h1, h1s⟩
    · simp only [AST.Sub] at h1
      refine ⟨?_, ?_, ?_, ?_, ?_, hagx, hagy⟩ <;>
        simp only [hlo, hhi, hprim, AST.Lam, AST.Sub, AST.Perp, ne_eq, Prod.mk.injEq]
      · omega
      · omega
      · intro h; exfalso; omega
      · intro _; exact hSJS.trans h1s
      · intro h; exfalso; omega
    · have hk3 : c < AST.lo k ∨ AST.hi k ≤ c := by
        by_contra h; push_neg at h; exact hc3 k hk ⟨h.1, h.2⟩
      have hklt := hKlt k hk
      simp only [AST.Sub] at h1
      rcases hadopt k hk with h2 | h2
      · have h2' := h2
        simp only [AST.Sub] at h2'
        refine ⟨?_, ?_, ?_, ?_, ?_, hagx, hagy⟩ <;>
          simp only [hlo, hhi, hprim, AST.Lam, AST.Sub, AST.Perp, ne_eq, Prod.mk.injEq]
        · omega
        · omega
        · intro h; exfalso; omega
        · intro h; exfalso; omega
        · intro _
          exact hxk.trans (fun C hC => Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, h2⟩, hC⟩))
      · have h2' := h2
        simp only [AST.Perp] at h2'
        have hdk : Disjoint SJ (AST.prim k) := by
          rw [hSJ, Finset.disjoint_union_left, Finset.disjoint_biUnion_left]
          refine ⟨hAK k hk, ?_⟩
          intro k' hk'
          obtain ⟨hk'K, hk's⟩ := Finset.mem_filter.1 hk'
          have hk'lt := hKlt k' hk'K
          simp only [AST.Sub] at hk's
          have hkk : k' ≠ k := by
            rintro rfl; omega
          apply (hcomp k' (hK hk'K) k (hK hk) hkk).2.2.1
          simp only [AST.Perp]; omega
        refine ⟨?_, ?_, ?_, ?_, ?_, hagx, hagy⟩ <;>
          simp only [hlo, hhi, hprim, AST.Lam, AST.Sub, AST.Perp, ne_eq, Prod.mk.injEq]
        · omega
        · omega
        · intro _; exact Disjoint.mono_right hxk hdk
        · intro h; exfalso; omega
        · intro h; exfalso; omega
    · simp only [AST.Perp] at h1
      refine ⟨?_, ?_, ?_, ?_, ?_, hagx, hagy⟩ <;>
        simp only [hlo, hhi, hprim, AST.Lam, AST.Sub, AST.Perp, ne_eq, Prod.mk.injEq]
      · omega
      · omega
      · intro _; exact Disjoint.mono_left hSJS h1s.symm
      · intro h; exfalso; omega
      · intro h; exfalso; omega
  -- the piece conditions of the new vertex
  have hpcv : (AST.IsLeft (AST.lo v) → AST.restr (AST.setP L pos) (AST.fX v) ∈ Set.range cL.mem) ∧
      (AST.IsRight (n / 2) (AST.hi v) → AST.restr (AST.setM L pos) (AST.fY v) ∈ Set.range cR.mem) ∧
      (∀ C ∈ AST.setE L pos, AST.fX v C ≠ none → AST.fX v C = some (gX C)) ∧
      (∀ C ∈ AST.setE L pos, AST.fY v C ≠ none → AST.fY v C = some (gY C)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      unfold AST.IsLeft at h0
      rw [hlo] at h0
      have hbm : β ≠ n / 2 + 1 := fun h => hnotfull ⟨h0, h⟩
      obtain ⟨hr, hd⟩ := hσL h0
      have he : AST.restr (AST.setP L pos) (AST.fX v) = σL := by
        funext C
        unfold AST.restr
        rw [hfX]
        by_cases hP : C ∈ AST.setP L pos
        · rw [if_pos hP]
          by_cases hC : C ∈ SJ
          · rw [if_pos ⟨hC, hbm⟩, if_pos hP]
          · rw [if_neg (fun h => hC h.1)]
            by_contra hne3
            have hm : C ∈ AST.dom σL := LQ92Aux.mem_dom.2 (Ne.symm hne3)
            rw [hd] at hm
            exact hC (Finset.mem_inter.1 hm).1
        · rw [if_neg hP]
          by_contra hne3
          have hm : C ∈ AST.dom σL := LQ92Aux.mem_dom.2 (Ne.symm hne3)
          rw [hd] at hm
          exact hP (Finset.mem_inter.1 hm).2
      rw [he]; exact hr
    · intro hbm
      unfold AST.IsRight at hbm
      rw [hhi] at hbm
      have h0 : α ≠ 0 := fun h => hnotfull ⟨h, hbm⟩
      obtain ⟨hr, hd⟩ := hσR hbm
      have he : AST.restr (AST.setM L pos) (AST.fY v) = σR := by
        funext C
        unfold AST.restr
        rw [hfY]
        by_cases hM : C ∈ AST.setM L pos
        · rw [if_pos hM]
          by_cases hC : C ∈ SJ
          · rw [if_pos ⟨hC, h0⟩, if_pos hM]
          · rw [if_neg (fun h => hC h.1)]
            by_contra hne3
            have hm : C ∈ AST.dom σR := LQ92Aux.mem_dom.2 (Ne.symm hne3)
            rw [hd] at hm
            exact hC (Finset.mem_inter.1 hm).1
        · rw [if_neg hM]
          by_contra hne3
          have hm : C ∈ AST.dom σR := LQ92Aux.mem_dom.2 (Ne.symm hne3)
          rw [hd] at hm
          exact hM (Finset.mem_inter.1 hm).2
      rw [he]; exact hr
    · intro C hE h
      rw [hfX] at h ⊢
      by_cases hc : C ∈ SJ ∧ β ≠ n / 2 + 1
      · rw [if_pos hc, if_neg (fun hP => PE_disj hP hE)]
      · rw [if_neg hc] at h; exact absurd rfl h
    · intro C hE h
      rw [hfY] at h ⊢
      by_cases hc : C ∈ SJ ∧ α ≠ 0
      · rw [if_pos hc, if_neg (fun hM => ME_disj hM hE)]
      · rw [if_neg hc] at h; exact absurd rfl h
  have hvF : v ∉ F := fun hv => (hcompv v hv).1 rfl
  refine ⟨v, hvF, ?_⟩
  apply LQ92Aux.mem_filter'
  · apply LQ92Aux.mem_filter' (Finset.mem_univ _)
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hvalid
      · exact hval y hy
    · intro y hy u hu hyu
      rcases Finset.mem_insert.1 hy with rfl | hy <;> rcases Finset.mem_insert.1 hu with rfl | hu
      · exact absurd rfl hyu
      · exact hcompv u hu
      · exact compat_symm (hcompv y hy)
      · exact hcomp y hy u hu hyu
  · intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hpcv
    · exact hpc y hy

end Add2

end LQ92PC
namespace LQ99

open AST
open Classical

section Cells

variable {t m : ℕ}

/-- Own cells of a node `[a, b]` with children `K`: the cells `[c, c + 1]` of `[a, b]` in no child (step 3 of the hand proof). -/
noncomputable def own (a b : ℕ) (K : Finset (AV t m)) : Finset ℕ :=
  (Finset.Ico a b).filter (fun c => ∀ k ∈ K, ¬ (AST.lo k ≤ c ∧ c < AST.hi k))

theorem mem_own {a b : ℕ} {K : Finset (AV t m)} {c : ℕ} :
    c ∈ own a b K ↔ (a ≤ c ∧ c < b) ∧ ∀ k ∈ K, ¬ (AST.lo k ≤ c ∧ c < AST.hi k) := by
  unfold own; rw [Finset.mem_filter, Finset.mem_Ico]

/-- Cell count of a cut `[α, β]` of a node that adopts or avoids every child. -/
theorem cnt (K : Finset (AV t m)) (a b α β : ℕ) (hαβ : α ≤ β)
    (hperp : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → AST.Perp (AST.lo k) (AST.hi k) (AST.lo k') (AST.hi k'))
    (hin : ∀ k ∈ K, a ≤ AST.lo k ∧ AST.hi k ≤ b) (haα : a ≤ α) (hβb : β ≤ b)
    (hα : ∀ k ∈ K, AST.hi k < α ∨ α ≤ AST.lo k) (hβ : ∀ k ∈ K, AST.hi k ≤ β ∨ β < AST.lo k) :
    β - α = ((own a b K).filter (fun c => α ≤ c ∧ c < β)).card +
      ∑ k ∈ K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k)), (AST.hi k - AST.lo k) := by
  set Kad := K.filter (fun k => AST.Sub α β (AST.lo k) (AST.hi k)) with hKad
  set O := (own a b K).filter (fun c => α ≤ c ∧ c < β) with hO
  have hdisj : (Kad : Set (AV t m)).PairwiseDisjoint (fun u => Finset.Ico (AST.lo u) (AST.hi u)) := by
    intro u hu u' hu' huu'
    have hp := hperp u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1 u' (Finset.mem_filter.1 (Finset.mem_coe.1 hu')).1 huu'
    unfold AST.Perp at hp
    show Disjoint (Finset.Ico (AST.lo u) (AST.hi u)) (Finset.Ico (AST.lo u') (AST.hi u'))
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_Ico] at hx hx'
    omega
  have hcard : (Kad.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u))).card = ∑ u ∈ Kad, (AST.hi u - AST.lo u) := by
    rw [Finset.card_biUnion hdisj]
    simp
  have hdj : Disjoint O (Kad.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u))) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    have h1 := (mem_own.1 (Finset.mem_filter.1 hc).1).2
    obtain ⟨k, hk, hck⟩ := Finset.mem_biUnion.1 hc'
    rw [Finset.mem_Ico] at hck
    exact h1 k (Finset.mem_filter.1 hk).1 hck
  have hunion : Finset.Ico α β = O ∪ Kad.biUnion (fun u => Finset.Ico (AST.lo u) (AST.hi u)) := by
    ext c
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_filter, mem_own, Finset.mem_biUnion]
    constructor
    · intro hc
      by_cases h : ∃ k ∈ K, AST.lo k ≤ c ∧ c < AST.hi k
      · obtain ⟨k, hk, h1, h2⟩ := h
        right
        refine ⟨k, Finset.mem_filter.2 ⟨hk, ?_⟩, Finset.mem_Ico.2 ⟨h1, h2⟩⟩
        unfold AST.Sub
        rcases hα k hk with h3 | h3 <;> rcases hβ k hk with h4 | h4 <;> omega
      · left
        push_neg at h
        exact ⟨⟨⟨by omega, by omega⟩, fun k hk h' => absurd h'.2 (not_lt.2 (h k hk h'.1))⟩, hc⟩
    · rintro (⟨-, h⟩ | ⟨k, hk, hck⟩)
      · exact h
      · rw [Finset.mem_Ico] at hck
        have := (Finset.mem_filter.1 hk).2
        unfold AST.Sub at this
        omega
  have := congrArg Finset.card hunion
  rw [Nat.card_Ico, Finset.card_union_of_disjoint hdj, hcard] at this
  exact this

theorem exists_cut (O : Finset ℕ) (h : ℕ) (hh : h < O.card) :
    ∃ β ∈ O, (O.filter (fun c => c < β)).card = h := by
  have hex : ∃ x, h + 1 ≤ (O.filter (fun c => c < x + 1)).card := by
    refine ⟨O.sup id, ?_⟩
    have e : O.filter (fun c => c < O.sup id + 1) = O := by
      apply Finset.filter_true_of_mem
      intro c hc
      have := Finset.le_sup (f := id) hc
      simp only [id] at this
      omega
    rw [e]; omega
  set β := Nat.find hex with hβdef
  have hβ : h + 1 ≤ (O.filter (fun c => c < β + 1)).card := Nat.find_spec hex
  have hlow : (O.filter (fun c => c < β)).card ≤ h := by
    rcases Nat.eq_zero_or_pos β with h0 | hpos
    · have e : O.filter (fun c => c < β) = ∅ := by
        apply Finset.filter_false_of_mem; intro c _; omega
      rw [e]; simp
    · have hm := Nat.find_min hex (show β - 1 < β by omega)
      push_neg at hm
      have e : β - 1 + 1 = β := by omega
      rw [e] at hm; omega
  have hsplit : O.filter (fun c => c < β + 1) = O.filter (fun c => c < β) ∪ O.filter (fun c => c = β) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hc : c = β
      · right; exact ⟨h1, hc⟩
      · left; exact ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  have hle := Finset.card_union_le (O.filter (fun c => c < β)) (O.filter (fun c => c = β))
  rw [← hsplit] at hle
  have h1 : (O.filter (fun c => c = β)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro x hx y hy
    rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
  have hβO : β ∈ O := by
    by_contra hn
    have e : O.filter (fun c => c = β) = ∅ := by
      apply Finset.filter_false_of_mem
      intro c hc hcb
      exact hn (hcb ▸ hc)
    rw [e, Finset.card_empty] at hle
    omega
  exact ⟨β, hβO, by omega⟩

theorem exists_cut_right (O : Finset ℕ) (h : ℕ) (hh : h < O.card) :
    ∃ γ ∈ O, (O.filter (fun c => γ + 1 ≤ c)).card = h := by
  obtain ⟨γ, hγ, hc⟩ := exists_cut O (O.card - 1 - h) (by omega)
  refine ⟨γ, hγ, ?_⟩
  have e1 : (O.filter (fun c => c < γ + 1)).card + (O.filter (fun c => ¬ c < γ + 1)).card = O.card := by
    have hu : O = O.filter (fun c => c < γ + 1) ∪ O.filter (fun c => ¬ c < γ + 1) := by
      ext c; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint (O.filter (fun c => c < γ + 1)) (O.filter (fun c => ¬ c < γ + 1)) := by
      rw [Finset.disjoint_left]; intro c h1 h2; exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    conv_rhs => rw [hu]
    rw [Finset.card_union_of_disjoint hd]
  have hsplit : O.filter (fun c => c < γ + 1) = insert γ (O.filter (fun c => c < γ)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hcg : c = γ
      · left; exact hcg
      · right; exact ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hγ, by omega⟩
      · exact ⟨h1, by omega⟩
  have hnot : γ ∉ O.filter (fun c => c < γ) := by simp
  rw [hsplit, Finset.card_insert_of_notMem hnot, hc] at e1
  have e2 : O.filter (fun c => ¬ c < γ + 1) = O.filter (fun c => γ + 1 ≤ c) := by
    ext c
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [e2] at e1
  omega

end Cells

section Moves

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- A node frame (steps 2-3 of the hand proof): interval `[a, b]`, primary set `S`, children `K` of the face `F`. -/
structure Frame (F : Finset (AV t (n / 2))) (a b : ℕ) (S : Finset (Fin t)) (K : Finset (AV t (n / 2))) : Prop where
  hab : a < b
  hb : b ≤ n / 2 + 1
  hK : K ⊆ F
  hKin : ∀ k ∈ K, AST.Sub a b (AST.lo k) (AST.hi k) ∧ AST.prim k ⊆ S
  hKperp : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → AST.Perp (AST.lo k) (AST.hi k) (AST.lo k') (AST.hi k')
  hcls : ∀ x ∈ F, (AST.Sub (AST.lo x) (AST.hi x) a b ∧ S ⊆ AST.prim x) ∨
      (∃ k ∈ K, AST.Sub (AST.lo k) (AST.hi k) (AST.lo x) (AST.hi x) ∧ AST.prim x ⊆ AST.prim k) ∨
      (AST.Perp (AST.lo x) (AST.hi x) a b ∧ Disjoint (AST.prim x) S)

/-- Weight of a new primary set: `A` plus the adopted children. -/
theorem wt_adopt {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {K : Finset (AV t (n / 2))} (hK : K ⊆ F)
    (hKperp : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → AST.Perp (AST.lo k) (AST.hi k) (AST.lo k') (AST.hi k'))
    (Kad : Finset (AV t (n / 2))) (hKad : Kad ⊆ K) (A : Finset (Fin t)) (hAK : ∀ k ∈ K, Disjoint A (AST.prim k)) :
    AST.wt L (A ∪ Kad.biUnion AST.prim) + (Kad.filter (fun k => AST.lo k = 0 ∨ AST.hi k = n / 2 + 1)).card =
      AST.wt L A + 2 * ∑ k ∈ Kad, (AST.hi k - AST.lo k) := by
  have hdisjK : (Kad : Set (AV t (n / 2))).PairwiseDisjoint AST.prim := by
    intro u hu w hw hne
    have hu' := hKad (Finset.mem_coe.1 hu)
    have hw' := hKad (Finset.mem_coe.1 hw)
    exact (hcomp u (hK hu') w (hK hw') hne).2.2.1 (hKperp u hu' w hw' hne)
  have hAU : Disjoint A (Kad.biUnion AST.prim) := by
    rw [Finset.disjoint_biUnion_right]
    intro k hk
    exact hAK k (hKad hk)
  unfold AST.wt
  rw [Finset.sum_union hAU, Finset.sum_biUnion hdisjK, Finset.card_filter, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hv := hval k (hK (hKad hk))
  have hw := hv.2.1
  unfold AST.wt at hw
  rw [hw]
  have hI := hv.1
  unfold AST.IsInterval at hI
  unfold AST.cap
  split_ifs <;> omega

/-- hand proof step 9 with `i = 1`: the new interval starts at the
left end `a` of the node and holds its first `h` own cells. -/
theorem moveL (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {a b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F a b S K)
    (h : ℕ) (h1 : 1 ≤ h) (hs : h < (own a b K).card)
    (A : Finset (Fin t)) (hAS : A ⊆ S) (hAK : ∀ k ∈ K, Disjoint A (AST.prim k))
    (hAL : a = 0 → A ⊆ AST.setP L pos ∪ AST.setE L pos) (hAB : a ≠ 0 → A ⊆ AST.setE L pos)
    (σL : Fin t → Option Bool)
    (hσL : a = 0 → σL ∈ Set.range cL.mem ∧
      AST.dom σL = (A ∪ (K.filter (fun k => AST.lo k = 0)).biUnion AST.prim) ∩ AST.setP L pos)
    (hw : AST.wt L A + (if a = 0 then 1 else 0) = 2 * h + (K.filter (fun k => AST.lo k = 0)).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  obtain ⟨β, hβO, hβc⟩ := exists_cut (own a b K) h hs
  have hβ' := mem_own.1 hβO
  have hab := fr.hab
  have hb := fr.hb
  have hin : ∀ k ∈ K, a ≤ AST.lo k ∧ AST.hi k ≤ b := fun k hk => (fr.hKin k hk).1
  have hlt : ∀ k ∈ K, AST.lo k < AST.hi k := fun k hk => (hval k (fr.hK hk)).1.1
  have hβK : ∀ k ∈ K, AST.hi k ≤ β ∨ β < AST.lo k := by
    intro k hk
    have := hβ'.2 k hk
    by_cases h' : AST.lo k ≤ β
    · left; by_contra h''; exact this ⟨h', by omega⟩
    · right; omega
  have hαK : ∀ k ∈ K, AST.hi k < a ∨ a ≤ AST.lo k := fun k hk => Or.inr (hin k hk).1
  have hfilt : (own a b K).filter (fun c => a ≤ c ∧ c < β) = (own a b K).filter (fun c => c < β) := by
    apply Finset.filter_congr
    intro c hc
    have := (mem_own.1 hc).1
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨this.1, h⟩
  have hcnt := cnt K a b a β (by omega) fr.hKperp hin le_rfl (by omega) hαK hβK
  rw [hfilt, hβc] at hcnt
  -- an own cell inside
  obtain ⟨c, hc⟩ : ((own a b K).filter (fun c => c < β)).Nonempty := by
    rw [← Finset.card_pos, hβc]; omega
  have hc' := Finset.mem_filter.1 hc
  have hcown := mem_own.1 hc'.1
  set Kad := K.filter (fun k => AST.Sub a β (AST.lo k) (AST.hi k)) with hKad
  have hKadK : Kad ⊆ K := Finset.filter_subset _ _
  have hfad : Kad.filter (fun k => AST.lo k = 0 ∨ AST.hi k = n / 2 + 1) = K.filter (fun k => AST.lo k = 0) := by
    ext k
    constructor
    · intro hk0
      obtain ⟨hk1, h4⟩ := Finset.mem_filter.1 hk0
      obtain ⟨hk, h23⟩ := Finset.mem_filter.1 hk1
      unfold AST.Sub at h23
      refine Finset.mem_filter.2 ⟨hk, ?_⟩
      rcases h4 with h4 | h4
      · exact h4
      · omega
    · intro hk0
      obtain ⟨hk, h0⟩ := Finset.mem_filter.1 hk0
      have := hin k hk
      rcases hβK k hk with h5 | h5
      · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hk, by unfold AST.Sub; omega⟩, Or.inl h0⟩
      · omega
  have hwa := wt_adopt hval hcomp fr.hK fr.hKperp Kad hKadK A hAK
  rw [hfad] at hwa
  have hdomeq : (A ∪ Kad.biUnion AST.prim) ∩ AST.setP L pos =
      (A ∪ (K.filter (fun k => AST.lo k = 0)).biUnion AST.prim) ∩ AST.setP L pos := by
    rw [hKad]
    ext C
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨h2 | ⟨k, ⟨hk, -⟩, hCk⟩, hP⟩
      · exact ⟨Or.inl h2, hP⟩
      · refine ⟨Or.inr ⟨k, ⟨hk, ?_⟩, hCk⟩, hP⟩
        by_contra h0
        rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval k (fr.hK hk)) h0 hCk) with h5 | h5
        · exact LQ92PC.PM_disj hP h5
        · exact LQ92PC.PE_disj hP h5
    · rintro ⟨h2 | ⟨k, ⟨hk, h0⟩, hCk⟩, hP⟩
      · exact ⟨Or.inl h2, hP⟩
      · have := hin k hk
        rcases hβK k hk with h5 | h5
        · exact ⟨Or.inr ⟨k, ⟨hk, by unfold AST.Sub; omega⟩, hCk⟩, hP⟩
        · omega
  have hw' : AST.wt L (A ∪ Kad.biUnion AST.prim) = AST.cap (n / 2) a β := by
    unfold AST.cap
    split_ifs at hw ⊢ <;> omega
  obtain ⟨v, hvF, hv⟩ := LQ92PC.add_vertex hA hF a b S K hb fr.hK fr.hKin fr.hcls a β le_rfl (by omega) (by omega)
    (by intro e; simp only [Prod.mk.injEq] at e; omega) c hcown.1.1 hc'.2 (fun k hk h' => hcown.2 k hk h')
    (fun k hk => by
      rcases hβK k hk with h5 | h5
      · left; unfold AST.Sub; exact ⟨(hin k hk).1, h5⟩
      · right; unfold AST.Perp; right; exact h5)
    A hAS hAK hAL (fun h' => absurd h' (by omega)) (fun h0 _ => hAB h0) σL σL
    (fun h0 => ⟨(hσL h0).1, (hσL h0).2.trans hdomeq.symm⟩) (fun h' => absurd h' (by omega)) hw'
  exact ⟨v, hvF, hv⟩

/-- the new interval ends at the right end `b` of the node and
holds its last `h` own cells. -/
theorem moveR (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {a b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F a b S K)
    (h : ℕ) (h1 : 1 ≤ h) (hs : h < (own a b K).card)
    (A : Finset (Fin t)) (hAS : A ⊆ S) (hAK : ∀ k ∈ K, Disjoint A (AST.prim k))
    (hAR : b = n / 2 + 1 → A ⊆ AST.setM L pos ∪ AST.setE L pos) (hAB : b ≠ n / 2 + 1 → A ⊆ AST.setE L pos)
    (σR : Fin t → Option Bool)
    (hσR : b = n / 2 + 1 → σR ∈ Set.range cR.mem ∧
      AST.dom σR = (A ∪ (K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim) ∩ AST.setM L pos)
    (hw : AST.wt L A + (if b = n / 2 + 1 then 1 else 0) = 2 * h + (K.filter (fun k => AST.hi k = n / 2 + 1)).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  obtain ⟨γ, hγO, hγc⟩ := exists_cut_right (own a b K) h hs
  have hγ' := mem_own.1 hγO
  have hab := fr.hab
  have hb := fr.hb
  have hin : ∀ k ∈ K, a ≤ AST.lo k ∧ AST.hi k ≤ b := fun k hk => (fr.hKin k hk).1
  have hαK : ∀ k ∈ K, AST.hi k < γ + 1 ∨ γ + 1 ≤ AST.lo k := by
    intro k hk
    have := hγ'.2 k hk
    by_cases h' : AST.lo k ≤ γ
    · left; by_contra h''; exact this ⟨h', by omega⟩
    · right; omega
  have hβK : ∀ k ∈ K, AST.hi k ≤ b ∨ b < AST.lo k := fun k hk => Or.inl (hin k hk).2
  have hfilt : (own a b K).filter (fun c => γ + 1 ≤ c ∧ c < b) = (own a b K).filter (fun c => γ + 1 ≤ c) := by
    apply Finset.filter_congr
    intro c hc
    have := (mem_own.1 hc).1
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, this.2⟩
  obtain ⟨c, hc⟩ : ((own a b K).filter (fun c => γ + 1 ≤ c)).Nonempty := by
    rw [← Finset.card_pos, hγc]; omega
  have hc' := Finset.mem_filter.1 hc
  have hcown := mem_own.1 hc'.1
  have hcnt := cnt K a b (γ + 1) b (by omega) fr.hKperp hin (by omega) le_rfl hαK hβK
  rw [hfilt, hγc] at hcnt
  set Kad := K.filter (fun k => AST.Sub (γ + 1) b (AST.lo k) (AST.hi k)) with hKad
  have hKadK : Kad ⊆ K := Finset.filter_subset _ _
  have hfad : Kad.filter (fun k => AST.lo k = 0 ∨ AST.hi k = n / 2 + 1) =
      K.filter (fun k => AST.hi k = n / 2 + 1) := by
    ext k
    constructor
    · intro hk0
      obtain ⟨hk1, h4⟩ := Finset.mem_filter.1 hk0
      obtain ⟨hk, h23⟩ := Finset.mem_filter.1 hk1
      unfold AST.Sub at h23
      refine Finset.mem_filter.2 ⟨hk, ?_⟩
      rcases h4 with h4 | h4
      · omega
      · exact h4
    · intro hk0
      obtain ⟨hk, h0⟩ := Finset.mem_filter.1 hk0
      have := hin k hk
      rcases hαK k hk with h5 | h5
      · omega
      · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hk, by unfold AST.Sub; omega⟩, Or.inr h0⟩
  have hwa := wt_adopt hval hcomp fr.hK fr.hKperp Kad hKadK A hAK
  rw [hfad] at hwa
  have hdomeq : (A ∪ Kad.biUnion AST.prim) ∩ AST.setM L pos =
      (A ∪ (K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim) ∩ AST.setM L pos := by
    rw [hKad]
    ext C
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨h2 | ⟨k, ⟨hk, -⟩, hCk⟩, hM⟩
      · exact ⟨Or.inl h2, hM⟩
      · refine ⟨Or.inr ⟨k, ⟨hk, ?_⟩, hCk⟩, hM⟩
        by_contra h0
        rcases Finset.mem_union.1 (LQ92PC.prim_PE (hval k (fr.hK hk)) h0 hCk) with h5 | h5
        · exact LQ92PC.PM_disj h5 hM
        · exact LQ92PC.ME_disj hM h5
    · rintro ⟨h2 | ⟨k, ⟨hk, h0⟩, hCk⟩, hM⟩
      · exact ⟨Or.inl h2, hM⟩
      · have := hin k hk
        rcases hαK k hk with h5 | h5
        · omega
        · exact ⟨Or.inr ⟨k, ⟨hk, by unfold AST.Sub; omega⟩, hCk⟩, hM⟩
  have hw' : AST.wt L (A ∪ Kad.biUnion AST.prim) = AST.cap (n / 2) (γ + 1) b := by
    unfold AST.cap
    split_ifs at hw ⊢ <;> omega
  obtain ⟨v, hvF, hv⟩ := LQ92PC.add_vertex hA hF a b S K hb fr.hK fr.hKin fr.hcls (γ + 1) b (by omega) (by omega)
    le_rfl (by intro e; simp only [Prod.mk.injEq] at e; omega) c hc'.2 hcown.1.2 (fun k hk h' => hcown.2 k hk h')
    (fun k hk => by
      rcases hαK k hk with h5 | h5
      · right; unfold AST.Perp; left; exact h5
      · left; unfold AST.Sub; exact ⟨h5, (hin k hk).2⟩)
    A hAS hAK (fun h' => absurd h' (by omega)) hAR (fun _ hb' => hAB hb') σR σR
    (fun h' => absurd h' (by omega)) (fun hb' => ⟨(hσR hb').1, (hσR hb').2.trans hdomeq.symm⟩) hw'
  exact ⟨v, hvF, hv⟩

end Moves

end LQ99
namespace LQ99

open AST
open Classical

section Frames

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- The frame of a vertex `v` of a face: its children are the maximal vertices strictly inside it. -/
theorem frameV {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {v : AV t (n / 2)} (hv : v ∈ F) :
    Frame F (AST.lo v) (AST.hi v) (AST.prim v) (LQ92Aux.maxOf (LQ92Aux.insideSet F v)) := by
  have hlt : ∀ u ∈ F, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  have hsubI : LQ92Aux.insideSet F v ⊆ F := Finset.filter_subset _ _
  have hI := (hval v hv).1
  unfold AST.IsInterval at hI
  refine ⟨hI.1, hI.2.1, ?_, ?_, ?_, ?_⟩
  · intro k hk; exact hsubI (Finset.mem_filter.1 hk).1
  · intro k hk
    obtain ⟨hkF, hkv, hks⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hk).1
    exact ⟨hks, (hcomp k hkF v hv hkv).2.2.2.1 hks⟩
  · intro k hk k' hk' hne
    exact LQ92Aux.maxOf_perp F _ hsubI hcomp k k' hk hk' hne
  · intro x hx
    by_cases hxv : x = v
    · subst hxv; left; exact ⟨⟨le_rfl, le_rfl⟩, Finset.Subset.refl _⟩
    · have hc := hcomp v hv x hx (Ne.symm hxv)
      rcases hc.2.1 with hp | hp | hp
      · right; right
        refine ⟨?_, (hc.2.2.1 hp).symm⟩
        unfold AST.Perp at hp ⊢; omega
      · right; left
        have hxin : x ∈ LQ92Aux.insideSet F v := Finset.mem_filter.2 ⟨hx, hxv, hp⟩
        obtain ⟨w, hw, hwx⟩ := LQ92Aux.exists_maxOf F _ hsubI hlt hcomp x hxin
        refine ⟨w, hw, hwx, ?_⟩
        by_cases hwx' : w = x
        · subst hwx'; exact Finset.Subset.refl _
        · exact (hcomp x hx w (hsubI (Finset.mem_filter.1 hw).1) (Ne.symm hwx')).2.2.2.1 hwx
      · left; exact ⟨hp, hc.2.2.2.1 hp⟩

/-- The frame of the root `[0, m + 1]`: its children are the maximal vertices of the face. -/
theorem frameR {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) :
    Frame F 0 (n / 2 + 1) Finset.univ (LQ92Aux.maxOf F) := by
  have hlt : ∀ u ∈ F, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  refine ⟨by omega, le_rfl, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro k hk
    have hI := (hval k (Finset.mem_filter.1 hk).1).1
    unfold AST.IsInterval at hI
    exact ⟨⟨Nat.zero_le _, hI.2.1⟩, Finset.subset_univ _⟩
  · intro k hk k' hk' hne
    exact LQ92Aux.maxOf_perp F F (Finset.Subset.refl _) hcomp k k' hk hk' hne
  · intro x hx
    right; left
    obtain ⟨w, hw, hwx⟩ := LQ92Aux.exists_maxOf F F (Finset.Subset.refl _) hlt hcomp x hx
    refine ⟨w, hw, hwx, ?_⟩
    by_cases hwx' : w = x
    · subst hwx'; exact Finset.Subset.refl _
    · exact (hcomp x hx w (Finset.mem_filter.1 hw).1 (Ne.symm hwx')).2.2.2.1 hwx

/-- The residual of a vertex is its primary set minus its children's primary sets (step 2.2). -/
theorem resid_eq {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {v : AV t (n / 2)} (_hv : v ∈ F) :
    LQ92Aux.residV F v = AST.prim v \ (LQ92Aux.maxOf (LQ92Aux.insideSet F v)).biUnion AST.prim := by
  have hlt : ∀ u ∈ F, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  have hsubI : LQ92Aux.insideSet F v ⊆ F := Finset.filter_subset _ _
  ext C
  unfold LQ92Aux.residV
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨w, hw, hCw⟩ => h2 ⟨w, (Finset.mem_filter.1 hw).1, hCw⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨u, hu, hCu⟩
    obtain ⟨w, hw, hwu⟩ := LQ92Aux.exists_maxOf F _ hsubI hlt hcomp u hu
    apply h2
    refine ⟨w, hw, ?_⟩
    by_cases hwu' : w = u
    · subst hwu'; exact hCu
    · exact (hcomp u (hsubI hu) w (hsubI (Finset.mem_filter.1 hw).1) (Ne.symm hwu')).2.2.2.1 hwu hCu

/-- `w(R) + 2(b - a) = 2 s + w(S) + [left child] + [right child]`. -/
theorem node_id {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {a b : ℕ} {S : Finset (Fin t)}
    {K : Finset (AV t (n / 2))} (fr : Frame F a b S K) :
    AST.wt L (S \ K.biUnion AST.prim) + 2 * (b - a) = 2 * (own a b K).card + AST.wt L S +
      (K.filter (fun k => AST.lo k = 0)).card + (K.filter (fun k => AST.hi k = n / 2 + 1)).card := by
  have hU : K.biUnion AST.prim ⊆ S := Finset.biUnion_subset.2 (fun k hk => (fr.hKin k hk).2)
  have h1 : AST.wt L (S \ K.biUnion AST.prim) + AST.wt L (K.biUnion AST.prim) = AST.wt L S := by
    unfold AST.wt; exact Finset.sum_sdiff hU
  have h2 := wt_adopt hval hcomp fr.hK fr.hKperp K (Finset.Subset.refl _) ∅
    (fun k _ => Finset.disjoint_empty_left _)
  rw [Finset.empty_union] at h2
  have hin : ∀ k ∈ K, a ≤ AST.lo k ∧ AST.hi k ≤ b := fun k hk => (fr.hKin k hk).1
  have h3 := cnt K a b a b (le_of_lt fr.hab) fr.hKperp hin le_rfl le_rfl
    (fun k hk => Or.inr (hin k hk).1) (fun k hk => Or.inl (hin k hk).2)
  have e1 : (own a b K).filter (fun c => a ≤ c ∧ c < b) = own a b K := by
    apply Finset.filter_true_of_mem; intro c hc; exact (mem_own.1 hc).1
  have e2 : K.filter (fun k => AST.Sub a b (AST.lo k) (AST.hi k)) = K := by
    apply Finset.filter_true_of_mem; intro k hk; exact (fr.hKin k hk).1
  rw [e1, e2] at h3
  have e3 : K.filter (fun k => AST.lo k = 0 ∨ AST.hi k = n / 2 + 1) =
      K.filter (fun k => AST.lo k = 0) ∪ K.filter (fun k => AST.hi k = n / 2 + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hd : Disjoint (K.filter (fun k => AST.lo k = 0)) (K.filter (fun k => AST.hi k = n / 2 + 1)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have hI := (hval k (fr.hK (Finset.mem_filter.1 h1).1)).1
    unfold AST.IsInterval at hI
    exact hI.2.2 ⟨(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
  rw [e3, Finset.card_union_of_disjoint hd] at h2
  unfold AST.wt at h1 h2 ⊢
  rw [Finset.sum_empty] at h2
  omega

theorem left_le_one {F : Finset (AV t (n / 2))} {a b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))}
    (fr : Frame F a b S K) : (K.filter (fun k => AST.lo k = 0)).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro x hx y hy
  by_contra hne
  have hp := fr.hKperp x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
  have h1 := (Finset.mem_filter.1 hx).2
  have h2 := (Finset.mem_filter.1 hy).2
  unfold AST.Perp at hp; omega

theorem right_le_one {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v) {a b : ℕ}
    {S : Finset (Fin t)} {K : Finset (AV t (n / 2))}
    (fr : Frame F a b S K) : (K.filter (fun k => AST.hi k = n / 2 + 1)).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro x hx y hy
  by_contra hne
  have hp := fr.hKperp x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
  have h1 := (Finset.mem_filter.1 hx).2
  have h2 := (Finset.mem_filter.1 hy).2
  have h3 := (hval x (fr.hK (Finset.mem_filter.1 hx).1)).1.1
  have h4 := (hval y (fr.hK (Finset.mem_filter.1 hy).1)).1.1
  unfold AST.Perp at hp; omega

end Frames

section Chains

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem dom_mono {S : Finset (Fin t)} (c : AST.MaxChainOn S) {i j : Fin ((S.card + 1) / 2)} (h : i ≤ j) :
    AST.dom (c.mem i) ⊆ AST.dom (c.mem j) := by
  intro C hC
  rw [LQ92Aux.mem_dom] at hC ⊢
  rw [c.mono i j h C hC]; exact hC

/-- The chain member with domain size `2 j + 1`, indexed by a natural number (undefined everywhere past the chain). -/
noncomputable def memN {S : Finset (Fin t)} (c : AST.MaxChainOn S) (j : ℕ) : Fin t → Option Bool :=
  if h : j < (S.card + 1) / 2 then c.mem ⟨j, h⟩ else fun _ => none

theorem memN_eq {S : Finset (Fin t)} (c : AST.MaxChainOn S) {j : ℕ} (h : j < (S.card + 1) / 2) :
    memN c j = c.mem ⟨j, h⟩ := by
  unfold memN; rw [dif_pos h]

theorem memN_range {S : Finset (Fin t)} (c : AST.MaxChainOn S) {j : ℕ} (h : j < (S.card + 1) / 2) :
    memN c j ∈ Set.range c.mem := ⟨⟨j, h⟩, (memN_eq c h).symm⟩

theorem card_memN {S : Finset (Fin t)} (c : AST.MaxChainOn S) {j : ℕ} (h : j < (S.card + 1) / 2) :
    (AST.dom (memN c j)).card = 2 * j + 1 := by
  rw [memN_eq c h]; exact c.card_dom _

theorem memN_sub {S : Finset (Fin t)} (c : AST.MaxChainOn S) (j : ℕ) : AST.dom (memN c j) ⊆ S := by
  unfold memN
  split_ifs with h
  · exact c.dom_sub _
  · intro C hC; rw [LQ92Aux.mem_dom] at hC; exact absurd rfl hC

theorem memN_mono {S : Finset (Fin t)} (c : AST.MaxChainOn S) {i j : ℕ} (hij : i ≤ j) (hj : j < (S.card + 1) / 2) :
    AST.dom (memN c i) ⊆ AST.dom (memN c j) := by
  rw [memN_eq c (lt_of_le_of_lt hij hj), memN_eq c hj]
  exact dom_mono c (Fin.mk_le_mk.2 hij)

theorem mem_eq_memN {S : Finset (Fin t)} (c : AST.MaxChainOn S) (i : Fin ((S.card + 1) / 2)) :
    c.mem i = memN c i.val := (memN_eq c i.isLt).symm

theorem card_le_wt (hL : ∀ C, 0 < L C) (A : Finset (Fin t)) : A.card ≤ AST.wt L A := by
  unfold AST.wt; rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum (fun C _ => hL C)

theorem wt_odd_mod2 {A : Finset (Fin t)} (hA : ∀ C ∈ A, L C % 2 = 1) : AST.wt L A % 2 = A.card % 2 := by
  unfold AST.wt; rw [LQ92Aux.wt_mod2, Finset.filter_true_of_mem hA]

theorem P_odd {C : Fin t} (h : C ∈ AST.setP L pos) : L C % 2 = 1 := by
  simp only [AST.setP, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP] at h; exact h.2

theorem M_odd {C : Fin t} (h : C ∈ AST.setM L pos) : L C % 2 = 1 := by
  simp only [AST.setM, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsM] at h; exact h.2

theorem E_even {C : Fin t} (h : C ∈ AST.setE L pos) : L C % 2 = 0 := by
  simp only [AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsE] at h; exact h.2

/-- The `P`-part of a left vertex of a face of the piece is a member of the left chain. -/
theorem left_part {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {x : AV t (n / 2)} (hx : x ∈ F)
    (h0 : AST.lo x = 0) : ∃ i, AST.dom (cL.mem i) = AST.prim x ∩ AST.setP L pos := by
  have hFa := LQ92Red.of_mem_filter' hF
  have hval := (Finset.mem_filter.1 hFa).2.1 x hx
  obtain ⟨i, hi⟩ := (LQ92PC.of_mem_filter_pred hF x hx).1 h0
  refine ⟨i, ?_⟩
  rw [hi, LQ92Aux.dom_restr, (hval.2.2.1 h0).2.1, Finset.inter_comm]

theorem right_part {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {x : AV t (n / 2)} (hx : x ∈ F)
    (h0 : AST.hi x = n / 2 + 1) : ∃ i, AST.dom (cR.mem i) = AST.prim x ∩ AST.setM L pos := by
  have hFa := LQ92Red.of_mem_filter' hF
  have hval := (Finset.mem_filter.1 hFa).2.1 x hx
  obtain ⟨i, hi⟩ := (LQ92PC.of_mem_filter_pred hF x hx).2.1 h0
  refine ⟨i, ?_⟩
  rw [hi, LQ92Aux.dom_restr, (hval.2.2.2.1 h0).2.2, Finset.inter_comm]

/-- The `P`-part held by the children of a node: nothing (no left child) or the left child's chain member. -/
theorem Dl_cases {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {a b : ℕ} {S : Finset (Fin t)}
    {K : Finset (AV t (n / 2))} (fr : Frame F a b S K) :
    (K.filter (fun k => AST.lo k = 0) = ∅) ∨
    ∃ k ∈ K, AST.lo k = 0 ∧ K.filter (fun k => AST.lo k = 0) = {k} ∧
      ∃ i, AST.dom (cL.mem i) = AST.prim k ∩ AST.setP L pos := by
  rcases (K.filter (fun k => AST.lo k = 0)).eq_empty_or_nonempty with he | ⟨k, hk⟩
  · exact Or.inl he
  · right
    obtain ⟨hkK, h0⟩ := Finset.mem_filter.1 hk
    refine ⟨k, hkK, h0, ?_, left_part hF (fr.hK hkK) h0⟩
    apply Finset.eq_singleton_iff_unique_mem.2
    refine ⟨hk, fun x hx => ?_⟩
    exact Finset.card_le_one.1 (left_le_one fr) x hx k hk

theorem Dr_cases {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) {a b : ℕ} {S : Finset (Fin t)}
    {K : Finset (AV t (n / 2))} (fr : Frame F a b S K) :
    (K.filter (fun k => AST.hi k = n / 2 + 1) = ∅) ∨
    ∃ k ∈ K, AST.hi k = n / 2 + 1 ∧ K.filter (fun k => AST.hi k = n / 2 + 1) = {k} ∧
      ∃ i, AST.dom (cR.mem i) = AST.prim k ∩ AST.setM L pos := by
  have hFa := LQ92Red.of_mem_filter' hF
  have hval := (Finset.mem_filter.1 hFa).2.1
  rcases (K.filter (fun k => AST.hi k = n / 2 + 1)).eq_empty_or_nonempty with he | ⟨k, hk⟩
  · exact Or.inl he
  · right
    obtain ⟨hkK, h0⟩ := Finset.mem_filter.1 hk
    refine ⟨k, hkK, h0, ?_, right_part hF (fr.hK hkK) h0⟩
    apply Finset.eq_singleton_iff_unique_mem.2
    refine ⟨hk, fun x hx => ?_⟩
    exact Finset.card_le_one.1 (right_le_one hval fr) x hx k hk

end Chains

end LQ99
namespace LQ99

open AST
open Classical

section NodeMoves

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- hand proof 10.3, 11.1: -/
theorem moveLam (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F 0 b S K)
    (j : ℕ) (hj : j < ((AST.setP L pos).card + 1) / 2)
    (hjD : (((K.filter (fun k => AST.lo k = 0)).biUnion AST.prim ∩ AST.setP L pos).card + 1) / 2 = j)
    (hjS : AST.dom (memN cL j) ⊆ S)
    (hroom : AST.wt L (AST.dom (memN cL j) \ ((K.filter (fun k => AST.lo k = 0)).biUnion AST.prim ∩ AST.setP L pos))
      + 1 < 2 * (own 0 b K).card + (K.filter (fun k => AST.lo k = 0)).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  obtain ⟨D, hD⟩ : ∃ D, D = (K.filter (fun k => AST.lo k = 0)).biUnion AST.prim ∩ AST.setP L pos := ⟨_, rfl⟩
  rw [← hD] at hjD hroom
  have hjP : AST.dom (memN cL j) ⊆ AST.setP L pos := memN_sub cL j
  have hDfacts : D ⊆ AST.dom (memN cL j) ∧ D.card % 2 = (K.filter (fun k => AST.lo k = 0)).card := by
    rcases Dl_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · have hD0 : D = ∅ := by rw [hD, he]; simp
      rw [hD0, he]; simp
    · have hDk : D = AST.dom (cL.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
      have hci := cL.card_dom i
      rw [hDk, hci] at hjD
      refine ⟨?_, ?_⟩
      · rw [hDk, mem_eq_memN]; exact memN_mono cL (by omega) hj
      · rw [hks, hDk, hci, Finset.card_singleton]; omega
  have hsL := left_le_one fr
  obtain ⟨A, hAdef⟩ : ∃ A, A = AST.dom (memN cL j) \ D := ⟨_, rfl⟩
  rw [← hAdef] at hroom
  have hAP : A ⊆ AST.setP L pos := by rw [hAdef]; exact Finset.sdiff_subset.trans hjP
  have hcardA : A.card + D.card = 2 * j + 1 := by
    rw [hAdef, Finset.card_sdiff_add_card_eq_card hDfacts.1, card_memN cL hj]
  have hwmod := wt_odd_mod2 (L := L) (A := A) (fun C hC => P_odd (pos := pos) (hAP hC))
  have hwge := card_le_wt hA.1.1 A
  have hD2 := hDfacts.2
  have hAS : A ⊆ S := by rw [hAdef]; exact Finset.sdiff_subset.trans hjS
  have hAK : ∀ k ∈ K, Disjoint A (AST.prim k) := by
    intro k hk
    rw [Finset.disjoint_left]
    intro C hCA hCk
    have hCP := hAP hCA
    by_cases h0 : AST.lo k = 0
    · have hCD : C ∈ D := by
        rw [hD]; exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, h0⟩, hCk⟩, hCP⟩
      rw [hAdef] at hCA
      exact (Finset.mem_sdiff.1 hCA).2 hCD
    · rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval k (fr.hK hk)) h0 hCk) with h5 | h5
      · exact LQ92PC.PM_disj hCP h5
      · exact LQ92PC.PE_disj hCP h5
  have hdom : AST.dom (memN cL j) = (A ∪ (K.filter (fun k => AST.lo k = 0)).biUnion AST.prim) ∩ AST.setP L pos := by
    ext C
    rw [Finset.mem_inter, Finset.mem_union]
    constructor
    · intro hC
      refine ⟨?_, hjP hC⟩
      by_cases hCD : C ∈ D
      · right; rw [hD] at hCD; exact (Finset.mem_inter.1 hCD).1
      · left; rw [hAdef]; exact Finset.mem_sdiff.2 ⟨hC, hCD⟩
    · rintro ⟨hC | hC, hCP⟩
      · rw [hAdef] at hC; exact (Finset.mem_sdiff.1 hC).1
      · apply hDfacts.1; rw [hD]; exact Finset.mem_inter.2 ⟨hC, hCP⟩
  apply moveL hA hF fr ((AST.wt L A + 1 - (K.filter (fun k => AST.lo k = 0)).card) / 2) (by omega) (by omega) A hAS hAK
    (fun _ => hAP.trans Finset.subset_union_left) (fun h => absurd rfl h) (memN cL j)
    (fun _ => ⟨memN_range cL hj, hdom⟩)
  rw [if_pos rfl]
  omega

theorem moveRho (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {a : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F a (n / 2 + 1) S K)
    (j : ℕ) (hj : j < ((AST.setM L pos).card + 1) / 2)
    (hjD : (((K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim ∩ AST.setM L pos).card + 1) / 2 = j)
    (hjS : AST.dom (memN cR j) ⊆ S)
    (hroom : AST.wt L (AST.dom (memN cR j) \ ((K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim ∩ AST.setM L pos))
      + 1 < 2 * (own a (n / 2 + 1) K).card + (K.filter (fun k => AST.hi k = n / 2 + 1)).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  obtain ⟨D, hD⟩ : ∃ D, D = (K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim ∩ AST.setM L pos := ⟨_, rfl⟩
  rw [← hD] at hjD hroom
  have hjP : AST.dom (memN cR j) ⊆ AST.setM L pos := memN_sub cR j
  have hDfacts : D ⊆ AST.dom (memN cR j) ∧ D.card % 2 = (K.filter (fun k => AST.hi k = n / 2 + 1)).card := by
    rcases Dr_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · have hD0 : D = ∅ := by rw [hD, he]; simp
      rw [hD0, he]; simp
    · have hDk : D = AST.dom (cR.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
      have hci := cR.card_dom i
      rw [hDk, hci] at hjD
      refine ⟨?_, ?_⟩
      · rw [hDk, mem_eq_memN]; exact memN_mono cR (by omega) hj
      · rw [hks, hDk, hci, Finset.card_singleton]; omega
  have hsR := right_le_one hval fr
  obtain ⟨A, hAdef⟩ : ∃ A, A = AST.dom (memN cR j) \ D := ⟨_, rfl⟩
  rw [← hAdef] at hroom
  have hAP : A ⊆ AST.setM L pos := by rw [hAdef]; exact Finset.sdiff_subset.trans hjP
  have hcardA : A.card + D.card = 2 * j + 1 := by
    rw [hAdef, Finset.card_sdiff_add_card_eq_card hDfacts.1, card_memN cR hj]
  have hwmod := wt_odd_mod2 (L := L) (A := A) (fun C hC => M_odd (pos := pos) (hAP hC))
  have hwge := card_le_wt hA.1.1 A
  have hD2 := hDfacts.2
  have hAS : A ⊆ S := by rw [hAdef]; exact Finset.sdiff_subset.trans hjS
  have hAK : ∀ k ∈ K, Disjoint A (AST.prim k) := by
    intro k hk
    rw [Finset.disjoint_left]
    intro C hCA hCk
    have hCP := hAP hCA
    by_cases h0 : AST.hi k = n / 2 + 1
    · have hCD : C ∈ D := by
        rw [hD]; exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, h0⟩, hCk⟩, hCP⟩
      rw [hAdef] at hCA
      exact (Finset.mem_sdiff.1 hCA).2 hCD
    · rcases Finset.mem_union.1 (LQ92PC.prim_PE (hval k (fr.hK hk)) h0 hCk) with h5 | h5
      · exact LQ92PC.PM_disj h5 hCP
      · exact LQ92PC.ME_disj hCP h5
  have hdom : AST.dom (memN cR j) =
      (A ∪ (K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim) ∩ AST.setM L pos := by
    ext C
    rw [Finset.mem_inter, Finset.mem_union]
    constructor
    · intro hC
      refine ⟨?_, hjP hC⟩
      by_cases hCD : C ∈ D
      · right; rw [hD] at hCD; exact (Finset.mem_inter.1 hCD).1
      · left; rw [hAdef]; exact Finset.mem_sdiff.2 ⟨hC, hCD⟩
    · rintro ⟨hC | hC, hCP⟩
      · rw [hAdef] at hC; exact (Finset.mem_sdiff.1 hC).1
      · apply hDfacts.1; rw [hD]; exact Finset.mem_inter.2 ⟨hC, hCP⟩
  apply moveR hA hF fr ((AST.wt L A + 1 - (K.filter (fun k => AST.hi k = n / 2 + 1)).card) / 2) (by omega) (by omega)
    A hAS hAK (fun _ => hAP.trans Finset.subset_union_left) (fun h => absurd rfl h) (memN cR j)
    (fun _ => ⟨memN_range cR hj, hdom⟩)
  rw [if_pos rfl]
  omega

/-- hand proof 10.1: a block, or a left interval adopting the left
child. -/
theorem moveLE (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {a b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F a b S K)
    (C : Fin t) (hCE : C ∈ AST.setE L pos) (hCS : C ∈ S) (hCK : ∀ k ∈ K, C ∉ AST.prim k)
    (hlc : a = 0 → (K.filter (fun k => AST.lo k = 0)).Nonempty)
    (hroom : L C < 2 * (own a b K).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hev := E_even hCE
  have hpos := hA.1.1 C
  have hwC : AST.wt L {C} = L C := by unfold AST.wt; rw [Finset.sum_singleton]
  have hAK : ∀ k ∈ K, Disjoint {C} (AST.prim k) := fun k hk => Finset.disjoint_singleton_left.2 (hCK k hk)
  by_cases ha : a = 0
  · subst ha
    rcases Dl_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · exfalso
      have := hlc rfl
      rw [he] at this
      exact Finset.not_nonempty_empty this
    · have hdom : AST.dom (cL.mem i) =
          ({C} ∪ (K.filter (fun k => AST.lo k = 0)).biUnion AST.prim) ∩ AST.setP L pos := by
        rw [hks, Finset.singleton_biUnion, hi]
        ext C'
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · subst h1; exact absurd hCE (fun h => LQ92PC.PE_disj h2 h)
          · exact ⟨h1, h2⟩
      apply moveL hA hF fr (L C / 2) (by omega) (by omega) {C} (Finset.singleton_subset_iff.2 hCS) hAK
        (fun _ => Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hCE)) (fun h => absurd rfl h) (cL.mem i)
        (fun _ => ⟨⟨i, rfl⟩, hdom⟩)
      rw [hwC, if_pos rfl, hks, Finset.card_singleton]
      omega
  · have he : K.filter (fun k => AST.lo k = 0) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk h0
      have := (fr.hKin k hk).1
      unfold AST.Sub at this
      omega
    apply moveL hA hF fr (L C / 2) (by omega) (by omega) {C} (Finset.singleton_subset_iff.2 hCS) hAK
      (fun h => absurd h ha) (fun _ => Finset.singleton_subset_iff.2 hCE) (fun _ => none) (fun h => absurd h ha)
    rw [hwC, if_neg ha, he, Finset.card_empty]
    omega

theorem moveRE (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    {a b : ℕ} {S : Finset (Fin t)} {K : Finset (AV t (n / 2))} (fr : Frame F a b S K)
    (C : Fin t) (hCE : C ∈ AST.setE L pos) (hCS : C ∈ S) (hCK : ∀ k ∈ K, C ∉ AST.prim k)
    (hrc : b = n / 2 + 1 → (K.filter (fun k => AST.hi k = n / 2 + 1)).Nonempty)
    (hroom : L C < 2 * (own a b K).card) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  have hev := E_even hCE
  have hpos := hA.1.1 C
  have hwC : AST.wt L {C} = L C := by unfold AST.wt; rw [Finset.sum_singleton]
  have hAK : ∀ k ∈ K, Disjoint {C} (AST.prim k) := fun k hk => Finset.disjoint_singleton_left.2 (hCK k hk)
  have hbm := fr.hb
  by_cases hb : b = n / 2 + 1
  · subst hb
    rcases Dr_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · exfalso
      have := hrc rfl
      rw [he] at this
      exact Finset.not_nonempty_empty this
    · have hdom : AST.dom (cR.mem i) =
          ({C} ∪ (K.filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim) ∩ AST.setM L pos := by
        rw [hks, Finset.singleton_biUnion, hi]
        ext C'
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · subst h1; exact absurd hCE (fun h => LQ92PC.ME_disj h2 h)
          · exact ⟨h1, h2⟩
      apply moveR hA hF fr (L C / 2) (by omega) (by omega) {C} (Finset.singleton_subset_iff.2 hCS) hAK
        (fun _ => Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hCE)) (fun h => absurd rfl h) (cR.mem i)
        (fun _ => ⟨⟨i, rfl⟩, hdom⟩)
      rw [hwC, if_pos rfl, hks, Finset.card_singleton]
      omega
  · have he : K.filter (fun k => AST.hi k = n / 2 + 1) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk h0
      have := (fr.hKin k hk).1
      unfold AST.Sub at this
      omega
    apply moveR hA hF fr (L C / 2) (by omega) (by omega) {C} (Finset.singleton_subset_iff.2 hCS) hAK
      (fun h => absurd h hb) (fun _ => Finset.singleton_subset_iff.2 hCE) (fun _ => none) (fun h => absurd h hb)
    rw [hwC, if_neg hb, he, Finset.card_empty]
    omega

end NodeMoves

end LQ99
namespace LQ99

open AST
open Classical

section Vertex

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- The children of a vertex: the maximal vertices strictly inside it. -/
noncomputable abbrev kids (F : Finset (AV t (n / 2))) (v : AV t (n / 2)) : Finset (AV t (n / 2)) :=
  LQ92Aux.maxOf (LQ92Aux.insideSet F v)

/-- `dom f_j` minus `dom f_(j-1)`. -/
noncomputable def lamU {S : Finset (Fin t)} (c : AST.MaxChainOn S) (j : ℕ) : Finset (Fin t) :=
  AST.dom (memN c j) \ (if j = 0 then ∅ else AST.dom (memN c (j - 1)))

theorem lamU_sub {S : Finset (Fin t)} (c : AST.MaxChainOn S) (j : ℕ) : lamU c j ⊆ S :=
  Finset.sdiff_subset.trans (memN_sub c j)

theorem lamU_disj {S : Finset (Fin t)} (c : AST.MaxChainOn S) {i j : ℕ} (hij : i < j) (hj : j < (S.card + 1) / 2) :
    Disjoint (lamU c i) (lamU c j) := by
  rw [Finset.disjoint_left]
  intro C h1 h2
  unfold lamU at h1 h2
  rw [if_neg (by omega : j ≠ 0)] at h2
  exact (Finset.mem_sdiff.1 h2).2 (memN_mono c (by omega : i ≤ j - 1) (by omega) (Finset.mem_sdiff.1 h1).1)

theorem lamU_nonempty {S : Finset (Fin t)} (c : AST.MaxChainOn S) {j : ℕ} (hj : j < (S.card + 1) / 2) :
    (lamU c j).Nonempty := by
  unfold lamU
  rw [← Finset.card_pos]
  split_ifs with h0
  · rw [Finset.sdiff_empty, card_memN c hj]; omega
  · have hsub := memN_mono c (by omega : j - 1 ≤ j) hj
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [card_memN c hj, card_memN c (by omega)] at this
    omega

theorem wt_lt {A R : Finset (Fin t)} (hL : ∀ C, 0 < L C) (hAR : A ⊆ R) {C : Fin t} (hC : C ∈ R) (hCA : C ∉ A) :
    AST.wt L A < AST.wt L R := by
  unfold AST.wt
  rw [← Finset.sum_sdiff hAR]
  have h1 : L C ≤ ∑ x ∈ R \ A, L x :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.2 ⟨hC, hCA⟩)
  have := hL C
  omega

/-- A vertex of least length containing `C` holds `C` in its residual (step 2.2). -/
theorem min_vertex {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {C : Fin t} {v : AV t (n / 2)} (hv : v ∈ F)
    (hC : C ∈ AST.prim v) : ∃ w ∈ F, C ∈ LQ92Aux.residV F w := by
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (F.filter (fun u => C ∈ AST.prim u)) (fun u => AST.hi u - AST.lo u)
    ⟨v, Finset.mem_filter.2 ⟨hv, hC⟩⟩
  obtain ⟨hwF, hCw⟩ := Finset.mem_filter.1 hw
  refine ⟨w, hwF, Finset.mem_sdiff.2 ⟨hCw, ?_⟩⟩
  intro hin
  obtain ⟨u, hu, hCu⟩ := Finset.mem_biUnion.1 hin
  obtain ⟨huF, huw, hsub⟩ := Finset.mem_filter.1 hu
  have h1 := hmin u (Finset.mem_filter.2 ⟨huF, hCu⟩)
  have h2 := (hcomp u huF w hwF huw).1
  have h3 := (hval u huF).1.1
  unfold AST.Sub at hsub
  apply h2
  have e1 : AST.lo u = AST.lo w := by omega
  have e2 : AST.hi u = AST.hi w := by omega
  rw [e1, e2]

/-- The cell identity at a vertex (step 4), in the three forms used below. -/
theorem vtx_room {F : Finset (AV t (n / 2))} (hval : ∀ v ∈ F, AST.ValidVertex n L pos v)
    (hcomp : ∀ v ∈ F, ∀ u ∈ F, v ≠ u → AST.Compatible v u) {v : AV t (n / 2)} (hv : v ∈ F) :
    (AST.lo v = 0 → AST.wt L (LQ92Aux.residV F v) + 1 =
      2 * (own (AST.lo v) (AST.hi v) (kids F v)).card + ((kids F v).filter (fun k => AST.lo k = 0)).card) ∧
    (AST.hi v = n / 2 + 1 → AST.wt L (LQ92Aux.residV F v) + 1 =
      2 * (own (AST.lo v) (AST.hi v) (kids F v)).card + ((kids F v).filter (fun k => AST.hi k = n / 2 + 1)).card) ∧
    AST.wt L (LQ92Aux.residV F v) ≤ 2 * (own (AST.lo v) (AST.hi v) (kids F v)).card := by
  have fr : Frame F (AST.lo v) (AST.hi v) (AST.prim v) (kids F v) := frameV hval hcomp hv
  have hid := node_id hval hcomp fr
  rw [← resid_eq hval hcomp hv] at hid
  have hcap := (hval v hv).2.1
  have hI := (hval v hv).1
  unfold AST.IsInterval at hI
  have hsL := left_le_one fr
  have hsR := right_le_one hval fr
  have hA0 : AST.lo v ≠ 0 → ((kids F v).filter (fun k => AST.lo k = 0)).card = 0 := by
    intro h
    rw [Finset.card_eq_zero]
    apply Finset.filter_false_of_mem
    intro k hk hk0
    have := (fr.hKin k hk).1
    unfold AST.Sub at this
    omega
  have hB0 : AST.hi v ≠ n / 2 + 1 → ((kids F v).filter (fun k => AST.hi k = n / 2 + 1)).card = 0 := by
    intro h
    rw [Finset.card_eq_zero]
    apply Finset.filter_false_of_mem
    intro k hk hk0
    have := (fr.hKin k hk).1
    unfold AST.Sub at this
    omega
  unfold AST.cap at hcap
  by_cases h0 : AST.lo v = 0 <;> by_cases h1 : AST.hi v = n / 2 + 1
  · exact absurd ⟨h0, h1⟩ hI.2.2
  · have := hB0 h1
    rw [if_neg (by omega)] at hcap
    exact ⟨fun _ => by omega, fun h => absurd h h1, by omega⟩
  · have := hA0 h0
    rw [if_neg (by omega)] at hcap
    exact ⟨fun h => absurd h h0, fun _ => by omega, by omega⟩
  · have := hA0 h0
    have := hB0 h1
    rw [if_pos (by omega)] at hcap
    exact ⟨fun h => absurd h h0, fun h => absurd h h1, by omega⟩

/-- in a face of the piece that no vertex extends, a residual holding an even cycle
is that cycle alone. -/
theorem vtxE (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    (hno : ¬ ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY) {v : AV t (n / 2)} (hv : v ∈ F)
    {C : Fin t} (hCR : C ∈ LQ92Aux.residV F v) (hCE : C ∈ AST.setE L pos) : LQ92Aux.residV F v ⊆ {C} := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  intro C2 hC2
  by_contra hne
  apply hno
  have fr : Frame F (AST.lo v) (AST.hi v) (AST.prim v) (kids F v) := frameV hval hcomp hv
  have hR := resid_eq hval hcomp hv
  have hCS : C ∈ AST.prim v := LQ92Aux.resid_sub _ _ hCR
  have hCK : ∀ k ∈ kids F v, C ∉ AST.prim k := by
    intro k hk hCk
    rw [hR] at hCR
    exact (Finset.mem_sdiff.1 hCR).2 (Finset.mem_biUnion.2 ⟨k, hk, hCk⟩)
  have hlt : AST.wt L {C} < AST.wt L (LQ92Aux.residV F v) :=
    wt_lt hA.1.1 (Finset.singleton_subset_iff.2 hCR) hC2 hne
  have hwC : AST.wt L {C} = L C := by unfold AST.wt; rw [Finset.sum_singleton]
  obtain ⟨-, -, hroom⟩ := vtx_room hval hcomp hv
  have hI := (hval v hv).1
  unfold AST.IsInterval at hI
  by_cases h0 : AST.lo v = 0
  · exact moveRE hA hF fr C hCE hCS hCK (fun h => absurd ⟨h0, h⟩ hI.2.2) (by omega)
  · exact moveLE hA hF fr C hCE hCS hCK (fun h => absurd h h0) (by omega)

theorem vtxL (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    (hno : ¬ ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY) {v : AV t (n / 2)} (hv : v ∈ F)
    (h0 : AST.lo v = 0) {C0 : Fin t} (hC0 : C0 ∈ LQ92Aux.residV F v) (hC0P : C0 ∈ AST.setP L pos) :
    ∃ j, j < ((AST.setP L pos).card + 1) / 2 ∧ AST.dom (memN cL j) = AST.prim v ∩ AST.setP L pos ∧
      LQ92Aux.residV F v ⊆ lamU cL j := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  have fr : Frame F (AST.lo v) (AST.hi v) (AST.prim v) (kids F v) := frameV hval hcomp hv
  have hR := resid_eq hval hcomp hv
  obtain ⟨iv, hiv⟩ := left_part hF hv h0
  obtain ⟨D, hD⟩ : ∃ D, D = ((kids F v).filter (fun k => AST.lo k = 0)).biUnion AST.prim ∩ AST.setP L pos :=
    ⟨_, rfl⟩
  have hC0D : C0 ∉ D := by
    intro h
    rw [hD] at h
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 h).1
    rw [hR] at hC0
    exact (Finset.mem_sdiff.1 hC0).2 (Finset.mem_biUnion.2 ⟨k, (Finset.mem_filter.1 hk).1, hCk⟩)
  obtain ⟨j, hjiv, hjD, hDj⟩ : ∃ j, j ≤ iv.val ∧ (D.card + 1) / 2 = j ∧
      D = (if j = 0 then ∅ else AST.dom (memN cL (j - 1))) := by
    rcases Dl_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · have hD0 : D = ∅ := by rw [hD, he]; simp
      exact ⟨0, Nat.zero_le _, by rw [hD0]; simp, by rw [hD0, if_pos rfl]⟩
    · have hDk : D = AST.dom (cL.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
      have hlt : i.val < iv.val := by
        by_contra hge
        push_neg at hge
        have hsub := dom_mono cL (Fin.le_iff_val_le_val.2 hge)
        have hm : C0 ∈ AST.dom (cL.mem iv) := by
          rw [hiv]; exact Finset.mem_inter.2 ⟨LQ92Aux.resid_sub _ _ hC0, hC0P⟩
        exact hC0D (hDk ▸ hsub hm)
      refine ⟨i.val + 1, by omega, by rw [hDk, cL.card_dom]; omega, ?_⟩
      rw [if_neg (by omega), hDk, mem_eq_memN, Nat.add_sub_cancel]
  have hjl : j < ((AST.setP L pos).card + 1) / 2 := lt_of_le_of_lt hjiv iv.isLt
  have hjsub : AST.dom (memN cL j) ⊆ AST.prim v ∩ AST.setP L pos := by
    rw [← hiv, mem_eq_memN]; exact memN_mono cL hjiv iv.isLt
  have hDj' : D ⊆ AST.dom (memN cL j) := by
    rw [hDj]
    split_ifs with h
    · exact Finset.empty_subset _
    · exact memN_mono cL (by omega) hjl
  have hlam : lamU cL j = AST.dom (memN cL j) \ D := by unfold lamU; rw [hDj]
  have hAR : lamU cL j ⊆ LQ92Aux.residV F v := by
    rw [hlam, hR]
    intro C hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_sdiff.1 hC
    have hCP := hjsub hC1
    refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hCP).1, ?_⟩
    intro hin
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
    by_cases hk0 : AST.lo k = 0
    · exact hC2 (by
        rw [hD]
        exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, hk0⟩, hCk⟩, (Finset.mem_inter.1 hCP).2⟩)
    · rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval k (fr.hK hk)) hk0 hCk) with h5 | h5
      · exact LQ92PC.PM_disj (Finset.mem_inter.1 hCP).2 h5
      · exact LQ92PC.PE_disj (Finset.mem_inter.1 hCP).2 h5
  have hRA : LQ92Aux.residV F v ⊆ lamU cL j := by
    intro C2 hC2
    by_contra hn
    apply hno
    obtain ⟨hroomL, -, -⟩ := vtx_room hval hcomp hv
    have hlt := wt_lt hA.1.1 hAR hC2 hn
    have hrl := hroomL h0
    rw [hlam] at hlt
    rw [h0] at hrl
    have fr0 : Frame F 0 (AST.hi v) (AST.prim v) (kids F v) := by rw [← h0]; exact fr
    exact moveLam hA hF fr0 j hjl (by rw [← hD]; exact hjD) (hjsub.trans Finset.inter_subset_left)
      (by rw [← hD]; omega)
  refine ⟨j, hjl, ?_, hRA⟩
  apply Finset.Subset.antisymm hjsub
  intro C hC
  obtain ⟨hCv, hCP⟩ := Finset.mem_inter.1 hC
  by_cases hCR : C ∈ LQ92Aux.residV F v
  · exact Finset.sdiff_subset (hRA hCR)
  · have hin : C ∈ (kids F v).biUnion AST.prim := by
      rw [hR] at hCR
      by_contra hn
      exact hCR (Finset.mem_sdiff.2 ⟨hCv, hn⟩)
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
    apply hDj'
    rw [hD]
    refine Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, ?_⟩, hCk⟩, hCP⟩
    by_contra hk0
    rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval k (fr.hK hk)) hk0 hCk) with h5 | h5
    · exact LQ92PC.PM_disj hCP h5
    · exact LQ92PC.PE_disj hCP h5

theorem vtxR (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    (hno : ¬ ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY) {v : AV t (n / 2)} (hv : v ∈ F)
    (h0 : AST.hi v = n / 2 + 1) {C0 : Fin t} (hC0 : C0 ∈ LQ92Aux.residV F v) (hC0P : C0 ∈ AST.setM L pos) :
    ∃ j, j < ((AST.setM L pos).card + 1) / 2 ∧ AST.dom (memN cR j) = AST.prim v ∩ AST.setM L pos ∧
      LQ92Aux.residV F v ⊆ lamU cR j := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  have fr : Frame F (AST.lo v) (AST.hi v) (AST.prim v) (kids F v) := frameV hval hcomp hv
  have hR := resid_eq hval hcomp hv
  obtain ⟨iv, hiv⟩ := right_part hF hv h0
  obtain ⟨D, hD⟩ : ∃ D, D = ((kids F v).filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim ∩ AST.setM L pos :=
    ⟨_, rfl⟩
  have hC0D : C0 ∉ D := by
    intro h
    rw [hD] at h
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 h).1
    rw [hR] at hC0
    exact (Finset.mem_sdiff.1 hC0).2 (Finset.mem_biUnion.2 ⟨k, (Finset.mem_filter.1 hk).1, hCk⟩)
  obtain ⟨j, hjiv, hjD, hDj⟩ : ∃ j, j ≤ iv.val ∧ (D.card + 1) / 2 = j ∧
      D = (if j = 0 then ∅ else AST.dom (memN cR (j - 1))) := by
    rcases Dr_cases hF fr with he | ⟨k, hkK, hk0, hks, i, hi⟩
    · have hD0 : D = ∅ := by rw [hD, he]; simp
      exact ⟨0, Nat.zero_le _, by rw [hD0]; simp, by rw [hD0, if_pos rfl]⟩
    · have hDk : D = AST.dom (cR.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
      have hlt : i.val < iv.val := by
        by_contra hge
        push_neg at hge
        have hsub := dom_mono cR (Fin.le_iff_val_le_val.2 hge)
        have hm : C0 ∈ AST.dom (cR.mem iv) := by
          rw [hiv]; exact Finset.mem_inter.2 ⟨LQ92Aux.resid_sub _ _ hC0, hC0P⟩
        exact hC0D (hDk ▸ hsub hm)
      refine ⟨i.val + 1, by omega, by rw [hDk, cR.card_dom]; omega, ?_⟩
      rw [if_neg (by omega), hDk, mem_eq_memN, Nat.add_sub_cancel]
  have hjl : j < ((AST.setM L pos).card + 1) / 2 := lt_of_le_of_lt hjiv iv.isLt
  have hjsub : AST.dom (memN cR j) ⊆ AST.prim v ∩ AST.setM L pos := by
    rw [← hiv, mem_eq_memN]; exact memN_mono cR hjiv iv.isLt
  have hDj' : D ⊆ AST.dom (memN cR j) := by
    rw [hDj]
    split_ifs with h
    · exact Finset.empty_subset _
    · exact memN_mono cR (by omega) hjl
  have hlam : lamU cR j = AST.dom (memN cR j) \ D := by unfold lamU; rw [hDj]
  have hAR : lamU cR j ⊆ LQ92Aux.residV F v := by
    rw [hlam, hR]
    intro C hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_sdiff.1 hC
    have hCP := hjsub hC1
    refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hCP).1, ?_⟩
    intro hin
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
    by_cases hk0 : AST.hi k = n / 2 + 1
    · exact hC2 (by
        rw [hD]
        exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, hk0⟩, hCk⟩, (Finset.mem_inter.1 hCP).2⟩)
    · rcases Finset.mem_union.1 (LQ92PC.prim_PE (hval k (fr.hK hk)) hk0 hCk) with h5 | h5
      · exact LQ92PC.PM_disj h5 (Finset.mem_inter.1 hCP).2
      · exact LQ92PC.ME_disj (Finset.mem_inter.1 hCP).2 h5
  have hRA : LQ92Aux.residV F v ⊆ lamU cR j := by
    intro C2 hC2
    by_contra hn
    apply hno
    obtain ⟨-, hroomR, -⟩ := vtx_room hval hcomp hv
    have hlt := wt_lt hA.1.1 hAR hC2 hn
    have hrl := hroomR h0
    rw [hlam] at hlt
    rw [h0] at hrl
    have fr0 : Frame F (AST.lo v) (n / 2 + 1) (AST.prim v) (kids F v) := by rw [← h0]; exact fr
    exact moveRho hA hF fr0 j hjl (by rw [← hD]; exact hjD) (hjsub.trans Finset.inter_subset_left)
      (by rw [← hD]; omega)
  refine ⟨j, hjl, ?_, hRA⟩
  apply Finset.Subset.antisymm hjsub
  intro C hC
  obtain ⟨hCv, hCP⟩ := Finset.mem_inter.1 hC
  by_cases hCR : C ∈ LQ92Aux.residV F v
  · exact Finset.sdiff_subset (hRA hCR)
  · have hin : C ∈ (kids F v).biUnion AST.prim := by
      rw [hR] at hCR
      by_contra hn
      exact hCR (Finset.mem_sdiff.2 ⟨hCv, hn⟩)
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
    apply hDj'
    rw [hD]
    refine Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, ?_⟩, hCk⟩, hCP⟩
    by_contra hk0
    rcases Finset.mem_union.1 (LQ92PC.prim_PE (hval k (fr.hK hk)) hk0 hCk) with h5 | h5
    · exact LQ92PC.PM_disj h5 hCP
    · exact LQ92PC.ME_disj hCP h5

end Vertex

end LQ99
namespace LQ99

open AST
open Classical

section Count

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- The label set of the bound (2.3): even cycles, left size classes, right size classes. -/
noncomputable def Lam (L : Fin t → ℕ) (pos : Fin t → Bool) : Finset (Fin t ⊕ ℕ ⊕ ℕ) :=
  (AST.setE L pos).disjSum
    ((Finset.range (((AST.setP L pos).card + 1) / 2)).disjSum (Finset.range (((AST.setM L pos).card + 1) / 2)))

noncomputable def part (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos)) :
    Fin t ⊕ ℕ ⊕ ℕ → Finset (Fin t)
  | Sum.inl C => {C}
  | Sum.inr (Sum.inl j) => lamU cL j
  | Sum.inr (Sum.inr j) => lamU cR j

theorem lab_props (hA : AST.OpenA n L pos) {r : Finset (AV t (n / 2))} (hr : r ∈ AST.alloc n L pos) :
    (∀ v ∈ r, LQ92Aux.lab L pos r v ∈ Lam L pos) ∧ Set.InjOn (LQ92Aux.lab L pos r) (r : Set (AV t (n / 2))) := by
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hr).2
  have hlt : ∀ u ∈ r, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  refine ⟨?_, ?_⟩
  · intro v hv
    unfold Lam
    cases hl : LQ92Aux.lab L pos r v with
    | inl C => exact Finset.inl_mem_disjSum.2 (LQ92Aux.lab_inl hl).2
    | inr y =>
      refine Finset.inr_mem_disjSum.2 ?_
      cases y with
      | inl i =>
        refine Finset.inl_mem_disjSum.2 (Finset.mem_range.2 ?_)
        obtain ⟨-, h0, hi⟩ := LQ92Aux.lab_inrl hl
        have o := LQ92Aux.oddP' (hval v hv) h0
        have := Finset.card_le_card (Finset.inter_subset_left : AST.setP L pos ∩ AST.prim v ⊆ AST.setP L pos)
        omega
      | inr i =>
        refine Finset.inr_mem_disjSum.2 (Finset.mem_range.2 ?_)
        obtain ⟨hE, h0, hi⟩ := LQ92Aux.lab_inrr hl
        have o := LQ92Aux.oddM' (hval v hv) (LQ92Aux.right_of_noE hval hcomp hv hE h0)
        have := Finset.card_le_card (Finset.inter_subset_left : AST.setM L pos ∩ AST.prim v ⊆ AST.setM L pos)
        omega
  · intro v hv u hu h
    have hv' : v ∈ r := Finset.mem_coe.1 hv
    have hu' : u ∈ r := Finset.mem_coe.1 hu
    by_contra hne
    cases hl : LQ92Aux.lab L pos r v with
    | inl C =>
      rw [hl] at h
      exact Finset.disjoint_left.1 (LQ92Aux.resid_disj r hcomp v u hv' hu' hne) (LQ92Aux.lab_inl hl).1
        (LQ92Aux.lab_inl h.symm).1
    | inr y =>
      rw [hl] at h
      cases y with
      | inl i =>
        obtain ⟨hEv, h0v, hiv⟩ := LQ92Aux.lab_inrl hl
        obtain ⟨hEu, h0u, hiu⟩ := LQ92Aux.lab_inrl h.symm
        have ov := LQ92Aux.oddP' (hval v hv') h0v
        have ou := LQ92Aux.oddP' (hval u hu') h0u
        have hnest : AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∨
            AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v) := by
          rcases (hcomp v hv' u hu' hne).2.1 with hp | hp | hp
          · unfold AST.Perp at hp; have := hlt v hv'; have := hlt u hu'; omega
          · exact Or.inl hp
          · exact Or.inr hp
        exact LQ92Aux.side_inj hval hcomp (AST.setP L pos) hv' hu' hne hnest
          ((LQ92Aux.resid_odd hval hcomp hv' hEv).1 h0v) ((LQ92Aux.resid_odd hval hcomp hu' hEu).1 h0u) (by omega)
      | inr i =>
        obtain ⟨hEv, h0v, hiv⟩ := LQ92Aux.lab_inrr hl
        obtain ⟨hEu, h0u, hiu⟩ := LQ92Aux.lab_inrr h.symm
        have hRv := LQ92Aux.right_of_noE hval hcomp hv' hEv h0v
        have hRu := LQ92Aux.right_of_noE hval hcomp hu' hEu h0u
        have ov := LQ92Aux.oddM' (hval v hv') hRv
        have ou := LQ92Aux.oddM' (hval u hu') hRu
        have hnest : AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∨
            AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v) := by
          rcases (hcomp v hv' u hu' hne).2.1 with hp | hp | hp
          · unfold AST.Perp at hp; have := hlt v hv'; have := hlt u hu'; omega
          · exact Or.inl hp
          · exact Or.inr hp
        exact LQ92Aux.side_inj hval hcomp (AST.setM L pos) hv' hu' hne hnest
          ((LQ92Aux.resid_odd hval hcomp hv' hEv).2 hRv) ((LQ92Aux.resid_odd hval hcomp hu' hEu).2 hRu) (by omega)

theorem mem_Lam_P {j : ℕ} (h : (Sum.inr (Sum.inl j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos) :
    j < ((AST.setP L pos).card + 1) / 2 := by
  unfold Lam at h
  exact Finset.mem_range.1 (Finset.inl_mem_disjSum.1 (Finset.inr_mem_disjSum.1 h))

theorem mem_Lam_M {j : ℕ} (h : (Sum.inr (Sum.inr j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos) :
    j < ((AST.setM L pos).card + 1) / 2 := by
  unfold Lam at h
  exact Finset.mem_range.1 (Finset.inr_mem_disjSum.1 (Finset.inr_mem_disjSum.1 h))

theorem mem_Lam_E {C : Fin t} (h : (Sum.inl C : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos) : C ∈ AST.setE L pos := by
  unfold Lam at h
  exact Finset.inl_mem_disjSum.1 h

theorem N_not {C : Fin t} (h : C ∈ AST.setN L pos) :
    C ∉ AST.setP L pos ∧ C ∉ AST.setM L pos ∧ C ∉ AST.setE L pos := by
  simp only [AST.setN, AST.setP, AST.setM, AST.setE, Finset.mem_filter, Finset.mem_univ, true_and, AST.IsN, AST.IsP,
    AST.IsM, AST.IsE] at h ⊢
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
  · rw [h.1] at h'; exact absurd h'.1 (by decide)
  · omega
  · rw [h.1] at h'; exact absurd h'.1 (by decide)

theorem part_kind (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    {y : Fin t ⊕ ℕ ⊕ ℕ} (hy : y ∈ Lam L pos) :
    part cL cR y ⊆ AST.setP L pos ∪ AST.setM L pos ∪ AST.setE L pos := by
  rcases y with C | j | j
  · intro x hx
    rw [show part cL cR (Sum.inl C) = {C} from rfl, Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_union_right _ (mem_Lam_E hy)
  · exact (lamU_sub cL j).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · exact (lamU_sub cR j).trans (Finset.subset_union_right.trans Finset.subset_union_left)

theorem part_nonempty (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    {y : Fin t ⊕ ℕ ⊕ ℕ} (hy : y ∈ Lam L pos) : (part cL cR y).Nonempty := by
  rcases y with C | j | j
  · exact Finset.singleton_nonempty C
  · exact lamU_nonempty cL (mem_Lam_P hy)
  · exact lamU_nonempty cR (mem_Lam_M hy)

theorem disj_of {X Y T1 T2 : Finset (Fin t)} (h1 : X ⊆ T1) (h2 : Y ⊆ T2) (h : ∀ C, C ∈ T1 → C ∈ T2 → False) :
    Disjoint X Y := by
  rw [Finset.disjoint_left]
  intro C hX hY
  exact h C (h1 hX) (h2 hY)

/-- Parts of distinct labels are disjoint. -/
theorem part_disj (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    {y y' : Fin t ⊕ ℕ ⊕ ℕ} (hy : y ∈ Lam L pos) (hy' : y' ∈ Lam L pos) (hne : y ≠ y') :
    Disjoint (part cL cR y) (part cL cR y') := by
  have hPE : ∀ C, C ∈ AST.setP L pos → C ∈ AST.setE L pos → False := fun C h1 h2 => LQ92PC.PE_disj h1 h2
  have hEP : ∀ C, C ∈ AST.setE L pos → C ∈ AST.setP L pos → False := fun C h1 h2 => LQ92PC.PE_disj h2 h1
  have hME : ∀ C, C ∈ AST.setM L pos → C ∈ AST.setE L pos → False := fun C h1 h2 => LQ92PC.ME_disj h1 h2
  have hEM : ∀ C, C ∈ AST.setE L pos → C ∈ AST.setM L pos → False := fun C h1 h2 => LQ92PC.ME_disj h2 h1
  have hPM : ∀ C, C ∈ AST.setP L pos → C ∈ AST.setM L pos → False := fun C h1 h2 => LQ92PC.PM_disj h1 h2
  have hMP : ∀ C, C ∈ AST.setM L pos → C ∈ AST.setP L pos → False := fun C h1 h2 => LQ92PC.PM_disj h2 h1
  rcases y with C | j | j <;> rcases y' with C' | j' | j'
  · show Disjoint {C} {C'}
    rw [Finset.disjoint_singleton]
    exact fun h => hne (by rw [h])
  · exact disj_of (Finset.singleton_subset_iff.2 (mem_Lam_E hy)) (lamU_sub cL j') hEP
  · exact disj_of (Finset.singleton_subset_iff.2 (mem_Lam_E hy)) (lamU_sub cR j') hEM
  · exact disj_of (lamU_sub cL j) (Finset.singleton_subset_iff.2 (mem_Lam_E hy')) hPE
  · show Disjoint (lamU cL j) (lamU cL j')
    rcases Nat.lt_trichotomy j j' with h | h | h
    · exact lamU_disj cL h (mem_Lam_P hy')
    · exact absurd (by rw [h]) hne
    · exact (lamU_disj cL h (mem_Lam_P hy)).symm
  · exact disj_of (lamU_sub cL j) (lamU_sub cR j') hPM
  · exact disj_of (lamU_sub cR j) (Finset.singleton_subset_iff.2 (mem_Lam_E hy')) hME
  · exact disj_of (lamU_sub cR j) (lamU_sub cL j') hMP
  · show Disjoint (lamU cR j) (lamU cR j')
    rcases Nat.lt_trichotomy j j' with h | h | h
    · exact lamU_disj cR h (mem_Lam_M hy')
    · exact absurd (by rw [h]) hne
    · exact (lamU_disj cR h (mem_Lam_M hy)).symm

/-- in a face of the piece that no vertex extends, the part of an unused label lies in
no vertex. -/
theorem unused_free (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY)
    (hno : ¬ ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY)
    {y : Fin t ⊕ ℕ ⊕ ℕ} (hyΛ : y ∈ Lam L pos) (hyU : y ∉ F.image (LQ92Aux.lab L pos F)) :
    ∀ v ∈ F, Disjoint (part cL cR y) (AST.prim v) := by
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  intro v hv
  rw [Finset.disjoint_left]
  intro C hCy hCv
  obtain ⟨w, hw, hCw⟩ := min_vertex hval hcomp hv hCv
  apply hyU
  refine Finset.mem_image.2 ⟨w, hw, ?_⟩
  rcases y with C1 | j | j
  · have hCC : C = C1 := Finset.mem_singleton.1 hCy
    subst hCC
    have hCE := mem_Lam_E hyΛ
    cases hl : LQ92Aux.lab L pos F w with
    | inl C2 =>
      obtain ⟨hC2R, hC2E⟩ := LQ92Aux.lab_inl hl
      have := vtxE hA hF hno hw hC2R hC2E hCw
      rw [Finset.mem_singleton.1 this]
    | inr z =>
      exfalso
      rcases z with i | i
      · exact (LQ92Aux.lab_inrl hl).1 ⟨C, hCw, hCE⟩
      · exact (LQ92Aux.lab_inrr hl).1 ⟨C, hCw, hCE⟩
  · have hCP : C ∈ AST.setP L pos := lamU_sub cL j hCy
    have hvalw := hval w hw
    have h0 : AST.lo w = 0 := by
      by_contra h0
      rcases Finset.mem_union.1 (LQ92PC.prim_ME hvalw h0 (LQ92Aux.resid_sub _ _ hCw)) with h5 | h5
      · exact LQ92PC.PM_disj hCP h5
      · exact LQ92PC.PE_disj hCP h5
    obtain ⟨j', hj'l, hdom, hRsub⟩ := vtxL hA hF hno hw h0 hCw hCP
    have hnoE : ¬ ∃ C ∈ LQ92Aux.residV F w, C ∈ AST.setE L pos := by
      rintro ⟨C3, hC3, hC3E⟩
      exact LQ92PC.PE_disj (lamU_sub cL j' (hRsub hC3)) hC3E
    have hlab : LQ92Aux.lab L pos F w = Sum.inr (Sum.inl ((AST.setP L pos ∩ AST.prim w).card / 2)) := by
      unfold LQ92Aux.lab; rw [dif_neg hnoE, if_pos h0]
    have hcard : (AST.setP L pos ∩ AST.prim w).card = 2 * j' + 1 := by
      rw [Finset.inter_comm, ← hdom, card_memN cL hj'l]
    have hjj : j = j' := by
      have hC' := hRsub hCw
      rcases Nat.lt_trichotomy j j' with h | h | h
      · exact absurd hC' (Finset.disjoint_left.1 (lamU_disj cL h hj'l) hCy)
      · exact h
      · exact absurd hCy (Finset.disjoint_left.1 (lamU_disj cL h (mem_Lam_P hyΛ)) hC')
    rw [hlab, hcard, hjj]
    congr 2
    omega
  · have hCM : C ∈ AST.setM L pos := lamU_sub cR j hCy
    have hvalw := hval w hw
    have h1 : AST.hi w = n / 2 + 1 := by
      by_contra h1
      rcases Finset.mem_union.1 (LQ92PC.prim_PE hvalw h1 (LQ92Aux.resid_sub _ _ hCw)) with h5 | h5
      · exact LQ92PC.PM_disj h5 hCM
      · exact LQ92PC.ME_disj hCM h5
    have h0 : AST.lo w ≠ 0 := by
      have hI := hvalw.1
      unfold AST.IsInterval at hI
      intro h; exact hI.2.2 ⟨h, h1⟩
    obtain ⟨j', hj'l, hdom, hRsub⟩ := vtxR hA hF hno hw h1 hCw hCM
    have hnoE : ¬ ∃ C ∈ LQ92Aux.residV F w, C ∈ AST.setE L pos := by
      rintro ⟨C3, hC3, hC3E⟩
      exact LQ92PC.ME_disj (lamU_sub cR j' (hRsub hC3)) hC3E
    have hlab : LQ92Aux.lab L pos F w = Sum.inr (Sum.inr ((AST.setM L pos ∩ AST.prim w).card / 2)) := by
      unfold LQ92Aux.lab; rw [dif_neg hnoE, if_neg h0]
    have hcard : (AST.setM L pos ∩ AST.prim w).card = 2 * j' + 1 := by
      rw [Finset.inter_comm, ← hdom, card_memN cR hj'l]
    have hjj : j = j' := by
      have hC' := hRsub hCw
      rcases Nat.lt_trichotomy j j' with h | h | h
      · exact absurd hC' (Finset.disjoint_left.1 (lamU_disj cR h hj'l) hCy)
      · exact h
      · exact absurd hCy (Finset.disjoint_left.1 (lamU_disj cR h (mem_Lam_M hyΛ)) hC')
    rw [hlab, hcard, hjj]
    congr 2
    omega

/-- hand proof step 12): a face of a full piece with fewer than `R(T)` vertices
is extended by one vertex inside the piece. -/
theorem step (hA : AST.OpenA n L pos)
    {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)} {gX gY : Fin t → Bool}
    {F : Finset (AV t (n / 2))} (hF : F ∈ AST.piece n L pos cL cR gX gY) (hlt : F.card < AST.facetCard L pos) :
    ∃ v ∉ F, insert v F ∈ AST.piece n L pos cL cR gX gY := by
  by_contra hno
  have hFa := LQ92Red.of_mem_filter' hF
  obtain ⟨hval, hcomp⟩ := (Finset.mem_filter.1 hFa).2
  have hltF : ∀ u ∈ F, AST.lo u < AST.hi u := fun u hu => (hval u hu).1.1
  obtain ⟨hmaps, hinj⟩ := lab_props hA hFa
  -- the unused labels
  obtain ⟨U, hUdef⟩ : ∃ U, U = Lam L pos \ F.image (LQ92Aux.lab L pos F) := ⟨_, rfl⟩
  have himg : F.image (LQ92Aux.lab L pos F) ⊆ Lam L pos := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact hmaps v hv
  have hcimg : (F.image (LQ92Aux.lab L pos F)).card = F.card := Finset.card_image_of_injOn hinj
  have hsd := Finset.card_sdiff_add_card_eq_card himg
  have hΛ : (Lam L pos).card = (AST.setE L pos).card + (((AST.setP L pos).card + 1) / 2 + ((AST.setM L pos).card + 1) / 2) := by
    unfold Lam; simp only [Finset.card_disjSum, Finset.card_range]
  rw [← hUdef, hcimg, hΛ] at hsd
  have hg1 : AST.gam L pos ≤ 1 := by unfold AST.gam; split_ifs <;> omega
  have hU : AST.gam L pos + 1 ≤ U.card := by
    unfold AST.facetCard at hlt
    omega
  have hUΛ : ∀ y ∈ U, y ∈ Lam L pos := fun y hy => (Finset.mem_sdiff.1 (hUdef ▸ hy)).1
  have hfree : ∀ y ∈ U, ∀ v ∈ F, Disjoint (part cL cR y) (AST.prim v) := by
    intro y hy
    rw [hUdef] at hy
    exact unused_free hA hF hno (Finset.mem_sdiff.1 hy).1 (Finset.mem_sdiff.1 hy).2
  -- the root
  have frR : Frame F 0 (n / 2 + 1) Finset.univ (LQ92Aux.maxOf F) := frameR hval hcomp
  have hid0 := node_id hval hcomp frR
  obtain ⟨R0, hR0def⟩ : ∃ R0, R0 = Finset.univ \ (LQ92Aux.maxOf F).biUnion AST.prim := ⟨_, rfl⟩
  rw [← hR0def] at hid0
  have hwn : AST.wt L Finset.univ = n := hA.1.2.2.2.1
  have hn2 : n % 2 = 0 := hA.1.2.2.1
  have hsL1 := left_le_one frR
  have hsR1 := right_le_one hval frR
  have hinR0 : ∀ X : Finset (Fin t), (∀ v ∈ F, Disjoint X (AST.prim v)) → X ⊆ R0 := by
    intro X hX C hC
    rw [hR0def]
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
    intro hin
    obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
    exact Finset.disjoint_left.1 (hX k (Finset.mem_filter.1 hk).1) hC hCk
  have hR0sub : ∀ y ∈ U, part cL cR y ⊆ R0 := fun y hy => hinR0 _ (hfree y hy)

  have hroom : ∀ yA ∈ Lam L pos, part cL cR yA ⊆ R0 → AST.wt L (part cL cR yA) + 1 ≤ AST.wt L R0 := by
    intro yA hyA hsub
    obtain ⟨X, hXR, hXne, hXd⟩ : ∃ X, X ⊆ R0 ∧ X.Nonempty ∧ Disjoint X (part cL cR yA) := by
      by_cases hN : AST.setN L pos = ∅
      · have hg : AST.gam L pos = 1 := by unfold AST.gam; rw [if_pos hN]
        have h1 := Finset.pred_card_le_card_erase (s := U) (a := yA)
        obtain ⟨y', hy'⟩ := Finset.card_pos.1 (by omega : 0 < (U.erase yA).card)
        obtain ⟨hne, hy'U⟩ := Finset.mem_erase.1 hy'
        exact ⟨part cL cR y', hR0sub y' hy'U, part_nonempty cL cR (hUΛ y' hy'U),
          part_disj cL cR (hUΛ y' hy'U) hyA hne⟩
      · refine ⟨AST.setN L pos, ?_, Finset.nonempty_iff_ne_empty.2 hN, ?_⟩
        · apply hinR0
          intro v hv
          rw [Finset.disjoint_left]
          intro C hCN hCv
          have hnot := N_not hCN
          by_cases h0 : AST.lo v = 0
          · rcases Finset.mem_union.1 (((hval v hv).2.2.1 h0).1 hCv) with h5 | h5
            · exact hnot.1 h5
            · exact hnot.2.2 h5
          · rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval v hv) h0 hCv) with h5 | h5
            · exact hnot.2.1 h5
            · exact hnot.2.2 h5
        · rw [Finset.disjoint_left]
          intro C hCN hCp
          have hnot := N_not hCN
          rcases Finset.mem_union.1 (part_kind cL cR hyA hCp) with h5 | h5
          · rcases Finset.mem_union.1 h5 with h6 | h6
            · exact hnot.1 h6
            · exact hnot.2.1 h6
          · exact hnot.2.2 h5
    have hu : part cL cR yA ∪ X ⊆ R0 := Finset.union_subset hsub hXR
    have hle : AST.wt L (part cL cR yA ∪ X) ≤ AST.wt L R0 := by
      unfold AST.wt; exact Finset.sum_le_sum_of_subset hu
    have heq : AST.wt L (part cL cR yA ∪ X) = AST.wt L (part cL cR yA) + AST.wt L X := by
      unfold AST.wt; exact Finset.sum_union hXd.symm
    have hX1 := card_le_wt hA.1.1 X
    have hX2 := Finset.card_pos.2 hXne
    omega
  by_cases hLm : ∃ j, (Sum.inr (Sum.inl j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ U
  ·
    obtain ⟨j0, hj0U⟩ := hLm
    have hj0l := mem_Lam_P (hUΛ _ hj0U)
    apply hno
    obtain ⟨D, hD⟩ : ∃ D, D = ((LQ92Aux.maxOf F).filter (fun k => AST.lo k = 0)).biUnion AST.prim ∩ AST.setP L pos :=
      ⟨_, rfl⟩
    obtain ⟨j, hjj0, hjD, hDj⟩ : ∃ j, j ≤ j0 ∧ (D.card + 1) / 2 = j ∧
        D = (if j = 0 then ∅ else AST.dom (memN cL (j - 1))) := by
      rcases Dl_cases hF frR with he | ⟨k, hkK, hk0, hks, i, hi⟩
      · have hD0 : D = ∅ := by rw [hD, he]; simp
        exact ⟨0, Nat.zero_le _, by rw [hD0]; simp, by rw [hD0, if_pos rfl]⟩
      · have hDk : D = AST.dom (cL.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
        have hlt' : i.val < j0 := by
          by_contra hge
          push_neg at hge
          obtain ⟨C, hC⟩ := lamU_nonempty cL hj0l
          have h1 : C ∈ AST.dom (cL.mem i) := by
            rw [mem_eq_memN]; exact memN_mono cL hge i.isLt (Finset.sdiff_subset hC)
          rw [hi] at h1
          exact Finset.disjoint_left.1 (hfree _ hj0U k (Finset.mem_filter.1 hkK).1) hC (Finset.mem_inter.1 h1).1
        refine ⟨i.val + 1, by omega, by rw [hDk, cL.card_dom]; omega, ?_⟩
        rw [if_neg (by omega), hDk, mem_eq_memN, Nat.add_sub_cancel]
    have hjl : j < ((AST.setP L pos).card + 1) / 2 := by omega
    have hlam : lamU cL j = AST.dom (memN cL j) \ D := by unfold lamU; rw [hDj]
    have hAR0 : lamU cL j ⊆ R0 := by
      rw [hlam, hR0def]
      intro C hC
      obtain ⟨hC1, hC2⟩ := Finset.mem_sdiff.1 hC
      have hCP := memN_sub cL j hC1
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
      intro hin
      obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
      by_cases hk0 : AST.lo k = 0
      · exact hC2 (by
          rw [hD]
          exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, hk0⟩, hCk⟩, hCP⟩)
      · rcases Finset.mem_union.1 (LQ92PC.prim_ME (hval k (frR.hK hk)) hk0 hCk) with h5 | h5
        · exact LQ92PC.PM_disj hCP h5
        · exact LQ92PC.PE_disj hCP h5
    have hjΛ : (Sum.inr (Sum.inl j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos := by
      unfold Lam; exact Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 (Finset.mem_range.2 hjl))
    have hr := hroom _ hjΛ hAR0
    have hpart : part cL cR (Sum.inr (Sum.inl j)) = lamU cL j := rfl
    rw [hpart, hlam] at hr
    exact moveLam hA hF frR j hjl (by rw [← hD]; exact hjD) (Finset.subset_univ _) (by rw [← hD]; omega)
  · by_cases hRh : ∃ j, (Sum.inr (Sum.inr j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ U
    ·
      obtain ⟨j0, hj0U⟩ := hRh
      have hj0l := mem_Lam_M (hUΛ _ hj0U)
      apply hno
      obtain ⟨D, hD⟩ : ∃ D, D = ((LQ92Aux.maxOf F).filter (fun k => AST.hi k = n / 2 + 1)).biUnion AST.prim ∩
          AST.setM L pos := ⟨_, rfl⟩
      obtain ⟨j, hjj0, hjD, hDj⟩ : ∃ j, j ≤ j0 ∧ (D.card + 1) / 2 = j ∧
          D = (if j = 0 then ∅ else AST.dom (memN cR (j - 1))) := by
        rcases Dr_cases hF frR with he | ⟨k, hkK, hk0, hks, i, hi⟩
        · have hD0 : D = ∅ := by rw [hD, he]; simp
          exact ⟨0, Nat.zero_le _, by rw [hD0]; simp, by rw [hD0, if_pos rfl]⟩
        · have hDk : D = AST.dom (cR.mem i) := by rw [hD, hks, Finset.singleton_biUnion, hi]
          have hlt' : i.val < j0 := by
            by_contra hge
            push_neg at hge
            obtain ⟨C, hC⟩ := lamU_nonempty cR hj0l
            have h1 : C ∈ AST.dom (cR.mem i) := by
              rw [mem_eq_memN]; exact memN_mono cR hge i.isLt (Finset.sdiff_subset hC)
            rw [hi] at h1
            exact Finset.disjoint_left.1 (hfree _ hj0U k (Finset.mem_filter.1 hkK).1) hC (Finset.mem_inter.1 h1).1
          refine ⟨i.val + 1, by omega, by rw [hDk, cR.card_dom]; omega, ?_⟩
          rw [if_neg (by omega), hDk, mem_eq_memN, Nat.add_sub_cancel]
      have hjl : j < ((AST.setM L pos).card + 1) / 2 := by omega
      have hlam : lamU cR j = AST.dom (memN cR j) \ D := by unfold lamU; rw [hDj]
      have hAR0 : lamU cR j ⊆ R0 := by
        rw [hlam, hR0def]
        intro C hC
        obtain ⟨hC1, hC2⟩ := Finset.mem_sdiff.1 hC
        have hCP := memN_sub cR j hC1
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
        intro hin
        obtain ⟨k, hk, hCk⟩ := Finset.mem_biUnion.1 hin
        by_cases hk0 : AST.hi k = n / 2 + 1
        · exact hC2 (by
            rw [hD]
            exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, hk0⟩, hCk⟩, hCP⟩)
        · rcases Finset.mem_union.1 (LQ92PC.prim_PE (hval k (frR.hK hk)) hk0 hCk) with h5 | h5
          · exact LQ92PC.PM_disj h5 hCP
          · exact LQ92PC.ME_disj hCP h5
      have hjΛ : (Sum.inr (Sum.inr j) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos := by
        unfold Lam; exact Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_range.2 hjl))
      have hr := hroom _ hjΛ hAR0
      have hpart : part cL cR (Sum.inr (Sum.inr j)) = lamU cR j := rfl
      rw [hpart, hlam] at hr
      exact moveRho hA hF frR j hjl (by rw [← hD]; exact hjD) (Finset.subset_univ _) (by rw [← hD]; omega)
    ·
      push_neg at hLm hRh
      obtain ⟨y, hyU⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
      rcases y with C | j | j
      · have hyΛ := hUΛ _ hyU
        have hCE := mem_Lam_E hyΛ
        have hCR0 : ({C} : Finset (Fin t)) ⊆ R0 := hR0sub _ hyU
        have hq1 := hA.2.2
        have h0Λ : (Sum.inr (Sum.inr 0) : Fin t ⊕ ℕ ⊕ ℕ) ∈ Lam L pos := by
          unfold Lam
          exact Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_range.2 (by omega)))
        have h0img : (Sum.inr (Sum.inr 0) : Fin t ⊕ ℕ ⊕ ℕ) ∈ F.image (LQ92Aux.lab L pos F) := by
          by_contra h
          exact hRh 0 (by rw [hUdef]; exact Finset.mem_sdiff.2 ⟨h0Λ, h⟩)
        obtain ⟨v, hv, hlv⟩ := Finset.mem_image.1 h0img
        obtain ⟨hE, h0, -⟩ := LQ92Aux.lab_inrr hlv
        have hRv := LQ92Aux.right_of_noE hval hcomp hv hE h0
        obtain ⟨w, hw, hwv⟩ := LQ92Aux.exists_maxOf F F (Finset.Subset.refl _) hltF hcomp v hv
        have hIw := (hval w (Finset.mem_filter.1 hw).1).1
        unfold AST.IsInterval at hIw
        unfold AST.Sub at hwv
        have hwR : AST.hi w = n / 2 + 1 := by omega
        have hKr : ((LQ92Aux.maxOf F).filter (fun k => AST.hi k = n / 2 + 1)).Nonempty :=
          ⟨w, Finset.mem_filter.2 ⟨hw, hwR⟩⟩
        have hsR := Finset.card_pos.2 hKr
        have hr := hroom _ hyΛ hCR0
        have hpart : part cL cR (Sum.inl C) = {C} := rfl
        have hwC : AST.wt L {C} = L C := by unfold AST.wt; rw [Finset.sum_singleton]
        rw [hpart, hwC] at hr
        have hCK : ∀ k ∈ LQ92Aux.maxOf F, C ∉ AST.prim k := fun k hk =>
          Finset.disjoint_singleton_left.1 (hfree _ hyU k (Finset.mem_filter.1 hk).1)
        apply hno
        exact moveRE hA hF frR C hCE (Finset.mem_univ _) hCK (fun _ => hKr) (by omega)
      · exact absurd hyU (hLm j)
      · exact absurd hyU (hRh j)

/-- **PCii** (piece purity): every face of a full piece lies in a face of the same piece with `R(T)` vertices. -/
theorem pcpure : AST.PCPure := by
  intro n t L pos hA cL cR gX gY s hs
  have hne : ((AST.piece n L pos cL cR gX gY).filter (fun r => s ⊆ r)).Nonempty :=
    ⟨s, Finset.mem_filter.2 ⟨hs, Finset.Subset.refl _⟩⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hrP, hsr⟩ := Finset.mem_filter.1 hr
  refine ⟨r, hrP, hsr, ?_⟩
  have hle := LQ92Aux.bound n t L pos hA r (LQ92Red.of_mem_filter' hrP)
  by_contra hne'
  obtain ⟨v, hv, hins⟩ := step hA hrP (by omega)
  have := hmax (insert v r) (Finset.mem_filter.2 ⟨hins, hsr.trans (Finset.subset_insert _ _)⟩)
  rw [Finset.card_insert_of_notMem hv] at this
  omega

end Count

end LQ99

-- Facet-to-tree and uniqueness proofs from leanq74, as assembled in leanq99.
namespace ATBAux

open Classical

abbrev interval {t m : ℕ} (v : AST.AV t m) := (AST.lo v, AST.hi v)
abbrev width (I : ℕ × ℕ) := I.2 - I.1

theorem inside_width {I J : ℕ × ℕ} (h : AST.Inside I J) (hi : I.1 < I.2) :
    width I < width J := by
  rcases h with ⟨hn, h₁, h₂⟩
  have hne : I.1 ≠ J.1 ∨ I.2 ≠ J.2 := by
    by_contra! h
    exact hn (Prod.ext h.1 h.2)
  dsimp [width]
  omega

section Face
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool}
  {F F' : Finset (AST.AV t (n / 2))}

theorem allocFace (h : F ∈ AST.alloc n L pos) : AST.IsAllocFace n L pos F :=
  (Finset.mem_filter.mp h).2

theorem piece_spec : F ∈ AST.piece n L pos cL cR gX gY ↔
    F ∈ AST.alloc n L pos ∧ ∀ v ∈ F,
    (AST.IsLeft (AST.lo v) → AST.restr (AST.setP L pos) (AST.fX v) ∈ Set.range cL.mem) ∧
    (AST.IsRight (n / 2) (AST.hi v) → AST.restr (AST.setM L pos) (AST.fY v) ∈ Set.range cR.mem) ∧
    (∀ C ∈ AST.setE L pos, AST.fX v C ≠ none → AST.fX v C = some (gX C)) ∧
    (∀ C ∈ AST.setE L pos, AST.fY v C ≠ none → AST.fY v C = some (gY C)) := by
  simp only [AST.piece, Finset.mem_filter]

theorem pieceFace (h : F ∈ AST.piece n L pos cL cR gX gY) : AST.IsAllocFace n L pos F :=
  allocFace (piece_spec.mp h).1

theorem FACETCARD (pc : AST.PCPure) (ho : AST.OpenA n L pos)
    (h : AST.IsPieceFacet n L pos cL cR gX gY F) : F.card = AST.facetCard L pos := by
  obtain ⟨r, hr, hs, hc⟩ := pc n t L pos ho cL cR gX gY F h.1
  rwa [h.2 r hr hs] at hc

theorem iv_inj (hf : AST.IsAllocFace n L pos F) : Set.InjOn interval (↑F : Set (AST.AV t (n/2))) := by
  intro v hv u hu he
  by_contra hn
  exact (hf.2 v hv u hu hn).1 he

theorem iv_mem {v : AST.AV t (n / 2)} (hv : v ∈ F) : interval v ∈ AST.ivs F :=
  Finset.mem_image_of_mem _ hv

theorem tree_intervals (hf : AST.IsAllocFace n L pos F) :
    (∀ I ∈ AST.ivs F, AST.IsInterval (n / 2) I.1 I.2) ∧
    (∀ I ∈ AST.ivs F, ∀ J ∈ AST.ivs F, I ≠ J → AST.Lam I.1 I.2 J.1 J.2) := by
  constructor
  · intro I hI
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
    exact (hf.1 v hv).1
  · intro I hI J hJ h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    exact (hf.2 v hv u hu (fun e => h (congrArg interval e))).2.1

theorem prim_sub (hf : AST.IsAllocFace n L pos F) {v u} (hv : v ∈ F) (hu : u ∈ F)
    (h : AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v)) : AST.prim v ⊆ AST.prim u := by
  by_cases e : v = u
  · rw [e]
  · exact (hf.2 v hv u hu e).2.2.2.1 h

theorem resid_at (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    AST.resid F (interval v) = AST.prim v \
      (F.filter (fun u => AST.Inside (interval u) (interval v))).biUnion AST.prim := by
  classical
  have hn : interval v ≠ (0,n/2+1) := by
    intro e
    exact (hf.1 v hv).1.2.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  unfold AST.resid
  rw [if_neg hn]
  congr 1
  have he : (F.filter (fun u => interval u = interval v)) = {v} := by
    ext u
    simpa only [Finset.mem_filter, Finset.mem_singleton] using
      (show (u ∈ F ∧ interval u = interval v) ↔ u = v from
        ⟨fun ⟨hu,h⟩ => iv_inj hf hu hv h, by rintro rfl; exact ⟨hv,rfl⟩⟩)
  change (F.filter (fun u => interval u = interval v)).biUnion AST.prim = AST.prim v
  rw [he, Finset.singleton_biUnion]

theorem prim_from_resid (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) (C : Fin t) :
    C ∈ AST.prim v ↔ ∃ u ∈ F, AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∧
      C ∈ AST.resid F (interval u) := by
  classical
  constructor
  · intro hc
    generalize hw : width (interval v) = w
    induction w using Nat.strong_induction_on generalizing v with
    | h w ih =>
      by_cases hr : C ∈ AST.resid F (interval v)
      · exact ⟨v,hv,⟨le_rfl,le_rfl⟩,hr⟩
      · have hd : C ∈ (F.filter (fun u => AST.Inside (interval u) (interval v))).biUnion AST.prim := by
          by_contra e
          apply hr
          rw [resid_at hf hv]
          exact Finset.mem_sdiff.mpr ⟨hc,e⟩
        obtain ⟨u,hu,hc'⟩ := Finset.mem_biUnion.mp hd
        obtain ⟨hu,hi⟩ := Finset.mem_filter.mp hu
        obtain ⟨z,hz,hs,hr'⟩ := ih _ (hw ▸ inside_width hi (hf.1 u hu).1.1) hu hc' rfl
        exact ⟨z,hz,⟨hi.2.1.trans hs.1, hs.2.trans hi.2.2⟩,hr'⟩
  · rintro ⟨u,hu,hs,hr⟩
    rw [resid_at hf hu] at hr
    exact prim_sub hf hu hv hs (Finset.mem_sdiff.mp hr).1

end Face

theorem chain_agree {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S)
    {f g : Fin t → Option Bool} (hf : f ∈ Set.range c.mem) (hg : g ∈ Set.range c.mem) :
    AST.Agree f g := by
  obtain ⟨i,rfl⟩ := hf
  obtain ⟨j,rfl⟩ := hg
  intro C hi hj
  rcases le_total i j with h|h
  · exact (c.mono i j h C hi).symm
  · exact c.mono j i h C hj

theorem signs_unique {t} {S E A : Finset (Fin t)}
    {g : Fin t → Bool} {f f' : Fin t → Option Bool}
    (hdom : AST.dom f = AST.dom f') (hs : AST.dom f ⊆ A)
    (ha : A ⊆ S ∪ E)
    (hc : AST.Agree (AST.restr S f) (AST.restr S f'))
    (he : ∀ C ∈ E, f C ≠ none → f C = some (g C))
    (he' : ∀ C ∈ E, f' C ≠ none → f' C = some (g C)) : f = f' := by
  classical
  funext C
  have hd : f C ≠ none ↔ f' C ≠ none := by
    simpa [AST.dom] using (Finset.ext_iff.mp hdom C)
  by_cases h : f C ≠ none
  · have h' := hd.mp h
    rcases Finset.mem_union.mp (ha (hs (by simpa [AST.dom] using h))) with k|k
    · simpa [AST.restr,k] using hc C (by simpa [AST.restr,k] using h) (by simpa [AST.restr,k] using h')
    · exact (he C k h).trans (he' C k h').symm
  · simp_all

theorem empty_signs {t} {f f' : Fin t → Option Bool}
    (h : AST.dom f = ∅) (h' : AST.dom f' = ∅) : f = f' := by
  ext C
  have a : C ∉ AST.dom f := by simp [h]
  have b : C ∉ AST.dom f' := by simp [h']
  simp [AST.dom] at a b
  rw [a,b]

section Piece
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool} {F F' : Finset (AST.AV t (n / 2))}

theorem vertex_unique (hf : F ∈ AST.piece n L pos cL cR gX gY)
    (hf' : F' ∈ AST.piece n L pos cL cR gX gY) {v u} (hv : v ∈ F) (hu : u ∈ F')
    (hI : interval v = interval u) (hp : AST.prim v = AST.prim u) : v = u := by
  have hl : AST.lo v = AST.lo u := congrArg Prod.fst hI
  have hh : AST.hi v = AST.hi u := congrArg Prod.snd hI
  have vv := (pieceFace hf).1 v hv
  have vu := (pieceFace hf').1 u hu
  obtain ⟨cl,cr,ex,ey⟩ := (piece_spec.mp hf).2 v hv
  obtain ⟨cl',cr',ex',ey'⟩ := (piece_spec.mp hf').2 u hu
  suffices AST.fX v = AST.fX u ∧ AST.fY v = AST.fY u from
    Prod.ext (Fin.ext hl) (Prod.ext (Fin.ext hh) (Prod.ext hp (Prod.ext this.1 this.2)))
  by_cases left : AST.lo v = 0
  · have lu : AST.IsLeft (AST.lo u) := hl ▸ left
    obtain ⟨a,b,d⟩ := vv.2.2.1 left
    obtain ⟨_,b',d'⟩ := vu.2.2.1 lu
    exact ⟨signs_unique (b.trans (hp.trans b'.symm)) b.le a
      (chain_agree cL (cl left) (cl' lu)) ex ex', empty_signs d d'⟩
  by_cases right : AST.hi v = n/2+1
  · have ru : AST.IsRight (n/2) (AST.hi u) := hh ▸ right
    obtain ⟨a,b,d⟩ := vv.2.2.2.1 right
    obtain ⟨_,b',d'⟩ := vu.2.2.2.1 ru
    exact ⟨empty_signs b b', signs_unique (d.trans (hp.trans d'.symm)) d.le a
      (chain_agree cR (cr right) (cr' ru)) ey ey'⟩
  · have hle := vv.1.2.1
    have bl : AST.IsBlock (n/2) (AST.lo v) (AST.hi v) := ⟨by omega, by omega⟩
    obtain ⟨a,b,d⟩ := vv.2.2.2.2.1 bl
    obtain ⟨_,b',d'⟩ := vu.2.2.2.2.1 (hl ▸ hh ▸ bl)
    have z (f f' : Fin t → Option Bool) : AST.Agree (AST.restr ∅ f) (AST.restr ∅ f') := by
      simp [AST.Agree, AST.restr]
    have a' : AST.prim v ⊆ ∅ ∪ AST.setE L pos := by simpa using a
    exact ⟨signs_unique (b.trans (hp.trans b'.symm)) b.le a' (z _ _) ex ex',
      signs_unique (d.trans (hp.trans d'.symm)) d.le a' (z _ _) ey ey'⟩

theorem INJ (hf : F ∈ AST.piece n L pos cL cR gX gY)
    (hf' : F' ∈ AST.piece n L pos cL cR gX gY) (he : AST.ivs F = AST.ivs F')
    (hr : ∀ I ∈ insert (0,n/2+1) (AST.ivs F), AST.resid F I = AST.resid F' I) : F = F' := by
  classical
  have transport {G H : Finset (AST.AV t (n/2))}
      (hG : AST.IsAllocFace n L pos G) (hH : AST.IsAllocFace n L pos H)
      (hi : AST.ivs G = AST.ivs H)
      (hd : ∀ I ∈ AST.ivs G, AST.resid G I = AST.resid H I)
      {v u} (hv : v ∈ G) (hu : u ∈ H) (e : interval v = interval u) : AST.prim v ⊆ AST.prim u := by
    intro C hc
    obtain ⟨z,hz,hs,hc⟩ := (prim_from_resid hG hv C).mp hc
    have hz' := iv_mem hz
    obtain ⟨z',hz',ez⟩ := Finset.mem_image.mp (hi ▸ hz' : interval z ∈ AST.ivs H)
    apply (prim_from_resid hH hu C).mpr
    refine ⟨z',hz',?_,?_⟩
    · change AST.Sub (interval u).1 (interval u).2 (interval z').1 (interval z').2
      change interval z' = interval z at ez
      rw [← e, ez]
      exact hs
    · change interval z' = interval z at ez
      rw [ez, ← hd _ (iv_mem hz)]
      exact hc
  have h₁ := pieceFace hf
  have h₂ := pieceFace hf'
  have hd I hI := hr I (Finset.mem_insert_of_mem hI)
  have hd' : ∀ I ∈ AST.ivs F', AST.resid F' I = AST.resid F I := fun I hI => (hd I (he ▸ hI)).symm
  have eqv {v u} (hv : v ∈ F) (hu : u ∈ F') (e : interval v = interval u) : v = u :=
    vertex_unique hf hf' hv hu e (Finset.Subset.antisymm (transport h₁ h₂ he hd hv hu e)
      (transport h₂ h₁ he.symm hd' hu hv e.symm))
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp (he ▸ iv_mem hv : interval v ∈ AST.ivs F')
    exact eqv hv hu e.symm ▸ hu
  · intro hv
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp (he.symm ▸ iv_mem hv : interval v ∈ AST.ivs F)
    exact eqv hu hv e ▸ hu
end Piece

section Units
variable {t : ℕ} {S : Finset (Fin t)} (c : AST.MaxChainOn S)
abbrev Idx (A : Finset (Fin t)) := Fin ((A.card+1)/2)
noncomputable abbrev units := Finset.univ.image (AST.unitOf c)

theorem dom_mono {i j : Idx S} (h : i ≤ j) : AST.dom (c.mem i) ⊆ AST.dom (c.mem j) := by
  intro C hC
  simp only [AST.dom, Finset.mem_filter, Finset.mem_univ, true_and] at *
  rw [c.mono i j h C hC]
  exact hC

theorem unit_sub (i : Idx S) : AST.unitOf c i ⊆ AST.dom (c.mem i) := by
  unfold AST.unitOf
  split
  · rfl
  · exact Finset.sdiff_subset

theorem unit_card (i : Idx S) : (AST.unitOf c i).card = if i.val = 0 then 1 else 2 := by
  unfold AST.unitOf
  split_ifs with h
  · simp [c.card_dom, h]
  · rw [Finset.card_sdiff_of_subset (dom_mono c (show (⟨i.val-1,_⟩ : Idx S) ≤ i from Nat.sub_le ..))]
    simp only [c.card_dom]
    omega

theorem unit_ne (i : Idx S) : (AST.unitOf c i).Nonempty := by
  rw [← Finset.card_pos, unit_card]
  split <;> decide

theorem earlier_disjoint {i j : Idx S} (h : i < j) : Disjoint (AST.dom (c.mem i)) (AST.unitOf c j) := by
  have lt : i.val < j.val := h
  unfold AST.unitOf
  rw [if_neg (show j.val ≠ 0 by omega)]
  exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_sdiff.mp h₂).2 (dom_mono c (show i ≤ ⟨j.val-1,_⟩ from (by change i.val ≤ j.val-1; omega)) h₁)

theorem units_disj {i j : Idx S} (h : i ≠ j) : Disjoint (AST.unitOf c i) (AST.unitOf c j) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact (earlier_disjoint c h).mono_left (unit_sub c i)
  · exact ((earlier_disjoint c h).mono_left (unit_sub c j)).symm

theorem units_inj : Function.Injective (AST.unitOf c) := by
  intro i j h
  by_contra hn
  obtain ⟨C,hC⟩ := unit_ne c i
  exact Finset.disjoint_left.mp (units_disj c hn) hC (h ▸ hC)

theorem units_card : (units c).card = (S.card+1)/2 := by
  simp [units, Finset.card_image_of_injective _ (units_inj c)]

theorem dom_covered (j : Idx S) {C} (hC : C ∈ AST.dom (c.mem j)) :
    ∃ i ≤ j, C ∈ AST.unitOf c i := by
  generalize e : j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases z : j.val = 0
    · exact ⟨j,le_rfl,by simpa [AST.unitOf,z] using hC⟩
    let p : Idx S := ⟨j.val-1, by have := j.isLt; omega⟩
    by_cases hp : C ∈ AST.dom (c.mem p)
    · have lt : p.val < j.val := by dsimp [p]; omega
      obtain ⟨i,hi,h⟩ := ih _ (e ▸ lt) p hp rfl
      exact ⟨i,hi.trans (le_of_lt (show p < j from lt)),h⟩
    · exact ⟨j,le_rfl,by simpa [AST.unitOf,z,p] using (Finset.mem_sdiff.mpr ⟨hC,hp⟩ :
        C ∈ AST.dom (c.mem j) \ AST.dom (c.mem p))⟩

theorem unit_sub_side (i : Idx S) : AST.unitOf c i ⊆ S :=
  (unit_sub c i).trans (c.dom_sub i)

theorem units_cover_odd (hs : S.card % 2 = 1) {C} (hC : C ∈ S) : ∃ i, C ∈ AST.unitOf c i := by
  let j : Idx S := ⟨S.card/2, by omega⟩
  have hd : AST.dom (c.mem j) = S := Finset.eq_of_subset_of_card_le (c.dom_sub j) (by
    rw [c.card_dom]; dsimp [j]; omega)
  obtain ⟨i,_,hi⟩ := dom_covered c j (hd ▸ hC)
  exact ⟨i,hi⟩

theorem mem_dom_iff {j : Idx S} {C} : C ∈ AST.dom (c.mem j) ↔ ∃ i ≤ j, C ∈ AST.unitOf c i :=
  ⟨dom_covered c j, fun ⟨i,hi,h⟩ => dom_mono c hi (unit_sub c i h)⟩

end Units

section Families
variable {α : Type*} [DecidableEq α]
structure FamilyOn (D : Finset (Finset α)) (A : Finset α) : Prop where
  ne : ∀ U ∈ D, U.Nonempty
  sub : ∀ U ∈ D, U ⊆ A
  sep : (↑D : Set (Finset α)).PairwiseDisjoint id

theorem family_cross {D E : Finset (Finset α)} {A B : Finset α}
    (h : FamilyOn D A) (k : FamilyOn E B) (s : Disjoint A B) : Disjoint D E := by
  apply Finset.disjoint_left.mpr
  intro U hu hv
  obtain ⟨x,hx⟩ := h.ne U hu
  exact Finset.disjoint_left.mp s (h.sub U hu hx) (k.sub U hv hx)

theorem family_union {D E : Finset (Finset α)} {A B : Finset α}
    (h : FamilyOn D A) (k : FamilyOn E B) (s : Disjoint A B) : FamilyOn (D ∪ E) (A ∪ B) := by
  constructor
  · intro U hu
    exact (Finset.mem_union.mp hu).elim (h.ne U) (k.ne U)
  · intro U hu
    rcases Finset.mem_union.mp hu with hu|hu
    · exact (h.sub U hu).trans Finset.subset_union_left
    · exact (k.sub U hu).trans Finset.subset_union_right
  · intro U hu V hv hn
    rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
    · exact h.sep hu hv hn
    · exact s.mono (h.sub U hu) (k.sub V hv)
    · exact s.symm.mono (k.sub U hu) (h.sub V hv)
    · exact k.sep hu hv hn

theorem family_singletons (S : Finset α) : FamilyOn (S.image fun x => {x}) S := by
  constructor
  · intro U hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    simp
  · intro U hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    simpa using hx
  · intro U hu V hv hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    change Disjoint ({x} : Finset α) {y}
    simpa using hn

end Families

theorem family_units {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S) : FamilyOn (units c) S := by
  constructor
  · intro U hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact unit_ne c i
  · intro U hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact unit_sub_side c i
  · intro U hu V hv hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact units_disj c (fun e => hn (congrArg _ e))

section Labels
variable {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
local notation "P" => AST.setP L pos
local notation "M" => AST.setM L pos
local notation "E" => AST.setE L pos
local notation "N" => AST.setN L pos
local notation "D" => AST.ordUnits L pos cL cR
local notation "G" => AST.guard L pos cL cR
local notation "B" => AST.labels L pos cL cR

theorem kinds_disjoint :
    Disjoint P M ∧ Disjoint (P ∪ M) E ∧ Disjoint (P ∪ M ∪ E) N := by
  simp only [Finset.disjoint_left, Finset.mem_union, AST.setP, AST.setM, AST.setE, AST.setN,
    Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP, AST.IsM, AST.IsE, AST.IsN]
  grind

theorem ord_family : FamilyOn D (P ∪ M ∪ E) :=
  family_union (family_union (family_units cL) (family_units cR) (kinds_disjoint (L := L) (pos := pos)).1)
    (family_singletons E) (kinds_disjoint (L := L) (pos := pos)).2.1

theorem ord_card : (D).card = ((P).card+1)/2 + ((M).card+1)/2 + (E).card := by
  obtain ⟨h,k,_⟩ := kinds_disjoint (L := L) (pos := pos)
  unfold AST.ordUnits
  rw [Finset.card_union_of_disjoint (family_cross
    (family_union (family_units cL) (family_units cR) h) (family_singletons E) k),
    Finset.card_union_of_disjoint (family_cross (family_units cL) (family_units cR) h),
    units_card, units_card, Finset.card_image_of_injective]
  intro i j e
  simpa using e

theorem neg_in_guard : N ⊆ G := by
  intro C hc
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  rintro h
  obtain ⟨U,hu,hc'⟩ := Finset.mem_biUnion.mp h
  exact Finset.disjoint_left.mp (kinds_disjoint (L := L) (pos := pos)).2.2 ((ord_family cL cR).sub U hu hc') hc

theorem guard_disj {U} (hu : U ∈ D) : Disjoint G U := by
  exact Finset.disjoint_left.mpr fun C hC hC' => (Finset.mem_sdiff.mp hC).2
    (Finset.mem_biUnion.mpr ⟨U,hu,hC'⟩)

theorem guard_fresh : G ∉ D := by
  intro h
  obtain ⟨x,hx⟩ := (ord_family cL cR).ne G h
  exact Finset.disjoint_left.mp (guard_disj cL cR h) hx hx

theorem labels_family : FamilyOn B Finset.univ := by
  have ho := ord_family cL cR
  unfold AST.labels
  split_ifs with h
  · exact ⟨ho.ne,fun _ _ => Finset.subset_univ _,ho.sep⟩
  · constructor
    · intro U hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact (Finset.nonempty_iff_ne_empty.mpr h).mono (neg_in_guard cL cR)
      · exact ho.ne _ hu
    · exact fun _ _ => Finset.subset_univ _
    · intro U hu V hv hn
      rcases Finset.mem_insert.mp hu with rfl|hu <;> rcases Finset.mem_insert.mp hv with rfl|hv
      · exact (hn rfl).elim
      · exact guard_disj cL cR hv
      · exact (guard_disj cL cR hu).symm
      · exact ho.sep hu hv hn

theorem labels_card {n} (ho : AST.OpenA n L pos) : (B).card = AST.facetCard L pos + 1 := by
  have he := ho.2.1
  unfold AST.labels AST.facetCard AST.gam
  split_ifs with h
  · rw [ord_card]
    omega
  · rw [Finset.card_insert_of_notMem (guard_fresh cL cR), ord_card]
    omega

theorem weight_parity (S : Finset (Fin t)) :
    AST.wt L S % 2 = ((S ∩ P).card + (S ∩ M).card) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp [AST.wt]
  | @insert x S hx ih =>
    have hp : x ∉ S ∩ P := fun h => hx (Finset.mem_inter.mp h).1
    have hm : x ∉ S ∩ M := fun h => hx (Finset.mem_inter.mp h).1
    simp only [AST.wt, Finset.sum_insert hx] at ih ⊢
    by_cases p : x ∈ P <;> by_cases q : x ∈ M
    all_goals
      have p' := p
      have q' := q
      simp only [AST.setP,AST.setM, Finset.mem_filter,Finset.mem_univ,true_and,AST.IsP,AST.IsM] at p' q'
      simp [Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,p,q,hp,hm] <;>
        cases h : pos x <;> simp_all <;> omega

theorem odd_sides {n} (ho : AST.OpenA n L pos) (hn : N = ∅) : (P).card % 2 = 1 ∧ (M).card % 2 = 1 := by
  have h := weight_parity (L := L) (pos := pos) Finset.univ
  simp only [Finset.univ_inter, ho.1.2.2.2.1, ho.1.2.2.1] at h
  have hm := ho.1.2.2.2.2
  rw [hn] at hm
  simp only [Finset.card_empty, Nat.add_zero] at hm
  omega

theorem LABELS {n} (ho : AST.OpenA n L pos) :
    FamilyOn B Finset.univ ∧ (B).biUnion id = Finset.univ ∧ (B).card = AST.facetCard L pos + 1 := by
  refine ⟨labels_family cL cR,?_,labels_card cL cR ho⟩
  unfold AST.labels
  split_ifs with hn
  · apply Finset.eq_univ_of_forall
    intro C
    have hm : C ∉ N := by simp [hn]
    have casesC : C ∈ P ∨ C ∈ M ∨ C ∈ E := by
      simp only [AST.setP, AST.setM, AST.setE, AST.setN, Finset.mem_filter, Finset.mem_univ,
        true_and, AST.IsP, AST.IsM, AST.IsE, AST.IsN] at *
      cases h : pos C <;> simp_all <;> omega
    obtain ⟨hp,hq⟩ := odd_sides ho hn
    apply Finset.mem_biUnion.mpr
    rcases casesC with h|h|h
    · obtain ⟨i,hi⟩ := units_cover_odd cL hp h
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),hi⟩
    · obtain ⟨i,hi⟩ := units_cover_odd cR hq h
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),hi⟩
    · exact ⟨{C},Finset.mem_union_right _ (Finset.mem_image_of_mem _ h),Finset.mem_singleton_self _⟩
  · simp [AST.guard, Finset.sdiff_union_of_subset]

end Labels

abbrev Node := ℕ × ℕ
abbrev root (m : ℕ) : Node := (0,m+1)
abbrev nodes (m : ℕ) (T : Finset Node) := insert (root m) T
abbrev incl (J I : Node) := AST.Sub I.1 I.2 J.1 J.2
abbrev apart (I J : Node) := AST.Perp I.1 I.2 J.1 J.2
abbrev leaves (I : Node) := Finset.Icc I.1 I.2
noncomputable abbrev child (T : Finset Node) (I : Node) :=
  T.filter fun J => AST.Inside J I ∧ ∀ K ∈ T, AST.Inside J K → ¬ AST.Inside K I
noncomputable abbrev desc (T : Finset Node) (I : Node) := T.filter fun J => incl J I
noncomputable abbrev proper (T : Finset Node) (I : Node) := T.filter fun J => AST.Inside J I
noncomputable abbrev remBag {α : Type*} [DecidableEq α] (T : Finset Node) (b : Node → Finset α) (I : Node) :=
  b I \ (proper T I).biUnion b

theorem incl_refl (I : Node) : incl I I := ⟨le_rfl,le_rfl⟩
theorem incl_trans {I J K : Node} (h : incl I J) (k : incl J K) : incl I K :=
  ⟨k.1.trans h.1,h.2.trans k.2⟩
theorem incl_antisymm {I J : Node} (h : incl I J) (k : incl J I) : I = J :=
  Prod.ext (le_antisymm k.1 h.1) (le_antisymm h.2 k.2)
theorem apart_incl {I J K H : Node} (d : apart I J) (i : incl K I) (j : incl H J) : apart K H := by
  rcases d with h|h
  · exact Or.inl (lt_of_le_of_lt i.2 (lt_of_lt_of_le h j.1))
  · exact Or.inr (lt_of_le_of_lt j.2 (lt_of_lt_of_le h i.1))
theorem not_apart_self {I : Node} (h : I.1 ≤ I.2) : ¬ apart I I :=
  fun e => e.elim (not_lt.mpr h) (not_lt.mpr h)
theorem leaves_incl {I J : Node} (h : incl I J) : leaves I ⊆ leaves J :=
  fun _ hx => Finset.mem_Icc.mpr ⟨h.1.trans (Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2.trans h.2⟩
theorem leaves_apart {I J : Node} (h : apart I J) : Disjoint (leaves I) (leaves J) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp hx
  obtain ⟨c,d⟩ := Finset.mem_Icc.mp hy
  rcases h with h|h <;> omega

structure Frame (m : ℕ) (T : Finset Node) : Prop where
  valid : ∀ I ∈ T, AST.IsInterval m I.1 I.2
  lam : ∀ I ∈ T, ∀ J ∈ T, I ≠ J → AST.Lam I.1 I.2 J.1 J.2

section Geometry
variable {m : ℕ} {T : Finset Node} (f : Frame m T)
include f

theorem Frame.nonroot {I} (h : I ∈ T) : I ≠ root m := by
  intro e
  exact (f.valid I h).2.2 ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem Frame.positive {I} (h : I ∈ nodes m T) : I.1 < I.2 := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Nat.zero_lt_succ _
  · exact (f.valid I h).1

theorem Frame.root_incl {I} (h : I ∈ nodes m T) : incl I (root m) := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact incl_refl _
  · exact ⟨Nat.zero_le _,(f.valid I h).2.1⟩

theorem Frame.laminar {I J} (i : I ∈ nodes m T) (j : J ∈ nodes m T) :
    apart I J ∨ incl J I ∨ incl I J := by
  by_cases e : I = J
  · exact Or.inr (Or.inl (e ▸ incl_refl _))
  rcases Finset.mem_insert.mp i with rfl|i
  · exact Or.inr (Or.inl (f.root_incl j))
  rcases Finset.mem_insert.mp j with rfl|j
  · exact Or.inr (Or.inr (f.root_incl (Finset.mem_insert_of_mem i)))
  exact f.lam I i J j e

theorem Frame.child_above {I J} (hj : J ∈ proper T I) :
    ∃ K ∈ child T I, incl J K := by
  obtain ⟨j,ji⟩ := Finset.mem_filter.mp hj
  let A := (proper T I).filter fun K => incl J K
  have ja : J ∈ A := Finset.mem_filter.mpr ⟨hj,incl_refl _⟩
  obtain ⟨K,ka,hmax⟩ := A.exists_max_image width ⟨J,ja⟩
  obtain ⟨kp,jk⟩ := Finset.mem_filter.mp ka
  obtain ⟨kt,ki⟩ := Finset.mem_filter.mp kp
  refine ⟨K,Finset.mem_filter.mpr ⟨kt,ki,?_⟩,jk⟩
  intro H ht kh hi
  have ha : H ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,hi⟩,incl_trans jk kh.2⟩
  exact (not_lt_of_ge (hmax _ ha)) (inside_width kh (f.valid K kt).1)

omit f in
theorem child_proper {I J : Node} {T : Finset Node} (h : J ∈ child T I) : J ∈ proper T I :=
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩

theorem Frame.child_apart {I J K} (hj : J ∈ child T I) (hk : K ∈ child T I) (hn : J ≠ K) : apart J K := by
  obtain ⟨jt,ji,jm⟩ := Finset.mem_filter.mp hj
  obtain ⟨kt,ki,km⟩ := Finset.mem_filter.mp hk
  rcases f.lam J jt K kt hn with d|jk|kj
  · exact d
  · exact (km J jt ⟨hn.symm,jk⟩ ji).elim
  · exact (jm K kt ⟨hn,kj⟩ ki).elim

theorem Frame.child_union {α : Type*} [DecidableEq α] {b : Node → Finset α}
    (mon : ∀ {J K}, J ∈ T → K ∈ T → incl J K → b J ⊆ b K) (I : Node) :
    (proper T I).biUnion b = (child T I).biUnion b := by
  ext x
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨J,hj,hx⟩
    obtain ⟨K,hk,jk⟩ := f.child_above hj
    exact ⟨K,hk,mon (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 jk hx⟩
  · rintro ⟨J,hj,hx⟩
    exact ⟨J,child_proper hj,hx⟩

theorem Frame.kids_split (I : Node) : AST.kids T I = (child T I).card +
    ((leaves I) \ (child T I).biUnion leaves).card := by
  rw [← f.child_union (b := leaves) (fun _ _ h => leaves_incl h)]
  unfold AST.kids
  congr 2
  ext x
  simp [leaves,proper]

omit f in
theorem leaf_card {I : Node} (h : I.1 ≤ I.2) : (leaves I).card = width I + 1 := by
  simp only [leaves,Nat.card_Icc,width]
  omega

theorem Frame.width_split {I} (hI : I ∈ nodes m T) :
    AST.kids T I + ∑ J ∈ child T I, width J = width I + 1 := by
  have sub : (child T I).biUnion leaves ⊆ leaves I := by
    intro x hx
    obtain ⟨J,hj,hx⟩ := Finset.mem_biUnion.mp hx
    exact leaves_incl (Finset.mem_filter.mp hj).2.1.2 hx
  have sep : (↑(child T I) : Set Node).PairwiseDisjoint leaves :=
    fun _ hj _ hk hn => leaves_apart (f.child_apart hj hk hn)
  have hc := Finset.card_le_card sub
  have sum : ∑ J ∈ child T I, (leaves J).card = ∑ J ∈ child T I, (width J + 1) := by
    apply Finset.sum_congr rfl
    intro J hj
    exact leaf_card (f.valid _ (Finset.mem_filter.mp hj).1).1.le
  rw [f.kids_split,Finset.card_sdiff_of_subset sub]
  simp only [Finset.card_biUnion sep, sum, Finset.sum_add_distrib, leaf_card (f.positive hI).le,
    Finset.sum_const, smul_eq_mul, mul_one] at hc ⊢
  omega

theorem Frame.kids_two {I} (hI : I ∈ nodes m T) : 2 ≤ AST.kids T I := by
  have s := f.width_split hI
  have k := f.kids_split I
  by_contra! hk
  have card : (child T I).card ≤ 1 := by omega
  by_cases e : (child T I).Nonempty
  · obtain ⟨J,hj⟩ := e
    have eq : child T I = {J} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun _ h => Finset.card_le_one.mp card _ h _ hj⟩
    rw [eq,Finset.sum_singleton] at s
    have lt := inside_width (Finset.mem_filter.mp hj).2.1 (f.valid _ (Finset.mem_filter.mp hj).1).1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty] at s
    have lt := f.positive hI
    dsimp [width] at s
    omega

theorem Frame.bag_split {α : Type*} [DecidableEq α] {b : Node → Finset α}
    (mon : ∀ {J K}, J ∈ nodes m T → K ∈ nodes m T → incl J K → b J ⊆ b K)
    (sep : ∀ {J K}, J ∈ T → K ∈ T → apart J K → Disjoint (b J) (b K))
    (w : α → ℕ) {I} (hi : I ∈ nodes m T) :
    (∑ x ∈ remBag T b I, w x) + ∑ J ∈ child T I, ∑ x ∈ b J, w x = ∑ x ∈ b I, w x := by
  have sub : (child T I).biUnion b ⊆ b I := by
    intro x hx
    obtain ⟨J,hj,hx⟩ := Finset.mem_biUnion.mp hx
    have hj' := Finset.mem_filter.mp hj
    exact mon (Finset.mem_insert_of_mem hj'.1) hi hj'.2.1.2 hx
  have dis : (↑(child T I) : Set Node).PairwiseDisjoint b := fun _ hj _ hk hn =>
    sep (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 (f.child_apart hj hk hn)
  unfold remBag
  rw [f.child_union (fun hj hk => mon (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk)) I,
    ← Finset.sum_biUnion dis]
  exact Finset.sum_sdiff sub

theorem Frame.RESID {α : Type*} [DecidableEq α] {b : Node → Finset α}
    (mon : ∀ {J K}, J ∈ nodes m T → K ∈ nodes m T → incl J K → b J ⊆ b K)
    (sep : ∀ {J K}, J ∈ T → K ∈ T → apart J K → Disjoint (b J) (b K))
    (w : α → ℕ) (hw : ∀ I ∈ nodes m T, ∑ x ∈ b I, w x = width I) {I} (hi : I ∈ nodes m T) :
    (∑ x ∈ remBag T b I, w x) + 1 = AST.kids T I ∧ (remBag T b I).Nonempty := by
  have s := f.bag_split mon sep w hi
  have eq := Finset.sum_congr (s₁ := child T I) rfl fun J hj =>
    hw J (Finset.mem_insert_of_mem (Finset.mem_filter.mp hj).1)
  have s' : (∑ x ∈ remBag T b I, w x) + (∑ J ∈ child T I, width J) = width I :=
    (congrArg ((∑ x ∈ remBag T b I, w x) + ·) eq.symm).trans (s.trans (hw I hi))
  clear s eq
  have g := f.width_split hi
  have k := f.kids_two hi
  constructor
  · omega
  · by_contra! e
    rw [e,Finset.sum_empty] at s'
    omega
end Geometry

section Bags
variable {m : ℕ} {T : Finset Node} {α : Type*} [DecidableEq α]
  {B : Finset α} {w : α → ℕ} {b : Node → Finset α}

structure Decoration (m : ℕ) (T : Finset Node) {α : Type*} [DecidableEq α]
    (B : Finset α) (w : α → ℕ) (b : Node → Finset α) extends Frame m T where
  top : b (root m) = B
  mon : ∀ {J K}, J ∈ nodes m T → K ∈ nodes m T → incl J K → b J ⊆ b K
  sep : ∀ {J K}, J ∈ T → K ∈ T → apart J K → Disjoint (b J) (b K)
  mass : ∀ I ∈ nodes m T, ∑ x ∈ b I, w x = width I

variable (d : Decoration m T B w b)
include d

theorem Decoration.sub {I} (hi : I ∈ nodes m T) : b I ⊆ B :=
  d.top ▸ d.mon hi (Finset.mem_insert_self ..) (d.root_incl hi)

omit d in
theorem Frame.apart_nonroot {m T} (f : Frame m T) {I J}
    (hi : I ∈ nodes m T) (hj : J ∈ nodes m T) (h : apart I J) : I ∈ T ∧ J ∈ T := by
  have a := f.root_incl hi
  have b' := f.root_incl hj
  have p := f.positive hi
  have q := f.positive hj
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rcases h with h|h <;> simp_all [incl,AST.Sub,root] <;> omega
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rcases h with h|h <;> simp_all [incl,AST.Sub,root] <;> omega
  exact ⟨hi,hj⟩

theorem Decoration.locate {I J} (hi : I ∈ nodes m T) (hj : J ∈ nodes m T) {x}
    (hx : x ∈ remBag T b J) : x ∈ b I ↔ incl J I := by
  constructor
  · intro hxI
    rcases d.laminar hi hj with apart'|ji|ij
    · obtain ⟨it,jt⟩ := d.toFrame.apart_nonroot hi hj apart'
      exact (Finset.disjoint_left.mp (d.sep it jt apart') hxI (Finset.mem_sdiff.mp hx).1).elim
    · exact ji
    · by_cases eq : I = J
      · exact eq ▸ incl_refl _
      have it : I ∈ T := (Finset.mem_insert.mp hi).resolve_left (by
        rintro rfl
        exact eq (incl_antisymm ij (d.root_incl hj)))
      exact ((Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr
        ⟨I,Finset.mem_filter.mpr ⟨it,eq,ij⟩,hxI⟩)).elim
  · intro h
    exact d.mon hj hi h (Finset.mem_sdiff.mp hx).1

theorem Decoration.rem_disjoint : (↑(nodes m T) : Set Node).PairwiseDisjoint (remBag T b) := by
  intro I hi J hj hn
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hn (incl_antisymm ((d.locate hj hi hx).mp (Finset.mem_sdiff.mp hy).1)
    ((d.locate hi hj hy).mp (Finset.mem_sdiff.mp hx).1))

theorem Decoration.ONELABEL (hc : (nodes m T).card = B.card) :
    ∃ tag : Node → α, Set.BijOn tag (↑(nodes m T)) (↑B) ∧
      (∀ I ∈ nodes m T, remBag T b I = {tag I}) ∧
      (∀ I ∈ nodes m T, AST.kids T I = w (tag I) + 1) := by
  classical
  have hr := fun I (hi : I ∈ nodes m T) => d.toFrame.RESID d.mon d.sep w d.mass hi
  have rootmem : root m ∈ nodes m T := Finset.mem_insert_self ..
  obtain ⟨fallback,hfall⟩ := (hr _ rootmem).2
  let tag (I : Node) : α := if h : I ∈ nodes m T then (hr I h).2.choose else fallback
  have ht I (h : I ∈ nodes m T) : tag I ∈ remBag T b I := by
    dsimp only [tag]
    rw [dif_pos h]
    exact (hr I h).2.choose_spec
  have maps : Set.MapsTo tag (↑(nodes m T)) (↑B) := fun I h => d.sub h (Finset.mem_sdiff.mp (ht I h)).1
  have inj : Set.InjOn tag (↑(nodes m T)) := by
    intro I hI J hJ e
    by_contra hn
    exact Finset.disjoint_left.mp (d.rem_disjoint hI hJ hn) (ht I hI) (e ▸ ht J hJ)
  have eq : (nodes m T).image tag = B := Finset.eq_of_subset_of_card_le
    (by intro x hx; obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hx; exact maps hi)
    (by rw [Finset.card_image_iff.mpr inj, hc])
  have surj : Set.SurjOn tag (↑(nodes m T)) (↑B) := by
    intro x hx
    exact Finset.mem_image.mp (eq ▸ hx : x ∈ (nodes m T).image tag)
  have single I (hi : I ∈ nodes m T) : remBag T b I = {tag I} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨ht I hi,?_⟩
    intro x hx
    obtain ⟨J,hj,ej⟩ := surj (d.sub hi (Finset.mem_sdiff.mp hx).1)
    by_cases e : I = J
    · exact e ▸ ej.symm
    · exact (Finset.disjoint_left.mp (d.rem_disjoint hi hj e) hx (ej ▸ ht J hj)).elim
  refine ⟨tag,⟨maps,inj,surj⟩,single,fun I hi => ?_⟩
  simpa [single I hi] using (hr I hi).1.symm
end Bags

noncomputable abbrev cycles {t : ℕ} (H : Finset (Finset (Fin t))) := H.biUnion id
noncomputable def bonus {t : ℕ} {S : Finset (Fin t)} (c : AST.MaxChainOn S) (U : Finset (Fin t)) : ℕ :=
  if AST.IsFirstUnit c U then 1 else 0
theorem first_iff {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S) (i : Idx S) :
    AST.IsFirstUnit c (AST.unitOf c i) ↔ i.val = 0 := by
  constructor
  · rintro ⟨j,hj,e⟩
    rwa [← units_inj c e]
  · exact fun h => ⟨i,h,rfl⟩

theorem first_mem {t} {S : Finset (Fin t)} {c : AST.MaxChainOn S} {U}
    (h : AST.IsFirstUnit c U) : U ∈ units c := by
  obtain ⟨i,_,rfl⟩ := h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

def Side {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S) (H : Finset (Finset (Fin t))) (edge : Prop) :=
  (edge → ∃ j : Idx S, ∀ i, AST.unitOf c i ∈ H ↔ i ≤ j) ∧ (¬edge → ∀ i, AST.unitOf c i ∉ H)

theorem side_bonus {t} {S : Finset (Fin t)} {c : AST.MaxChainOn S} {H edge}
    (h : Side c H edge) : ∑ U ∈ H, bonus c U = if edge then 1 else 0 := by
  split_ifs with he
  · obtain ⟨j,hj⟩ := h.1 he
    let z : Idx S := ⟨0,Nat.zero_lt_of_lt j.isLt⟩
    have hz : AST.unitOf c z ∈ H := (hj z).mpr (Nat.zero_le _)
    rw [Finset.sum_eq_single (AST.unitOf c z)]
    · simp [bonus,first_iff,z]
    · intro U _ hn
      apply if_neg
      rintro ⟨i,hi,rfl⟩
      exact hn (congrArg _ (Fin.ext hi : i = z))
    · exact fun a => (a hz).elim
  · apply Finset.sum_eq_zero
    intro U hu
    apply if_neg
    rintro ⟨i,_,rfl⟩
    exact h.2 he i hu

section LocalWeights
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
local notation "P" => AST.setP L pos
local notation "M" => AST.setM L pos
local notation "E" => AST.setE L pos
local notation "N" => AST.setN L pos
local notation "D" => AST.ordUnits L pos cL cR
local notation "G" => AST.guard L pos cL cR
local notation "B" => AST.labels L pos cL cR
local notation "a" => AST.adj n L pos cL cR

theorem ord_cases {U} : U ∈ D ↔ (∃ i, AST.unitOf cL i = U) ∨
    (∃ i, AST.unitOf cR i = U) ∨ ∃ C ∈ E, {C} = U := by
  simp only [AST.ordUnits,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  tauto

theorem ord_labels : D ⊆ B := by
  unfold AST.labels
  split
  · rfl
  · exact Finset.subset_insert _ _

theorem cross_sides : Disjoint (units cL) (units cR) :=
  family_cross (family_units cL) (family_units cR) kinds_disjoint.1

theorem cross_even : Disjoint (units cL ∪ units cR) ((E).image (fun C => {C})) :=
  family_cross (family_union (family_units cL) (family_units cR) kinds_disjoint.1)
    (family_singletons E) kinds_disjoint.2.1

theorem double_ord (n : ℕ) {U} (hu : U ∈ D) :
    2 * AST.adj n L pos cL cR U = AST.wt L U + bonus cL U + bonus cR U := by
  rw [AST.adj,if_pos hu]
  have par := weight_parity (L := L) (pos := pos) U
  obtain ⟨pm,pe,_⟩ := kinds_disjoint (L := L) (pos := pos)
  rcases (ord_cases cL cR).mp hu with ⟨i,rfl⟩|⟨i,rfl⟩|⟨C,hC,rfl⟩
  · have hm : ¬ AST.IsFirstUnit cR (AST.unitOf cL i) := fun h =>
      Finset.disjoint_left.mp (cross_sides cL cR) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (first_mem h)
    have s := unit_sub_side cL i
    rw [Finset.inter_eq_left.mpr s,Finset.disjoint_iff_inter_eq_empty.mp (pm.mono_left s),
      Finset.card_empty,Nat.add_zero,unit_card] at par
    simp only [AST.ordAdj,bonus,first_iff,hm,or_false,if_false,Nat.add_zero]
    split_ifs at * <;> omega
  · have hp : ¬ AST.IsFirstUnit cL (AST.unitOf cR i) := fun h =>
      Finset.disjoint_left.mp (cross_sides cL cR) (first_mem h) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have s := unit_sub_side cR i
    rw [Finset.inter_eq_left.mpr s,Finset.disjoint_iff_inter_eq_empty.mp (pm.symm.mono_left s),
      Finset.card_empty,Nat.zero_add,unit_card] at par
    simp only [AST.ordAdj,bonus,first_iff,hp,false_or,if_false,Nat.add_zero]
    split_ifs at * <;> omega
  · have e : ({C} : Finset (Fin t)) ∈ (E).image (fun C => ({C} : Finset (Fin t))) :=
      Finset.mem_image_of_mem (fun C => ({C} : Finset (Fin t))) hC
    have hp : ¬ AST.IsFirstUnit cL {C} := fun h => Finset.disjoint_left.mp (cross_even cL cR)
      (Finset.mem_union_left _ (first_mem h)) e
    have hm : ¬ AST.IsFirstUnit cR {C} := fun h => Finset.disjoint_left.mp (cross_even cL cR)
      (Finset.mem_union_right _ (first_mem h)) e
    have h0 : L C % 2 = 0 := (Finset.mem_filter.mp hC).2.2
    simp [AST.ordAdj,bonus,hp,hm,AST.wt]
    omega

theorem sum_double_ord {H} (hH : H ⊆ D) :
    2 * (∑ U ∈ H, a U) = AST.wt L (cycles H) + (∑ U ∈ H, bonus cL U) + ∑ U ∈ H, bonus cR U := by
  have sep : (↑H : Set _).PairwiseDisjoint id := fun _ hi _ hj => (ord_family cL cR).sep (hH hi) (hH hj)
  simp only [AST.wt,cycles,Finset.sum_biUnion sep,Nat.mul_comm 2 _,Finset.sum_mul]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U hu
  simpa [AST.wt,Nat.mul_comm] using double_ord cL cR n (hH hu)

structure Profile (n : ℕ) {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    (I : Node) (H : Finset (Finset (Fin t))) : Prop where
  ord : H ⊆ AST.ordUnits L pos cL cR
  left : Side cL H (I.1 = 0)
  right : Side cR H (I.2 = n/2+1)

theorem WEIGHT {I H} (p : Profile n cL cR I H) (hi : AST.IsInterval (n/2) I.1 I.2) :
    (∑ U ∈ H, a U) = width I ↔ AST.wt L (cycles H) = AST.cap (n/2) I.1 I.2 := by
  have h := sum_double_ord (n := n) cL cR p.ord
  rw [side_bonus p.left, side_bonus p.right] at h
  rcases hi with ⟨hlt,hle,hn⟩
  unfold AST.cap width
  split_ifs at * <;> omega

theorem sum_bonus_bound {S : Finset (Fin t)} (c : AST.MaxChainOn S) (H : Finset (Finset (Fin t))) :
    (∑ U ∈ H, bonus c U) ≤ 1 := by
  by_cases e : ∃ U ∈ H, AST.IsFirstUnit c U
  · obtain ⟨U,hu,i,hi,rfl⟩ := e
    rw [Finset.sum_eq_single (AST.unitOf c i)]
    · simp [bonus,first_iff,hi]
    · intro V hv hn
      apply if_neg
      rintro ⟨j,hj,rfl⟩
      exact hn (congrArg _ (Fin.ext (hj.trans hi.symm)))
    · exact fun h => (h hu).elim
  · have eq : (∑ U ∈ H, bonus c U) = 0 := Finset.sum_eq_zero (fun U hu => if_neg (fun h => e ⟨U,hu,h⟩))
    omega

theorem root_weight (ho : AST.OpenA n L pos) : ∑ U ∈ B, a U = n/2+1 := by
  have s := sum_double_ord (n := n) cL cR (Finset.Subset.refl D)
  by_cases hn : N = ∅
  · have lb : B = D := if_pos hn
    have cover := (LABELS cL cR ho).2.1
    rw [lb] at cover ⊢
    change cycles D = _ at cover
    rw [cover,ho.1.2.2.2.1] at s
    have posL := (odd_sides ho hn).1
    have posR := ho.2.2
    have topSide {S : Finset (Fin t)} (c : AST.MaxChainOn S) (hs : S.card > 0)
        (h : units c ⊆ D) : Side c D True := by
      refine ⟨fun _ => ⟨⟨(S.card+1)/2-1,by omega⟩,?_⟩,by simp⟩
      intro i
      have u : AST.unitOf c i ∈ D := h (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have lt := i.isLt
      exact ⟨fun _ => by change i.val ≤ (S.card+1)/2-1; omega,fun _ => u⟩
    have l := side_bonus (topSide cL (by omega) (Finset.subset_union_left.trans Finset.subset_union_left))
    have r := side_bonus (topSide cR posR (Finset.subset_union_right.trans Finset.subset_union_left))
    simp only [if_true] at l r
    rw [l,r] at s
    omega
  · have lb : B = insert G D := if_neg hn
    rw [lb,Finset.sum_insert (guard_fresh cL cR)]
    have hw : AST.wt L (cycles D) ≤ n := by
      rw [← ho.1.2.2.2.1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
    have l := sum_bonus_bound cL D
    have r := sum_bonus_bound cR D
    have eq : (∑ U ∈ D, AST.ordAdj L pos cL cR U) = ∑ U ∈ D, a U := by
      apply Finset.sum_congr rfl
      intro U hu
      simp [AST.adj,hu]
    rw [AST.adj,if_neg (guard_fresh cL cR),eq]
    omega
end LocalWeights

noncomputable abbrev pack {t} (D : Finset (Finset (Fin t))) (A : Finset (Fin t)) := D.filter (· ⊆ A)
def Physical {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S) (A : Finset (Fin t)) (edge : Prop) :=
  (edge → ∃ j, A ∩ S = AST.dom (c.mem j)) ∧ (¬edge → Disjoint A S)

theorem dom_restr {t} (S : Finset (Fin t)) (f : Fin t → Option Bool) :
    AST.dom (AST.restr S f) = AST.dom f ∩ S := by
  ext C
  by_cases h : C ∈ S <;> simp [AST.dom,AST.restr,h]

theorem phys_side {t} {S A : Finset (Fin t)} {D : Finset (Finset (Fin t))}
    {c : AST.MaxChainOn S} {edge} (h : Physical c A edge) (hs : units c ⊆ D) :
    Side c (pack D A) edge := by
  have mem i : AST.unitOf c i ∈ D := hs (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  constructor
  · intro he
    obtain ⟨j,hj⟩ := h.1 he
    refine ⟨j,fun i => ⟨?_,?_⟩⟩
    · intro hi
      by_contra! lt
      obtain ⟨C,hC⟩ := unit_ne c i
      have k : C ∈ AST.dom (c.mem j) := hj ▸
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2 hC,unit_sub_side c i hC⟩
      exact Finset.disjoint_left.mp (earlier_disjoint c lt) k hC
    · intro le
      apply Finset.mem_filter.mpr
      refine ⟨mem i,?_⟩
      intro C hc
      have k := dom_mono c le (unit_sub c i hc)
      rw [← hj] at k
      exact (Finset.mem_inter.mp k).1
  · intro he i hi
    obtain ⟨C,hC⟩ := unit_ne c i
    exact Finset.disjoint_left.mp (h.2 he) ((Finset.mem_filter.mp hi).2 hC) (unit_sub_side c i hC)

theorem phys_cover {t} {S A : Finset (Fin t)} {c : AST.MaxChainOn S} {edge}
    (h : Physical c A edge) {C} (ha : C ∈ A) (hs : C ∈ S) :
    ∃ i, C ∈ AST.unitOf c i ∧ AST.unitOf c i ⊆ A := by
  by_cases he : edge
  · obtain ⟨j,hj⟩ := h.1 he
    obtain ⟨i,le,hi⟩ := dom_covered c j (hj ▸ Finset.mem_inter.mpr ⟨ha,hs⟩)
    refine ⟨i,hi,fun x hx => ?_⟩
    have k := dom_mono c le (unit_sub c i hx)
    rw [← hj] at k
    exact (Finset.mem_inter.mp k).1
  · exact (Finset.disjoint_left.mp (h.2 he) ha hs).elim

theorem cycles_mono {t} {A B : Finset (Finset (Fin t))} (h : A ⊆ B) : cycles A ⊆ cycles B := by
  intro x hx
  obtain ⟨U,hu,hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨U,h hu,hx⟩

theorem atom_eq {t} {B : Finset (Finset (Fin t))} {A} (b : FamilyOn B A)
    {U V} (hu : U ∈ B) (hv : V ∈ B) {C} (u : C ∈ U) (v : C ∈ V) : U = V := by
  by_contra hn
  exact Finset.disjoint_left.mp (b.sep hu hv hn) u v

theorem cycles_apart {t} {B H K : Finset (Finset (Fin t))} {A} (b : FamilyOn B A)
    (h : H ⊆ B) (k : K ⊆ B) (s : Disjoint H K) : Disjoint (cycles H) (cycles K) := by
  apply Finset.disjoint_left.mpr
  intro C u v
  obtain ⟨U,hu,cu⟩ := Finset.mem_biUnion.mp u
  obtain ⟨V,hv,cv⟩ := Finset.mem_biUnion.mp v
  exact Finset.disjoint_left.mp s hu (atom_eq b (h hu) (k hv) cu cv ▸ hv)

theorem cycles_rem {t} {B : Finset (Finset (Fin t))} {A} (hB : FamilyOn B A)
    {T : Finset Node} {b : Node → Finset (Finset (Fin t))} {I}
    (hi : b I ⊆ B) (ht : ∀ J ∈ T, b J ⊆ B) :
    cycles (remBag T b I) = remBag T (fun J => cycles (b J)) I := by
  ext C
  constructor
  · intro h
    obtain ⟨U,hu,cu⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hu,no⟩ := Finset.mem_sdiff.mp hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨U,hu,cu⟩,?_⟩
    intro k
    obtain ⟨J,hj,k⟩ := Finset.mem_biUnion.mp k
    obtain ⟨V,hv,cv⟩ := Finset.mem_biUnion.mp k
    have eq := atom_eq hB (hi hu) (ht J (Finset.mem_filter.mp hj).1 hv) cu cv
    exact no (Finset.mem_biUnion.mpr ⟨J,hj,eq ▸ hv⟩)
  · intro h
    obtain ⟨hc,no⟩ := Finset.mem_sdiff.mp h
    obtain ⟨U,hu,cu⟩ := Finset.mem_biUnion.mp hc
    refine Finset.mem_biUnion.mpr ⟨U,Finset.mem_sdiff.mpr ⟨hu,?_⟩,cu⟩
    intro k
    obtain ⟨J,hj,h'⟩ := Finset.mem_biUnion.mp k
    exact no (Finset.mem_biUnion.mpr ⟨J,hj,Finset.mem_biUnion.mpr ⟨U,h',cu⟩⟩)

section FaceBags
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool} {F : Finset (AST.AV t (n / 2))}
local notation "P" => AST.setP L pos
local notation "M" => AST.setM L pos
local notation "E" => AST.setE L pos
local notation "D" => AST.ordUnits L pos cL cR
local notation "B" => AST.labels L pos cL cR

theorem vertex_physical (hf : F ∈ AST.piece n L pos cL cR gX gY) {v} (hv : v ∈ F) :
    Physical cL (AST.prim v) (AST.lo v = 0) ∧ Physical cR (AST.prim v) (AST.hi v = n/2+1) ∧
      AST.prim v ⊆ P ∪ M ∪ E := by
  have vv := (pieceFace hf).1 v hv
  have ⟨l,r,_,_⟩ := (piece_spec.mp hf).2 v hv
  have ⟨pm,pe,_⟩ := kinds_disjoint (L := L) (pos := pos)
  have dl : Disjoint E P := (pe.mono_left Finset.subset_union_left).symm
  have dr : Disjoint E M := (pe.mono_left Finset.subset_union_right).symm
  have notBoth := vv.1.2.2
  by_cases left : AST.lo v = 0
  · have nr : AST.hi v ≠ n/2+1 := fun h => notBoth ⟨left,h⟩
    obtain ⟨s,x,_⟩ := vv.2.2.1 left
    obtain ⟨j,hj⟩ := l left
    refine ⟨⟨fun _ => ⟨j,?_⟩,fun h => (h left).elim⟩,⟨fun h => (nr h).elim,fun _ => ?_⟩,?_⟩
    · rw [hj,dom_restr,x]
    · exact (Finset.disjoint_union_left.mpr ⟨pm,dr⟩).mono_left s
    · exact s.trans (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
  · by_cases right : AST.hi v = n/2+1
    · obtain ⟨s,_,y⟩ := vv.2.2.2.1 right
      obtain ⟨j,hj⟩ := r right
      refine ⟨⟨fun h => (left h).elim,fun _ => ?_⟩,⟨fun _ => ⟨j,?_⟩,fun h => (h right).elim⟩,?_⟩
      · exact (Finset.disjoint_union_left.mpr ⟨pm.symm,dl⟩).mono_left s
      · rw [hj,dom_restr,y]
      · exact s.trans (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
    · have le := vv.1.2.1
      have s := (vv.2.2.2.2.1 ⟨by omega,by omega⟩).1
      exact ⟨⟨fun h => (left h).elim,fun _ => dl.mono_left s⟩,
        ⟨fun h => (right h).elim,fun _ => dr.mono_left s⟩,s.trans Finset.subset_union_right⟩

theorem vertex_profile (hf : F ∈ AST.piece n L pos cL cR gX gY) {v} (hv : v ∈ F) :
    Profile n cL cR (interval v) (pack D (AST.prim v)) ∧
      cycles (pack D (AST.prim v)) = AST.prim v := by
  obtain ⟨l,r,s⟩ := vertex_physical hf hv
  have left : units cL ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have right : units cR ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  refine ⟨⟨Finset.filter_subset _ _,phys_side l left,phys_side r right⟩,Finset.Subset.antisymm ?_ ?_⟩
  · intro C hc
    obtain ⟨U,hu,cu⟩ := Finset.mem_biUnion.mp hc
    exact (Finset.mem_filter.mp hu).2 cu
  · intro C hc
    rcases Finset.mem_union.mp (s hc) with pm|e
    · rcases Finset.mem_union.mp pm with p|m
      · obtain ⟨i,hi,u⟩ := phys_cover l hc p
        exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr
          ⟨left (Finset.mem_image_of_mem _ (Finset.mem_univ i)),u⟩,hi⟩
      · obtain ⟨i,hi,u⟩ := phys_cover r hc m
        exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr
          ⟨right (Finset.mem_image_of_mem _ (Finset.mem_univ i)),u⟩,hi⟩
    · exact Finset.mem_biUnion.mpr ⟨{C},Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ e),Finset.singleton_subset_iff.mpr hc⟩,
        Finset.mem_singleton_self _⟩
end FaceBags

section FacetTree
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool} {F : Finset (AST.AV t (n / 2))}

noncomputable def primAt {t m : ℕ} (F : Finset (AST.AV t m)) (I : Node) : Finset (Fin t) :=
  (F.filter (fun v => (AST.lo v, AST.hi v) = I)).biUnion AST.prim

noncomputable def bagF (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool)
    (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    (F : Finset (AST.AV t (n / 2))) (I : Node) : Finset (Finset (Fin t)) :=
  if I = root (n / 2) then AST.labels L pos cL cR else pack (AST.ordUnits L pos cL cR) (primAt F I)

theorem primAt_eq (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    primAt F (AST.lo v, AST.hi v) = AST.prim v := by
  unfold primAt
  have he : (F.filter (fun u => (AST.lo u, AST.hi u) = (AST.lo v, AST.hi v))) = {v} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hu,h⟩ => iv_inj hf hu hv h, by rintro rfl; exact ⟨hv,rfl⟩⟩
  rw [he, Finset.singleton_biUnion]

theorem iv_nonroot (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    (AST.lo v, AST.hi v) ≠ root (n / 2) := fun e =>
  (hf.1 v hv).1.2.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem root_notin (hf : AST.IsAllocFace n L pos F) : root (n / 2) ∉ AST.ivs F := by
  intro h
  obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h
  exact iv_nonroot hf hv e

theorem bagF_root : bagF n L pos cL cR F (root (n / 2)) = AST.labels L pos cL cR := by
  unfold bagF
  exact if_pos rfl

theorem bagF_iv (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    bagF n L pos cL cR F (AST.lo v, AST.hi v) = pack (AST.ordUnits L pos cL cR) (AST.prim v) := by
  unfold bagF
  rw [if_neg (iv_nonroot hf hv), primAt_eq hf hv]

theorem bagF_sub (I : Node) : bagF n L pos cL cR F I ⊆ AST.labels L pos cL cR := by
  unfold bagF
  split_ifs
  · exact le_rfl
  · exact (Finset.filter_subset _ _).trans (ord_labels cL cR)

theorem bagF_ord (hf : AST.IsAllocFace n L pos F) {J} (hJ : J ∈ AST.ivs F) :
    bagF n L pos cL cR F J ⊆ AST.ordUnits L pos cL cR := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hJ
  rw [bagF_iv hf hv]
  exact Finset.filter_subset _ _

theorem pack_mono {t} {D : Finset (Finset (Fin t))} {A A' : Finset (Fin t)} (h : A ⊆ A') :
    pack D A ⊆ pack D A' := by
  intro U hU
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hU
  exact Finset.mem_filter.mpr ⟨h1,h2.trans h⟩

theorem facet_deco (ho : AST.OpenA n L pos) (hp : F ∈ AST.piece n L pos cL cR gX gY) :
    Decoration (n / 2) (AST.ivs F) (AST.labels L pos cL cR) (AST.adj n L pos cL cR)
      (bagF n L pos cL cR F) where
  valid := (tree_intervals (pieceFace hp)).1
  lam := (tree_intervals (pieceFace hp)).2
  top := bagF_root
  mon := by
    intro J K hJ hK hJK
    have hf := pieceFace hp
    rcases Finset.mem_insert.mp hK with rfl|hK'
    · rw [bagF_root]
      exact bagF_sub J
    rcases Finset.mem_insert.mp hJ with rfl|hJ'
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hK'
      have vv := (hf.1 v hv).1
      exfalso
      obtain ⟨h1,h2⟩ := hJK
      change AST.lo v ≤ 0 at h1
      change n / 2 + 1 ≤ AST.hi v at h2
      exact vv.2.2 ⟨by omega, by have := vv.2.1; omega⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hK'
    rw [bagF_iv hf hu, bagF_iv hf hv]
    exact pack_mono (prim_sub hf hu hv hJK)
  sep := by
    intro J K hJ hK hap
    have hf := pieceFace hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hK
    rw [bagF_iv hf hu, bagF_iv hf hv]
    have hne : u ≠ v := by
      rintro rfl
      exact not_apart_self (hf.1 u hu).1.1.le hap
    have dj := (hf.2 u hu v hv hne).2.2.1 hap
    apply Finset.disjoint_left.mpr
    intro U h1 h2
    obtain ⟨x,hx⟩ := (ord_family cL cR).ne U (Finset.mem_filter.mp h1).1
    exact Finset.disjoint_left.mp dj ((Finset.mem_filter.mp h1).2 hx) ((Finset.mem_filter.mp h2).2 hx)
  mass := by
    intro I hI
    have hf := pieceFace hp
    rcases Finset.mem_insert.mp hI with rfl|hI'
    · rw [bagF_root, root_weight cL cR ho]
      simp [width, root]
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI'
    rw [bagF_iv hf hv]
    obtain ⟨prof,cyc⟩ := vertex_profile hp hv
    apply (WEIGHT cL cR prof (hf.1 v hv).1).mpr
    rw [cyc]
    exact (hf.1 v hv).2.1

theorem facet_nodes_card (pc : AST.PCPure) (ho : AST.OpenA n L pos)
    (hF : AST.IsPieceFacet n L pos cL cR gX gY F) :
    (nodes (n / 2) (AST.ivs F)).card = (AST.labels L pos cL cR).card := by
  have hf := pieceFace hF.1
  show (insert (root (n / 2)) (AST.ivs F)).card = _
  rw [Finset.card_insert_of_notMem (root_notin hf), AST.ivs, Finset.card_image_of_injOn (iv_inj hf),
    FACETCARD pc ho hF, labels_card cL cR ho]

theorem cycles_bag_iv (hp : F ∈ AST.piece n L pos cL cR gX gY) {v} (hv : v ∈ F) :
    cycles (bagF n L pos cL cR F (AST.lo v, AST.hi v)) = AST.prim v := by
  rw [bagF_iv (pieceFace hp) hv]
  exact (vertex_profile hp hv).2

theorem resid_cycles (ho : AST.OpenA n L pos) (hp : F ∈ AST.piece n L pos cL cR gX gY)
    {I} (hI : I ∈ nodes (n / 2) (AST.ivs F)) :
    AST.resid F I = cycles (remBag (AST.ivs F) (bagF n L pos cL cR F) I) := by
  have hf := pieceFace hp
  rw [cycles_rem (labels_family cL cR) (bagF_sub I) (fun J _ => bagF_sub J)]
  unfold AST.resid
  congr 1
  · dsimp only
    rcases Finset.mem_insert.mp hI with rfl|hI'
    · rw [if_pos rfl, bagF_root]
      exact ((LABELS cL cR ho).2.1).symm
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI'
      rw [if_neg (iv_nonroot hf hv), cycles_bag_iv hp hv]
      exact primAt_eq hf hv
  · ext x
    constructor
    · intro hx
      obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hv,hin⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_biUnion.mpr ⟨(AST.lo v, AST.hi v),
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv, hin⟩, ?_⟩
      show x ∈ cycles (bagF n L pos cL cR F (AST.lo v, AST.hi v))
      rw [cycles_bag_iv hp hv]; exact hx
    · intro hx
      obtain ⟨J,hJ,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hJ,hin⟩ := Finset.mem_filter.mp hJ
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hJ
      change x ∈ cycles (bagF n L pos cL cR F (AST.lo v, AST.hi v)) at hx
      rw [cycles_bag_iv hp hv] at hx
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv,hin⟩, hx⟩

theorem resid_sub_prim (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    AST.resid F (AST.lo v, AST.hi v) ⊆ AST.prim v := by
  rw [resid_at hf hv]
  exact Finset.sdiff_subset

theorem FACET_TREE (pc : AST.PCPure) (ho : AST.OpenA n L pos)
    (hF : AST.IsPieceFacet n L pos cL cR gX gY F) :
    AST.IsWTree n L pos cL cR (AST.ivs F) (AST.resid F) := by
  have hp := hF.1
  have hf := pieceFace hp
  have d := facet_deco (cL := cL) (cR := cR) ho hp
  obtain ⟨tag, hbij, hrem, hkids⟩ := d.ONELABEL (facet_nodes_card pc ho hF)
  have hres : ∀ I ∈ nodes (n / 2) (AST.ivs F), AST.resid F I = tag I := by
    intro I hI
    rw [resid_cycles ho hp hI, hrem I hI]
    simp [cycles]
  have hin : ∀ I ∈ nodes (n / 2) (AST.ivs F), tag I ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) I :=
    fun I hI => (hrem I hI) ▸ Finset.mem_singleton_self _
  have uL : units cL ⊆ AST.ordUnits L pos cL cR := Finset.subset_union_left.trans Finset.subset_union_left
  have uR : units cR ⊆ AST.ordUnits L pos cL cR := Finset.subset_union_right.trans Finset.subset_union_left
  have memL : ∀ i, AST.unitOf cL i ∈ units cL := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have memR : ∀ i, AST.unitOf cR i ∈ units cR := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have leftv : ∀ v ∈ F, ∀ j, AST.unitOf cL j ⊆ AST.prim v → AST.lo v = 0 := by
    intro v hv j hs
    by_contra h
    obtain ⟨C,hC⟩ := unit_ne cL j
    exact Finset.disjoint_left.mp ((vertex_physical hp hv).1.2 h) (hs hC) (unit_sub_side cL j hC)
  have rightv : ∀ v ∈ F, ∀ j, AST.unitOf cR j ⊆ AST.prim v → AST.hi v = n / 2 + 1 := by
    intro v hv j hs
    by_contra h
    obtain ⟨C,hC⟩ := unit_ne cR j
    exact Finset.disjoint_left.mp ((vertex_physical hp hv).2.1.2 h) (hs hC) (unit_sub_side cR j hC)

  have inBagL : ∀ J ∈ nodes (n / 2) (AST.ivs F), ∀ i j, i ≤ j → AST.unitOf cL j ⊆ cycles (bagF n L pos cL cR F J) →
      AST.unitOf cL i ∈ bagF n L pos cL cR F J := by
    intro J hJ i j hij hs
    rcases Finset.mem_insert.mp hJ with rfl|hJ'
    · rw [bagF_root]; exact ord_labels cL cR (uL (memL i))
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ'
    rw [cycles_bag_iv hp hu] at hs
    rw [bagF_iv hf hu]
    obtain ⟨k,hk⟩ := (phys_side (vertex_physical hp hu).1 uL).1 (leftv u hu j hs)
    have hj : AST.unitOf cL j ∈ pack (AST.ordUnits L pos cL cR) (AST.prim u) :=
      Finset.mem_filter.mpr ⟨uL (memL j), hs⟩
    exact (hk i).mpr (hij.trans ((hk j).mp hj))
  have inBagR : ∀ J ∈ nodes (n / 2) (AST.ivs F), ∀ i j, i ≤ j → AST.unitOf cR j ⊆ cycles (bagF n L pos cL cR F J) →
      AST.unitOf cR i ∈ bagF n L pos cL cR F J := by
    intro J hJ i j hij hs
    rcases Finset.mem_insert.mp hJ with rfl|hJ'
    · rw [bagF_root]; exact ord_labels cL cR (uR (memR i))
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ'
    rw [cycles_bag_iv hp hu] at hs
    rw [bagF_iv hf hu]
    obtain ⟨k,hk⟩ := (phys_side (vertex_physical hp hu).2.1 uR).1 (rightv u hu j hs)
    have hj : AST.unitOf cR j ∈ pack (AST.ordUnits L pos cL cR) (AST.prim u) :=
      Finset.mem_filter.mpr ⟨uR (memR j), hs⟩
    exact (hk i).mpr (hij.trans ((hk j).mp hj))
  -- the residual sits inside the bag's cycles
  have residBag : ∀ I ∈ nodes (n / 2) (AST.ivs F), AST.resid F I ⊆ cycles (bagF n L pos cL cR F I) := by
    intro I hI
    rw [resid_cycles ho hp hI]
    intro x hx
    obtain ⟨U,hU,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨U,(Finset.mem_sdiff.mp hU).1,hx⟩
  have firstLe : ∀ {S : Finset (Fin t)} (z k : Idx S), z.val = 0 → z ≤ k := by
    intro S z k hz
    rw [Fin.le_def]; omega
  refine ⟨(tree_intervals hf).1, (tree_intervals hf).2, hbij.congr (fun I hI => (hres I hI).symm),
    fun I hI => by rw [hres I hI]; exact hkids I hI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro j I hI hlab
    rcases Finset.mem_insert.mp hI with rfl|hI'
    · rfl
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI'
    exact leftv v hv j (hlab ▸ resid_sub_prim hf hv)
  ·
    intro i j hij I hI J hJ hIl hJl
    have hx : AST.unitOf cL i ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) I := by
      rw [← hIl, hres I hI]; exact hin I hI
    have hb : AST.unitOf cL i ∈ bagF n L pos cL cR F J :=
      inBagL J hJ i j hij.le (hJl ▸ residBag J hJ)
    have hincl := (d.locate hJ hI hx).mp hb
    have hne : I ≠ J := by
      rintro rfl
      exact (ne_of_lt hij) (units_inj cL (hIl.symm.trans hJl))
    exact ⟨hne, hincl.1, hincl.2⟩
  ·
    intro j I hI hlab
    rcases Finset.mem_insert.mp hI with rfl|hI'
    · rfl
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI'
    exact rightv v hv j (hlab ▸ resid_sub_prim hf hv)
  ·
    intro i j hij I hI J hJ hIl hJl
    have hx : AST.unitOf cR i ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) I := by
      rw [← hIl, hres I hI]; exact hin I hI
    have hb : AST.unitOf cR i ∈ bagF n L pos cL cR F J :=
      inBagR J hJ i j hij.le (hJl ▸ residBag J hJ)
    have hincl := (d.locate hJ hI hx).mp hb
    have hne : I ≠ J := by
      rintro rfl
      exact (ne_of_lt hij) (units_inj cR (hIl.symm.trans hJl))
    exact ⟨hne, hincl.1, hincl.2⟩
  ·
    intro I hI hfirst J hJ hJI h0
    obtain ⟨z,hz,hzI⟩ := hfirst
    have hJn : J ∈ nodes (n / 2) (AST.ivs F) := Finset.mem_insert_of_mem hJ
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    have hx : AST.unitOf cL z ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) I := by
      rw [hzI, hres I hI]; exact hin I hI
    have hb : AST.unitOf cL z ∈ bagF n L pos cL cR F (AST.lo u, AST.hi u) := by
      rw [bagF_iv hf hu]
      obtain ⟨k,hk⟩ := (phys_side (vertex_physical hp hu).1 uL).1 h0
      exact (hk z).mpr (firstLe z k hz)
    have hincl := (d.locate hJn hI hx).mp hb
    exact hJI.1 (incl_antisymm ⟨hJI.2.1, hJI.2.2⟩ hincl)
  ·
    intro h0 J hJ hJ0
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨j,_⟩ := (vertex_physical hp hu).1.1 hJ0
    have := j.isLt
    omega
  ·
    intro I hI hfirst J hJ hJI h0
    obtain ⟨z,hz,hzI⟩ := hfirst
    have hJn : J ∈ nodes (n / 2) (AST.ivs F) := Finset.mem_insert_of_mem hJ
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    have hx : AST.unitOf cR z ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) I := by
      rw [hzI, hres I hI]; exact hin I hI
    have hb : AST.unitOf cR z ∈ bagF n L pos cL cR F (AST.lo u, AST.hi u) := by
      rw [bagF_iv hf hu]
      obtain ⟨k,hk⟩ := (phys_side (vertex_physical hp hu).2.1 uR).1 h0
      exact (hk z).mpr (firstLe z k hz)
    have hincl := (d.locate hJn hI hx).mp hb
    exact hJI.1 (incl_antisymm ⟨hJI.2.1, hJI.2.2⟩ hincl)
  ·
    intro h0 J hJ hJ0
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨j,_⟩ := (vertex_physical hp hu).2.1.1 hJ0
    have := j.isLt
    omega
  ·
    intro hN
    have hroot : root (n / 2) ∈ nodes (n / 2) (AST.ivs F) := Finset.mem_insert_self _ _
    have hg : AST.guard L pos cL cR ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) (root (n / 2)) := by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [bagF_root]; unfold AST.labels; rw [if_neg hN]; exact Finset.mem_insert_self _ _
      · intro h
        obtain ⟨J,hJ,hg⟩ := Finset.mem_biUnion.mp h
        exact guard_fresh cL cR (bagF_ord hf (Finset.mem_filter.mp hJ).1 hg)
    rw [hrem _ hroot] at hg
    exact (hres _ hroot).trans (Finset.mem_singleton.mp hg).symm
end FacetTree

end ATBAux

end HXFACETKEYAux
