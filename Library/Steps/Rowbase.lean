/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shend
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace RowBase

open F1 F16 Relation

/-- a complex with at most two points in each face and at least two points, whose edge graph is connected, is pure and shellable, of dimension 1 -/
def GRAPH : Prop :=
  ∀ (V : Type) [LinearOrder V] (K : Finset (Finset V)), IsComplex K → (∀ s ∈ K, s.card ≤ 2) → (∃ u v, u ≠ v ∧ {u} ∈ K ∧ {v} ∈ K) →
    (∀ u v, {u} ∈ K → {v} ∈ K → ReflTransGen (fun x y => x ≠ y ∧ ({x, y} : Finset V) ∈ K) u v) → SHL.Shellable K ∧ dim K = 1

/-- for every finite irreducible Coxeter system and each colouring, if the matrix `(cos (π / m i j))` (zero diagonal) has an eigenvector with
all entries positive for the eigenvalue `cos (π / n)`, then the bicoloured product has order `n` -/
def COXNUM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (n : ℕ) (v : B → ℝ),
     (∀ i, 0 < v i) → (F9.cosMatrix M).mulVec v = Real.cos (Real.pi / n) • v → χ.order = n

/-- the Coxeter number of the matrix `M` is `n`: for every finite system with this matrix and each colouring -/
def OrderIs {n : ℕ} (M : CoxeterMatrix (Fin n)) (h : ℕ) : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs), χ.order = h

def UNIT_ROWBASE : Prop := GRAPH ∧ COXNUM ∧ OrderIs CoxeterMatrix.E₇ 18 ∧ OrderIs CoxeterMatrix.E₈ 30 ∧ OrderIs CoxeterMatrix.H₄ 30

end RowBase

namespace RowBase

open F1 F16 Relation

/-! ### the graph lemma -/

/-- **growth**: if each proper nonempty part `T` of a finite family `E` of sets has a member of `E` outside `T` that meets a member of `T`, then `E` has an order in which each member
but the first meets an earlier one (here: its initial pieces of each length `n`) -/
theorem grow {V : Type} [DecidableEq V] {E : Finset (Finset V)} (hE : E.Nonempty)
    (h : ∀ T ⊆ E, T.Nonempty → T ≠ E → ∃ e ∈ E, e ∉ T ∧ ∃ f ∈ T, (f ∩ e).Nonempty) (n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ E.card) :
    ∃ l : List (Finset V), l.Nodup ∧ (∀ e ∈ l, e ∈ E) ∧ l.length = n ∧ ∀ i < n, 0 < i → ∃ k < i, (l.getD k ∅ ∩ l.getD i ∅).Nonempty := by
  induction n, h1 using Nat.le_induction with
  | base =>
    obtain ⟨e, he⟩ := hE
    exact ⟨[e], List.nodup_singleton e, fun x hx => by rwa [List.mem_singleton.1 hx], rfl, fun i hi h0 => by omega⟩
  | succ n h1 ih =>
    obtain ⟨l, hl, hlE, hlen, hch⟩ := ih (by omega)
    have hT : l.toFinset.card = n := by rw [List.toFinset_card_of_nodup hl, hlen]
    obtain ⟨e, he, hel, f, hf, hfe⟩ := h l.toFinset (fun x hx => hlE x (List.mem_toFinset.1 hx)) (Finset.card_pos.1 (by omega)) (fun h' => by rw [h'] at hT; omega)
    rw [List.mem_toFinset] at hel hf
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hf
    refine ⟨l ++ [e], List.nodup_append.2 ⟨hl, List.nodup_singleton e, fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact fun h' => hel (h' ▸ ha)⟩,
      fun x hx => (List.mem_append.1 hx).elim (hlE x) fun hx => by rwa [List.mem_singleton.1 hx], by simp [hlen], fun i hi h0 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · obtain ⟨m, hm, hm'⟩ := hch i hi h0
      exact ⟨m, hm, by rwa [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]⟩
    · refine ⟨k, by omega, ?_⟩
      rw [List.getD_append _ _ _ _ hk, List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem _ _ hk]
      simpa [hlen] using hfe

/-- two different pairs with a common point meet in the second without one point -/
theorem pair_inter {V : Type} [DecidableEq V] {A B : Finset V} (hA : A.card = 2) (hB : B.card = 2) (hne : A ≠ B) (h : (A ∩ B).Nonempty) : ∃ x ∈ B, A ∩ B = B.erase x := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨hzA, hzB⟩ := Finset.mem_inter.1 hz
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show (B.erase z).card = 1 by rw [Finset.card_erase_of_mem hzB, hB])
  have hxB : x ∈ B ∧ x ≠ z := by have := hx.symm ▸ Finset.mem_singleton_self x; exact ⟨(Finset.mem_erase.1 this).2, (Finset.mem_erase.1 this).1⟩
  have hBe : B = {z, x} := by rw [← Finset.insert_erase hzB, hx]
  have hxA : x ∉ A := fun hxA => hne (Finset.eq_of_subset_of_card_le (hBe ▸ Finset.insert_subset hzA (Finset.singleton_subset_iff.2 hxA)) (by omega)).symm
  refine ⟨x, hxB.1, Finset.ext fun y => ?_⟩
  rw [Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h' => hxA (h' ▸ h1), h2⟩
  · rintro ⟨h1, h2⟩
    rw [hBe, Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | h2
    · exact ⟨hzA, hzB⟩
    · exact absurd h2 h1

/-- **a connected graph is shellable** (new proof, by `grow` and `pair_inter`) -/
theorem connected_graph {V : Type} [LinearOrder V] {K : Finset (Finset V)} (hK : IsComplex K) (hcard : ∀ s ∈ K, s.card ≤ 2) (htwo : ∃ u v, u ≠ v ∧ {u} ∈ K ∧ {v} ∈ K)
    (hcon : ∀ u v, {u} ∈ K → {v} ∈ K → ReflTransGen (fun x y => x ≠ y ∧ ({x, y} : Finset V) ∈ K) u v) : SHL.Shellable K ∧ dim K = 1 := by
  classical
  let E := K.filter fun s => s.card = 2
  have hE : ∀ s, s ∈ E ↔ s ∈ K ∧ s.card = 2 := fun s => Finset.mem_filter
  have pt : ∀ s ∈ K, ∀ v ∈ s, {v} ∈ K := fun s hs v hv => hK.2 s hs _ (Finset.singleton_subset_iff.2 hv)
  -- each point is on an edge
  have cover : ∀ v, {v} ∈ K → ∃ e ∈ E, v ∈ e := fun v hv => by
    obtain ⟨a, b, hab, ha, hb⟩ := htwo
    obtain ⟨w, hwv, hw⟩ : ∃ w, w ≠ v ∧ {w} ∈ K := by
      rcases eq_or_ne a v with rfl | h
      · exact ⟨b, hab.symm, hb⟩
      · exact ⟨a, h, ha⟩
    rcases (hcon v w hv hw).cases_head with h | ⟨y, ⟨h1, h2⟩, -⟩
    · exact absurd h.symm hwv
    · exact ⟨_, (hE _).2 ⟨h2, Finset.card_pair h1⟩, Finset.mem_insert_self v {y}⟩
  have hne : E.Nonempty := by obtain ⟨a, -, -, ha, -⟩ := htwo; obtain ⟨e, he, -⟩ := cover a ha; exact ⟨e, he⟩
  -- connectedness gives the growth
  have step : ∀ T ⊆ E, T.Nonempty → T ≠ E → ∃ e ∈ E, e ∉ T ∧ ∃ f ∈ T, (f ∩ e).Nonempty := by
    rintro T hT ⟨f, hf⟩ hTE
    by_contra! hno
    obtain ⟨e, he, heT⟩ := Finset.exists_of_ssubset (hT.ssubset_of_ne hTE)
    obtain ⟨x, hx⟩ : f.Nonempty := Finset.card_pos.1 (by rw [((hE f).1 (hT hf)).2]; norm_num)
    obtain ⟨y, hy⟩ : e.Nonempty := Finset.card_pos.1 (by rw [((hE e).1 he).2]; norm_num)
    have key : ∀ z, ReflTransGen (fun x y => x ≠ y ∧ ({x, y} : Finset V) ∈ K) x z → ∃ g ∈ T, z ∈ g := fun z hz => by
      induction hz with
      | refl => exact ⟨f, hf, hx⟩
      | @tail b c _ hbc ih =>
        obtain ⟨g, hg, hbg⟩ := ih
        have hm : ({b, c} : Finset V) ∈ E := (hE _).2 ⟨hbc.2, Finset.card_pair hbc.1⟩
        by_cases h : ({b, c} : Finset V) ∈ T
        · exact ⟨_, h, by simp⟩
        · have h' := hno _ hm h g hg
          exact absurd (Finset.mem_inter.2 ⟨hbg, Finset.mem_insert_self b {c}⟩) (h' ▸ Finset.notMem_empty b)
    obtain ⟨g, hg, hyg⟩ := key y (hcon x y (pt _ ((hE f).1 (hT hf)).1 x hx) (pt _ ((hE e).1 he).1 y hy))
    exact absurd (Finset.mem_inter.2 ⟨hyg, hy⟩) (hno e he heT g hg ▸ Finset.notMem_empty y)
  obtain ⟨l, hl, hlE, hlen, hch⟩ := grow hne step E.card (Finset.card_pos.2 hne) le_rfl
  have hall : ∀ e, e ∈ E → e ∈ l := fun e he => by
    have : l.toFinset = E := Finset.eq_of_subset_of_card_le (fun x hx => hlE x (List.mem_toFinset.1 hx)) (by rw [List.toFinset_card_of_nodup hl, hlen])
    exact List.mem_toFinset.1 (this ▸ he)
  have hg : ∀ i (h : i < E.card), l.getD i ∅ = l[i]'(hlen ▸ h) := fun i h => List.getD_eq_getElem _ _ (hlen ▸ h)
  have hF : ∀ i < E.card, l.getD i ∅ ∈ E := fun i h => by rw [hg i h]; exact hlE _ (List.getElem_mem _)
  have hdim : dim K = 1 := by
    obtain ⟨e, he⟩ := hne
    have : K.sup Finset.card = 2 := le_antisymm (Finset.sup_le hcard) (((hE e).1 he).2 ▸ Finset.le_sup (f := Finset.card) ((hE e).1 he).1)
    unfold dim; rw [this]; norm_num
  refine ⟨⟨E.card, fun i => l.getD i ∅, Finset.card_pos.2 hne, fun s => ⟨fun hs => ?_, fun ⟨i, hi, hsi⟩ => hK.2 _ ((hE _).1 (hF i hi)).1 _ hsi⟩, fun i hi => ?_, fun i j hij hj => ?_⟩, hdim⟩
  · obtain ⟨e, he, hse⟩ : ∃ e ∈ E, s ⊆ e := by
      rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · obtain ⟨e, he⟩ := hne; exact ⟨e, he, Finset.empty_subset e⟩
      by_cases h2 : s.card = 2
      · exact ⟨s, (hE s).2 ⟨hs, h2⟩, subset_rfl⟩
      · obtain ⟨e, he, hve⟩ := cover v (pt s hs v hv)
        have h1 : s = {v} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hv) (by have := hcard s hs; rw [Finset.card_singleton]; omega)).symm
        exact ⟨e, he, h1 ▸ Finset.singleton_subset_iff.2 hve⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hall e he)
    exact ⟨i, hlen ▸ hi, by simpa only [hg i (hlen ▸ hi)] using hse⟩
  · rw [((hE _).1 (hF i hi)).2, hdim]; norm_num
  · have hne' : ∀ k < j, l.getD k ∅ ≠ l.getD j ∅ := fun k hk h => by
      rw [hg k (hk.trans hj), hg j hj] at h
      exact hk.ne ((List.Nodup.getElem_inj_iff hl).1 h)
    have meet : ∀ k < j, (l.getD k ∅ ∩ l.getD j ∅).Nonempty → ∃ x ∈ l.getD j ∅, l.getD k ∅ ∩ l.getD j ∅ = (l.getD j ∅).erase x := fun k hk h =>
      pair_inter ((hE _).1 (hF k (hk.trans hj))).2 ((hE _).1 (hF j hj)).2 (hne' k hk) h
    refine ⟨hne' i hij, ?_⟩
    rcases (l.getD i ∅ ∩ l.getD j ∅).eq_empty_or_nonempty with h0 | h
    · obtain ⟨k, hk, h⟩ := hch j hj (by omega)
      exact ⟨k, hk, by show l.getD i ∅ ∩ l.getD j ∅ ⊆ _; rw [h0]; exact Finset.empty_subset _, meet k hk h⟩
    · exact ⟨i, hij, Finset.inter_subset_left, meet i hij h⟩

/-! ### the Coxeter number from one positive eigenvector -/

section Perron
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

omit [DecidableEq B] in
/-- two eigenvectors of a symmetric matrix with all entries positive have the same eigenvalue -/
theorem eigen_unique [Nonempty B] {N : Matrix B B ℝ} (hN : N.IsSymm) {v w : B → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) {a b : ℝ}
    (ha : N.mulVec v = a • v) (hb : N.mulVec w = b • w) : a = b := by
  have h1 : w ⬝ᵥ N.mulVec v = N.mulVec w ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hN.eq]
  rw [ha, hb, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  exact mul_right_cancel₀ (Finset.sum_pos (fun i _ => mul_pos (hw i) (hv i)) Finset.univ_nonempty).ne' h1

theorem order_eq (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (n : ℕ) (v : B → ℝ) (hv : ∀ i, 0 < v i)
    (he : (F9.cosMatrix M).mulVec v = Real.cos (Real.pi / n) • v) : χ.order = n := by
  obtain ⟨w, hw, hw', -⟩ := F9.lemmaAW_perron cs ((F16.Glue.isIrreducible_iff_F9 M).mp hM) (F16.Glue.toF9 χ)
  have : Nonempty B := hM.1
  have h := eigen_unique (F9.Plane.cosMatrix_isSymm (M := M)) hv hw he hw'
  rw [← F16.Glue.order_eq_F9] at h
  have hr : ∀ m : ℕ, Real.pi / m ∈ Set.Icc 0 Real.pi := fun m => by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Real.pi_pos.le]
    · exact div_le_self Real.pi_pos.le (by exact_mod_cast hm)
  have h2 := Real.injOn_cos (hr n) (hr χ.order) h
  rw [div_eq_mul_inv, div_eq_mul_inv] at h2
  have h3 := inv_injective (mul_left_cancel₀ Real.pi_ne_zero h2)
  exact_mod_cast h3.symm

/-- a diagram in which each node but one has a neighbour of smaller depth is connected -/
theorem irr_of {n : ℕ} {M : CoxeterMatrix (Fin n)} (o : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (hpar : ∀ i, i ≠ o → dep (par i) < dep i ∧ M i (par i) ≠ 2 ∧ i ≠ par i) : IsIrreducible M := by
  have reach : ∀ d, ∀ i, dep i = d → (coxeterGraph M).Reachable i o := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      by_cases hio : i = o
      · rw [hio]
      · obtain ⟨h1, h2, h3⟩ := hpar i hio
        exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h3, .inl h2⟩)).trans (ih _ (hi ▸ h1) (par i) rfl)
  exact ⟨⟨o⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨o, fun i => (reach _ i rfl).symm⟩⟩

end Perron

/-! ### the three positive vectors: `sin (k t)` along the arms of the diagram -/

section Values

/-- the entries on an arm -/
theorem s2 (t : ℝ) : Real.sin (2 * t) = 2 * Real.cos t * Real.sin t := by rw [Real.sin_two_mul]; ring
theorem s3 (t : ℝ) : Real.sin (3 * t) = ((2 * Real.cos t) ^ 2 - 1) * Real.sin t := by
  rw [show 3 * t = 2 * t + t by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]; ring
theorem s4 (t : ℝ) : Real.sin (4 * t) = ((2 * Real.cos t) ^ 3 - 2 * (2 * Real.cos t)) * Real.sin t := by
  rw [show 4 * t = 2 * (2 * t) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]; ring
theorem s5 (t : ℝ) : Real.sin (5 * t) = ((2 * Real.cos t) ^ 4 - 3 * (2 * Real.cos t) ^ 2 + 1) * Real.sin t := by
  have h : Real.sin (5 * t) + Real.sin (3 * t) = 2 * Real.cos t * Real.sin (4 * t) := by
    rw [show 5 * t = 4 * t + t by ring, show 3 * t = 4 * t - t by ring, Real.sin_add, Real.sin_sub]; ring
  rw [s3, s4] at h; linear_combination h

theorem c4 (t : ℝ) : 2 * Real.cos (4 * t) = (2 * Real.cos t) ^ 4 - 4 * (2 * Real.cos t) ^ 2 + 2 := by
  rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring
theorem c6 (t : ℝ) : 2 * Real.cos (6 * t) = (2 * Real.cos t) ^ 6 - 6 * (2 * Real.cos t) ^ 4 + 9 * (2 * Real.cos t) ^ 2 - 2 := by
  rw [show 6 * t = 2 * (3 * t) by ring, Real.cos_two_mul, Real.cos_three_mul]; ring

/-- `c = 2 cos (π/18)`: `2 cos 6t = 1` -/
theorem rel18 : (2 * Real.cos (Real.pi / 18)) ^ 6 - 6 * (2 * Real.cos (Real.pi / 18)) ^ 4 + 9 * (2 * Real.cos (Real.pi / 18)) ^ 2 - 3 = 0 := by
  have h := c6 (Real.pi / 18)
  rw [show 6 * (Real.pi / 18) = Real.pi / 3 by ring, Real.cos_pi_div_three] at h
  linear_combination -h

/-- `c = 2 cos (π/30)`: `2 cos 10t = 1`, `2 cos 10t + 2 cos 2t = 2 cos 6t * 2 cos 4t`, and `c² ≠ 3` -/
theorem rel30 : (2 * Real.cos (Real.pi / 30)) ^ 8 - 7 * (2 * Real.cos (Real.pi / 30)) ^ 6 + 14 * (2 * Real.cos (Real.pi / 30)) ^ 4 - 8 * (2 * Real.cos (Real.pi / 30)) ^ 2 + 1 = 0 := by
  set t := Real.pi / 30 with ht
  have h : 2 * Real.cos (10 * t) + 2 * Real.cos (2 * t) = (2 * Real.cos (6 * t)) * (2 * Real.cos (4 * t)) := by
    rw [show 10 * t = 6 * t + 4 * t by ring, show 2 * t = 6 * t - 4 * t by ring, Real.cos_add, Real.cos_sub]; ring
  rw [show 10 * t = Real.pi / 3 by rw [ht]; ring, Real.cos_pi_div_three, Real.cos_two_mul, c4, c6] at h
  have h1 : Real.cos (Real.pi / 6) < Real.cos t :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by rw [ht]; positivity) (by linarith [Real.pi_pos]) (by rw [ht]; linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at h1
  have h3 : (2 * Real.cos t) ^ 2 - 3 ≠ 0 := by
    have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
    have : 0 < (2 * Real.cos t) ^ 2 - 3 := by nlinarith
    exact this.ne'
  refine (mul_eq_zero.1 ?_).resolve_left h3
  linear_combination -h

theorem sin_pos {t : ℝ} (ht : 0 < t) {k : ℝ} (hk : 0 < k) (h : k * t < Real.pi) : 0 < Real.sin (k * t) := Real.sin_pos_of_pos_of_lt_pi (by positivity) h

/-- **type `E_7`** -/
theorem e7 : OrderIs CoxeterMatrix.E₇ 18 := by
  intro W _ _ cs χ
  have hM : IsIrreducible CoxeterMatrix.E₇ := irr_of 3 ![2, 3, 3, 3, 3, 4, 5] ![2, 1, 1, 0, 1, 2, 3] (by decide)
  set t := Real.pi / 18 with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have p1 : 0 < Real.sin t := by have := sin_pos ht0 one_pos (by rw [ht]; linarith [Real.pi_pos]); rwa [one_mul] at this
  have p2 : 0 < Real.sin (2 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  have p3 : 0 < Real.sin (3 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  have p4 : 0 < Real.sin (4 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  refine order_eq cs hM χ 18 ![Real.sin t * Real.sin (2 * t) * Real.sin (4 * t), Real.sin t * Real.sin (3 * t) * Real.sin (4 * t), Real.sin (2 * t) * Real.sin (2 * t) * Real.sin (4 * t),
    Real.sin (2 * t) * Real.sin (3 * t) * Real.sin (4 * t), Real.sin (3 * t) * Real.sin (2 * t) * Real.sin (3 * t), Real.sin (2 * t) * Real.sin (2 * t) * Real.sin (3 * t), Real.sin t * Real.sin (2 * t) * Real.sin (3 * t)] ?_ ?_
  · intro i; fin_cases i <;> simp <;> positivity
  · have h := rel18
    rw [← ht] at h
    rw [show Real.pi / ((18 : ℕ) : ℝ) = t by rw [ht]; norm_num]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, F9.cosMatrix, CoxeterMatrix.E₇]
    all_goals simp only [s2, s3, s4]
    all_goals first
      | ring1
      | linear_combination (-(Real.cos t * Real.sin t ^ 3)) * h

/-- **type `E_8`** -/
theorem e8 : OrderIs CoxeterMatrix.E₈ 30 := by
  intro W _ _ cs χ
  have hM : IsIrreducible CoxeterMatrix.E₈ := irr_of 3 ![2, 3, 3, 3, 3, 4, 5, 6] ![2, 1, 1, 0, 1, 2, 3, 4] (by decide)
  set t := Real.pi / 30 with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have p1 : 0 < Real.sin t := by have := sin_pos ht0 one_pos (by rw [ht]; linarith [Real.pi_pos]); rwa [one_mul] at this
  have p2 : 0 < Real.sin (2 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  have p3 : 0 < Real.sin (3 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  have p4 : 0 < Real.sin (4 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  have p5 : 0 < Real.sin (5 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  refine order_eq cs hM χ 30 ![Real.sin t * Real.sin (2 * t) * Real.sin (5 * t), Real.sin t * Real.sin (3 * t) * Real.sin (5 * t), Real.sin (2 * t) * Real.sin (2 * t) * Real.sin (5 * t),
    Real.sin (2 * t) * Real.sin (3 * t) * Real.sin (5 * t), Real.sin (4 * t) * Real.sin (2 * t) * Real.sin (3 * t), Real.sin (3 * t) * Real.sin (2 * t) * Real.sin (3 * t),
    Real.sin (2 * t) * Real.sin (2 * t) * Real.sin (3 * t), Real.sin t * Real.sin (2 * t) * Real.sin (3 * t)] ?_ ?_
  · intro i; fin_cases i <;> simp <;> positivity
  · have h := rel30
    rw [← ht] at h
    rw [show Real.pi / ((30 : ℕ) : ℝ) = t by rw [ht]; norm_num]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, F9.cosMatrix, CoxeterMatrix.E₈]
    all_goals simp only [s2, s3, s4, s5]
    all_goals first
      | ring1
      | linear_combination (-(1 / 2) * Real.sin t ^ 3) * h

/-- **type `H_4`** (`φ = 2 cos (π/5) = 2 cos 6t`) -/
theorem h4 : OrderIs CoxeterMatrix.H₄ 30 := by
  intro W _ _ cs χ
  have hM : IsIrreducible CoxeterMatrix.H₄ := irr_of 0 ![0, 0, 1, 2] ![0, 1, 2, 3] (by decide)
  set t := Real.pi / 30 with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have p1 : 0 < Real.sin t := by have := sin_pos ht0 one_pos (by rw [ht]; linarith [Real.pi_pos]); rwa [one_mul] at this
  have p2 : 0 < Real.sin (2 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  have p3 : 0 < Real.sin (3 * t) := sin_pos ht0 (by norm_num) (by rw [ht]; linarith [Real.pi_pos])
  have pc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by rw [ht]; linarith [Real.pi_pos]⟩
  refine order_eq cs hM χ 30 ![2 * Real.cos t * Real.sin t, 2 * Real.cos t * Real.sin (2 * t), 2 * Real.cos t * Real.sin (3 * t), (1 + √5) / 2 * Real.sin (3 * t)] ?_ ?_
  · intro i; fin_cases i <;> simp <;> positivity
  · have h := rel30
    rw [← ht] at h
    have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have h6 := c6 t
    rw [show 6 * t = Real.pi / 5 by rw [ht]; ring, Real.cos_pi_div_five] at h6
    rw [show Real.pi / ((30 : ℕ) : ℝ) = t by rw [ht]; norm_num]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, F9.cosMatrix, CoxeterMatrix.H₄]
    all_goals simp only [s2, s3]
    all_goals first
      | ring1
      | linear_combination (1 / 2 * Real.sin t) * h + (1 / 2 * Real.sin t * ((2 * Real.cos t) ^ 2 - 1)) * h6 + (1 / 8 * Real.sin t * ((2 * Real.cos t) ^ 2 - 1)) * h5

end Values

end RowBase

theorem RowBase.unitProof_ROWBASE : RowBase.UNIT_ROWBASE :=
  ⟨fun _ _ _ hK h2 h h' => RowBase.connected_graph hK h2 h h', fun _ _ _ _ _ _ _ cs hM χ n v hv he => RowBase.order_eq cs hM χ n v hv he, RowBase.e7, RowBase.e8, RowBase.h4⟩
