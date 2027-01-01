/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Fckosz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
/-! ## Module 1: forms of one degree with only the trivial common zero are a regular sequence; the dimension of the quotient;
first syzygies. -/

namespace N3LAST
open MvPolynomial FCKOSZ

abbrev Po (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- Only the origin is a common zero. -/
def OnlyZero {n : ℕ} (f : Fin n → Po n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (f i) = 0) → x = 0

theorem high_mem {n : ℕ} (I : Ideal (Po n)) (h : ∀ x : Fin n → ℂ, (∀ p ∈ I, eval x p = 0) → x = 0) :
    ∃ N, ∀ d, N ≤ d → ∀ p : Po n, p.IsHomogeneous d → p ∈ I := by
  have h1 : idealOfVars (Fin n) ℂ ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
    intro x hx
    have h0 : x = 0 := h x fun p hp => by
      have := (mem_zeroLocus_iff.1 hx) p hp
      rwa [aeval_eq_eval] at this
    subst h0; simp
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h1 (fg_idealOfVars _ _)
  refine ⟨N, fun d hd p hp => hN ((mem_pow_idealOfVars_iff N p).2 fun s hs => ?_)⟩
  have h3 : s.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.1 hs)
  rw [h3]; exact hd

theorem exchange {n D : ℕ} (hD : 1 ≤ D) {I : Ideal (Po n)} (hI : Homog I) {f g : Po n} (hf : f.IsHomogeneous D) (hg : g.IsHomogeneous D)
    (hreg : ∀ x, g * x ∈ I → x ∈ I) (hgN : ∃ N, ∀ d, N ≤ d → ∀ p : Po n, p.IsHomogeneous d → p ∈ I ⊔ Ideal.span {g})
    (hfN : ∃ N, ∀ d, N ≤ d → ∀ p : Po n, p.IsHomogeneous d → p ∈ I ⊔ Ideal.span {f}) : ∀ x, f * x ∈ I → x ∈ I := by
  obtain ⟨N1, h1⟩ := hgN
  obtain ⟨N2, h2⟩ := hfN
  have hz : ∀ (J : Ideal (Po n)) (d : ℕ), (∀ p : Po n, p.IsHomogeneous d → p ∈ J) → Module.finrank ℂ (piece J d) = 0 := by
    intro J d hJ
    have : piece J d = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
      rw [Submodule.mem_bot]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ p hp)
    rw [this, finrank_bot]
  have hk : ∀ d, max N1 N2 ≤ d → Module.finrank ℂ (LinearMap.ker (mulD I hf d)) = 0 := by
    intro d hd
    have a1 := dim_step hI hg rfl d
    have a2 := dim_step hI hf rfl d
    rw [ker_of_reg hg hreg, hz _ (d + D) (h1 _ (by have := le_max_left N1 N2; omega))] at a1
    rw [hz _ (d + D) (h2 _ (by have := le_max_right N1 N2; omega))] at a2
    omega
  have hh : ∀ e, ∀ x : Po n, x.IsHomogeneous e → f * x ∈ I → x ∈ I := by
    intro e x hx hfx
    let k := max N1 N2
    have hgk : ∀ j, ∀ y : Po n, g ^ j * y ∈ I → y ∈ I := by
      intro j
      induction j with
      | zero => intro y hy; simpa using hy
      | succ j ih => intro y hy; apply ih; apply hreg; rw [← mul_assoc, ← pow_succ']; exact hy
    apply hgk k
    have hdeg : (g ^ k * x).IsHomogeneous (D * k + e) := (hg.pow k).mul hx
    have hle : max N1 N2 ≤ D * k + e := by
      have : k ≤ D * k := Nat.le_mul_of_pos_left k hD
      exact this.trans (Nat.le_add_right _ _)
    have h3 := Submodule.finrank_eq_zero.1 (hk _ hle)
    have h4 : (⟨Ideal.Quotient.mk I (g ^ k * x), mem_piece.2 ⟨_, hdeg, rfl⟩⟩ : piece I (D * k + e)) ∈ LinearMap.ker (mulD I hf (D * k + e)) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change Ideal.Quotient.mk I f * Ideal.Quotient.mk I (g ^ k * x) = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, show f * (g ^ k * x) = g ^ k * (f * x) by ring]
      exact I.mul_mem_left _ hfx
    rw [h3, Submodule.mem_bot] at h4
    exact Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val h4)
  intro x hx
  rw [← sum_homogeneousComponent x]
  refine Ideal.sum_mem _ fun d _ => hh d _ (homogeneousComponent_isHomogeneous d x) ?_
  rw [← comp_mul f x hf d]; exact hI _ _ hx

/-- The linear form with coefficients `a`. -/
noncomputable def lin {n : ℕ} (a : Fin n → ℂ) : Po n := ∑ i, C (a i) * X i

theorem eval_lin {n : ℕ} (a x : Fin n → ℂ) : eval x (lin a) = ∑ i, a i * x i := by
  unfold lin; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C, eval_X]

theorem lin_homog {n : ℕ} (a : Fin n → ℂ) : (lin a).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have := (isHomogeneous_C (Fin n) (a i)).mul (isHomogeneous_X ℂ i)
  rwa [zero_add] at this

theorem avoid {n : ℕ} (I : Ideal (Po n)) (hI : ∀ x : Fin n → ℂ, (∀ p ∈ I, eval x p = 0) → ∀ c : ℂ, ∀ p ∈ I, eval (c • x) p = 0)
    (f : Po n) (hf0 : eval 0 f = 0) (h : ∀ x : Fin n → ℂ, (∀ p ∈ I, eval x p = 0) → eval x f = 0 → x = 0) :
    ∃ a : Fin n → ℂ, ∀ x : Fin n → ℂ, (∀ p ∈ I, eval x p = 0) → ∑ i, a i * x i = 0 → x = 0 := by
  classical
  let L : (Fin n → ℂ) →ₗ[ℂ] Po n :=
    { toFun := lin
      map_add' := fun a b => by unfold lin; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, C_add, add_mul]
      map_smul' := fun c a => by
        unfold lin; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by
          rw [Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, smul_eq_C_mul]; rfl }
  have hfin := I.finite_minimalPrimes_of_isNoetherianRing
  let U : Ideal (Po n) → Subspace ℂ (Fin n → ℂ) := fun p => (p.restrictScalars ℂ).comap L
  let s : Finset (Subspace ℂ (Fin n → ℂ)) := (hfin.toFinset.image U).filter fun u => u ≠ ⊤
  have hs : (⊤ : Subspace ℂ (Fin n → ℂ)) ∉ s := fun h => (Finset.mem_filter.1 h).2 rfl
  have h1 := Subspace.biUnion_ne_univ_of_top_notMem hs
  obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem _).1 h1
  refine ⟨a, fun x hx hax => ?_⟩
  by_contra hx0
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hx0 (funext hcon)
  let φ : Po n →+* Polynomial ℂ := eval₂Hom Polynomial.C fun i => Polynomial.C (x i) * Polynomial.X
  have hφ : ∀ (p : Po n) (c : ℂ), (φ p).eval c = eval (c • x) p := by
    intro p c
    have : (Polynomial.evalRingHom c).comp φ = eval (c • x) := by
      apply MvPolynomial.ringHom_ext
      · intro b; simp [φ]
      · intro i
        simp only [φ, RingHom.comp_apply, eval₂Hom_X', Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, eval_X, Pi.smul_apply, smul_eq_mul]
        ring
    exact RingHom.congr_fun this p
  let q : Ideal (Po n) := RingHom.ker φ
  let m : Ideal (Po n) := RingHom.ker (eval (0 : Fin n → ℂ))
  have hq : q.IsPrime := RingHom.ker_isPrime φ
  have hm : m.IsPrime := RingHom.ker_isPrime _
  have hXq : ∀ i, x i ≠ 0 → (X i : Po n) ∉ q := by
    intro i hi hX
    have h2 := hφ (X i) 1
    rw [RingHom.mem_ker.1 hX] at h2
    simp at h2; exact hi h2.symm
  have hIq : I ≤ q := by
    intro p hp
    rw [RingHom.mem_ker]
    apply Polynomial.funext
    intro c; rw [hφ, hI x hx c p hp, Polynomial.eval_zero]
  have hqm : q ≤ m := by
    intro p hp
    have h2 := hφ p 0
    rw [RingHom.mem_ker.1 hp, zero_smul] at h2
    rw [RingHom.mem_ker, ← h2, Polynomial.eval_zero]
  obtain ⟨p', hp', hp'q⟩ := Ideal.exists_minimalPrimes_le hIq
  have hp'p : p'.IsPrime := hp'.1.1
  have haq : lin a ∈ q := by
    rw [RingHom.mem_ker]
    apply Polynomial.funext
    intro c
    rw [hφ, eval_lin, Polynomial.eval_zero]
    have : ∑ i, a i * (c • x) i = c * ∑ i, a i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hax, mul_zero]
  have hap : lin a ∉ p' := by
    intro hcon
    apply ha
    have hne : U p' ≠ ⊤ := by
      intro ht
      apply hXq i0 hi0
      apply hp'q
      have h3 : (Pi.single i0 1 : Fin n → ℂ) ∈ U p' := by rw [ht]; trivial
      have h4 : lin (Pi.single i0 1 : Fin n → ℂ) ∈ p' := h3
      have h5 : lin (Pi.single i0 1 : Fin n → ℂ) = X i0 := by
        unfold lin
        rw [Finset.sum_eq_single i0]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hj; exact absurd (Finset.mem_univ _) hj
      rwa [h5] at h4
    refine Set.mem_iUnion₂.2 ⟨U p', Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨p', hfin.mem_toFinset.2 hp', rfl⟩, hne⟩, hcon⟩
  have hpm : p' ≤ m := hp'q.trans hqm
  have hmin : m ∈ (p' ⊔ Ideal.span {f}).minimalPrimes := by
    refine ⟨⟨hm, sup_le hpm ?_⟩, ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; exact hf0
    · rintro r ⟨hr, hr2⟩ -
      intro z hz
      have := hr
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) r, mem_vanishingIdeal_iff]
      intro y hy
      have hy' : ∀ w ∈ r, eval y w = 0 := fun w hw => by
        have := (mem_zeroLocus_iff.1 hy) w hw
        rwa [aeval_eq_eval] at this
      have : y = 0 := h y (fun w hw => hy' w (hr2 (Ideal.mem_sup_left (hp'.1.2 hw)))) (hy' f (hr2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))))
      rw [this, aeval_eq_eval]; exact hz
  have hht := Ideal.map_height_le_one_of_mem_minimalPrimes hmin
  have hcm : ∀ J : Ideal (Po n), p' ≤ J → (J.map (Ideal.Quotient.mk p')).comap (Ideal.Quotient.mk p') = J := fun J hJ => Ideal.comap_map_mk hJ
  have hq' : (q.map (Ideal.Quotient.mk p')).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hp'q)
  have l1 : (⊥ : Ideal (Po n ⧸ p')) < q.map (Ideal.Quotient.mk p') := by
    rw [bot_lt_iff_ne_bot]
    intro hb
    have := hcm q hp'q
    rw [hb, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
    exact hap (this ▸ haq)
  have l2 : q.map (Ideal.Quotient.mk p') < m.map (Ideal.Quotient.mk p') := by
    refine lt_of_le_of_ne (Ideal.map_mono hqm) fun hb => ?_
    have h6 := hcm q hp'q
    rw [hb, hcm m hpm] at h6
    apply hXq i0 hi0
    rw [← h6, RingHom.mem_ker]; simp
  have g1 := Ideal.height_strict_mono_of_isPrime l1
  have g2 := Ideal.height_strict_mono_of_isPrime l2
  have g3 : (1 : ℕ∞) ≤ (q.map (Ideal.Quotient.mk p')).height := Order.one_le_iff_ne_zero.2 (ne_bot_of_gt g1)
  exact absurd hht (not_le.2 (lt_of_le_of_lt g3 g2))

/-! ### Forms with only the trivial common zero are a regular sequence -/

theorem sub_comp {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (h : A * B = 1) (p : Po n) : sub B (sub A p) = p := by
  have h1 : (sub B).comp (sub A) = AlgHom.id ℂ (Po n) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    have e1 : sub A (X i) = comb A X i := aeval_X _ i
    have e2 : (fun j => sub B (X j)) = comb B (X : Fin n → Po n) := funext fun j => aeval_X _ j
    rw [e1, map_comb, e2, comb_comb, h, comb_one]
  exact AlgHom.congr_fun h1 p

theorem reg_equiv {n : ℕ} (φ ψ : Po n →ₐ[ℂ] Po n) (h1 : ∀ p, φ (ψ p) = p) (h2 : ∀ p, ψ (φ p) = p) {f : Fin n → Po n} (hf : IsReg f) :
    IsReg fun i => φ (f i) := by
  have hJ : ∀ k x, x ∈ Jc (fun i => φ (f i)) k → ψ x ∈ Jc f k := by
    intro k x hx
    have : Jc (fun i => φ (f i)) k ≤ (Jc f k).comap ψ := by
      unfold Jc
      rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, h2]
      exact Ideal.subset_span ⟨j, hj, rfl⟩
    exact this hx
  have hJ' : ∀ k x, x ∈ Jc f k → φ x ∈ Jc (fun i => φ (f i)) k := by
    intro k x hx
    have : Jc f k ≤ (Jc (fun i => φ (f i)) k).comap φ := by
      unfold Jc
      rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact Ideal.subset_span ⟨j, hj, rfl⟩
    exact this hx
  intro i x hx
  have h3 := hJ _ _ hx
  rw [map_mul, h2] at h3
  have h4 := hJ' _ _ (hf i _ h3)
  rwa [h1] at h4

theorem homog_scale {n D : ℕ} {p : Po n} (hp : p.IsHomogeneous D) (c : ℂ) (x : Fin n → ℂ) : eval (c • x) p = c ^ D * eval x p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : ∑ i, s i = D := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.1 hs)
  have h2 : ∏ i, (c • x) i ^ s i = c ^ D * ∏ i, x i ^ s i := by
    rw [← h1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [h2]; ring

theorem reg_lin {n D : ℕ} (hD : 1 ≤ D) (a : Fin n → Fin n → ℂ) (h : OnlyZero fun i => lin (a i) ^ D) : IsReg fun i => lin (a i) ^ D := by
  have hdet : IsUnit (Matrix.of a).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv
    apply h
    intro i
    have := congrFun hv0 i
    rw [map_pow, eval_lin]
    have e : ∑ j, a i j * v j = 0 := this
    rw [e, zero_pow (by omega)]
  have hinv : (Matrix.of a) * (Matrix.of a)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv' : (Matrix.of a)⁻¹ * (Matrix.of a) = 1 := Matrix.nonsing_inv_mul _ hdet
  have h1 := reg_equiv (sub (Matrix.of a)) (sub (Matrix.of a)⁻¹) (sub_comp _ _ hinv') (sub_comp _ _ hinv) (reg_pow (n := n) D)
  have h2 : (fun i => sub (Matrix.of a) ((X i : Po n) ^ D)) = fun i => lin (a i) ^ D := by
    funext i
    rw [map_pow]
    congr 1
    exact aeval_X _ i
  rwa [h2] at h1

theorem Jc_eq_of {n : ℕ} {f g : Fin n → Po n} {k : ℕ} (h : ∀ j : Fin n, j.val < k → f j = g j) : Jc f k = Jc g k := by
  unfold Jc
  congr 1
  ext p
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, h j hj⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (h j hj).symm⟩

theorem mem_span_eval {n : ℕ} {ι : Type*} {f : ι → Po n} {x : Fin n → ℂ} (h : ∀ i, eval x (f i) = 0) : ∀ p ∈ Ideal.span (Set.range f), eval x p = 0 := by
  intro p hp
  have : Ideal.span (Set.range f) ≤ RingHom.ker (eval x) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact h i
  exact this hp

theorem hsop_reg_aux {D : ℕ} (hD : 1 ≤ D) : ∀ (k n : ℕ) (f : Fin n → Po n), (∀ i, (f i).IsHomogeneous D) → OnlyZero f →
    (∃ s : Finset (Fin n), s.card ≤ k ∧ ∀ i, i ∉ s → ∃ a : Fin n → ℂ, f i = lin a ^ D) → IsReg f := by
  classical
  intro k
  induction k with
  | zero =>
    rintro n f hf h0 ⟨s, hs, hs'⟩
    have hs0 : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
    subst hs0
    choose a ha using fun i => hs' i (Finset.notMem_empty i)
    have : f = fun i => lin (a i) ^ D := funext ha
    rw [this] at h0 ⊢
    exact reg_lin hD a h0
  | succ k ih =>
    rintro n f hf h0 ⟨s, hs, hs'⟩
    rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · exact ih n f hf h0 ⟨s, by rw [he]; simp, hs'⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
    let I : Ideal (Po (m + 1)) := Ideal.span (Set.range fun j : {j // j ≠ i} => f j)
    have hIz : ∀ x : Fin (m + 1) → ℂ, (∀ p ∈ I, eval x p = 0) ↔ ∀ j, j ≠ i → eval x (f j) = 0 := by
      intro x
      constructor
      · intro h j hj; exact h _ (Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · intro h; exact mem_span_eval fun j => h j.1 j.2
    obtain ⟨a, ha⟩ := avoid I (by
        intro x hx c
        rw [hIz] at hx ⊢
        intro j hj; rw [homog_scale (hf j), hx j hj, mul_zero]) (f i) (by
        have := homog_scale (hf i) 0 0
        rwa [zero_smul, zero_pow (by omega), zero_mul] at this) (by
        intro x hx hxi
        apply h0
        intro j
        by_cases hj : j = i
        · rw [hj]; exact hxi
        · exact (hIz x).1 hx j hj)
    let f' : Fin (m + 1) → Po (m + 1) := Function.update f i (lin a ^ D)
    have hlin : (lin a ^ D : Po (m + 1)).IsHomogeneous D := by have := (lin_homog a).pow D; rwa [one_mul] at this
    have hf' : ∀ j, (f' j).IsHomogeneous D := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [f', Function.update_self]; exact hlin
      · simp only [f', Function.update_of_ne hj]; exact hf j
    have h0' : OnlyZero f' := by
      intro x hx
      apply ha x
      · rw [hIz]
        intro j hj
        have := hx j
        simp only [f', Function.update_of_ne hj] at this; exact this
      · have := hx i
        simp only [f', Function.update_self, map_pow] at this
        rw [← eval_lin]; exact (pow_eq_zero_iff (by omega)).1 this
    have hreg' : IsReg f' := by
      refine ih _ f' hf' h0' ⟨s.erase i, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hi]; omega
      · intro j hj
        by_cases hji : j = i
        · subst hji; exact ⟨a, by simp only [f', Function.update_self]⟩
        · obtain ⟨b, hb⟩ := hs' j fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
          exact ⟨b, by simp only [f', Function.update_of_ne hji]; exact hb⟩
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
    have hσ : σ (Fin.last m) = i := Equiv.swap_apply_right _ _
    have hσ' : ∀ j, j ≠ Fin.last m → σ j ≠ i := fun j hj h => hj (σ.injective (h.trans hσ.symm))
    have hrange : ∀ g : Fin (m + 1) → Po (m + 1), Jc (fun j => g (σ j)) (m + 1) = Jc g (m + 1) := by
      intro g
      rw [Jc_range, Jc_range]; congr 1; exact σ.surjective.range_comp g
    have hr1 : IsReg fun j => f' (σ j) := reg_change hD hf' (fun j => hf' _) (hrange f').symm hreg'
    have hsame : ∀ j, j ≠ Fin.last m → f' (σ j) = f (σ j) := fun j hj => by
      simp only [f', Function.update_of_ne (hσ' j hj)]
    have hJ : ∀ k, k ≤ m → Jc (fun j => f' (σ j)) k = Jc (fun j => f (σ j)) k := by
      intro k hk
      exact Jc_eq_of fun j hj => hsame j fun h => by rw [h, Fin.val_last] at hj; omega
    have hr2 : IsReg fun j => f (σ j) := by
      intro j x hx
      by_cases hj : j = Fin.last m
      · subst hj
        rw [Fin.val_last] at hx ⊢
        have hIe : ∀ g : Fin (m + 1) → Po (m + 1), Jc (fun j => g (σ j)) m ⊔ Ideal.span {g (σ (Fin.last m))} = Jc g (m + 1) := by
          intro g
          rw [← hrange g]
          exact (Jc_succ (fun j => g (σ j)) (Fin.last m)).symm
        refine exchange hD (I := Jc (fun j => f (σ j)) m) (f := f (σ (Fin.last m))) (g := lin a ^ D) (homog_Jc (fun j => hf _) m (by omega)) (hf _) hlin ?_ ?_ ?_ x hx
        · intro y hy
          have := hr1 (Fin.last m) y
          simp only [Fin.val_last] at this
          rw [hJ m le_rfl] at this
          apply this
          simp only [hσ, f', Function.update_self]; exact hy
        · have h3 := hIe f'
          rw [hJ m le_rfl, hσ, show f' i = lin a ^ D from Function.update_self _ _ _] at h3
          rw [h3, Jc_range]
          exact high_mem _ fun y hy => h0' y fun j => hy _ (Ideal.subset_span ⟨j, rfl⟩)
        · rw [hIe f, Jc_range]
          exact high_mem _ fun y hy => h0 y fun j => hy _ (Ideal.subset_span ⟨j, rfl⟩)
      · have hjm : j.val ≤ m := by have := j.isLt; omega
        have := hr1 j x
        rw [hJ j.val hjm] at this
        apply this
        simp only [hsame j hj]; exact hx
    exact reg_change hD (fun j => hf _) hf (hrange f) hr2

/-- Forms of one degree `D ≥ 1`, as many as there are variables, with only the trivial common zero, are a regular sequence. -/
theorem hsop_reg {n D : ℕ} (hD : 1 ≤ D) (f : Fin n → Po n) (hf : ∀ i, (f i).IsHomogeneous D) (h0 : OnlyZero f) : IsReg f :=
  hsop_reg_aux hD n n f hf h0 ⟨Finset.univ, by simp, fun i hi => absurd (Finset.mem_univ i) hi⟩

/-! ### First syzygies of a regular sequence -/

theorem syz_aux {n : ℕ} (f : Fin n → Po n) (hf : IsReg f) : ∀ k ≤ n, ∀ h : Fin n → Po n, (∀ i, k ≤ i.val → h i = 0) → ∑ i, h i * f i = 0 →
    ∃ a : Fin n → Fin n → Po n, (∀ i j, a i j = - a j i) ∧ (∀ i, a i i = 0) ∧ ∀ i, h i = ∑ j, a i j * f j := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ h hh _
    exact ⟨fun _ _ => 0, fun _ _ => by simp, fun _ => rfl, fun i => by simp [hh i (Nat.zero_le _)]⟩
  | succ k ih =>
    intro hk h hh hs
    let κ : Fin n := ⟨k, hk⟩
    have hJ : Jc f k = Ideal.span (Set.range fun j : Fin n => if j.val < k then f j else 0) := by
      unfold Jc
      apply le_antisymm
      · rw [Ideal.span_le]; rintro _ ⟨j, hj, rfl⟩; exact Ideal.subset_span ⟨j, by simp [hj]⟩
      · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
        by_cases hj : j.val < k
        · simp only [hj, if_true]; exact Ideal.subset_span ⟨j, hj, rfl⟩
        · simp only [hj, if_false]; exact Ideal.zero_mem _
    have h1 : h κ ∈ Jc f k := by
      apply hf κ
      have h2 : f κ * h κ = - ∑ i ∈ Finset.univ.erase κ, h i * f i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ κ)] at hs
        linear_combination hs
      rw [h2]
      refine Submodule.neg_mem _ (Ideal.sum_mem _ fun i hi => ?_)
      have hne := Finset.ne_of_mem_erase hi
      by_cases hik : i.val < k
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hik, rfl⟩)
      · rw [hh i (by have : i.val ≠ k := fun h => hne (Fin.ext h); omega), zero_mul]; exact Ideal.zero_mem _
    rw [hJ, Ideal.mem_span_range_iff_exists_fun] at h1
    obtain ⟨b0, hb0⟩ := h1
    let b : Fin n → Po n := fun j => if j.val < k then b0 j else 0
    have hb : ∑ j, b j * f j = h κ := by
      rw [← hb0]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [b]; split_ifs <;> simp
    have hbκ : b κ = 0 := by simp [b, κ]
    let h' : Fin n → Po n := fun i => if i = κ then 0 else h i + b i * f κ
    have hs' : ∑ i, h' i * f i = 0 := by
      have e : ∀ i, h' i * f i = h i * f i + (b i * f i) * f κ - (if i = κ then h κ * f κ else 0) := by
        intro i
        simp only [h']
        split_ifs with hi
        · rw [hi, hbκ]; ring
        · ring
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, ← Finset.sum_mul, hb,
        Finset.sum_ite_eq' Finset.univ κ, if_pos (Finset.mem_univ κ)]; ring
    obtain ⟨a, a1, a2, a3⟩ := ih (by omega) h' (by
      intro i hi
      simp only [h']
      split_ifs with hik
      · rfl
      · have : k + 1 ≤ i.val := by have : i.val ≠ k := fun h => hik (Fin.ext h); omega
        rw [hh i this]; simp [b, show ¬ i.val < k by omega]) hs'
    refine ⟨fun i j => a i j + (if i = κ then b j else 0) - (if j = κ then b i else 0), fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · beta_reduce; rw [a1 i j]; ring
    · beta_reduce; rw [a2 i]; ring
    · have e : ∀ j, (a i j + (if i = κ then b j else 0) - (if j = κ then b i else 0)) * f j =
          a i j * f j + (if i = κ then b j * f j else 0) - (if j = κ then b i * f κ else 0) := by
        intro j
        split_ifs with h1 h2 h2
        · rw [h2]; ring
        · ring
        · rw [h2]; ring
        · ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← a3,
        Finset.sum_ite_eq' Finset.univ κ, if_pos (Finset.mem_univ κ)]
      simp only [h']
      split_ifs with hi
      · rw [hi, hbκ, hb]; ring
      · rw [Finset.sum_const_zero]; ring

/-- The relations between the members of a regular sequence are the trivial ones. -/
theorem syz {n : ℕ} (f : Fin n → Po n) (hf : IsReg f) (h : Fin n → Po n) (hs : ∑ i, h i * f i = 0) :
    ∃ a : Fin n → Fin n → Po n, (∀ i j, a i j = - a j i) ∧ (∀ i, a i i = 0) ∧ ∀ i, h i = ∑ j, a i j * f j :=
  syz_aux f hf n le_rfl h (fun i hi => absurd i.isLt (not_lt.2 hi)) hs

end N3LAST
end

section
/-! ## Module 2: the graded pieces of the quotient, flats and their residual groups, the Jacobian module and its character. -/

namespace N3LAST
open MvPolynomial FCKOSZ

/-! ### Decomposition of a graded quotient -/

/-- The projection of the quotient on the degree `d` part. -/
noncomputable def compQ {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (d : ℕ) : (Po n ⧸ I) →ₗ[ℂ] (Po n ⧸ I) :=
  Submodule.mapQ (I.restrictScalars ℂ) (I.restrictScalars ℂ) (homogeneousComponent d) (fun f hf => hI d f hf)

theorem compQ_mk {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (d : ℕ) (p : Po n) :
    compQ I hI d (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I (homogeneousComponent d p) := rfl

theorem pieces_internal {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (M : ℕ) (hM : ∀ d, M < d → piece I d = ⊥) :
    DirectSum.IsInternal fun d : Fin (M + 1) => piece I d := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro d
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
    have h1 : compQ I hI d (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I p := by
      rw [compQ_mk, homogeneousComponent_of_mem hp, if_pos rfl]
    have h2 : (⨆ j, ⨆ (_ : j ≠ d), piece I (j : ℕ)) ≤ LinearMap.ker (compQ I hI d) := by
      refine iSup₂_le fun j hj => ?_
      intro y hy
      obtain ⟨q, hq, rfl⟩ := mem_piece.1 hy
      rw [LinearMap.mem_ker, compQ_mk, homogeneousComponent_of_mem hq, if_neg fun h => hj (Fin.ext h.symm), map_zero]
    rw [← h1]; exact h2 hx'
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← sum_homogeneousComponent p, map_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    have h1 : Ideal.Quotient.mk I (homogeneousComponent d p) ∈ piece I d := mem_piece.2 ⟨_, homogeneousComponent_isHomogeneous d p, rfl⟩
    by_cases hd : M < d
    · rw [hM d hd, Submodule.mem_bot] at h1; rw [h1]; exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem (⟨d, by omega⟩ : Fin (M + 1)) h1

theorem quot_finite {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (M : ℕ) (hM : ∀ d, M < d → piece I d = ⊥) : FiniteDimensional ℂ (Po n ⧸ I) := by
  have h := (pieces_internal I hI M hM).submodule_iSup_eq_top
  have : FiniteDimensional ℂ (⨆ d : Fin (M + 1), piece I d : Submodule ℂ (Po n ⧸ I)) := inferInstance
  rw [h] at this
  exact Module.finite_def.2 (Module.finite_def.1 (Module.Finite.of_surjective (⊤ : Submodule ℂ (Po n ⧸ I)).subtype (fun x => ⟨⟨x, trivial⟩, rfl⟩)))

/-- The trace of a map that is a graded algebra map up to a scalar in each degree. -/
theorem trace_graded {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (M : ℕ) (hM : ∀ d, M < d → piece I d = ⊥) (T : (Po n ⧸ I) →ₗ[ℂ] (Po n ⧸ I))
    {φ : Po n →ₐ[ℂ] Po n} (hφ : Graded φ) (h : I ≤ I.comap φ) (c : ℕ → ℂ)
    (hT : ∀ d, ∀ p : Po n, p.IsHomogeneous d → T (Ideal.Quotient.mk I p) = c d • Ideal.Quotient.mk I (φ p)) :
    LinearMap.trace ℂ _ T = ∑ d ∈ Finset.range (M + 1), c d * gtr hφ I h d := by
  haveI := quot_finite I hI M hM
  have hmaps : ∀ d : Fin (M + 1), Set.MapsTo T (piece I d) (piece I d) := by
    intro d x hx
    obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
    rw [hT d p hp]
    exact Submodule.smul_mem _ _ (mem_piece.2 ⟨φ p, hφ _ _ hp, rfl⟩)
  rw [LinearMap.trace_eq_sum_trace_restrict (pieces_internal I hI M hM) hmaps, ← Fin.sum_univ_eq_sum_range (fun d => c d * gtr hφ I h d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold gtr
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
  apply Subtype.ext
  exact hT d p hp

/-! ### Linear substitutions and gradients -/

/-- The substitution `X_i ↦ ∑_j M i j X_j` for a matrix `M`: the polynomial `u ↦ p (M u)`. -/
noncomputable def lsub {K : Type} [CommRing K] {n d : ℕ} (M : Matrix (Fin n) (Fin d) K) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin d) K :=
  aeval fun i => ∑ j, C (M i j) * X j

theorem lsub_X {K : Type} [CommRing K] {n d : ℕ} (M : Matrix (Fin n) (Fin d) K) (i : Fin n) : lsub M (X i) = ∑ j, C (M i j) * X j := aeval_X _ i

theorem lsub_eq_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : lsub M = sub M := rfl

theorem eval_lsub {K : Type} [CommRing K] {n d : ℕ} (M : Matrix (Fin n) (Fin d) K) (p : MvPolynomial (Fin n) K) (u : Fin d → K) :
    eval u (lsub M p) = eval (M.mulVec u) p := by
  have : (eval u).comp (lsub M).toRingHom = eval (M.mulVec u) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change eval u (lsub M (C c)) = _
      rw [show lsub M (C c) = C c from (lsub M).commutes c, eval_C, eval_C]
    · intro i
      change eval u (lsub M (X i)) = _
      rw [lsub_X, map_sum, eval_X]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_C, eval_X]
  exact RingHom.congr_fun this p

theorem poly_ext {n : ℕ} {p q : Po n} (h : ∀ x, eval x p = eval x q) : p = q := MvPolynomial.funext h

theorem lsub_lsub {n d e : ℕ} (M : Matrix (Fin n) (Fin d) ℂ) (N : Matrix (Fin d) (Fin e) ℂ) (p : Po n) : lsub N (lsub M p) = lsub (M * N) p :=
  poly_ext fun x => by rw [eval_lsub, eval_lsub, eval_lsub, Matrix.mulVec_mulVec]

theorem lsub_homog {n d k : ℕ} (M : Matrix (Fin n) (Fin d) ℂ) {p : Po n} (hp : p.IsHomogeneous k) : (lsub M p).IsHomogeneous k := by
  have h := hp.aeval (fun i => ∑ j, C (M i j) * X j : Fin n → Po d) (n := 1) (fun i => by
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    have := (isHomogeneous_C (Fin d) (M i j)).mul (isHomogeneous_X ℂ j)
    rwa [zero_add] at this)
  rwa [one_mul] at h

/-- The gradient. -/
noncomputable def grad {n : ℕ} (p : Po n) : Fin n → Po n := fun i => pderiv i p

theorem grad_homog {n t : ℕ} {p : Po n} (hp : p.IsHomogeneous (t + 1)) (i : Fin n) : (grad p i).IsHomogeneous t := hp.pderiv

theorem pderiv_lsub {K : Type} [CommRing K] {n d : ℕ} (M : Matrix (Fin n) (Fin d) K) (p : MvPolynomial (Fin n) K) (j : Fin d) :
    pderiv j (lsub M p) = ∑ i, C (M i j) * lsub M (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show lsub M (C a) = C a from (lsub M).commutes a, pderiv_C]
    symm; refine Finset.sum_eq_zero fun i _ => ?_
    rw [pderiv_C, map_zero, mul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, mul_add]
  | mul_X p k hp =>
    have h1 : pderiv j (lsub M (X k)) = C (M k j) := by
      rw [lsub_X, map_sum, Finset.sum_eq_single j]
      · rw [pderiv_C_mul, pderiv_X_self, mul_one]
      · intro i _ hi
        rw [pderiv_C_mul, pderiv_X_of_ne hi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [map_mul, pderiv_mul, h1, hp, Finset.sum_mul]
    have h2 : ∀ i, C (M i j) * lsub M (pderiv i (p * X k)) = C (M i j) * lsub M (pderiv i p) * lsub M (X k) + (if i = k then C (M k j) * lsub M p else 0) := by
      intro i
      rw [pderiv_mul, map_add, map_mul, map_mul]
      split_ifs with h
      · subst h; rw [pderiv_X_self, map_one]; ring
      · rw [pderiv_X_of_ne (Ne.symm h), map_zero]; ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _)]
    ring

/-! ### Orthogonal actions, invariants and flats -/

section Flat
variable {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ)

/-- The action is orthogonal. -/
def Orth : Prop := ∀ g, ρ g * (ρ g).transpose = 1

/-- `p` is an invariant polynomial. -/
def InvPoly (p : Po n) : Prop := ∀ g, pact ρ g p = p

/-- The fixed space of the subgroup `H`. -/
def fixSp (H : Subgroup G) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ h ∈ H, (ρ h).mulVec v = v}
  add_mem' ha hb h hh := by rw [Matrix.mulVec_add, ha h hh, hb h hh]
  zero_mem' h _ := Matrix.mulVec_zero _
  smul_mem' c v hv h hh := by rw [Matrix.mulVec_smul, hv h hh]

/-- The pointwise stabilizer of `A`. -/
def ptStab (A : Submodule ℝ (Fin n → ℝ)) : Subgroup G where
  carrier := {g | ∀ v ∈ A, (ρ g).mulVec v = v}
  mul_mem' ha hb v hv := by rw [map_mul, ← Matrix.mulVec_mulVec, hb v hv, ha v hv]
  one_mem' v _ := by rw [map_one, Matrix.one_mulVec]
  inv_mem' {g} hg v hv := by
    have h1 := congrArg (ρ g⁻¹).mulVec (hg v hv)
    rwa [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec, eq_comm] at h1

/-- The columns of `B` are an orthonormal basis of `A` (real orthonormal coordinates on `A`). -/
def IsFrame {d : ℕ} (A : Submodule ℝ (Fin n → ℝ)) (B : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  B.transpose * B = 1 ∧ ∀ v, v ∈ A ↔ ∃ u, B.mulVec u = v

/-- The group `N = N_G(P_A)/P_A` of the flat `A`. -/
abbrev ResGrp (A : Submodule ℝ (Fin n → ℝ)) : Type := (Subgroup.normalizer (ptStab ρ A : Set G)) ⧸ (ptStab ρ A).subgroupOf (Subgroup.normalizer (ptStab ρ A : Set G))

/-- The complex matrix of a real matrix. -/
noncomputable abbrev cm {m k : Type*} (M : Matrix m k ℝ) : Matrix m k ℂ := M.map (algebraMap ℝ ℂ)

theorem cm_mul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (N : Matrix (Fin b) (Fin c) ℝ) : cm (M * N) = cm M * cm N := Matrix.map_mul

theorem cm_one {a : ℕ} : cm (1 : Matrix (Fin a) (Fin a) ℝ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem cm_transpose {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : cm M.transpose = (cm M).transpose := rfl

variable {ρ}

theorem Orth.mul_transpose (h : Orth ρ) (g : G) : cm (ρ g) * (cm (ρ g)).transpose = 1 := by
  rw [← cm_transpose, ← cm_mul, h g, cm_one]

theorem pact_eq (g : G) (p : Po n) : pact ρ g p = lsub (cm (ρ g⁻¹)) p := rfl

theorem InvPoly.eval_eq {p : Po n} (h : InvPoly ρ p) (g : G) (x : Fin n → ℂ) : eval ((cm (ρ g)).mulVec x) p = eval x p := by
  have h1 := congrArg (eval x) (h g⁻¹)
  rwa [pact_eq, inv_inv, eval_lsub] at h1

theorem grad_equiv (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) (g : G) (j : Fin n) :
    pact ρ g (grad p j) = comb (cm (ρ g⁻¹)) (grad p) j := by
  have h1 : grad p = comb (cm (ρ g⁻¹)).transpose (fun k => pact ρ g (grad p k)) := by
    funext i
    have h2 := pderiv_lsub (cm (ρ g⁻¹)) p i
    rw [← pact_eq, hp g] at h2
    exact h2
  have h3 := congrArg (comb (cm (ρ g⁻¹))) h1
  rw [comb_comb, h.mul_transpose, comb_one] at h3
  exact (congrFun h3 j).symm

theorem grad_isDual (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) : IsDual ρ (grad p) :=
  ⟨1, by rw [Matrix.det_one]; exact isUnit_one, fun g i => by rw [comb_one]; exact grad_equiv h hp g i⟩

theorem frame_cfix {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) (w : Fin n → ℂ)
    (hw : ∀ h ∈ H, (cm (ρ h)).mulVec w = w) : ∃ u, (cm B).mulVec u = w := by
  have hre : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n), ((cm M).mulVec w i).re = M.mulVec (fun k => (w k).re) i := by
    intro M i
    simp only [Matrix.mulVec, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => by simp
  have him : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n), ((cm M).mulVec w i).im = M.mulVec (fun k => (w k).im) i := by
    intro M i
    simp only [Matrix.mulVec, dotProduct, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ => by simp
  obtain ⟨a, ha⟩ := (hB.2 fun k => (w k).re).1 fun h hh => by funext i; rw [← hre, hw h hh]
  obtain ⟨b, hb⟩ := (hB.2 fun k => (w k).im).1 fun h hh => by funext i; rw [← him, hw h hh]
  refine ⟨fun k => (a k : ℂ) + (b k : ℂ) * Complex.I, ?_⟩
  funext i
  have e1 := congrFun ha i
  have e2 := congrFun hb i
  simp only [Matrix.mulVec, dotProduct] at e1 e2 ⊢
  rw [← Complex.re_add_im (w i), ← e1, ← e2]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.map_apply, Complex.coe_algebraMap]; ring

theorem frame_cproj {d : ℕ} {A : Submodule ℝ (Fin n → ℝ)} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame A B) (u : Fin d → ℂ) :
    (cm B).transpose.mulVec ((cm B).mulVec u) = u := by
  rw [Matrix.mulVec_mulVec, ← cm_transpose, ← cm_mul, hB.1, cm_one, Matrix.one_mulVec]

theorem grad_restr {d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (f : Po n) (u : Fin d → ℂ) :
    (fun j => eval u (grad (lsub (cm B) f) j)) = (cm B).transpose.mulVec fun i => eval ((cm B).mulVec u) (grad f i) := by
  funext j
  unfold grad
  rw [pderiv_lsub, map_sum]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_C, eval_lsub]; rfl

theorem grad_fixed (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) (g : G) (x : Fin n → ℂ) (hx : (cm (ρ g)).mulVec x = x) :
    (cm (ρ g)).mulVec (fun i => eval x (grad p i)) = fun i => eval x (grad p i) := by
  funext j
  have h1 := congrArg (eval x) (grad_equiv h hp g⁻¹ j)
  rw [pact_eq, inv_inv, eval_lsub, hx] at h1
  rw [h1]
  unfold comb
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]

theorem frame_fixed {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) (u : Fin d → ℂ) (h : G) (hh : h ∈ H) :
    (cm (ρ h)).mulVec ((cm B).mulVec u) = (cm B).mulVec u := by
  have h1 : ρ h * B = B := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec]
    exact (hB.2 _).2 ⟨v, rfl⟩ h hh
  rw [Matrix.mulVec_mulVec, ← cm_mul, h1]

/-- The critical points of the restriction to a flat are the critical points of `p` in the flat. -/
theorem crit_restr (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : IsFrame (fixSp ρ H) B) (u : Fin d → ℂ) : (∀ j, eval u (grad (lsub (cm B) p) j) = 0) ↔ ∀ i, eval ((cm B).mulVec u) (grad p i) = 0 := by
  constructor
  · intro h0
    obtain ⟨w, hw⟩ := frame_cfix hB (fun i => eval ((cm B).mulVec u) (grad p i)) fun g hg => grad_fixed h hp g _ (frame_fixed hB u g hg)
    have h1 := grad_restr B p u
    rw [← hw, frame_cproj hB, show (fun j => eval u (grad (lsub (cm B) p) j)) = 0 from funext h0] at h1
    rw [← h1, Matrix.mulVec_zero] at hw
    exact fun i => (congrFun hw i).symm
  · intro h0 j
    have h1 := congrFun (grad_restr B p u) j
    rw [h1, show (fun i => eval ((cm B).mulVec u) (grad p i)) = 0 from funext h0, Matrix.mulVec_zero]; rfl

theorem onlyZero_restr (h : Orth ρ) {f : Po n} (hf : InvPoly ρ f) (h0 : OnlyZero (grad f)) {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : IsFrame (fixSp ρ H) B) : OnlyZero (grad (lsub (cm B) f)) := by
  intro u hu
  have h1 := h0 _ ((crit_restr h hf hB u).1 hu)
  rw [← frame_cproj hB u, h1, Matrix.mulVec_zero]

/-! ### The residual group acts on the coordinates of the flat -/

theorem mem_ptStab {A : Submodule ℝ (Fin n → ℝ)} {g : G} : g ∈ ptStab ρ A ↔ ∀ v ∈ A, (ρ g).mulVec v = v := Iff.rfl

theorem nz_stable (H : Subgroup G) {g : G} (hg : g ∈ Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set G)) {v : Fin n → ℝ} (hv : v ∈ fixSp ρ H) :
    (ρ g).mulVec v ∈ fixSp ρ H := by
  intro h hh
  have h1 : h ∈ ptStab ρ (fixSp ρ H) := fun v hv => hv h hh
  have h2 : g⁻¹ * h * g ∈ ptStab ρ (fixSp ρ H) := by
    have := (Subgroup.mem_normalizer_iff.1 hg (g⁻¹ * h * g)).2
    apply this
    rw [show g * (g⁻¹ * h * g) * g⁻¹ = h by group]; exact h1
  rw [Matrix.mulVec_mulVec, ← map_mul, show h * g = g * (g⁻¹ * h * g) by group, map_mul, ← Matrix.mulVec_mulVec, h2 v hv]

theorem frame_proj {d e : ℕ} {A : Submodule ℝ (Fin n → ℝ)} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame A B) (M : Matrix (Fin n) (Fin e) ℝ)
    (hM : ∀ u, M.mulVec u ∈ A) : B * (B.transpose * M) = M := by
  apply Matrix.mulVec_injective
  funext u
  obtain ⟨v, hv⟩ := (hB.2 _).1 (hM u)
  have h1 : B.transpose.mulVec (B.mulVec v) = v := by rw [Matrix.mulVec_mulVec, hB.1, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hv, h1]

theorem nz_frame {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) {g : G}
    (hg : g ∈ Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set G)) : B * (B.transpose * (ρ g * B)) = ρ g * B :=
  frame_proj hB _ fun u => by rw [← Matrix.mulVec_mulVec]; exact nz_stable H hg ((hB.2 _).2 ⟨u, rfl⟩)

/-- The action of the normalizer of `P_A` in the coordinates of `A`. -/
def nzHom {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) :
    Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set G) →* Matrix (Fin d) (Fin d) ℝ where
  toFun g := B.transpose * (ρ g * B)
  map_one' := by rw [Subgroup.coe_one, map_one, Matrix.one_mul, hB.1]
  map_mul' a b := by
    rw [Subgroup.coe_mul, map_mul, Matrix.mul_assoc, ← nz_frame hB b.2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B.transpose B, hB.1, Matrix.one_mul]

/-- The action of `N = N_G(P_A)/P_A` on `A` in the orthonormal coordinates `B`. -/
def flatRep {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) :
    ResGrp ρ (fixSp ρ H) →* Matrix (Fin d) (Fin d) ℝ :=
  QuotientGroup.lift _ (nzHom hB) (by
    intro g hg
    have h1 : ρ g * B = B := by
      apply Matrix.mulVec_injective
      funext v
      rw [← Matrix.mulVec_mulVec]
      exact (Subgroup.mem_subgroupOf.1 hg) _ ((hB.2 _).2 ⟨v, rfl⟩)
    change B.transpose * (ρ g * B) = 1
    rw [h1, hB.1])

theorem flatRep_mk {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B)
    (g : Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set G)) : flatRep hB (QuotientGroup.mk g) = B.transpose * (ρ g * B) := rfl

theorem flatRep_frame {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B)
    (g : Subgroup.normalizer (ptStab ρ (fixSp ρ H) : Set G)) : B * flatRep hB (QuotientGroup.mk g) = ρ g * B := by
  rw [flatRep_mk]; exact nz_frame hB g.2

theorem flatRep_orth (h : Orth ρ) {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) : Orth (flatRep hB) := by
  intro w
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  have hinv : (ρ g).transpose = ρ (g : G)⁻¹ := by
    have h1 := h g
    calc (ρ g).transpose = ρ (g : G)⁻¹ * (ρ g * (ρ g).transpose) := by rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
      _ = _ := by rw [h1, Matrix.mul_one]
  have h2 : (flatRep hB (QuotientGroup.mk g)).transpose = flatRep hB (QuotientGroup.mk g⁻¹) := by
    rw [flatRep_mk, flatRep_mk, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinv, Matrix.mul_assoc]; rfl
  rw [h2, ← map_mul, ← QuotientGroup.mk_mul, mul_inv_cancel, QuotientGroup.mk_one, map_one]

theorem flat_inv {f : Po n} (hf : InvPoly ρ f) {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) :
    InvPoly (flatRep hB) (lsub (cm B) f) := by
  intro w
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective w⁻¹
  rw [pact_eq, ← hg, lsub_lsub, ← cm_mul, flatRep_frame, cm_mul, ← lsub_lsub]
  have := hf (g : G)⁻¹
  rw [pact_eq, inv_inv] at this
  rw [this]

/-! ### The Jacobian module -/

/-- The Jacobian ideal. -/
noncomputable def jac (F : Po n) : Ideal (Po n) := Ideal.span (Set.range (grad F))

theorem lsub_smul {d k : ℕ} (M : Matrix (Fin n) (Fin d) ℂ) (c : ℂ) {p : Po n} (hp : p.IsHomogeneous k) : lsub (c • M) p = c ^ k • lsub M p := by
  apply poly_ext
  intro x
  rw [eval_lsub, smul_eval, eval_lsub, Matrix.smul_mulVec, homog_scale hp]

theorem jac_stable (h : Orth ρ) {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (hh : F.IsHomogeneous (t + 1)) (g : G) (μ : ℂ) :
    jac F ≤ (jac F).comap (lsub (μ • cm (ρ g⁻¹))) := by
  unfold jac
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, lsub_smul _ _ (grad_homog hh i), ← pact_eq, grad_equiv h hF, smul_eq_C_mul]
  refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))

/-- The linear map on a quotient given by an algebra map that keeps the ideal. -/
noncomputable def qmap (I : Ideal (Po n)) (φ : Po n →ₐ[ℂ] Po n) (h : I ≤ I.comap φ) : (Po n ⧸ I) →ₗ[ℂ] (Po n ⧸ I) := (Ideal.quotientMapₐ I φ h).toLinearMap

theorem qmap_mk (I : Ideal (Po n)) (φ : Po n →ₐ[ℂ] Po n) (h : I ≤ I.comap φ) (p : Po n) : qmap I φ h (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I (φ p) := rfl

/-- The scalar and the substitution by which `(w, μ)` acts. -/
noncomputable def jScal (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (w : G) (μ : ℂ) : ℂ := μ ^ n * (cm (ρ w⁻¹)).det

theorem jScal_mul (a b : G) (μ ν : ℂ) : jScal ρ (a * b) (μ * ν) = jScal ρ a μ * jScal ρ b ν := by
  unfold jScal
  rw [mul_inv_rev, map_mul, cm_mul, Matrix.det_mul]; ring

theorem jSub_mul (a b : G) (μ ν : ℂ) (p : Po n) : lsub (μ • cm (ρ a⁻¹)) (lsub (ν • cm (ρ b⁻¹)) p) = lsub ((μ * ν) • cm (ρ (a * b)⁻¹)) p := by
  rw [lsub_lsub, mul_inv_rev, map_mul, cm_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm ν μ]

theorem jSub_one (p : Po n) : lsub ((1 : ℂ) • cm (ρ (1 : G)⁻¹)) p = p := by
  apply poly_ext; intro x; rw [eval_lsub, one_smul, inv_one, map_one, cm_one, Matrix.one_mulVec]

/-- The module `𝒥 = J ⊗ ⋀ⁿ V*` as the quotient `J` with the twisted action: `(w, μ)` sends the class of `P·dx₁∧…∧dxₙ` to the class of its image under
inverse substitution by `w` on `P` and on the form, and under multiplication of the degree `j` part of `J` by `μ^(j+n)`. -/
noncomputable def JRep (h : Orth ρ) {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (hh : F.IsHomogeneous (t + 1)) :
    Representation ℂ (G × rootsOfUnity (t + 1) ℂ) (Po n ⧸ jac F) where
  toFun a := jScal ρ a.1 ((a.2 : ℂˣ) : ℂ) • qmap (jac F) (lsub (((a.2 : ℂˣ) : ℂ) • cm (ρ a.1⁻¹))) (jac_stable h hF hh a.1 _)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.smul_apply, qmap_mk]
    have e : ((((1 : G × rootsOfUnity (t + 1) ℂ).2 : ℂˣ)) : ℂ) = 1 := rfl
    rw [e, Prod.fst_one, jSub_one]
    have e2 : jScal ρ (1 : G) 1 = 1 := by unfold jScal; rw [inv_one, map_one, cm_one, Matrix.det_one, one_pow, one_mul]
    rw [e2, one_smul]; rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, qmap_mk, qmap_mk, qmap_mk, jSub_mul,
      ← jScal_mul]
    rfl

theorem JRep_mk (h : Orth ρ) {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (hh : F.IsHomogeneous (t + 1)) (w : G) (μ : rootsOfUnity (t + 1) ℂ) (j : ℕ)
    (p : Po n) (hp : p.IsHomogeneous j) : JRep h hF hh (w, μ) (Ideal.Quotient.mk (jac F) p) =
      (((μ : ℂˣ) : ℂ) ^ (j + n) * (cm (ρ w⁻¹)).det) • Ideal.Quotient.mk (jac F) (pact ρ w p) := by
  have h1 : JRep h hF hh (w, μ) (Ideal.Quotient.mk (jac F) p) =
      jScal ρ w ((μ : ℂˣ) : ℂ) • Ideal.Quotient.mk (jac F) (lsub (((μ : ℂˣ) : ℂ) • cm (ρ w⁻¹)) p) := rfl
  rw [h1, lsub_smul _ _ hp, ← pact_eq]
  have : Ideal.Quotient.mk (jac F) (((μ : ℂˣ) : ℂ) ^ j • pact ρ w p) = ((μ : ℂˣ) : ℂ) ^ j • Ideal.Quotient.mk (jac F) (pact ρ w p) := rfl
  rw [this, smul_smul]; congr 1; unfold jScal; ring

theorem jac_homog {F : Po n} {t : ℕ} (hh : F.IsHomogeneous (t + 1)) : Homog (jac F) := by
  unfold jac; rw [← Jc_range]; exact homog_Jc (grad_homog hh) n le_rfl

theorem JRep_trace [Finite G] (h : Orth ρ) {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (ht : 1 ≤ t) (hh : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F))
    (w : G) (μ : rootsOfUnity (t + 1) ℂ) : LinearMap.trace ℂ _ (JRep h hF hh (w, μ)) =
      (-1) ^ n * (-(t : ℂ)) ^ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (cm (ρ w) - ((μ : ℂˣ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)))) := by
  obtain ⟨hhigh, hs, hform⟩ := koszulP G n ρ t ht (grad F) (grad_homog hh) (hsop_reg ht _ (grad_homog hh) h0) (grad_isDual h hF)
  have h1 := trace_graded (jac F) (jac_homog hh) (n * (t - 1)) hhigh (JRep h hF hh (w, μ)) (pact_graded ρ w) (hs w)
    (fun j => ((μ : ℂˣ) : ℂ) ^ (j + n) * (cm (ρ w⁻¹)).det) (fun j p hp => JRep_mk h hF hh w μ j p hp)
  have hμ : ((μ : ℂˣ) : ℂ) ^ (t + 1) = 1 := by
    have := (mem_rootsOfUnity' _ _).1 μ.2
    exact this
  rw [h1, ← hform w _ hμ, Finset.mul_sum]
  have hdet : (cm (ρ w⁻¹)).det = (((ρ w).det : ℝ) : ℂ) := by
    rw [det_inv ρ w]; exact (RingHom.map_det (algebraMap ℝ ℂ) (ρ w⁻¹)).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hdet, pow_add]; ring_nf; rfl

theorem jac_finite [Finite G] (h : Orth ρ) {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (ht : 1 ≤ t) (hh : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) :
    FiniteDimensional ℂ (Po n ⧸ jac F) := by
  obtain ⟨hhigh, -, -⟩ := koszulP G n ρ t ht (grad F) (grad_homog hh) (hsop_reg ht _ (grad_homog hh) h0) (grad_isDual h hF)
  exact quot_finite (jac F) (jac_homog hh) (n * (t - 1)) hhigh

end Flat

/-- The dimension of the Jacobian quotient is `tⁿ`. -/
theorem jac_finrank {n t : ℕ} (ht : 1 ≤ t) {F : Po n} (hh : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) :
    Module.finrank ℂ (Po n ⧸ jac F) = t ^ n := by
  let ρ : Unit →* Matrix (Fin n) (Fin n) ℝ := 1
  have h : Orth ρ := fun g => by rw [show ρ g = 1 from rfl, Matrix.transpose_one, Matrix.one_mul]
  have hF : InvPoly ρ F := fun g => by
    apply poly_ext; intro x; rw [pact_eq, eval_lsub, show ρ g⁻¹ = 1 from rfl, cm_one, Matrix.one_mulVec]
  haveI := jac_finite h hF ht hh h0
  have h1 := JRep_trace h hF ht hh h0 1 1
  rw [show ((1 : Unit), (1 : rootsOfUnity (t + 1) ℂ)) = 1 from rfl, map_one, LinearMap.trace_one] at h1
  have h2 : cm (ρ 1) - (((1 : rootsOfUnity (t + 1) ℂ) : ℂˣ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    rw [show ρ 1 = 1 from rfl, cm_one]; simp
  rw [h2, map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun, ← mul_pow, neg_one_mul, neg_neg] at h1
  exact_mod_cast h1

end N3LAST
end

section
/-! ## Module 3: a deformation of a regular sequence of forms by terms of lower degree has a quotient of the same dimension; if all common zeros are
nondegenerate their number is this dimension. -/

namespace N3LAST
open MvPolynomial FCKOSZ

theorem td_le {n M : ℕ} {p : Po n} : p.totalDegree ≤ M ↔ ∀ s ∈ p.support, s.degree ≤ M := by
  unfold totalDegree
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun s _ => ?_
  rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]

theorem degree_le_of_comp {n e : ℕ} {p : Po n} (h1 : p.totalDegree ≤ e + 1) (h2 : homogeneousComponent (e + 1) p = 0) : p.totalDegree ≤ e := by
  rw [td_le] at h1 ⊢
  intro s hs
  have h3 := h1 s hs
  by_contra h4
  have h5 : s.degree = e + 1 := le_antisymm h3 (by omega)
  have h6 : (homogeneousComponent (e + 1) p).coeff s = (0 : Po n).coeff s := by rw [h2]
  rw [coeff_homogeneousComponent, if_pos h5] at h6
  exact (mem_support_iff.1 hs) h6

section Deform
variable {n t : ℕ} {f g : Fin n → Po n}

/-- The degree `a + t` part of `h · (f + lower terms)`, for `h` of degree at most `a`. -/
theorem comp_top {a : ℕ} {h f0 g0 : Po n} (hh : h.totalDegree ≤ a) (hf : f0.IsHomogeneous t) (hg : ∃ r : Po n, g0 = f0 + r ∧ r.totalDegree < t) :
    homogeneousComponent (a + t) (h * g0) = f0 * homogeneousComponent a h := by
  obtain ⟨r, rfl, hr⟩ := hg
  rw [mul_add, map_add, mul_comm h f0, comp_mul f0 h hf a, homogeneousComponent_eq_zero (a + t) (h * r), add_zero]
  exact lt_of_le_of_lt (totalDegree_mul _ _) (by omega)

variable (hf : ∀ i, (f i).IsHomogeneous t) (hreg : IsReg f) (hg : ∀ i, ∃ r : Po n, g i = f i + r ∧ r.totalDegree < t)

include hf hreg hg in
theorem top_aux : ∀ (e : ℕ) (h : Fin n → Po n) (N : ℕ), (∀ i, (h i).totalDegree ≤ e) → (∑ i, h i * g i).totalDegree ≤ N →
    homogeneousComponent N (∑ i, h i * g i) ∈ Ideal.span (Set.range f) := by
  have hsum : ∀ (a : ℕ) (h : Fin n → Po n), (∀ i, (h i).totalDegree ≤ a) →
      homogeneousComponent (a + t) (∑ i, h i * g i) = ∑ i, homogeneousComponent a (h i) * f i := by
    intro a h hh
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [comp_top (hh i) (hf i) (hg i), mul_comm]
  have hmem : ∀ (a : ℕ) (h : Fin n → Po n), (∀ i, (h i).totalDegree ≤ a) → homogeneousComponent (a + t) (∑ i, h i * g i) ∈ Ideal.span (Set.range f) := by
    intro a h hh
    rw [hsum a h hh]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  intro e
  induction e with
  | zero =>
    intro h N hh hN
    by_cases hNt : t ≤ N
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hNt
      exact hmem a h fun i => (hh i).trans (Nat.zero_le _)
    · have h1 := hsum 0 h hh
      rw [homogeneousComponent_eq_zero _ _ (by omega)] at h1
      obtain ⟨a, -, -, ha⟩ := syz f hreg _ h1.symm
      have h2 : ∀ i, h i = 0 := by
        intro i
        have h3 := congrArg (homogeneousComponent 0) (ha i)
        rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous 0 (h i)), if_pos rfl, map_sum] at h3
        have h4 : ∀ j, homogeneousComponent 0 (a i j * f j) = 0 := fun j => by
          rw [mul_comm]; exact comp_mul_low _ _ (hf j) 0 (by omega)
        rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_const_zero] at h3
        have h5 := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hh i))
        rw [homogeneousComponent_zero] at h3
        rw [h5]; exact h3
      simp [h2]
  | succ e ih =>
    intro h N hh hN
    by_cases hNt : e + 1 + t ≤ N
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show t ≤ N by omega)
      exact hmem a h fun i => (hh i).trans (by omega)
    · have h1 := hsum (e + 1) h hh
      rw [homogeneousComponent_eq_zero _ _ (by omega)] at h1
      obtain ⟨a, a1, a2, ha⟩ := syz f hreg _ h1.symm
      by_cases het : t ≤ e + 1
      · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' het
        let b : Fin n → Fin n → Po n := fun i j => homogeneousComponent c (a i j)
        have hb : ∀ i, homogeneousComponent (e + 1) (h i) = ∑ j, b i j * f j := by
          intro i
          have h3 := congrArg (homogeneousComponent (e + 1)) (ha i)
          rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous (e + 1) (h i)), if_pos rfl, map_sum, hc] at h3
          rw [hc, h3]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (a i j), comp_mul _ _ (hf j) c, mul_comm]
        have hz : ∑ i, (∑ j, b i j * g j) * g i = 0 := by
          have e1 : ∑ i, (∑ j, b i j * g j) * g i = ∑ i, ∑ j, b i j * (g j * g i) :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
          have e2 : ∑ i, ∑ j, b i j * (g j * g i) = - ∑ i, ∑ j, b i j * (g j * g i) := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [b]; rw [a1 j i, map_neg]; ring
          rw [e1]; exact self_eq_neg.1 e2
        have hbd : ∀ i j, (b i j).totalDegree ≤ c := fun i j => (homogeneousComponent_isHomogeneous c (a i j)).totalDegree_le
        have hgd : ∀ j, (g j).totalDegree ≤ t := fun j => by
          obtain ⟨r, hr, hr2⟩ := hg j
          rw [hr]; exact (totalDegree_add _ _).trans (max_le (hf j).totalDegree_le hr2.le)
        have h7 := ih (fun i => h i - ∑ j, b i j * g j) N (by
          intro i
          apply degree_le_of_comp
          · refine (totalDegree_sub _ _).trans (max_le (hh i) (totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_))
            have := hbd i j; have := hgd j; omega
          · rw [map_sub, hb i, map_sum, sub_eq_zero]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hc, comp_top (hbd i j) (hf j) (hg j), homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous c (a i j)), if_pos rfl, mul_comm])
        have e3 : ∑ i, (h i - ∑ j, b i j * g j) * g i = ∑ i, h i * g i := by
          simp only [sub_mul]; rw [Finset.sum_sub_distrib, hz, sub_zero]
        rw [e3] at h7
        exact h7 hN
      · refine ih h N (fun i => degree_le_of_comp (hh i) ?_) hN
        have h3 := congrArg (homogeneousComponent (e + 1)) (ha i)
        rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous (e + 1) (h i)), if_pos rfl, map_sum] at h3
        rw [h3]
        exact Finset.sum_eq_zero fun j _ => by rw [mul_comm]; exact comp_mul_low _ _ (hf j) _ (by omega)

/-- Polynomials of degree less than `M`. -/
noncomputable def Vlt (n M : ℕ) : Submodule ℂ (Po n) := restrictSupport ℂ {s | s.degree < M}

theorem mem_Vlt {M : ℕ} {p : Po n} : p ∈ Vlt n M ↔ ∀ s ∈ p.support, s.degree < M := by
  unfold Vlt; rw [mem_restrictSupport_iff]; exact Iff.rfl

theorem mem_Vlt_succ {M : ℕ} {p : Po n} : p ∈ Vlt n (M + 1) ↔ p.totalDegree ≤ M := by
  rw [mem_Vlt, td_le]
  exact forall₂_congr fun s _ => Nat.lt_succ_iff

instance (M : ℕ) : FiniteDimensional ℂ (Vlt n M) := by
  have h : Vlt n M ≤ restrictTotalDegree (Fin n) ℂ M := by
    intro p hp
    rw [mem_restrictTotalDegree, ← mem_Vlt_succ]
    rw [mem_Vlt] at hp ⊢
    exact fun s hs => (hp s hs).trans (Nat.lt_succ_self _)
  exact Submodule.finiteDimensional_of_le h

/-- The part of the ideal of the `g i` in degrees less than `M`. -/
noncomputable def Ilt (g : Fin n → Po n) (M : ℕ) : Submodule ℂ (Po n) := (Ideal.span (Set.range g)).restrictScalars ℂ ⊓ Vlt n M

include hf hreg hg in
theorem finrank_Ilt (M : ℕ) : Module.finrank ℂ (Ilt g M) = ∑ k ∈ Finset.range M,
    Module.finrank ℂ ((Ideal.span (Set.range f)).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin n) ℂ k : Submodule ℂ (Po n)) := by
  induction M with
  | zero =>
    have : Ilt g 0 = ⊥ := by
      rw [eq_bot_iff]
      intro p hp
      have h1 := mem_Vlt.1 hp.2
      rw [Submodule.mem_bot, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      exact fun s hs => Nat.not_lt_zero _ (h1 s hs)
    rw [this, finrank_bot, Finset.sum_range_zero]
  | succ M ih =>
    haveI : FiniteDimensional ℂ (Ilt g (M + 1)) := Submodule.finiteDimensional_of_le inf_le_right
    let c : Ilt g (M + 1) →ₗ[ℂ] Po n := (homogeneousComponent M).comp (Submodule.subtype _)
    have h1 := LinearMap.finrank_range_add_finrank_ker c
    have h2 : LinearMap.range c = (Ideal.span (Set.range f)).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin n) ℂ M := by
      apply le_antisymm
      · rintro _ ⟨⟨p, hp⟩, rfl⟩
        refine ⟨?_, homogeneousComponent_isHomogeneous M p⟩
        obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.1 hp.1
        change homogeneousComponent M p ∈ Ideal.span (Set.range f)
        have h3 : p.totalDegree ≤ M := mem_Vlt_succ.1 hp.2
        rw [← hh] at h3 ⊢
        exact top_aux hf hreg hg (Finset.univ.sup fun i => (h i).totalDegree) h M (fun i => Finset.le_sup (f := fun i => (h i).totalDegree) (Finset.mem_univ i)) h3
      · rintro p ⟨hp, hpM⟩
        obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.1 hp
        have h4 : homogeneousComponent M p = p := by rw [homogeneousComponent_of_mem hpM, if_pos rfl]
        by_cases hMt : t ≤ M
        · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hMt
          have hd : ∀ i, (homogeneousComponent a (h i)).totalDegree ≤ a := fun i => (homogeneousComponent_isHomogeneous a (h i)).totalDegree_le
          have hgd : ∀ j, (g j).totalDegree ≤ t := fun j => by
            obtain ⟨r, hr, hr2⟩ := hg j
            rw [hr]; exact (totalDegree_add _ _).trans (max_le (hf j).totalDegree_le hr2.le)
          refine ⟨⟨∑ i, homogeneousComponent a (h i) * g i, ?_, ?_⟩, ?_⟩
          · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
          · change _ ∈ Vlt n _
            rw [mem_Vlt_succ]
            exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (add_le_add (hd i) (hgd i))
          · change homogeneousComponent (a + t) (∑ i, homogeneousComponent a (h i) * g i) = p
            rw [map_sum, ← h4, ← hh, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [comp_top (hd i) (hf i) (hg i), homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous a (h i)), if_pos rfl, mul_comm (h i), comp_mul _ _ (hf i) a]
        · have h5 : p = 0 := by
            rw [← h4, ← hh, map_sum]
            exact Finset.sum_eq_zero fun i _ => by rw [mul_comm]; exact comp_mul_low _ _ (hf i) M (by omega)
          rw [h5]; exact Submodule.zero_mem _
    have h3 : Module.finrank ℂ (LinearMap.ker c) = Module.finrank ℂ (Ilt g M) := by
      have : (LinearMap.ker c).map (Submodule.subtype _) = Ilt g M := by
        ext p
        constructor
        · rintro ⟨⟨q, hq⟩, hq0, rfl⟩
          refine ⟨hq.1, ?_⟩
          have h5 : homogeneousComponent M q = 0 := hq0
          change q ∈ Vlt n M
          rw [mem_Vlt]
          intro s hs
          have h6 := mem_Vlt.1 hq.2 s hs
          rcases Nat.lt_succ_iff_lt_or_eq.1 h6 with h7 | h7
          · exact h7
          · have h8 : (homogeneousComponent M q).coeff s = (0 : Po n).coeff s := by rw [h5]
            rw [coeff_homogeneousComponent, if_pos h7] at h8
            exact absurd h8 (mem_support_iff.1 hs)
        · intro hp
          have hp2 := mem_Vlt.1 hp.2
          refine ⟨⟨p, hp.1, mem_Vlt.2 fun s hs => (hp2 s hs).trans (Nat.lt_succ_self _)⟩, ?_, rfl⟩
          change homogeneousComponent M p = 0
          ext s
          rw [coeff_homogeneousComponent]
          split_ifs with h5
          · by_contra h6; have := hp2 s (mem_support_iff.2 h6); omega
          · rfl
      rw [← Submodule.finrank_map_subtype_eq, this]
    rw [h2, h3, ih] at h1
    rw [Finset.sum_range_succ, ← h1, add_comm]

include hf hg in
theorem reduce (ht : 1 ≤ t) (h0 : OnlyZero f) : ∃ M, (Ideal.span (Set.range g)).restrictScalars ℂ ⊔ Vlt n M = ⊤ := by
  obtain ⟨N, hN⟩ := high_mem (Ideal.span (Set.range f)) fun x hx => h0 x fun i => hx _ (Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨N + t, ?_⟩
  rw [eq_top_iff]
  rintro p -
  have key : ∀ e, ∀ q : Po n, q.totalDegree ≤ e → q ∈ (Ideal.span (Set.range g)).restrictScalars ℂ ⊔ Vlt n (N + t) := by
    intro e
    induction e with
    | zero =>
      intro q hq
      refine Submodule.mem_sup_right ?_
      obtain ⟨M', hM'⟩ : ∃ M', N + t = M' + 1 := ⟨N + t - 1, by omega⟩
      rw [hM', mem_Vlt_succ]; omega
    | succ e ih =>
      intro q hq
      by_cases he : e + 1 < N + t
      · refine Submodule.mem_sup_right ?_
        obtain ⟨M', hM'⟩ : ∃ M', N + t = M' + 1 := ⟨N + t - 1, by omega⟩
        rw [hM', mem_Vlt_succ]; omega
      · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (show t ≤ e + 1 by omega)
        obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hN (e + 1) (by omega) _ (homogeneousComponent_isHomogeneous (e + 1) q))
        have hd : ∀ i, (homogeneousComponent a (h i)).totalDegree ≤ a := fun i => (homogeneousComponent_isHomogeneous a (h i)).totalDegree_le
        have hgd : ∀ j, (g j).totalDegree ≤ t := fun j => by
          obtain ⟨r, hr, hr2⟩ := hg j
          rw [hr]; exact (totalDegree_add _ _).trans (max_le (hf j).totalDegree_le hr2.le)
        have h1 : (∑ i, homogeneousComponent a (h i) * g i) ∈ Ideal.span (Set.range g) :=
          Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        have h2 : (q - ∑ i, homogeneousComponent a (h i) * g i).totalDegree ≤ e := by
          apply degree_le_of_comp
          · refine (totalDegree_sub _ _).trans (max_le hq (totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_))
            have := hd i; have := hgd i; omega
          · rw [map_sub, sub_eq_zero, map_sum]
            have h3 := congrArg (homogeneousComponent (e + 1)) hh
            rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous (e + 1) q), if_pos rfl, map_sum] at h3
            rw [← h3, ha]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [comp_top (hd i) (hf i) (hg i), homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous a (h i)), if_pos rfl, mul_comm (h i), comp_mul _ _ (hf i) a]
        have h4 := Submodule.add_mem _ (Submodule.mem_sup_left (show (∑ i, homogeneousComponent a (h i) * g i) ∈ (Ideal.span (Set.range g)).restrictScalars ℂ from h1)) (ih _ h2)
        rwa [add_sub_cancel] at h4
  exact key _ p le_rfl

theorem finrank_of_sup {I : Ideal (Po n)} {M : ℕ} (h : I.restrictScalars ℂ ⊔ Vlt n M = ⊤) :
    FiniteDimensional ℂ (Po n ⧸ I) ∧ Module.finrank ℂ (Po n ⧸ I) + Module.finrank ℂ (I.restrictScalars ℂ ⊓ Vlt n M : Submodule ℂ (Po n)) = Module.finrank ℂ (Vlt n M) := by
  let c : Vlt n M →ₗ[ℂ] (Po n ⧸ I) := (Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (Submodule.subtype _)
  have hs : Function.Surjective c := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (show p ∈ I.restrictScalars ℂ ⊔ Vlt n M by rw [h]; trivial)
    refine ⟨⟨b, hb⟩, ?_⟩
    change Ideal.Quotient.mk I b = Ideal.Quotient.mk I p
    rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
  refine ⟨Module.Finite.of_surjective c hs, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker c
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
  rw [← h1]
  congr 1
  rw [← Submodule.finrank_map_subtype_eq]
  have : (LinearMap.ker c).map (Submodule.subtype _) = I.restrictScalars ℂ ⊓ Vlt n M := by
    ext p
    constructor
    · rintro ⟨⟨q, hq⟩, hq0, rfl⟩; exact ⟨Ideal.Quotient.eq_zero_iff_mem.1 hq0, hq⟩
    · intro hp; exact ⟨⟨p, hp.2⟩, Ideal.Quotient.eq_zero_iff_mem.2 hp.1, rfl⟩
  rw [this]

include hf hreg hg in
/-- The quotient by the deformed sequence is finite-dimensional, of the same dimension. -/
theorem deform_finrank (ht : 1 ≤ t) (h0 : OnlyZero f) : FiniteDimensional ℂ (Po n ⧸ Ideal.span (Set.range g)) ∧
    Module.finrank ℂ (Po n ⧸ Ideal.span (Set.range g)) = Module.finrank ℂ (Po n ⧸ Ideal.span (Set.range f)) := by
  have hff : ∀ i, ∃ r : Po n, f i = f i + r ∧ r.totalDegree < t := fun i => ⟨0, by rw [add_zero], by rw [totalDegree_zero]; omega⟩
  obtain ⟨M, hM⟩ := reduce hf hg ht h0
  obtain ⟨M', hM'⟩ := reduce hf hff ht h0
  have mono : ∀ a b, a ≤ b → Vlt n a ≤ Vlt n b := fun a b hab p hp => mem_Vlt.2 fun s hs => (mem_Vlt.1 hp s hs).trans_le hab
  have hM1 : (Ideal.span (Set.range g)).restrictScalars ℂ ⊔ Vlt n (max M M') = ⊤ := by
    rw [eq_top_iff, ← hM]; exact sup_le_sup_left (mono _ _ (le_max_left _ _)) _
  have hM2 : (Ideal.span (Set.range f)).restrictScalars ℂ ⊔ Vlt n (max M M') = ⊤ := by
    rw [eq_top_iff, ← hM']; exact sup_le_sup_left (mono _ _ (le_max_right _ _)) _
  obtain ⟨f1, e1⟩ := finrank_of_sup hM1
  obtain ⟨-, e2⟩ := finrank_of_sup hM2
  refine ⟨f1, ?_⟩
  have e3 : Module.finrank ℂ ((Ideal.span (Set.range g)).restrictScalars ℂ ⊓ Vlt n (max M M') : Submodule ℂ (Po n)) = _ := finrank_Ilt hf hreg hg (max M M')
  have e4 : Module.finrank ℂ ((Ideal.span (Set.range f)).restrictScalars ℂ ⊓ Vlt n (max M M') : Submodule ℂ (Po n)) = _ := finrank_Ilt hf hreg hff (max M M')
  rw [e3] at e1; rw [e4] at e2
  omega

end Deform

/-! ### Nondegenerate common zeros -/

theorem der_formula {n : ℕ} {M : Type*} [AddCommGroup M] [Module (Po n) M] [Module ℂ M] [IsScalarTower ℂ (Po n) M] (d : Derivation ℂ (Po n) M) (p : Po n) :
    d p = ∑ j, pderiv j p • d (X j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show (C a : Po n) = algebraMap ℂ (Po n) a from rfl, Derivation.map_algebraMap]
    symm; refine Finset.sum_eq_zero fun j _ => ?_
    rw [show pderiv j (algebraMap ℂ (Po n) a) = 0 from pderiv_C (R := ℂ) (σ := Fin n), zero_smul]
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, add_smul]
  | mul_X p k hp =>
    rw [Derivation.leibniz, hp, Finset.smul_sum]
    have h : ∀ j : Fin n, pderiv j (p * X k) • d (X j) = (X k : Po n) • pderiv j p • d (X j) + (if j = k then p • d (X k) else 0) := by
      intro j
      rw [pderiv_mul, add_smul, mul_comm (pderiv j p), mul_smul]
      congr 1
      split_ifs with hj
      · subst hj; rw [pderiv_X_self, mul_one]
      · rw [pderiv_X_of_ne (Ne.symm hj), mul_zero, zero_smul]
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _), add_comm]

/-- The Jacobian matrix of a system. -/
noncomputable def jmat {n : ℕ} (g : Fin n → Po n) : Matrix (Fin n) (Fin n) (Po n) := fun i j => pderiv j (g i)

/-- If all common zeros of a system with finite-dimensional quotient are nondegenerate, the number of zeros is the dimension of the quotient. -/
theorem zero_count {n : ℕ} (g : Fin n → Po n) [FiniteDimensional ℂ (Po n ⧸ Ideal.span (Set.range g))]
    (hnd : ∀ x : Fin n → ℂ, (∀ i, eval x (g i) = 0) → eval x (jmat g).det ≠ 0) :
    {x : Fin n → ℂ | ∀ i, eval x (g i) = 0}.Finite ∧
    Nat.card {x : Fin n → ℂ | ∀ i, eval x (g i) = 0} = Module.finrank ℂ (Po n ⧸ Ideal.span (Set.range g)) := by
  classical
  set I : Ideal (Po n) := Ideal.span (Set.range g) with hI
  let Q := Po n ⧸ I

  have hu : IsUnit (Ideal.Quotient.mk I (jmat g).det) := by
    have h1 : I ⊔ Ideal.span {(jmat g).det} = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨x, hx⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).1 hm
      have hx' : ∀ p ∈ m, eval x p = 0 := by
        intro p hp
        rw [hx, mem_vanishingIdeal_singleton_iff, aeval_eq_eval] at hp; exact hp
      exact hnd x (fun i => hx' _ (hle (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)))) (hx' _ (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (show (1 : Po n) ∈ I ⊔ Ideal.span {(jmat g).det} by rw [h1]; trivial)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hb
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I c) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), ← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
  -- the differentials vanish
  let d : Derivation ℂ (Po n) (Ω[Q⁄ℂ]) := (KaehlerDifferential.D ℂ Q).compAlgebraMap (Po n)
  have hd : ∀ p, d p = KaehlerDifferential.D ℂ Q (Ideal.Quotient.mk I p) := fun p => rfl
  have hX : ∀ k, d (X k) = 0 := by
    intro k
    have h1 : ∀ i, ∑ j, pderiv j (g i) • d (X j) = 0 := by
      intro i
      have hgi : g i ∈ I := Ideal.subset_span ⟨i, rfl⟩
      rw [← der_formula, hd, Ideal.Quotient.eq_zero_iff_mem.2 hgi, map_zero]
    have h2 : (jmat g).det • d (X k) = 0 := by
      have h3 : ∑ i, (jmat g).adjugate k i • ∑ j, pderiv j (g i) • d (X j) = (jmat g).det • d (X k) := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have h4 : ∀ j, ∑ i, ((jmat g).adjugate k i * pderiv j (g i)) • d (X j) = (if j = k then (jmat g).det • d (X k) else 0) := by
          intro j
          rw [← Finset.sum_smul]
          have h5 : ∑ i, (jmat g).adjugate k i * pderiv j (g i) = ((jmat g).adjugate * jmat g) k j := rfl
          rw [h5, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs with h6 h7 h7
          · subst h6; rw [mul_one]
          · exact absurd h6.symm h7
          · exact absurd h7.symm h6
          · rw [mul_zero, zero_smul]
        rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _)]
      rw [← h3]; exact Finset.sum_eq_zero fun i _ => by rw [h1 i, smul_zero]
    have h6 : Ideal.Quotient.mk I (jmat g).det • d (X k) = 0 := h2
    exact (hu.smul_eq_zero).1 h6
  have hsub : Subsingleton (Ω[Q⁄ℂ]) := by
    rw [← Submodule.subsingleton_iff Q, ← subsingleton_iff_bot_eq_top, eq_comm, ← KaehlerDifferential.span_range_derivation, eq_comm, eq_comm, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← hd, der_formula]; exact Finset.sum_eq_zero fun j _ => by rw [hX j, smul_zero]
  haveI : Algebra.FormallyUnramified ℂ Q := ⟨hsub⟩
  haveI : IsReduced Q := Algebra.FormallyUnramified.isReduced_of_field ℂ Q
  have hrad : I.IsRadical := (Ideal.isRadical_iff_quotient_reduced I).2 inferInstance
  let T : Set (Fin n → ℂ) := {x | ∀ i, eval x (g i) = 0}
  have hTI : ∀ x ∈ T, ∀ p ∈ I, eval x p = 0 := fun x hx => mem_span_eval hx
  let ev : T → (Q →ₗ[ℂ] ℂ) := fun x => (Ideal.Quotient.liftₐ I (aeval x.1) (fun p hp => by rw [aeval_eq_eval]; exact hTI x.1 x.2 p hp)).toLinearMap
  have hev : ∀ (x : T) (p : Po n), ev x (Ideal.Quotient.mk I p) = eval x.1 p := fun x p => by
    change aeval x.1 p = _; rw [aeval_eq_eval]
  have hli : LinearIndependent ℂ ev := by
    let F : T → (Q →* ℂ) := fun x => ((Ideal.Quotient.liftₐ I (aeval x.1) (fun p hp => by rw [aeval_eq_eval]; exact hTI x.1 x.2 p hp) : Q →ₐ[ℂ] ℂ) : Q →* ℂ)
    have hF : Function.Injective F := by
      intro x y hxy
      apply Subtype.ext; funext i
      have h1 := DFunLike.congr_fun hxy (Ideal.Quotient.mk I (X i))
      have h2 : eval x.1 (X i) = eval y.1 (X i) := by rw [← hev, ← hev]; exact h1
      simpa using h2
    have h3 := (linearIndependent_monoidHom Q ℂ).comp F hF
    let coe : (Q →ₗ[ℂ] ℂ) →ₗ[ℂ] (Q → ℂ) := { toFun := fun f => f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact LinearIndependent.of_comp coe h3
  haveI hfin : Finite T := hli.finite_of_isNoetherian
  haveI := Fintype.ofFinite T
  refine ⟨Set.toFinite T, ?_⟩
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card]
    have h1 := hli.fintype_card_le_finrank
    rwa [show Module.finrank ℂ (Q →ₗ[ℂ] ℂ) = Module.finrank ℂ Q from Subspace.dual_finrank_eq] at h1
  · let E : Q →ₗ[ℂ] (T → ℂ) := LinearMap.pi ev
    have hE : Function.Injective E := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hrad.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
      intro y hy
      have hyT : y ∈ T := fun i => by
        have := (mem_zeroLocus_iff.1 hy) (g i) (Ideal.subset_span ⟨i, rfl⟩)
        rwa [aeval_eq_eval] at this
      have h1 := congrFun hx ⟨y, hyT⟩
      rw [aeval_eq_eval, ← hev ⟨y, hyT⟩]; exact h1
    have h2 := LinearMap.finrank_le_finrank_of_injective hE
    rw [Module.finrank_fintype_fun_eq_card] at h2
    rw [Nat.card_eq_fintype_card]; exact h2

end N3LAST
end

section
/-! ## Module 4: generic parameters. A polynomial system over `ℂ[c]` with no zero over any finite extension of `ℂ(c)` has no zero for almost all complex
values of `c`; derivations of such an extension with prescribed values on the parameters. -/

namespace N3LAST
open MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev Rg (ι : Type) := MvPolynomial ι ℂ
abbrev Kg (ι : Type) := FractionRing (MvPolynomial ι ℂ)

theorem tower_use {ι : Type} {n : ℕ} {m : Type} (h : m → MvPolynomial (Fin n) (Rg ι))
    (H : ∀ (L : Type) [Field L] [Algebra ℂ L] [Algebra (Rg ι) L] [Algebra (Kg ι) L] [IsScalarTower ℂ (Rg ι) L] [IsScalarTower (Rg ι) (Kg ι) L]
      [FiniteDimensional (Kg ι) L] (x : Fin n → L), ¬ ∀ i, eval₂ (algebraMap (Rg ι) L) x (h i) = 0)
    (L : Type) [Field L] [Algebra (Kg ι) L] [FiniteDimensional (Kg ι) L] (x : Fin n → L) :
    ¬ ∀ i, eval₂ ((algebraMap (Kg ι) L).comp (algebraMap (Rg ι) (Kg ι))) x (h i) = 0 := by
  letI a2 : Algebra (Rg ι) L := ((algebraMap (Kg ι) L).comp (algebraMap (Rg ι) (Kg ι))).toAlgebra
  letI a3 : Algebra ℂ L := ((algebraMap (Rg ι) L).comp (algebraMap ℂ (Rg ι))).toAlgebra
  haveI t1 : IsScalarTower ℂ (Rg ι) L := IsScalarTower.of_algebraMap_eq' rfl
  haveI t2 : IsScalarTower (Rg ι) (Kg ι) L := IsScalarTower.of_algebraMap_eq' rfl
  exact H L x

theorem generic {ι : Type} {n : ℕ} {m : Type} [Fintype m] (h : m → MvPolynomial (Fin n) (Rg ι))
    (H : ∀ (L : Type) [Field L] [Algebra ℂ L] [Algebra (Rg ι) L] [Algebra (Kg ι) L] [IsScalarTower ℂ (Rg ι) L] [IsScalarTower (Rg ι) (Kg ι) L]
      [FiniteDimensional (Kg ι) L] (x : Fin n → L), ¬ ∀ i, eval₂ (algebraMap (Rg ι) L) x (h i) = 0) :
    ∃ δ : Rg ι, δ ≠ 0 ∧ ∀ (c : ι → ℂ) (x : Fin n → ℂ), (∀ i, eval₂ (eval c) x (h i) = 0) → eval c δ = 0 := by
  classical
  let φ : MvPolynomial (Fin n) (Rg ι) →+* MvPolynomial (Fin n) (Kg ι) := map (algebraMap (Rg ι) (Kg ι))
  have hφ : Function.Injective φ := map_injective _ (IsFractionRing.injective (Rg ι) (Kg ι))
  have h1 : Ideal.span (Set.range fun i => φ (h i)) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    letI f1 : Field (MvPolynomial (Fin n) (Kg ι) ⧸ M) := Ideal.Quotient.field M
    haveI g1 : FiniteDimensional (Kg ι) (MvPolynomial (Fin n) (Kg ι) ⧸ M) := finite_of_finite_type_of_isJacobsonRing (Kg ι) _
    apply tower_use h H (MvPolynomial (Fin n) (Kg ι) ⧸ M) (fun i => Ideal.Quotient.mk M (X i))
    intro i
    have e : ∀ p : MvPolynomial (Fin n) (Rg ι), eval₂ ((algebraMap (Kg ι) (MvPolynomial (Fin n) (Kg ι) ⧸ M)).comp (algebraMap (Rg ι) (Kg ι)))
        (fun i => Ideal.Quotient.mk M (X i)) p = Ideal.Quotient.mk M (φ p) := by
      intro p
      have : eval₂Hom ((algebraMap (Kg ι) (MvPolynomial (Fin n) (Kg ι) ⧸ M)).comp (algebraMap (Rg ι) (Kg ι))) (fun i => Ideal.Quotient.mk M (X i)) =
          (Ideal.Quotient.mk M).comp φ := by
        apply MvPolynomial.ringHom_ext
        · intro r; rw [eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply]; simp only [φ, map_C]; rfl
        · intro j; rw [eval₂Hom_X', RingHom.comp_apply]; simp only [φ, map_X]
      exact RingHom.congr_fun this p
    rw [e]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show (1 : MvPolynomial (Fin n) (Kg ι)) ∈ Ideal.span (Set.range fun i => φ (h i)) by rw [h1]; trivial)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (Submonoid.map (C : Rg ι →+* MvPolynomial (Fin n) (Rg ι)) (nonZeroDivisors (Rg ι))) (Finset.univ.image u)
  obtain ⟨δ, hδ, hδb⟩ := b.2
  choose U hU using fun i => hb (u i) (Finset.mem_image_of_mem u (Finset.mem_univ i))
  refine ⟨δ, nonZeroDivisors.ne_zero hδ, fun c x hx => ?_⟩
  have h2 : ∑ i, U i * h i = C δ := by
    apply hφ
    rw [map_sum]
    have h3 : ∀ i, φ (U i * h i) = φ (C δ) * (u i * φ (h i)) := by
      intro i
      have h4 : φ (U i) = φ (C δ) * u i := by
        have := hU i
        rw [Algebra.smul_def, ← hδb] at this
        exact this
      rw [map_mul, h4, mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, hu, mul_one]
  have h5 := congrArg (eval₂Hom (eval c) x) h2
  rw [map_sum, eval₂Hom_C] at h5
  rw [← h5]
  exact Finset.sum_eq_zero fun i _ => by rw [map_mul, show eval₂Hom (eval c) x (h i) = 0 from hx i, mul_zero]

theorem exists_der {ι : Type} (L : Type) [Field L] [Algebra ℂ L] [Algebra (Rg ι) L] [Algebra (Kg ι) L] [IsScalarTower ℂ (Rg ι) L]
    [IsScalarTower (Rg ι) (Kg ι) L] [FiniteDimensional (Kg ι) L] (v : ι → L) :
    ∃ D : Derivation ℂ L L, ∀ a, D (algebraMap (Rg ι) L (X a)) = v a := by
  haveI e1 : Algebra.FormallyEtale (Rg ι) (Kg ι) := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Rg ι))
  haveI : CharZero (Kg ι) := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℂ (Kg ι))
  haveI e2 : Algebra.FormallyEtale (Kg ι) L := Algebra.FormallyEtale.of_isSeparable (Kg ι) L
  haveI : Algebra.FormallyEtale (Rg ι) L := Algebra.FormallyEtale.comp (Rg ι) (Kg ι) L
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ (Rg ι) L
  let d0 : Derivation ℂ (Rg ι) L := mkDerivation ℂ v
  let ψ : L ⊗[Rg ι] (Ω[Rg ι⁄ℂ]) →ₗ[L] L := LinearMap.liftBaseChange L d0.liftKaehlerDifferential
  refine ⟨(ψ.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D ℂ L), fun a => ?_⟩
  change ψ (e.symm (KaehlerDifferential.D ℂ L (algebraMap (Rg ι) L (X a)))) = v a
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  change LinearMap.liftBaseChange L d0.liftKaehlerDifferential (1 ⊗ₜ KaehlerDifferential.D ℂ (Rg ι) (X a)) = v a
  rw [LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  exact mkDerivation_X ℂ v a

/-- No finite-dimensional space carries operators `M` (linear) and `D` (additive) with `D M = M D + 1` on a stable subset with a vector of the kernel. -/
theorem weyl {L V : Type} [Field L] [CharZero L] [AddCommGroup V] [Module L V] [FiniteDimensional L V] (M : V →ₗ[L] V) (D : V →+ V)
    (hDq : ∀ (k : ℕ) (w : V), D ((k : L) • w) = (k : L) • D w)
    (B : Set V) (hD : ∀ w ∈ B, D w ∈ B) (hDM : ∀ w ∈ B, D (M w) = w + M (D w)) (v : V) (hv : v ∈ B) (hMv : M v = 0) : v = 0 := by
  have hB : ∀ k, (D^[k]) v ∈ B := by
    intro k
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  have h1 : ∀ k : ℕ, M ((D^[k + 1]) v) = -(((k + 1 : ℕ) : L) • (D^[k]) v) := by
    intro k
    induction k with
    | zero =>
      have := hDM v hv
      rw [hMv, map_zero] at this
      rw [Function.iterate_one, Function.iterate_zero_apply]
      have h2 : M (D v) = -v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact this.symm
      rw [h2]; simp
    | succ k ih =>
      have h2 := hDM _ (hB (k + 1))
      rw [ih, map_neg, hDq, ← Function.iterate_succ_apply' D, ← Function.iterate_succ_apply' D] at h2
      have h3 : M ((D^[k + 1 + 1]) v) = -(((k + 1 : ℕ) : L) • (D^[k + 1]) v) - (D^[k + 1]) v := by rw [h2]; abel
      rw [h3]; push_cast; module
  have h4 : ∀ k : ℕ, ∃ c : L, c ≠ 0 ∧ (M ^ k) ((D^[k]) v) = c • v := by
    intro k
    induction k with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ k ih =>
      obtain ⟨c, hc, hk⟩ := ih
      refine ⟨-(((k + 1 : ℕ) : L)) * c, mul_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k))) hc, ?_⟩
      rw [pow_succ, Module.End.mul_apply, h1, map_neg, map_smul, hk, smul_smul, neg_mul, neg_smul]
  obtain ⟨k, -, hk⟩ := Module.End.exists_ker_pow_eq_ker_pow_succ M
  obtain ⟨c, hc, h5⟩ := h4 k
  have h6 : (D^[k]) v ∈ LinearMap.ker (M ^ k.succ) := by
    rw [LinearMap.mem_ker, Nat.succ_eq_add_one, pow_succ', Module.End.mul_apply, h5, map_smul, hMv, smul_zero]
  rw [← hk, LinearMap.mem_ker, h5] at h6
  exact (smul_eq_zero.1 h6).resolve_left hc

end N3LAST
end

section
/-! ## Module 5: the invariant polynomials of bounded degree have enough first and second derivatives at each point over each field extension. -/

namespace N3LAST
open MvPolynomial

section Jets
variable {G : Type} [Group G] [Fintype G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ)
variable (L : Type) [Field L] [Algebra ℂ L]

/-- The matrix of `g` over the field `L`. -/
noncomputable def ML (g : G) : Matrix (Fin n) (Fin n) L := (cm (ρ g)).map (algebraMap ℂ L)

/-- The sum of the translates of the monomial `X^s`. -/
noncomputable def fam (s : Fin n →₀ ℕ) : Po n := ∑ g, lsub (cm (ρ g)) (monomial s 1)

variable {ρ L}

theorem ML_mul (g h : G) : ML ρ L (g * h) = ML ρ L g * ML ρ L h := by
  unfold ML; rw [map_mul, cm_mul, Matrix.map_mul]

theorem ML_one : ML ρ L (1 : G) = 1 := by
  unfold ML; rw [map_one, cm_one]; exact Matrix.map_one _ (map_zero _) (map_one _)

theorem ML_orth (h : Orth ρ) (g : G) : (ML ρ L g).transpose * ML ρ L g = 1 := by
  have h1 := h.mul_transpose g
  have h2 : (cm (ρ g)).transpose * cm (ρ g) = 1 := mul_eq_one_comm.1 h1
  unfold ML
  rw [← Matrix.transpose_map, ← Matrix.map_mul, h2]; exact Matrix.map_one _ (map_zero _) (map_one _)

theorem ML_inv_transpose (h : Orth ρ) (g : G) : (ML ρ L g).transpose = ML ρ L g⁻¹ := by
  calc (ML ρ L g).transpose = (ML ρ L g).transpose * (ML ρ L g * ML ρ L g⁻¹) := by rw [← ML_mul, mul_inv_cancel, ML_one, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, ML_orth h, Matrix.one_mul]

theorem fam_inv (s : Fin n →₀ ℕ) : InvPoly ρ (fam ρ s) := by
  intro g
  unfold fam
  rw [pact_eq, map_sum]
  have h1 : ∀ x, lsub (cm (ρ g⁻¹)) (lsub (cm (ρ x)) (monomial s (1 : ℂ))) = lsub (cm (ρ (x * g⁻¹))) (monomial s 1) := fun x => by
    rw [lsub_lsub, ← cm_mul, ← map_mul]
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  exact Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun x => rfl

theorem fam_homog (s : Fin n →₀ ℕ) : (fam ρ s).IsHomogeneous s.degree :=
  IsHomogeneous.sum _ _ _ fun g _ => lsub_homog _ (isHomogeneous_monomial 1 rfl)

theorem ae_eq (x : Fin n → L) (p : Po n) : aeval x p = eval x (map (algebraMap ℂ L) p) := by
  rw [aeval_def, eval_map]

theorem map_lsub {d : ℕ} (M : Matrix (Fin n) (Fin d) ℂ) (p : Po n) : map (algebraMap ℂ L) (lsub M p) = lsub (M.map (algebraMap ℂ L)) (map (algebraMap ℂ L) p) := by
  have : (map (algebraMap ℂ L)).comp (lsub M).toRingHom = (lsub (M.map (algebraMap ℂ L))).toRingHom.comp (map (algebraMap ℂ L)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change map (algebraMap ℂ L) (lsub M (C c)) = lsub (M.map (algebraMap ℂ L)) (map (algebraMap ℂ L) (C c))
      rw [show lsub M (C c) = C c from (lsub M).commutes c, map_C, map_C]; exact ((lsub (M.map (algebraMap ℂ L))).commutes _).symm
    · intro i
      change map (algebraMap ℂ L) (lsub M (X i)) = lsub (M.map (algebraMap ℂ L)) (map (algebraMap ℂ L) (X i))
      rw [lsub_X, map_X, lsub_X, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_C, map_X]; rfl
  exact RingHom.congr_fun this p

theorem fam_sum (E : Finset (Fin n →₀ ℕ)) (q : MvPolynomial (Fin n) L) (hq : q.support ⊆ E) :
    ∑ s ∈ E, C (q.coeff s) * map (algebraMap ℂ L) (fam ρ s) = ∑ g, lsub (ML ρ L g) q := by
  have h1 : q = ∑ s ∈ E, C (q.coeff s) * monomial s (1 : L) := by
    conv_lhs => rw [← support_sum_monomial_coeff q]
    rw [Finset.sum_subset hq fun s _ hs => by rw [notMem_support_iff.1 hs, monomial_zero]]
    exact Finset.sum_congr rfl fun s _ => by rw [C_mul_monomial, mul_one]
  have h2 : ∀ g, lsub (ML ρ L g) q = ∑ s ∈ E, C (q.coeff s) * lsub (ML ρ L g) (monomial s 1) := by
    intro g
    conv_lhs => rw [h1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; congr 1; exact (lsub (ML ρ L g)).commutes _
  rw [Finset.sum_congr rfl fun g _ => h2 g, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold fam
  rw [map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [map_lsub, map_monomial, map_one]; rfl

/-- The linear form with coefficients `t` over `L`. -/
noncomputable def linL (t : Fin n → L) : MvPolynomial (Fin n) L := ∑ i, C (t i) * X i

theorem eval_linL (t x : Fin n → L) : eval x (linL t) = t ⬝ᵥ x := by
  unfold linL; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C, eval_X]

theorem lsub_linL (M : Matrix (Fin n) (Fin n) L) (t : Fin n → L) : lsub M (linL t) = linL (M.transpose.mulVec t) := by
  unfold linL
  rw [map_sum]
  have h1 : ∀ i, lsub M (C (t i) * X i) = ∑ j, C (t i * M i j) * X j := fun i => by
    rw [map_mul, lsub_X, show lsub M (C (t i)) = C (t i) from (lsub M).commutes _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [C_mul]; ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem pderiv_linL (t : Fin n → L) (i : Fin n) : pderiv i (linL t) = C (t i) := by
  classical
  unfold linL
  rw [map_sum, Finset.sum_eq_single i]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro j _ hj; rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pderiv_poly (t : Fin n → L) (φ : Polynomial L) (i : Fin n) :
    pderiv i (Polynomial.aeval (linL t) φ) = C (t i) * Polynomial.aeval (linL t) (Polynomial.derivative φ) := by
  rw [Derivation.map_aeval, pderiv_linL, smul_eq_mul, mul_comm]

theorem eval_poly (t x : Fin n → L) (φ : Polynomial L) : eval x (Polynomial.aeval (linL t) φ) = φ.eval (t ⬝ᵥ x) := by
  rw [← eval_linL, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have : (eval x).comp (algebraMap L (MvPolynomial (Fin n) L)) = RingHom.id L := by ext a; simp
  rw [this]; rfl

theorem poly_support (t : Fin n → L) (φ : Polynomial L) {D : ℕ} (hφ : φ.natDegree ≤ D) :
    ∀ s ∈ (Polynomial.aeval (linL t) φ).support, s.degree ≤ D := by
  have h1 : (linL t).totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (totalDegree_X i).le)
  have h2 : (Polynomial.aeval (linL t) φ).totalDegree ≤ D := by
    rw [Polynomial.aeval_eq_sum_range]
    refine totalDegree_finsetSum_le fun k hk => ?_
    refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
    have := Finset.mem_range.1 hk
    calc k * (linL t).totalDegree ≤ k * 1 := Nat.mul_le_mul_left _ h1
      _ ≤ D := by omega
  intro s hs
  have h3 := le_totalDegree hs
  rw [Finsupp.degree_eq_sum]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h3
  exact h3.trans h2

/-- First and second derivatives of the invariant `∑_g φ(t · g X)`. -/
theorem jet (E : Finset (Fin n →₀ ℕ)) {D : ℕ} (hE : ∀ s : Fin n →₀ ℕ, s.degree ≤ D → s ∈ E) (x t : Fin n → L) (φ : Polynomial L) (hφ : φ.natDegree ≤ D) :
    ∃ v : (Fin n →₀ ℕ) → L,
      (∀ i, ∑ s ∈ E, v s * aeval x (pderiv i (fam ρ s)) =
        ∑ g, (Polynomial.derivative φ).eval (t ⬝ᵥ (ML ρ L g).mulVec x) * (ML ρ L g).transpose.mulVec t i) ∧
      ∀ i j, ∑ s ∈ E, v s * aeval x (pderiv j (pderiv i (fam ρ s))) =
        ∑ g, (Polynomial.derivative (Polynomial.derivative φ)).eval (t ⬝ᵥ (ML ρ L g).mulVec x) *
          ((ML ρ L g).transpose.mulVec t i * (ML ρ L g).transpose.mulVec t j) := by
  let q := Polynomial.aeval (linL t) φ
  have h1 := fam_sum (ρ := ρ) E q fun s hs => hE s (poly_support t φ hφ s hs)
  have h2 : ∀ g, lsub (ML ρ L g) q = Polynomial.aeval (linL ((ML ρ L g).transpose.mulVec t)) φ := fun g => by
    rw [← lsub_linL, Polynomial.aeval_algHom_apply]
  have h3 : ∀ g, ((ML ρ L g).transpose.mulVec t) ⬝ᵥ x = t ⬝ᵥ (ML ρ L g).mulVec x := fun g => by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [Finset.sum_congr rfl fun g _ => h2 g] at h1
  refine ⟨fun s => q.coeff s, fun i => ?_, fun i j => ?_⟩
  · have h4 := congrArg (fun p => eval x (pderiv i p)) h1
    simp only [map_sum] at h4
    rw [Finset.sum_congr rfl fun s _ => show q.coeff s * aeval x (pderiv i (fam ρ s)) = eval x (pderiv i (C (q.coeff s) * map (algebraMap ℂ L) (fam ρ s))) by
      rw [pderiv_C_mul, map_mul, eval_C, pderiv_map, ae_eq], h4]
    exact Finset.sum_congr rfl fun g _ => by rw [pderiv_poly, map_mul, eval_C, eval_poly, h3, mul_comm]
  · have h4 := congrArg (fun p => eval x (pderiv j (pderiv i p))) h1
    simp only [map_sum] at h4
    rw [Finset.sum_congr rfl fun s _ => show q.coeff s * aeval x (pderiv j (pderiv i (fam ρ s))) = eval x (pderiv j (pderiv i (C (q.coeff s) * map (algebraMap ℂ L) (fam ρ s)))) by
      rw [pderiv_C_mul, pderiv_C_mul, map_mul, eval_C, pderiv_map, pderiv_map, ae_eq], h4]
    exact Finset.sum_congr rfl fun g _ => by rw [pderiv_poly, pderiv_C_mul, pderiv_poly, map_mul, map_mul, eval_C, eval_C, eval_poly, h3]; ring

variable [CharZero L]

theorem antideriv (ψ : Polynomial L) (k : ℕ) (hψ : ψ.natDegree ≤ k) : ∃ φ : Polynomial L, Polynomial.derivative φ = ψ ∧ φ.natDegree ≤ k + 1 := by
  refine ⟨∑ i ∈ Finset.range (k + 1), Polynomial.C (ψ.coeff i / ((i + 1 : ℕ) : L)) * Polynomial.X ^ (i + 1), ?_, ?_⟩
  · rw [Polynomial.derivative_sum]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ψ (n := k + 1) (by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, div_mul_cancel₀]
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero i)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have := Finset.mem_range.1 hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- `t` separates `x` from the other points of its orbit. -/
def Good (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (x t : Fin n → L) : Prop := ∀ g : G, (ML ρ L g).mulVec x ≠ x → t ⬝ᵥ (ML ρ L g).mulVec x ≠ t ⬝ᵥ x

theorem avoid_dot {κ : Type} [Fintype κ] (w : κ → Fin n → L) (hw : ∀ k, w k ≠ 0) : ∃ t : Fin n → L, ∀ k, t ⬝ᵥ w k ≠ 0 := by
  classical
  let U : κ → Subspace L (Fin n → L) := fun k =>
    { carrier := {t | t ⬝ᵥ w k = 0}
      add_mem' := fun {a b} ha hb => by
        have ha' : a ⬝ᵥ w k = 0 := ha
        have hb' : b ⬝ᵥ w k = 0 := hb
        change (a + b) ⬝ᵥ w k = 0; rw [add_dotProduct, ha', hb', add_zero]
      zero_mem' := zero_dotProduct _
      smul_mem' := fun c a ha => by
        have ha' : a ⬝ᵥ w k = 0 := ha
        change (c • a) ⬝ᵥ w k = 0; rw [smul_dotProduct, ha', smul_zero] }
  have hU : ∀ k t, t ∈ U k ↔ t ⬝ᵥ w k = 0 := fun k t => Iff.rfl
  have hs : (⊤ : Subspace L (Fin n → L)) ∉ Finset.univ.image U := by
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
    apply hw k
    funext i
    have h1 : Pi.single i (1 : L) ∈ U k := by rw [hk]; trivial
    rw [hU, single_one_dotProduct] at h1; exact h1
  obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hs)
  exact ⟨t, fun k hk => ht (Set.mem_iUnion₂.2 ⟨U k, Finset.mem_image_of_mem U (Finset.mem_univ k), (hU k t).2 hk⟩)⟩

theorem exists_good (x : Fin n → L) : ∃ t : Fin n → L, Good ρ x t := by
  classical
  obtain ⟨t, ht⟩ := avoid_dot (fun g : {g : G // (ML ρ L g).mulVec x ≠ x} => (ML ρ L g.1).mulVec x - x) fun g => sub_ne_zero.2 g.2
  refine ⟨t, fun g hg h => ht ⟨g, hg⟩ ?_⟩
  rw [dotProduct_sub, h, sub_self]

theorem good_line (x t u : Fin n → L) (ht : Good ρ x t) : ∃ c : L, c ≠ 0 ∧ Good ρ x (t + c • u) ∧ Good ρ x (t - c • u) := by
  classical
  let a : G → L := fun g => t ⬝ᵥ ((ML ρ L g).mulVec x - x)
  let b : G → L := fun g => u ⬝ᵥ ((ML ρ L g).mulVec x - x)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert (0 : L) (Finset.univ.image (fun g => -(a g) / b g) ∪ Finset.univ.image (fun g => a g / b g)))
  rw [Finset.mem_insert, not_or, Finset.mem_union, not_or] at hc
  obtain ⟨hc0, hc1, hc2⟩ := hc
  have key : ∀ g, (ML ρ L g).mulVec x ≠ x → a g + c * b g ≠ 0 ∧ a g - c * b g ≠ 0 := by
    intro g hg
    have ha : a g ≠ 0 := by
      intro h; apply ht g hg
      rw [← sub_eq_zero, ← dotProduct_sub]; exact h
    by_cases hb : b g = 0
    · rw [hb]; simpa using ha
    · constructor
      · intro h; apply hc1
        exact Finset.mem_image.2 ⟨g, Finset.mem_univ g, by rw [div_eq_iff hb]; linear_combination -h⟩
      · intro h; apply hc2
        exact Finset.mem_image.2 ⟨g, Finset.mem_univ g, by rw [div_eq_iff hb]; linear_combination h⟩
  refine ⟨c, hc0, fun g hg h => (key g hg).1 ?_, fun g hg h => (key g hg).2 ?_⟩
  · have : (t + c • u) ⬝ᵥ ((ML ρ L g).mulVec x - x) = 0 := by rw [dotProduct_sub, h, sub_self]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at this; exact this
  · have : (t - c • u) ⬝ᵥ ((ML ρ L g).mulVec x - x) = 0 := by rw [dotProduct_sub, h, sub_self]
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at this; exact this

end Jets

end N3LAST
end

section
/-! ## Module 6: at each critical point, over a finite extension of `ℂ(c)`, of the generic invariant polynomial of degree at most `D`, `|G| ≤ D`, the
Hessian is nonsingular. -/

namespace N3LAST
open MvPolynomial

theorem nd_prod {L : Type} [Field L] (R : Finset L) : (∏ s ∈ R, (Polynomial.X - Polynomial.C s)).natDegree ≤ R.card := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _s ∈ R, 1 := Finset.sum_le_sum fun s _ => Polynomial.natDegree_X_sub_C_le s
    _ = R.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]

section Gen
variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}
variable {L : Type} [Field L] [Algebra ℂ L]

/-- The stabilizer of `x`, as a finite set. -/
noncomputable def Kst (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (x : Fin n → L) : Finset G := by
  classical exact Finset.univ.filter fun g => (ML ρ L g).mulVec x = x

theorem mem_Kst {x : Fin n → L} {g : G} : g ∈ Kst ρ x ↔ (ML ρ L g).mulVec x = x := by
  classical
  unfold Kst; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ g)

theorem Kst_pos (x : Fin n → L) : 1 ≤ (Kst ρ x).card := Finset.card_pos.2 ⟨1, mem_Kst.2 (by rw [ML_one, Matrix.one_mulVec])⟩

/-- The values `t · g x`. -/
noncomputable def vals (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (x t : Fin n → L) : Finset L := by
  classical exact Finset.univ.image fun g => t ⬝ᵥ (ML ρ L g).mulVec x

theorem vals_card (x t : Fin n → L) : (Kst ρ x).card * (vals ρ x t).card ≤ Fintype.card G := by
  classical
  unfold vals
  refine Finset.mul_card_image_le_card _ _ fun a ha => ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 ha
  refine Finset.card_le_card_of_injOn (fun k => g * k) (fun k hk => ?_) fun a _ b _ h => mul_left_cancel h
  have hk' := mem_Kst.1 (Finset.mem_coe.1 hk)
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
  rw [ML_mul, ← Matrix.mulVec_mulVec, hk']

variable (ρ) in
/-- First and second derivatives at `x` of `∑ v_s fam_s`. -/
noncomputable def dat (E : Finset (Fin n →₀ ℕ)) (x : Fin n → L) : ((Fin n →₀ ℕ) → L) →ₗ[L] (Fin n → L) × (Fin n → Fin n → L) where
  toFun v := (fun i => ∑ s ∈ E, v s * aeval x (pderiv i (fam ρ s)), fun i j => ∑ s ∈ E, v s * aeval x (pderiv j (pderiv i (fam ρ s))))
  map_add' v w := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · change ∑ s ∈ E, (v s + w s) * aeval x (pderiv i (fam ρ s)) = (∑ s ∈ E, v s * aeval x (pderiv i (fam ρ s))) + ∑ s ∈ E, w s * aeval x (pderiv i (fam ρ s))
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => add_mul _ _ _
    · change ∑ s ∈ E, (v s + w s) * aeval x (pderiv j (pderiv i (fam ρ s))) = (∑ s ∈ E, v s * aeval x (pderiv j (pderiv i (fam ρ s)))) + ∑ s ∈ E, w s * aeval x (pderiv j (pderiv i (fam ρ s)))
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => add_mul _ _ _
  map_smul' c v := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · change ∑ s ∈ E, (c * v s) * aeval x (pderiv i (fam ρ s)) = c * ∑ s ∈ E, v s * aeval x (pderiv i (fam ρ s))
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_assoc _ _ _
    · change ∑ s ∈ E, (c * v s) * aeval x (pderiv j (pderiv i (fam ρ s))) = c * ∑ s ∈ E, v s * aeval x (pderiv j (pderiv i (fam ρ s)))
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_assoc _ _ _

/-- The averaged vector `∑_{g ∈ K} gᵀ t`. -/
noncomputable def av (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (x t : Fin n → L) (i : Fin n) : L := ∑ g ∈ Kst ρ x, (ML ρ L g).transpose.mulVec t i

/-- The averaged square `∑_{g ∈ K} (gᵀ t)(gᵀ t)ᵀ`. -/
noncomputable def sq (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (x t : Fin n → L) (i j : Fin n) : L :=
  ∑ g ∈ Kst ρ x, (ML ρ L g).transpose.mulVec t i * (ML ρ L g).transpose.mulVec t j

variable [CharZero L] (E : Finset (Fin n →₀ ℕ)) {D : ℕ} (hE : ∀ s : Fin n →₀ ℕ, s.degree ≤ D → s ∈ E) (hD : Fintype.card G ≤ D)

theorem split_sum (x t : Fin n → L) (ht : Good ρ x t) (ψ : Polynomial L) (a : L) (h1 : ψ.eval (t ⬝ᵥ x) = a)
    (h2 : ∀ s ∈ vals ρ x t, s ≠ t ⬝ᵥ x → ψ.eval s = 0) (F : G → L) :
    ∑ g, ψ.eval (t ⬝ᵥ (ML ρ L g).mulVec x) * F g = a * ∑ g ∈ Kst ρ x, F g := by
  classical
  rw [Finset.mul_sum]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Kst ρ x))]
  · exact Finset.sum_congr rfl fun g hg => by rw [mem_Kst.1 hg, h1]
  · intro g _ hg
    rw [h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ g)) (ht g fun h => hg (mem_Kst.2 h)), zero_mul]

include hE hD in
theorem grad_good (x t : Fin n → L) (ht : Good ρ x t) : ∃ v, (dat ρ E x v).1 = av ρ x t := by
  classical
  let R := (vals ρ x t).erase (t ⬝ᵥ x)
  let ψ0 : Polynomial L := ∏ s ∈ R, (Polynomial.X - Polynomial.C s)
  have h0 : ψ0.eval (t ⬝ᵥ x) ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun s hs => by
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_ne_zero.2 (Finset.ne_of_mem_erase hs).symm
  have hmem : t ⬝ᵥ x ∈ vals ρ x t := by
    refine Finset.mem_image.2 ⟨1, Finset.mem_univ _, ?_⟩
    rw [ML_one, Matrix.one_mulVec]
  have hc : R.card + 1 ≤ D := by
    rw [Finset.card_erase_add_one hmem]
    refine le_trans ?_ hD
    have := vals_card (ρ := ρ) x t
    exact le_trans (Nat.le_mul_of_pos_left _ (Kst_pos x)) this
  obtain ⟨φ, hφ1, hφ2⟩ := antideriv (Polynomial.C (ψ0.eval (t ⬝ᵥ x))⁻¹ * ψ0) R.card (by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact nd_prod _)
  obtain ⟨v, hv, -⟩ := jet (ρ := ρ) E hE x t φ (hφ2.trans hc)
  refine ⟨v, funext fun i => (hv i).trans ?_⟩
  rw [hφ1, split_sum x t ht _ 1 _ _, one_mul]; · rfl
  · rw [Polynomial.eval_mul, Polynomial.eval_C, inv_mul_cancel₀ h0]
  · intro s hs hne
    have hR : ψ0.eval s = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hs⟩) (by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
    rw [Polynomial.eval_mul, hR, mul_zero]

include hE hD in
theorem hess_good (x t : Fin n → L) (ht : Good ρ x t) (hK : 2 ≤ (Kst ρ x).card) : ∃ v, dat ρ E x v = (0, sq ρ x t) := by
  classical
  let R := (vals ρ x t).erase (t ⬝ᵥ x)
  let ψ0 : Polynomial L := ∏ s ∈ R, (Polynomial.X - Polynomial.C s)
  have h0 : ψ0.eval (t ⬝ᵥ x) ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun s hs => by
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_ne_zero.2 (Finset.ne_of_mem_erase hs).symm
  have hR : ∀ s ∈ vals ρ x t, s ≠ t ⬝ᵥ x → ψ0.eval s = 0 := by
    intro s hs hne
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hs⟩) (by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
  have hmem : t ⬝ᵥ x ∈ vals ρ x t := by
    refine Finset.mem_image.2 ⟨1, Finset.mem_univ _, ?_⟩
    rw [ML_one, Matrix.one_mulVec]
  have hc : 2 * R.card + 1 + 1 ≤ D := by
    have h1 : 2 * (vals ρ x t).card ≤ Fintype.card G := le_trans (Nat.mul_le_mul_right _ hK) (vals_card (ρ := ρ) x t)
    have h2 := Finset.card_erase_add_one hmem
    change R.card + 1 = _ at h2
    omega
  let ψ : Polynomial L := Polynomial.C ((ψ0.eval (t ⬝ᵥ x)) ^ 2)⁻¹ * ((Polynomial.X - Polynomial.C (t ⬝ᵥ x)) * ψ0 ^ 2)
  obtain ⟨φ, hφ1, hφ2⟩ := antideriv ψ (2 * R.card + 1) (by
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
    have h3 : (ψ0 ^ 2).natDegree ≤ 2 * R.card := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (nd_prod _))
    have h4 := Polynomial.natDegree_X_sub_C_le (t ⬝ᵥ x)
    omega)
  obtain ⟨v, hv, hw⟩ := jet (ρ := ρ) E hE x t φ (hφ2.trans hc)
  have hder : ∀ s, (Polynomial.derivative ψ).eval s = ((ψ0.eval (t ⬝ᵥ x)) ^ 2)⁻¹ * (ψ0.eval s ^ 2 + (s - t ⬝ᵥ x) * (2 * ψ0.eval s * (Polynomial.derivative ψ0).eval s)) := by
    intro s
    simp only [ψ, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_zero, Polynomial.eval_one]
    push_cast; ring
  refine ⟨v, Prod.ext (funext fun i => (hv i).trans ?_) (funext fun i => funext fun j => (hw i j).trans ?_)⟩
  · rw [hφ1, split_sum x t ht _ 0 _ _, zero_mul]; · rfl
    · simp only [ψ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, mul_zero]
    · intro s hs hne
      simp only [ψ, Polynomial.eval_mul, Polynomial.eval_pow, hR s hs hne]; ring
  · rw [hφ1, split_sum x t ht _ 1 _ _, one_mul]; · rfl
    · rw [hder, sub_self, zero_mul, add_zero, inv_mul_cancel₀ (pow_ne_zero 2 h0)]
    · intro s hs hne
      rw [hder, hR s hs hne]; ring

theorem av_add (x t u : Fin n → L) (c : L) : av ρ x (t + c • u) = av ρ x t + c • av ρ x u := by
  funext i
  change av ρ x (t + c • u) i = av ρ x t i + c * av ρ x u i
  unfold av
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => by rw [Matrix.mulVec_add, Matrix.mulVec_smul]; rfl

theorem sq_add (x t u : Fin n → L) (c : L) : sq ρ x (t + c • u) + sq ρ x (t - c • u) - (2 : L) • sq ρ x t = (2 * c ^ 2) • sq ρ x u := by
  funext i j
  change sq ρ x (t + c • u) i j + sq ρ x (t - c • u) i j - 2 * sq ρ x t i j = (2 * c ^ 2) * sq ρ x u i j
  unfold sq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

include hE hD in
theorem grad_all (x u : Fin n → L) : ∃ v, (dat ρ E x v).1 = av ρ x u := by
  obtain ⟨t, ht⟩ := exists_good (ρ := ρ) x
  obtain ⟨c, hc, h1, -⟩ := good_line x t u ht
  obtain ⟨a, ha⟩ := grad_good E hE hD x t ht
  obtain ⟨b, hb⟩ := grad_good E hE hD x _ h1
  refine ⟨c⁻¹ • (b - a), ?_⟩
  rw [map_smul, map_sub, Prod.smul_fst, Prod.fst_sub, ha, hb, av_add, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]

include hE hD in
theorem hess_all (x u : Fin n → L) (hK : 2 ≤ (Kst ρ x).card) : ∃ v, dat ρ E x v = (0, sq ρ x u) := by
  obtain ⟨t, ht⟩ := exists_good (ρ := ρ) x
  obtain ⟨c, hc, h1, h2⟩ := good_line x t u ht
  obtain ⟨a, ha⟩ := hess_good E hE hD x t ht hK
  obtain ⟨b, hb⟩ := hess_good E hE hD x _ h1 hK
  obtain ⟨d, hd⟩ := hess_good E hE hD x _ h2 hK
  have hc2 : (2 : L) * c ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  refine ⟨(2 * c ^ 2)⁻¹ • (b + d - (2 : L) • a), ?_⟩
  rw [map_smul, map_sub, map_add, map_smul, ha, hb, hd]
  refine Prod.ext ?_ ?_
  · change (2 * c ^ 2)⁻¹ • ((0 : Fin n → L) + 0 - (2 : L) • 0) = 0
    simp
  · change (2 * c ^ 2)⁻¹ • (sq ρ x (t + c • u) + sq ρ x (t - c • u) - (2 : L) • sq ρ x t) = sq ρ x u
    rw [sq_add, smul_smul, inv_mul_cancel₀ hc2, one_smul]

include hE hD in
theorem hess_one (ho : Orth ρ) (x : Fin n → L) (hK : 2 ≤ (Kst ρ x).card) : ∃ v, dat ρ E x v = (0, fun i j => if i = j then 1 else 0) := by
  classical
  choose v hv using fun k : Fin n => hess_all E hE hD x (Pi.single k 1) hK
  have hk : ((Kst ρ x).card : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨((Kst ρ x).card : L)⁻¹ • ∑ k, v k, ?_⟩
  rw [map_smul, map_sum, Finset.sum_congr rfl fun k _ => hv k]
  refine Prod.ext ?_ (funext fun i => funext fun j => ?_)
  · rw [Prod.smul_fst, Prod.fst_sum]
    simp
  · rw [Prod.smul_snd, Prod.snd_sum]
    change ((Kst ρ x).card : L)⁻¹ * (∑ k, sq ρ x (Pi.single k 1)) i j = _
    rw [Finset.sum_apply, Finset.sum_apply]
    have h1 : ∑ k, sq ρ x (Pi.single k 1) i j = ((Kst ρ x).card : L) * if i = j then 1 else 0 := by
      unfold sq
      rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun g _ => ?_
      have h2 := congrFun (congrFun (ML_orth (L := L) ho g) i) j
      rw [Matrix.one_apply] at h2
      rw [← h2, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_single_one]; rfl
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

theorem der_aeval (d : Derivation ℂ L L) (x : Fin n → L) (p : Po n) : d (aeval x p) = ∑ j, aeval x (pderiv j p) * d (x j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap]
    symm; exact Finset.sum_eq_zero fun j _ => by rw [pderiv_C, map_zero, zero_mul]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add, add_mul]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have h : ∀ j : Fin n, aeval x (pderiv j (p * X k)) * d (x j) = x k * (aeval x (pderiv j p) * d (x j)) + (if j = k then aeval x p * d (x k) else 0) := by
      intro j
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X, add_mul]
      congr 1
      · ring
      · split_ifs with hj
        · subst hj; rw [pderiv_X_self, map_one, mul_one]
        · rw [pderiv_X_of_ne (Ne.symm hj), map_zero, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _), add_comm]

variable (ρ) in
/-- The Hessian at `x` of the polynomial with coefficients `c`. -/
noncomputable def Smat (c : (Fin n →₀ ℕ) → L) (x : Fin n → L) : Matrix (Fin n) (Fin n) L := fun i j => (dat ρ E x c).2 i j

theorem der_grad (d : Derivation ℂ L L) (c : (Fin n →₀ ℕ) → L) (x : Fin n → L) (i : Fin n) :
    d ((dat ρ E x c).1 i) = (dat ρ E x fun s => d (c s)).1 i + (Smat ρ E c x).mulVec (fun j => d (x j)) i := by
  change d (∑ s ∈ E, c s * aeval x (pderiv i (fam ρ s))) = (∑ s ∈ E, d (c s) * aeval x (pderiv i (fam ρ s))) + ∑ j, (∑ s ∈ E, c s * aeval x (pderiv j (pderiv i (fam ρ s)))) * d (x j)
  rw [map_sum]
  have h1 : ∀ s, d (c s * aeval x (pderiv i (fam ρ s))) = d (c s) * aeval x (pderiv i (fam ρ s)) + ∑ j, c s * aeval x (pderiv j (pderiv i (fam ρ s))) * d (x j) := by
    intro s
    rw [Derivation.leibniz, der_aeval, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

theorem der_hess (d : Derivation ℂ L L) (c : (Fin n →₀ ℕ) → L) (x : Fin n → L) (hx : ∀ j, d (x j) = 0) (i j : Fin n) :
    d (Smat ρ E c x i j) = (dat ρ E x fun s => d (c s)).2 i j := by
  change d (∑ s ∈ E, c s * aeval x (pderiv j (pderiv i (fam ρ s)))) = ∑ s ∈ E, d (c s) * aeval x (pderiv j (pderiv i (fam ρ s)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Derivation.leibniz, der_aeval, Finset.sum_eq_zero fun k _ => by rw [hx k, mul_zero], smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- The fixed space of the stabilizer of `x`. -/
noncomputable def AL (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (x : Fin n → L) : Submodule L (Fin n → L) where
  carrier := {y | ∀ g ∈ Kst ρ x, (ML ρ L g).mulVec y = y}
  add_mem' := fun {a b} ha hb g hg => by rw [Matrix.mulVec_add, ha g hg, hb g hg]
  zero_mem' := fun g _ => Matrix.mulVec_zero _
  smul_mem' := fun c a ha g hg => by rw [Matrix.mulVec_smul, ha g hg]

theorem der_mem (d : Derivation ℂ L L) (x : Fin n → L) : (fun j => d (x j)) ∈ AL ρ x := by
  intro g hg
  funext i
  have h1 := congrFun (mem_Kst.1 hg) i
  have h2 := congrArg d h1
  rw [← h2]
  change ∑ j, ML ρ L g i j * d (x j) = d (∑ j, ML ρ L g i j * x j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, show ML ρ L g i j = algebraMap ℂ L (cm (ρ g) i j) from rfl, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem av_fixed (ho : Orth ρ) (x y : Fin n → L) (hy : y ∈ AL ρ x) : av ρ x y = ((Kst ρ x).card : L) • y := by
  funext i
  unfold av
  have h1 : ∀ g ∈ Kst ρ x, (ML ρ L g).transpose.mulVec y i = y i := by
    intro g hg
    have h2 := hy g hg
    conv_lhs => rw [← h2]
    rw [Matrix.mulVec_mulVec, ML_orth ho, Matrix.one_mulVec]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; rfl

include hE hD in
theorem crit_nondeg (ho : Orth ρ) (c : (Fin n →₀ ℕ) → L) (hder : ∀ v : (Fin n →₀ ℕ) → L, ∃ d : Derivation ℂ L L, ∀ s, d (c s) = v s)
    (x : Fin n → L) (hx : (dat ρ E x c).1 = 0) : (Smat ρ E c x).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set S := Smat ρ E c x
  have key : ∀ d : Derivation ℂ L L, S.mulVec (fun j => d (x j)) = -(dat ρ E x fun s => d (c s)).1 := by
    intro d
    funext i
    have h1 := der_grad (ρ := ρ) E d c x i
    rw [hx, Pi.zero_apply, map_zero] at h1
    change _ = -((dat ρ E x fun s => d (c s)).1 i)
    exact eq_neg_of_add_eq_zero_right h1.symm
  let T : AL ρ x →ₗ[L] (Fin n → L) := S.mulVecLin.comp (AL ρ x).subtype
  have hk : ((Kst ρ x).card : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := Kst_pos (ρ := ρ) x; omega)
  have h1 : AL ρ x ≤ LinearMap.range T := by
    intro y hy
    obtain ⟨u, hu⟩ := grad_all E hE hD x y
    obtain ⟨d, hd⟩ := hder (-(((Kst ρ x).card : L)⁻¹ • u))
    refine ⟨⟨_, der_mem (ρ := ρ) d x⟩, ?_⟩
    change S.mulVec (fun j => d (x j)) = y
    rw [key, funext hd, map_neg, map_smul, Prod.fst_neg, neg_neg, Prod.smul_fst, hu, av_fixed ho x y hy, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have h2 : LinearMap.ker T = ⊥ := by
    have h3 := Submodule.finrank_mono h1
    have h4 := LinearMap.finrank_range_add_finrank_ker T
    exact Submodule.finrank_eq_zero.1 (by omega)
  have h5 : ∀ y ∈ AL ρ x, S.mulVec y = 0 → y = 0 := by
    intro y hy h
    have : (⟨y, hy⟩ : AL ρ x) ∈ LinearMap.ker T := LinearMap.mem_ker.2 h
    rw [h2, Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  rcases Nat.lt_or_ge (Kst ρ x).card 2 with hK | hK
  · apply hv0
    refine h5 v ?_ hv
    intro g hg
    have h6 : (Kst ρ x).card = 1 := by have := Kst_pos (ρ := ρ) x; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h6
    have h7 : (1 : G) ∈ Kst ρ x := mem_Kst.2 (by rw [ML_one, Matrix.one_mulVec])
    rw [ha, Finset.mem_singleton] at h7 hg
    rw [hg, ← h7, ML_one, Matrix.one_mulVec]
  · obtain ⟨u, hu⟩ := hess_one E hE hD ho x hK
    obtain ⟨d, hd⟩ := hder u
    have hdx : ∀ j, d (x j) = 0 := by
      have h6 := key d
      rw [funext hd, hu] at h6
      exact congrFun (h5 _ (der_mem (ρ := ρ) d x) (h6.trans neg_zero))
    have hdS : ∀ i j, d (S i j) = if i = j then 1 else 0 := by
      intro i j
      rw [der_hess (ρ := ρ) E d c x hdx, funext hd, hu]
    apply hv0
    let Dv : (Fin n → L) →+ (Fin n → L) :=
      { toFun := fun w i => d (w i), map_zero' := funext fun i => map_zero d, map_add' := fun a b => funext fun i => map_add d _ _ }
    refine weyl S.mulVecLin Dv (fun k w => funext fun i => ?_) Set.univ (fun _ _ => trivial) (fun w _ => funext fun i => ?_) v trivial hv
    · change d ((k : L) * w i) = (k : L) * d (w i)
      rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]
    · change d (∑ j, S i j * w j) = w i + ∑ j, S i j * d (w j)
      rw [map_sum]
      have h8 : ∀ j, d (S i j * w j) = (if i = j then w j else 0) + S i j * d (w j) := by
        intro j
        rw [Derivation.leibniz, hdS, smul_eq_mul, smul_eq_mul, add_comm]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun j _ => h8 j, Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ i)]

end Gen

end N3LAST
end

section
/-! ## Module 7: Lemma 26.2 (choice of the form and of the perturbation) and the existence clause of Theorem 27.1. -/

namespace N3LAST
open MvPolynomial

/-- The complex Hessian matrix of `g` at `x`. -/
noncomputable def hess {n : ℕ} (g : Po n) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j => eval x (pderiv j (pderiv i g))

/-- All complex critical points of `g` are nondegenerate. -/
def Nondeg {n : ℕ} (g : Po n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (grad g i) = 0) → (hess g x).det ≠ 0

/-- The polynomial `∑ c_s q_s` with variable coefficients `c_s`. -/
noncomputable def gp {n : ℕ} {ι : Type} (E : Finset ι) (q : ι → Po n) : MvPolynomial (Fin n) (Rg ι) := ∑ s ∈ E, C (X s) * map C (q s)

theorem gp_L {n : ℕ} {ι : Type} (E : Finset ι) (q : ι → Po n) (L : Type) [Field L] [Algebra ℂ L] [Algebra (Rg ι) L] [IsScalarTower ℂ (Rg ι) L] (x : Fin n → L) :
    eval₂ (algebraMap (Rg ι) L) x (gp E q) = ∑ s ∈ E, algebraMap (Rg ι) L (X s) * aeval x (q s) := by
  unfold gp
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_map, aeval_def, IsScalarTower.algebraMap_eq ℂ (Rg ι) L]; rfl

theorem gp_C {n : ℕ} {ι : Type} (E : Finset ι) (q : ι → Po n) (c : ι → ℂ) (x : Fin n → ℂ) :
    eval₂ (eval c) x (gp E q) = ∑ s ∈ E, c s * eval x (q s) := by
  unfold gp
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval₂_mul, eval₂_C, eval_X, eval₂_map]
  congr 1
  have : (eval c).comp (C : ℂ →+* Rg ι) = RingHom.id ℂ := by ext a; simp
  rw [this]; rfl

section Pert
variable {G : Type} [Group G] [Fintype G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ)

/-- The invariant polynomial with coefficients `c`. -/
noncomputable def cmb (E : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → ℂ) : Po n := ∑ s ∈ E, C (c s) * fam ρ s

variable {ρ}

theorem cmb_inv (E : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → ℂ) : InvPoly ρ (cmb ρ E c) := by
  intro g
  unfold cmb
  rw [pact_eq, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, show lsub (cm (ρ g⁻¹)) (C (c s)) = C (c s) from (lsub (cm (ρ g⁻¹))).commutes _, ← pact_eq, fam_inv]

theorem cmb_homog {E : Finset (Fin n →₀ ℕ)} {D : ℕ} (hE : ∀ s ∈ E, s.degree = D) (c : (Fin n →₀ ℕ) → ℂ) : (cmb ρ E c).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have := (isHomogeneous_C (Fin n) (c s)).mul (fam_homog (ρ := ρ) s)
  rwa [zero_add, hE s hs] at this

theorem cmb_deg {E : Finset (Fin n →₀ ℕ)} {D : ℕ} (hD : 0 < D) (hE : ∀ s ∈ E, s.degree < D) (c : (Fin n →₀ ℕ) → ℂ) : (cmb ρ E c).totalDegree < D := by
  have h1 : (cmb ρ E c).totalDegree ≤ D - 1 := by
    refine totalDegree_finsetSum_le fun s hs => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    have := hE s hs
    exact (fam_homog (ρ := ρ) s).totalDegree_le.trans (by omega)
  omega

theorem cmb_grad (E : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → ℂ) (x : Fin n → ℂ) (i : Fin n) :
    eval x (grad (cmb ρ E c) i) = ∑ s ∈ E, c s * eval x (pderiv i (fam ρ s)) := by
  unfold grad cmb
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [pderiv_C_mul, map_mul, eval_C]

theorem cmb_hess (E : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → ℂ) (x : Fin n → ℂ) (i j : Fin n) :
    hess (cmb ρ E c) x i j = ∑ s ∈ E, c s * eval x (pderiv j (pderiv i (fam ρ s))) := by
  unfold hess cmb
  rw [map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [pderiv_C_mul, pderiv_C_mul, map_mul, eval_C]

/-- Each invariant polynomial is a combination of the orbit sums of the monomials of its support. -/
theorem inv_cmb {E : Finset (Fin n →₀ ℕ)} {f : Po n} (hf : InvPoly ρ f) (hE : f.support ⊆ E) : ∃ c, f = cmb ρ E c := by
  have h1 := fam_sum (ρ := ρ) (L := ℂ) E f hE
  have h2 : ∀ g, lsub (ML ρ ℂ g) f = f := by
    intro g
    have := hf g⁻¹
    rwa [pact_eq, inv_inv] at this
  rw [Finset.sum_congr rfl fun g _ => h2 g, Finset.sum_const, Finset.card_univ] at h1
  have hk : ((Fintype.card G : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun s => (Fintype.card G : ℂ)⁻¹ * f.coeff s, ?_⟩
  unfold cmb
  have h3 : ∑ s ∈ E, C ((Fintype.card G : ℂ)⁻¹ * f.coeff s) * fam ρ s = C (Fintype.card G : ℂ)⁻¹ * ∑ s ∈ E, C (f.coeff s) * map (algebraMap ℂ ℂ) (fam ρ s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [C_mul, mul_assoc]
    congr 2
    exact (map_id _).symm
  rw [h3, h1, nsmul_eq_mul, ← mul_assoc, show ((Fintype.card G : ℕ) : Po n) = C (Fintype.card G : ℂ) from (map_natCast C _).symm, ← C_mul, inv_mul_cancel₀ hk, C_1, one_mul]

/-- Almost all invariant polynomials of degree at most `D` have only nondegenerate critical points. -/
theorem almost_all (ho : Orth ρ) {D : ℕ} (hD : Fintype.card G ≤ D) (E : Finset (Fin n →₀ ℕ)) (hE : ∀ s : Fin n →₀ ℕ, s.degree ≤ D → s ∈ E) :
    ∃ δ : MvPolynomial (Fin n →₀ ℕ) ℂ, δ ≠ 0 ∧ ∀ c, eval c δ ≠ 0 → Nondeg (cmb ρ E c) := by
  classical
  let gr : Fin n → MvPolynomial (Fin n) (Rg (Fin n →₀ ℕ)) := fun i => gp E fun s => pderiv i (fam ρ s)
  let H : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (Rg (Fin n →₀ ℕ))) := fun i j => gp E fun s => pderiv j (pderiv i (fam ρ s))
  obtain ⟨δ, hδ, h⟩ := generic (m := Fin n ⊕ Unit) (Sum.elim gr fun _ => H.det) (by
    intro L _ _ _ _ _ _ _ x hx
    haveI : CharZero L := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℂ L)
    apply crit_nondeg (ρ := ρ) E hE hD ho (fun s => algebraMap (Rg (Fin n →₀ ℕ)) L (X s)) (exists_der L) x
    · funext i
      have h1 := hx (Sum.inl i)
      change eval₂ (algebraMap (Rg (Fin n →₀ ℕ)) L) x (gp E fun s => pderiv i (fam ρ s)) = 0 at h1
      rw [gp_L] at h1
      exact h1
    · have h1 := hx (Sum.inr ())
      change eval₂Hom (algebraMap (Rg (Fin n →₀ ℕ)) L) x H.det = 0 at h1
      rw [RingHom.map_det] at h1
      rw [← h1]
      congr 1
      funext i j
      exact (gp_L E _ L x).symm)
  refine ⟨δ, hδ, fun c hc x hx hdet => hc (h c x ?_)⟩
  rintro (i | u)
  · change eval₂ (eval c) x (gp E fun s => pderiv i (fam ρ s)) = 0
    rw [gp_C, ← cmb_grad]; exact hx i
  · change eval₂Hom (eval c) x H.det = 0
    rw [RingHom.map_det, ← hdet]
    congr 1
    funext i j
    rw [cmb_hess]; exact gp_C E _ c x

theorem onlyZero_of_sphere {D : ℕ} {f : Po n} (hf : f.IsHomogeneous (D + 1)) (h : ∀ x : Fin n → ℂ, ‖x‖ = 1 → ¬ ∀ i, eval x (grad f i) = 0) : OnlyZero (grad f) := by
  intro x hx
  by_contra h0
  have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  apply h (((‖x‖⁻¹ : ℝ) : ℂ) • x)
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h1]
  · intro i
    rw [homog_scale (grad_homog hf i), hx i, mul_zero]

/-- A finite set that contains the exponents of degree at most `D`. -/
noncomputable def expo (n D : ℕ) : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := Fin n) D).toFinset

theorem mem_expo {D : ℕ} {s : Fin n →₀ ℕ} : s ∈ expo n D ↔ s.degree ≤ D := by
  unfold expo; rw [Set.Finite.mem_toFinset]; rfl

/-- **Lemma 26.2.** -/
theorem lem_perturb (ho : Orth ρ) {D : ℕ} (h2 : 2 ≤ D) (hD : Fintype.card G ≤ D) {f : Po n} (hf : InvPoly ρ f) (hh : f.IsHomogeneous D) (h0 : OnlyZero (grad f)) :
    ∃ f' p : Po n, InvPoly ρ f' ∧ f'.IsHomogeneous D ∧ OnlyZero (grad f') ∧ InvPoly ρ p ∧ p.totalDegree < D ∧ Nondeg (f' + p) := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t, D = t + 1 := ⟨D - 1, by omega⟩
  let E := expo n (t + 1)
  let E1 := E.filter fun s => s.degree = t + 1
  let E2 := E.filter fun s => ¬ s.degree = t + 1
  have hE1 : ∀ s ∈ E1, s.degree = t + 1 := fun s hs => (Finset.mem_filter.1 hs).2
  have hE2 : ∀ s ∈ E2, s.degree < t + 1 := fun s hs => lt_of_le_of_ne (mem_expo.1 (Finset.mem_filter.1 hs).1) (Finset.mem_filter.1 hs).2
  obtain ⟨c0, hc0⟩ := inv_cmb (E := E1) hf (fun s hs => by
    have h3 : s.degree = t + 1 := by
      have := hh (mem_support_iff.1 hs)
      rwa [Finsupp.degree_eq_weight_one]
    exact Finset.mem_filter.2 ⟨mem_expo.2 h3.le, h3⟩)
  obtain ⟨δ, hδ, hn⟩ := almost_all (ρ := ρ) ho hD E fun s hs => mem_expo.2 hs
  let Y := Metric.sphere (0 : Fin n → ℂ) 1
  haveI : CompactSpace Y := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let Z : Set (((Fin n →₀ ℕ) → ℂ) × Y) := {q | ∀ i, eval q.2.1 (grad (cmb ρ E1 q.1) i) = 0}
  have hZ : IsClosed Z := by
    have : Z = ⋂ i, {q | ∑ s ∈ E1, q.1 s * eval q.2.1 (pderiv i (fam ρ s)) = 0} := by
      ext q
      rw [Set.mem_iInter]
      exact forall_congr' fun i => by rw [cmb_grad]; rfl
    rw [this]
    refine isClosed_iInter fun i => isClosed_eq (continuous_finsetSum _ fun s _ => ?_) continuous_const
    exact ((continuous_apply s).comp continuous_fst).mul ((MvPolynomial.continuous_eval _).comp (continuous_subtype_val.comp continuous_snd))
  have hU : IsOpen (Prod.fst '' Z)ᶜ := (isClosedMap_fst_of_compactSpace _ hZ).isOpen_compl
  have h3 : c0 ∈ (Prod.fst '' Z)ᶜ := by
    rintro ⟨⟨c, x⟩, hq, rfl⟩
    have h4 := h0 x.1 (fun i => by rw [hc0]; exact hq i)
    have h5 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [h4, norm_zero] at h5
    exact zero_ne_one h5
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hU c0 h3
  obtain ⟨c, hc, hcδ⟩ : ∃ c ∈ (Prod.fst '' Z)ᶜ, eval c δ ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hδ
    refine MvPolynomial.funext_set (fun a => if a ∈ I then u a else Set.univ) (fun a => ?_) fun x hx => ?_
    · split_ifs with ha
      · exact infinite_of_mem_nhds (c0 a) ((hu a ha).1.mem_nhds (hu a ha).2)
      · exact Set.infinite_univ
    · rw [map_zero]
      refine hne x (hIu fun a ha => ?_)
      have h6 : x a ∈ (if a ∈ I then u a else Set.univ) := hx a trivial
      rwa [if_pos (Finset.mem_coe.1 ha)] at h6
  have hsum : cmb ρ E1 c + cmb ρ E2 c = cmb ρ E c := Finset.sum_filter_add_sum_filter_not _ _ _
  refine ⟨cmb ρ E1 c, cmb ρ E2 c, cmb_inv _ _, cmb_homog hE1 c, onlyZero_of_sphere (cmb_homog hE1 c) fun x hx hz => ?_, cmb_inv _ _, cmb_deg (Nat.succ_pos t) hE2 c, ?_⟩
  · exact hc ⟨(c, ⟨x, mem_sphere_zero_iff_norm.2 hx⟩), hz, rfl⟩
  · rw [hsum]; exact hn c hcδ

/-- **Theorem 27.1, existence clause.** -/
theorem exists_form (ho : Orth ρ) {D : ℕ} (h1 : 1 ≤ D) (hD : Fintype.card G ∣ D) :
    ∃ f : Po n, InvPoly ρ f ∧ f.IsHomogeneous D ∧ OnlyZero (grad f) := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t, D = t + 1 := ⟨D - 1, by omega⟩
  obtain ⟨k, hk⟩ := hD
  let E := (expo n (t + 1)).filter fun s => s.degree = t + 1
  have hE : ∀ s ∈ E, s.degree = t + 1 := fun s hs => (Finset.mem_filter.1 hs).2
  have key : ∀ a : Fin n, ∃ δ : MvPolynomial (Fin n →₀ ℕ) ℂ, δ ≠ 0 ∧ ∀ c x, (∀ i, eval x (grad (cmb ρ E c) i) = 0) → x a = 1 → eval c δ = 0 := by
    intro a
    obtain ⟨δ, hδ, h⟩ := generic (m := Fin n ⊕ Unit) (Sum.elim (fun i => gp E fun s => pderiv i (fam ρ s)) fun _ => X a - 1) (by
      intro L _ _ _ _ _ _ _ x hx
      haveI : CharZero L := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℂ L)
      have h2 : ∀ i, ∑ s ∈ E, algebraMap (Rg (Fin n →₀ ℕ)) L (X s) * aeval x (pderiv i (fam ρ s)) = 0 := by
        intro i
        have h3 := hx (Sum.inl i)
        change eval₂ (algebraMap (Rg (Fin n →₀ ℕ)) L) x (gp E fun s => pderiv i (fam ρ s)) = 0 at h3
        rwa [gp_L] at h3
      have h3 : x ≠ 0 := by
        intro h4
        have h5 := hx (Sum.inr ())
        change eval₂ (algebraMap (Rg (Fin n →₀ ℕ)) L) x (X a - 1) = 0 at h5
        rw [eval₂_sub, eval₂_X, eval₂_one, h4, Pi.zero_apply, zero_sub, neg_eq_zero] at h5
        exact one_ne_zero h5
      have h4 : ∑ s ∈ E, algebraMap (Rg (Fin n →₀ ℕ)) L (X s) * aeval x (fam ρ s) = 0 := by
        have h5 : ∀ s ∈ E, ((t + 1 : ℕ) : L) * aeval x (fam ρ s) = ∑ i, x i * aeval x (pderiv i (fam ρ s)) := by
          intro s hs
          have h6 := congrArg (aeval x) (fam_homog (ρ := ρ) s).sum_X_mul_pderiv
          rw [map_sum, hE s hs, nsmul_eq_mul, map_mul, map_natCast] at h6
          rw [← h6]
          exact Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_X]
        have h6 : ((t + 1 : ℕ) : L) * ∑ s ∈ E, algebraMap (Rg (Fin n →₀ ℕ)) L (X s) * aeval x (fam ρ s) = 0 := by
          rw [Finset.mul_sum]
          have h7 : ∀ s ∈ E, ((t + 1 : ℕ) : L) * (algebraMap (Rg (Fin n →₀ ℕ)) L (X s) * aeval x (fam ρ s)) =
              ∑ i, x i * (algebraMap (Rg (Fin n →₀ ℕ)) L (X s) * aeval x (pderiv i (fam ρ s))) := by
            intro s hs
            rw [mul_left_comm, h5 s hs, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
          rw [Finset.sum_congr rfl h7, Finset.sum_comm]
          exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, h2 i, mul_zero]
        exact (mul_eq_zero.1 h6).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero t))
      have h5 : ∀ v : (Fin n →₀ ℕ) → L, ∑ s ∈ E, v s * aeval x (fam ρ s) = 0 := by
        intro v
        obtain ⟨d, hd⟩ := exists_der L v
        have h6 := congrArg d h4
        rw [map_zero, map_sum] at h6
        have h7 : ∀ s ∈ E, d (algebraMap (Rg (Fin n →₀ ℕ)) L (X s) * aeval x (fam ρ s)) = v s * aeval x (fam ρ s) +
            ∑ j, algebraMap (Rg (Fin n →₀ ℕ)) L (X s) * aeval x (pderiv j (fam ρ s)) * d (x j) := by
          intro s _
          rw [Derivation.leibniz, hd, der_aeval, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm, mul_comm (aeval x (fam ρ s))]
          congr 1
          exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
        rw [Finset.sum_congr rfl h7, Finset.sum_add_distrib, Finset.sum_comm] at h6
        rw [Finset.sum_eq_zero (s := Finset.univ) fun j _ => by rw [← Finset.sum_mul, h2 j, zero_mul], add_zero] at h6
        exact h6
      obtain ⟨l, hl⟩ := avoid_dot (fun g : G => (ML ρ L g).mulVec x) fun g hg => h3 (by
        have h6 := congrArg (ML ρ L g⁻¹).mulVec hg
        rwa [Matrix.mulVec_mulVec, ← ML_mul, inv_mul_cancel, ML_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h6)
      let q : MvPolynomial (Fin n) L := ∏ g, (lsub (ML ρ L g) (linL l)) ^ k
      have hlin : ∀ l : Fin n → L, (linL l).IsHomogeneous 1 := fun l => IsHomogeneous.sum _ _ _ fun i _ => by
        have := (isHomogeneous_C (Fin n) (l i)).mul (isHomogeneous_X L i)
        rwa [zero_add] at this
      have hq : q.IsHomogeneous (t + 1) := by
        have h6 := IsHomogeneous.prod Finset.univ (fun g => (lsub (ML ρ L g) (linL l)) ^ k) (fun _ : G => 1 * k) fun g _ => (by
          rw [lsub_linL]; exact (hlin _).pow k)
        rwa [Finset.sum_const, Finset.card_univ, one_mul, smul_eq_mul, ← hk] at h6
      have h6 := fam_sum (ρ := ρ) E q fun s hs => by
        have h7 : s.degree = t + 1 := by
          have := hq (mem_support_iff.1 hs)
          rwa [Finsupp.degree_eq_weight_one]
        exact Finset.mem_filter.2 ⟨mem_expo.2 h7.le, h7⟩
      have h7 : ∀ g, eval x (lsub (ML ρ L g) q) = ∏ g, (l ⬝ᵥ (ML ρ L g).mulVec x) ^ k := by
        intro g
        rw [eval_lsub, map_prod]
        have h8 : ∀ y, eval ((ML ρ L g).mulVec x) ((lsub (ML ρ L y) (linL l)) ^ k) = (l ⬝ᵥ (ML ρ L (y * g)).mulVec x) ^ k := fun y => by
          rw [map_pow, eval_lsub, eval_linL, Matrix.mulVec_mulVec, ← ML_mul]
        rw [Finset.prod_congr rfl fun y _ => h8 y]
        exact Fintype.prod_equiv (Equiv.mulRight g) _ _ fun y => rfl
      have h8 := congrArg (eval x) h6
      rw [map_sum, map_sum, Finset.sum_congr rfl fun g _ => h7 g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h8
      have h9 := h5 fun s => q.coeff s
      rw [Finset.sum_congr rfl fun s _ => show q.coeff s * aeval x (fam ρ s) = eval x (C (q.coeff s) * map (algebraMap ℂ L) (fam ρ s)) by rw [map_mul, eval_C, ae_eq], h8] at h9
      refine mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero k (hl g)) h9)
    refine ⟨δ, hδ, fun c x hx hxa => h c x ?_⟩
    rintro (i | u)
    · change eval₂ (eval c) x (gp E fun s => pderiv i (fam ρ s)) = 0
      rw [gp_C, ← cmb_grad]; exact hx i
    · change eval₂ (eval c) x (X a - 1) = 0
      rw [eval₂_sub, eval₂_X, eval₂_one, hxa, sub_self]
  choose δ hδ h using key
  have h2 : ∏ a, δ a ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hδ a
  obtain ⟨c, hc⟩ : ∃ c, eval c (∏ a, δ a) ≠ 0 := by
    by_contra hne
    push Not at hne
    exact h2 (MvPolynomial.funext fun c => by rw [hne c, map_zero])
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  refine ⟨cmb ρ E c, cmb_inv _ _, cmb_homog hE c, fun x hx => ?_⟩
  by_contra h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  refine hc a (Finset.mem_univ a) (h a c ((x a)⁻¹ • x) (fun i => ?_) ?_)
  · rw [homog_scale (grad_homog (cmb_homog hE c) i), hx i, mul_zero]
  · change (x a)⁻¹ * x a = 1
    exact inv_mul_cancel₀ ha

end Pert

end N3LAST
end

section
/-! ## Module 8: the count clause of Proposition 26.1. -/

namespace N3LAST
open MvPolynomial FCKOSZ

/-- The complexification of a real subspace of `ℝ^n`, as a set of complex vectors: real part and imaginary part are in `A`. -/
def cx {n : ℕ} (A : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℂ) := {x | (fun i => (x i).re) ∈ A ∧ (fun i => (x i).im) ∈ A}

/-- The set `T_A` of critical points of `g` in the complexified flat. -/
def critIn {n : ℕ} (g : Po n) (A : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℂ) := {x | (∀ i, eval x (grad g i) = 0) ∧ x ∈ cx A}

theorem td_pderiv {n t : ℕ} (ht : 1 ≤ t) {p : Po n} (hp : p.totalDegree < t + 1) (i : Fin n) : (pderiv i p).totalDegree < t := by
  have h1 : (pderiv i p).totalDegree ≤ t - 1 := by
    have h2 := sum_homogeneousComponent p
    rw [← h2, map_sum]
    refine totalDegree_finsetSum_le fun k hk => ?_
    have h3 := Finset.mem_range.1 hk
    have h4 := (homogeneousComponent_isHomogeneous k p).pderiv (i := i)
    exact h4.totalDegree_le.trans (by omega)
  omega

theorem td_lsub {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℂ) (p : Po n) : (lsub M p).totalDegree ≤ p.totalDegree := by
  have h2 := sum_homogeneousComponent p
  conv_lhs => rw [← h2]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun k hk => ?_
  have h3 := Finset.mem_range.1 hk
  exact (lsub_homog M (homogeneousComponent_isHomogeneous k p)).totalDegree_le.trans (by omega)

section Count
variable {G : Type} [Group G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

theorem cx_frame {d : ℕ} {A : Submodule ℝ (Fin n → ℝ)} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame A B) (x : Fin n → ℂ) :
    x ∈ cx A ↔ ∃ u, (cm B).mulVec u = x := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := (hB.2 _).1 h1
    obtain ⟨b, hb⟩ := (hB.2 _).1 h2
    refine ⟨fun k => (a k : ℂ) + (b k : ℂ) * Complex.I, ?_⟩
    funext i
    have e1 := congrFun ha i
    have e2 := congrFun hb i
    simp only [Matrix.mulVec, dotProduct] at e1 e2 ⊢
    rw [← Complex.re_add_im (x i), ← e1, ← e2]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.map_apply, Complex.coe_algebraMap]; ring
  · rintro ⟨u, rfl⟩
    refine ⟨(hB.2 _).2 ⟨fun k => (u k).re, ?_⟩, (hB.2 _).2 ⟨fun k => (u k).im, ?_⟩⟩
    · funext i
      simp only [Matrix.mulVec, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => by simp
    · funext i
      simp only [Matrix.mulVec, dotProduct, Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ => by simp

theorem hess_restr {d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (g : Po n) (u : Fin d → ℂ) :
    hess (lsub (cm B) g) u = (cm B).transpose * hess g ((cm B).mulVec u) * cm B := by
  funext i j
  unfold hess
  rw [pderiv_lsub, map_sum, map_sum, Matrix.mul_apply]
  have h1 : ∀ k, eval u (pderiv j (C (cm B k i) * lsub (cm B) (pderiv k g))) = ∑ l, cm B k i * eval ((cm B).mulVec u) (pderiv l (pderiv k g)) * cm B l j := by
    intro k
    rw [pderiv_C_mul, map_mul, eval_C, pderiv_lsub, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, eval_C, eval_lsub]; ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (Finset.sum_mul Finset.univ (fun k => cm B k i * eval ((cm B).mulVec u) (pderiv l (pderiv k g))) (cm B l j)).symm

theorem hess_comm (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) (g : G) (x : Fin n → ℂ) (hx : (cm (ρ g)).mulVec x = x) :
    hess p x * cm (ρ g) = cm (ρ g) * hess p x := by
  funext j i
  have h1 : eval x (pderiv i (pact ρ g⁻¹ (grad p j))) = eval x (pderiv i (comb (cm (ρ g⁻¹⁻¹)) (grad p) j)) := by rw [grad_equiv h hp g⁻¹ j]
  rw [pact_eq, inv_inv, pderiv_lsub, map_sum] at h1
  unfold comb at h1
  rw [map_sum, map_sum] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans ?_ (h1.trans ?_)
  · exact Finset.sum_congr rfl fun k _ => by rw [map_mul, eval_C, eval_lsub, hx, mul_comm]; rfl
  · exact Finset.sum_congr rfl fun k _ => by rw [pderiv_C_mul, map_mul, eval_C]; rfl

theorem nondeg_restr (h : Orth ρ) {g : Po n} (hg : InvPoly ρ g) (hn : Nondeg g) {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : IsFrame (fixSp ρ H) B) : Nondeg (lsub (cm B) g) := by
  intro u hu hdet
  have hc := (crit_restr h hg hB u).1 hu
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [hess_restr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
  obtain ⟨w, hw⟩ := frame_cfix hB ((hess g ((cm B).mulVec u)).mulVec ((cm B).mulVec v)) (fun k hk => by
    rw [Matrix.mulVec_mulVec, ← hess_comm h hg k _ (frame_fixed hB u k hk), ← Matrix.mulVec_mulVec, frame_fixed hB v k hk])
  rw [← hw, frame_cproj hB] at hv
  rw [hv, Matrix.mulVec_zero] at hw
  apply hn _ hc
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, fun h1 => hv0 ?_, hw.symm⟩
  rw [← frame_cproj hB v, h1, Matrix.mulVec_zero]

theorem exists_frame (A : Submodule ℝ (Fin n → ℝ)) : ∃ B : Matrix (Fin n) (Fin (Module.finrank ℝ A)) ℝ, IsFrame A B := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let A' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := A.map e.toLinearMap
  have hd : Module.finrank ℝ A' = Module.finrank ℝ A := LinearEquiv.finrank_map_eq e A
  let b := (stdOrthonormalBasis ℝ A').reindex (finCongr hd)
  have hin : ∀ i j, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 := fun i j => by
    classical
    have := orthonormal_iff_ite.1 b.orthonormal i j
    convert this
  let B : Matrix (Fin n) (Fin (Module.finrank ℝ A)) ℝ := Matrix.of fun i j => ((b j).1 i : ℝ)
  refine ⟨B, ?_, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · funext i j
    rw [Matrix.one_apply, ← hin i j]
    change ∑ k, B k i * B k j = inner ℝ (b i).1 (b j).1
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · have h1 : e v ∈ A' := ⟨v, hv, rfl⟩
    have h2 := b.sum_repr ⟨e v, h1⟩
    refine ⟨fun j => b.repr ⟨e v, h1⟩ j, ?_⟩
    funext i
    have h3 := congrArg (fun z : A' => z.1 i) h2
    simp only at h3
    rw [Submodule.coe_sum] at h3
    change ∑ j, B i j * _ = (e v) i
    rw [← h3]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · rintro ⟨u, rfl⟩
    have h1 : (∑ j, u j • (b j).1) ∈ A' := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b j).2
    obtain ⟨w, hw, hw'⟩ := h1
    have h2 : w = B.mulVec u := by
      funext i
      have h3 : (e w) i = (∑ j, u j • (b j).1) i := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hw'
      change (e w) i = ∑ j, B i j * u j
      rw [h3]
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [← h2]; exact hw

/-- The critical points in the flat, in coordinates. -/
theorem critIn_image (h : Orth ρ) {g : Po n} (hg : InvPoly ρ g) {d : ℕ} {H : Subgroup G} {B : Matrix (Fin n) (Fin d) ℝ} (hB : IsFrame (fixSp ρ H) B) :
    critIn g (fixSp ρ H) = (cm B).mulVec '' {u | ∀ j, eval u (grad (lsub (cm B) g) j) = 0} := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨u, rfl⟩ := (cx_frame hB x).1 h2
    exact ⟨u, (crit_restr h hg hB u).2 h1, rfl⟩
  · rintro ⟨u, h1, rfl⟩
    exact ⟨(crit_restr h hg hB u).1 h1, (cx_frame hB _).2 ⟨u, rfl⟩⟩

/-- **Proposition 26.1, the count.** -/
theorem morse_count (h : Orth ρ) {t : ℕ} (ht : 1 ≤ t) {f p : Po n} (hf : InvPoly ρ f) (hh : f.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad f))
    (hp : InvPoly ρ p) (hpd : p.totalDegree < t + 1) (hn : Nondeg (f + p)) (H : Subgroup G) :
    (critIn (f + p) (fixSp ρ H)).Finite ∧ Nat.card (critIn (f + p) (fixSp ρ H)) = t ^ Module.finrank ℝ (fixSp ρ H) := by
  obtain ⟨B, hB⟩ := exists_frame (fixSp ρ H)
  have hfp : InvPoly ρ (f + p) := fun g => by rw [map_add, hf g, hp g]
  have hinj : Function.Injective (cm B).mulVec := fun a b hab => by
    have := congrArg (cm B).transpose.mulVec hab
    rwa [frame_cproj hB, frame_cproj hB] at this
  have hF := lsub_homog (cm B) hh
  have h0' := onlyZero_restr h hf h0 hB
  have hreg : IsReg (grad (lsub (cm B) f)) := hsop_reg ht _ (fun i => grad_homog hF i) h0'
  have hdef : ∀ i, ∃ r : Po _, grad (lsub (cm B) (f + p)) i = grad (lsub (cm B) f) i + r ∧ r.totalDegree < t := fun i =>
    ⟨grad (lsub (cm B) p) i, by unfold grad; rw [map_add, map_add], td_pderiv ht ((td_lsub _ _).trans_lt hpd) i⟩
  obtain ⟨f1, e1⟩ := deform_finrank (fun i => grad_homog hF i) hreg hdef ht h0'
  obtain ⟨c1, c2⟩ := zero_count (grad (lsub (cm B) (f + p))) (fun x hx => by
    have h3 := nondeg_restr h hfp hn hB x hx
    rw [RingHom.map_det]; exact h3)
  rw [critIn_image h hfp hB]
  refine ⟨c1.image _, ?_⟩
  rw [Nat.card_image_of_injective hinj, c2, e1]
  exact jac_finrank ht hF h0'

end Count
end N3LAST
end

section
/-! ## Module 9: reflection groups; the existence clause of Theorem 27.2 from the cited singular polynomials of Feigin and Silantyev. -/

namespace N3LAST
open MvPolynomial FCKOSZ

/-- `M` is the orthogonal reflection in the hyperplane orthogonal to `a`, `a · a = 2`. -/
def IsRefl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) : Prop := a ⬝ᵥ a = 2 ∧ M = 1 - Matrix.vecMulVec a a

theorem vmv {K : Type} [CommRing K] {n : ℕ} (a b v : Fin n → K) : (Matrix.vecMulVec a b).mulVec v = (b ⬝ᵥ v) • a := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

section Refl
variable {G : Type} [Group G] [Fintype G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ)

/-- The reflections of the group. -/
noncomputable def refs : Finset G := by classical exact Finset.univ.filter fun s => ∃ a, IsRefl (ρ s) a

/-- A normal vector `α_s` of the mirror of `s`, of square length 2. -/
noncomputable def rt (s : G) : Fin n → ℝ := by classical exact if h : ∃ a, IsRefl (ρ s) a then h.choose else 0

/-- `ρ` is the geometric representation of a finite irreducible real reflection group (of rank at least one: there is a reflection). -/
structure ReflRep : Prop where
  orth : Orth ρ
  faithful : Function.Injective ρ
  gen : Subgroup.closure {s : G | ∃ a, IsRefl (ρ s) a} = ⊤
  irred : ∀ A : Submodule ℝ (Fin n → ℝ), (∀ g, ∀ v ∈ A, (ρ g).mulVec v ∈ A) → A = ⊥ ∨ A = ⊤
  nontriv : ∃ s a, IsRefl (ρ s) a

/-- `e` is a basic degree: one of the degrees of a system of algebraically independent homogeneous generators of the invariant ring. -/
def IsBasicDegree (e : ℕ) : Prop := ∃ (θ : Fin n → Po n) (dg : Fin n → ℕ), (∀ i, InvPoly ρ (θ i) ∧ (θ i).IsHomogeneous (dg i) ∧ 1 ≤ dg i) ∧
  AlgebraicIndependent ℂ θ ∧ (∀ p : Po n, InvPoly ρ p → p ∈ Algebra.adjoin ℂ (Set.range θ)) ∧ ∃ i, dg i = e

/-- The linear form `α · x` of a real vector on complex vectors. -/
noncomputable def cdot (a : Fin n → ℝ) (x : Fin n → ℂ) : ℂ := ∑ i, (a i : ℂ) * x i

/-- `q` is killed by the Dunkl operators `∇_u = ∂_u - c ∑_s α_s(u)/α_s(x) (1 - s)`, off the mirrors. -/
def Singular (c : ℂ) (q : Po n) : Prop := ∀ x u : Fin n → ℂ, (∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0) →
  ∑ j, u j * eval x (pderiv j q) = c * ∑ s ∈ refs ρ, cdot (rt ρ s) u / cdot (rt ρ s) x * (eval x q - eval ((cm (ρ s)).mulVec x) q)

/-- for a basic degree `e` and `m ≥ 0`
there is a nonconstant invariant polynomial whose partial derivatives are killed by the Dunkl operators with parameter `(e-1)/h + m`. -/
def FeiginSilantyev (h₀ : ℕ) : Prop := ∀ e m : ℕ, IsBasicDegree ρ e → ∃ p : Po n, InvPoly ρ p ∧ (∀ a : ℂ, p ≠ C a) ∧
  ∀ j, Singular ρ (((e : ℂ) - 1) / h₀ + m) (pderiv j p)

variable {ρ}

theorem mem_refs {s : G} : s ∈ refs ρ ↔ ∃ a, IsRefl (ρ s) a := by
  classical
  unfold refs; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ s)

theorem rt_spec {s : G} (hs : s ∈ refs ρ) : IsRefl (ρ s) (rt ρ s) := by
  classical
  unfold rt
  rw [dif_pos (mem_refs.1 hs)]; exact (mem_refs.1 hs).choose_spec

theorem refl_prop {M : Matrix (Fin n) (Fin n) ℝ} {a b : Fin n → ℝ} (ha : IsRefl M a) (hb : IsRefl M b) : ∃ k : ℝ, b = k • a := by
  have h1 : Matrix.vecMulVec a a = Matrix.vecMulVec b b := by
    have := ha.2.symm.trans hb.2
    exact sub_right_injective this
  have h2 := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N.mulVec b) h1
  simp only [vmv] at h2
  rw [hb.1] at h2
  refine ⟨(a ⬝ᵥ b) / 2, ?_⟩
  funext i
  have h3 := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul] at h3 ⊢
  linarith

theorem refl_apply {M : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} (ha : IsRefl M a) (v : Fin n → ℝ) : M.mulVec v = v - (a ⬝ᵥ v) • a := by
  rw [ha.2, Matrix.sub_mulVec, Matrix.one_mulVec, vmv]

theorem Orth.transpose_mul (h : Orth ρ) (g : G) : (ρ g).transpose * ρ g = 1 := mul_eq_one_comm.1 (h g)

theorem Orth.inv_eq (h : Orth ρ) (g : G) : ρ g⁻¹ = (ρ g).transpose := by
  calc ρ g⁻¹ = (ρ g).transpose * ρ g * ρ g⁻¹ := by rw [h.transpose_mul, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]

theorem Orth.dot (h : Orth ρ) (g : G) (v w : Fin n → ℝ) : (ρ g).mulVec v ⬝ᵥ (ρ g).mulVec w = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h.transpose_mul, Matrix.vecMul_one]

theorem Orth.dot' (h : Orth ρ) (g : G) (v w : Fin n → ℝ) : v ⬝ᵥ (ρ g).mulVec w = (ρ g⁻¹).mulVec v ⬝ᵥ w := by
  rw [← h.dot g⁻¹ v, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

theorem refl_conj (h : Orth ρ) {s : G} {a : Fin n → ℝ} (ha : IsRefl (ρ s) a) (g : G) : IsRefl (ρ (g * s * g⁻¹)) ((ρ g).mulVec a) := by
  refine ⟨by rw [h.dot, ha.1], ?_⟩
  rw [map_mul, map_mul, ha.2, h.inv_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h g]
  congr 1
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem refs_conj (h : Orth ρ) {s : G} (hs : s ∈ refs ρ) (g : G) : g * s * g⁻¹ ∈ refs ρ := by
  obtain ⟨a, ha⟩ := mem_refs.1 hs
  exact mem_refs.2 ⟨_, refl_conj h ha g⟩

theorem ReflRep.pos (hr : ReflRep ρ) : 0 < n := by
  obtain ⟨s, a, ha⟩ := hr.nontriv
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have h1 := ha.1
    simp [dotProduct] at h1
  · exact h

/-- `∑_s (1 - s) = h₀`, where `n h₀ = 2 (number of reflections)`. -/
theorem casimir (hr : ReflRep ρ) (hn : 0 < n) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) (v : Fin n → ℝ) :
    ∑ s ∈ refs ρ, (rt ρ s ⬝ᵥ v) • rt ρ s = (h₀ : ℝ) • v := by
  classical
  let C0 : Matrix (Fin n) (Fin n) ℝ := ∑ s ∈ refs ρ, Matrix.vecMulVec (rt ρ s) (rt ρ s)
  have hC : ∀ v, C0.mulVec v = ∑ s ∈ refs ρ, (rt ρ s ⬝ᵥ v) • rt ρ s := by
    intro v
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun s _ => by rw [vmv]
  have hC' : C0 = ∑ s ∈ refs ρ, (1 - ρ s) := Finset.sum_congr rfl fun s hs => by
    conv_rhs => rw [(rt_spec hs).2]
    rw [sub_sub_cancel]
  have hsym : C0.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [C0, Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hcomm : ∀ g, ρ g * C0 = C0 * ρ g := by
    intro g
    have h1 : ∑ s ∈ refs ρ, ρ g * (1 - ρ s) = ∑ s ∈ refs ρ, (1 - ρ s) * ρ g := by
      refine Finset.sum_bij (fun s _ => g * s * g⁻¹) (fun s hs => refs_conj hr.orth hs g) (fun a _ b _ h => by simpa using h) (fun s hs => ⟨g⁻¹ * s * g, ?_, by group⟩) fun s _ => ?_
      · have := refs_conj hr.orth hs g⁻¹; rwa [inv_inv] at this
      · rw [Matrix.mul_sub, Matrix.sub_mul, ← map_mul, ← map_mul, Matrix.one_mul, Matrix.mul_one]
        congr 2; group
    rw [hC', Finset.mul_sum, Finset.sum_mul, h1]
  haveI : NeZero n := ⟨hn.ne'⟩
  let i0 : Fin n := 0
  let lam := hsym.eigenvalues i0
  let A : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {v | C0.mulVec v = lam • v}
      add_mem' := fun {a b} ha hb => by
        have ha' : C0.mulVec a = lam • a := ha
        have hb' : C0.mulVec b = lam • b := hb
        change C0.mulVec (a + b) = lam • (a + b)
        rw [Matrix.mulVec_add, ha', hb', smul_add]
      zero_mem' := by change C0.mulVec 0 = lam • 0; rw [Matrix.mulVec_zero, smul_zero]
      smul_mem' := fun c a ha => by
        have ha' : C0.mulVec a = lam • a := ha
        change C0.mulVec (c • a) = lam • c • a
        rw [Matrix.mulVec_smul, ha', smul_comm] }
  have hA : A = ⊤ := by
    refine (hr.irred A fun g v hv => ?_).resolve_left fun h0 => ?_
    · have hv' : C0.mulVec v = lam • v := hv
      change C0.mulVec ((ρ g).mulVec v) = lam • (ρ g).mulVec v
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul]
    · have h1 : (⇑(hsym.eigenvectorBasis i0) : Fin n → ℝ) ∈ A := hsym.mulVec_eigenvectorBasis i0
      rw [h0, Submodule.mem_bot] at h1
      have h2 := hsym.eigenvectorBasis.orthonormal.ne_zero i0
      exact h2 (by ext k; exact congrFun h1 k)
  have hall : ∀ v, C0.mulVec v = lam • v := fun v => by have : v ∈ A := by { rw [hA]; trivial }; exact this
  have hdiag : C0 = lam • 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [hall, Matrix.smul_mulVec, Matrix.one_mulVec]
  have ht1 : C0.trace = 2 * (refs ρ).card := by
    simp only [C0, Matrix.trace_sum, Matrix.trace_vecMulVec]
    rw [Finset.sum_congr rfl fun s hs => (rt_spec hs).1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have ht2 : C0.trace = lam * n := by rw [hdiag, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hlam : lam = h₀ := by
    have h1 : (h₀ : ℝ) * n = 2 * (refs ρ).card := by exact_mod_cast hh
    have h2 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact mul_right_cancel₀ h2 (by rw [h1, ← ht1, ht2])
  rw [← hC, hall, hlam]

/-! ### Complex versions -/

theorem cdot_re (a : Fin n → ℝ) (x : Fin n → ℂ) : (cdot a x).re = a ⬝ᵥ fun i => (x i).re := by
  unfold cdot; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => by simp

theorem cdot_im (a : Fin n → ℝ) (x : Fin n → ℂ) : (cdot a x).im = a ⬝ᵥ fun i => (x i).im := by
  unfold cdot; rw [Complex.im_sum]; exact Finset.sum_congr rfl fun i _ => by simp

theorem cdot_add (a : Fin n → ℝ) (x y : Fin n → ℂ) (z : ℂ) : cdot a (x + z • y) = cdot a x + z * cdot a y := by
  unfold cdot; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem cdot_smul (a : Fin n → ℝ) (x : Fin n → ℂ) (z : ℂ) : cdot a (z • x) = z * cdot a x := by
  unfold cdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem casimir_c (hr : ReflRep ρ) (hn : 0 < n) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) (v : Fin n → ℂ) (i : Fin n) :
    ∑ s ∈ refs ρ, cdot (rt ρ s) v * (rt ρ s i : ℂ) = (h₀ : ℂ) * v i := by
  apply Complex.ext
  · have h1 := congrFun (casimir hr hn hh fun i => (v i).re) i
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.natCast_re, Complex.natCast_im, zero_mul, cdot_re]
    exact h1
  · have h1 := congrFun (casimir hr hn hh fun i => (v i).im) i
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [Complex.im_sum]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, cdot_im]
    exact h1

theorem refl_c {s : G} (hs : s ∈ refs ρ) (v : Fin n → ℂ) (i : Fin n) : (cm (ρ s)).mulVec v i = v i - cdot (rt ρ s) v * (rt ρ s i : ℂ) := by
  conv_lhs => rw [(rt_spec hs).2]
  have h1 : cm (1 - Matrix.vecMulVec (rt ρ s) (rt ρ s)) = 1 - Matrix.vecMulVec (fun i => (rt ρ s i : ℂ)) (fun i => (rt ρ s i : ℂ)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.one_apply, map_sub, map_mul, Complex.coe_algebraMap]
    split_ifs <;> simp
  rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, vmv]; rfl

/-- The gradient of an invariant polynomial is equivariant. -/
theorem grad_apply (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) (g : G) (x : Fin n → ℂ) (j : Fin n) :
    eval ((cm (ρ g)).mulVec x) (grad p j) = (cm (ρ g)).mulVec (fun i => eval x (grad p i)) j := by
  have h1 := congrArg (eval x) (grad_equiv h hp g⁻¹ j)
  rw [pact_eq, inv_inv, eval_lsub] at h1
  rw [h1]
  unfold comb
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]

/-- The Dunkl equation (20.1) for the gradient of an invariant polynomial. -/
theorem dunkl (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) {c : ℂ} (hs : ∀ j, Singular ρ c (pderiv j p)) (x u : Fin n → ℂ)
    (hx : ∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0) (i : Fin n) :
    ∑ j, u j * eval x (pderiv j (grad p i)) = c * ∑ s ∈ refs ρ, cdot (rt ρ s) u / cdot (rt ρ s) x * (cdot (rt ρ s) (fun k => eval x (grad p k)) * (rt ρ s i : ℂ)) := by
  rw [show grad p i = pderiv i p from rfl, hs i x u hx]
  congr 1
  refine Finset.sum_congr rfl fun s hs' => ?_
  congr 1
  rw [show pderiv i p = grad p i from rfl, grad_apply h hp, refl_c hs', sub_sub_cancel]

end Refl

end N3LAST
end

section
/-! ## Module 10: homogeneity and isolation of the invariant of Feigin and Silantyev, and its explicit Morse perturbation. -/

namespace N3LAST
open MvPolynomial FCKOSZ Filter Topology

theorem comp_shift {n m : ℕ} (φ : Po n →ₗ[ℂ] Po m) (a : ℕ) (h : ∀ k q, q.IsHomogeneous (k + a) → (φ q).IsHomogeneous k)
    (h0 : ∀ k q, k < a → q.IsHomogeneous k → φ q = 0) (k : ℕ) (p : Po n) : homogeneousComponent k (φ p) = φ (homogeneousComponent (k + a) p) := by
  have hk : ∀ j, homogeneousComponent k (φ (homogeneousComponent j p)) = if j = k + a then φ (homogeneousComponent (k + a) p) else 0 := by
    intro j
    have hj := homogeneousComponent_isHomogeneous j p
    split_ifs with e
    · subst e; exact homogeneousComponent_of_mem (h k _ hj) |>.trans (if_pos rfl)
    · rcases Nat.lt_or_ge j a with h1 | h1
      · rw [h0 j _ h1 hj, map_zero]
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h1
        rw [homogeneousComponent_of_mem (h l _ hj), if_neg]; omega
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun j _ => hk j, Finset.sum_ite_eq']
  split_ifs with h1
  · rfl
  · rw [homogeneousComponent_eq_zero _ p (by rw [Finset.mem_range] at h1; omega), map_zero]

theorem comp_pderiv {n : ℕ} (i : Fin n) (k : ℕ) (p : Po n) : homogeneousComponent k (pderiv i p) = pderiv i (homogeneousComponent (k + 1) p) :=
  comp_shift (pderiv i).toLinearMap 1 (fun k q hq => hq.pderiv) (fun k q hk hq => by
    obtain rfl : k = 0 := by omega
    have : q.totalDegree = 0 := Nat.le_zero.1 hq.totalDegree_le
    rw [totalDegree_eq_zero_iff_eq_C] at this
    change pderiv i q = 0
    rw [this, pderiv_C]) k p

theorem comp_lsub {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℂ) (k : ℕ) (p : Po n) : homogeneousComponent k (lsub M p) = lsub M (homogeneousComponent k p) :=
  comp_shift (lsub M).toLinearMap 0 (fun k q hq => lsub_homog M hq) (fun k q hk _ => absurd hk (Nat.not_lt_zero k)) k p

/-- Euler's equation gives homogeneity. -/
theorem euler_homog {n t : ℕ} {q : Po n} (h : ∑ j, X j * pderiv j q = C (t : ℂ) * q) : q.IsHomogeneous t := by
  have h1 : ∀ k, k ≠ t → homogeneousComponent k q = 0 := by
    intro k hk
    let E : Po n →ₗ[ℂ] Po n := ∑ j, (LinearMap.mulLeft ℂ (X j : Po n)).comp (pderiv j).toLinearMap
    have hE : ∀ p, E p = ∑ j, X j * pderiv j p := fun p => by simp only [E, LinearMap.sum_apply]; rfl
    have hE2 : ∀ (k : ℕ) (p : Po n), p.IsHomogeneous k → E p = C (k : ℂ) * p := fun k p hp => by
      rw [hE, hp.sum_X_mul_pderiv, nsmul_eq_mul, map_natCast]
    have h2 := comp_shift E 0 (fun k p hp => by
      rw [hE2 k p hp]; have := (isHomogeneous_C (Fin n) (k : ℂ)).mul hp; rwa [zero_add] at this) (fun k q hk _ => absurd hk (Nat.not_lt_zero k)) k q
    rw [Nat.add_zero, hE, h, hE2 k _ (homogeneousComponent_isHomogeneous k q), homogeneousComponent_C_mul] at h2
    have h3 : C ((t : ℂ) - k) * homogeneousComponent k q = 0 := by rw [C_sub, sub_mul, sub_eq_zero]; exact h2
    refine (mul_eq_zero.1 h3).resolve_left fun h4 => hk ?_
    rw [C_eq_zero, sub_eq_zero] at h4
    exact_mod_cast h4.symm
  rw [← sum_homogeneousComponent q]
  refine IsHomogeneous.sum _ _ _ fun k _ => ?_
  by_cases hk : k = t
  · subst hk; exact homogeneousComponent_isHomogeneous _ _
  · rw [h1 k hk]; exact isHomogeneous_zero _ _ _

/-- The polynomial `q` on the line `x + z u`. -/
noncomputable def lineP {n : ℕ} (x u : Fin n → ℂ) (q : Po n) : Polynomial ℂ := aeval (fun j => Polynomial.C (x j) + Polynomial.C (u j) * Polynomial.X) q

theorem eval_lineP {n : ℕ} (x u : Fin n → ℂ) (q : Po n) (z : ℂ) : (lineP x u q).eval z = eval (x + z • u) q := by
  have : (Polynomial.evalRingHom z).comp (aeval (fun j => Polynomial.C (x j) + Polynomial.C (u j) * Polynomial.X) : Po n →ₐ[ℂ] Polynomial ℂ).toRingHom = eval (x + z • u) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (lineP x u (C c)).eval z = _
      unfold lineP
      rw [aeval_C, eval_C]; exact Polynomial.eval_C
    · intro j
      change (lineP x u (X j)).eval z = _
      unfold lineP
      rw [aeval_X, eval_X]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  exact RingHom.congr_fun this q

theorem der_lineP {n : ℕ} (x u : Fin n → ℂ) (q : Po n) : Polynomial.derivative (lineP x u q) = ∑ j, Polynomial.C (u j) * lineP x u (pderiv j q) := by
  classical
  unfold lineP
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Polynomial.algebraMap_eq, Polynomial.derivative_C]
    symm; exact Finset.sum_eq_zero fun j _ => by rw [pderiv_C, map_zero, mul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add, mul_add]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, aeval_X]
    have h1 : Polynomial.derivative (Polynomial.C (x k) + Polynomial.C (u k) * Polynomial.X) = Polynomial.C (u k) := by simp
    set A := (aeval (fun j => Polynomial.C (x j) + Polynomial.C (u j) * Polynomial.X) : Po n →ₐ[ℂ] Polynomial ℂ) with hA
    have h2 : ∀ j, Polynomial.C (u j) * A (pderiv j (p * X k)) = Polynomial.C (u j) * A (pderiv j p) * (Polynomial.C (x k) + Polynomial.C (u k) * Polynomial.X) + (if j = k then A p * Polynomial.C (u k) else 0) := by
      intro j
      have h3 : A (X k) = Polynomial.C (x k) + Polynomial.C (u k) * Polynomial.X := aeval_X _ k
      rw [pderiv_mul, map_add, map_mul, map_mul, h3]
      split_ifs with hj
      · subst hj; rw [pderiv_X_self, map_one]; ring
      · rw [pderiv_X_of_ne (Ne.symm hj), map_zero]; ring
    rw [h1, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _), Finset.sum_mul]

/-- The order of vanishing at zero of a nonzero vector of polynomials. -/
theorem vanish_order {n : ℕ} (i0 : Fin n) : ∀ (N : ℕ) (P : Fin n → Polynomial ℂ), P i0 ≠ 0 → (P i0).natDegree ≤ N →
    ∃ (a : ℕ) (v : Fin n → Polynomial ℂ), (∀ i, P i = Polynomial.X ^ a * v i) ∧ ∃ i, (v i).eval 0 ≠ 0 := by
  intro N
  induction N with
  | zero =>
    intro P h0 hN
    refine ⟨0, P, fun i => by rw [pow_zero, one_mul], i0, fun h => h0 ?_⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hN] at h ⊢
    rw [Polynomial.eval_C] at h; rw [h, Polynomial.C_0]
  | succ N ih =>
    intro P h0 hN
    by_cases h1 : ∃ i, (P i).eval 0 ≠ 0
    · exact ⟨0, P, fun i => by rw [pow_zero, one_mul], h1⟩
    · push Not at h1
      have h2 : ∀ i, ∃ Q, P i = Polynomial.X * Q := fun i => Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h1 i)
      choose Q hQ using h2
      have h3 : Q i0 ≠ 0 := fun h => h0 (by rw [hQ, h, mul_zero])
      have h4 : (P i0).natDegree = (Q i0).natDegree + 1 := by rw [hQ, Polynomial.natDegree_X_mul h3]
      obtain ⟨a, v, hv, hi⟩ := ih Q h3 (by omega)
      exact ⟨a + 1, v, fun i => by rw [hQ, hv, pow_succ']; ring, hi⟩

section Refl
variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- The coefficient function of the reflection `s` on the line `x + z u`, continuous at zero. -/
noncomputable def bet (a : Fin n → ℝ) (x u : Fin n → ℂ) (z : ℂ) : ℂ := by
  classical exact if cdot a x = 0 then 1 else z * cdot a u / (cdot a x + z * cdot a u)

theorem bet_cont (a : Fin n → ℝ) (x u : Fin n → ℂ) : ContinuousAt (bet a x u) 0 := by
  unfold bet
  split_ifs with h
  · exact continuousAt_const
  · refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rwa [zero_mul, add_zero]

theorem bet_zero (a : Fin n → ℝ) (x u : Fin n → ℂ) : bet a x u 0 = (by classical exact if cdot a x = 0 then 1 else 0) := by
  unfold bet
  split_ifs with h
  · rfl
  · rw [zero_mul, zero_div]

theorem bet_eq {a : Fin n → ℝ} {x u : Fin n → ℂ} {z : ℂ} (hz : cdot a (x + z • u) ≠ 0) : z * (cdot a u / cdot a (x + z • u)) = bet a x u z := by
  unfold bet
  rw [cdot_add] at hz ⊢
  split_ifs with h
  · rw [h, zero_add] at hz ⊢
    rw [← mul_div_assoc, div_self hz]
  · rw [mul_div_assoc]

theorem off_mirrors (x u : Fin n → ℂ) (hu : ∀ s ∈ refs ρ, cdot (rt ρ s) x = 0 → cdot (rt ρ s) u ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ s ∈ refs ρ, cdot (rt ρ s) (x + z • u) ≠ 0 := by
  rw [Filter.eventually_all_finset]
  intro s hs
  by_cases h : cdot (rt ρ s) x = 0
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [cdot_add, h, zero_add]
    exact mul_ne_zero hz (hu s hs h)
  · have h1 : ContinuousAt (fun z : ℂ => cdot (rt ρ s) (x + z • u)) 0 := by
      have : (fun z : ℂ => cdot (rt ρ s) (x + z • u)) = fun z => cdot (rt ρ s) x + z * cdot (rt ρ s) u := funext fun z => cdot_add _ _ _ _
      rw [this]; fun_prop
    exact (h1.eventually_ne (by rw [zero_smul, add_zero]; exact h)).filter_mono nhdsWithin_le_nhds

/-- The leading term of the gradient on a line through a zero is an eigenvector of `T_x = ∑_{s : α_s(x) = 0} (1 - s)`. -/
theorem leading (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) {c : ℂ} (hs : ∀ j, Singular ρ c (pderiv j p)) (x u : Fin n → ℂ)
    (hu : ∀ s ∈ refs ρ, cdot (rt ρ s) x = 0 → cdot (rt ρ s) u ≠ 0) (a : ℕ) (v : Fin n → Polynomial ℂ)
    (hv : ∀ i, lineP x u (grad p i) = Polynomial.X ^ a * v i) (i : Fin n) :
    (a : ℂ) * (v i).eval 0 = c * ∑ s ∈ refs ρ, bet (rt ρ s) x u 0 * (cdot (rt ρ s) (fun k => (v k).eval 0) * (rt ρ s i : ℂ)) := by
  have hcont : ∀ q : Polynomial ℂ, ContinuousAt (fun z => q.eval z) 0 := fun q => q.continuous.continuousAt
  have hcd : ∀ s, ContinuousAt (fun z => cdot (rt ρ s) (fun k => (v k).eval z)) 0 := fun s => by
    unfold cdot
    exact (continuous_finsetSum _ fun k _ => continuous_const.mul (v k).continuous).continuousAt
  let L : ℂ → ℂ := fun z => (a : ℂ) * (v i).eval z + z * (Polynomial.derivative (v i)).eval z
  let R : ℂ → ℂ := fun z => c * ∑ s ∈ refs ρ, bet (rt ρ s) x u z * (cdot (rt ρ s) (fun k => (v k).eval z) * (rt ρ s i : ℂ))
  have hL : ContinuousAt L 0 := ((continuousAt_const.mul (hcont _)).add (continuousAt_id.mul (hcont _)))
  have hR : ContinuousAt R 0 := by
    refine continuousAt_const.mul ?_
    exact tendsto_finsetSum _ fun s _ => (bet_cont _ x u).mul ((hcd s).mul continuousAt_const)
  have hLR : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L z = R z := by
    filter_upwards [off_mirrors (ρ := ρ) x u hu, self_mem_nhdsWithin] with z hz hz0
    have hz0 : z ≠ 0 := hz0
    have h1 := dunkl h hp hs (x + z • u) u hz i
    have h2 : ∑ j, u j * eval (x + z • u) (pderiv j (grad p i)) = (Polynomial.derivative (lineP x u (grad p i))).eval z := by
      rw [der_lineP, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lineP]
    have h3 : ∀ s, cdot (rt ρ s) (fun k => eval (x + z • u) (grad p k)) = z ^ a * cdot (rt ρ s) (fun k => (v k).eval z) := by
      intro s
      rw [← cdot_smul]
      congr 1
      funext k
      rw [← eval_lineP, hv, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]; rfl
    have h4 : z * (Polynomial.derivative (lineP x u (grad p i))).eval z = z ^ a * L z := by
      rw [hv, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, L]
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0; simp
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        rw [Nat.add_sub_cancel]; push_cast; ring
    have h5 : z ^ a * L z = z ^ a * R z := by
      rw [← h4, ← h2, h1]
      simp only [R]
      rw [mul_left_comm z, mul_left_comm (z ^ a), Finset.mul_sum (refs ρ) _ z, Finset.mul_sum (refs ρ) _ (z ^ a)]
      congr 1
      refine Finset.sum_congr rfl fun s hs' => ?_
      rw [h3, ← bet_eq (hz s hs')]; ring
    exact mul_left_cancel₀ (pow_ne_zero a hz0) h5
  have h6 := tendsto_nhds_unique_of_eventuallyEq (hL.mono_left nhdsWithin_le_nhds) (hR.mono_left nhdsWithin_le_nhds) hLR
  simp only [L, R, zero_mul, add_zero] at h6
  exact h6

/-- A rational eigenvalue of `∑_{s ∈ S} (1 - s)` is an integer. -/
theorem eig_int (S : Finset G) (v : Fin n → ℂ) (hv : v ≠ 0) (q : ℚ) (h : ∀ i, ∑ s ∈ S, (v i - (cm (ρ s)).mulVec v i) = (q : ℂ) * v i) : ∃ k : ℤ, (k : ℚ) = q := by
  let Φ : MonoidAlgebra ℤ G →ₐ[ℤ] Module.End ℂ (Fin n → ℂ) :=
    (MonoidAlgebra.lift ℤ (Module.End ℂ (Fin n → ℂ)) G ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
      (((algebraMap ℝ ℂ).mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ).toMonoidHom.comp ρ)))
  let τ : MonoidAlgebra ℤ G := ∑ s ∈ S, (1 - MonoidAlgebra.of ℤ G s)
  haveI : Module.Finite ℤ (MonoidAlgebra ℤ G) := inferInstance
  have h1 : IsIntegral ℤ τ := IsIntegral.of_finite ℤ τ
  have h2 : IsIntegral ℤ (Φ τ) := h1.map Φ
  have h3 : Φ τ v = (q : ℂ) • v := by
    funext i
    change _ = (q : ℂ) * v i
    rw [← h i, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sub, map_one, LinearMap.sub_apply]
    change v i - (Φ (MonoidAlgebra.of ℤ G s)) v i = _
    congr 1
    have : Φ (MonoidAlgebra.of ℤ G s) = Matrix.toLinAlgEquiv' (cm (ρ s)) := MonoidAlgebra.lift_of _ _
    rw [this]; rfl
  obtain ⟨P, hP, hP0⟩ := h2
  have h4 : Module.End.HasEigenvector (Φ τ) (q : ℂ) v := ⟨Module.End.mem_eigenspace_iff.2 h3, hv⟩
  have h5 := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap ℤ ℂ)) h4
  rw [Polynomial.aeval_map_algebraMap, show Polynomial.aeval (Φ τ) P = 0 from hP0, LinearMap.zero_apply] at h5
  have h6 : (P.map (algebraMap ℤ ℂ)).eval (q : ℂ) = 0 := (smul_eq_zero.1 h5.symm).resolve_right hv
  have h7 : IsIntegral ℤ (algebraMap ℚ ℂ q) := ⟨P, hP, by rw [← Polynomial.eval_map]; exact h6⟩
  have h8 : IsIntegral ℤ q := isIntegral_algebraMap_iff.1 h7
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 h8
  exact ⟨k, hk⟩

end Refl

end N3LAST
end

section
/-! ## Module 11: Theorem 27.2, existence, and the explicit Morse perturbation `f - |x|^2/2`. -/

namespace N3LAST
open MvPolynomial FCKOSZ Filter Topology

section Refl
variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

theorem quad (S : Finset G) (w : Fin n → ℝ) : w ⬝ᵥ (∑ s ∈ S, (rt ρ s ⬝ᵥ w) • rt ρ s) = ∑ s ∈ S, (rt ρ s ⬝ᵥ w) ^ 2 := by
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_smul, dotProduct_comm w, smul_eq_mul, pow_two]

theorem two_le (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) : 2 ≤ h₀ := by
  obtain ⟨s, a, ha⟩ := hr.nontriv
  have hs : s ∈ refs ρ := mem_refs.2 ⟨a, ha⟩
  have h1 : rt ρ s ⬝ᵥ (∑ s' ∈ refs ρ, (rt ρ s' ⬝ᵥ rt ρ s) • rt ρ s') = rt ρ s ⬝ᵥ ((h₀ : ℝ) • rt ρ s) := by rw [casimir hr hr.pos hh]
  rw [quad, dotProduct_smul, (rt_spec hs).1] at h1
  have h2 : (rt ρ s ⬝ᵥ rt ρ s) ^ 2 ≤ ∑ s' ∈ refs ρ, (rt ρ s' ⬝ᵥ rt ρ s) ^ 2 := Finset.single_le_sum (f := fun s' => (rt ρ s' ⬝ᵥ rt ρ s) ^ 2) (fun _ _ => sq_nonneg _) hs
  rw [(rt_spec hs).1, h1, smul_eq_mul] at h2
  have h3 : (2 : ℝ) ≤ h₀ := by linarith
  exact_mod_cast h3

/-- The linear form of a root, as a polynomial. -/
noncomputable def rtP (a : Fin n → ℝ) : Po n := ∑ i, C (a i : ℂ) * X i

theorem eval_rtP (a : Fin n → ℝ) (x : Fin n → ℂ) : eval x (rtP a) = cdot a x := by
  unfold rtP cdot; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C, eval_X]

theorem rtP_ne {a : Fin n → ℝ} (h : a ⬝ᵥ a = 2) : rtP a ≠ 0 := by
  intro h0
  have h1 := eval_rtP a (fun i => (a i : ℂ))
  rw [h0, map_zero] at h1
  have h2 : cdot a (fun i => (a i : ℂ)) = ((a ⬝ᵥ a : ℝ) : ℂ) := by
    unfold cdot dotProduct; push_cast; rfl
  rw [h2, h] at h1
  norm_num at h1

theorem mir_ne : ∏ s ∈ refs ρ, rtP (rt ρ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s hs => rtP_ne (rt_spec hs).1

theorem mir_eval {x : Fin n → ℂ} : eval x (∏ s ∈ refs ρ, rtP (rt ρ s)) ≠ 0 ↔ ∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0 := by
  rw [map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun s _ => by rw [eval_rtP]

theorem fs_homog (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) {t : ℕ} {p : Po n} (hp : InvPoly ρ p)
    (hs : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j p)) (i : Fin n) : (grad p i).IsHomogeneous t := by
  have h0 : (h₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := two_le hr hh; omega)
  apply euler_homog
  have h1 : (∏ s ∈ refs ρ, rtP (rt ρ s)) * (∑ j, X j * pderiv j (grad p i) - C (t : ℂ) * grad p i) = 0 := by
    apply poly_ext
    intro x
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_left]
    intro h2
    have h3 := mir_eval.1 h2
    have h4 := dunkl hr.orth hp hs x x h3 i
    have h5 : ∑ s ∈ refs ρ, cdot (rt ρ s) x / cdot (rt ρ s) x * (cdot (rt ρ s) (fun k => eval x (grad p k)) * (rt ρ s i : ℂ)) = (h₀ : ℂ) * eval x (grad p i) := by
      rw [← casimir_c hr hr.pos hh (fun k => eval x (grad p k)) i]
      exact Finset.sum_congr rfl fun s hs' => by rw [div_self (h3 s hs'), one_mul]
    rw [h5, ← mul_assoc, div_mul_cancel₀ _ h0] at h4
    rw [map_sub, map_sum, map_mul, eval_C, sub_eq_zero, ← h4]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_X]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left mir_ne)

/-- The isolation argument of Section 20: it uses only that `t` is prime to `h₀`. -/
theorem fs_isolated (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) {t : ℕ} (ht : 1 ≤ t) (hc : t.Coprime h₀) {p : Po n} (hp : InvPoly ρ p)
    (hs : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j p)) (hne : ∃ i, grad p i ≠ 0) : OnlyZero (grad p) := by
  classical
  have h2 := two_le hr hh
  have h0 : (h₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  intro x hx
  by_contra hx0
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨y, hy⟩ : ∃ y, eval y ((∏ s ∈ refs ρ, rtP (rt ρ s)) * grad p i0) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero mir_ne hi0 (MvPolynomial.funext fun y => by rw [h y, map_zero])
  rw [map_mul] at hy
  have hy1 := mir_eval.1 (left_ne_zero_of_mul hy)
  have hy2 := right_ne_zero_of_mul hy
  have hu : ∀ s ∈ refs ρ, cdot (rt ρ s) x = 0 → cdot (rt ρ s) (y - x) ≠ 0 := by
    intro s hs' h3
    have h4 := cdot_add (rt ρ s) x (y - x) 1
    rw [one_smul, add_sub_cancel, h3, zero_add, one_mul] at h4
    rw [← h4]; exact hy1 s hs'
  have hP0 : lineP x (y - x) (grad p i0) ≠ 0 := by
    intro h3
    have h4 := eval_lineP x (y - x) (grad p i0) 1
    rw [h3, Polynomial.eval_zero, one_smul, add_sub_cancel] at h4
    exact hy2 h4.symm
  obtain ⟨a, v, hv, i1, hi1⟩ := vanish_order i0 _ (fun i => lineP x (y - x) (grad p i)) hP0 le_rfl
  let w : Fin n → ℂ := fun k => (v k).eval 0
  have hw : w ≠ 0 := fun h => hi1 (congrFun h i1)
  have ha : 1 ≤ a := by
    by_contra h3
    obtain rfl : a = 0 := by omega
    have h4 := eval_lineP x (y - x) (grad p i1) 0
    rw [hv, pow_zero, one_mul, zero_smul, add_zero, hx] at h4
    exact hi1 h4
  let Rx := (refs ρ).filter fun s => cdot (rt ρ s) x = 0
  have hlead : ∀ i, ∑ s ∈ Rx, cdot (rt ρ s) w * (rt ρ s i : ℂ) = (((a * h₀ : ℕ) : ℚ) / t : ℚ) * w i := by
    intro i
    have h3 := leading hr.orth hp hs x (y - x) hu a v hv i
    have h4 : ∑ s ∈ refs ρ, bet (rt ρ s) x (y - x) 0 * (cdot (rt ρ s) (fun k => (v k).eval 0) * (rt ρ s i : ℂ)) = ∑ s ∈ Rx, cdot (rt ρ s) w * (rt ρ s i : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [bet_zero]
      split_ifs <;> simp [w]
    rw [h4] at h3
    push_cast
    rw [show w i = (v i).eval 0 from rfl]
    field_simp
    field_simp at h3
    linear_combination -h3
  obtain ⟨k, hk⟩ := eig_int (ρ := ρ) Rx w hw _ (fun i => by
    rw [← hlead i]
    refine Finset.sum_congr rfl fun s hs' => ?_
    rw [refl_c (Finset.mem_filter.1 hs').1, sub_sub_cancel])
  have hta : t ≤ a := by
    have h3 : (k : ℚ) * t = ((a * h₀ : ℕ) : ℚ) := by rw [hk, div_mul_cancel₀]; exact Nat.cast_ne_zero.2 (by omega)
    have h4 : (t : ℤ) ∣ ((a * h₀ : ℕ) : ℤ) := ⟨k, by rw [mul_comm (t : ℤ)]; exact_mod_cast h3.symm⟩
    exact Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 h4))
  let lam : ℝ := ((a * h₀ : ℕ) : ℝ) / t
  have hlam : (h₀ : ℝ) ≤ lam := by
    have h3 : (0 : ℝ) < t := by exact_mod_cast ht
    rw [le_div_iff₀ h3]
    have : h₀ * t ≤ a * h₀ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hta
    exact_mod_cast this
  -- omitted reflections kill the real and the imaginary part
  let E : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {u | ∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0 → rt ρ s ⬝ᵥ u = 0}
      add_mem' := fun ha hb s h3 h4 => by rw [dotProduct_add, ha s h3 h4, hb s h3 h4, add_zero]
      zero_mem' := fun s _ _ => dotProduct_zero _
      smul_mem' := fun c a ha s h3 h4 => by rw [dotProduct_smul, ha s h3 h4, smul_zero] }
  have key : ∀ u : Fin n → ℝ, (∀ i, ∑ s ∈ Rx, (rt ρ s ⬝ᵥ u) * rt ρ s i = lam * u i) → u ∈ E := by
    intro u h3 s hs' h4
    have h5 : ∑ s ∈ Rx, (rt ρ s ⬝ᵥ u) ^ 2 = lam * (u ⬝ᵥ u) := by
      rw [← quad, show ∑ s ∈ Rx, (rt ρ s ⬝ᵥ u) • rt ρ s = lam • u from funext fun i => by
        rw [Finset.sum_apply]; exact h3 i, dotProduct_smul, smul_eq_mul]
    have h6 : ∑ s ∈ refs ρ, (rt ρ s ⬝ᵥ u) ^ 2 = h₀ * (u ⬝ᵥ u) := by
      rw [← quad, casimir hr hr.pos hh, dotProduct_smul, smul_eq_mul]
    have h7 := Finset.sum_filter_add_sum_filter_not (refs ρ) (fun s => cdot (rt ρ s) x = 0) (fun s => (rt ρ s ⬝ᵥ u) ^ 2)
    have h8 : 0 ≤ u ⬝ᵥ u := by unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h9 : (rt ρ s ⬝ᵥ u) ^ 2 ≤ ∑ s ∈ (refs ρ).filter (fun s => ¬ cdot (rt ρ s) x = 0), (rt ρ s ⬝ᵥ u) ^ 2 :=
      Finset.single_le_sum (f := fun s => (rt ρ s ⬝ᵥ u) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_filter.2 ⟨hs', h4⟩)
    have h10 : (h₀ : ℝ) * (u ⬝ᵥ u) ≤ lam * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_right hlam h8
    have h11 : (rt ρ s ⬝ᵥ u) ^ 2 ≤ 0 := by
      rw [h6] at h7
      change ∑ s ∈ Rx, (rt ρ s ⬝ᵥ u) ^ 2 + _ = _ at h7
      rw [h5] at h7
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h11 (sq_nonneg _))
  have hre : (fun i => (w i).re) ∈ E := key _ fun i => by
    have h3 := congrArg Complex.re (hlead i)
    rw [Complex.re_sum] at h3
    have h4 : (((((a * h₀ : ℕ) : ℚ) / t : ℚ) : ℂ) * w i).re = lam * (w i).re := by
      have : ((((a * h₀ : ℕ) : ℚ) / t : ℚ) : ℂ) = ((lam : ℝ) : ℂ) := by simp only [lam]; push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [h4] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun s _ => by rw [Complex.re_mul_ofReal, cdot_re]
  have him : (fun i => (w i).im) ∈ E := key _ fun i => by
    have h3 := congrArg Complex.im (hlead i)
    rw [Complex.im_sum] at h3
    have h4 : (((((a * h₀ : ℕ) : ℚ) / t : ℚ) : ℂ) * w i).im = lam * (w i).im := by
      have : ((((a * h₀ : ℕ) : ℚ) / t : ℚ) : ℂ) = ((lam : ℝ) : ℂ) := by simp only [lam]; push_cast; rfl
      rw [this, Complex.im_ofReal_mul]
    rw [h4] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun s _ => by rw [Complex.im_mul_ofReal, cdot_im]
  have hstab : ∀ g, ∀ u ∈ E, (ρ g).mulVec u ∈ E := by
    have hgen : ∀ g ∈ Subgroup.closure {s : G | ∃ a, IsRefl (ρ s) a}, ∀ u ∈ E, (ρ g).mulVec u ∈ E := by
      intro g hg
      have hrefl : ∀ s' ∈ refs ρ, ∀ u ∈ E, (ρ s').mulVec u ∈ E := by
        intro s' hs' u hu'
        by_cases h3 : cdot (rt ρ s') x = 0
        · intro s hs'' h4
          rw [hr.orth.dot']
          have h5 := refl_conj hr.orth (rt_spec hs'') s'⁻¹
          have h6 := refs_conj hr.orth hs'' s'⁻¹
          obtain ⟨k1, hk1⟩ := refl_prop (rt_spec h6) h5
          rw [hk1, smul_dotProduct, hu' _ h6 fun h7 => h4 ?_, smul_zero]
          have h8 : cdot ((ρ s'⁻¹).mulVec (rt ρ s)) x = 0 := by
            rw [hk1]
            have : cdot (k1 • rt ρ (s'⁻¹ * s * s'⁻¹⁻¹)) x = k1 * cdot (rt ρ (s'⁻¹ * s * s'⁻¹⁻¹)) x := by
              unfold cdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
            rw [this, h7, mul_zero]
          have h9 : cdot (rt ρ s') x = 0 := h3
          have r1 : rt ρ s' ⬝ᵥ (fun i => (x i).re) = 0 := by rw [← cdot_re, h9]; rfl
          have r2 : rt ρ s' ⬝ᵥ (fun i => (x i).im) = 0 := by rw [← cdot_im, h9]; rfl
          apply Complex.ext
          · rw [cdot_re, ← show (ρ s').mulVec (fun i => (x i).re) = fun i => (x i).re by rw [refl_apply (rt_spec hs'), r1, zero_smul, sub_zero], hr.orth.dot', ← cdot_re, h8]
          · rw [cdot_im, ← show (ρ s').mulVec (fun i => (x i).im) = fun i => (x i).im by rw [refl_apply (rt_spec hs'), r2, zero_smul, sub_zero], hr.orth.dot', ← cdot_im, h8]
        · rw [refl_apply (rt_spec hs'), hu' s' hs' h3, zero_smul, sub_zero]; exact hu'
      induction hg using Subgroup.closure_induction'' with
      | mem s hs' => exact hrefl s (mem_refs.2 hs')
      | inv_mem s hs' =>
        obtain ⟨b, hb⟩ := hs'
        refine hrefl s⁻¹ (mem_refs.2 ⟨b, hb.1, ?_⟩)
        rw [hr.orth.inv_eq, hb.2, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_vecMulVec]
      | one => intro u hu'; rw [map_one, Matrix.one_mulVec]; exact hu'
      | mul g1 g2 _ _ h3 h4 => intro u hu'; rw [map_mul, ← Matrix.mulVec_mulVec]; exact h3 _ (h4 _ hu')
    intro g
    exact hgen g (by rw [hr.gen]; trivial)
  have hE : E = ⊤ := by
    refine (hr.irred E hstab).resolve_left fun h3 => hw ?_
    rw [h3, Submodule.mem_bot] at hre him
    funext i
    exact Complex.ext (congrFun hre i) (congrFun him i)
  have hall : ∀ s ∈ refs ρ, cdot (rt ρ s) x = 0 := by
    intro s hs'
    by_contra h3
    have h4 : rt ρ s ∈ E := by rw [hE]; trivial
    have h5 := h4 s hs' h3
    rw [(rt_spec hs').1] at h5
    norm_num at h5
  apply hx0
  funext i
  have h3 := casimir_c hr hr.pos hh x i
  rw [Finset.sum_eq_zero fun s hs' => by rw [hall s hs', zero_mul]] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h0

/-- **Theorem 27.2, existence clause**, relative to the cited theorem. -/
theorem sharp_exists (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) (hFS : FeiginSilantyev ρ h₀) {t : ℕ} (hc : t.Coprime h₀)
    (hb : IsBasicDegree ρ (1 + t % h₀)) : ∃ f : Po n, InvPoly ρ f ∧ f.IsHomogeneous (t + 1) ∧ OnlyZero (grad f) ∧ ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j f) := by
  have h2 := two_le hr hh
  have h0 : (h₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; rw [Nat.coprime_zero_left] at hc; omega
    · exact h
  obtain ⟨p, hp, hpc, hs⟩ := hFS _ (t / h₀) hb
  have h3 : (((1 + t % h₀ : ℕ) : ℂ) - 1) / h₀ + (t / h₀ : ℕ) = (t : ℂ) / h₀ := by
    have h4 : ((t % h₀ : ℕ) : ℂ) + h₀ * (t / h₀ : ℕ) = t := by exact_mod_cast Nat.mod_add_div t h₀
    rw [← h4]; push_cast; field_simp; ring
  rw [h3] at hs
  have hhom := fs_homog hr hh hp hs
  have hgr : ∀ i, pderiv i (homogeneousComponent (t + 1) p) = pderiv i p := by
    intro i
    rw [← comp_pderiv]
    exact (homogeneousComponent_of_mem (hhom i)).trans (if_pos rfl)
  have hgr' : grad (homogeneousComponent (t + 1) p) = grad p := funext hgr
  refine ⟨homogeneousComponent (t + 1) p, fun g => ?_, homogeneousComponent_isHomogeneous _ _, ?_, fun j => by rw [hgr]; exact hs j⟩
  · rw [pact_eq, ← comp_lsub, ← pact_eq, hp g]
  · rw [hgr']
    refine fs_isolated hr hh ht hc hp hs ?_
    by_contra h4
    push Not at h4
    have h5 : p.IsHomogeneous 0 := euler_homog (by
      rw [Finset.sum_eq_zero fun j _ => by rw [show pderiv j p = 0 from h4 j, mul_zero]]; simp)
    have h6 := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h5.totalDegree_le)
    exact hpc _ h6

end Refl

end N3LAST
end

section
/-! ## Module 12: the explicit Morse perturbation of the print's proof of Theorem 27.2: `f - |x|²/2` has only nondegenerate critical points. -/

namespace N3LAST
open MvPolynomial FCKOSZ Filter Topology

/-- The invariant quadratic polynomial `-(x·x)/2`. -/
noncomputable def negHalfSq (n : ℕ) : Po n := C (-(1 / 2) : ℂ) * ∑ i, X i ^ 2

theorem pderiv_negHalfSq {n : ℕ} (i : Fin n) : pderiv i (negHalfSq n) = -X i := by
  classical
  unfold negHalfSq
  rw [pderiv_C_mul, map_sum, Finset.sum_eq_single i]
  · have h1 : ((2 : ℕ) : Po n) = C 2 := (map_natCast C 2).symm
    rw [pderiv_pow, pderiv_X_self, mul_one, show 2 - 1 = 1 from rfl, pow_one, h1, ← mul_assoc, ← C_mul, show (-(1 / 2) * 2 : ℂ) = -1 by norm_num, C_neg, C_1, neg_one_mul]
  · intro j _ hj; rw [pderiv_pow, pderiv_X_of_ne hj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem negHalfSq_deg (n : ℕ) : (negHalfSq n).totalDegree ≤ 2 := by
  unfold negHalfSq
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun i _ => (totalDegree_X_pow i 2).le

section Refl
variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

theorem negHalfSq_inv (h : Orth ρ) : InvPoly ρ (negHalfSq n) := by
  intro g
  apply poly_ext
  intro x
  rw [pact_eq, eval_lsub]
  unfold negHalfSq
  simp only [map_mul, eval_C, map_sum, map_pow, eval_X]
  congr 1
  have h1 := h.mul_transpose g
  have h2 : (cm (ρ g⁻¹)).transpose * cm (ρ g⁻¹) = 1 := mul_eq_one_comm.1 (h.mul_transpose g⁻¹)
  have h3 : (cm (ρ g⁻¹)).mulVec x ⬝ᵥ (cm (ρ g⁻¹)).mulVec x = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h2, Matrix.vecMul_one]
  unfold dotProduct at h3
  simp only [pow_two]
  exact h3

/-- The differential of the gradient at a point `x` with `∇ p (x) = x`: `B u = c (T_x B u + (h₀ - T_x) u)` in generic directions `u`. -/
theorem diff_eq (hr : ReflRep ρ) {p : Po n} (hp : InvPoly ρ p) {c : ℂ} (hs : ∀ j, Singular ρ c (pderiv j p)) (x u : Fin n → ℂ)
    (hx : ∀ i, eval x (grad p i) = x i) (hu : ∀ s ∈ refs ρ, cdot (rt ρ s) u ≠ 0) (i : Fin n) :
    (hess p x).mulVec u i = c * ∑ s ∈ refs ρ, (by classical exact if cdot (rt ρ s) x = 0 then cdot (rt ρ s) ((hess p x).mulVec u) else cdot (rt ρ s) u) * (rt ρ s i : ℂ) := by
  classical
  let D : G → Polynomial ℂ := fun s => ∑ k, Polynomial.C (rt ρ s k : ℂ) * lineP x u (grad p k)
  have hD : ∀ s z, (D s).eval z = cdot (rt ρ s) (fun k => eval (x + z • u) (grad p k)) := by
    intro s z
    simp only [D, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lineP]
  have hD0 : ∀ s, (D s).eval 0 = cdot (rt ρ s) x := fun s => by
    rw [hD]; congr 1; funext k; rw [zero_smul, add_zero, hx]
  have hB : ∀ z k, (Polynomial.derivative (lineP x u (grad p k))).eval z = ∑ j, u j * eval (x + z • u) (pderiv j (grad p k)) := by
    intro z k
    rw [der_lineP, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lineP]
  have hB0 : ∀ k, (Polynomial.derivative (lineP x u (grad p k))).eval 0 = (hess p x).mulVec u k := by
    intro k
    rw [hB, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hD' : ∀ s, (Polynomial.derivative (D s)).eval 0 = cdot (rt ρ s) ((hess p x).mulVec u) := by
    intro s
    simp only [D, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hB0]
  have hQ : ∀ s, ∃ Q : Polynomial ℂ, cdot (rt ρ s) x = 0 → D s = Polynomial.X * Q := by
    intro s
    by_cases h : cdot (rt ρ s) x = 0
    · obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.2 (show (D s).coeff 0 = 0 by rw [Polynomial.coeff_zero_eq_eval_zero, hD0, h])
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Q hQ using hQ
  let gam : G → ℂ → ℂ := fun s z => if cdot (rt ρ s) x = 0 then (Q s).eval z else cdot (rt ρ s) u / (cdot (rt ρ s) x + z * cdot (rt ρ s) u) * (D s).eval z
  have hgc : ∀ s, ContinuousAt (gam s) 0 := by
    intro s
    simp only [gam]
    split_ifs with h
    · exact (Q s).continuous.continuousAt
    · refine ContinuousAt.mul (ContinuousAt.div continuousAt_const (by fun_prop) (by rwa [zero_mul, add_zero])) (D s).continuous.continuousAt
  have hg0 : ∀ s, gam s 0 = if cdot (rt ρ s) x = 0 then cdot (rt ρ s) ((hess p x).mulVec u) else cdot (rt ρ s) u := by
    intro s
    simp only [gam]
    split_ifs with h
    · rw [← hD', hQ s h, Polynomial.derivative_mul]; simp
    · rw [zero_mul, add_zero, hD0, div_mul_cancel₀ _ h]
  have hlim : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (Polynomial.derivative (lineP x u (grad p i))).eval z = c * ∑ s ∈ refs ρ, gam s z * (rt ρ s i : ℂ) := by
    filter_upwards [off_mirrors (ρ := ρ) x u fun s hs' _ => hu s hs', self_mem_nhdsWithin] with z hz hz0
    have hz0 : z ≠ 0 := hz0
    rw [hB, dunkl hr.orth hp hs (x + z • u) u hz i]
    congr 1
    refine Finset.sum_congr rfl fun s hs' => ?_
    rw [← mul_assoc]
    congr 1
    simp only [gam]
    split_ifs with h
    · rw [← hD, hQ s h, Polynomial.eval_mul, Polynomial.eval_X, cdot_add, h, zero_add]
      have := hu s hs'
      field_simp
    · rw [cdot_add, hD]
  have hR : ContinuousAt (fun z => c * ∑ s ∈ refs ρ, gam s z * (rt ρ s i : ℂ)) 0 :=
    continuousAt_const.mul (tendsto_finsetSum _ fun s _ => (hgc s).mul continuousAt_const)
  have h6 := tendsto_nhds_unique_of_eventuallyEq ((Polynomial.continuous _).continuousAt.mono_left nhdsWithin_le_nhds) (hR.mono_left nhdsWithin_le_nhds) hlim
  rw [← hB0]
  refine h6.trans ?_
  change c * ∑ s ∈ refs ρ, gam s 0 * (rt ρ s i : ℂ) = _
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [hg0]

/-- **The Morse perturbation in the proof of Theorem 27.2.** -/
theorem fs_nondeg (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) {t : ℕ} (ht : t ≠ 1) {p : Po n} (hp : InvPoly ρ p)
    (hs : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j p)) : Nondeg (p + negHalfSq n) := by
  classical
  have h0 : (h₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := two_le hr hh; omega)
  intro x hx hdet
  have hx' : ∀ i, eval x (grad p i) = x i := by
    intro i
    have h1 := hx i
    rw [show grad (p + negHalfSq n) i = grad p i + -X i by unfold grad; rw [map_add, pderiv_negHalfSq], map_add, map_neg, eval_X] at h1
    linear_combination h1
  have hH : hess (p + negHalfSq n) x = hess p x - 1 := by
    funext i j
    change eval x (pderiv j (pderiv i (p + negHalfSq n))) = eval x (pderiv j (pderiv i p)) - (1 : Matrix (Fin n) (Fin n) ℂ) i j
    rw [map_add, pderiv_negHalfSq, map_add, map_neg, map_add, map_neg, Matrix.one_apply, pderiv_X, sub_eq_add_neg]
    congr 2
    rcases eq_or_ne i j with h | h
    · subst h; simp
    · rw [if_neg h, Pi.single_eq_of_ne h, map_zero]
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [hH, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
  -- the identity of `diff_eq` in every direction
  let Λ : (Fin n → ℂ) → Fin n → ℂ := fun u i => (hess p x).mulVec u i - (t : ℂ) / h₀ * ∑ s ∈ refs ρ, (if cdot (rt ρ s) x = 0 then cdot (rt ρ s) ((hess p x).mulVec u) else cdot (rt ρ s) u) * (rt ρ s i : ℂ)
  have hΛ : ∀ u v z i, Λ (u + z • v) i = Λ u i + z * Λ v i := by
    intro u v z i
    simp only [Λ]
    have h1 : ∀ s, (if cdot (rt ρ s) x = 0 then cdot (rt ρ s) ((hess p x).mulVec (u + z • v)) else cdot (rt ρ s) (u + z • v)) * (rt ρ s i : ℂ) =
        (if cdot (rt ρ s) x = 0 then cdot (rt ρ s) ((hess p x).mulVec u) else cdot (rt ρ s) u) * (rt ρ s i : ℂ) +
        z * ((if cdot (rt ρ s) x = 0 then cdot (rt ρ s) ((hess p x).mulVec v) else cdot (rt ρ s) v) * (rt ρ s i : ℂ)) := by
      intro s
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      split_ifs <;> rw [cdot_add] <;> ring
    rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hgen : ∀ u, (∀ s ∈ refs ρ, cdot (rt ρ s) u ≠ 0) → ∀ i, Λ u i = 0 := fun u hu i => by
    simp only [Λ]
    rw [sub_eq_zero]
    exact diff_eq hr hp hs x u hx' hu i
  obtain ⟨u0, hu0⟩ : ∃ u0 : Fin n → ℂ, ∀ s ∈ refs ρ, cdot (rt ρ s) u0 ≠ 0 := by
    by_contra h
    push Not at h
    refine mir_ne (ρ := ρ) (MvPolynomial.funext fun y => ?_)
    rw [map_zero]
    by_contra h2
    obtain ⟨s, hs', h3⟩ := h y
    exact mir_eval.1 h2 s hs' h3
  obtain ⟨z, hz⟩ := (off_mirrors (ρ := ρ) w u0 fun s hs' _ => hu0 s hs').exists
  have hΛw : ∀ i, Λ w i = 0 := by
    intro i
    have h1 := hΛ w u0 z i
    rw [hgen _ hz i, hgen _ hu0 i, mul_zero, add_zero] at h1
    exact h1.symm
  apply hw0
  funext i
  have h1 := hΛw i
  simp only [Λ] at h1
  rw [hw] at h1
  have h2 : ∑ s ∈ refs ρ, (if cdot (rt ρ s) x = 0 then cdot (rt ρ s) w else cdot (rt ρ s) w) * (rt ρ s i : ℂ) = (h₀ : ℂ) * w i := by
    rw [← casimir_c hr hr.pos hh w i]
    exact Finset.sum_congr rfl fun s _ => by rw [ite_self]
  rw [h2, ← mul_assoc, div_mul_cancel₀ _ h0] at h1
  have h3 : ((1 : ℂ) - t) * w i = 0 := by linear_combination h1
  refine (mul_eq_zero.1 h3).resolve_left fun h4 => ht ?_
  rw [sub_eq_zero] at h4
  exact_mod_cast h4.symm

/-- The critical points of `f - |x|²/2` in each complexified flat are `t^dim`. -/
theorem fs_count (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) {t : ℕ} (ht : 2 ≤ t) {f : Po n} (hf : InvPoly ρ f)
    (hs : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j f)) (hd : f.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad f)) (H : Subgroup G) :
    (critIn (f + negHalfSq n) (fixSp ρ H)).Finite ∧ Nat.card (critIn (f + negHalfSq n) (fixSp ρ H)) = t ^ Module.finrank ℝ (fixSp ρ H) :=
  morse_count hr.orth (by omega) hf hd h0 (negHalfSq_inv hr.orth) ((negHalfSq_deg n).trans_lt (by omega)) (fs_nondeg hr hh (by omega) hf hs) H

end Refl

end N3LAST
end

section
/-! ## Module 13: the Fischer form, and the reduction of polynomial top forms on the level `F = 1` (the algebraic part of the period isomorphism). -/

namespace N3LAST
open MvPolynomial FCKOSZ

section Fischer
variable {d : ℕ}

/-- `s!` for an exponent `s`. -/
noncomputable def fac (s : Fin d →₀ ℕ) : ℂ := ∏ i, ((s i).factorial : ℂ)

theorem fac_ne (s : Fin d →₀ ℕ) : fac s ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

theorem fac_succ (s : Fin d →₀ ℕ) (i : Fin d) : fac (s + Finsupp.single i 1 : Fin d →₀ ℕ) = fac s * ((s i : ℂ) + 1) := by
  classical
  unfold fac
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun j => ((s j).factorial : ℂ)) (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, (((s + Finsupp.single i 1 : Fin d →₀ ℕ) j).factorial : ℂ) = ∏ j ∈ Finset.univ.erase i, ((s j).factorial : ℂ) :=
    Finset.prod_congr rfl fun j hj => by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [h1, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast; ring

/-- The Fischer form, extended complex bilinearly: `⟨x^s, x^r⟩ = s!` if `s = r`, else `0`. -/
noncomputable def fis (p q : Po d) : ℂ := ∑ s ∈ p.support, p.coeff s * q.coeff s * fac s

theorem fis_eq {p : Po d} {E : Finset (Fin d →₀ ℕ)} (h : p.support ⊆ E) (q : Po d) : fis p q = ∑ s ∈ E, p.coeff s * q.coeff s * fac s :=
  Finset.sum_subset h fun s _ hs => by rw [notMem_support_iff.1 hs, zero_mul, zero_mul]

theorem fis_comm (p q : Po d) : fis p q = fis q p := by
  classical
  rw [fis_eq (E := p.support ∪ q.support) Finset.subset_union_left, fis_eq (E := p.support ∪ q.support) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem co_add (p q : Po d) (s : Fin d →₀ ℕ) : (p + q).coeff s = p.coeff s + q.coeff s := rfl

theorem homog_deg {p : Po d} {k : ℕ} (hp : p.IsHomogeneous k) {s : Fin d →₀ ℕ} (hs : s ∈ p.support) : s.degree = k := by
  by_contra h
  exact mem_support_iff.1 hs (hp.coeff_eq_zero h)

theorem fis_add_right (p q r : Po d) : fis p (q + r) = fis p q + fis p r := by
  unfold fis
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [co_add]; ring

theorem fis_add_left (p q r : Po d) : fis (p + q) r = fis p r + fis q r := by
  rw [fis_comm, fis_add_right, fis_comm r p, fis_comm r q]

theorem fis_C_right (p q : Po d) (c : ℂ) : fis p (C c * q) = c * fis p q := by
  unfold fis
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [coeff_C_mul]; ring

theorem fis_C_left (p q : Po d) (c : ℂ) : fis (C c * p) q = c * fis p q := by rw [fis_comm, fis_C_right, fis_comm]

/-- The Fischer form as a linear map in the second variable. -/
noncomputable def fisL (p : Po d) : Po d →ₗ[ℂ] ℂ where
  toFun q := fis p q
  map_add' q r := fis_add_right p q r
  map_smul' c q := by rw [smul_eq_C_mul, fis_C_right]; rfl

theorem fis_sum_right {ι : Type} (S : Finset ι) (p : Po d) (q : ι → Po d) : fis p (∑ i ∈ S, q i) = ∑ i ∈ S, fis p (q i) := map_sum (fisL p) q S

theorem fis_sum_left {ι : Type} (S : Finset ι) (p : Po d) (q : ι → Po d) : fis (∑ i ∈ S, q i) p = ∑ i ∈ S, fis (q i) p := by
  rw [fis_comm, fis_sum_right]; exact Finset.sum_congr rfl fun i _ => fis_comm _ _

theorem fis_monomial (s : Fin d →₀ ℕ) (a : ℂ) (q : Po d) : fis (monomial s a) q = a * q.coeff s * fac s := by
  classical
  rw [fis_eq (E := {s}) support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem fis_nondeg (p : Po d) (h : ∀ q, fis p q = 0) : p = 0 := by
  ext s
  have h1 := h (monomial s 1)
  rw [fis_comm, fis_monomial, one_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_right (fac_ne s)

/-- Multiplication by `X_i` is adjoint to `∂_i`. -/
theorem fis_adj (p q : Po d) (i : Fin d) : fis (p * X i) q = fis p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [show monomial s a * X i = monomial (s + Finsupp.single i 1) a by rw [X, monomial_mul, mul_one], fis_monomial, fis_monomial, coeff_pderiv, fac_succ]
    ring
  | add p r hp hr => rw [add_mul, fis_add_left, fis_add_left, hp, hr]

theorem fis_C (a : ℂ) (q : Po d) : fis (C a) q = a * eval 0 q := by
  rw [show (C a : Po d) = monomial 0 a from rfl, fis_monomial]
  have h1 : fac (0 : Fin d →₀ ℕ) = 1 := by unfold fac; simp
  rw [h1, mul_one, eval_zero]; rfl

/-- The substitution by the transposed matrix is adjoint to the substitution. -/
theorem fis_lsub (M : Matrix (Fin d) (Fin d) ℂ) (p : Po d) : ∀ q, fis (lsub M p) q = fis p (lsub M.transpose q) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro q
    rw [show lsub M (C a) = C a from (lsub M).commutes a, fis_C, fis_C, eval_lsub, Matrix.mulVec_zero]
  | add p r hp hr => intro q; rw [map_add, fis_add_left, fis_add_left, hp, hr]
  | mul_X p k hp =>
    intro q
    rw [map_mul, lsub_X, Finset.mul_sum, fis_sum_left, fis_adj, pderiv_lsub, fis_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, fis_C_left, fis_adj, hp, fis_C_right]; rfl

end Fischer

/-! ### Weight operators -/

section Weight
variable {d : ℕ}

/-- The linear operator that multiplies the monomials of degree `k` by `f k`. -/
noncomputable def wgt (f : ℕ → ℂ) : Po d →ₗ[ℂ] Po d := (basisMonomials (Fin d) ℂ).constr ℂ fun s => monomial s (f s.degree)

theorem wgt_monomial (f : ℕ → ℂ) (s : Fin d →₀ ℕ) (a : ℂ) : wgt f (monomial s a) = monomial s (f s.degree * a) := by
  have h1 : (monomial s a : Po d) = a • basisMonomials (Fin d) ℂ s := by rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  unfold wgt
  rw [h1, map_smul, Module.Basis.constr_basis, smul_monomial, smul_eq_mul, mul_comm]

theorem wgt_homog (f : ℕ → ℂ) {k : ℕ} {p : Po d} (hp : p.IsHomogeneous k) : wgt f p = C (f k) * p := by
  conv_lhs => rw [← support_sum_monomial_coeff p]
  conv_rhs => rw [← support_sum_monomial_coeff p]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [wgt_monomial, C_mul_monomial]
  rw [homog_deg hp hs]

theorem wgt_comp (f g : ℕ → ℂ) (p : Po d) : wgt f (wgt g p) = wgt (fun k => f k * g k) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a => rw [wgt_monomial, wgt_monomial, wgt_monomial, mul_assoc]
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]

theorem wgt_one (f : ℕ → ℂ) (h : ∀ k, f k = 1) (p : Po d) : wgt f p = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a => rw [wgt_monomial, h, one_mul]
  | add p r hp hr => rw [map_add, hp, hr]

theorem wgt_add (f g : ℕ → ℂ) (p : Po d) : wgt f p + wgt g p = wgt (fun k => f k + g k) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a => rw [wgt_monomial, wgt_monomial, wgt_monomial, ← map_add, add_mul]
  | add p r hp hr => rw [map_add, map_add, map_add, ← hp, ← hr]; abel

theorem wgt_C (f : ℕ → ℂ) (c : ℂ) (p : Po d) : C c * wgt f p = wgt (fun k => c * f k) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a => rw [wgt_monomial, wgt_monomial, C_mul_monomial, mul_assoc]
  | add p r hp hr => rw [map_add, map_add, mul_add, hp, hr]

theorem wgt_pderiv (f : ℕ → ℂ) (i : Fin d) (p : Po d) : pderiv i (wgt f p) = wgt (fun k => f (k + 1)) (pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [wgt_monomial, pderiv_monomial, pderiv_monomial, wgt_monomial]
    rcases Nat.eq_zero_or_pos (s i) with h | h
    · rw [h]; simp
    · have h1 : (s - Finsupp.single i 1).degree + 1 = s.degree := by
        have h2 : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
          ext j
          rcases eq_or_ne j i with h3 | h3
          · subst h3; simp; omega
          · simp [Finsupp.single_eq_of_ne h3]
        conv_rhs => rw [← h2]
        rw [map_add, Finsupp.degree_single]
      rw [h1, mul_assoc]
  | add p r hp hr => rw [map_add, map_add, map_add, map_add, hp, hr]

/-- The Euler operator is the weight operator of the degree. -/
theorem euler_wgt (p : Po d) : ∑ j, X j * pderiv j p = wgt (fun k => (k : ℂ)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    have h1 : (monomial s a : Po d).IsHomogeneous s.degree := isHomogeneous_monomial a rfl
    rw [h1.sum_X_mul_pderiv, wgt_homog _ h1, nsmul_eq_mul, map_natCast]
  | add p r hp hr =>
    rw [map_add, ← hp, ← hr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, mul_add]

theorem wgt_support (f : ℕ → ℂ) (p : Po d) : (wgt f p).support ⊆ p.support := by
  intro s hs
  by_contra h
  apply mem_support_iff.1 hs
  have h1 : ∀ p : Po d, (wgt f p).coeff s = f s.degree * p.coeff s := by
    classical
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial r a =>
      rw [wgt_monomial, coeff_monomial, coeff_monomial]
      split_ifs with h2
      · subst h2; rfl
      · rw [mul_zero]
    | add p r hp hr => rw [map_add, co_add, co_add, hp, hr, mul_add]
  rw [h1, notMem_support_iff.1 h, mul_zero]

end Weight

/-! ### Reduction of top forms -/

section Reduction
variable {d : ℕ}

/-- The divergence of a polynomial vector field. -/
noncomputable def dvg (U : Fin d → Po d) : Po d := ∑ i, pderiv i (U i)

/-- `U F`, the derivative of `F` along `U`. -/
noncomputable def along (F : Po d) (U : Fin d → Po d) : Po d := ∑ i, U i * pderiv i F

/-- The relation of the print: `(U F) ω` may be replaced by `D (div U) ω / (a + d - 1)`, `a` the degree of the coefficients of `U`. -/
noncomputable def rel (F : Po d) (t : ℕ) (U : Fin d → Po d) : Po d := along F U - wgt (fun k => ((t : ℂ) + 1) / (k + d)) (dvg U)

theorem along_add (F : Po d) (U V : Fin d → Po d) : along F (U + V) = along F U + along F V := by
  unfold along; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => add_mul _ _ _

theorem along_smul (F : Po d) (c : ℂ) (U : Fin d → Po d) : along F (fun i => C c * U i) = C c * along F U := by
  unfold along; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

theorem dvg_add (U V : Fin d → Po d) : dvg (U + V) = dvg U + dvg V := by
  unfold dvg; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => map_add _ _ _

theorem dvg_smul (c : ℂ) (U : Fin d → Po d) : dvg (fun i => C c * U i) = C c * dvg U := by
  unfold dvg; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => pderiv_C_mul

theorem rel_add (F : Po d) (t : ℕ) (U V : Fin d → Po d) : rel F t (U + V) = rel F t U + rel F t V := by
  unfold rel; rw [along_add, dvg_add, map_add]; ring

theorem hc_zero {p : Po d} {N k : ℕ} (hp : ∀ s ∈ p.support, s.degree < N) (hk : N ≤ k) : homogeneousComponent k p = 0 := by
  ext s
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · by_contra h1; have := hp s (mem_support_iff.2 h1); omega
  · rfl

theorem supp_pderiv {p : Po d} {N : ℕ} (hp : ∀ s ∈ p.support, s.degree < N + 1) (i : Fin d) : ∀ s ∈ (pderiv i p).support, s.degree < N := by
  intro s hs
  have h1 := mem_support_iff.1 hs
  rw [coeff_pderiv] at h1
  have h2 := hp _ (mem_support_iff.2 (left_ne_zero_of_mul h1))
  rw [map_add, Finsupp.degree_single] at h2; omega

theorem supp_sum {ι : Type} {S : Finset ι} {f : ι → Po d} {N : ℕ} (h : ∀ i ∈ S, ∀ s ∈ (f i).support, s.degree < N) : ∀ s ∈ (∑ i ∈ S, f i).support, s.degree < N := by
  classical
  intro s hs
  obtain ⟨i, hi, h1⟩ := Finset.mem_biUnion.1 (support_sum hs)
  exact h i hi s h1

theorem supp_homog {p : Po d} {N : ℕ} (hp : p.IsHomogeneous N) : ∀ s ∈ p.support, s.degree < N + 1 := by
  intro s hs
  have := homog_deg hp hs
  omega

theorem supp_add {p q : Po d} {N : ℕ} (hp : ∀ s ∈ p.support, s.degree < N) (hq : ∀ s ∈ q.support, s.degree < N) : ∀ s ∈ (p + q).support, s.degree < N := by
  classical
  intro s hs
  rcases Finset.mem_union.1 (support_add hs) with h | h
  · exact hp s h
  · exact hq s h

theorem supp_C {p : Po d} {N : ℕ} (hp : ∀ s ∈ p.support, s.degree < N) (c : ℂ) : ∀ s ∈ (C c * p).support, s.degree < N := by
  intro s hs
  refine hp s (mem_support_iff.2 fun h => mem_support_iff.1 hs ?_)
  rw [coeff_C_mul, h, mul_zero]

/-- A top form that is a relation, all of whose homogeneous parts vanish as soon as they lie in the Jacobian ideal, is zero. -/
theorem rel_indep {F : Po d} {t : ℕ} (ht : 1 ≤ t) (hF : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) : ∀ (N : ℕ) (U : Fin d → Po d),
    (∀ i, ∀ s ∈ (U i).support, s.degree < N) → (∀ k, homogeneousComponent k (rel F t U) ∈ jac F → homogeneousComponent k (rel F t U) = 0) → rel F t U = 0 := by
  classical
  have hreg : IsReg (grad F) := hsop_reg ht _ (fun i => grad_homog hF i) h0
  intro N
  induction N with
  | zero =>
    intro U hU _
    have h1 : U = 0 := funext fun i => by
      change U i = 0
      rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      exact fun s hs => Nat.not_lt_zero _ (hU i s hs)
    subst h1
    unfold rel along dvg
    simp
  | succ N ih =>
    intro U hU hR
    let T : Fin d → Po d := fun i => homogeneousComponent N (U i)
    let V : Fin d → Po d := fun i => U i - T i
    have hUV : U = T + V := funext fun i => (add_sub_cancel (T i) (U i)).symm
    have hV : ∀ i, ∀ s ∈ (V i).support, s.degree < N := by
      intro i s hs
      have h1 := mem_support_iff.1 hs
      simp only [V, T] at h1
      rw [coeff_sub, coeff_homogeneousComponent] at h1
      split_ifs at h1 with h2
      · rw [sub_self] at h1; exact absurd rfl h1
      · rw [sub_zero] at h1
        have := hU i s (mem_support_iff.2 h1); omega
    have hTh : ∀ i, (T i).IsHomogeneous N := fun i => homogeneousComponent_isHomogeneous N (U i)
    -- the top part
    have htop : homogeneousComponent (N + t) (rel F t U) = along F T := by
      unfold rel along
      rw [map_sub, map_sum, hc_zero (N := N) (fun s hs => ?_) (by omega), sub_zero]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm]; exact (comp_mul (pderiv i F) (U i) (grad_homog hF i) N).trans (mul_comm _ _)
      · refine supp_sum (S := Finset.univ) (f := fun i => pderiv i (U i)) (fun i _ => supp_pderiv (hU i) i) s (wgt_support _ _ hs)
    have hT0 : along F T = 0 := by
      rw [← htop]
      apply hR
      rw [htop]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨A, hA1, hA2, hA3⟩ := syz (grad F) hreg T hT0
    rcases Nat.lt_or_ge N t with hN | hN
    · have hT : T = 0 := by
        funext i
        have h1 : T i = homogeneousComponent N (T i) := ((homogeneousComponent_of_mem (hTh i)).trans (if_pos rfl)).symm
        rw [h1, hA3, map_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [mul_comm]; exact comp_mul_low _ _ (grad_homog hF j) N hN
      rw [hT, zero_add] at hUV
      rw [hUV] at hR ⊢
      exact ih V hV hR
    · obtain ⟨a, rfl⟩ : ∃ a, N = a + t := ⟨N - t, by omega⟩
      let B : Fin d → Fin d → Po d := fun i j => homogeneousComponent a (A i j)
      have hB1 : ∀ i j, B i j = -B j i := fun i j => by simp only [B]; rw [hA1 i j, map_neg]
      have hB3 : ∀ i, T i = ∑ j, B i j * grad F j := by
        intro i
        have h1 : T i = homogeneousComponent (a + t) (T i) := ((homogeneousComponent_of_mem (hTh i)).trans (if_pos rfl)).symm
        rw [h1, hA3, map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, comp_mul _ _ (grad_homog hF j), mul_comm]
      let W : Fin d → Po d := fun j => ∑ i, pderiv i (B i j)
      have hdvg : dvg T = along F W := by
        unfold dvg along
        have h1 : ∀ i, pderiv i (T i) = ∑ j, (pderiv i (B i j) * pderiv j F + B i j * pderiv i (pderiv j F)) := by
          intro i
          rw [hB3, map_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [pderiv_mul]; rfl
        rw [Finset.sum_congr rfl fun i _ => h1 i]
        simp_rw [Finset.sum_add_distrib]
        have h2 : ∑ i, ∑ j, B i j * pderiv i (pderiv j F) = 0 := by
          have h3 : ∑ i, ∑ j, B i j * pderiv i (pderiv j F) = -∑ i, ∑ j, B i j * pderiv i (pderiv j F) := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ => by rw [hB1 j i, pderiv_comm]; ring
          exact self_eq_neg.1 h3
        rw [h2, add_zero, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
      have hW0 : dvg W = 0 := by
        unfold dvg
        simp only [W, map_sum]
        have h3 : ∑ j, ∑ i, pderiv j (pderiv i (B i j)) = -∑ j, ∑ i, pderiv j (pderiv i (B i j)) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [hB1 i j, map_neg, map_neg, pderiv_comm]
        exact self_eq_neg.1 h3
      have hWs : ∀ j, ∀ s ∈ (W j).support, s.degree < a + t := by
        intro j
        refine supp_sum fun i _ s hs => ?_
        have := supp_pderiv (supp_homog (homogeneousComponent_isHomogeneous a (A i j))) i s hs
        omega
      have hTd : (dvg T).IsHomogeneous (a + t - 1) := by
        refine IsHomogeneous.sum _ _ _ fun i _ => (hTh i).pderiv
      let c : ℂ := -(((t : ℂ) + 1) / (((a + t - 1 : ℕ) : ℂ) + d))
      have hrT : rel F t T = rel F t (fun i => C c * W i) := by
        unfold rel
        rw [hT0, wgt_homog _ hTd, hdvg, along_smul, dvg_smul, hW0, mul_zero, map_zero, sub_zero, zero_sub, ← neg_mul, ← C_neg]
      have hU2 : rel F t U = rel F t ((fun i => C c * W i) + V) := by rw [hUV, rel_add, hrT, ← rel_add]
      rw [hU2] at hR ⊢
      exact ih _ (fun i => supp_add (supp_C (hWs i) c) (hV i)) hR

/-- Reduction degree by degree: each polynomial is a member of the complement plus a relation. -/
theorem rel_span {F : Po d} {t : ℕ} (hF : F.IsHomogeneous (t + 1)) (Cp : Submodule ℂ (Po d))
    (hC : ∀ c ∈ Cp, ∀ k, homogeneousComponent k c ∈ Cp) (hs : ∀ q, ∃ c ∈ Cp, ∃ j ∈ jac F, q = c + j) :
    ∀ (N : ℕ) (q : Po d), (∀ s ∈ q.support, s.degree < N) → ∃ c ∈ Cp, ∃ U, q = c + rel F t U := by
  classical
  intro N
  induction N with
  | zero =>
    intro q hq
    have h1 : q = 0 := by
      rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      exact fun s hs => Nat.not_lt_zero _ (hq s hs)
    exact ⟨0, Cp.zero_mem, 0, by rw [h1]; unfold rel along dvg; simp⟩
  | succ N ih =>
    intro q hq
    obtain ⟨c, hc, j, hj, hcj⟩ := hs (homogeneousComponent N q)
    obtain ⟨W, hW⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show j ∈ Ideal.span (Set.range (grad F)) from hj)
    have h1 : homogeneousComponent N q = homogeneousComponent N c + homogeneousComponent N j := by
      rw [← map_add, ← hcj]; exact ((homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous N q)).trans (if_pos rfl)).symm
    -- a homogeneous field for the ideal part
    obtain ⟨W', hW', hWd⟩ : ∃ W' : Fin d → Po d, homogeneousComponent N j = along F W' ∧ ∀ s ∈ (dvg W').support, s.degree < N := by
      rcases Nat.lt_or_ge N t with hN | hN
      · refine ⟨0, ?_, ?_⟩
        · rw [← hW, map_sum]
          unfold along
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, comp_mul_low _ _ (grad_homog hF i) N hN]; simp
        · unfold dvg; simp
      · obtain ⟨a, rfl⟩ : ∃ a, N = a + t := ⟨N - t, by omega⟩
        refine ⟨fun i => homogeneousComponent a (W i), ?_, ?_⟩
        · rw [← hW, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, comp_mul _ _ (grad_homog hF i), mul_comm]; rfl
        · refine supp_sum fun i _ s hs => ?_
          have := supp_pderiv (supp_homog (homogeneousComponent_isHomogeneous a (W i))) i s hs
          omega
    let r : Po d := q - homogeneousComponent N q
    have hr : ∀ s ∈ r.support, s.degree < N := by
      intro s hs
      have h1 := mem_support_iff.1 hs
      simp only [r] at h1
      rw [coeff_sub, coeff_homogeneousComponent] at h1
      split_ifs at h1 with h2
      · rw [sub_self] at h1; exact absurd rfl h1
      · rw [sub_zero] at h1
        have := hq s (mem_support_iff.2 h1); omega
    obtain ⟨c', hc', U, hU⟩ := ih (r + wgt (fun k => ((t : ℂ) + 1) / (k + d)) (dvg W')) (supp_add hr fun s hs => hWd s (wgt_support _ _ hs))
    refine ⟨homogeneousComponent N c + c', Cp.add_mem (hC c hc N) hc', W' + U, ?_⟩
    rw [rel_add]
    have h2 : q = r + homogeneousComponent N q := (sub_add_cancel _ _).symm
    have h3 : r = c' + rel F t U - wgt (fun k => ((t : ℂ) + 1) / (k + d)) (dvg W') := by rw [← hU]; ring
    rw [h2, h1, hW', h3]
    unfold rel
    ring

/-- The polynomial Poincaré lemma for closed `(d-1)`-forms, `d ≥ 2`: a field without divergence is the divergence of an antisymmetric matrix. -/
theorem poincare (hd : 2 ≤ d) (U : Fin d → Po d) (hU : dvg U = 0) :
    ∃ Q : Fin d → Fin d → Po d, (∀ i j, Q i j = -Q j i) ∧ ∀ i, U i = ∑ j, pderiv j (Q i j) := by
  classical
  let f : ℕ → ℂ := fun a => 1 / ((a : ℂ) + d - 1)
  have hf : ∀ a : ℕ, ((a : ℂ) + d - 1) ≠ 0 := by
    intro a h
    have : ((a + (d - 1) : ℕ) : ℂ) = 0 := by rw [← h]; push_cast [Nat.cast_sub (show 1 ≤ d by omega)]; ring
    rw [Nat.cast_eq_zero] at this; omega
  let V : Fin d → Po d := fun i => wgt f (U i)
  have hV : ∑ j, pderiv j (V j) = 0 := by
    have h1 : ∀ j, pderiv j (V j) = wgt (fun k => f (k + 1)) (pderiv j (U j)) := fun j => wgt_pderiv f j (U j)
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← map_sum]
    change wgt _ (dvg U) = 0
    rw [hU, map_zero]
  refine ⟨fun i j => X j * V i - X i * V j, fun i j => by ring, fun i => ?_⟩
  have h1 : ∀ j, pderiv j (X j * V i - X i * V j) = V i + X j * pderiv j (V i) - (if j = i then V j else 0) - X i * pderiv j (V j) := by
    intro j
    rw [map_sub, pderiv_mul, pderiv_mul, pderiv_X_self, one_mul]
    split_ifs with h
    · subst h; rw [pderiv_X_self]; ring
    · rw [pderiv_X_of_ne (Ne.symm h)]; ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hV, mul_zero, sub_zero,
    Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), euler_wgt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (d : Po d) * V i = wgt (fun k => (d : ℂ) * f k) (U i) := by rw [← wgt_C, map_natCast]
  have h3 : wgt (fun k => (k : ℂ)) (V i) = wgt (fun k => (k : ℂ) * f k) (U i) := wgt_comp _ _ _
  have h4 : wgt (fun k => (d : ℂ) * f k + (k : ℂ) * f k) (U i) = U i + V i := by
    rw [show V i = wgt f (U i) from rfl]
    conv_rhs => rw [← wgt_one (fun _ => 1) (fun _ => rfl) (U i)]
    rw [wgt_comp, wgt_add]
    congr 1
    congr 1
    funext k
    simp only [f]
    have := hf k
    field_simp
    ring
  rw [h2, h3, wgt_add, h4]; ring

end Reduction

end N3LAST
end

section
/-! ## Module 14: regular top forms on the level `F = 1` modulo exact forms. A polynomial `(d-1)`-form on `ℂ^d` is the contraction of the
volume form with a polynomial vector field `U`; a `(d-2)`-form is given by an antisymmetric matrix of polynomials. -/

namespace N3LAST
open MvPolynomial FCKOSZ

variable {d : ℕ}

/-- Antisymmetric matrices of polynomials: the polynomial `(d-2)`-forms on `ℂ^d`. -/
def Asym (Q : Fin d → Fin d → Po d) : Prop := ∀ i j, Q i j = -Q j i

/-- The contraction `ι_U Ω` restricts to an exact regular form on the level `F = 1`: it is a multiple of `F - 1`, plus the product of `dF` and a
form of degree `d - 2`, plus the differential of a form of degree `d - 2`. -/
def ExactOn (F : Po d) (U : Fin d → Po d) : Prop := ∃ (V : Fin d → Po d) (Q R : Fin d → Fin d → Po d), Asym Q ∧ Asym R ∧
  ∀ i, U i = (F - 1) * V i + ∑ j, Q i j * pderiv j F + ∑ j, pderiv j (R i j)

theorem ExactOn.add {F : Po d} {U U' : Fin d → Po d} (h : ExactOn F U) (h' : ExactOn F U') : ExactOn F (fun i => U i + U' i) := by
  obtain ⟨V, Q, R, hQ, hR, hU⟩ := h
  obtain ⟨V', Q', R', hQ', hR', hU'⟩ := h'
  refine ⟨fun i => V i + V' i, fun i j => Q i j + Q' i j, fun i j => R i j + R' i j, fun i j => by beta_reduce; rw [hQ i j, hQ' i j]; ring,
    fun i j => by beta_reduce; rw [hR i j, hR' i j]; ring, fun i => ?_⟩
  beta_reduce
  rw [hU, hU']
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  ring

theorem ExactOn.congr {F : Po d} {U U' : Fin d → Po d} (h : ExactOn F U) (e : ∀ i, U' i = U i) : ExactOn F U' := by
  rw [show U' = U from funext e]; exact h

theorem ExactOn.smul {F : Po d} {U : Fin d → Po d} (h : ExactOn F U) (c : ℂ) : ExactOn F (fun i => C c * U i) := by
  obtain ⟨V, Q, R, hQ, hR, hU⟩ := h
  refine ⟨fun i => C c * V i, fun i j => C c * Q i j, fun i j => C c * R i j, fun i j => by beta_reduce; rw [hQ i j]; ring,
    fun i j => by beta_reduce; rw [hR i j]; ring, fun i => ?_⟩
  beta_reduce
  rw [hU]
  simp only [pderiv_C_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem asym_sum {A : Fin d → Fin d → Po d} (h : ∀ i j, A i j = -A j i) : ∑ i, ∑ j, A i j = 0 := by
  have h3 : ∑ i, ∑ j, A i j = -∑ i, ∑ j, A i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h j i
  exact self_eq_neg.1 h3

/-- The differential of a `(d-2)`-form is closed. -/
theorem dvg_div {R : Fin d → Fin d → Po d} (hR : Asym R) : dvg (fun i => ∑ j, pderiv j (R i j)) = 0 := by
  unfold dvg
  simp only [map_sum]
  exact asym_sum fun i j => by beta_reduce; rw [hR i j, map_neg, map_neg, pderiv_comm]

theorem euler_F {F : Po d} {t : ℕ} (hF : F.IsHomogeneous (t + 1)) : ∑ j, X j * pderiv j F = C ((t : ℂ) + 1) * F := by
  rw [hF.sum_X_mul_pderiv, nsmul_eq_mul, ← map_natCast (C : ℂ →+* Po d)]; push_cast; rfl

/-- The form `q ω`, with `ω = ι_E Ω / D`: its vector field is `q x / D`. -/
noncomputable def qom (t : ℕ) (q : Po d) : Fin d → Po d := fun i => C (1 / ((t : ℂ) + 1)) * (q * X i)

theorem t1_ne (t : ℕ) : ((t : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t

/-- On the level, `ι_U Ω = (U F) ω`. -/
theorem exact_along {F : Po d} {t : ℕ} (hF : F.IsHomogeneous (t + 1)) (U : Fin d → Po d) : ExactOn F (fun i => U i - qom t (along F U) i) := by
  refine ⟨fun i => -U i, fun i j => C (1 / ((t : ℂ) + 1)) * (U i * X j - U j * X i), fun _ _ => 0, fun i j => by ring, fun i j => by simp, fun i => ?_⟩
  have h1 : ∑ j, C (1 / ((t : ℂ) + 1)) * (U i * X j - U j * X i) * pderiv j F = C (1 / ((t : ℂ) + 1)) * (U i * (C ((t : ℂ) + 1) * F) - along F U * X i) := by
    rw [← euler_F hF]
    unfold along
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : (C (1 / ((t : ℂ) + 1)) * C ((t : ℂ) + 1) : Po d) = 1 := by rw [← C_mul, one_div_mul_cancel (t1_ne t), C_1]
  simp only [map_zero, Finset.sum_const_zero, add_zero]
  rw [h1]
  unfold qom
  linear_combination (-(U i * F)) * h2

/-- Cartan's formula for the contraction with the Euler field, `d ≥ 2`. -/
theorem exact_cartan (hd : 2 ≤ d) (F : Po d) (U : Fin d → Po d) :
    ExactOn F (fun i => U i - wgt (fun k => 1 / ((k : ℂ) + d)) (dvg U) * X i) := by
  classical
  let f : ℕ → ℂ := fun a => 1 / ((a : ℂ) + d - 1)
  have hf : ∀ a : ℕ, ((a : ℂ) + d - 1) ≠ 0 := by
    intro a h
    have : ((a + (d - 1) : ℕ) : ℂ) = 0 := by rw [← h]; push_cast [Nat.cast_sub (show 1 ≤ d by omega)]; ring
    rw [Nat.cast_eq_zero] at this; omega
  let V : Fin d → Po d := fun i => wgt f (U i)
  have hV : ∑ j, pderiv j (V j) = wgt (fun k => 1 / ((k : ℂ) + d)) (dvg U) := by
    have h1 : ∀ j, pderiv j (V j) = wgt (fun k => f (k + 1)) (pderiv j (U j)) := fun j => wgt_pderiv f j (U j)
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← map_sum]
    change wgt _ (dvg U) = _
    congr 2
    funext k
    simp only [f]; push_cast; congr 1; ring
  refine ⟨fun _ => 0, fun _ _ => 0, fun i j => X j * V i - X i * V j, fun i j => by simp, fun i j => by ring, fun i => ?_⟩
  have h1 : ∀ j, pderiv j (X j * V i - X i * V j) = V i + X j * pderiv j (V i) - (if j = i then V j else 0) - X i * pderiv j (V j) := by
    intro j
    rw [map_sub, pderiv_mul, pderiv_mul, pderiv_X_self, one_mul]
    split_ifs with h
    · subst h; rw [pderiv_X_self]; ring
    · rw [pderiv_X_of_ne (Ne.symm h)]; ring
  have h5 : ∑ j, pderiv j (X j * V i - X i * V j) = (d : Po d) * V i + wgt (fun k => (k : ℂ)) (V i) - V i - X i * wgt (fun k => 1 / ((k : ℂ) + d)) (dvg U) := by
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hV,
      Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), euler_wgt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  beta_reduce
  rw [h5]
  have h2 : (d : Po d) * V i = wgt (fun k => (d : ℂ) * f k) (U i) := by rw [← wgt_C, map_natCast]
  have h3 : wgt (fun k => (k : ℂ)) (V i) = wgt (fun k => (k : ℂ) * f k) (U i) := wgt_comp _ _ _
  have h4 : wgt (fun k => (d : ℂ) * f k + (k : ℂ) * f k) (U i) = U i + V i := by
    rw [show V i = wgt f (U i) from rfl]
    conv_rhs => rw [← wgt_one (fun _ => 1) (fun _ => rfl) (U i)]
    rw [wgt_comp, wgt_add]
    congr 1
    congr 1
    funext k
    simp only [f]
    have := hf k
    field_simp
    ring
  rw [h2, h3, wgt_add, h4]; simp only [zero_mul, mul_zero, Finset.sum_const_zero]; ring

theorem wgt_split {t : ℕ} (hd : 0 < d) (p : Po d) : wgt (fun k => ((t : ℂ) + 1) / (k + d)) p = C ((t : ℂ) + 1) * wgt (fun k => 1 / ((k : ℂ) + d)) p := by
  rw [wgt_C]; congr 2; funext k; rw [mul_one_div]

/-- The relation of the print: `(rel U) ω` is exact on the level. -/
theorem exact_rel (hd : 2 ≤ d) {F : Po d} {t : ℕ} (hF : F.IsHomogeneous (t + 1)) (U : Fin d → Po d) : ExactOn F (qom t (rel F t U)) := by
  have h1 := ((exact_along hF U).smul (-1)).add (exact_cartan hd F U)
  refine h1.congr fun i => ?_
  have h2 : (C (1 / ((t : ℂ) + 1)) * C ((t : ℂ) + 1) : Po d) = 1 := by rw [← C_mul, one_div_mul_cancel (t1_ne t), C_1]
  unfold qom rel
  rw [wgt_split (by omega), C_neg, C_1]
  linear_combination (-(wgt (fun k => 1 / ((k : ℂ) + d)) (dvg U) * X i)) * h2

/-- Conversely, if `q ω` is exact on the level, then `q` is a relation. -/
theorem rel_of_exact (hd : 1 ≤ d) {F : Po d} {t : ℕ} (hF : F.IsHomogeneous (t + 1)) {q : Po d} (h : ExactOn F (qom t q)) : ∃ U, q = rel F t U := by
  obtain ⟨V, Q, R, hQ, hR, hU⟩ := h
  have h2 : (C (1 / ((t : ℂ) + 1)) * C ((t : ℂ) + 1) : Po d) = 1 := by rw [← C_mul, one_div_mul_cancel (t1_ne t), C_1]
  let W : Fin d → Po d := fun i => ∑ j, pderiv j (R i j)
  have hW : dvg W = 0 := dvg_div hR
  have h3 : q * F = (F - 1) * along F V + along F W := by
    have h4 : ∑ i, qom t q i * pderiv i F = q * F := by
      unfold qom
      have : ∀ i, C (1 / ((t : ℂ) + 1)) * (q * X i) * pderiv i F = C (1 / ((t : ℂ) + 1)) * q * (X i * pderiv i F) := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, euler_F hF]
      linear_combination (q * F) * h2
    rw [← h4]
    unfold along
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have h5 : ∑ i, ∑ j, Q i j * pderiv j F * pderiv i F = 0 := asym_sum fun i j => by beta_reduce; rw [hQ i j]; ring
    have h6 : ∀ i, qom t q i * pderiv i F = ((F - 1) * (V i * pderiv i F) + W i * pderiv i F) + ∑ j, Q i j * pderiv j F * pderiv i F := by
      intro i; rw [hU i, ← Finset.sum_mul]; ring
    rw [Finset.sum_congr rfl fun i _ => h6 i, Finset.sum_add_distrib, h5, add_zero]
  let r : Po d := along F V - q
  have hr : (F - 1) * r = rel F t (qom t r) := by
    unfold rel
    have h4 : along F (qom t r) = r * F := by
      unfold along qom
      have : ∀ i, C (1 / ((t : ℂ) + 1)) * (r * X i) * pderiv i F = C (1 / ((t : ℂ) + 1)) * r * (X i * pderiv i F) := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, euler_F hF]
      linear_combination (r * F) * h2
    have h5 : dvg (qom t r) = C (1 / ((t : ℂ) + 1)) * wgt (fun k => (k : ℂ) + d) r := by
      unfold dvg qom
      have h6 : ∀ i, pderiv i (C (1 / ((t : ℂ) + 1)) * (r * X i)) = C (1 / ((t : ℂ) + 1)) * (X i * pderiv i r + r) := by
        intro i; rw [pderiv_C_mul, pderiv_mul, pderiv_X_self]; ring
      rw [Finset.sum_congr rfl fun i _ => h6 i, ← Finset.mul_sum, Finset.sum_add_distrib, euler_wgt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← map_natCast (C : ℂ →+* Po d)]
      congr 1
      conv_lhs => rw [← wgt_one (fun _ => 1) (fun _ => rfl) (C (d : ℂ) * r), ← wgt_one (fun _ => 1) (fun _ => rfl) r]
      rw [wgt_comp, ← smul_eq_C_mul, map_smul, wgt_comp, smul_eq_C_mul, wgt_C, wgt_add]
      congr 2
      funext k; ring
    rw [h4, h5, wgt_C, wgt_comp, wgt_one _ (fun k => ?_)]
    · ring
    · have hk : ((k : ℂ) + d) ≠ 0 := by
        have : ((k + d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast at this; exact this
      have := t1_ne t
      field_simp
  refine ⟨W + qom t r, ?_⟩
  rw [rel_add, ← hr]
  have h7 : rel F t W = along F W := by unfold rel; rw [hW, map_zero, sub_zero]
  rw [h7]
  simp only [r]
  linear_combination h3

/-- The classes of `c ω`, `c` in a graded complement of the Jacobian ideal, span the top cohomology. -/
theorem top_span (hd : 2 ≤ d) {F : Po d} {t : ℕ} (hF : F.IsHomogeneous (t + 1)) (Cp : Submodule ℂ (Po d))
    (hC : ∀ c ∈ Cp, ∀ k, homogeneousComponent k c ∈ Cp) (hs : ∀ q, ∃ c ∈ Cp, ∃ j ∈ jac F, q = c + j) (U : Fin d → Po d) :
    ∃ c ∈ Cp, ExactOn F (fun i => U i - qom t c i) := by
  obtain ⟨c, hc, U', h⟩ := rel_span hF Cp hC hs ((along F U).totalDegree + 1) (along F U) fun s hs => Nat.lt_succ_of_le (td_le.1 le_rfl s hs)
  refine ⟨c, hc, ((exact_along hF U).add (exact_rel hd hF U')).congr fun i => ?_⟩
  rw [h]; unfold qom; ring

/-- The classes of `c ω`, `c` in a graded complement of the Jacobian ideal, are linearly independent in the top cohomology. -/
theorem top_indep (hd : 1 ≤ d) {F : Po d} {t : ℕ} (ht : 1 ≤ t) (hF : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) (Cp : Submodule ℂ (Po d))
    (hC : ∀ c ∈ Cp, ∀ k, homogeneousComponent k c ∈ Cp) (hi : ∀ c ∈ Cp, c ∈ jac F → c = 0) {c : Po d} (hc : c ∈ Cp) (h : ExactOn F (qom t c)) : c = 0 := by
  obtain ⟨U, hU⟩ := rel_of_exact hd hF h
  rw [hU]
  have hb : ∀ i, ∀ s ∈ (U i).support, s.degree < (∑ j, (U j).totalDegree) + 1 := fun i s hs =>
    Nat.lt_succ_of_le ((td_le.1 le_rfl s hs).trans (Finset.single_le_sum (f := fun j => (U j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  exact rel_indep ht hF h0 _ U hb fun k hk => hi _ (hU ▸ hC c hc k) hk

end N3LAST
end

section
/-! ## Module 15: smooth singular chains in a subset of `ℂ^(k+1)`, the integral of a polynomial `k`-form over them, and the rule of substitution. -/

namespace N3LAST
open MvPolynomial FCKOSZ MeasureTheory
open scoped ContDiff

/-- The standard `k`-simplex in barycentric coordinates. -/
def Smx (k : ℕ) : Set (Fin (k + 1) → ℝ) := {b | (∀ j, 0 ≤ b j) ∧ ∑ j, b j = 1}

/-- The subquotient `A / (A ∩ B)`. -/
abbrev SQ (V : Type) [AddCommGroup V] [Module ℂ V] (A B : Submodule ℂ V) : Type := A ⧸ B.submoduleOf A

/-- A smooth singular `k`-simplex in `X ⊆ ℂ^d`: a map from the standard simplex (barycentric coordinates `b_0, …, b_k`) to `X` that is the
restriction of a smooth map on `ℝ^(k+1)`. -/
@[ext] structure Smp {d : ℕ} (X : Set (Fin d → ℂ)) (k : ℕ) where
  toFun : Smx k → Fin d → ℂ
  smooth : ∃ g : (Fin (k + 1) → ℝ) → Fin d → ℂ, ContDiff ℝ ∞ g ∧ ∀ b : Smx k, toFun b = g b.1
  mem : ∀ b, toFun b ∈ X

section Chains
variable {d : ℕ} {X : Set (Fin d → ℂ)}

theorem face_mem {k : ℕ} (i : Fin (k + 2)) (b : Smx k) : (Fin.insertNth i 0 b.1 : Fin (k + 2) → ℝ) ∈ Smx (k + 1) := by
  refine ⟨fun j => ?_, ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨l, h⟩
    · subst h; rw [Fin.insertNth_apply_same]
    · subst h; rw [Fin.insertNth_apply_succAbove]; exact b.2.1 l
  · rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, zero_add]
    simp only [Fin.insertNth_apply_succAbove]
    exact b.2.2

/-- The face of a simplex opposite to the vertex `i`. -/
noncomputable def Smp.face {k : ℕ} (σ : Smp X (k + 1)) (i : Fin (k + 2)) : Smp X k where
  toFun b := σ.toFun ⟨Fin.insertNth i 0 b.1, face_mem i b⟩
  smooth := by
    obtain ⟨g, hg, h⟩ := σ.smooth
    refine ⟨fun b => g (Fin.insertNth i 0 b), hg.comp ?_, fun b => h _⟩
    rw [contDiff_pi]
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨l, h⟩
    · subst h; simp only [Fin.insertNth_apply_same]; exact contDiff_const
    · subst h; simp only [Fin.insertNth_apply_succAbove]; exact contDiff_apply ℝ (fun _ => ℝ) l
  mem b := σ.mem _

/-- Smooth singular chains with complex coefficients. -/
abbrev Chn {d : ℕ} (X : Set (Fin d → ℂ)) (k : ℕ) : Type := Smp X k →₀ ℂ

/-- The boundary map. -/
noncomputable def bdy (X : Set (Fin d → ℂ)) (k : ℕ) : Chn X (k + 1) →ₗ[ℂ] Chn X k :=
  Finsupp.linearCombination ℂ fun σ => ∑ i : Fin (k + 2), Finsupp.single (σ.face i) ((-1 : ℂ) ^ (i : ℕ))

/-- The reduced cycles: in degree `0`, the chains whose coefficients have sum zero. -/
noncomputable def cyc (X : Set (Fin d → ℂ)) : ∀ k : ℕ, Submodule ℂ (Chn X k)
  | 0 => LinearMap.ker (Finsupp.linearCombination ℂ fun _ : Smp X 0 => (1 : ℂ))
  | k + 1 => LinearMap.ker (bdy X k)

/-- The boundaries. -/
noncomputable def bdr (X : Set (Fin d → ℂ)) (k : ℕ) : Submodule ℂ (Chn X k) := LinearMap.range (bdy X k)

/-- The reduced homology `H̃_k(X; ℂ)`, computed with smooth singular chains. -/
abbrev RH (X : Set (Fin d → ℂ)) (k : ℕ) : Type := SQ (Chn X k) (cyc X k) (bdr X k)

end Chains

/-! ### The integral of `ι_U Ω` -/

section Integral
variable {k : ℕ} {X : Set (Fin (k + 1) → ℂ)}

/-- Barycentric coordinates of the point `s` of the coordinate simplex. -/
def bary (s : Fin k → ℝ) : Fin (k + 1) → ℝ := Fin.cons (1 - ∑ i, s i) s

/-- The open coordinate simplex. -/
def opS (k : ℕ) : Set (Fin k → ℝ) := {s | (∀ i, 0 < s i) ∧ ∑ i, s i < 1}

open Classical in
/-- The simplex in the coordinates `s_1, …, s_k`; the value outside the simplex is `0` and is not used. -/
noncomputable def Smp.par (σ : Smp X k) (s : Fin k → ℝ) : Fin (k + 1) → ℂ :=
  if h : bary s ∈ Smx k then σ.toFun ⟨bary s, h⟩ else 0

/-- The pullback of `ι_U Ω` in the coordinates `s`: `det (U(σ(s)), ∂_1 σ(s), …, ∂_k σ(s))`. -/
noncomputable def dens (U : Fin (k + 1) → Po (k + 1)) (σ : Smp X k) (s : Fin k → ℝ) : ℂ :=
  Matrix.det (Matrix.of fun i j => (Fin.cons (eval (σ.par s) (U i)) (fun l => fderiv ℝ σ.par s (Pi.single l 1) i) : Fin (k + 1) → ℂ) j)

/-- The integral of `ι_U Ω` over the simplex `σ`. The boundary of the simplex has measure zero. -/
noncomputable def per (U : Fin (k + 1) → Po (k + 1)) (σ : Smp X k) : ℂ := ∫ s in opS k, dens U σ s

/-- The integral of `ι_U Ω` over a chain. -/
noncomputable def perC (U : Fin (k + 1) → Po (k + 1)) : Chn X k →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (per U)

theorem bary_mem {s : Fin k → ℝ} (hs : s ∈ opS k) : bary s ∈ Smx k := by
  refine ⟨fun j => ?_, ?_⟩
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp only [bary, Fin.cons_zero]; linarith [hs.2]
    · simp only [bary, Fin.cons_succ]; exact (hs.1 l).le
  · rw [Fin.sum_univ_succ]; simp only [bary, Fin.cons_zero, Fin.cons_succ]; ring

theorem opS_open (k : ℕ) : IsOpen (opS k) := by
  have h1 : opS k = (⋂ i, {s | 0 < s i}) ∩ {s | ∑ i, s i < 1} := by ext s; simp [opS]
  rw [h1]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem opS_sub (k : ℕ) : opS k ⊆ Set.Icc 0 1 := by
  intro s hs
  refine ⟨fun i => (hs.1 i).le, fun i => ?_⟩
  exact (Finset.single_le_sum (f := s) (fun j _ => (hs.1 j).le) (Finset.mem_univ i)).trans hs.2.le

theorem bary_smooth : ContDiff ℝ ∞ (bary : (Fin k → ℝ) → Fin (k + 1) → ℝ) := by
  rw [contDiff_pi]
  intro j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [bary, Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ (fun _ => ℝ) i)
  · simp only [bary, Fin.cons_succ]; exact contDiff_apply ℝ (fun _ => ℝ) l

theorem par_eq (σ : Smp X k) : ∃ G : (Fin k → ℝ) → Fin (k + 1) → ℂ, ContDiff ℝ ∞ G ∧ ∀ s ∈ opS k, σ.par s = G s ∧ fderiv ℝ σ.par s = fderiv ℝ G s := by
  obtain ⟨g, hg, h⟩ := σ.smooth
  refine ⟨g ∘ bary, hg.comp bary_smooth, fun s hs => ?_⟩
  have h1 : ∀ r ∈ opS k, σ.par r = (g ∘ bary) r := fun r hr => by
    unfold Smp.par; rw [dite_eq_left (bary_mem hr), h]; rfl
  exact ⟨h1 s hs, Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ((opS_open k).mem_nhds hs) h1)⟩

/-- The minors in the expansion of the density along the first column. -/
noncomputable def cof (σ : Smp X k) (i : Fin (k + 1)) (s : Fin k → ℝ) : ℂ :=
  (-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun (a l : Fin k) => fderiv ℝ σ.par s (Pi.single l 1) (i.succAbove a))

theorem dens_eq (U : Fin (k + 1) → Po (k + 1)) (σ : Smp X k) (s : Fin k → ℝ) : dens U σ s = ∑ i, eval (σ.par s) (U i) * cof σ i s := by
  unfold dens
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cof
  have h1 : (Matrix.of fun i j => (Fin.cons (eval (σ.par s) (U i)) (fun l => fderiv ℝ σ.par s (Pi.single l 1) i) : Fin (k + 1) → ℂ) j) i 0
      = eval (σ.par s) (U i) := by simp
  have h2 : (Matrix.of fun i j => (Fin.cons (eval (σ.par s) (U i)) (fun l => fderiv ℝ σ.par s (Pi.single l 1) i) : Fin (k + 1) → ℂ) j).submatrix i.succAbove Fin.succ
      = Matrix.of fun (a l : Fin k) => fderiv ℝ σ.par s (Pi.single l 1) (i.succAbove a) := by
    ext a l; simp
  rw [h1, h2]; ring

theorem intOn (p : Po (k + 1)) (σ : Smp X k) (i : Fin (k + 1)) : IntegrableOn (fun s => eval (σ.par s) p * cof σ i s) (opS k) := by
  obtain ⟨G, hG, h⟩ := par_eq σ
  let H : (Fin k → ℝ) → ℂ := fun s => eval (G s) p * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun (a l : Fin k) => fderiv ℝ G s (Pi.single l 1) (i.succAbove a)))
  have hc : Continuous H := by
    refine Continuous.mul ?_ (continuous_const.mul ?_)
    · exact (MvPolynomial.continuous_eval p).comp hG.continuous
    · refine Continuous.matrix_det (continuous_matrix fun a l => ?_)
      have h1 : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
      exact (continuous_apply (i.succAbove a)).comp (h1.clm_apply continuous_const)
  have h1 : IntegrableOn H (opS k) := (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set (opS_sub k)
  refine h1.congr_fun (fun s hs => ?_) (opS_open k).measurableSet
  simp only [H]
  unfold cof
  rw [(h s hs).1, (h s hs).2]

theorem per_eq (U : Fin (k + 1) → Po (k + 1)) (σ : Smp X k) : per U σ = ∑ i, ∫ s in opS k, eval (σ.par s) (U i) * cof σ i s := by
  unfold per
  rw [← integral_finsetSum _ fun i _ => intOn (U i) σ i]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => dens_eq U σ s)

theorem per_add (U V : Fin (k + 1) → Po (k + 1)) (σ : Smp X k) : per (fun i => U i + V i) σ = per U σ + per V σ := by
  rw [per_eq, per_eq, per_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add (intOn _ _ _) (intOn _ _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => by simp only [map_add, add_mul])

theorem per_smul (c : ℂ) (U : Fin (k + 1) → Po (k + 1)) (σ : Smp X k) : per (fun i => C c * U i) σ = c * per U σ := by
  rw [per_eq, per_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => by simp only [map_mul, eval_C, mul_assoc])

theorem perC_apply (U : Fin (k + 1) → Po (k + 1)) (Γ : Chn X k) : perC U Γ = Γ.sum fun σ c => c * per U σ := by
  unfold perC; rw [Finsupp.linearCombination_apply]; rfl

theorem perC_add (U V : Fin (k + 1) → Po (k + 1)) (Γ : Chn X k) : perC (fun i => U i + V i) Γ = perC U Γ + perC V Γ := by
  rw [perC_apply, perC_apply, perC_apply, ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun σ _ => by rw [per_add, mul_add]

theorem perC_smul (c : ℂ) (U : Fin (k + 1) → Po (k + 1)) (Γ : Chn X k) : perC (fun i => C c * U i) Γ = c * perC U Γ := by
  rw [perC_apply, perC_apply, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun σ _ => by rw [per_smul]; ring

theorem qom_add (t : ℕ) (p q : Po (k + 1)) : qom t (p + q) = fun i => qom t p i + qom t q i := by
  funext i; unfold qom; rw [add_mul, mul_add]

theorem qom_smul (t : ℕ) (c : ℂ) (q : Po (k + 1)) : qom t (c • q) = fun i => C c * qom t q i := by
  funext i; unfold qom; rw [smul_eq_C_mul, mul_assoc, mul_left_comm]

/-- The period of `q ω` as a linear function of `q`. -/
noncomputable def pq (t : ℕ) (Γ : Chn X k) : Po (k + 1) →ₗ[ℂ] ℂ where
  toFun q := perC (qom t q) Γ
  map_add' p q := by rw [qom_add, perC_add]
  map_smul' c q := by rw [RingHom.id_apply, smul_eq_mul, qom_smul, perC_smul]

theorem pq_apply (t : ℕ) (Γ : Chn X k) (q : Po (k + 1)) : pq t Γ q = perC (qom t q) Γ := rfl

end Integral

/-! ### Linear substitutions -/

section Push
variable {d k : ℕ}

/-- The image of a simplex under a linear map that keeps `X`. -/
noncomputable def Smp.push {X : Set (Fin d → ℂ)} (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ x ∈ X, M.mulVec x ∈ X) (σ : Smp X k) : Smp X k where
  toFun b := M.mulVec (σ.toFun b)
  smooth := by
    obtain ⟨g, hg, h⟩ := σ.smooth
    refine ⟨fun b => M.mulVec (g b), ?_, fun b => by rw [h]⟩
    exact ((M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap.contDiff).comp hg
  mem b := hM _ (σ.mem b)

theorem Smp.push_face {X : Set (Fin d → ℂ)} (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ x ∈ X, M.mulVec x ∈ X) (σ : Smp X (k + 1)) (i : Fin (k + 2)) :
    (σ.push M hM).face i = (σ.face i).push M hM := rfl

/-- The image of a chain. -/
noncomputable def pushC {X : Set (Fin d → ℂ)} (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ x ∈ X, M.mulVec x ∈ X) (k : ℕ) : Chn X k →ₗ[ℂ] Chn X k :=
  Finsupp.lmapDomain ℂ ℂ (Smp.push M hM)

theorem pushC_single {X : Set (Fin d → ℂ)} (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ x ∈ X, M.mulVec x ∈ X) (σ : Smp X k) (c : ℂ) :
    pushC M hM k (Finsupp.single σ c) = Finsupp.single (σ.push M hM) c := Finsupp.mapDomain_single

theorem push_bdy {X : Set (Fin d → ℂ)} (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ x ∈ X, M.mulVec x ∈ X) (Γ : Chn X (k + 1)) :
    bdy X k (pushC M hM (k + 1) Γ) = pushC M hM k (bdy X k Γ) := by
  have h1 : (bdy X k) ∘ₗ (pushC M hM (k + 1)) = (pushC M hM k) ∘ₗ (bdy X k) := by
    refine Finsupp.lhom_ext fun σ c => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pushC_single]
    unfold bdy
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pushC_single, Smp.push_face]
  exact LinearMap.congr_fun h1 Γ

theorem push_cyc {X : Set (Fin d → ℂ)} (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ x ∈ X, M.mulVec x ∈ X) : ∀ (k : ℕ) {Γ : Chn X k}, Γ ∈ cyc X k → pushC M hM k Γ ∈ cyc X k
  | 0, Γ, h => by
    have h1 : (Finsupp.linearCombination ℂ fun _ : Smp X 0 => (1 : ℂ)) ∘ₗ (pushC M hM 0) = Finsupp.linearCombination ℂ fun _ : Smp X 0 => (1 : ℂ) :=
      Finsupp.lhom_ext fun σ c => by
        rw [LinearMap.comp_apply, pushC_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    exact (LinearMap.congr_fun h1 Γ).trans h
  | k + 1, Γ, h => by
    change bdy X k (pushC M hM (k + 1) Γ) = 0
    rw [push_bdy, show bdy X k Γ = 0 from h, map_zero]

theorem push_bdr {X : Set (Fin d → ℂ)} (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ x ∈ X, M.mulVec x ∈ X) {Γ : Chn X k} (h : Γ ∈ bdr X k) :
    pushC M hM k Γ ∈ bdr X k := by
  obtain ⟨Δ, rfl⟩ := h
  exact ⟨pushC M hM (k + 1) Δ, push_bdy M hM Δ⟩

/-- The rule of substitution for `q ω`. -/
theorem per_push {X : Set (Fin (k + 1) → ℂ)} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hM : ∀ x ∈ X, M.mulVec x ∈ X) (hd : IsUnit M.det) (t : ℕ) (q : Po (k + 1))
    (σ : Smp X k) : per (qom t q) (σ.push M hM) = M.det * per (qom t (lsub M q)) σ := by
  let L : (Fin (k + 1) → ℂ) ≃L[ℝ] (Fin (k + 1) → ℂ) := ((M.toLinearEquiv' (M.invertibleOfIsUnitDet hd)).restrictScalars ℝ).toContinuousLinearEquiv
  have hL : ∀ x, L x = M.mulVec x := fun x => rfl
  have h1 : (σ.push M hM).par = L ∘ σ.par := by
    funext s
    rw [Function.comp_apply, hL]
    unfold Smp.par
    split_ifs with h
    · rfl
    · rw [Matrix.mulVec_zero]
  unfold per
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only
  unfold dens
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [Fin.cons_zero]
    rw [h1, Function.comp_apply, hL]
    unfold qom
    simp only [map_mul, eval_C, eval_X, eval_lsub]
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · simp only [Fin.cons_succ]
    rw [h1, L.comp_fderiv]
    change L (fderiv ℝ σ.par s (Pi.single l 1)) i = _
    rw [hL]; rfl

theorem perC_push {X : Set (Fin (k + 1) → ℂ)} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hM : ∀ x ∈ X, M.mulVec x ∈ X) (hd : IsUnit M.det) (t : ℕ) (q : Po (k + 1))
    (Γ : Chn X k) : perC (qom t q) (pushC M hM k Γ) = M.det * perC (qom t (lsub M q)) Γ := by
  have h1 : (perC (qom t q)) ∘ₗ (pushC M hM k) = M.det • perC (qom t (lsub M q)) := by
    refine Finsupp.lhom_ext fun σ c => ?_
    rw [LinearMap.comp_apply, pushC_single, LinearMap.smul_apply]
    unfold perC
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, per_push M hM hd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  exact LinearMap.congr_fun h1 Γ

end Push

end N3LAST
end

section
/-! ## Module 16: the real homogeneous orthonormal basis of the Fischer complement of the Jacobian ideal. -/

namespace N3LAST
open MvPolynomial FCKOSZ

variable {d : ℕ}

/-- The polynomial has real coefficients. -/
def RealPoly (p : Po d) : Prop := ∀ s, (p.coeff s).im = 0

/-- A real homogeneous orthonormal basis of the Fischer complement of the Jacobian ideal: real homogeneous polynomials, orthonormal for the Fischer
form and orthogonal to the ideal. (There are `t^d` of them, so their classes form a basis of the quotient: `basis_of`.) -/
def FischerBasis {ι : Type} [DecidableEq ι] (F : Po d) (P : ι → Po d) : Prop := (∀ i, RealPoly (P i)) ∧ (∀ i, ∃ j, (P i).IsHomogeneous j) ∧
  (∀ i j, fis (P i) (P j) = if i = j then 1 else 0) ∧ ∀ i, ∀ q ∈ jac F, fis (P i) q = 0

/-! ### Consequences -/

section Use
variable {ι : Type} [DecidableEq ι] [Fintype ι] {F : Po d} {P : ι → Po d}

theorem FischerBasis.coef (h : FischerBasis F P) (a : ι → ℂ) (q : Po d) (hq : q ∈ jac F) (j : ι) : fis (P j) (∑ i, C (a i) * P i + q) = a j := by
  rw [fis_add_right, h.2.2.2 j q hq, add_zero, fis_sum_right, Finset.sum_eq_single j]
  · rw [fis_C_right, h.2.2.1 j j, ite_eq_left rfl, mul_one]
  · intro i _ hi; rw [fis_C_right, h.2.2.1 j i, ite_eq_right (Ne.symm hi), mul_zero]
  · exact fun hj => absurd (Finset.mem_univ j) hj

theorem FischerBasis.indep (h : FischerBasis F P) : LinearIndependent ℂ fun i => Ideal.Quotient.mk (jac F) (P i) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have h1 : ∑ i, C (a i) * P i ∈ jac F := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← ha]
    exact Finset.sum_congr rfl fun i _ => by rw [← smul_eq_C_mul]; rfl
  have h2 := h.coef a _ (neg_mem h1) j
  rw [add_neg_cancel] at h2
  rw [← h2, show (0 : Po d) = C 0 * P j by rw [C_0, zero_mul], fis_C_right, zero_mul]

theorem span_mem {a : Po d} : a ∈ Submodule.span ℂ (Set.range P) ↔ ∃ c : ι → ℂ, a = ∑ i, C (c i) * P i := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, by rw [← hc]; exact Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _⟩
  · rintro ⟨c, hc⟩; exact ⟨c, by rw [hc]; exact Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _⟩

theorem FischerBasis.graded (h : FischerBasis F P) : ∀ c ∈ Submodule.span ℂ (Set.range P), ∀ k, homogeneousComponent k c ∈ Submodule.span ℂ (Set.range P) := by
  intro c hc k
  obtain ⟨a, rfl⟩ := span_mem.1 hc
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨j, hj⟩ := h.2.1 i
  rw [homogeneousComponent_C_mul, homogeneousComponent_of_mem hj, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  split_ifs
  · exact Submodule.subset_span ⟨i, rfl⟩
  · exact Submodule.zero_mem _

theorem FischerBasis.disj (h : FischerBasis F P) : ∀ c ∈ Submodule.span ℂ (Set.range P), c ∈ jac F → c = 0 := by
  intro c hc hj
  obtain ⟨a, rfl⟩ := span_mem.1 hc
  have h1 : ∀ i, a i = 0 := fun j => by
    have h2 := h.coef a _ (neg_mem hj) j
    rw [add_neg_cancel] at h2
    rw [← h2, show (0 : Po d) = C 0 * P j by rw [C_0, zero_mul], fis_C_right, zero_mul]
  exact Finset.sum_eq_zero fun i _ => by rw [h1, C_0, zero_mul]

/-- The classes form a basis of the quotient when their number is its dimension. -/
noncomputable def FischerBasis.basis [Nonempty ι] (h : FischerBasis F P) (hc : Fintype.card ι = Module.finrank ℂ (Po d ⧸ jac F)) :
    Module.Basis ι ℂ (Po d ⧸ jac F) := basisOfLinearIndependentOfCardEqFinrank h.indep hc

theorem FischerBasis.split [Nonempty ι] (h : FischerBasis F P) (hc : Fintype.card ι = Module.finrank ℂ (Po d ⧸ jac F)) (q : Po d) :
    ∃ c ∈ Submodule.span ℂ (Set.range P), ∃ j ∈ jac F, q = c + j := by
  let b := h.basis hc
  have hb : ∀ i, b i = Ideal.Quotient.mk (jac F) (P i) := fun i => by
    simp only [b, FischerBasis.basis, coe_basisOfLinearIndependentOfCardEqFinrank]
  let a := b.repr (Ideal.Quotient.mk (jac F) q)
  refine ⟨∑ i, C (a i) * P i, span_mem.2 ⟨a, rfl⟩, q - ∑ i, C (a i) * P i, ?_, (add_sub_cancel _ _).symm⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_sum]
  conv_lhs => rw [← b.sum_repr (Ideal.Quotient.mk (jac F) q)]
  exact Finset.sum_congr rfl fun i _ => by rw [hb, ← smul_eq_C_mul]; rfl

end Use

/-! ### Existence -/

section Exist

/-- Exponents of degree `k`. -/
abbrev Ex (d k : ℕ) : Type := {s : Fin d →₀ ℕ // s ∈ expo d k ∧ s.degree = k}

noncomputable instance (k : ℕ) : Fintype (Ex d k) := Fintype.ofInjective (fun s => (⟨s.1, s.2.1⟩ : {s // s ∈ expo d k})) fun a b h => Subtype.ext (by simpa using h)

noncomputable def rfac (s : Fin d →₀ ℕ) : ℝ := Real.sqrt (∏ i, ((s i).factorial : ℝ))

theorem rfac_sq (s : Fin d →₀ ℕ) : ((rfac s : ℝ) : ℂ) * (rfac s : ℝ) = fac s := by
  rw [← Complex.ofReal_mul, rfac, Real.mul_self_sqrt (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)]
  unfold fac; push_cast; rfl

theorem rfac_ne (s : Fin d →₀ ℕ) : ((rfac s : ℝ) : ℂ) ≠ 0 := fun h => fac_ne s (by rw [← rfac_sq, h, zero_mul])

/-- The real polynomial of degree `k` with the coordinates `e` in the orthonormal basis `x^s / √(s!)`. -/
noncomputable def Phi (d k : ℕ) : EuclideanSpace ℝ (Ex d k) →ₗ[ℝ] Po d where
  toFun e := ∑ s : Ex d k, monomial s.1 ((e s : ℝ) / (rfac s.1 : ℝ) : ℂ)
  map_add' e e' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← map_add, ← add_div, ← Complex.ofReal_add]; rfl
  map_smul' c e := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_monomial]; congr 1
    change (((c * e s : ℝ) : ℂ)) / _ = _
    rw [Complex.real_smul]; push_cast; ring

theorem Phi_coeff {k : ℕ} (e : EuclideanSpace ℝ (Ex d k)) (s : Ex d k) : (Phi d k e).coeff s.1 = (e s : ℝ) / (rfac s.1 : ℝ) := by
  classical
  change (∑ s : Ex d k, monomial s.1 ((e s : ℝ) / (rfac s.1 : ℝ) : ℂ) : Po d).coeff s.1 = _
  rw [coeff_sum, Finset.sum_eq_single s]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro r _ hr; rw [coeff_monomial, ite_eq_right fun h => hr (Subtype.ext h)]
  · exact fun h => absurd (Finset.mem_univ s) h

theorem Phi_homog {k : ℕ} (e : EuclideanSpace ℝ (Ex d k)) : (Phi d k e).IsHomogeneous k :=
  IsHomogeneous.sum _ _ _ fun s _ => isHomogeneous_monomial _ s.2.2

theorem Phi_real {k : ℕ} (e : EuclideanSpace ℝ (Ex d k)) : RealPoly (Phi d k e) := by
  intro s
  by_cases h : s.degree = k
  · have h1 := Phi_coeff e ⟨s, mem_expo.2 h.le, h⟩
    rw [h1, ← Complex.ofReal_div, Complex.ofReal_im]
  · rw [(Phi_homog e).coeff_eq_zero h, Complex.zero_im]

theorem Phi_fis {k : ℕ} (e : EuclideanSpace ℝ (Ex d k)) (q : Po d) : fis (Phi d k e) q = ∑ s : Ex d k, (e s : ℂ) * (rfac s.1 : ℝ) * q.coeff s.1 := by
  change fis (∑ s : Ex d k, monomial s.1 ((e s : ℝ) / (rfac s.1 : ℝ) : ℂ)) q = _
  rw [fis_sum_left]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fis_monomial, ← rfac_sq]
  have := rfac_ne s.1
  field_simp

theorem Phi_inner {k : ℕ} (e e' : EuclideanSpace ℝ (Ex d k)) : fis (Phi d k e) (Phi d k e') = ((inner ℝ e e' : ℝ) : ℂ) := by
  rw [Phi_fis, PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Phi_coeff]
  have := rfac_ne s.1
  have h2 : (inner ℝ (e s) (e' s) : ℝ) = e' s * e s := rfl
  rw [h2]; push_cast
  field_simp

theorem Phi_surj {k : ℕ} {p : Po d} (hp : p.IsHomogeneous k) (hr : RealPoly p) : ∃ e, Phi d k e = p := by
  refine ⟨WithLp.toLp 2 fun s => (p.coeff s.1).re * rfac s.1, ?_⟩
  ext s
  by_cases h : s.degree = k
  · have h1 := Phi_coeff (WithLp.toLp 2 fun s : Ex d k => (p.coeff s.1).re * rfac s.1) ⟨s, mem_expo.2 h.le, h⟩
    rw [h1]
    have h2 := rfac_ne s
    simp only [PiLp.toLp_apply]
    push_cast
    rw [mul_div_cancel_right₀ _ h2]
    exact Complex.ext (by simp) (by simp [hr s])
  · rw [(Phi_homog _).coeff_eq_zero h, hp.coeff_eq_zero h]

/-- Complex conjugation of the coefficients. -/
noncomputable def cj : Po d →+* Po d := map (starRingEnd ℂ)

theorem cj_coeff (p : Po d) (s : Fin d →₀ ℕ) : (cj p).coeff s = (starRingEnd ℂ) (p.coeff s) := coeff_map _ _ _

theorem cj_real {p : Po d} (h : RealPoly p) : cj p = p := by
  ext s; rw [cj_coeff]; exact Complex.conj_eq_iff_im.2 (h s)

theorem cj_jac {F : Po d} (h : RealPoly F) {q : Po d} (hq : q ∈ jac F) : cj q ∈ jac F := by
  have h1 : (jac F).map cj ≤ jac F := by
    unfold jac
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have : cj (grad F i) = grad F i := by
      unfold grad cj; rw [← pderiv_map]; exact congrArg _ (cj_real h)
    rw [this]; exact Ideal.subset_span ⟨i, rfl⟩
  exact h1 (Ideal.mem_map_of_mem _ hq)

theorem re_im (p : Po d) : ∃ a b : Po d, RealPoly a ∧ RealPoly b ∧ p = a + C Complex.I * b ∧ a = C (1 / 2 : ℂ) * (p + cj p) ∧
    b = C (-Complex.I / 2) * (p - cj p) := by
  refine ⟨_, _, ?_, ?_, ?_, rfl, rfl⟩
  · intro s
    rw [coeff_C_mul, co_add, cj_coeff, Complex.add_conj]
    simp
  · intro s
    rw [coeff_C_mul, show (p - cj p).coeff s = p.coeff s - (cj p).coeff s from rfl, cj_coeff, Complex.sub_conj]
    simp
  · have h1 : (C Complex.I * C (-Complex.I / 2) : Po d) = C (1 / 2) := by
      rw [← C_mul]; congr 1; linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
    have h2 : (C (1 / 2) + C (1 / 2) : Po d) = 1 := by rw [← C_add, ← C_1]; norm_num
    linear_combination (-p) * h2 - (p - cj p) * h1

theorem cj_homog {k : ℕ} {p : Po d} (hp : p.IsHomogeneous k) : (cj p).IsHomogeneous k := hp.map _

/-- The coordinates of the degree `k` part of the real Jacobian ideal. -/
noncomputable def Kk (F : Po d) (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Ex d k)) := ((jac F).restrictScalars ℝ).comap (Phi d k)

theorem orth_jac {F : Po d} {t : ℕ} (hh : F.IsHomogeneous (t + 1)) (hF : RealPoly F) {k : ℕ} {e : EuclideanSpace ℝ (Ex d k)} (he : e ∈ (Kk F k)ᗮ) :
    ∀ q ∈ jac F, fis (Phi d k e) q = 0 := by
  intro q hq
  let r := homogeneousComponent k q
  have hr : r ∈ jac F := jac_homog hh k q hq
  have hrh : r.IsHomogeneous k := homogeneousComponent_isHomogeneous k q
  have h1 : fis (Phi d k e) q = fis (Phi d k e) r := by
    rw [Phi_fis, Phi_fis]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coeff_homogeneousComponent, ite_eq_left s.2.2]
  obtain ⟨a, b, ha, hb, h2, h3, h4⟩ := re_im r
  have haj : a ∈ jac F := by rw [h3]; exact Ideal.mul_mem_left _ _ (add_mem hr (cj_jac hF hr))
  have hbj : b ∈ jac F := by rw [h4]; exact Ideal.mul_mem_left _ _ (sub_mem hr (cj_jac hF hr))
  have hah : a.IsHomogeneous k := by rw [h3]; simpa using (isHomogeneous_C (Fin d) (1 / 2 : ℂ)).mul (hrh.add (cj_homog hrh))
  have hbh : b.IsHomogeneous k := by rw [h4]; simpa using (isHomogeneous_C (Fin d) (-Complex.I / 2 : ℂ)).mul (hrh.sub (cj_homog hrh))
  obtain ⟨ea, h5⟩ := Phi_surj hah ha
  obtain ⟨eb, h6⟩ := Phi_surj hbh hb
  have h7 : inner ℝ ea e = (0 : ℝ) := he ea (show Phi d k ea ∈ jac F by rw [h5]; exact haj)
  have h8 : inner ℝ eb e = (0 : ℝ) := he eb (show Phi d k eb ∈ jac F by rw [h6]; exact hbj)
  rw [h1, h2, fis_add_right, fis_C_right, ← h5, ← h6, Phi_inner, Phi_inner, real_inner_comm, h7, real_inner_comm, h8]
  simp

theorem fis_diff {k l : ℕ} (h : k ≠ l) (e : EuclideanSpace ℝ (Ex d k)) (e' : EuclideanSpace ℝ (Ex d l)) : fis (Phi d k e) (Phi d l e') = 0 := by
  rw [Phi_fis]
  exact Finset.sum_eq_zero fun s _ => by rw [(Phi_homog e').coeff_eq_zero (fun h1 => h (s.2.2.symm.trans h1)), mul_zero]

/-- The index set of the basis: the degrees below `N`, and an orthonormal basis of the complement in each degree. -/
abbrev Kix (F : Po d) (N : ℕ) : Type := Σ k : Fin N, Fin (Module.finrank ℝ (Kk F k.1)ᗮ)

noncomputable def Pfam (F : Po d) (N : ℕ) (x : Kix F N) : Po d := Phi d x.1.1 (stdOrthonormalBasis ℝ (Kk F x.1.1)ᗮ x.2 : EuclideanSpace ℝ (Ex d x.1.1))

open Classical in
theorem Pfam_fischer {F : Po d} {t : ℕ} (hh : F.IsHomogeneous (t + 1)) (hF : RealPoly F) (N : ℕ) : FischerBasis F (Pfam F N) := by
  refine ⟨fun x => Phi_real _, fun x => ⟨_, Phi_homog _⟩, ?_, fun x => orth_jac hh hF (Subtype.mem _)⟩
  rintro ⟨k, i⟩ ⟨l, j⟩
  by_cases h : k = l
  · subst h
    unfold Pfam
    simp only
    rw [Phi_inner]
    have h1 := (orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ (Kk F k.1)ᗮ).orthonormal) i j
    rw [Submodule.coe_inner] at h1
    rw [h1]
    by_cases h2 : i = j
    · subst h2; simp
    · rw [ite_eq_right h2, ite_eq_right (fun h3 => h2 (by simpa using h3))]; simp
  · unfold Pfam
    rw [fis_diff (fun h1 => h (Fin.ext h1)), ite_eq_right (fun h3 => h (congrArg Sigma.fst h3))]

theorem Pfam_span {F : Po d} {N : ℕ} (hN : ∀ k, N ≤ k → ∀ p : Po d, p.IsHomogeneous k → p ∈ jac F) (q : Po d) :
    Ideal.Quotient.mk (jac F) q ∈ Submodule.span ℂ (Set.range fun x => Ideal.Quotient.mk (jac F) (Pfam F N x)) := by
  classical
  have hreal : ∀ k (r : Po d), r.IsHomogeneous k → RealPoly r → Ideal.Quotient.mk (jac F) r ∈ Submodule.span ℂ (Set.range fun x => Ideal.Quotient.mk (jac F) (Pfam F N x)) := by
    intro k r hr hrr
    by_cases hk : N ≤ k
    · rw [Ideal.Quotient.eq_zero_iff_mem.2 (hN k hk r hr)]; exact Submodule.zero_mem _
    · obtain ⟨e, rfl⟩ := Phi_surj hr hrr
      obtain ⟨y, hy, z, hz, hyz⟩ := (Kk F k).exists_add_mem_mem_orthogonal e
      rw [hyz, map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.2 (show Phi d k y ∈ jac F from hy), zero_add]
      let b := stdOrthonormalBasis ℝ (Kk F k)ᗮ
      have h1 : z = ∑ i, (b.repr ⟨z, hz⟩ i) • (b i : EuclideanSpace ℝ (Ex d k)) := by
        have h2 := congrArg (Submodule.subtype _) (b.sum_repr ⟨z, hz⟩)
        rw [map_sum] at h2
        exact h2.symm
      rw [h1, map_sum, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have h3 : Phi d k (b.repr ⟨z, hz⟩ i • (b i : EuclideanSpace ℝ (Ex d k))) = C ((b.repr ⟨z, hz⟩ i : ℝ) : ℂ) * Pfam F N ⟨⟨k, not_le.1 hk⟩, i⟩ := by
        rw [map_smul]
        ext s
        rw [coeff_C_mul]
        change (b.repr ⟨z, hz⟩ i : ℝ) • ((Phi d k (b i : EuclideanSpace ℝ (Ex d k))).coeff s : ℂ) = _
        rw [Complex.real_smul]; rfl
      rw [h3, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (f := fun x => Ideal.Quotient.mk (jac F) (Pfam F N x)) (⟨⟨k, not_le.1 hk⟩, i⟩ : Kix F N)))
  have h1 := sum_homogeneousComponent q
  rw [← h1, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hrh := homogeneousComponent_isHomogeneous k q
  obtain ⟨a, b, ha, hb, h2, h3, h4⟩ := re_im (homogeneousComponent k q)
  have hah : a.IsHomogeneous k := by rw [h3]; simpa using (isHomogeneous_C (Fin d) (1 / 2 : ℂ)).mul (hrh.add (cj_homog hrh))
  have hbh : b.IsHomogeneous k := by rw [h4]; simpa using (isHomogeneous_C (Fin d) (-Complex.I / 2 : ℂ)).mul (hrh.sub (cj_homog hrh))
  rw [h2, map_add, ← smul_eq_C_mul]
  exact Submodule.add_mem _ (hreal k a hah ha) (Submodule.smul_mem _ _ (hreal k b hbh hb))

/-- A real homogeneous orthonormal basis of the complement exists, for a real form. -/
theorem exists_fischer {F : Po d} {t : ℕ} (ht : 1 ≤ t) (hh : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) (hF : RealPoly F) :
    ∃ P : Fin (t ^ d) → Po d, FischerBasis F P := by
  classical
  obtain ⟨N, hN⟩ := high_mem (jac F) fun x hx => h0 x fun i => hx _ (Ideal.subset_span ⟨i, rfl⟩)
  have h1 := Pfam_fischer hh hF N
  have h2 : Fintype.card (Kix F N) = t ^ d := by
    rw [← jac_finrank ht hh h0]
    let b := Module.Basis.mk h1.indep (by
      rintro x -
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Pfam_span hN q)
    exact (Module.finrank_eq_card_basis b).symm
  let e : Fin (t ^ d) ≃ Kix F N := (Fintype.equivFinOfCardEq h2).symm
  refine ⟨fun i => Pfam F N (e i), fun i => h1.1 _, fun i => h1.2.1 _, fun i j => ?_, fun i => h1.2.2.2 _⟩
  rw [h1.2.2.1]
  simp only [e.injective.eq_iff]

end Exist

end N3LAST
end

section
/-! ## Module 17: the period map, its equivariance, and the period isomorphism for `d ≥ 2` relative to the algebraic de Rham theorem. -/

namespace N3LAST
open MvPolynomial FCKOSZ

/-- The affine level `F = 1`. -/
def Lev {d : ℕ} (F : Po d) : Set (Fin d → ℂ) := {x | eval x F = 1}

/-- The algebraic de Rham theorem in top degree for a smooth affine hypersurface `X = {F = 1}` in `ℂ^(k+1)`, `k ≥ 1`, with the period pairing
(Grothendieck; Clausen, Lecture 5, Theorem 1; with the theorem of de Rham): integration is well defined on homology and on regular `k`-forms modulo
exact regular forms, and it identifies the regular `k`-forms modulo exact regular forms with the dual of `H_k(X; ℂ)`. -/
def AlgebraicDeRham : Prop := ∀ (k : ℕ) (F : Po (k + 1)), 1 ≤ k → (∀ x ∈ Lev F, ∃ i, eval x (pderiv i F) ≠ 0) →
  (∀ U, ∀ Γ ∈ bdr (Lev F) k, perC U Γ = 0) ∧
  (∀ U, ExactOn F U ↔ ∀ Γ ∈ cyc (Lev F) k, perC U Γ = 0) ∧
  ∀ ℓ : RH (Lev F) k →ₗ[ℂ] ℂ, ∃ U, ∀ (Γ : Chn (Lev F) k) (h : Γ ∈ cyc (Lev F) k), ℓ (Submodule.Quotient.mk ⟨Γ, h⟩) = perC U Γ

theorem sq_equiv {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (Z B : Submodule ℂ V) (e : V →ₗ[ℂ] W)
    (hB : ∀ z ∈ B, e z = 0) (hi : ∀ z ∈ Z, e z = 0 → z ∈ B) (hs : ∀ φ : W →ₗ[ℂ] ℂ, (∀ z ∈ Z, φ (e z) = 0) → φ = 0) :
    ∃ T : SQ V Z B ≃ₗ[ℂ] W, ∀ (z : V) (hz : z ∈ Z), T (Submodule.Quotient.mk ⟨z, hz⟩) = e z := by
  let f : SQ V Z B →ₗ[ℂ] W := (B.submoduleOf Z).liftQ (e ∘ₗ Z.subtype) fun z hz => hB _ hz
  have hf : ∀ (z : V) (hz : z ∈ Z), f (Submodule.Quotient.mk ⟨z, hz⟩) = e z := fun z hz => rfl
  have h1 : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (hi z hz hx)
  have h2 : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    by_contra h
    obtain ⟨φ, hφ, hφ2⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    exact hφ (hs φ fun z hz => hφ2 ⟨Submodule.Quotient.mk ⟨z, hz⟩, rfl⟩)
  exact ⟨LinearEquiv.ofBijective f ⟨h1, h2⟩, hf⟩

/-- A class of a subquotient on which all functionals vanish is zero. -/
theorem sq_sep {V : Type} [AddCommGroup V] [Module ℂ V] (Z B : Submodule ℂ V) {z : V} (hz : z ∈ Z)
    (h : ∀ ℓ : SQ V Z B →ₗ[ℂ] ℂ, ℓ (Submodule.Quotient.mk ⟨z, hz⟩) = 0) : z ∈ B := by
  have h4 : (Submodule.Quotient.mk ⟨z, hz⟩ : SQ V Z B) = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ]; exact h
  exact (Submodule.Quotient.mk_eq_zero (B.submoduleOf Z)).1 h4

section Period
variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The period map of the print on chains: `Γ ↦ Σ_i (∫_Γ P_i ω) [P_i] ⊗ Ω`. -/
noncomputable def Tper (F : Po (k + 1)) (t : ℕ) (P : ι → Po (k + 1)) : Chn (Lev F) k →ₗ[ℂ] (Po (k + 1) ⧸ jac F) :=
  ∑ i, (perC (qom t (P i))).smulRight (Ideal.Quotient.mk (jac F) (P i))

theorem Tper_apply (F : Po (k + 1)) (t : ℕ) (P : ι → Po (k + 1)) (Γ : Chn (Lev F) k) :
    Tper F t P Γ = ∑ i, perC (qom t (P i)) Γ • Ideal.Quotient.mk (jac F) (P i) := by
  unfold Tper; rw [LinearMap.sum_apply]; rfl

/-- A polynomial orthogonal to the Jacobian ideal is the combination of the basis with its Fischer coefficients. -/
theorem FischerBasis.expand [Nonempty ι] {d : ℕ} {F : Po d} {P : ι → Po d} (h : FischerBasis F P) (hc : Fintype.card ι = Module.finrank ℂ (Po d ⧸ jac F))
    {q : Po d} (hq : ∀ j ∈ jac F, fis q j = 0) : q = ∑ i, C (fis (P i) q) * P i := by
  obtain ⟨c, hcs, j, hj, hcj⟩ := h.split hc q
  obtain ⟨a, rfl⟩ := span_mem.1 hcs
  have h1 : ∀ i, fis (P i) q = a i := fun i => by rw [hcj]; exact h.coef a j hj i
  have h2 : j = 0 := by
    refine fis_nondeg _ fun q' => ?_
    obtain ⟨c', hcs', j', hj', hcj'⟩ := h.split hc q'
    obtain ⟨a', rfl⟩ := span_mem.1 hcs'
    have h3 : j = q - ∑ i, C (a i) * P i := by rw [hcj]; ring
    have h4 : fis j j' = 0 := by
      have h5 := hq j' hj'
      rw [hcj, fis_add_left, fis_sum_left] at h5
      rwa [Finset.sum_eq_zero fun i _ => by rw [fis_C_left, h.2.2.2 i j' hj', mul_zero], zero_add] at h5
    rw [hcj', fis_add_right, h4, add_zero, fis_sum_right]
    exact Finset.sum_eq_zero fun i _ => by rw [fis_C_right, fis_comm, h.2.2.2 i j hj, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => by rw [h1 i]]
  conv_lhs => rw [hcj, h2, add_zero]

/-- The heart of the equivariance: the two sums of the print agree. -/
theorem swap_sum [Nonempty ι] {d : ℕ} {F : Po d} {P : ι → Po d} (h : FischerBasis F P) (hc : Fintype.card ι = Module.finrank ℂ (Po d ⧸ jac F))
    (M : Matrix (Fin d) (Fin d) ℂ) (h1 : ∀ q ∈ jac F, lsub M q ∈ jac F) (h2 : ∀ q ∈ jac F, lsub M.transpose q ∈ jac F) (π : Po d →ₗ[ℂ] ℂ) :
    ∑ i, π (lsub M (P i)) • Ideal.Quotient.mk (jac F) (P i) = ∑ i, π (P i) • Ideal.Quotient.mk (jac F) (lsub M.transpose (P i)) := by
  have e1 : ∀ i, lsub M (P i) = ∑ a, C (fis (P i) (lsub M.transpose (P a))) * P a := by
    intro i
    have h3 := h.expand hc (q := lsub M (P i)) fun j hj => by rw [fis_lsub]; exact h.2.2.2 i _ (h2 j hj)
    conv_lhs => rw [h3]
    exact Finset.sum_congr rfl fun a _ => by rw [fis_comm, fis_lsub]
  have e2 : ∀ a, lsub M.transpose (P a) = ∑ i, C (fis (P i) (lsub M.transpose (P a))) * P i := by
    intro a
    refine h.expand hc fun j hj => ?_
    rw [fis_lsub, Matrix.transpose_transpose]; exact h.2.2.2 a _ (h1 j hj)
  have e3 : ∀ i, π (lsub M (P i)) • Ideal.Quotient.mk (jac F) (P i) = ∑ a, (fis (P i) (lsub M.transpose (P a)) * π (P a)) • Ideal.Quotient.mk (jac F) (P i) := by
    intro i
    conv_lhs => rw [e1 i]
    rw [map_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have e4 : ∀ a, π (P a) • Ideal.Quotient.mk (jac F) (lsub M.transpose (P a)) = ∑ i, (fis (P i) (lsub M.transpose (P a)) * π (P a)) • Ideal.Quotient.mk (jac F) (P i) := by
    intro a
    conv_lhs => rw [e2 a]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (fis _ _), ← smul_smul, ← smul_eq_C_mul]; rfl
  rw [Finset.sum_congr rfl fun i _ => e3 i, Finset.sum_congr rfl fun a _ => e4 a, Finset.sum_comm]

end Period

/-! ### The action of `G × μ_D` on the homology of the level -/

section Action
variable {G : Type} [Group G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- `(w, μ)` acts on `ℂ^n` by `x ↦ μ w x`. -/
noncomputable def actM (ρ : G →* Matrix (Fin n) (Fin n) ℝ) {t : ℕ} (a : G × rootsOfUnity (t + 1) ℂ) : Matrix (Fin n) (Fin n) ℂ := ((a.2 : ℂˣ) : ℂ) • cm (ρ a.1)

theorem actM_one {t : ℕ} : actM ρ (1 : G × rootsOfUnity (t + 1) ℂ) = 1 := by
  unfold actM; rw [Prod.fst_one, map_one, cm_one, show ((((1 : G × rootsOfUnity (t + 1) ℂ).2 : ℂˣ)) : ℂ) = 1 from rfl, one_smul]

theorem actM_mul {t : ℕ} (a b : G × rootsOfUnity (t + 1) ℂ) : actM ρ (a * b) = actM ρ a * actM ρ b := by
  unfold actM
  rw [Prod.fst_mul, map_mul, cm_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1

theorem actM_lev {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (hh : F.IsHomogeneous (t + 1)) (a : G × rootsOfUnity (t + 1) ℂ) : ∀ x ∈ Lev F, (actM ρ a).mulVec x ∈ Lev F := by
  intro x hx
  change eval ((actM ρ a).mulVec x) F = 1
  unfold actM
  rw [Matrix.smul_mulVec, homog_scale hh, hF.eval_eq]
  have h1 : (((a.2 : ℂˣ) : ℂ)) ^ (t + 1) = 1 := (mem_rootsOfUnity' _ _).1 a.2.2
  rw [h1, one_mul]; exact hx

theorem push_one {d k : ℕ} {X : Set (Fin d → ℂ)} {M : Matrix (Fin d) (Fin d) ℂ} (hM : ∀ x ∈ X, M.mulVec x ∈ X) (h : M = 1) : pushC M hM k = LinearMap.id := by
  refine Finsupp.lhom_ext fun σ c => ?_
  rw [pushC_single, LinearMap.id_apply]
  congr 1
  apply Smp.ext
  funext b
  change M.mulVec (σ.toFun b) = σ.toFun b
  rw [h, Matrix.one_mulVec]

theorem push_mul {d k : ℕ} {X : Set (Fin d → ℂ)} {M N L : Matrix (Fin d) (Fin d) ℂ} (hM : ∀ x ∈ X, M.mulVec x ∈ X) (hN : ∀ x ∈ X, N.mulVec x ∈ X)
    (hL : ∀ x ∈ X, L.mulVec x ∈ X) (h : L = M * N) : pushC L hL k = pushC M hM k ∘ₗ pushC N hN k := by
  refine Finsupp.lhom_ext fun σ c => ?_
  rw [LinearMap.comp_apply, pushC_single, pushC_single, pushC_single]
  congr 1
  apply Smp.ext
  funext b
  change L.mulVec (σ.toFun b) = M.mulVec (N.mulVec (σ.toFun b))
  rw [h, Matrix.mulVec_mulVec]

/-- An endomorphism of a subquotient. -/
noncomputable def sqMap {V : Type} [AddCommGroup V] [Module ℂ V] (Z B : Submodule ℂ V) (f : V →ₗ[ℂ] V) (hZ : ∀ z ∈ Z, f z ∈ Z) (hB : ∀ z ∈ B, f z ∈ B) :
    SQ V Z B →ₗ[ℂ] SQ V Z B := (B.submoduleOf Z).mapQ (B.submoduleOf Z) (f.restrict hZ) fun z hz => hB _ hz

theorem sqMap_mk {V : Type} [AddCommGroup V] [Module ℂ V] (Z B : Submodule ℂ V) (f : V →ₗ[ℂ] V) (hZ : ∀ z ∈ Z, f z ∈ Z) (hB : ∀ z ∈ B, f z ∈ B) (z : V) (hz : z ∈ Z) :
    sqMap Z B f hZ hB (Submodule.Quotient.mk ⟨z, hz⟩) = Submodule.Quotient.mk ⟨f z, hZ z hz⟩ := rfl

/-- The representation of `G × μ_D` on the reduced homology of the level `F = 1`. -/
noncomputable def HRep {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (hh : F.IsHomogeneous (t + 1)) (k : ℕ) :
    Representation ℂ (G × rootsOfUnity (t + 1) ℂ) (RH (Lev F) k) where
  toFun a := sqMap _ _ (pushC (actM ρ a) (actM_lev hF hh a) k) (fun _ h => push_cyc _ _ k h) (fun _ h => push_bdr _ _ h)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [sqMap_mk]
    exact congrArg _ (Subtype.ext (LinearMap.congr_fun (push_one _ actM_one) z))
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Module.End.mul_apply, sqMap_mk, sqMap_mk, sqMap_mk]
    exact congrArg _ (Subtype.ext (LinearMap.congr_fun (push_mul _ _ _ (actM_mul a b)) z))

theorem HRep_mk {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (hh : F.IsHomogeneous (t + 1)) (k : ℕ) (a : G × rootsOfUnity (t + 1) ℂ) (Γ : Chn (Lev F) k)
    (h : Γ ∈ cyc (Lev F) k) : HRep hF hh k a (Submodule.Quotient.mk ⟨Γ, h⟩) =
      Submodule.Quotient.mk ⟨pushC (actM ρ a) (actM_lev hF hh a) k Γ, push_cyc _ _ k h⟩ := rfl

end Action

section Equi
variable {G : Type} [Group G] {k : ℕ} {ρ : G →* Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem orth_inv (h : Orth ρ) (g : G) : ρ g⁻¹ = (ρ g).transpose := by
  have h1 : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  calc ρ g⁻¹ = ρ g⁻¹ * (ρ g * (ρ g).transpose) := by rw [h g, Matrix.mul_one]
    _ = (ρ g).transpose := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem det_real (h : Orth ρ) (w : G) : (cm (ρ w⁻¹)).det = (cm (ρ w)).det := by
  rw [orth_inv h, cm_transpose, Matrix.det_transpose]

theorem Tper_equiv (h : Orth ρ) {F : Po (k + 1)} (hF : InvPoly ρ F) {t : ℕ} (hh : F.IsHomogeneous (t + 1)) {P : ι → Po (k + 1)} (hP : FischerBasis F P)
    (hc : Fintype.card ι = Module.finrank ℂ (Po (k + 1) ⧸ jac F)) (a : G × rootsOfUnity (t + 1) ℂ) (Γ : Chn (Lev F) k) :
    Tper F t P (pushC (actM ρ a) (actM_lev hF hh a) k Γ) = JRep h hF hh a (Tper F t P Γ) := by
  have hμ : ((a.2 : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hd : (actM ρ a).det = ((a.2 : ℂˣ) : ℂ) ^ (k + 1) * (cm (ρ a.1)).det := by unfold actM; rw [Matrix.det_smul, Fintype.card_fin]
  have hdet : (cm (ρ a.1)).det * (cm (ρ a.1)).det = 1 := by
    have h1 := congrArg Matrix.det (h.mul_transpose a.1)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  have hu : IsUnit (actM ρ a).det := by
    rw [hd]; exact (mul_ne_zero (pow_ne_zero _ hμ) fun h0 => by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet).isUnit
  have hT : (actM ρ a).transpose = ((a.2 : ℂˣ) : ℂ) • cm (ρ a.1⁻¹) := by unfold actM; rw [Matrix.transpose_smul, ← cm_transpose, ← orth_inv h]
  have hj : jScal ρ a.1 ((a.2 : ℂˣ) : ℂ) = (actM ρ a).det := by rw [hd]; unfold jScal; rw [det_real h]
  have s1 : ∀ q ∈ jac F, lsub (actM ρ a) q ∈ jac F := fun q hq => by
    have h1 := jac_stable h hF hh a.1⁻¹ ((a.2 : ℂˣ) : ℂ) hq
    rw [inv_inv] at h1; exact h1
  have s2 : ∀ q ∈ jac F, lsub (actM ρ a).transpose q ∈ jac F := fun q hq => by rw [hT]; exact jac_stable h hF hh a.1 _ hq
  rw [Tper_apply, Tper_apply, map_sum]
  have h2 : ∀ i, JRep h hF hh a (perC (qom t (P i)) Γ • Ideal.Quotient.mk (jac F) (P i)) =
      (actM ρ a).det • (perC (qom t (P i)) Γ • Ideal.Quotient.mk (jac F) (lsub (actM ρ a).transpose (P i))) := by
    intro i
    rw [map_smul, smul_comm, hT, ← hj]; rfl
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.smul_sum]
  have h3 := swap_sum hP hc (actM ρ a) s1 s2 (pq t Γ)
  simp only [pq_apply] at h3
  rw [← h3, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [perC_push _ _ hu, smul_smul]

end Equi

/-! ### The isomorphism -/

section Iso
variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem dual_zero {F : Po (k + 1)} {P : ι → Po (k + 1)} (hP : FischerBasis F P) (hc : Fintype.card ι = Module.finrank ℂ (Po (k + 1) ⧸ jac F))
    (φ : (Po (k + 1) ⧸ jac F) →ₗ[ℂ] ℂ) (h : ∑ i, C (φ (Ideal.Quotient.mk (jac F) (P i))) * P i = 0) : φ = 0 := by
  have h1 : ∀ j, φ (Ideal.Quotient.mk (jac F) (P j)) = 0 := fun j => by
    have h2 := hP.coef (fun i => φ (Ideal.Quotient.mk (jac F) (P i))) 0 (Submodule.zero_mem _) j
    rw [add_zero, h] at h2
    rw [← h2, show (0 : Po (k + 1)) = C 0 * P j by rw [C_0, zero_mul], fis_C_right, zero_mul]
  refine (hP.basis hc).ext fun i => ?_
  rw [LinearMap.zero_apply]
  simp only [FischerBasis.basis, coe_basisOfLinearIndependentOfCardEqFinrank]
  exact h1 i

theorem phi_T {F : Po (k + 1)} {t : ℕ} {P : ι → Po (k + 1)} (φ : (Po (k + 1) ⧸ jac F) →ₗ[ℂ] ℂ) (Γ : Chn (Lev F) k) :
    φ (Tper F t P Γ) = perC (qom t (∑ i, C (φ (Ideal.Quotient.mk (jac F) (P i))) * P i)) Γ := by
  rw [← pq_apply, map_sum, Tper_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_C_mul, map_smul, map_smul, pq_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem level_smooth {F : Po (k + 1)} {t : ℕ} (ht : 1 ≤ t) (hh : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) : ∀ x ∈ Lev F, ∃ i, eval x (pderiv i F) ≠ 0 := by
  intro x hx
  by_contra h
  push Not at h
  have h1 : x = 0 := h0 x h
  have h2 : eval x F = 1 := hx
  have h3 := homog_scale hh 0 (0 : Fin (k + 1) → ℂ)
  rw [smul_zero, zero_pow (Nat.succ_ne_zero t), zero_mul] at h3
  rw [h1, h3] at h2
  exact zero_ne_one h2

theorem Tper_bij (hdR : AlgebraicDeRham) (hk : 1 ≤ k) {F : Po (k + 1)} {t : ℕ} (ht : 1 ≤ t) (hh : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F))
    {P : ι → Po (k + 1)} (hP : FischerBasis F P) (hc : Fintype.card ι = Module.finrank ℂ (Po (k + 1) ⧸ jac F)) :
    ∃ T : RH (Lev F) k ≃ₗ[ℂ] (Po (k + 1) ⧸ jac F), ∀ (Γ : Chn (Lev F) k) (hΓ : Γ ∈ cyc (Lev F) k), T (Submodule.Quotient.mk ⟨Γ, hΓ⟩) = Tper F t P Γ := by
  obtain ⟨s1, s2, s3⟩ := hdR k F hk (level_smooth ht hh h0)
  refine sq_equiv _ _ (Tper F t P) (fun z hz => ?_) (fun z hz h1 => ?_) (fun φ hφ => ?_)
  · rw [Tper_apply]; exact Finset.sum_eq_zero fun i _ => by rw [s1 _ z hz, zero_smul]
  · -- all periods of `z` vanish
    have h2 : ∀ i, perC (qom t (P i)) z = 0 := by
      rw [Tper_apply] at h1
      exact Fintype.linearIndependent_iff.1 hP.indep _ h1
    have h3 : ∀ U, perC U z = 0 := by
      intro U
      obtain ⟨c, hcs, hc2⟩ := top_span (by omega) hh (Submodule.span ℂ (Set.range P)) hP.graded (hP.split hc) U
      obtain ⟨a, rfl⟩ := span_mem.1 hcs
      have h4 := (s2 _).1 hc2 z hz
      have h5 : perC (qom t (∑ i, C (a i) * P i)) z = 0 := by
        rw [← pq_apply, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [← smul_eq_C_mul, map_smul, pq_apply, h2, smul_zero]
      have h6 : U = fun i => (U i - qom t (∑ i, C (a i) * P i) i) + qom t (∑ i, C (a i) * P i) i := funext fun i => (sub_add_cancel _ _).symm
      rw [h6, perC_add, h4, h5, add_zero]
    refine sq_sep (cyc (Lev F) k) (bdr (Lev F) k) hz fun ℓ => ?_
    obtain ⟨U, hU⟩ := s3 ℓ
    rw [hU z hz, h3]
  · apply dual_zero hP hc φ
    refine top_indep (by omega) ht hh h0 (Submodule.span ℂ (Set.range P)) hP.graded hP.disj (span_mem.2 ⟨_, rfl⟩) ((s2 _).2 fun Γ hΓ => ?_)
    rw [← phi_T, hφ Γ hΓ]

end Iso

end N3LAST
end

section
/-! ## Module 18: the period isomorphism for `d = 1` (a level of `D` points), with no cited theorem. -/

namespace N3LAST
open MvPolynomial FCKOSZ MeasureTheory

theorem f1 (i : Fin (0 + 1)) : i = 0 := Fin.ext (by omega)

/-- The point of the `0`-simplex. -/
def pt0 : Smx 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

theorem smx0 (b : Smx 0) : b = pt0 := by
  apply Subtype.ext; funext j
  have h := b.2.2
  rw [Fin.sum_univ_one] at h
  rw [f1 j]; exact h

/-- The value of a `0`-simplex. -/
def Smp.val {d : ℕ} {X : Set (Fin d → ℂ)} (σ : Smp X 0) : Fin d → ℂ := σ.toFun pt0

theorem Smp.val_inj {d : ℕ} {X : Set (Fin d → ℂ)} {σ τ : Smp X 0} (h : σ.val = τ.val) : σ = τ := by
  apply Smp.ext; funext b; rw [smx0 b]; exact h

/-- The constant simplex. -/
def ptS {d : ℕ} {X : Set (Fin d → ℂ)} (x : Fin d → ℂ) (hx : x ∈ X) : Smp X 0 := ⟨fun _ => x, ⟨fun _ => x, contDiff_const, fun _ => rfl⟩, fun _ => hx⟩

theorem per_zero {X : Set (Fin (0 + 1) → ℂ)} (U : Fin (0 + 1) → Po (0 + 1)) (σ : Smp X 0) : per U σ = eval σ.val (U 0) := by
  have h1 : opS 0 = Set.univ := by ext s; simp [opS]
  unfold per
  rw [h1, Measure.restrict_univ, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ), integral_dirac]
  unfold dens
  rw [Matrix.det_fin_one, Matrix.of_apply, Fin.cons_zero]
  congr 2
  unfold Smp.par
  have h2 : bary (0 : Fin 0 → ℝ) ∈ Smx 0 := bary_mem (by rw [h1]; trivial)
  rw [dite_eq_left h2, smx0 ⟨_, h2⟩]; rfl

section One
variable {F : Po (0 + 1)} {t : ℕ}

theorem one_var (hh : F.IsHomogeneous (t + 1)) : ∃ a : ℂ, F = C a * X 0 ^ (t + 1) := by
  refine ⟨eval (fun _ => 1) F, poly_ext fun x => ?_⟩
  have h1 : x = x 0 • (fun _ => 1 : Fin (0 + 1) → ℂ) := by funext i; rw [f1 i]; simp
  conv_lhs => rw [h1]
  rw [homog_scale hh, map_mul, eval_C, map_pow, eval_X]; ring

theorem one_ne (ht : 1 ≤ t) (h0 : OnlyZero (grad F)) {a : ℂ} (ha : F = C a * X 0 ^ (t + 1)) : a ≠ 0 := by
  rintro rfl
  have h1 := h0 (fun _ => 1) fun i => by rw [ha, C_0, zero_mul]; simp [grad]
  exact one_ne_zero (congrFun h1 0)

/-- A smooth path in a finite level is constant, so there are no boundaries. -/
theorem bdr_zero (ht : 1 ≤ t) (hh : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) {z : Chn (Lev F) 0} (hz : z ∈ bdr (Lev F) 0) : z = 0 := by
  obtain ⟨a, ha⟩ := one_var hh
  have ha0 := one_ne ht h0 ha
  have hfin : (Lev F).Finite := by
    have h1 : (Lev F) ⊆ (fun c : ℂ => (fun _ => c : Fin (0 + 1) → ℂ)) '' {c | c ∈ (Polynomial.nthRoots (t + 1) a⁻¹).toFinset} := by
      intro x hx
      refine ⟨x 0, ?_, by funext i; rw [f1 i]⟩
      rw [Set.mem_ofPred_eq, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.succ_pos t)]
      have h2 : eval x F = 1 := hx
      rw [ha, map_mul, eval_C, map_pow, eval_X] at h2
      exact eq_inv_of_mul_eq_one_right h2
    exact ((Finset.finite_toSet _).image _).subset h1
  obtain ⟨Δ, rfl⟩ := hz
  have h2 : ∀ σ : Smp (Lev F) 1, σ.face 0 = σ.face 1 := by
    intro σ
    obtain ⟨g, hg, h⟩ := σ.smooth
    have hconv : Convex ℝ (Smx 1) := by
      intro x hx y hy α β hα hβ hαβ
      refine ⟨fun j => add_nonneg (mul_nonneg hα (hx.1 j)) (mul_nonneg hβ (hy.1 j)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2, hy.2, mul_one, mul_one, hαβ]
    have hmaps : Set.MapsTo g (Smx 1) (Lev F) := fun b hb => by rw [← h ⟨b, hb⟩]; exact σ.mem _
    have hne : (Lev F).Nonempty := ⟨_, σ.mem ⟨_, face_mem 0 pt0⟩⟩
    obtain ⟨y, -, hy⟩ := hconv.isPreconnected.eqOn_const_of_mapsTo hfin.isDiscrete hg.continuous.continuousOn hmaps hne
    apply Smp.ext; funext b
    change σ.toFun _ = σ.toFun _
    rw [h, h, hy (face_mem 0 b), hy (face_mem 1 b)]; rfl
  unfold bdy
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  beta_reduce
  rw [Fin.sum_univ_two, h2 σ]
  simp

theorem low_jac {j : ℕ} (hj : j < t) (hh : F.IsHomogeneous (t + 1)) {q : Po (0 + 1)} (hq : q ∈ jac F) : homogeneousComponent j q = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show q ∈ Ideal.span (Set.range (grad F)) from hq)
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [mul_comm]; exact comp_mul_low _ _ (grad_homog hh i) j hj

theorem high_jac (ht : 1 ≤ t) (h0 : OnlyZero (grad F)) (hh : F.IsHomogeneous (t + 1)) {j : ℕ} (hj : t ≤ j) {q : Po (0 + 1)} (hq : q.IsHomogeneous j) : q ∈ jac F := by
  obtain ⟨a, ha⟩ := one_var hh
  have ha0 := one_ne ht h0 ha
  have h1 : grad F 0 = C (a * ((t : ℂ) + 1)) * X 0 ^ t := by
    have e : (((t + 1 : ℕ) : Po (0 + 1))) = C ((t : ℂ) + 1) := by rw [← map_natCast (C : ℂ →+* Po (0 + 1))]; push_cast; rfl
    unfold grad
    rw [ha, pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel, e, C_mul]; ring
  have h2 : q = (C (eval (fun _ => 1) q / (a * ((t : ℂ) + 1))) * X 0 ^ (j - t)) * grad F 0 := by
    refine poly_ext fun x => ?_
    have h3 : x = x 0 • (fun _ => 1 : Fin (0 + 1) → ℂ) := by funext i; rw [f1 i]; simp
    conv_lhs => rw [h3]
    rw [homog_scale hq, h1]
    simp only [map_mul, eval_C, map_pow, eval_X]
    have h4 : x 0 ^ j = x 0 ^ (j - t) * x 0 ^ t := by rw [← pow_add]; congr 1; omega
    have h5 := t1_ne t
    rw [h4]; field_simp
  rw [h2]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem Tper_bij_one (ht : 1 ≤ t) (hh : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F))
    {P : ι → Po (0 + 1)} (hP : FischerBasis F P) (hc : Fintype.card ι = Module.finrank ℂ (Po (0 + 1) ⧸ jac F)) :
    ∃ T : RH (Lev F) 0 ≃ₗ[ℂ] (Po (0 + 1) ⧸ jac F), ∀ (Γ : Chn (Lev F) 0) (hΓ : Γ ∈ cyc (Lev F) 0), T (Submodule.Quotient.mk ⟨Γ, hΓ⟩) = Tper F t P Γ := by
  classical
  obtain ⟨a, ha⟩ := one_var hh
  have ha0 := one_ne ht h0 ha
  have hlev : ∀ x ∈ Lev F, a * x 0 ^ (t + 1) = 1 := fun x hx => by
    have h2 : eval x F = 1 := hx
    rwa [ha, map_mul, eval_C, map_pow, eval_X] at h2
  have hpq : ∀ (z : Chn (Lev F) 0) q, pq t z q = z.sum fun σ c => c * (1 / ((t : ℂ) + 1) * (eval σ.val q * σ.val 0)) := by
    intro z q
    rw [pq_apply, perC_apply]
    exact Finsupp.sum_congr fun σ _ => by rw [per_zero]; unfold qom; simp only [map_mul, eval_C, eval_X]
  refine sq_equiv _ _ (Tper F t P) (fun z hz => by rw [bdr_zero ht hh h0 hz, map_zero]) (fun z hz h1 => ?_) (fun φ hφ => ?_)
  · have h2 : ∀ i, pq t z (P i) = 0 := by
      rw [Tper_apply] at h1
      exact Fintype.linearIndependent_iff.1 hP.indep _ h1
    have h3 : ∀ q ∈ Submodule.span ℂ (Set.range P), pq t z q = 0 := by
      intro q hq
      obtain ⟨b, rfl⟩ := span_mem.1 hq
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← smul_eq_C_mul, map_smul, h2, smul_zero]
    have h4 : ∀ j, (z.sum fun σ c => c * σ.val 0 ^ j) = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hj
          have h5 : Finsupp.linearCombination ℂ (fun _ : Smp (Lev F) 0 => (1 : ℂ)) z = 0 := hz
          rw [Finsupp.linearCombination_apply] at h5
          simpa using h5
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          by_cases hi : i < t
          · have h5 : (X 0 ^ i : Po (0 + 1)) ∈ Submodule.span ℂ (Set.range P) := by
              obtain ⟨c, hcs, r, hr, hcr⟩ := hP.split hc (X 0 ^ i)
              have h6 : (X 0 ^ i : Po (0 + 1)).IsHomogeneous i := by simpa using (isHomogeneous_X ℂ (0 : Fin (0 + 1))).pow i
              have h7 : (X 0 ^ i : Po (0 + 1)) = homogeneousComponent i (X 0 ^ i) := ((homogeneousComponent_of_mem h6).trans (ite_eq_left rfl)).symm
              rw [h7, hcr, map_add, low_jac hi hh hr, add_zero]
              exact hP.graded c hcs i
            have h6 := h3 _ h5
            rw [hpq] at h6
            have h7 : (z.sum fun σ c => c * σ.val 0 ^ (i + 1)) = ((t : ℂ) + 1) * z.sum fun σ c => c * (1 / ((t : ℂ) + 1) * (eval σ.val (X 0 ^ i) * σ.val 0)) := by
              rw [Finsupp.mul_sum]
              refine Finsupp.sum_congr fun σ _ => ?_
              beta_reduce
              rw [map_pow, eval_X, pow_succ]
              linear_combination (-(z σ * (σ.val 0 ^ i * σ.val 0))) * (mul_one_div_cancel (t1_ne t))
            rw [h7, h6, mul_zero]
          · have h5 := ih (i - t) (by omega)
            have h6 : (z.sum fun σ c => c * σ.val 0 ^ (i + 1)) = a⁻¹ * z.sum fun σ c => c * σ.val 0 ^ (i - t) := by
              rw [Finsupp.mul_sum]
              refine Finsupp.sum_congr fun σ _ => ?_
              beta_reduce
              have h7 := hlev σ.val (σ.mem _)
              have h8 : σ.val 0 ^ (i + 1) = σ.val 0 ^ (i - t) * σ.val 0 ^ (t + 1) := by rw [← pow_add]; congr 1; omega
              rw [h8, eq_inv_of_mul_eq_one_right h7]; ring
            rw [h6, h5, mul_zero]
    have h5 : ∀ p : Polynomial ℂ, (z.sum fun σ c => c * p.eval (σ.val 0)) = 0 := by
      intro p
      have h6 : (z.sum fun σ c => c * p.eval (σ.val 0)) = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * z.sum fun σ c => c * σ.val 0 ^ j := by
        simp only [Finsupp.mul_sum]
        unfold Finsupp.sum
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        beta_reduce
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h6]
      exact Finset.sum_eq_zero fun j _ => by rw [h4, mul_zero]
    have h6 : z = 0 := by
      ext σ₀
      by_contra hne
      have hmem : σ₀ ∈ z.support := Finsupp.mem_support_iff.2 hne
      have h7 := h5 (∏ τ ∈ z.support.erase σ₀, (Polynomial.X - Polynomial.C (τ.val 0)))
      unfold Finsupp.sum at h7
      rw [Finset.sum_eq_single σ₀] at h7
      · beta_reduce at h7
        rw [Polynomial.eval_prod] at h7
        rcases mul_eq_zero.1 h7 with h8 | h8
        · exact hne h8
        · obtain ⟨τ, hτ, h9⟩ := Finset.prod_eq_zero_iff.1 h8
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h9
          refine (Finset.ne_of_mem_erase hτ) (Smp.val_inj (funext fun i => ?_))
          rw [f1 i]; exact h9.symm
      · intro τ hτ hne2
        beta_reduce
        rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne2, hτ⟩), mul_zero]
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      · exact fun h => absurd hmem h
    rw [h6]; exact Submodule.zero_mem _
  · apply dual_zero hP hc φ
    set c : Po (0 + 1) := ∑ i, C (φ (Ideal.Quotient.mk (jac F) (P i))) * P i with hcdef
    have hcs : c ∈ Submodule.span ℂ (Set.range P) := span_mem.2 ⟨_, rfl⟩
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (a⁻¹) (Nat.succ_pos t)
    have hα0 : α ≠ 0 := by rintro rfl; rw [zero_pow (Nat.succ_ne_zero t)] at hα; exact inv_ne_zero ha0 hα.symm
    let v : rootsOfUnity (t + 1) ℂ → Fin (0 + 1) → ℂ := fun ζ _ => α * ((ζ : ℂˣ) : ℂ)
    have hv : ∀ ζ, v ζ ∈ Lev F := fun ζ => by
      change eval (v ζ) F = 1
      have h1 : (((ζ : ℂˣ) : ℂ)) ^ (t + 1) = 1 := (mem_rootsOfUnity' _ _).1 ζ.2
      rw [ha, map_mul, eval_C, map_pow, eval_X, mul_pow, h1, mul_one, show α ^ (t + 1) = a⁻¹ from hα, mul_inv_cancel₀ ha0]
    let κ : ℂ := eval (v 1) c * v 1 0
    have h1 : ∀ ζ, eval (v ζ) c * v ζ 0 = κ := by
      intro ζ
      let z : Chn (Lev F) 0 := Finsupp.single (ptS (v ζ) (hv ζ)) 1 - Finsupp.single (ptS (v 1) (hv 1)) 1
      have hz : z ∈ cyc (Lev F) 0 := by
        change Finsupp.linearCombination ℂ (fun _ : Smp (Lev F) 0 => (1 : ℂ)) z = 0
        rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, sub_self]
      have h2 := hφ z hz
      rw [phi_T, ← pq_apply, ← LinearMap.map_zero (pq t (0 : Chn (Lev F) 0))] at h2
      have h3 : pq t z c = 1 / ((t : ℂ) + 1) * (eval (v ζ) c * v ζ 0 - κ) := by
        have h4 : ∀ (x : Fin (0 + 1) → ℂ) (hx : x ∈ Lev F), perC (qom t c) (Finsupp.single (ptS x hx) (1 : ℂ)) = 1 / ((t : ℂ) + 1) * (eval x c * x 0) := by
          intro x hx
          unfold perC
          rw [Finsupp.linearCombination_single, one_smul, per_zero]
          unfold qom; simp only [map_mul, eval_C, eval_X]; rfl
        rw [pq_apply, map_sub, h4, h4]; ring
      rw [map_zero, ← hcdef, h3] at h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (one_div_ne_zero (t1_ne t)))
    -- the degree of `c`
    have hdeg : c.totalDegree ≤ t - 1 := by
      rw [td_le]
      intro s hs
      by_contra hlt
      have h2 : homogeneousComponent s.degree c = 0 :=
        hP.disj _ (hP.graded c hcs _) (high_jac ht h0 hh (by omega) (homogeneousComponent_isHomogeneous _ c))
      have h3 := congrArg (fun q : Po (0 + 1) => q.coeff s) h2
      beta_reduce at h3
      rw [coeff_homogeneousComponent, ite_eq_left rfl] at h3
      exact mem_support_iff.1 hs h3
    let f : Polynomial ℂ := lineP (0 : Fin (0 + 1) → ℂ) (fun _ => 1) (c * X 0) - Polynomial.C κ
    have hfe : ∀ w : ℂ, f.eval w = eval (fun _ => w) c * w - κ := by
      intro w
      have h2 : (0 : Fin (0 + 1) → ℂ) + w • (fun _ => 1) = fun _ => w := by funext i; simp
      simp only [f]
      rw [Polynomial.eval_sub, eval_lineP, Polynomial.eval_C, h2, map_mul, eval_X]
    haveI : Fintype (rootsOfUnity (t + 1) ℂ) := Fintype.ofFinite _
    have hf : f = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (f := fun ζ : rootsOfUnity (t + 1) ℂ => α * ((ζ : ℂˣ) : ℂ)) ?_ ?_ ?_
      · intro ζ ξ h
        exact Subtype.ext (Units.ext (mul_left_cancel₀ hα0 h))
      · intro ζ; rw [hfe]; exact sub_eq_zero.2 (h1 ζ)
      · rw [← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]
        refine lt_of_le_of_lt (Polynomial.natDegree_sub_C (a := κ)).le (Nat.lt_succ_of_le ?_)
        have h2 : (c * X 0).totalDegree ≤ t := by
          refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_X]; omega
        have h3 := MvPolynomial.aeval_natDegree_le (c * X 0) h2 (fun j : Fin (0 + 1) => Polynomial.C ((0 : Fin (0 + 1) → ℂ) j) + Polynomial.C ((fun _ => 1 : Fin (0 + 1) → ℂ) j) * Polynomial.X)
          (n := 1) (fun i => by compute_degree)
        rw [mul_one] at h3; exact h3
    have hκ : κ = 0 := by
      have h2 := hfe 0
      rw [hf, Polynomial.eval_zero, mul_zero, zero_sub] at h2
      exact neg_eq_zero.1 h2.symm
    have h2 : c * X 0 = 0 := by
      refine poly_ext fun x => ?_
      have h3 := hfe (x 0)
      rw [hf, Polynomial.eval_zero, hκ, sub_zero] at h3
      have h4 : (fun _ => x 0 : Fin (0 + 1) → ℂ) = x := by funext i; rw [f1 i]
      rw [h4] at h3
      rw [map_mul, eval_X, map_zero, ← h3]
    exact (mul_eq_zero.1 h2).resolve_right (X_ne_zero 0)

end One

end N3LAST
end

section
/-! ## Module 19: Theorem 23.1 for one orthogonal representation and for each flat; real invariants from the cited singular polynomials. -/

namespace N3LAST
open MvPolynomial FCKOSZ
open scoped TensorProduct

/-! ### The period isomorphism in all dimensions -/

section All
variable {G : Type} [Group G] {k : ℕ} {ρ : G →* Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}

theorem period_iso (hdR : AlgebraicDeRham) (h : Orth ρ) {F : Po (k + 1)} (hF : InvPoly ρ F) {t : ℕ} (ht : 1 ≤ t) (hh : F.IsHomogeneous (t + 1))
    (h0 : OnlyZero (grad F)) (P : Fin (t ^ (k + 1)) → Po (k + 1)) (hP : FischerBasis F P) :
    ∃ T : RH (Lev F) k ≃ₗ[ℂ] (Po (k + 1) ⧸ jac F),
      (∀ (Γ : Chn (Lev F) k) (hΓ : Γ ∈ cyc (Lev F) k), T (Submodule.Quotient.mk ⟨Γ, hΓ⟩) = ∑ i, perC (qom t (P i)) Γ • Ideal.Quotient.mk (jac F) (P i)) ∧
      ∀ a x, T (HRep hF hh k a x) = JRep h hF hh a (T x) := by
  have hc : Fintype.card (Fin (t ^ (k + 1))) = Module.finrank ℂ (Po (k + 1) ⧸ jac F) := by rw [Fintype.card_fin, jac_finrank ht hh h0]
  haveI : Nonempty (Fin (t ^ (k + 1))) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨T, hT⟩ : ∃ T : RH (Lev F) k ≃ₗ[ℂ] (Po (k + 1) ⧸ jac F),
      ∀ (Γ : Chn (Lev F) k) (hΓ : Γ ∈ cyc (Lev F) k), T (Submodule.Quotient.mk ⟨Γ, hΓ⟩) = Tper F t P Γ := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact Tper_bij_one ht hh h0 hP hc
    · exact Tper_bij hdR hk ht hh h0 hP hc
  refine ⟨T, fun Γ hΓ => by rw [hT, Tper_apply], fun a x => ?_⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [HRep_mk, hT, hT, Tper_equiv h hF hh hP hc]

end All

/-! ### Restriction of a real form to a flat -/

theorem real_C {d : ℕ} {c : ℂ} (hc : c.im = 0) : RealPoly (C c : Po d) := by
  classical
  intro s
  rw [coeff_C]; split_ifs
  · exact hc
  · rfl

theorem real_cj {d : ℕ} {p : Po d} (h : cj p = p) : RealPoly p := fun s => by
  have h1 := congrArg (fun q : Po d => q.coeff s) h
  beta_reduce at h1
  rw [cj_coeff] at h1
  exact Complex.conj_eq_iff_im.1 h1

theorem cj_lsub {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (p : Po n) : cj (lsub (cm B) p) = lsub (cm B) (cj p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    unfold cj
    rw [show lsub (cm B) (C a) = C a from (lsub (cm B)).commutes a, map_C, map_C]
    exact ((lsub (cm B)).commutes _).symm
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    have h1 : cj (X i : Po n) = X i := by unfold cj; exact map_X _ _
    rw [h1, lsub_X, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    unfold cj
    rw [map_X, map_C]
    congr 2
    exact Complex.conj_ofReal _

theorem real_restr {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) {f : Po n} (hf : RealPoly f) : RealPoly (lsub (cm B) f) :=
  real_cj (by rw [cj_lsub, cj_real hf])

/-! ### The determinant twist -/

section Twist
variable {G : Type} [Group G] {n : ℕ}

/-- The one-dimensional representation `det` of `G × μ_D`. -/
noncomputable def detRep (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (t : ℕ) : Representation ℂ (G × rootsOfUnity (t + 1) ℂ) ℂ where
  toFun a := (((ρ a.1).det : ℝ) : ℂ) • LinearMap.id
  map_one' := by rw [Prod.fst_one, map_one, Matrix.det_one, Complex.ofReal_one, one_smul]; rfl
  map_mul' a b := by
    rw [Prod.fst_mul, map_mul, Matrix.det_mul]
    apply LinearMap.ext_ring
    rw [Module.End.mul_apply]
    simp [mul_assoc]

theorem twist_trace [Finite G] {ρ : G →* Matrix (Fin n) (Fin n) ℝ} (h : Orth ρ) {F : Po n} (hF : InvPoly ρ F) {t : ℕ} (ht : 1 ≤ t) (hh : F.IsHomogeneous (t + 1))
    (h0 : OnlyZero (grad F)) (w : G) (μ : rootsOfUnity (t + 1) ℂ) :
    LinearMap.trace ℂ _ ((detRep ρ t).tprod (JRep h hF hh) (w, μ)) = (((ρ w).det : ℝ) : ℂ) *
      ((-1) ^ n * (-(t : ℂ)) ^ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (cm (ρ w) - ((μ : ℂˣ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))))) := by
  haveI := jac_finite h hF ht hh h0
  rw [Representation.tprod_apply, LinearMap.trace_tensorProduct', JRep_trace h hF ht hh h0]
  congr 1
  change LinearMap.trace ℂ ℂ ((((ρ w).det : ℝ) : ℂ) • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

end Twist

/-! ### Real invariants from the singular polynomials -/

section Real
variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- Complex conjugation of the coordinates. -/
def cjv (x : Fin n → ℂ) : Fin n → ℂ := fun i => (starRingEnd ℂ) (x i)

theorem eval_cj (p : Po n) (x : Fin n → ℂ) : eval x (cj p) = (starRingEnd ℂ) (eval (cjv x) p) := by
  unfold cj
  rw [eval_map]
  have h1 := eval₂_comp_left (starRingEnd ℂ) (RingHom.id ℂ) (cjv x) p
  have h2 : eval (cjv x) p = eval₂ (RingHom.id ℂ) (cjv x) p := rfl
  rw [h2, h1, RingHom.comp_id]
  congr 1
  funext i; exact (Complex.conj_conj _).symm

theorem cdot_cjv (a : Fin n → ℝ) (x : Fin n → ℂ) : cdot a (cjv x) = (starRingEnd ℂ) (cdot a x) := by
  unfold cdot cjv; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_ofReal]

theorem mulVec_cjv {m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℂ) : (cm M).mulVec (cjv x) = cjv ((cm M).mulVec x) := by
  funext i
  unfold cjv
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; congr 1; exact (Complex.conj_ofReal _).symm

theorem singular_cj {c : ℝ} {q : Po n} (h : Singular ρ (c : ℂ) q) : Singular ρ (c : ℂ) (cj q) := by
  intro x u hx
  have h1 := h (cjv x) (cjv u) fun s hs h0 => hx s hs (by rw [cdot_cjv] at h0; exact (map_eq_zero _).1 h0)
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [map_sum, map_mul, Complex.conj_ofReal, map_sum] at h2
  convert h2 using 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    congr 1
    · exact (Complex.conj_conj _).symm
    · rw [← eval_cj]; unfold cj; rw [← pderiv_map]
  · congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_div₀, map_sub, cdot_cjv, cdot_cjv, Complex.conj_conj, Complex.conj_conj, ← eval_cj, mulVec_cjv, ← eval_cj]

theorem singular_comb {c : ℂ} {p q : Po n} (hp : Singular ρ c p) (hq : Singular ρ c q) (a b : ℂ) : Singular ρ c (C a * p + C b * q) := by
  intro x u hx
  have h1 := hp x u hx
  have h2 := hq x u hx
  have e1 : ∑ j, u j * eval x (pderiv j (C a * p + C b * q)) = a * ∑ j, u j * eval x (pderiv j p) + b * ∑ j, u j * eval x (pderiv j q) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, pderiv_C_mul, pderiv_C_mul, map_add, map_mul, map_mul, eval_C, eval_C]; ring
  rw [e1, h1, h2, mul_left_comm a, mul_left_comm b, ← mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_add, map_mul, eval_C]; ring

theorem inv_cj {p : Po n} (hp : InvPoly ρ p) : InvPoly ρ (cj p) := fun g => by
  rw [pact_eq, ← cj_lsub, ← pact_eq, hp g]

theorem inv_comb {p q : Po n} (hp : InvPoly ρ p) (hq : InvPoly ρ q) (a b : ℂ) : InvPoly ρ (C a * p + C b * q) := fun g => by
  have hC : ∀ c : ℂ, pact ρ g (C c) = C c := fun c => (pact ρ g).commutes c
  rw [map_add, map_mul, map_mul, hC, hC, hp g, hq g]

/-- The form of Theorem 27.2 can be chosen with real coefficients. -/
theorem sharp_exists_real (hr : ReflRep ρ) {h₀ : ℕ} (hh : h₀ * n = 2 * (refs ρ).card) (hFS : FeiginSilantyev ρ h₀) {t : ℕ} (hc : t.Coprime h₀)
    (hb : IsBasicDegree ρ (1 + t % h₀)) : ∃ f : Po n, RealPoly f ∧ InvPoly ρ f ∧ f.IsHomogeneous (t + 1) ∧ OnlyZero (grad f) ∧
      ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j f) := by
  obtain ⟨p, hp, hph, hp0, hs⟩ := sharp_exists hr hh hFS hc hb
  have h2 := two_le hr hh
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; rw [Nat.coprime_zero_left] at hc; omega
    · exact h
  have hn : 0 < n := hr.pos
  obtain ⟨a, b, ha, hb', h3, h4, h5⟩ := re_im p
  have hcj : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j (cj p)) := fun j => by
    have h6 : pderiv j (cj p) = cj (pderiv j p) := by unfold cj; rw [pderiv_map]
    have h7 : (((t : ℝ) / h₀ : ℝ) : ℂ) = (t : ℂ) / h₀ := by push_cast; rfl
    rw [h6, ← h7]; exact singular_cj (by rw [h7]; exact hs j)
  have key : ∀ α β : ℂ, ∀ q : Po n, q = C α * p + C β * cj p → (∃ i, grad q i ≠ 0) → RealPoly q → ∃ f : Po n, RealPoly f ∧ InvPoly ρ f ∧ f.IsHomogeneous (t + 1) ∧
      OnlyZero (grad f) ∧ ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j f) := by
    intro α β q hq hne hreal
    have hinv : InvPoly ρ q := by rw [hq]; exact inv_comb hp (inv_cj hp) α β
    have hsing : ∀ j, Singular ρ ((t : ℂ) / h₀) (pderiv j q) := fun j => by
      rw [hq, map_add, pderiv_C_mul, pderiv_C_mul]; exact singular_comb (hs j) (hcj j) α β
    refine ⟨q, hreal, hinv, ?_, fs_isolated hr hh ht hc hinv hsing hne, hsing⟩
    rw [hq, ← smul_eq_C_mul, ← smul_eq_C_mul]
    exact (homogeneousSubmodule (Fin n) ℂ (t + 1)).add_mem ((homogeneousSubmodule (Fin n) ℂ (t + 1)).smul_mem α hph)
      ((homogeneousSubmodule (Fin n) ℂ (t + 1)).smul_mem β (cj_homog hph))
  by_cases hga : ∃ i, grad a i ≠ 0
  · exact key (1 / 2) (1 / 2) a (by rw [h4]; ring) hga ha
  · by_cases hgb : ∃ i, grad b i ≠ 0
    · exact key (-Complex.I / 2) (-(-Complex.I / 2)) b (by rw [h5, C_neg]; ring) hgb hb'
    · exfalso
      push Not at hga hgb
      have h6 := hp0 (fun _ => 1) fun i => by
        have : grad p i = 0 := by
          have e1 := hga i; have e2 := hgb i
          unfold grad at e1 e2 ⊢
          rw [h3, map_add, pderiv_C_mul, e1, e2, mul_zero, add_zero]
        rw [this, map_zero]
      exact one_ne_zero (congrFun h6 ⟨0, hn⟩)

end Real

end N3LAST
end

section
/-! ## Module 19b: the boundary of a boundary is zero, so the boundaries are cycles. -/

namespace N3LAST
section DD
variable {d : ℕ} {X : Set (Fin d → ℂ)}

theorem insert_swap {k : ℕ} (i : Fin (k + 3)) (j : Fin (k + 2)) (b : Fin (k + 1) → ℝ) :
    (Fin.insertNth (i.succAbove j) 0 (Fin.insertNth (j.predAbove i) 0 b : Fin (k + 2) → ℝ) : Fin (k + 3) → ℝ) = Fin.insertNth i 0 (Fin.insertNth j 0 b : Fin (k + 2) → ℝ) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove i m with h | ⟨l, h⟩
  · subst h
    rw [Fin.insertNth_apply_same]
    have h1 := Fin.succAbove_succAbove_predAbove m j
    have h2 := congrArg (Fin.insertNth (m.succAbove j) 0 (Fin.insertNth (j.predAbove m) 0 b : Fin (k + 2) → ℝ) : Fin (k + 3) → ℝ) h1.symm
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at h2
    exact h2
  · subst h
    rw [Fin.insertNth_apply_succAbove]
    rcases Fin.eq_self_or_eq_succAbove j l with h | ⟨r, h⟩
    · subst h
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · subst h
      rw [Fin.insertNth_apply_succAbove]
      conv_lhs => rw [← Fin.succAbove_succAbove_succAbove_predAbove]
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem face_face {k : ℕ} (σ : Smp X (k + 2)) (i : Fin (k + 3)) (j : Fin (k + 2)) :
    (σ.face (i.succAbove j)).face (j.predAbove i) = (σ.face i).face j := by
  apply Smp.ext
  funext b
  exact congrArg σ.toFun (Subtype.ext (insert_swap i j b.1))

/-- The boundary of a boundary is zero. -/
theorem bdy_bdy (k : ℕ) (Γ : Chn X (k + 2)) : bdy X k (bdy X (k + 1) Γ) = 0 := by
  have h1 : (bdy X k) ∘ₗ (bdy X (k + 1)) = 0 := by
    refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
    have h2 : ∀ (m : ℕ) (τ : Smp X (m + 1)) (c : ℂ), bdy X m (Finsupp.single τ c) = ∑ i : Fin (m + 2), Finsupp.single (τ.face i) (c * (-1 : ℂ) ^ (i : ℕ)) := fun m τ c => by
      unfold bdy
      rw [Finsupp.linearCombination_single, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_single, smul_eq_mul]
    rw [h2, map_sum]
    simp only [h2, one_mul]
    change _ = (0 : Chn X k)
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · rintro ⟨i, j⟩ -
      dsimp only
      rw [face_face, ← Finsupp.single_add, ← pow_add, ← pow_add, Fin.neg_one_pow_succAbove_add_predAbove, add_neg_cancel, Finsupp.single_zero]
    · rintro ⟨i, j⟩ - _ h
      exact Fin.succAbove_ne i j (congrArg Prod.fst h)
    · rintro ⟨i, j⟩ -
      dsimp only
      rw [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  exact LinearMap.congr_fun h1 Γ

/-- Each boundary is a (reduced) cycle. -/
theorem bdr_le_cyc : ∀ k : ℕ, bdr X k ≤ cyc X k
  | 0 => by
    rintro _ ⟨Γ, rfl⟩
    rw [cyc, LinearMap.mem_ker]
    have h1 : (Finsupp.linearCombination ℂ fun _ : Smp X 0 => (1 : ℂ)) ∘ₗ (bdy X 0) = 0 := by
      refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
      unfold bdy
      rw [Finsupp.linearCombination_single, map_smul, map_sum, Fin.sum_univ_two]
      simp
    exact LinearMap.congr_fun h1 Γ
  | k + 1 => by
    rintro _ ⟨Γ, rfl⟩
    exact LinearMap.mem_ker.2 (bdy_bdy k Γ)
end DD
end N3LAST
end

section

namespace N3LAST
open MvPolynomial FCKOSZ
open scoped TensorProduct

/-- The derivative of `F` in the direction `v`, as a linear map of `v`. -/
noncomputable def dirD {d : ℕ} (F : Po d) : (Fin d → ℂ) →ₗ[ℂ] Po d := ∑ i, (LinearMap.proj i : (Fin d → ℂ) →ₗ[ℂ] ℂ).smulRight (pderiv i F)

theorem dirD_apply {d : ℕ} (F : Po d) (v : Fin d → ℂ) : dirD F v = ∑ i, C (v i) * pderiv i F := by
  unfold dirD
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smulRight_apply, LinearMap.proj_apply, smul_eq_C_mul]

/-- The first sentence of Theorem 23.1 for the form `F` on `ℂ^d` and the group `G` that acts by `ρ`: the partial derivatives are homogeneous of degree `t`,
they are a system of parameters (only the origin is a common zero, and they are a regular sequence), and `v ↦ ∂_v F` is an isomorphism of
representations from the natural representation to their span. -/
def Parameters {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (F : Po d) (t : ℕ) : Prop :=
  (∀ i, (pderiv i F).IsHomogeneous t) ∧ OnlyZero (grad F) ∧ IsReg (grad F) ∧ Function.Injective (dirD F) ∧
    LinearMap.range (dirD F) = Submodule.span ℂ (Set.range (grad F)) ∧ ∀ g v, pact ρ g (dirD F v) = dirD F ((cm (ρ g)).mulVec v)

/-- The dimension of `ker (M - μ I)`. -/
noncomputable def kdim {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (cm M - μ • (1 : Matrix (Fin d) (Fin d) ℂ))))

theorem parameters {G : Type} [Group G] {d : ℕ} {ρ : G →* Matrix (Fin d) (Fin d) ℝ} (h : Orth ρ) {F : Po d} (hF : InvPoly ρ F) {t : ℕ} (ht : 1 ≤ t)
    (hh : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) : Parameters ρ F t := by
  have hreg := hsop_reg ht (grad F) (grad_homog hh) h0
  refine ⟨grad_homog hh, h0, hreg, ?_, ?_, fun g v => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [dirD_apply] at hv
    obtain ⟨a, -, -, ha⟩ := syz (grad F) hreg (fun i => C (v i)) hv
    funext i
    have h1 := congrArg (eval 0) (ha i)
    rw [eval_C, map_sum] at h1
    rw [h1, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_mul]
    have h2 := homog_scale (grad_homog hh j) 0 0
    rw [zero_smul, zero_pow (by omega), zero_mul] at h2
    rw [h2, mul_zero]
  · ext p
    rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun v => ?_
    rw [dirD_apply]
    exact Eq.congr_left (Finset.sum_congr rfl fun i _ => (smul_eq_C_mul _ _).symm)
  · rw [dirD_apply, dirD_apply, map_sum]
    have h1 : ∀ i, pact ρ g (C (v i) * pderiv i F) = ∑ j, C (v i * cm (ρ g⁻¹) i j) * pderiv j F := fun i => by
      rw [map_mul, show pact ρ g (C (v i)) = C (v i) from (pact ρ g).commutes _]
      have h2 := grad_equiv h hF g i
      unfold grad at h2
      rw [h2]
      unfold comb
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [C_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    have h3 : ρ g⁻¹ = (ρ g).transpose := by
      calc ρ g⁻¹ = ρ g⁻¹ * (ρ g * (ρ g).transpose) := by rw [h g, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
    rw [h3]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The second sentence of Theorem 23.1: the character of `G × μ_D` on `𝒥` is `(w, μ) ↦ (-1)^d (1 - D)^(dim ker (w - μ))`, `D = t + 1`. -/
def Character {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (F : Po d) (t : ℕ) : Prop :=
  ∀ (h : Orth ρ) (hF : InvPoly ρ F) (hh : F.IsHomogeneous (t + 1)), Module.Finite ℂ (Po d ⧸ jac F) ∧ ∀ (w : G) (μ : rootsOfUnity (t + 1) ℂ),
    LinearMap.trace ℂ _ (JRep h hF hh (w, μ)) = (-1) ^ d * (1 - ((t + 1 : ℕ) : ℂ)) ^ kdim (ρ w) ((μ : ℂˣ) : ℂ)

theorem one_sub_D (t : ℕ) : (1 - ((t + 1 : ℕ) : ℂ)) = -(t : ℂ) := by push_cast; ring

theorem character {G : Type} [Group G] [Finite G] {d : ℕ} {ρ : G →* Matrix (Fin d) (Fin d) ℝ} {F : Po d} {t : ℕ} (ht : 1 ≤ t)
    (h0 : OnlyZero (grad F)) : Character ρ F t := fun h hF hh =>
  ⟨jac_finite h hF ht hh h0, fun w μ => by rw [JRep_trace h hF ht hh h0, one_sub_D]; rfl⟩

/-- The third sentence of Theorem 23.1, for the level `F = 1` in `ℂ^(k+1)`: a real homogeneous orthonormal basis `P_1, ..., P_(t^d)` of the Fischer complement
of the Jacobian ideal exists, and for each such basis the map `Γ ↦ ∑_i (∫_Γ P_i ω) [P_i]` is an isomorphism from the reduced homology of the
level in degree `d - 1 = k` to `𝒥`, equivariant for `G × μ_D`. -/
def Periods {G : Type} [Group G] {k : ℕ} (ρ : G →* Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (F : Po (k + 1)) (t : ℕ) : Prop :=
  (∃ P : Fin (t ^ (k + 1)) → Po (k + 1), FischerBasis F P) ∧
  ∀ (h : Orth ρ) (hF : InvPoly ρ F) (hh : F.IsHomogeneous (t + 1)) (P : Fin (t ^ (k + 1)) → Po (k + 1)), FischerBasis F P →
    ∃ T : RH (Lev F) k ≃ₗ[ℂ] (Po (k + 1) ⧸ jac F),
      (∀ (Γ : Chn (Lev F) k) (hΓ : Γ ∈ cyc (Lev F) k), T (Submodule.Quotient.mk ⟨Γ, hΓ⟩) = ∑ i, perC (qom t (P i)) Γ • Ideal.Quotient.mk (jac F) (P i)) ∧
      ∀ a x, T (HRep hF hh k a x) = JRep h hF hh a (T x)

/-- **Theorem 23.1.** `f` is a real form of degree `D = t + 1` that `G` leaves invariant, with only the origin critical; `A = V^H` is a flat of
dimension `d ≥ 1` with the orthonormal coordinates `B`; `F` is the restriction of `f` to `A` and `N = N_G(P_A)/P_A` acts by `flatRep`. The last two clauses are the cases
`A = V`, `D = h + 2`: the character of `𝒥_V`, and the character of `det ⊗ 𝒥_V`. -/
def Theorem_23_1 : Prop := ∀ (G : Type) [Group G] [Finite G] (n t : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (f : Po n), Orth ρ → InvPoly ρ f → RealPoly f →
  1 ≤ t → f.IsHomogeneous (t + 1) → OnlyZero (grad f) →
  (∀ (H : Subgroup G) (k : ℕ) (B : Matrix (Fin n) (Fin (k + 1)) ℝ) (hB : IsFrame (fixSp ρ H) B),
    Orth (flatRep hB) ∧ InvPoly (flatRep hB) (lsub (cm B) f) ∧ (lsub (cm B) f).IsHomogeneous (t + 1) ∧
    Parameters (flatRep hB) (lsub (cm B) f) t ∧ Character (flatRep hB) (lsub (cm B) f) t ∧
    ((1 ≤ k → AlgebraicDeRham) → Periods (flatRep hB) (lsub (cm B) f) t)) ∧
  ∀ h₀ : ℕ, t = h₀ + 1 → ∀ (h : Orth ρ) (hF : InvPoly ρ f) (hh : f.IsHomogeneous (t + 1)) (w : G) (μ : rootsOfUnity (t + 1) ℂ),
    LinearMap.trace ℂ _ (JRep h hF hh (w, μ)) = (-1) ^ n * (-(h₀ : ℂ) - 1) ^ kdim (ρ w) ((μ : ℂˣ) : ℂ) ∧
    LinearMap.trace ℂ _ ((detRep ρ t).tprod (JRep h hF hh) (w, μ)) =
      (((ρ w).det : ℝ) : ℂ) * ((-1) ^ n * (-(h₀ : ℂ) - 1) ^ kdim (ρ w) ((μ : ℂˣ) : ℂ))

theorem period_iso' {G : Type} [Group G] {k : ℕ} {ρ : G →* Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hdR : 1 ≤ k → AlgebraicDeRham) (h : Orth ρ) {F : Po (k + 1)}
    (hF : InvPoly ρ F) {t : ℕ} (ht : 1 ≤ t) (hh : F.IsHomogeneous (t + 1))
    (h0 : OnlyZero (grad F)) (P : Fin (t ^ (k + 1)) → Po (k + 1)) (hP : FischerBasis F P) :
    ∃ T : RH (Lev F) k ≃ₗ[ℂ] (Po (k + 1) ⧸ jac F),
      (∀ (Γ : Chn (Lev F) k) (hΓ : Γ ∈ cyc (Lev F) k), T (Submodule.Quotient.mk ⟨Γ, hΓ⟩) = ∑ i, perC (qom t (P i)) Γ • Ideal.Quotient.mk (jac F) (P i)) ∧
      ∀ a x, T (HRep hF hh k a x) = JRep h hF hh a (T x) := by
  have hc : Fintype.card (Fin (t ^ (k + 1))) = Module.finrank ℂ (Po (k + 1) ⧸ jac F) := by rw [Fintype.card_fin, jac_finrank ht hh h0]
  haveI : Nonempty (Fin (t ^ (k + 1))) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨T, hT⟩ : ∃ T : RH (Lev F) k ≃ₗ[ℂ] (Po (k + 1) ⧸ jac F),
      ∀ (Γ : Chn (Lev F) k) (hΓ : Γ ∈ cyc (Lev F) k), T (Submodule.Quotient.mk ⟨Γ, hΓ⟩) = Tper F t P Γ := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact Tper_bij_one ht hh h0 hP hc
    · exact Tper_bij (hdR hk) hk ht hh h0 hP hc
  refine ⟨T, fun Γ hΓ => by rw [hT, Tper_apply], fun a x => ?_⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [HRep_mk, hT, hT, Tper_equiv h hF hh hP hc]

theorem theorem_23_1 : Theorem_23_1 := by
  intro G _ _ n t ρ f h hf hr ht hh h0
  refine ⟨fun H k B hB => ?_, fun h₀ e h' hF hh' w μ => ?_⟩
  · have h1 := flatRep_orth h hB
    have h2 := flat_inv hf hB
    have h3 := lsub_homog (cm B) hh
    have h4 := onlyZero_restr h hf h0 hB
    exact ⟨h1, h2, h3, parameters h1 h2 ht h3 h4, character ht h4, fun hdR =>
      ⟨exists_fischer ht h3 h4 (real_restr B hr), fun h1' h2' h3' P hP => period_iso' hdR h1' h2' ht h3' h4 P hP⟩⟩
  · subst e
    have e1 : (-((h₀ + 1 : ℕ) : ℂ)) = -(h₀ : ℂ) - 1 := by push_cast; ring
    rw [twist_trace h' hF ht hh' h0, JRep_trace h' hF ht hh' h0, e1]
    exact ⟨rfl, rfl⟩

/-- **Proposition 26.1, the count.** `f` is an invariant form of degree `D = t + 1 ≥ 2` with only the origin critical, `p` an invariant polynomial of degree less than `D`,
and all critical points of `g = f + p` are nondegenerate. For `A = V^H` the set `T_A = Crit(g) ∩ A_ℂ` is finite and has `t^(dim A)` elements. -/
def Proposition_26_1_count : Prop := ∀ (G : Type) [Group G] [Finite G] (n t : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (f p : Po n), Orth ρ → 1 ≤ t → InvPoly ρ f →
  f.IsHomogeneous (t + 1) → OnlyZero (grad f) → InvPoly ρ p → p.totalDegree < t + 1 → Nondeg (f + p) →
  ∀ H : Subgroup G, (critIn (f + p) (fixSp ρ H)).Finite ∧ Nat.card (critIn (f + p) (fixSp ρ H)) = t ^ Module.finrank ℝ (fixSp ρ H)

/-- **Lemma 26.2.** -/
def Lemma_26_2 : Prop := ∀ (G : Type) [Group G] [Finite G] (n D : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℝ), Orth ρ → max 2 (Nat.card G) ≤ D →
  (∃ f : Po n, InvPoly ρ f ∧ f.IsHomogeneous D ∧ OnlyZero (grad f)) →
  ∃ f p : Po n, (InvPoly ρ f ∧ f.IsHomogeneous D ∧ OnlyZero (grad f)) ∧ InvPoly ρ p ∧ p.totalDegree < D ∧ Nondeg (f + p)

/-- **Theorem 27.1, the last sentence**: the existence hypothesis holds whenever `|G|` divides `D`. -/
def Theorem_27_1_existence : Prop := ∀ (G : Type) [Group G] [Finite G] (n D : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℝ), Orth ρ → 1 ≤ D → Nat.card G ∣ D →
  ∃ f : Po n, InvPoly ρ f ∧ f.IsHomogeneous D ∧ OnlyZero (grad f)

/-- **Theorem 27.2, the first sentence of the conclusion**, from the cited theorem of Feigin and Silantyev: `W` is a finite irreducible real reflection group of rank `n`
with the Coxeter number `h₀ = 2 |refs| / n`, `t ≥ h₀ - 1` is coprime to `h₀` and `1 + (t mod h₀)` is a basic degree. An invariant form of degree `D = t + 1` with only the
origin critical exists, and it can be chosen with real coefficients. -/
def Theorem_27_2_existence : Prop := ∀ (G : Type) [Group G] [Fintype G] (n h₀ t : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℝ), ReflRep ρ → h₀ * n = 2 * (refs ρ).card →
  FeiginSilantyev ρ h₀ → h₀ - 1 ≤ t → t.Coprime h₀ → IsBasicDegree ρ (1 + t % h₀) →
  ∃ f : Po n, RealPoly f ∧ InvPoly ρ f ∧ f.IsHomogeneous (t + 1) ∧ OnlyZero (grad f)

def Statement : Prop := Theorem_23_1 ∧ Proposition_26_1_count ∧ Lemma_26_2 ∧ Theorem_27_1_existence ∧ Theorem_27_2_existence

theorem unitProof_N3LAST : Statement := by
  refine ⟨theorem_23_1, ?_, ?_, ?_, ?_⟩
  · intro G _ _ n t ρ f p h ht hf hh h0 hp hpd hn H
    exact morse_count h ht hf hh h0 hp hpd hn H
  · rintro G _ _ n D ρ h hD ⟨f, hf, hh, h0⟩
    have := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at hD
    obtain ⟨f', p, h1, h2, h3, h4, h5, h6⟩ := lem_perturb h ((le_max_left _ _).trans hD) ((le_max_right _ _).trans hD) hf hh h0
    exact ⟨f', p, ⟨h1, h2, h3⟩, h4, h5, h6⟩
  · intro G _ _ n D ρ h hD hd
    have := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at hd
    exact exists_form h hD hd
  · intro G _ _ n h₀ t ρ hr hh hFS _ hc hb
    obtain ⟨f, h1, h2, h3, h4, -⟩ := sharp_exists_real hr hh hFS hc hb
    exact ⟨f, h1, h2, h3, h4⟩

end N3LAST
end
