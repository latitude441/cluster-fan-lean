/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.L93prod
public import Library.Steps.P1k57

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The fourth moment. -/
def T4 (Φ : Datum B) (β δ : B → ℤ) : ℤ := ∑ γ ∈ Φ.R, val (Φ.cor β) γ ^ 2 * val (Φ.cor δ) γ ^ 2

theorem wpair (Φ : Datum B) {δ : B → ℤ} (h : δ ∈ Φ.R) (g : (B → ℤ) → ℤ) (hg : ∀ γ, g (rf Φ δ γ) = g γ) (Y : B → ℤ) :
    2 * ∑ γ ∈ Φ.R, g γ * (val Y γ * val (Φ.cor δ) γ) = val Y δ * ∑ γ ∈ Φ.R, g γ * val (Φ.cor δ) γ ^ 2 := by
  have h1 := sum_rf Φ h (fun γ => g γ * (val Y γ * val (Φ.cor δ) γ))
  have h2 : ∀ γ, g (rf Φ δ γ) * (val Y (rf Φ δ γ) * val (Φ.cor δ) (rf Φ δ γ)) =
      - (g γ * (val Y γ * val (Φ.cor δ) γ)) + val Y δ * (g γ * (val (Φ.cor δ) γ) ^ 2) := by
    intro γ
    rw [hg]
    unfold rf
    rw [val_sub, val_smul, val_sub, val_smul, Φ.cor_self δ h]
    ring
  simp only [h2, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at h1
  linarith

theorem sq_inv (Φ : Datum B) {β δ : B → ℤ} (h0 : val (Φ.cor β) δ = 0) (γ : B → ℤ) :
    val (Φ.cor β) (rf Φ δ γ) ^ 2 = val (Φ.cor β) γ ^ 2 := by
  unfold rf; rw [val_sub, val_smul, h0, mul_zero, sub_zero]

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)
include m

theorem T4_step (h : SL M s Φ) {β δ ε : B → ℤ} (hδ : δ ∈ Φ.R) (hε : ε ∈ Φ.R)
    (h1 : val (Φ.cor β) δ = 0) (h2 : val (Φ.cor β) ε = 0) (h3 : val (Φ.cor δ) ε ≠ 0) : T4 Φ β δ = T4 Φ β ε := by
  have e1 := wpair Φ hδ (fun γ => val (Φ.cor β) γ ^ 2) (sq_inv Φ h1) (Φ.cor ε)
  have e2 := wpair Φ hε (fun γ => val (Φ.cor β) γ ^ 2) (sq_inv Φ h2) (Φ.cor δ)
  have e3 : ∑ γ ∈ Φ.R, val (Φ.cor β) γ ^ 2 * (val (Φ.cor ε) γ * val (Φ.cor δ) γ) =
      ∑ γ ∈ Φ.R, val (Φ.cor β) γ ^ 2 * (val (Φ.cor δ) γ * val (Φ.cor ε) γ) := Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e3, e2, pr_symm m h hε hδ] at e1
  exact (mul_left_cancel₀ h3 e1).symm

theorem T4_ac (h : SL M s Φ) (w : W) {β δ : B → ℤ} (hβ : β ∈ Φ.R) (hδ : δ ∈ Φ.R) : T4 Φ (ac m w β) (ac m w δ) = T4 Φ β δ := by
  symm
  refine Finset.sum_nbij' (ac m w) (ac m w⁻¹) (fun _ h => ac_root m w h) (fun _ h => ac_root m _ h) (fun γ _ => ac_inv' m w γ)
    (fun γ _ => ac_inv m w γ) (fun γ _ => ?_)
  rw [pr_ac m h w hβ, pr_ac m h w hδ]

theorem root_simple (β : B → ℤ) (hβ : β ∈ Φ.R) : ∃ (w : W) (i : B), ac m w (Pi.single i 1) = β := by
  obtain ⟨w, i, h1⟩ := (m.mem β).mp hβ
  refine ⟨w, i, sv_inj m.pos ?_⟩
  rw [sv_ac, sv_single, h1, map_smul]

/-- One class of roots. -/
theorem root_conj (I : Irr Φ) (h : SL M s Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) : ∃ w : W, ac m w β = γ := by
  obtain ⟨r⟩ := I.ne
  have key : ∀ i, ∃ w : W, ac m w (Pi.single r 1) = Pi.single i 1 := by
    by_contra! hc
    obtain ⟨b, hb⟩ := hc
    obtain ⟨i, hi, j, hj, h1⟩ := I.conn (Finset.univ.filter (fun i => ∃ w : W, ac m w (Pi.single r 1) = Pi.single i 1))
      ⟨r, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨1, ac_one m _⟩⟩
      (fun he => by have h2 : b ∈ Finset.univ.filter (fun i => ∃ w : W, ac m w (Pi.single r 1) = Pi.single i 1) := by
                      rw [he]; exact Finset.mem_univ b
                    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp h2).2
                    exact hb w hw)
    apply hi
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, cs.simple j * cs.simple i * w, ?_⟩
    have hij : i ≠ j := by rintro rfl; have := Φ.cor_self _ (Φ.simple_mem i); rw [val_single] at this; omega
    have h2 := pr_ge m h (Φ.simple_mem i) (Φ.simple_mem j) (by
        intro he; have := congrFun he i; simp [Pi.single_apply, hij] at this)
    rw [val_single] at h2
    have hC : Φ.cor (Pi.single i 1) j = -1 := by omega
    have hC' : Φ.cor (Pi.single j 1) i = -1 := by
      have h3 := pr_symm m h (Φ.simple_mem i) (Φ.simple_mem j)
      rw [val_single, val_single, hC] at h3; exact h3.symm
    have hjj : Φ.cor (Pi.single j 1) j = 2 := by have := Φ.cor_self _ (Φ.simple_mem j); rwa [val_single] at this
    rw [ac_mul, ac_mul, hw, ac_simple, ac_simple]
    simp only [rf, val_sub, val_smul, val_single, hC, hC', hjj]
    module
  obtain ⟨v, i, h1⟩ := root_simple m β hβ
  obtain ⟨w, j, h2⟩ := root_simple m γ hγ
  obtain ⟨a, ha⟩ := key i
  obtain ⟨b, hb⟩ := key j
  refine ⟨w * b * a⁻¹ * v⁻¹, ?_⟩
  rw [ac_mul, ac_mul, ac_mul, ← h1, ac_inv', ← ha, ac_inv', hb, h2]

end

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

include A in
/-- **The fourth moment.** For orthogonal roots: `(n - 1) T = 12 (h - 2)`, with `h` the sum of all marks. -/
theorem T4_val {β δ : B → ℤ} (hβ : β ∈ Φ.R) (hδ : δ ∈ Φ.R) (h0 : val (Φ.cor β) δ = 0) :
    ((Fintype.card B : ℤ) - 1) * T4 Φ β δ = 12 * ((1 + ∑ i, (mk i : ℤ)) - 2) := by
  set E := ext m I h h2 hm hmp hmax with hE
  set θ : B → ℤ := fun i => (mk i : ℤ) with hθ
  have hp0 : 3 ≤ A.p 0 := by have := A.p0; omega
  have ho : (none : Option B) = A.y 0 (A.p 0 - 1) := A.ho
  -- the neighbour of the extra node
  have hCo : ∀ k : B, val (Φ.cor θ) (Pi.single k 1) = - E.C none (some k) := by
    intro k
    change _ = - val (Φ.cor (-θ)) (Pi.single k 1)
    rw [pr_neg_left m h hm, neg_neg]
  have hno : ∀ k : Option B, k ∈ E.N none ↔ k = A.y 0 (A.p 0 - 2) := by
    intro k
    have h3 := A.Ny 0 (A.p 0 - 1) (by omega) (by omega) k
    rw [← ho] at h3
    rw [h3, show A.p 0 - 1 - 1 = A.p 0 - 2 by omega]
    constructor
    · rintro (h4 | ⟨h4, _⟩)
      · exact h4
      · omega
    · exact Or.inl
  have hyn := fun a j hj hh => y_none m I h h2 hm hmp hmax A a j hj hh
  obtain ⟨i₁, hi₁⟩ := Option.ne_none_iff_exists'.mp (hyn 0 (A.p 0 - 2) (by omega) (Or.inr (by omega)))
  have hθ1 : ∀ k : B, val (Φ.cor θ) (Pi.single k 1) = if k = i₁ then 1 else 0 := by
    intro k
    rw [hCo]
    split_ifs with hk
    · have : (some k) ∈ E.N none := (hno _).mpr (by rw [hi₁, hk])
      rw [E.mem_N.mp this]; norm_num
    · rcases E.off none (some k) (by simp) with h4 | h4
      · rw [h4]; norm_num
      · exact absurd (Option.some_inj.mp (((hno _).mp (E.mem_N.mpr h4)).trans hi₁)) hk
  have hval : ∀ γ : B → ℤ, val (Φ.cor θ) γ = γ i₁ := by
    intro γ
    rw [val_lin]
    have : ∀ k, γ k * Φ.cor θ k = if k = i₁ then γ k else 0 := by
      intro k
      have h3 := hθ1 k
      rw [val_single] at h3
      rw [h3]; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun k _ => this k)]; simp
  have hmk1 : (mk i₁ : ℤ) = 2 := by
    have h3 := A.mark 0 (A.p 0 - 2) (by omega)
    rw [hi₁, A.q0, A.M] at h3
    change (mk i₁ : ℤ) = _ at h3
    have := A.p0
    rw [h3, Nat.cast_sub (by omega), this]; push_cast; ring
  -- one value on the nodes orthogonal to the highest root
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, A.c = some c₀ := by
    have := hyn 0 0 (by omega) (Or.inr (by omega)); rw [A.y0] at this
    exact Option.ne_none_iff_exists'.mp this
  have hperp : ∀ a j, j < A.p a → (a ≠ 0 ∨ j + 2 < A.p 0) → ∀ k, A.y a j = some k → k ≠ i₁ := by
    intro a j hj hh k hk hki
    rw [hki, ← hi₁] at hk
    by_cases h3 : 1 ≤ j
    · obtain ⟨h4, h5⟩ := A.inj a j 0 (A.p 0 - 2) h3 hj (by omega) (by omega) hk
      rcases hh with hh | hh
      · exact hh h4
      · omega
    · have : j = 0 := by omega
      rw [this, A.y0] at hk
      exact A.ne 0 (A.p 0 - 2) (by omega) (by omega) hk.symm
  have hone : ∀ a j, j < A.p a → (a ≠ 0 ∨ j + 2 < A.p 0) → ∀ k, A.y a j = some k → T4 Φ θ (Pi.single k 1) = T4 Φ θ (Pi.single c₀ 1) := by
    intro a j
    induction j with
    | zero =>
      intro _ _ k hk
      rw [A.y0, hc₀, Option.some_inj] at hk; rw [hk]
    | succ j ih =>
      intro h3 h4 k hk
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (hyn a j (by omega) (by omega))
      rw [← ih (by omega) (by omega) l hl]
      refine T4_step m h (Φ.simple_mem k) (Φ.simple_mem l) ?_ ?_ ?_
      · rw [hθ1, if_neg (hperp a (j + 1) h3 h4 k hk)]
      · rw [hθ1, if_neg (hperp a j (by omega) (by omega) l hl)]
      · have h5 := A.adj a (j + 1) (by omega) h3
        rw [Nat.add_sub_cancel, hk, hl] at h5
        change val (Φ.cor (Pi.single k 1)) (Pi.single l 1) = -1 at h5
        rw [h5]; norm_num
  have hall : ∀ k : B, k ≠ i₁ → T4 Φ θ (Pi.single k 1) = T4 Φ θ (Pi.single c₀ 1) := by
    intro k hk
    by_cases h3 : some k = A.c
    · rw [hc₀, Option.some_inj] at h3; rw [h3]
    · obtain ⟨a, j, h4, h5, h6⟩ := A.cover (some k) h3
      refine hone a j h5 ?_ k h6
      by_contra hc
      push Not at hc
      obtain ⟨rfl, h7⟩ := hc
      have h8 : j = A.p 0 - 2 ∨ j = A.p 0 - 1 := by omega
      rcases h8 with h8 | h8
      · rw [h8, hi₁, Option.some_inj] at h6; exact hk h6.symm
      · rw [h8, ← ho] at h6; exact absurd h6 (by simp)
  -- the trace
  have hsq : ∀ γ ∈ Φ.R, val (Φ.cor θ) γ ^ 2 * (4 - val (Φ.cor θ) γ ^ 2) =
      3 * val (Φ.cor θ) γ ^ 2 - ((if γ = θ then 12 else 0) + (if γ = -θ then 12 else 0)) := by
    intro γ hγ
    have hne : θ ≠ -θ := by
      intro he; have := congrFun he i₁; simp only [hθ, Pi.neg_apply] at this; omega
    by_cases h3 : γ = θ
    · rw [if_pos h3, if_neg (by rw [h3]; exact hne), h3, Φ.cor_self _ hm]; norm_num
    · by_cases h4 : γ = -θ
      · rw [if_neg h3, if_pos h4, h4, val_neg, Φ.cor_self _ hm]; norm_num
      · rw [if_neg h3, if_neg h4]
        have a1 := pr_le m h hm hγ (Ne.symm h3)
        have a2 := pr_ge m h hm hγ (by
          intro he; exact h4 (by rw [eq_neg_iff_add_eq_zero, add_comm]; exact he))
        obtain ⟨z, hz⟩ : ∃ z, z = val (Φ.cor θ) γ := ⟨_, rfl⟩
        rw [← hz] at a1 a2 ⊢
        have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num
  have hen := en_marks m I h hm hmp hmax hm
  unfold En at hen
  have htr1 : ∑ γ ∈ Φ.R, val (Φ.cor θ) γ ^ 2 * (4 - val (Φ.cor θ) γ ^ 2) = 12 * (1 + ∑ i, (mk i : ℤ)) - 24 := by
    rw [Finset.sum_congr rfl hsq, Finset.sum_sub_distrib, ← Finset.mul_sum, hen, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos hm, if_pos (neg_mem Φ hm)]
    ring
  let Y : B → B → ℤ := fun k => (2 : ℤ) • Pi.single k 1 - (mk k : ℤ) • Φ.cor θ
  have hY : ∀ k γ, val (Y k) γ = 2 * γ k - mk k * γ i₁ := by
    intro k γ
    have e1 : val (Y k) γ = val ((2 : ℤ) • Pi.single k 1) γ - mk k * val (Φ.cor θ) γ := val_left_sub _ _ _ _
    rw [e1, hval]
    congr 1
    simp [val, Pi.single_apply]; ring
  have hsum : ∀ γ ∈ Φ.R, ∑ k, val (Y k) γ * val (Φ.cor (Pi.single k 1)) γ = 4 - val (Φ.cor θ) γ ^ 2 := by
    intro γ hγ
    have e1 := pr_expand m h hγ γ
    rw [Φ.cor_self _ hγ] at e1
    have e2 := pr_expand m h hm γ
    have e3 : ∀ k, val (Y k) γ * val (Φ.cor (Pi.single k 1)) γ = 2 * (γ k * val (Φ.cor (Pi.single k 1)) γ) -
        γ i₁ * (θ k * val (Φ.cor (Pi.single k 1)) γ) := fun k => by rw [hY]; simp only [hθ]; ring
    rw [Finset.sum_congr rfl (fun k _ => e3 k), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← e1, ← e2, hval]; ring
  have hterm : ∀ k, ∑ γ ∈ Φ.R, val (Φ.cor θ) γ ^ 2 * (val (Y k) γ * val (Φ.cor (Pi.single k 1)) γ) =
      if k = i₁ then 0 else T4 Φ θ (Pi.single c₀ 1) := by
    intro k
    split_ifs with hk
    · refine Finset.sum_eq_zero (fun γ _ => ?_)
      rw [hY, hk, hmk1]; ring
    · have e1 := wpair Φ (Φ.simple_mem k) (fun γ => val (Φ.cor θ) γ ^ 2) (sq_inv Φ (by rw [hθ1, if_neg hk])) (Y k)
      rw [hY] at e1
      rw [← hall k hk]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hk)] at e1
      unfold T4; linarith
  have htr2 : ((Fintype.card B : ℤ) - 1) * T4 Φ θ (Pi.single c₀ 1) = 12 * (1 + ∑ i, (mk i : ℤ)) - 24 := by
    rw [← htr1, ← Finset.sum_congr rfl (fun γ hγ => by rw [hsum γ hγ] : ∀ γ ∈ Φ.R, val (Φ.cor θ) γ ^ 2 * ∑ k, val (Y k) γ * val (Φ.cor (Pi.single k 1)) γ = _)]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun k _ => hterm k)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), if_pos rfl, zero_add,
      Finset.sum_congr rfl (fun k hk => if_neg (Finset.ne_of_mem_erase hk)), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (by omega)]
    norm_num
  -- each pair of orthogonal roots
  obtain ⟨w, hw⟩ := root_conj m I h hβ hm
  have hδ' := ac_root m w hδ
  have h3 : val (Φ.cor θ) (ac m w δ) = 0 := by rw [← hw, pr_ac m h w hβ]; exact h0
  have h4 := Φ.cor_self _ hδ'
  rw [val_lin] at h4
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => ac m w δ i * Φ.cor (ac m w δ) i) (by rw [h4]; norm_num)
  have hk1 : k ≠ i₁ := by
    rintro rfl
    rw [hval] at h3
    exact hk (by rw [h3, zero_mul])
  have h5 : T4 Φ β δ = T4 Φ θ (Pi.single c₀ 1) := by
    rw [← T4_ac m h w hβ hδ, hw, ← hall k hk1]
    exact T4_step m h hδ' (Φ.simple_mem k) h3 (by rw [hθ1, if_neg hk1]) (by rw [val_single]; exact right_ne_zero_of_mul hk)
  rw [h5, htr2]; ring

include A in
/-- **The fourth moment is eight times the greatest mark.** -/
theorem T4_mark {β δ : B → ℤ} (hβ : β ∈ Φ.R) (hδ : δ ∈ Φ.R) (h0 : val (Φ.cor β) δ = 0) :
    T4 Φ β δ = 8 * (3 + 2 * A.s + A.b) ∧ 1 + ∑ i, (mk i : ℤ) = 6 * (2 + 2 * A.s + A.b) ∧ (Fintype.card B : ℤ) = 6 + A.s + A.b := by
  have h1 := T4_val m I h h2 hm hmp hmax A hβ hδ h0
  have hc := A.card
  rw [Fintype.card_option] at hc
  have h9 : 1 + ∑ i, (mk i : ℤ) = ∑ i, (ext m I h h2 hm hmp hmax).mu i := (Fintype.sum_option (fun k => (ext m I h h2 hm hmp hmax).mu k)).symm
  have h10 := A.deficits.2.2.2
  rw [← h9] at h10
  have hn : (Fintype.card B : ℤ) = 6 + A.s + A.b := by exact_mod_cast (by omega : Fintype.card B = 6 + A.s + A.b)
  rw [hn] at h1 ⊢
  rcases A.sb with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at h1 h10 ⊢ <;> norm_num at h1 h10 ⊢ <;> constructor <;> linarith

end
end L93Glue

namespace U93Pat
open Finset

/-- The Cartan matrix of a chain. -/
def C (r : ℕ) (a b : Fin r) : ℤ := if a = b then 2 else if a.val + 1 = b.val ∨ b.val + 1 = a.val then -1 else 0

/-- `r + 1` times the inverse. -/
def D (r : ℕ) (a b : Fin r) : ℤ := min ((a.val : ℤ) + 1) (b.val + 1) * (r + 1) - (a.val + 1) * (b.val + 1)

/-- The coordinate with a natural index. -/
def co {r : ℕ} (p : Fin r → ℤ) (i : ℕ) : ℤ := if h : i < r then p ⟨i, h⟩ else 0

/-- Eight times the weight function. -/
def F (r : ℕ) (p : Fin r → ℤ) : ℤ := 8 - 4 * r * co p 0 ^ 2 + (r - 1) * (r - 2) * (co p 0 ^ 2 * co p 2 ^ 2)

/-- The sum over a part of the chain. -/
def seg {r : ℕ} (p : Fin r → ℤ) (i j : Fin r) : ℤ := ∑ c ∈ Finset.univ.filter (fun c => i ≤ c ∧ c ≤ j), p c

/-- The weights whose values on all positive coroots are `-1, 0, 1`. -/
def Al {r : ℕ} (p : Fin r → ℤ) : Prop := ∀ i j : Fin r, i ≤ j → -1 ≤ seg p i j ∧ seg p i j ≤ 1

instance {r : ℕ} (p : Fin r → ℤ) : Decidable (Al p) := by unfold Al; infer_instance

/-- The class modulo the root lattice. -/
def kap {r : ℕ} (p : Fin r → ℤ) : ℤ := (∑ a : Fin r, ((a.val : ℤ) + 1) * p a) % (r + 1)

/-- Coordinates from a finite set. -/
def ps {r : ℕ} (p : Fin r → Fin 3) : Fin r → ℤ := fun a => (p a).val - 1

def ref {r : ℕ} (a : Fin r) (p : Fin r → ℤ) : Fin r → ℤ := fun b => p b - p a * C r a b

def word (r : ℕ) : List (Fin r) := (List.replicate r (List.finRange r)).flatten

def dom {r : ℕ} (p : Fin r → ℤ) (a : Fin r) : Fin r → ℤ := if p a = -1 then ref a p else p

def can (r : ℕ) (c : ℤ) : Fin r → ℤ := fun a => if (a.val : ℤ) + 1 = c then 1 else 0

theorem CD : ∀ r ≤ 4, ∀ a b : Fin r, ∑ c, C r a c * D r c b = if a = b then (r : ℤ) + 1 else 0 := by
  intro r hr; interval_cases r <;> decide +kernel
theorem C_symm (r : ℕ) (a b : Fin r) : C r a b = C r b a := by
  unfold C; by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; simp only [or_comm]
theorem D_symm (r : ℕ) (a b : Fin r) : D r a b = D r b a := by unfold D; rw [min_comm]; ring
theorem kC : ∀ r ≤ 4, ∀ b : Fin r, ∑ a : Fin r, ((a.val : ℤ) + 1) * C r a b = if b.val + 1 = r then (r : ℤ) + 1 else 0 := by
  intro r hr; interval_cases r <;> decide +kernel

/-- **Each class has weight sum one.** -/
theorem F_sum : ∀ r : ℕ, r ≤ 4 → ∀ c ∈ Finset.Icc (0 : ℤ) r, ∑ p ∈ (Finset.univ : Finset (Fin r → Fin 3)).filter (fun p => Al (ps p) ∧ kap (ps p) = c), F r (ps p) = 8 := by
  intro r hr; interval_cases r <;> decide +kernel

/-- The reflections join each class. -/
theorem to_can : ∀ r ≤ 4, ∀ p : Fin r → Fin 3, Al (ps p) → (word r).foldl dom (ps p) = can r (kap (ps p)) := by
  intro r hr; interval_cases r <;> decide +kernel

/-- The norm. -/
theorem norm_eq : ∀ r ≤ 4, ∀ p : Fin r → Fin 3, Al (ps p) → ∑ a, ∑ b, D r a b * ps p b * ps p a = kap (ps p) * (r + 1 - kap (ps p)) := by
  intro r hr; interval_cases r <;> decide +kernel

/-- The norms of the projections are pairwise not in the ratio of two squares. -/
theorem not_sq : ∀ r : ℕ, r ≤ 4 → ∀ c : ℕ, c ≤ r → ∀ c' : ℕ, c' ≤ r → ∀ z : ℕ, z ≤ 10 →
    (z : ℤ) ^ 2 = (2 * ((r : ℤ) + 1) - c * (r + 1 - c)) * (2 * ((r : ℤ) + 1) - c' * (r + 1 - c')) →
    (2 * ((r : ℤ) + 1) - c * (r + 1 - c)) = 2 * ((r : ℤ) + 1) - c' * (r + 1 - c') := by
  intro r hr; interval_cases r <;> decide +kernel

/-- The quadratic form. -/
def QQ {r : ℕ} (u : Fin r → ℤ) : ℤ := ∑ a, ∑ b, u a * (u b * C r a b)

def iv {r : ℕ} (i j : Fin r) : Fin r → ℤ := fun c => if i ≤ c ∧ c ≤ j then 1 else 0

/-- The vectors of norm two are the segments. -/
theorem root_seg : ∀ r ≤ 4, ∀ u : Fin r → Fin 3, QQ (ps u) = 2 → ∃ i j, i ≤ j ∧ (ps u = iv i j ∨ ps u = - iv i j) := by
  intro r hr; interval_cases r <;> decide +kernel

theorem seg_norm : ∀ r ≤ 4, ∀ i j : Fin r, i ≤ j → QQ (iv i j) = 2 ∧ QQ (- iv i j) = 2 := by
  intro r hr; interval_cases r <;> decide +kernel

/-- The sum over the roots of the chain. -/
theorem in_sum : ∀ r ≤ 4, 1 ≤ r → ∑ u ∈ (Finset.univ : Finset (Fin r → Fin 3)).filter (fun u => QQ (ps u) = 2), F r (fun a => ∑ b, ps u b * C r a b) =
    -8 * r * (r + 1) + 8 * (r - 1) * (r - 2) := by
  intro r hr h1; interval_cases r <;> decide +kernel

theorem ps_small {r : ℕ} {p : Fin r → ℤ} (h : ∀ a, -1 ≤ p a ∧ p a ≤ 1) : ∃ q : Fin r → Fin 3, ps q = p := by
  refine ⟨fun a => ⟨(p a + 1).toNat, by have := h a; omega⟩, ?_⟩
  funext a; have := h a; simp only [ps]; omega

theorem ps_inj {r : ℕ} {p q : Fin r → Fin 3} (h : ps p = ps q) : p = q := by
  funext a; have := congrFun h a; simp only [ps] at this; exact Fin.ext (by omega)

theorem small_of_norm : ∀ r ≤ 4, ∀ u : Fin r → ℤ, QQ u = 2 → ∀ a, -1 ≤ u a ∧ u a ≤ 1 := by
  intro r hr u hu a
  have hd : ∀ x y : ℤ, x ^ 2 + y = 2 → 0 ≤ y → -1 ≤ x ∧ x ≤ 1 := by intro x y h1 h2; constructor <;> nlinarith
  interval_cases r
  · exact a.elim0
  · have h : u 0 ^ 2 = 1 := by have : QQ u = 2 * u 0 ^ 2 := by simp [QQ, C]; ring
                               omega
    fin_cases a; simp only [Fin.zero_eta]; constructor <;> nlinarith
  · have h : u 0 ^ 2 + (u 1 - u 0) ^ 2 + u 1 ^ 2 = 2 := by rw [← hu]; simp [QQ, C, Fin.sum_univ_succ]; ring
    have h0 := hd (u 0) _ (by linarith : u 0 ^ 2 + ((u 1 - u 0) ^ 2 + u 1 ^ 2) = 2) (by positivity)
    have h1 := hd (u 1) _ (by linarith : u 1 ^ 2 + (u 0 ^ 2 + (u 1 - u 0) ^ 2) = 2) (by positivity)
    fin_cases a; exacts [h0, h1]
  · have h : u 0 ^ 2 + (u 1 - u 0) ^ 2 + (u 2 - u 1) ^ 2 + u 2 ^ 2 = 2 := by rw [← hu]; simp [QQ, C, Fin.sum_univ_succ]; ring
    have h0 := hd (u 0) _ (by linarith : u 0 ^ 2 + ((u 1 - u 0) ^ 2 + (u 2 - u 1) ^ 2 + u 2 ^ 2) = 2) (by positivity)
    have h2 := hd (u 2) _ (by linarith : u 2 ^ 2 + (u 0 ^ 2 + (u 1 - u 0) ^ 2 + (u 2 - u 1) ^ 2) = 2) (by positivity)
    have h1 : -1 ≤ u 1 ∧ u 1 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (2 * u 0 - u 1), sq_nonneg (2 * u 2 - u 1)]
    fin_cases a; exacts [h0, h1, h2]
  · have h : u 0 ^ 2 + (u 1 - u 0) ^ 2 + (u 2 - u 1) ^ 2 + (u 3 - u 2) ^ 2 + u 3 ^ 2 = 2 := by rw [← hu]; simp [QQ, C, Fin.sum_univ_succ]; ring
    have h0 := hd (u 0) _ (by linarith : u 0 ^ 2 + ((u 1 - u 0) ^ 2 + (u 2 - u 1) ^ 2 + (u 3 - u 2) ^ 2 + u 3 ^ 2) = 2) (by positivity)
    have h3 := hd (u 3) _ (by linarith : u 3 ^ 2 + (u 0 ^ 2 + (u 1 - u 0) ^ 2 + (u 2 - u 1) ^ 2 + (u 3 - u 2) ^ 2) = 2) (by positivity)
    have k1 : 5 * u 1 ^ 2 ≤ 12 := by nlinarith [sq_nonneg (2 * u 0 - u 1), sq_nonneg (3 * u 2 - 2 * u 1), sq_nonneg (2 * u 3 - u 2)]
    have k2 : 5 * u 2 ^ 2 ≤ 12 := by nlinarith [sq_nonneg (2 * u 3 - u 2), sq_nonneg (3 * u 1 - 2 * u 2), sq_nonneg (2 * u 0 - u 1)]
    have h1 : -1 ≤ u 1 ∧ u 1 ≤ 1 := by constructor <;> nlinarith
    have h2 : -1 ≤ u 2 ∧ u 2 ≤ 1 := by constructor <;> nlinarith
    fin_cases a; exacts [h0, h1, h2, h3]

theorem iv_step : ∀ r : ℕ, r ≤ 4 → ∀ i j k : Fin r, i ≤ j → j.val + 1 = k.val → (∑ a, iv i j a * C r k a = -1) ∧ ∀ a, iv i k a = iv i j a + if a = k then 1 else 0 := by
  intro r hr; interval_cases r <;> decide +kernel
theorem iv_one (r : ℕ) (i a : Fin r) : iv i i a = if a = i then 1 else 0 := by
  unfold iv; by_cases h : a = i
  · subst h; simp
  · rw [if_neg h, if_neg]; rintro ⟨h1, h2⟩; exact h (le_antisymm h2 h1)

end U93Pat

namespace L93Glue
open F1 F16 L93Core L93Arms U93Pat
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

/-- The nodes outside `N` form a chain `v 0, ..., v (r-1)`. -/
structure Ch (Φ : Datum B) (r : ℕ) (v : Fin r → B) (N : Finset B) : Prop where
  inj : Function.Injective v
  hN : ∀ k, k ∉ N ↔ ∃ a, v a = k
  hC : ∀ a b, Φ.cor (Pi.single (v a) 1) (v b) = C r a b

/-- The values on the nodes of the chain. -/
def Pv (Φ : Datum B) {r : ℕ} (v : Fin r → B) (γ : B → ℤ) : Fin r → ℤ := fun a => val (Φ.cor (Pi.single (v a) 1)) γ

/-- A combination of the nodes of the chain. -/
def Uv {r : ℕ} (v : Fin r → B) (u : Fin r → ℤ) : B → ℤ := ∑ a, u a • Pi.single (v a) 1

/-- The roots off the chain. -/
def RN (Φ : Datum B) (N : Finset B) : Finset (B → ℤ) := Φ.R.filter (fun γ => ∃ k ∈ N, γ k ≠ 0)

/-- The roots that agree with `γ₀` off the chain. -/
def Sp (Φ : Datum B) (N : Finset B) (γ₀ : B → ℤ) : Finset (B → ℤ) := Φ.R.filter (fun γ => ∀ k ∈ N, γ k = γ₀ k)

section
variable {s : B → ℝ} {Φ : Datum B} {r : ℕ} {v : Fin r → B} {N : Finset B} (c : Ch Φ r v N)
include c

theorem Ch.sum (f : B → ℤ) (hf : ∀ k ∈ N, f k = 0) : ∑ k, f k = ∑ a, f (v a) := by
  rw [← Finset.sum_image (s := Finset.univ) (g := v) (f := f) (fun a _ b _ h => c.inj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  apply hf
  by_contra h
  obtain ⟨a, ha⟩ := (c.hN k).mp h
  exact hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)

theorem Ch.nm (a : Fin r) : v a ∉ N := (c.hN _).mpr ⟨a, rfl⟩

theorem Ch.U_v (u : Fin r → ℤ) (a : Fin r) : Uv v u (v a) = u a := by
  simp only [Uv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, c.inj.eq_iff]
  simp

theorem Ch.U_N (u : Fin r → ℤ) {k : B} (hk : k ∈ N) : Uv v u k = 0 := by
  simp only [Uv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [if_neg, mul_zero]; rintro rfl; exact c.nm a hk

omit c in
theorem val_U (Y : B → ℤ) (u : Fin r → ℤ) : val Y (Uv v u) = ∑ a, u a * Y (v a) := by
  rw [Uv, val_sum_right]
  exact Finset.sum_congr rfl (fun a _ => by rw [val_smul, val_single])

theorem Ch.eq_U {z : B → ℤ} (hz : ∀ k ∈ N, z k = 0) : z = Uv v (fun a => z (v a)) := by
  funext k
  by_cases hk : k ∈ N
  · rw [hz k hk, c.U_N _ hk]
  · obtain ⟨a, rfl⟩ := (c.hN k).mp hk
    rw [c.U_v]

theorem Ch.P_U (u : Fin r → ℤ) (b : Fin r) : Pv Φ v (Uv v u) b = ∑ a, u a * C r b a := by
  unfold Pv; rw [val_U]; exact Finset.sum_congr rfl (fun a _ => by rw [c.hC])

theorem Ch.zero (hr : r ≤ 4) {z : B → ℤ} (hz : ∀ k ∈ N, z k = 0) (h0 : ∀ a, Pv Φ v z a = 0) : z = 0 := by
  have h1 := c.eq_U hz
  have h2 : ∀ b, z (v b) = 0 := by
    intro b
    have h3 : ∑ c', Pv Φ v z c' * D r c' b = ((r : ℤ) + 1) * z (v b) := by
      have : ∀ c', Pv Φ v z c' * D r c' b = ∑ a, z (v a) * (C r a c' * D r c' b) := by
        intro c'
        conv_lhs => rw [h1]
        rw [c.P_U, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a _ => by rw [C_symm]; ring)
      rw [Finset.sum_congr rfl (fun c' _ => this c'), Finset.sum_comm]
      simp only [← Finset.mul_sum, CD r hr]
      simp [mul_comm]
    rw [Finset.sum_eq_zero (fun a _ => by rw [h0 a, zero_mul])] at h3
    have : ((r : ℤ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h3.symm).resolve_left this
  rw [h1]; funext k; simp [Uv, h2]

/-- The segments are roots. -/
theorem Ch.seg_root (hr : r ≤ 4) (i : Fin r) : ∀ n : ℕ, ∀ j : Fin r, i ≤ j → j.val = i.val + n → Uv v (iv i j) ∈ Φ.R := by
  intro n
  induction n with
  | zero =>
    intro j h1 h2
    have : j = i := Fin.ext (by omega)
    subst this
    have : Uv v (iv j j) = Pi.single (v j) 1 := by
      unfold Uv; rw [Finset.sum_eq_single j]
      · rw [iv_one, if_pos rfl, one_smul]
      · intro a _ ha; rw [iv_one, if_neg ha, zero_smul]
      · simp
    rw [this]; exact Φ.simple_mem _
  | succ n ih =>
    intro k h1 h2
    let j : Fin r := ⟨i.val + n, by omega⟩
    have hij : i ≤ j := by change i.val ≤ i.val + n; omega
    obtain ⟨h3, h4⟩ := iv_step r hr i j k hij (by change i.val + n + 1 = _; omega)
    have h5 := Φ.refl_mem _ (Φ.simple_mem (v k)) _ (ih j hij rfl)
    have h6 : val (Φ.cor (Pi.single (v k) 1)) (Uv v (iv i j)) = -1 := by rw [← h3]; exact c.P_U _ _
    rw [h6] at h5
    convert h5 using 1
    have : Uv v (iv i k) = Uv v (iv i j) + Pi.single (v k) 1 := by
      unfold Uv
      simp only [h4, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul]
      simp
    rw [this]; module

theorem Ch.segm (hr : r ≤ 4) {i j : Fin r} (hij : i ≤ j) : Uv v (iv i j) ∈ Φ.R :=
  c.seg_root hr i (j.val - i.val) j hij (by have : i.val ≤ j.val := hij; omega)

theorem Ch.P_rf (γ : B → ℤ) (a : Fin r) : Pv Φ v (rf Φ (Pi.single (v a) 1) γ) = ref a (Pv Φ v γ) := by
  funext b
  simp only [Pv, rf, ref, val_sub, val_smul, val_single, c.hC]
  rw [C_symm]

theorem Ch.kap_eq (hr : r ≤ 4) {γ γ' : B → ℤ} (h : ∀ k ∈ N, γ k = γ' k) : kap (Pv Φ v γ) = kap (Pv Φ v γ') := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  have h1 := c.eq_U (z := γ - γ') (fun k hk => by simp [h k hk])
  have h2 : ∀ a : Fin r, ((a.val : ℤ) + 1) * Pv Φ v γ a - ((a.val : ℤ) + 1) * Pv Φ v γ' a =
      ∑ b, (γ - γ') (v b) * (((a.val : ℤ) + 1) * C r a b) := by
    intro a
    have h3 : Pv Φ v γ a - Pv Φ v γ' a = Pv Φ v (γ - γ') a := (val_sub _ _ _).symm
    rw [← mul_sub, h3]
    conv_lhs => rw [h1]
    rw [c.P_U, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  rw [Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_comm]
  refine Finset.dvd_sum (fun b _ => ?_)
  rw [← Finset.mul_sum, kC r hr]
  refine Dvd.dvd.mul_left ?_ _
  split_ifs
  · exact dvd_rfl
  · exact dvd_zero _

end

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {r : ℕ} {v : Fin r → B} {N : Finset B} (c : Ch Φ r v N)
include m c

/-- The values of a root off the chain. -/
theorem Ch.al (h : SL M s Φ) (hr : r ≤ 4) {γ : B → ℤ} (hγ : γ ∈ RN Φ N) : Al (Pv Φ v γ) := by
  obtain ⟨hR, k, hk, hk0⟩ := Finset.mem_filter.mp hγ
  intro i j hij
  have h1 := c.segm hr hij
  have h2 : seg (Pv Φ v γ) i j = val (Φ.cor (Uv v (iv i j))) γ := by
    rw [pr_symm m h h1 hR, val_U, seg, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have : Pv Φ v γ a = Φ.cor γ (v a) := by
      unfold Pv; rw [pr_symm m h (Φ.simple_mem _) hR, val_single]
    rw [this]; unfold iv; split_ifs <;> simp
  rw [h2]
  refine ⟨pr_ge m h h1 hR (fun he => hk0 ?_), pr_le m h h1 hR (fun he => hk0 ?_)⟩
  · have := congrFun he k; rw [Pi.add_apply, c.U_N _ hk] at this; simpa using this
  · rw [← he, c.U_N _ hk]

theorem Ch.ps_of (h : SL M s Φ) (hr : r ≤ 4) {γ : B → ℤ} (hγ : γ ∈ RN Φ N) : ∃ q : Fin r → Fin 3, ps q = Pv Φ v γ := by
  apply ps_small
  intro a
  have := c.al m h hr hγ a a le_rfl
  have h1 : seg (Pv Φ v γ) a a = Pv Φ v γ a := by
    unfold seg
    rw [show Finset.univ.filter (fun c => a ≤ c ∧ c ≤ a) = {a} by
      ext b; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => le_antisymm h.2.2 h.2.1, fun h => by subst h; exact ⟨Finset.mem_univ _, le_rfl, le_rfl⟩⟩, Finset.sum_singleton]
  rwa [h1] at this

omit m in
theorem kap_range {p : Fin r → ℤ} : kap p ∈ Finset.Icc (0 : ℤ) r := by
  have h0 : (0 : ℤ) < r + 1 := by positivity
  rw [Finset.mem_Icc]
  exact ⟨Int.emod_nonneg _ h0.ne', by have := Int.emod_lt_of_pos (∑ a : Fin r, ((a.val : ℤ) + 1) * p a) h0; unfold kap; omega⟩

/-- **The weight sum over the roots that agree off the chain is one.** -/
theorem Ch.sum_Sp (h : SL M s Φ) (hr : r ≤ 4) {γ₀ : B → ℤ} (hγ₀ : γ₀ ∈ RN Φ N) : ∑ γ ∈ Sp Φ N γ₀, F r (Pv Φ v γ) = 8 := by
  obtain ⟨hR, k, hk, hk0⟩ := Finset.mem_filter.mp hγ₀
  have hsub : ∀ γ ∈ Sp Φ N γ₀, γ ∈ RN Φ N := fun γ hγ => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨h1, k, hk, by rw [h2 k hk]; exact hk0⟩
  let Q : (Fin r → ℤ) → Prop := fun p => ∃ γ ∈ Sp Φ N γ₀, Pv Φ v γ = p
  have hQ : ∀ a p, Q p → Q (ref a p) := by
    rintro a p ⟨γ, hγ, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
    refine ⟨rf Φ (Pi.single (v a) 1) γ, Finset.mem_filter.mpr ⟨rf_mem Φ (Φ.simple_mem _) h1, fun l hl => ?_⟩, c.P_rf γ a⟩
    have hla : l ≠ v a := by rintro rfl; exact c.nm a hl
    simp [rf, hla, h2 l hl]
  have href : ∀ a (p : Fin r → ℤ), ref a (ref a p) = p := by
    intro a p; funext b
    have : C r a a = 2 := by simp [C]
    simp only [ref, this]; ring
  have hdom : ∀ a p, Q p ↔ Q (dom p a) := by
    intro a p; unfold dom; split_ifs
    · exact ⟨hQ a p, fun h3 => by have := hQ a _ h3; rwa [href] at this⟩
    · exact Iff.rfl
  have hfold : ∀ (l : List (Fin r)) p, Q p ↔ Q (l.foldl dom p) := by
    intro l; induction l with
    | nil => intro p; exact Iff.rfl
    | cons a l ih => intro p; rw [List.foldl_cons, ← ih]; exact hdom a p
  obtain ⟨q₀, hq₀⟩ := c.ps_of m h hr hγ₀
  have hself : γ₀ ∈ Sp Φ N γ₀ := Finset.mem_filter.mpr ⟨hR, fun _ _ => rfl⟩
  have hcan : Q (can r (kap (Pv Φ v γ₀))) := by
    rw [← hq₀, ← to_can r hr q₀ (by rw [hq₀]; exact c.al m h hr hγ₀), ← hfold]
    exact ⟨γ₀, hself, hq₀.symm⟩
  have himg : (Sp Φ N γ₀).image (Pv Φ v) = ((Finset.univ : Finset (Fin r → Fin 3)).filter (fun p => Al (ps p) ∧ kap (ps p) = kap (Pv Φ v γ₀))).image ps := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      obtain ⟨q, hq⟩ := c.ps_of m h hr (hsub γ hγ)
      refine ⟨q, ⟨by rw [hq]; exact c.al m h hr (hsub γ hγ), ?_⟩, hq⟩
      rw [hq]; exact c.kap_eq hr (Finset.mem_filter.mp hγ).2
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      have h3 : Q (ps q) := by rw [hfold (word r), to_can r hr q h1, h2]; exact hcan
      exact h3
  have hinj : ∀ γ ∈ Sp Φ N γ₀, ∀ γ' ∈ Sp Φ N γ₀, Pv Φ v γ = Pv Φ v γ' → γ = γ' := by
    intro γ hγ γ' hγ' he
    rw [← sub_eq_zero]
    refine c.zero hr (fun l hl => ?_) (fun a => ?_)
    · rw [Pi.sub_apply, (Finset.mem_filter.mp hγ).2 l hl, (Finset.mem_filter.mp hγ').2 l hl, sub_self]
    · have := congrFun he a; unfold Pv at this ⊢; rw [val_sub, this, sub_self]
  rw [← F_sum r hr _ (kap_range c), ← Finset.sum_image (g := Pv Φ v) (f := F r) hinj, himg, Finset.sum_image (fun p _ q _ h => ps_inj h)]

/-- **Proportional roots off the chain agree up to the sign.** -/
theorem Ch.prop_sign (h : SL M s Φ) (hr : r ≤ 4) {γ γ' : B → ℤ} (hγ : γ ∈ RN Φ N) (hγ' : γ' ∈ RN Φ N)
    (hp : ∀ k ∈ N, ∀ l ∈ N, γ' l * γ k = γ' k * γ l) : (∀ k ∈ N, γ' k = γ k) ∨ (∀ k ∈ N, γ' k = -γ k) := by
  obtain ⟨hR, k, hk, hk0⟩ := Finset.mem_filter.mp hγ
  obtain ⟨hR', k', hk', hk0'⟩ := Finset.mem_filter.mp hγ'
  have hb0 : γ' k ≠ 0 := by
    intro h0
    have := hp k hk k' hk'
    rw [h0, zero_mul] at this
    rcases mul_eq_zero.mp this with h1 | h1; exacts [hk0' h1, hk0 h1]
  let dp : (B → ℤ) → Fin r → ℤ := fun γ a => ∑ b, D r a b * Pv Φ v γ b
  let yv : (B → ℤ) → B → ℤ := fun γ => ((r : ℤ) + 1) • γ - Uv v (dp γ)
  have hy0 : ∀ γ a, val (Φ.cor (Pi.single (v a) 1)) (yv γ) = 0 := by
    intro γ a
    have e1 : val (Φ.cor (Pi.single (v a) 1)) (Uv v (dp γ)) = ∑ b, dp γ b * C r a b := c.P_U _ _
    have e2 : ∑ b, dp γ b * C r a b = ((r : ℤ) + 1) * Pv Φ v γ a := by
      have : ∀ b, dp γ b * C r a b = ∑ d, Pv Φ v γ d * (C r a b * D r b d) := fun b => by
        simp only [dp]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun d _ => by ring)
      rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_comm]
      simp only [← Finset.mul_sum, CD r hr]
      simp [mul_comm]
    simp only [yv, val_sub, val_smul]
    rw [e1, e2]; unfold Pv; ring
  have hcor : ∀ γ ∈ Φ.R, ∀ a, Φ.cor γ (v a) = Pv Φ v γ a := fun γ hγ a => by
    unfold Pv; rw [pr_symm m h (Φ.simple_mem _) hγ, val_single]
  have hX : ∀ γ ∈ Φ.R, ∀ γ₁, val (Φ.cor γ) (yv γ₁) = ((r : ℤ) + 1) * val (Φ.cor γ) γ₁ - ∑ a, ∑ b, D r a b * Pv Φ v γ₁ b * Pv Φ v γ a := by
    intro γ hγ γ₁
    simp only [yv, val_sub, val_smul, val_U]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hcor γ hγ]; simp only [dp]; rw [Finset.sum_mul]
  have hsymm : val (Φ.cor γ') (yv γ) = val (Φ.cor γ) (yv γ') := by
    rw [hX _ hR', hX _ hR, pr_symm m h hR' hR]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [D_symm]; ring))
  have hself : ∀ γ ∈ RN Φ N, val (Φ.cor γ) (yv γ) = 2 * ((r : ℤ) + 1) - kap (Pv Φ v γ) * (r + 1 - kap (Pv Φ v γ)) := by
    intro γ hγ
    have hR := (Finset.mem_filter.mp hγ).1
    obtain ⟨q, hq⟩ := c.ps_of m h hr hγ
    have h1 := norm_eq r hr q (by rw [hq]; exact c.al m h hr hγ)
    rw [hq] at h1
    rw [hX γ hR, Φ.cor_self γ hR, h1]; ring
  have hlin : ∀ γ₁, γ k * val (Φ.cor γ') (yv γ₁) = γ' k * val (Φ.cor γ) (yv γ₁) := by
    intro γ₁
    rw [pr_expand m h hR', pr_expand m h hR, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ N
    · have := hp k hk i hi
      calc _ = (γ' i * γ k) * val (Φ.cor (Pi.single i 1)) (yv γ₁) := by ring
        _ = _ := by rw [this]; ring
    · obtain ⟨a, rfl⟩ := (c.hN i).mp hi
      rw [hy0]; ring
  have e1 := hlin γ
  have e2 := hlin γ'
  rw [← hsymm] at e2
  rw [hself γ hγ] at e1
  rw [hself γ' hγ'] at e2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.mp (kap_range c (p := Pv Φ v γ))).1
  obtain ⟨n', hn'⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.mp (kap_range c (p := Pv Φ v γ'))).1
  have hnr : n ≤ r := by have := (Finset.mem_Icc.mp (kap_range c (p := Pv Φ v γ))).2; rw [hn] at this; exact_mod_cast this
  have hnr' : n' ≤ r := by have := (Finset.mem_Icc.mp (kap_range c (p := Pv Φ v γ'))).2; rw [hn'] at this; exact_mod_cast this
  rw [hn] at e1; rw [hn'] at e2
  have nsq := not_sq r hr n hnr n' hnr'
  have bnd : ∀ n : ℕ, n ≤ r → 0 < 2 * ((r : ℤ) + 1) - n * (r + 1 - n) ∧ 2 * ((r : ℤ) + 1) - n * (r + 1 - n) ≤ 10 := by
    intro n hn
    have : (n : ℤ) ≤ r := by exact_mod_cast hn
    have h4 : (r : ℤ) ≤ 4 := by exact_mod_cast hr
    have h5 : (0 : ℤ) ≤ n := by positivity
    constructor
    · nlinarith [sq_nonneg (2 * (n : ℤ) - r - 1)]
    · nlinarith [mul_nonneg h5 (by linarith : (0 : ℤ) ≤ r + 1 - n)]
  obtain ⟨b1, b2⟩ := bnd n hnr
  obtain ⟨b3, b4⟩ := bnd n' hnr'
  push_cast at e1 e2
  generalize 2 * ((r : ℤ) + 1) - n * (r + 1 - n) = E at *
  generalize 2 * ((r : ℤ) + 1) - n' * (r + 1 - n') = E' at *
  generalize val (Φ.cor γ') (yv γ) = X at *
  -- a X = b E, a E' = b X
  have hEE : E = E' := by
    have h5 : X ^ 2 = E * E' := by
      have : (γ k * γ' k) * (X ^ 2) = (γ k * γ' k) * (E * E') := by
        calc _ = (γ k * X) * (γ' k * X) := by ring
          _ = _ := by rw [e1, ← e2]; ring
      exact mul_left_cancel₀ (mul_ne_zero hk0 hb0) this
    refine nsq X.natAbs ?_ ?_
    · have h6 : X ^ 2 ≤ 10 ^ 2 := by rw [h5]; nlinarith
      have := abs_le_of_sq_le_sq h6 (by norm_num)
      rw [Int.abs_eq_natAbs] at this
      omega
    · rw [Int.natCast_natAbs, sq_abs]; exact h5
  subst hEE
  have h6 : (γ' k - γ k) * (γ' k + γ k) = 0 := by
    have : E * ((γ' k - γ k) * (γ' k + γ k)) = 0 := by
      have h7 : γ' k * (γ' k * E) = γ k * (γ k * E) := by
        rw [← e1, e2]; ring
      linarith
    exact (mul_eq_zero.mp this).resolve_left b1.ne'
  rcases mul_eq_zero.mp h6 with h7 | h7
  · left; intro l hl
    have := hp k hk l hl
    rw [show γ' k = γ k by linarith, mul_comm] at this
    exact mul_left_cancel₀ hk0 this
  · right; intro l hl
    have := hp k hk l hl
    rw [show γ' k = -γ k by linarith] at this
    have : γ k * γ' l = γ k * (-γ l) := by linarith
    exact mul_left_cancel₀ hk0 this

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms U93Pat
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {N : Finset B}
include m

omit m in
theorem bf_N (γ : B → ℤ) {x : B →₀ ℝ} (hx : x ∈ Λ N) : Bf (sv s γ) x = ∑ k ∈ N, (γ k : ℝ) * (s k * Bf (α k) x) := by
  rw [sv, map_sum, LinearMap.sum_apply]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ N)
  · intro k hk
    rw [map_smul, LinearMap.smul_apply, (HXP2CFACEAux.mem_YU cs N x).mp hx k (Finset.mem_sdiff.mp hk).2, smul_zero]
  · intro k _; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

omit m in
theorem ker_same {γ γ' : B → ℤ} (h : (∀ k ∈ N, γ' k = γ k) ∨ (∀ k ∈ N, γ' k = -γ k)) : Λ N ⊓ ker cs s γ' = Λ N ⊓ ker cs s γ := by
  ext x
  simp only [Submodule.mem_inf, mem_ker]
  refine and_congr_right (fun hx => ?_)
  rw [bf_N γ hx, bf_N γ' hx]
  rcases h with h | h
  · rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]
  · rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk, Int.cast_neg, neg_mul] : ∀ k ∈ N, (γ' k : ℝ) * (s k * Bf (α k) x) = -((γ k : ℝ) * (s k * Bf (α k) x))),
      Finset.sum_neg_distrib, neg_eq_zero]

theorem off_N {γ : B → ℤ} (hle : ¬ Λ N ≤ ker cs s γ) : ∃ k ∈ N, γ k ≠ 0 := by
  by_contra! hc
  apply hle
  intro x hx
  rw [mem_ker, bf_N γ hx]
  exact Finset.sum_eq_zero (fun k hk => by rw [hc k hk]; simp)

theorem off_N' {γ : B → ℤ} (h : ∃ k ∈ N, γ k ≠ 0) : ¬ Λ N ≤ ker cs s γ := by
  obtain ⟨k, hk, h3⟩ := h
  intro hle
  exact h3 (kz_std m N (fun x hx => mem_ker.mp (hle hx)) k hk)

theorem wall_N {γ : B → ℤ} (hγ : γ ∈ RN Φ N) : Λ N ⊓ ker cs s γ ∈ HXP53AAux.wallsOf cs (Λ N) := by
  obtain ⟨hγ, h⟩ := Finset.mem_filter.mp hγ
  rw [HXP53AAux.mem_wallsOf]
  have hnle := off_N' m h
  refine ⟨?_, inf_le_left, ?_⟩
  · obtain ⟨r, h1, h2⟩ := root_mirror m hγ
    obtain ⟨T, hT, he⟩ := std_flat (cs := cs) N
    refine ⟨insert r T, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact h1
      · exact hT t ht
    · have e : ker cs s γ = PRINTBR.fixSp cs r := by ext x; rw [mem_ker, h2]
      rw [e, he, Finset.iInf_insert, inf_comm]
  · let f : (Λ N) →ₗ[ℝ] ℝ := (F16.CoxeterMatrix.geometricForm M (sv s γ)).domRestrict (Λ N)
    have hf : f ≠ 0 := by
      intro h0
      apply hnle
      intro x hx
      exact mem_ker.mpr (DFunLike.congr_fun h0 ⟨x, hx⟩)
    have hr : Module.finrank ℝ (LinearMap.range f) = 1 := by
      rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hf), finrank_top, Module.finrank_self]
    have h1 := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := Λ N) (V₂ := ℝ) f
    have h2 : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (Λ N ⊓ ker cs s γ : 𝒮) := by
      have e : (LinearMap.ker f).map (Λ N).subtype = Λ N ⊓ ker cs s γ := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, mem_ker.mpr hy⟩
        · rintro ⟨hx, hx'⟩; exact ⟨⟨x, hx⟩, mem_ker.mp hx', rfl⟩
      rw [← e]
      exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
    omega

theorem prop_N {γ γ' : B → ℤ} (he : Λ N ⊓ ker cs s γ = Λ N ⊓ ker cs s γ') {k l : B} (hk : k ∈ N) (hl : l ∈ N) :
    γ' l * γ k = γ' k * γ l := by
  by_cases hkl : k = l
  · subst hkl; ring
  obtain ⟨x, hx⟩ := HXP2CFACEAux.exists_dual cs (fun a => if a = l then (γ k : ℝ) * s k else if a = k then -((γ l : ℝ) * s l) else 0)
  have hxN : x ∈ Λ N := by
    rw [HXP2CFACEAux.mem_YU]
    intro a ha
    rw [hx, ite_eq_right (fun h : a = l => ha (by rw [h]; exact hl)), ite_eq_right (fun h : a = k => ha (by rw [h]; exact hk))]
  have ev : ∀ δ : B → ℤ, Bf (sv s δ) x = ((δ l * γ k - δ k * γ l : ℤ) : ℝ) * (s k * s l) := by
    intro δ
    rw [sv, map_sum, LinearMap.sum_apply]
    have e1 : ∀ a, Bf (((δ a : ℝ) * s a) • α a) x = (if a = l then (δ l * s l) * (γ k * s k) else 0) + (if a = k then -((δ k * s k) * (γ l * s l)) else 0) := by
      intro a
      rw [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
      by_cases ha : a = l
      · subst ha; simp [Ne.symm hkl]
      · by_cases hb : a = k
        · subst hb; simp [ha]
        · simp [ha, hb]
    simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast; ring
  have h1 : x ∈ Λ N ⊓ ker cs s γ := ⟨hxN, mem_ker.mpr (by rw [ev]; simp [mul_comm])⟩
  rw [he] at h1
  have h2 := mem_ker.mp h1.2
  rw [ev] at h2
  have h3 := (mul_eq_zero.mp h2).resolve_right (mul_pos (m.pos k) (m.pos l)).ne'
  have h4 : γ' l * γ k - γ' k * γ l = 0 := by exact_mod_cast h3
  linarith

theorem rep_N {H : 𝒮} (hH : H ∈ HXP53AAux.wallsOf cs (Λ N)) : ∃ γ ∈ RN Φ N, Λ N ⊓ ker cs s γ = H := by
  obtain ⟨h1, h2, h3⟩ := (HXP53AAux.mem_wallsOf cs).mp hH
  obtain ⟨T, hT, he⟩ := h1
  have hex : ∃ t ∈ T, ¬ Λ N ≤ PRINTBR.fixSp cs t := by
    by_contra! hc
    have : Λ N ≤ H := by rw [he]; exact le_iInf₂ hc
    have := le_antisymm h2 this
    rw [this] at h3; omega
  obtain ⟨t, ht, hnt⟩ := hex
  obtain ⟨γ, hγ, hx⟩ := mirror_root m (hT t ht)
  have e : ker cs s γ = PRINTBR.fixSp cs t := by ext x; rw [mem_ker, hx]
  have hoff := off_N m (N := N) (γ := γ) (by rw [e]; exact hnt)
  have hγN : γ ∈ RN Φ N := Finset.mem_filter.mpr ⟨hγ, hoff⟩
  refine ⟨γ, hγN, ?_⟩
  have h5 := (HXP53AAux.mem_wallsOf cs).mp (wall_N m hγN)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · refine le_inf h2 ?_
    rw [e, he]; exact iInf₂_le t ht
  · omega

variable {r : ℕ} {v : Fin r → B} (c : Ch Φ r v N)
include c

theorem Ch.wall_sum (h : SL M s Φ) (hr : r ≤ 4) : ∑ γ ∈ RN Φ N, F r (Pv Φ v γ) = 16 * (HXP53AAux.wallsOf cs (Λ N)).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ => Λ N ⊓ ker cs s γ) (fun γ hγ => wall_N m hγ)]
  rw [Finset.sum_congr rfl (g := fun _ => (16 : ℤ)), Finset.sum_const, nsmul_eq_mul, mul_comm]
  intro H hH
  obtain ⟨γ, hγ, rfl⟩ := rep_N m hH
  obtain ⟨hR, k, hk, hk0⟩ := Finset.mem_filter.mp hγ
  have hneg : -γ ∈ RN Φ N := Finset.mem_filter.mpr ⟨neg_mem Φ hR, k, hk, by simpa using hk0⟩
  have he : (RN Φ N).filter (fun γ' => Λ N ⊓ ker cs s γ' = Λ N ⊓ ker cs s γ) = Sp Φ N γ ∪ Sp Φ N (-γ) := by
    ext γ'
    simp only [Finset.mem_filter, Finset.mem_union, Sp]
    constructor
    · rintro ⟨h1, h2⟩
      rcases c.prop_sign m h hr hγ h1 (fun k hk l hl => prop_N m h2.symm hk hl) with h3 | h3
      · exact Or.inl ⟨(Finset.mem_filter.mp h1).1, h3⟩
      · exact Or.inr ⟨(Finset.mem_filter.mp h1).1, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Finset.mem_filter.mpr ⟨h1, k, hk, by rw [h2 k hk]; exact hk0⟩, ker_same (Or.inl h2)⟩
      · exact ⟨Finset.mem_filter.mpr ⟨h1, k, hk, by rw [h2 k hk]; simpa using hk0⟩, ker_same (Or.inr h2)⟩
  have hd : Disjoint (Sp Φ N γ) (Sp Φ N (-γ)) := by
    rw [Finset.disjoint_left]
    intro δ h1 h2
    have e1 := (Finset.mem_filter.mp h1).2 k hk
    have e2 := (Finset.mem_filter.mp h2).2 k hk
    rw [Pi.neg_apply] at e2; omega
  rw [he, Finset.sum_union hd, c.sum_Sp m h hr hγ, c.sum_Sp m h hr hneg]; norm_num

/-- The roots of the chain. -/
theorem Ch.in_part (h : SL M s Φ) (hr : r ≤ 4) (h1 : 1 ≤ r) :
    ∑ γ ∈ Φ.R.filter (fun γ => ¬ ∃ k ∈ N, γ k ≠ 0), F r (Pv Φ v γ) = -8 * r * (r + 1) + 8 * (r - 1) * (r - 2) := by
  rw [← in_sum r hr h1]
  have hPU : ∀ u : Fin r → ℤ, Pv Φ v (Uv v u) = fun a => ∑ b, u b * C r a b := fun u => by funext a; exact c.P_U u a
  have hinj : Function.Injective (fun q : Fin r → Fin 3 => Uv v (ps q)) := by
    intro q q' he
    apply ps_inj
    funext a
    have := congrFun he (v a)
    simpa only [c.U_v] using this
  have himg : Φ.R.filter (fun γ => ¬ ∃ k ∈ N, γ k ≠ 0) = ((Finset.univ : Finset (Fin r → Fin 3)).filter (fun u => QQ (ps u) = 2)).image (fun q => Uv v (ps q)) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hR, h2⟩
      push Not at h2
      have h3 := c.eq_U h2
      have hQ : QQ (fun a => γ (v a)) = 2 := by
        have h4 := Φ.cor_self γ hR
        rw [pr_expand m h hR, c.sum _ (fun k hk => by rw [h2 k hk, zero_mul])] at h4
        rw [← h4]; unfold QQ
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.mul_sum]
        congr 1
        have : val (Φ.cor (Pi.single (v a) 1)) γ = Pv Φ v (Uv v (fun a => γ (v a))) a := by rw [← h3]; rfl
        rw [this, hPU]
      obtain ⟨q, hq⟩ := ps_small (small_of_norm r hr _ hQ)
      exact ⟨q, by rw [hq]; exact hQ, by rw [hq]; exact h3.symm⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, fun ⟨k, hk, h2⟩ => h2 (c.U_N _ hk)⟩
      obtain ⟨i, j, hij, h2 | h2⟩ := root_seg r hr q hq
      · rw [h2]; exact c.segm hr hij
      · have : Uv v (-iv i j) = - Uv v (iv i j) := by simp [Uv, Finset.sum_neg_distrib]
        rw [h2, this]; exact neg_mem Φ (c.segm hr hij)
  rw [himg, Finset.sum_image (fun q _ q' _ he => hinj he)]
  exact Finset.sum_congr rfl (fun q _ => by rw [hPU])

end

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))
  {N : Finset B} {r : ℕ} {v : Fin r → B} (c : Ch Φ r v N)

include A c in
/-- **The number of walls of a flat of type `A_r`.** With `n` the rank, `h` the sum of all marks and `M = 3 + 2 s + b` the greatest mark. -/
theorem card_walls_A (hr : r ≤ 4) (h1 : 1 ≤ r) :
    2 * ((HXP53AAux.wallsOf cs (Λ N)).card : ℤ) =
      ((Fintype.card B : ℤ) - 2 * r) * (1 + ∑ i, (mk i : ℤ)) + (r - 1) * (r - 2) * (2 + 2 * A.s + A.b) + r * (r + 1) := by
  have e1 := Finset.sum_filter_add_sum_filter_not Φ.R (fun γ => ∃ k ∈ N, γ k ≠ 0) (fun γ => F r (Pv Φ v γ))
  have e2 := c.wall_sum m h hr
  unfold RN at e2
  rw [e2, c.in_part m h hr h1] at e1
  have h0 : 0 < r := h1
  have e3 : ∑ γ ∈ Φ.R, F r (Pv Φ v γ) = 8 * Φ.R.card - 4 * r * (4 * (1 + ∑ i, (mk i : ℤ))) + (r - 1) * (r - 2) * (8 * (3 + 2 * A.s + A.b)) := by
    have e4 := en_marks m I h hm hmp hmax (Φ.simple_mem (v ⟨0, h0⟩))
    unfold En at e4
    have e5 : ((r : ℤ) - 1) * (r - 2) * ∑ γ ∈ Φ.R, co (Pv Φ v γ) 0 ^ 2 * co (Pv Φ v γ) 2 ^ 2 = (r - 1) * (r - 2) * (8 * (3 + 2 * A.s + A.b)) := by
      by_cases h3 : 2 < r
      · congr 1
        have h4 : val (Φ.cor (Pi.single (v ⟨0, h0⟩) 1)) (Pi.single (v ⟨2, h3⟩) 1) = 0 := by
          rw [val_single, c.hC]; simp [C]
        rw [← (T4_mark m I h h2 hm hmp hmax A (Φ.simple_mem _) (Φ.simple_mem _) h4).1]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        simp only [co, h0, h3, dif_pos]; rfl
      · have : r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl <;> norm_num
    rw [← e5, ← e4, Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    have : co (Pv Φ v γ) 0 = val (Φ.cor (Pi.single (v ⟨0, h0⟩) 1)) γ := by simp only [co, h0, dif_pos]; rfl
    rw [← this]; unfold F; ring
  rw [e3, card_R m I h hm hmp hmax] at e1
  linarith

end
end L93Glue

namespace L93Arms
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {E : Ext I}

/-- **The form is invertible modulo `t`** (`t = 5`, `b = 0`). -/
theorem Std.ker5 (A : Std E) (t : ℤ) (ht : t = 5 ∧ A.b = 0) (v : I → ℤ) (ho : t ∣ v E.o)
    (hv : ∀ i, i ≠ E.o → t ∣ ∑ j, E.C i j * v j) : ∀ i, t ∣ v i := by
  have hp0 := A.p0; have hp1 := A.p1; have hp2 := A.p2; have hsb := A.hsb; have hb := A.hb
  have hP := A.hp
  have yo : ∀ a k, k < A.p a → (a ≠ 0 ∨ k + 1 < A.p a) → A.y a k ≠ E.o := by
    intro a k hk h he
    rw [A.ho] at he
    by_cases h1 : 1 ≤ k
    · obtain ⟨h2, h3⟩ := A.inj a k 0 (A.p 0 - 1) h1 hk (by omega) (by omega) he
      subst h2; rcases h with h | h
      · exact h rfl
      · omega
    · have : k = 0 := by omega
      rw [this, A.y0] at he
      exact A.ne 0 (A.p 0 - 1) (by omega) (by omega) he.symm
  have hc : A.c ≠ E.o := by
    have := yo 1 0 (by have := hP 1; omega) (Or.inl (by decide)); rwa [A.y0] at this
  have free : ∀ a, a ≠ 0 → ∀ j, j < A.p a → t ∣ v (A.y a (A.p a - 1 - j)) - (1 + j) * v (A.y a (A.p a - 1)) := by
    intro a ha
    have h2 := hP a
    have h := A.lin t v a (v (A.y a (A.p a - 1))) 1 (by omega) (by simp) (by
      have h3 := hv (A.y a (A.p a - 1)) (yo a _ (by omega) (Or.inl ha))
      rw [A.row_end a _ (by omega) (by omega)] at h3
      have e1 : A.p a - 1 - 1 = A.p a - 2 := by omega
      rw [e1] at h3
      have h4 := (dvd_neg).mpr h3
      have h5 : -(2 * v (A.y a (A.p a - 1)) - v (A.y a (A.p a - 2))) = v (A.y a (A.p a - 2)) - ((1 : ℕ) + 1) * v (A.y a (A.p a - 1)) := by push_cast; ring
      rwa [h5] at h4) (fun k h3 h4 => hv _ (yo a k (by omega) (Or.inl ha)))
    simpa using h
  have zero : ∀ j, j < A.p 0 → t ∣ v (A.y 0 (A.p 0 - 1 - j)) - j * v (A.y 0 (A.p 0 - 2)) := by
    have h2 := hP 0
    have h := A.lin t v 0 (v (A.y 0 (A.p 0 - 2))) 0 (by omega) (by simpa [← A.ho] using ho) (by simp)
      (fun k h3 h4 => hv _ (yo 0 k (by omega) (Or.inr h4)))
    simpa using h
  have hcc := hv A.c hc
  rw [A.row_c] at hcc
  have c0 := zero (A.p 0 - 1) (by omega)
  have c0' := zero (A.p 0 - 2) (by omega)
  have c1 := free 1 (by decide) (A.p 1 - 1) (by omega)
  have c1' := free 1 (by decide) (A.p 1 - 2) (by omega)
  have c2 := free 2 (by decide) (A.p 2 - 1) (by omega)
  have c2' := free 2 (by decide) (A.p 2 - 2) (by omega)
  have ee : ∀ a, A.p a - 1 - (A.p a - 1) = 0 ∧ A.p a - 1 - (A.p a - 2) = 1 := fun a => by have := hP a; omega
  rw [(ee _).1, A.y0] at c0 c1 c2
  rw [(ee _).2] at c0' c1' c2'
  have key : t ∣ v (A.y 0 (A.p 0 - 2)) ∧ t ∣ v (A.y 1 (A.p 1 - 1)) ∧ t ∣ v (A.y 2 (A.p 2 - 1)) ∧ t ∣ v A.c := by
    generalize v (A.y 0 (A.p 0 - 2)) = e0 at *
    generalize v (A.y 1 (A.p 1 - 1)) = e1 at *
    generalize v (A.y 2 (A.p 2 - 1)) = e2 at *
    generalize v A.c = x at *
    generalize v (A.y 0 1) = x0 at *
    generalize v (A.y 1 1) = x1 at *
    generalize v (A.y 2 1) = x2 at *
    have fin : ∀ (x e0 e1 e2 a b c : ℤ), t ∣ x → a ∈ ({2} : Finset ℤ) → b ∈ ({3} : Finset ℤ) → c ∈ ({3} : Finset ℤ) →
        t ∣ x - a * e0 → t ∣ x - b * e1 → t ∣ x - c * e2 → t ∣ e0 ∧ t ∣ e1 ∧ t ∣ e2 ∧ t ∣ x := by
      intro x e0 e1 e2 a b c hx ha hb hc h0 h1 h2
      have k : ∀ e a : ℤ, a ∈ ({2, 3} : Finset ℤ) → t ∣ x - a * e → t ∣ e := by
        intro e a ha h
        have h3 := (dvd_sub_right hx).mp h
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        clear h h0 h1 h2 hx
        obtain ⟨rfl, _⟩ := ht; rcases ha with rfl | rfl <;> omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      exact ⟨k e0 a (by simp; tauto) h0, k e1 b (by simp; tauto) h1, k e2 c (by simp; tauto) h2, hx⟩
    rcases A.sb with ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩
    · have r0 : A.p 0 = 3 := by omega
      have r1 : A.p 1 = 3 := by omega
      have r2 : A.p 2 = 3 := by omega
      rw [r0] at c0 c0'; rw [r1] at c1 c1'; rw [r2] at c2 c2'
      push_cast at c0 c0' c1 c1' c2 c2'
      have hx : t ∣ x := by
        have h := dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add (dvd_add (hcc.mul_left 6) (c0'.mul_left 6)) (c1'.mul_left 6)) (c2'.mul_left 6)) (c0.mul_left 3)) (c1.mul_left 4)) (c2.mul_left 4)
        ring_nf at h
        exact h
      clear hcc c0' c1' c2'
      norm_num at c0 c1 c2
      exact fin _ _ _ _ _ _ _ hx (by norm_num) (by norm_num) (by norm_num) c0 c1 c2
    · omega
    · omega
  obtain ⟨k0, k1, k2, kc⟩ := key
  intro i
  by_cases h : i = A.c
  · rw [h]; exact kc
  obtain ⟨a, k, h1, h2, rfl⟩ := A.cover i h
  have e3 : A.p a - 1 - (A.p a - 1 - k) = k := by omega
  have fin3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  rcases fin3 with rfl | rfl | rfl
  · have := zero (A.p 0 - 1 - k) (by omega)
    rw [e3] at this
    exact (dvd_sub_left (k0.mul_left _)).mp this
  · have := free 1 (by decide) (A.p 1 - 1 - k) (by omega)
    rw [e3] at this
    exact (dvd_sub_left (k1.mul_left _)).mp this
  · have := free 2 (by decide) (A.p 2 - 1 - k) (by omega)
    rw [e3] at this
    exact (dvd_sub_left (k2.mul_left _)).mp this

/-- The zero set at `5`: the branch node and the first nodes of two arms. -/
def Std.Shape5 (A : Std E) (R : I → Prop) : Prop := ∃ a, ∀ i, R i ↔ i = A.c ∨ ∃ b, b ≠ a ∧ i = A.y b 1

theorem Std.e6 (A : Std E) (hs : A.s = 0) (hb : A.b = 0) : E.mu A.c = 3 ∧ (∀ a, A.p a = 3) ∧ (∀ a, A.q a = 1) ∧
    (∀ a, E.mu (A.y a 1) = 2) ∧ (∀ i, i ≠ A.c → E.mu i ≤ 2 ∧ (E.mu i = 2 → ∃ a, i = A.y a 1)) := by
  have hM : E.mu A.c = 3 := by have := A.M; rw [hs, hb] at this; simpa using this
  have hq : ∀ a, A.q a = 1 := by
    have h0 := A.q0; have h1 := A.q1; have h3 := A.q2
    rw [hs] at h1; rw [hs, hb] at h3
    intro a; fin_cases a
    · exact h0
    · simpa using h1
    · simpa using h3
  have hp : ∀ a, A.p a = 3 := by
    have h0 := A.p0; have h1 := A.p1; have h3 := A.p2
    rw [hs, hb] at h0; rw [hs, hb] at h1; rw [hb] at h3
    intro a; fin_cases a
    · simpa using h0
    · simpa using h1
    · simpa using h3
  refine ⟨hM, hp, hq, fun a => by rw [A.mark a 1 (by rw [hp]; norm_num), hM, hq]; norm_num, fun i hi => ?_⟩
  obtain ⟨a, j, h3, h4, rfl⟩ := A.cover i hi
  have h5 := A.mark a j h4
  rw [hM, hq a, mul_one] at h5
  refine ⟨by omega, fun h6 => ⟨a, by rw [show j = 1 by omega]⟩⟩

theorem Std.y1_inj (A : Std E) {a b : Fin 3} (h : A.y a 1 = A.y b 1) : a = b :=
  (A.inj a 1 b 1 le_rfl (by have := A.hp a; omega) le_rfl (by have := A.hp b; omega) h).1

theorem Std.y1_c (A : Std E) (a : Fin 3) : A.y a 1 ≠ A.c := A.ne a 1 le_rfl (by have := A.hp a; omega)

theorem Std.pick5 (A : Std E) (hs0 : A.s = 0) (hb0 : A.b = 0) (Z : I → ℤ) (h0 : ∀ i, 0 ≤ Z i) (hs : ∑ i, E.mu i * Z i = 5)
    (hc : 4 ≤ (Finset.univ.filter (fun i => Z i ≠ 0)).card) :
    A.Shape5 (fun i => Z i = 0) ∧ ∀ i, Z i = 0 ∨ Z i = 1 := by
  classical
  obtain ⟨hM, hp, hq, hy, hmu⟩ := A.e6 hs0 hb0
  set S := Finset.univ.filter (fun i => Z i ≠ 0) with hS
  set R := Finset.univ.filter (fun i => Z i = 0) with hR
  have hcard : S.card + R.card = 7 := by
    have := A.card; rw [hs0, hb0] at this; norm_num at this
    rw [← this, ← Finset.card_univ, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => Z i = 0)
  have hsum : ∑ i ∈ R, E.mu i + ∑ i ∈ S, E.mu i = ∑ i, E.mu i :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => Z i = 0) _
  have htot : ∑ k, E.mu k = 12 := by
    have h6 := A.deficits.2.2.2
    rw [hs0, hb0] at h6; push_cast at h6; linarith
  have hS1 : ∑ i ∈ S, E.mu i * Z i = 5 := by
    rw [← hs, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · rfl
    · rw [not_not.mp h, mul_zero]
  have hge : ∀ i ∈ S, E.mu i ≤ E.mu i * Z i := by
    intro i hi
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := h0 i
    have h3 := E.pos i
    nlinarith [show (1 : ℤ) ≤ Z i by omega]
  have hSle : ∑ i ∈ S, E.mu i ≤ 5 := by rw [← hS1]; exact Finset.sum_le_sum hge
  have mR : ∀ i, i ∈ R ↔ Z i = 0 := fun i => by simp [hR]
  have bd : ∀ T : Finset I, A.c ∉ T → ∑ k ∈ T, E.mu k ≤ 2 * T.card := by
    intro T hT
    have := Finset.sum_le_sum (fun k hk => (hmu k (fun he => hT (he ▸ hk))).1 : ∀ k ∈ T, E.mu k ≤ 2)
    rw [Finset.sum_const, nsmul_eq_mul] at this; linarith
  have hcR : A.c ∈ R := by
    by_contra hc'
    have := bd R hc'
    have : (R.card : ℤ) ≤ 3 := by exact_mod_cast (by omega : R.card ≤ 3)
    linarith
  have h6 := Finset.add_sum_erase R (fun k => E.mu k) hcR
  beta_reduce at h6
  rw [hM] at h6
  have hEc : (R.erase A.c).card ≤ 2 := by rw [Finset.card_erase_of_mem hcR]; omega
  have hEc' : ((R.erase A.c).card : ℤ) ≤ 2 := by exact_mod_cast hEc
  have h7 := bd _ (Finset.notMem_erase A.c R)
  have h8 : ∑ k ∈ R.erase A.c, E.mu k = 4 := by linarith
  have h9 : (R.erase A.c).card = 2 := by omega
  have h10 := (Finset.sum_eq_sum_iff_of_le (fun k hk => (hmu k (Finset.ne_of_mem_erase hk)).1)).mp
    (show ∑ k ∈ R.erase A.c, E.mu k = ∑ k ∈ R.erase A.c, 2 by rw [h8, Finset.sum_const, h9]; norm_num)
  have hsub : R.erase A.c ⊆ Finset.univ.image (fun a => A.y a 1) := fun k hk => by
    obtain ⟨a, ha⟩ := (hmu k (Finset.ne_of_mem_erase hk)).2 (h10 k hk)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩
  have h11 : (Finset.univ.image (fun a => A.y a 1)).card = 3 := by
    rw [Finset.card_image_of_injective _ (fun a b h => A.y1_inj h)]; rfl
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Finset.univ.image (fun a => A.y a 1), x ∉ R.erase A.c := by
    by_contra! hc'
    have := Finset.card_le_card (show Finset.univ.image (fun a => A.y a 1) ⊆ R.erase A.c from hc'); omega
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  have h12 : R.erase A.c = (Finset.univ.image (fun a => A.y a 1)).erase (A.y a 1) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => Finset.mem_erase.mpr ⟨fun he => hx' (he ▸ hk), hsub hk⟩) ?_
    rw [Finset.card_erase_of_mem hx, h11, h9]
  constructor
  · refine ⟨a, fun i => ?_⟩
    change Z i = 0 ↔ _
    rw [← mR, ← Finset.insert_erase hcR, h12]
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (h13 | ⟨h13, b, rfl⟩)
      · exact Or.inl h13
      · exact Or.inr ⟨b, fun he => h13 (by rw [he]), rfl⟩
    · rintro (h13 | ⟨b, h13, rfl⟩)
      · exact Or.inl h13
      · exact Or.inr ⟨fun he => h13 (A.y1_inj he), b, rfl⟩
  · intro i
    by_cases hz : Z i = 0
    · exact Or.inl hz
    · right
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
      have h1 : ∑ i ∈ S, E.mu i = ∑ i ∈ S, E.mu i * Z i := by rw [hS1]; linarith
      have h2 := (Finset.sum_eq_sum_iff_of_le hge).mp h1 i hi
      have h3 := E.pos i
      have h4 : E.mu i * (Z i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h5 | h5 <;> omega

theorem Std.shape_o5 (A : Std E) (hs : A.s = 0) (hb : A.b = 0) {R : I → Prop} (h : A.Shape5 R) : ¬ R E.o := by
  obtain ⟨hM, _, _, hy, _⟩ := A.e6 hs hb
  obtain ⟨a, h1⟩ := h
  rw [h1]
  have := E.mu_o
  rintro (h6 | ⟨b, _, h6⟩)
  · rw [h6] at this; omega
  · rw [h6, hy] at this; omega

theorem Std.shape_eq5 (A : Std E) (hs : A.s = 0) (hb : A.b = 0) {Z Z' : I → ℤ} (h : A.Shape5 (fun i => Z i = 0)) (h' : A.Shape5 (fun i => Z' i = 0))
    (hz : ∀ i, Z i = 0 ∨ Z i = 1) (hz' : ∀ i, Z' i = 0 ∨ Z' i = 1)
    (hd : E.mu A.c ∣ ∑ i, Z i * A.u i - ∑ i, Z' i * A.u i) : Z = Z' := by
  classical
  obtain ⟨hM, hp, _, _, _⟩ := A.e6 hs hb
  obtain ⟨a, h3⟩ := h
  obtain ⟨a', h5⟩ := h'
  have ev : ∀ (Z : I → ℤ) a, (∀ i, Z i = 0 ∨ Z i = 1) → (∀ i, Z i = 0 ↔ i = A.c ∨ ∃ b, b ≠ a ∧ i = A.y b 1) →
      ∑ i, Z i * A.u i = ∑ i, A.u i - A.u A.c - (∑ b, A.u (A.y b 1) - A.u (A.y a 1)) := by
    intro Z a hz h3
    have e1 : ∀ i, Z i * A.u i = A.u i - (if i = A.c then A.u A.c else 0) - ∑ b ∈ Finset.univ.erase a, (if i = A.y b 1 then A.u (A.y b 1) else 0) := by
      intro i
      by_cases h6 : i = A.c
      · subst h6; rw [(h3 A.c).mpr (Or.inl rfl), if_pos rfl, Finset.sum_eq_zero (fun b _ => if_neg (A.y1_c b).symm)]; ring
      · by_cases h7 : ∃ b, b ≠ a ∧ i = A.y b 1
        · rw [(h3 i).mpr (Or.inr h7), if_neg h6]
          obtain ⟨b, h8, rfl⟩ := h7
          rw [Finset.sum_eq_single b (fun d _ hd => if_neg (fun he => hd (A.y1_inj he).symm)) (fun hn => absurd (Finset.mem_erase.mpr ⟨h8, Finset.mem_univ b⟩) hn), if_pos rfl]; ring
        · have : Z i = 1 := (hz i).resolve_left (fun h8 => by rcases (h3 i).mp h8 with h9 | h9; exacts [h6 h9, h7 h9])
          rw [this, if_neg h6, Finset.sum_eq_zero (fun b hb => if_neg (fun he => h7 ⟨b, Finset.ne_of_mem_erase hb, he⟩))]; ring
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.sum_comm,
      Finset.sum_congr rfl (fun b _ => by rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] : ∀ b ∈ Finset.univ.erase a, _ = A.u (A.y b 1)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    ring
  rw [ev Z a hz h3, ev Z' a' hz' h5, hM] at hd
  have h7 : (3 : ℤ) ∣ A.u (A.y a 1) - A.u (A.y a' 1) := by
    have e : ∑ i, A.u i - A.u A.c - (∑ b, A.u (A.y b 1) - A.u (A.y a 1)) - (∑ i, A.u i - A.u A.c - (∑ b, A.u (A.y b 1) - A.u (A.y a' 1))) =
      A.u (A.y a 1) - A.u (A.y a' 1) := by ring
    rwa [e] at hd
  obtain ⟨u0, u1, u2⟩ := A.u_val hs
  have v0 := u0 1 (by rw [hp]; norm_num)
  have v1 := u1 1 (by rw [hp]; norm_num)
  have v2 := u2 1 (by rw [hp]; norm_num)
  have haa : a = a' := by
    have f3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
    rcases f3 a with rfl | rfl | rfl <;> rcases f3 a' with rfl | rfl | rfl <;> first
      | rfl
      | (exfalso; simp only [v0, v1, v2] at h7; norm_num at h7)
  subst haa
  funext i
  have hi := (h3 i).trans (h5 i).symm
  rcases hz i with h1 | h1 <;> rcases hz' i with h2 | h2
  · rw [h1, h2]
  · have := hi.mp h1; omega
  · have := hi.mpr h2; omega
  · rw [h1, h2]

end L93Arms

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)
include m
variable {mk : B → ℕ}

/-- Divide by `t` inside the coroot lattice. -/
theorem qv_div5 (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax)) (t : ℤ)
    (ht : t = 5 ∧ A.b = 0) (n : B → ℤ) (hn : ∀ j, t ∣ (∑ i, n i • Φ.cor (Pi.single i 1)) j) : ∀ i, t ∣ n i := by
  have h1 := A.ker5 t ht (fun k => Option.elim k 0 n) (dvd_zero _) (by
    rintro (_ | j) hj
    · exact absurd rfl hj
    · have := hn j
      rwa [← qv_ext m I h h2 hm hmp hmax n j] at this)
  exact fun i => h1 (some i)

theorem qv_sat5 (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax)) (t : ℤ)
    (ht : t = 5 ∧ A.b = 0) {Y : B → ℤ} (hY : QV Φ (t • Y)) : QV Φ Y := by
  obtain ⟨n, hn⟩ := hY
  have h1 := qv_div5 m I h h2 hm hmp hmax A t ht n (fun j => by rw [← hn]; exact Dvd.intro _ rfl)
  choose k hk using h1
  refine ⟨k, ?_⟩
  have h3 : t • Y = t • ∑ i, k i • Φ.cor (Pi.single i 1) := by
    rw [hn, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hk i, mul_smul])
  have ht0 : t ≠ 0 := by omega
  exact smul_right_injective _ ht0 h3

/-- Each point modulo `t` comes from the coroot lattice. -/
theorem qv_lift5 (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax)) (t : ℕ) [NeZero t]
    (ht : (t : ℤ) = 5 ∧ A.b = 0) (y : B → ZMod t) : ∃ Y, QV Φ Y ∧ red t Y = y := by
  let F : (B → ZMod t) →+ (B → ZMod t) :=
    { toFun := fun n j => ∑ i, n i * ((Φ.cor (Pi.single i 1) j : ℤ) : ZMod t)
      map_zero' := by funext j; simp
      map_add' := fun a b => by funext j; simp [add_mul, Finset.sum_add_distrib] }
  have hF : ∀ n : B → ℤ, F (fun i => (n i : ZMod t)) = red t (∑ i, n i • Φ.cor (Pi.single i 1)) := by
    intro n; funext j
    simp only [F, red, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; rfl
  have hlift : ∀ n : B → ZMod t, (fun i => (((n i).val : ℤ) : ZMod t)) = n := by
    intro n; funext i; push_cast; rw [ZMod.natCast_val, ZMod.cast_id]
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    rw [← hlift n, hF] at hn
    have h1 := qv_div5 m I h h2 hm hmp hmax A t ht (fun i => ((n i).val : ℤ)) (fun j => by
      have := congrFun hn j
      simp only [red, Pi.zero_apply] at this
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at this)
    rw [← hlift n]; funext i
    rw [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h1 i
  obtain ⟨n, hn⟩ := (Finite.injective_iff_surjective.mp hinj) y
  exact ⟨_, ⟨fun i => ((n i).val : ℤ), rfl⟩, by rw [← hF, hlift, hn]⟩

end

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

include I h h2 hmp hmax A in
/-- The stabilizer of a point below the wall is the stabilizer of the functional. -/
theorem free_std5 {t : ℕ} (ht0 : 0 < t) (ht : (t : ℤ) = 5 ∧ A.b = 0) {Y : B → ℤ} (hY : ∀ i, 0 ≤ Y i)
    (hlt : ∑ i, (mk i : ℤ) * Y i < t) (w : W) : tw m t w (red t Y) = red t Y ↔ fw m w Y = Y := by
  constructor
  · intro hw
    rw [tw_red] at hw
    have h1 : ∀ i, (t : ℤ) ∣ (fw m w Y - Y) i := by
      intro i
      have := red_eq hw (Pi.single i 1)
      rwa [val_single, val_single] at this
    choose l hl using h1
    have hle : fw m w Y - Y = (t : ℤ) • l := by funext i; rw [hl i]; rfl
    have hq : QV Φ l := qv_sat5 m I h h2 hm hmp hmax A t ht (by rw [← hle]; exact fw_sub m w Y)
    have habs : ∀ β ∈ Φ.R, -(t : ℤ) < val Y β ∧ val Y β < t := by
      have key : ∀ β ∈ Φ.R, (∀ i, 0 ≤ β i) → 0 ≤ val Y β ∧ val Y β < t := by
        intro β hβ hp
        refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hY i)), lt_of_le_of_lt ?_ hlt⟩
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hmax β hβ i) (hY i))
      intro β hβ
      rcases Φ.sign β hβ with hp | hn
      · have := key β hβ hp; omega
      · have := key (-β) (neg_mem Φ hβ) (fun i => by simp only [Pi.neg_apply]; linarith [hn i])
        rw [val_neg] at this; omega
    have hz := small_zero m h hq (fun β hβ => by
      have h3 : val (fw m w Y - Y) β = t * val l β := by
        rw [hle]; simp only [val, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have h4 : val (fw m w Y - Y) β = val (fw m w Y) β - val Y β := by
        simp only [val, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [h4, val_fw] at h3
      have h5 := habs _ (ac_root m w hβ)
      have h6 := habs β hβ
      by_contra hc
      have h7 : (2 : ℤ) ≤ val l β := by omega
      nlinarith)
    rw [hz, smul_zero, sub_eq_zero] at hle
    exact hle
  · intro hw; rw [tw_red, hw]

/-- **The form of a point with a flat of the short dimension.** -/
theorem point_form5 {t : ℕ} (ht : (t : ℤ) = 5) (hs0 : A.s = 0) (hb0 : A.b = 0) {X : 𝒮} (hd : Module.finrank ℝ X = 3)
    {y : B → ZMod t} (hy : mf cs s Φ t y = X) :
    ∃ (w : W) (Y : B → ℤ), tw m t w y = red t Y ∧ QV Φ Y ∧ (∀ i, 0 ≤ Y i) ∧ ∑ i, (mk i : ℤ) * Y i < t ∧
      A.Shape5 (fun k => aff mk t Y k = 0) ∧ (∀ k, aff mk t Y k = 0 ∨ aff mk t Y k = 1) ∧ (Λ (supp Y)).map (σ w) = X := by
  have hb := A.hb
  have ht0 : 0 < t := by omega
  have : NeZero t := ⟨by omega⟩
  have ht' : (t : ℤ) = 5 ∧ A.b = 0 := ⟨ht, hb0⟩
  obtain ⟨Y₀, hq, hr⟩ := qv_lift5 m I h h2 hm hmp hmax A t ht' y
  obtain ⟨Y, w, h1, h3, h4, h5⟩ := normal m h (t := (t : ℤ)) (by exact_mod_cast ht0) Y₀
  have hw : tw m t w y = red t Y := by
    funext i
    have h6 := h1 (Pi.single i 1)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← zv_red, ← zv_red, hr, sub_eq_zero] at h6
    change zv t y _ = _
    rw [h6, zv_single]
  have hf := mf_tw m t w y
  rw [hw, hy] at hf
  have hfd : Module.finrank ℝ (mf cs s Φ t (red t Y)) = Module.finrank ℝ X := by
    have hi : Function.Injective (σ w) := fun x y hxy => by
      have := congrArg (σ w⁻¹) hxy
      rwa [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at this
    rw [← hf]; exact (Submodule.equivMapOfInjective _ hi _).finrank_eq
  have hsum : ∑ k, (ext m I h h2 hm hmp hmax).mu k * aff mk t Y k = 5 := by
    rw [← ht]
    simp only [mul_comm]
    rw [aff_sum]
    change (t - ∑ i, (mk i : ℤ) * Y i) * 1 + ∑ i, Y i * (mk i : ℤ) = t
    simp only [mul_comm (Y _)]; ring
  have hle : ∑ i, (mk i : ℤ) * Y i ≤ t := h5 _ hm
  have hnn : ∀ k, 0 ≤ aff mk t Y k := by
    rintro (_ | i)
    · change 0 ≤ (t : ℤ) - _; omega
    · exact h4 i
  have hcase := mf_normal m ht0 hm hmp hmax h4 h5
  have hcard : 4 ≤ (Finset.univ.filter (fun k => aff mk t Y k ≠ 0)).card := by
    rcases hcase with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rw [h7] at hfd
      have h8 : Module.finrank ℝ (Λ (supp Y)) = (supp Y).card := P2DIMYU.unitProof_P2DIMYU B W M cs _
      have h9 : Finset.insertNone (supp Y) ⊆ Finset.univ.filter (fun k => aff mk t Y k ≠ 0) := by
        intro k hk
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ k, ?_⟩
        rcases k with _ | i
        · change (t : ℤ) - _ ≠ 0; omega
        · have : i ∈ supp Y := by simpa using hk
          exact (Finset.mem_filter.mp this).2
      have h10 := Finset.card_le_card h9
      rw [Finset.card_insertNone] at h10
      change Module.finrank ℝ (Λ (supp Y)) = _ at hfd
      omega
    · have h9 : (supp Y).map Function.Embedding.some ⊆ Finset.univ.filter (fun k => aff mk t Y k ≠ 0) := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have h10 := Finset.card_le_card h9
      rw [Finset.card_map] at h10
      change _ ≤ (supp Y).card at h7
      omega
  obtain ⟨h6, h7⟩ := A.pick5 hs0 hb0 (aff mk t Y) hnn hsum hcard
  have ho := A.shape_o5 hs0 hb0 h6
  have ho' : (t : ℤ) - ∑ i, (mk i : ℤ) * Y i ≠ 0 := ho
  have hlt : ∑ i, (mk i : ℤ) * Y i < t := by omega
  refine ⟨w, Y, hw, h3 hq, h4, hlt, h6, h7, ?_⟩
  rcases hcase with ⟨_, h9⟩ | ⟨h9, _⟩
  · change mf cs s Φ t (red t Y) = Λ (supp Y) at h9
    rw [← h9]; exact hf
  · omega

/-- **The count at `m`.** -/
theorem count_5 {t : ℕ} [NeZero t] (ht : (t : ℤ) = 5) (hs0 : A.s = 0) (hb0 : A.b = 0) {X : 𝒮} (hd : Module.finrank ℝ X = 3)
    (hne : ∃ y : B → ZMod t, mf cs s Φ t y = X) :
    (Finset.univ.filter (fun y : B → ZMod t => mf cs s Φ t y = X)).card * Nat.card {w : W // ∀ x ∈ X, σ w x = x} = Nat.card (Stab cs X) := by
  have hb := A.hb
  have ht0 : 0 < t := by omega
  have ht' : (t : ℤ) = 5 ∧ A.b = 0 := ⟨ht, hb0⟩
  have hfree : ∀ y : B → ZMod t, mf cs s Φ t y = X → ∀ v : W, tw m t v y = y ↔ ∀ x ∈ X, σ v x = x := by
    intro y hy v
    obtain ⟨w, Y, h1, _, h3, h4, _, _, h5⟩ := point_form5 m I h h2 hm hmp hmax A ht hs0 hb0 hd hy
    have e1 : tw m t v y = y ↔ tw m t (w⁻¹ * v * w) (red t Y) = red t Y := by
      rw [← h1, ← tw_mul]
      have e2 : w * (w⁻¹ * v * w) = v * w := by group
      rw [e2, tw_mul]
      constructor
      · intro h; rw [h]
      · intro h
        have := congrArg (tw m t w⁻¹) h
        have hi : ∀ z, tw m t w⁻¹ (tw m t w z) = z := fun z => by rw [← tw_mul, mul_inv_cancel, tw_one]
        rwa [hi, hi] at this
    rw [e1, free_std5 m I h h2 hm hmp hmax A ht0 ht' h3 h4, fix_dom m h3, ← h5]
    change (∀ x ∈ Λ (supp Y), _) ↔ _
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      have := congrArg (σ w) (h x hx)
      rw [← F16.Glue.geometricRepresentation_mul_apply] at this
      rw [← F16.Glue.geometricRepresentation_mul_apply]
      have e2 : w * (w⁻¹ * v * w) = v * w := by group
      rwa [e2] at this
    · intro h x hx
      have := congrArg (σ w⁻¹) (h _ ⟨x, hx, rfl⟩)
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_inv_apply_apply] at this
      exact this
  obtain ⟨r, h1, h3⟩ := orbit_count m t X (Nat.card {w : W // ∀ x ∈ X, σ w x = x}) (fun y hy =>
    Nat.card_congr (Equiv.subtypeEquivRight (hfree y hy)))
  rw [h1, h3 _ hne, one_mul]
  intro y y' hy hy'
  obtain ⟨w, Y, k1, k2, _, _, k5, k6, _⟩ := point_form5 m I h h2 hm hmp hmax A ht hs0 hb0 hd hy
  obtain ⟨w', Y', l1, l2, _, _, l5, l6, _⟩ := point_form5 m I h h2 hm hmp hmax A ht hs0 hb0 hd hy'
  have he := A.shape_eq5 hs0 hb0 k5 l5 k6 l6 (by
    have e1 := dvd_sub (qv_class m I h h2 hm hmp hmax A hs0 t k2) (qv_class m I h h2 hm hmp hmax A hs0 t l2)
    rwa [sub_sub_sub_cancel_right] at e1)
  have hYY : Y = Y' := by funext i; exact congrFun he (some i)
  refine ⟨w * w'⁻¹, ?_⟩
  rw [tw_mul, k1, hYY, ← l1, ← tw_mul, mul_inv_cancel, tw_one]

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms U93Pat
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Λ" => P2FCS.YU cs

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

/-- The value at five and the value at minus one. -/
theorem ratio5 (hs0 : A.s = 0) (hb0 : A.b = 0) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X = 3) (hne : P2T1.chiX cs μ X 5 ≠ 0) :
    0 < P2T1.chiX cs μ X 5 ∧ (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-1) = (Cls cs X).card * P2T1.chiX cs μ X 5 ∧
    ∃ N : Finset B, A.Shape5 (fun k => k ∈ hat N) ∧ (Cls cs X).card = (Cls cs (Λ N)).card ∧ ∀ x : ℤ, P2T1.chiX cs μ (Λ N) x = P2T1.chiX cs μ X x := by
  have ht : ((5 : ℕ) : ℤ) = 5 := by norm_num
  have hco : ∀ i, Nat.Coprime 5 (mk i) := fun i => Nat.isCoprime_iff_coprime.mp (A.coprime (t := 5) (by norm_num) (by norm_num) (by omega) (some i))
  have e1 := chi_eq_card m 5 hm hmp hmax hco hμ hX
  rw [ht] at e1
  have hne' : ∃ y : B → ZMod 5, mf cs s Φ 5 y = X := by
    rw [e1] at hne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hne : (Finset.univ.filter (fun y : B → ZMod 5 => mf cs s Φ 5 y = X)).card ≠ 0))
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  have k1 := count_5 m I h h2 hm hmp hmax A ht hs0 hb0 hd hne'
  have k2 := at_neg hμ hX
  have hk : 0 < Nat.card {w : W // ∀ x ∈ X, σ w x = x} := by
    haveI : Nonempty {w : W // ∀ x ∈ X, σ w x = x} := ⟨⟨1, fun x _ => F16.Glue.geometricRepresentation_one_apply cs x⟩⟩
    exact Nat.card_pos
  refine ⟨lt_of_le_of_ne (by rw [e1]; positivity) hne.symm, ?_, ?_⟩
  · rw [← k1] at k2
    push_cast at k2
    rw [← e1, ← mul_assoc] at k2
    exact mul_right_cancel₀ (by exact_mod_cast hk.ne') k2
  · obtain ⟨y, hy⟩ := hne'
    obtain ⟨w, Y, _, _, _, hlt, h5, _, h7⟩ := point_form5 m I h h2 hm hmp hmax A ht hs0 hb0 hd hy
    refine ⟨supp Y, ?_, ?_, fun x => ?_⟩
    · have he : (fun k => aff mk (5 : ℕ) Y k = 0) = fun k => k ∈ hat (supp Y) := by
        funext k
        rcases k with _ | i
        · apply propext
          constructor
          · intro h0; change ((5 : ℕ) : ℤ) - _ = 0 at h0; omega
          · intro h0; exact absurd h0 (none_hat _)
        · apply propext
          rw [mem_hat]
          change Y i = 0 ↔ _
          constructor
          · intro h0; exact ⟨i, by simp [supp, h0], rfl⟩
          · rintro ⟨j, hj, he⟩
            rw [Option.some_inj] at he; subst he
            simpa [supp] using hj
      rw [← he]; exact h5
    · congr 1
      ext U
      simp only [Cls, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu⟩; exact ⟨w⁻¹ * u, by rw [← map_map, hu, ← h7, map_map, inv_mul_cancel, map_one]⟩
      · rintro ⟨u, hu⟩; exact ⟨w * u, by rw [← map_map, hu, h7]⟩
    · rw [← h7, chi_map hμ (std_flat _)]

/-- A chain in the diagram. -/
theorem chain_of {N : Finset B} {r : ℕ} (w : Fin r → Option B) (hw : ∀ k, k ∈ hat N ↔ ∃ a, w a = k)
    (hC : ∀ a b, (ext m I h h2 hm hmp hmax).C (w a) (w b) = C r a b) : ∃ v : Fin r → B, Ch Φ r v N := by
  have h1 : ∀ a, ∃ j, w a = some j := fun a => by
    obtain ⟨j, _, hj⟩ := mem_hat.mp ((hw (w a)).mpr ⟨a, rfl⟩); exact ⟨j, hj⟩
  choose v hv using h1
  have hc : ∀ a b, Φ.cor (Pi.single (v a) 1) (v b) = C r a b := fun a b => by
    rw [← hC a b, hv, hv]; change _ = val (Φ.cor (Pi.single (v a) 1)) (Pi.single (v b) 1); rw [val_single]
  refine ⟨v, ?_, ?_, hc⟩
  · intro a b hab
    by_contra hne
    have h3 := hc a b
    rw [← hab, hc a a] at h3
    unfold C at h3
    rw [if_pos rfl, if_neg hne] at h3
    split_ifs at h3 <;> omega
  · intro k
    have h3 : k ∉ N ↔ some k ∈ hat N := by
      rw [mem_hat]; constructor
      · intro h; exact ⟨k, h, rfl⟩
      · rintro ⟨l, hl, he⟩; rw [Option.some_inj] at he; rwa [he]
    rw [h3, hw]
    exact exists_congr (fun a => by rw [hv, Option.some_inj])

/-- **Slide**: along a path of four nodes. -/
theorem slide3 {v0 v1 v2 v3 : Option B} (n0 : v0 ≠ none) (n1 : v1 ≠ none) (n2 : v2 ≠ none) (n3 : v3 ≠ none)
    (c01 : (ext m I h h2 hm hmp hmax).C v0 v1 = -1) (c12 : (ext m I h h2 hm hmp hmax).C v1 v2 = -1)
    (c23 : (ext m I h h2 hm hmp hmax).C v2 v3 = -1)
    (c02 : (ext m I h h2 hm hmp hmax).C v0 v2 = 0) (c03 : (ext m I h h2 hm hmp hmax).C v0 v3 = 0)
    (c13 : (ext m I h h2 hm hmp hmax).C v1 v3 = 0)
    (hc : ({v0, v1, v2} : Finset (Option B)).card = ({v1, v2, v3} : Finset (Option B)).card) :
    Eqv cs {v0, v1, v2} {v1, v2, v3} := by
  have sy := (ext m I h h2 hm hmp hmax).symm
  have dg := (ext m I h h2 hm hmp hmax).diag
  have c10 := (sy v1 v0).trans c01; have c21 := (sy v2 v1).trans c12; have c32 := (sy v3 v2).trans c23
  have c20 := (sy v2 v0).trans c02; have c30 := (sy v3 v0).trans c03
  have c31 := (sy v3 v1).trans c13
  have sub : ∀ (w : W) (u v : B → ℤ) (z : ℤ), ac m w (u - z • v) = ac m w u - z • ac m w v := by
    intro w u v z
    rw [sub_eq_add_neg, ac_add, ← neg_smul, ac_smul, neg_smul, ← sub_eq_add_neg]
  have a0 := ac_rn m I h h2 hm hmp hmax n0
  have a1 := ac_rn m I h h2 hm hmp hmax n1
  have a2 := ac_rn m I h h2 hm hmp hmax n2
  have a3 := ac_rn m I h h2 hm hmp hmax n3
  refine move m (mk := mk) (by simp [n0.symm, n1.symm, n2.symm]) (by simp [n1.symm, n2.symm, n3.symm]) hc
    (rn cs v0 * rn cs v1 * rn cs v2 * rn cs v3) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · refine ⟨v0, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, sub, c01, c02, c03, c10, c12, c13, c20, c21, c23, c30, c31, c32, dg]
    module
  · refine ⟨v1, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, sub, c01, c02, c03, c10, c12, c13, c20, c21, c23, c30, c31, c32, dg]
    module
  · refine ⟨v2, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, sub, c01, c02, c03, c10, c12, c13, c20, c21, c23, c30, c31, c32, dg]
    module

end
end L93Glue

namespace U93Chn
open Finset

abbrev Cd := Fin 3 × Fin 5

/-- The lengths of the arms without the added node. -/
def ar (s b : ℕ) (a : Fin 3) : ℕ := ![1 + 2 * s + b, 2 + b - s, 2 - b] a

/-- The nodes: `(0, 0)` is the branch node, `(a, j)` is the node `j` of the arm `a`. -/
def nds (s b : ℕ) : Finset Cd := univ.filter (fun x => (x.2 = 0 ∧ x.1 = 0) ∨ (x.2 ≠ 0 ∧ x.2.val ≤ ar s b x.1))

def prd (x : Cd) : Cd := if x.2.val ≤ 1 then (0, 0) else (x.1, ⟨x.2.val - 1, by omega⟩)

/-- The property of connected sets that the count uses. -/
def dwn (T : Finset Cd) : Prop := ∀ x ∈ T, x.2 = 0 ∨ prd x ∈ T ∨ ∀ y ∈ T, y.2 ≠ 0 ∧ y.1 = x.1 ∧ x.2 ≤ y.2

instance (T : Finset Cd) : Decidable (dwn T) := by unfold dwn; infer_instance

def con (r s b : ℕ) : Finset (Finset Cd) := ((nds s b).powersetCard r).filter dwn

def ccn (x y : Cd) : ℤ := if x = y then 2 else
  if (x.2 = 0 ∧ y.2.val = 1) ∨ (y.2 = 0 ∧ x.2.val = 1) ∨ (x.1 = y.1 ∧ x.2 ≠ 0 ∧ y.2 ≠ 0 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) then -1 else 0

/-- The position `z` on the line from the end of the arm `c` through the branch node to the end of the arm `a`. -/
def pos (a c : Fin 3) (z : ℤ) : Cd := if z = 0 then (0, 0) else if 0 < z then (a, Fin.ofNat 5 z.toNat) else (c, Fin.ofNat 5 (-z).toNat)

/-- `r` consecutive nodes on a line. -/
def win (r : ℕ) (a c : Fin 3) (z : ℤ) : Finset Cd := univ.image (fun t : Fin r => pos a c (z - t.val))

/-- The places. -/
def Pl (r s b : ℕ) : Prop := s ≤ b ∧ b ≤ 1 ∧ (r = 2 + 2 * s ∨ (r = 3 ∧ b = 0))

/-- The window is in the tree. -/
def Rg (r s b : ℕ) (a c : Fin 3) (z : ℤ) : Prop := a ≠ c ∧ z ≤ ar s b a ∧ -(ar s b c : ℤ) ≤ z - r + 1

instance (r s b a c z) : Decidable (Rg r s b a c z) := by unfold Rg; infer_instance

def wins (r s b : ℕ) : Finset (Finset Cd) :=
  ((univ : Finset ((Fin 3 × Fin 3) × Fin 9)).filter (fun x => Rg r s b x.1.1 x.1.2 ((x.2.val : ℤ) - 4))).image (fun x => win r x.1.1 x.1.2 ((x.2.val : ℤ) - 4))

theorem Pl.cases {r s b : ℕ} (h : Pl r s b) : (r = 2 ∧ s = 0 ∧ b = 0) ∨ (r = 3 ∧ s = 0 ∧ b = 0) ∨ (r = 2 ∧ s = 0 ∧ b = 1) ∨ (r = 4 ∧ s = 1 ∧ b = 1) := by
  unfold Pl at h; omega

theorem card_con {r s b : ℕ} (h : Pl r s b) : (con r s b).card ≤ 5 + b + s := by
  rcases h.cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide +kernel

theorem card_wins {r s b : ℕ} (h : Pl r s b) : 5 + b ≤ (wins r s b).card := by
  rcases h.cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide +kernel

theorem ar_le {s b : ℕ} (hs : s ≤ b) (hb : b ≤ 1) (a : Fin 3) : ar s b a ≤ 4 := by
  have : b = 0 ∨ b = 1 := by omega
  have : s = 0 ∨ s = 1 := by omega
  fin_cases a <;> simp [ar] <;> omega

theorem pos_ccn : ∀ a c : Fin 3, a ≠ c → ∀ z ∈ Icc (-4 : ℤ) 4, ∀ z' ∈ Icc (-4 : ℤ) 4,
    ccn (pos a c z) (pos a c z') = if z = z' then 2 else if z + 1 = z' ∨ z' + 1 = z then -1 else 0 := by decide +kernel

theorem pos_nds {s b : ℕ} (hs : s ≤ b) (hb : b ≤ 1) {a c : Fin 3} {z : ℤ} (h1 : z ≤ ar s b a) (h2 : -(ar s b c : ℤ) ≤ z) : pos a c z ∈ nds s b := by
  have h3 := ar_le hs hb a; have h4 := ar_le hs hb c
  unfold nds pos
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  split_ifs with h5 h6
  · left; exact ⟨rfl, rfl⟩
  · right
    have : (Fin.ofNat 5 z.toNat).val = z.toNat := by simp only [Fin.ofNat]; omega
    constructor
    · intro he; have := congrArg Fin.val he; simp only [Fin.val_zero] at this; omega
    · change (Fin.ofNat 5 z.toNat).val ≤ ar s b a; omega
  · right
    have : (Fin.ofNat 5 (-z).toNat).val = (-z).toNat := by simp only [Fin.ofNat]; omega
    constructor
    · intro he; have := congrArg Fin.val he; simp only [Fin.val_zero] at this; omega
    · change (Fin.ofNat 5 (-z).toNat).val ≤ ar s b c; omega

/-- Two lines with a common arm. -/
theorem win_arm (r : ℕ) (a c c' : Fin 3) {z : ℤ} (hz : (r : ℤ) ≤ z + 1) : win r a c z = win r a c' z := by
  unfold win
  congr 1
  funext t
  have := t.isLt
  unfold pos
  split_ifs with h1 h2
  · rfl
  · rfl
  · omega

theorem pos_neg (a c : Fin 3) (z : ℤ) : pos a c z = pos c a (-z) := by
  unfold pos
  by_cases h : z = 0
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (by omega : ¬ -z = 0)]
    by_cases h1 : 0 < z
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ 0 < -z), neg_neg]
    · rw [ite_eq_right h1, ite_eq_left (by omega : 0 < -z)]

/-- The line in the other direction. -/
theorem win_rev (r : ℕ) (a c : Fin 3) (z : ℤ) : win r a c z = win r c a (r - 1 - z) := by
  ext x
  simp only [win, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t.rev, ?_⟩
    rw [pos_neg a c]; congr 1; have := t.isLt; rw [Fin.val_rev]; omega
  · rintro ⟨t, rfl⟩
    refine ⟨t.rev, ?_⟩
    rw [pos_neg c a]; congr 1; have := t.isLt; rw [Fin.val_rev]; omega

end U93Chn

namespace L93Glue
open F1 F16 L93Core L93Arms U93Pat U93Chn
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Λ" => P2FCS.YU cs

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

omit [Fintype B] [DecidableEq B] in
theorem C_val {r : ℕ} (a b : Fin r) : C r a b = if a.val = b.val then 2 else if a.val + 1 = b.val ∨ b.val + 1 = a.val then -1 else 0 := by
  unfold C; simp only [Fin.ext_iff]

/-- **Slide** along a chain of `r + 1` nodes. -/
theorem slide_r {r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ 4) (w : Fin (r + 1) → Option B) (hn : ∀ t, w t ≠ none)
    (hC : ∀ t t', (ext m I h h2 hm hmp hmax).C (w t) (w t') = C (r + 1) t t') :
    Eqv cs (Finset.univ.image (fun t : Fin r => w t.castSucc)) (Finset.univ.image (fun t : Fin r => w t.succ)) := by
  have hinj : Function.Injective w := by
    intro a b hab
    by_contra hne
    have h3 := hC a b
    rw [← hab, hC a a] at h3
    unfold C at h3
    rw [ite_eq_left rfl, ite_eq_right hne] at h3
    split_ifs at h3 <;> omega
  have hc : (Finset.univ.image (fun t : Fin r => w t.castSucc)).card = (Finset.univ.image (fun t : Fin r => w t.succ)).card :=
    (Finset.card_image_of_injective _ (hinj.comp (Fin.castSucc_injective r))).trans (Finset.card_image_of_injective _ (hinj.comp (Fin.succ_injective r))).symm
  have : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases this with rfl | rfl | rfl
  · have e1 : Finset.univ.image (fun t : Fin 2 => w t.castSucc) = {w 0, w 1} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton, eq_comm]; rfl
    have e2 : Finset.univ.image (fun t : Fin 2 => w t.succ) = {w 1, w 2} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton, eq_comm]; rfl
    rw [e1, e2]
    exact slide2 m I h h2 hm hmp hmax (hn 0) (hn 1) (hn 2) (hC 0 1) (hC 1 2) (hC 0 2)
  · have e1 : Finset.univ.image (fun t : Fin 3 => w t.castSucc) = {w 0, w 1, w 2} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton, eq_comm]; rfl
    have e2 : Finset.univ.image (fun t : Fin 3 => w t.succ) = {w 1, w 2, w 3} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton, eq_comm]; rfl
    rw [e1, e2] at hc ⊢
    exact slide3 m I h h2 hm hmp hmax (hn 0) (hn 1) (hn 2) (hn 3) (hC 0 1) (hC 1 2) (hC 2 3) (hC 0 2) (hC 0 3) (hC 1 3) hc
  · have e1 : Finset.univ.image (fun t : Fin 4 => w t.castSucc) = {w 0, w 1, w 2, w 3} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton, eq_comm]; rfl
    have e2 : Finset.univ.image (fun t : Fin 4 => w t.succ) = {w 1, w 2, w 3, w 4} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton, eq_comm]; rfl
    rw [e1, e2] at hc ⊢
    exact slide4 m I h h2 hm hmp hmax (hn 0) (hn 1) (hn 2) (hn 3) (hn 4) (hC 0 1) (hC 1 2) (hC 2 3) (hC 3 4) (hC 0 2) (hC 0 3) (hC 0 4) (hC 1 3) (hC 1 4) (hC 2 4) hc

set_option maxHeartbeats 1600000 in
/-- **Fork**: a chain `x, y, z` with two ends `p`, `q` at `z`. -/
theorem fork4 {x y z p q : Option B} (n0 : x ≠ none) (n1 : y ≠ none) (n2 : z ≠ none) (n3 : p ≠ none) (n4 : q ≠ none)
    (c01 : (ext m I h h2 hm hmp hmax).C x y = -1) (c12 : (ext m I h h2 hm hmp hmax).C y z = -1)
    (c23 : (ext m I h h2 hm hmp hmax).C z p = -1) (c24 : (ext m I h h2 hm hmp hmax).C z q = -1)
    (c02 : (ext m I h h2 hm hmp hmax).C x z = 0) (c03 : (ext m I h h2 hm hmp hmax).C x p = 0) (c04 : (ext m I h h2 hm hmp hmax).C x q = 0)
    (c13 : (ext m I h h2 hm hmp hmax).C y p = 0) (c14 : (ext m I h h2 hm hmp hmax).C y q = 0) (c34 : (ext m I h h2 hm hmp hmax).C p q = 0)
    (hc : ({x, y, z, p} : Finset (Option B)).card = ({x, y, z, q} : Finset (Option B)).card) :
    Eqv cs {x, y, z, p} {x, y, z, q} := by
  have sy := (ext m I h h2 hm hmp hmax).symm
  have dg := (ext m I h h2 hm hmp hmax).diag
  have c10 := (sy y x).trans c01; have c21 := (sy z y).trans c12; have c32 := (sy p z).trans c23; have c42 := (sy q z).trans c24
  have c20 := (sy z x).trans c02; have c30 := (sy p x).trans c03; have c40 := (sy q x).trans c04
  have c31 := (sy p y).trans c13; have c41 := (sy q y).trans c14; have c43 := (sy q p).trans c34
  have sub : ∀ (w : W) (u v : B → ℤ) (z : ℤ), ac m w (u - z • v) = ac m w u - z • ac m w v := by
    intro w u v z
    rw [sub_eq_add_neg, ac_add, ← neg_smul, ac_smul, neg_smul, ← sub_eq_add_neg]
  have a0 := ac_rn m I h h2 hm hmp hmax n0
  have a1 := ac_rn m I h h2 hm hmp hmax n1
  have a2 := ac_rn m I h h2 hm hmp hmax n2
  have a3 := ac_rn m I h h2 hm hmp hmax n3
  have a4 := ac_rn m I h h2 hm hmp hmax n4
  refine move m (mk := mk) (by simp [n0.symm, n1.symm, n2.symm, n3.symm]) (by simp [n0.symm, n1.symm, n2.symm, n4.symm]) hc
    (rn cs p * (rn cs z * (rn cs q * (rn cs y * (rn cs z * (rn cs p * (rn cs x * (rn cs y * (rn cs z * rn cs q))))))))) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨p, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, a4, sub, c01, c02, c03, c04, c10, c12, c13, c14, c20, c21, c23, c24, c30, c31, c32, c34, c40, c41, c42, c43, dg]
    module
  · refine ⟨z, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, a4, sub, c01, c02, c03, c04, c10, c12, c13, c14, c20, c21, c23, c24, c30, c31, c32, c34, c40, c41, c42, c43, dg]
    module
  · refine ⟨y, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, a4, sub, c01, c02, c03, c04, c10, c12, c13, c14, c20, c21, c23, c24, c30, c31, c32, c34, c40, c41, c42, c43, dg]
    module
  · refine ⟨x, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, a4, sub, c01, c02, c03, c04, c10, c12, c13, c14, c20, c21, c23, c24, c30, c31, c32, c34, c40, c41, c42, c43, dg]
    module

/-- The node of a code. -/
def gd (x : Cd) : Option B := A.y x.1 x.2.val

theorem ar_p (a : Fin 3) : ar A.s A.b a < A.p a ∧ (a = 0 → ar A.s A.b a + 1 < A.p 0) ∧ (a ≠ 0 → ar A.s A.b a + 1 = A.p a) ∧ ar A.s A.b 0 + 2 = A.p 0 := by
  have := A.p0; have := A.p1; have := A.p2; have := A.hsb; have := A.hb
  have f3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  rcases f3 with rfl | rfl | rfl <;> simp [ar] <;> omega

theorem gd_ne {x : Cd} (hx : x ∈ nds A.s A.b) : gd m I h h2 hm hmp hmax A x ≠ none := by
  obtain ⟨_, hx⟩ := Finset.mem_filter.mp hx
  have h3 := ar_p m I h h2 hm hmp hmax A x.1
  have h4 := A.hp x.1
  refine y_none m I h h2 hm hmp hmax A x.1 x.2.val ?_ ?_
  · rcases hx with ⟨h5, _⟩ | ⟨_, h5⟩
    · rw [h5]; simp only [Fin.val_zero]; omega
    · omega
  · by_cases h6 : x.1 = 0
    · right
      have := h3.2.1 h6
      rcases hx with ⟨h5, _⟩ | ⟨_, h5⟩
      · rw [h5]; simp only [Fin.val_zero]; omega
      · omega
    · exact Or.inl h6

theorem gd_c {x : Cd} (hx : x.2 = 0) : gd m I h h2 hm hmp hmax A x = A.c := by
  unfold gd; rw [hx]; exact A.y0 x.1

theorem gd_inj {x y : Cd} (hx : x ∈ nds A.s A.b) (hy : y ∈ nds A.s A.b) (he : gd m I h h2 hm hmp hmax A x = gd m I h h2 hm hmp hmax A y) : x = y := by
  obtain ⟨_, hx⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hy⟩ := Finset.mem_filter.mp hy
  have hx3 := ar_p m I h h2 hm hmp hmax A x.1
  have hy3 := ar_p m I h h2 hm hmp hmax A y.1
  have v0 : ∀ z : Fin 5, z ≠ 0 → 1 ≤ z.val := fun z hz => by
    rcases Nat.eq_zero_or_pos z.val with h | h
    · exact absurd (Fin.ext h) hz
    · exact h
  rcases hx with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;> rcases hy with ⟨h6, h6'⟩ | ⟨h6, h6'⟩
  · exact Prod.ext (h5'.trans h6'.symm) (h5.trans h6.symm)
  · rw [gd_c m I h h2 hm hmp hmax A h5] at he; exact absurd he.symm (A.ne _ _ (v0 _ h6) (by omega))
  · rw [gd_c m I h h2 hm hmp hmax A h6] at he; exact absurd he (A.ne _ _ (v0 _ h5) (by omega))
  · obtain ⟨h7, h8⟩ := A.inj _ _ _ _ (v0 _ h5) (by omega) (v0 _ h6) (by omega) he
    exact Prod.ext h7 (Fin.ext h8)

theorem gd_C {x y : Cd} (hx : x ∈ nds A.s A.b) (hy : y ∈ nds A.s A.b) :
    (ext m I h h2 hm hmp hmax).C (gd m I h h2 hm hmp hmax A x) (gd m I h h2 hm hmp hmax A y) = ccn x y := by
  have hin := gd_inj m I h h2 hm hmp hmax A hx hy
  have sy := (ext m I h h2 hm hmp hmax).symm
  by_cases hxy : x = y
  · subst hxy; rw [ccn, ite_eq_left rfl]; exact (ext m I h h2 hm hmp hmax).diag _
  have hne : gd m I h h2 hm hmp hmax A x ≠ gd m I h h2 hm hmp hmax A y := fun he => hxy (hin he)
  rw [ccn, ite_eq_right hxy]
  obtain ⟨_, hx⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hy⟩ := Finset.mem_filter.mp hy
  have hx3 := (ar_p m I h h2 hm hmp hmax A x.1).1
  have hy3 := (ar_p m I h h2 hm hmp hmax A y.1).1
  have v0 : ∀ z : Fin 5, z ≠ 0 → 1 ≤ z.val := fun z hz => by
    rcases Nat.eq_zero_or_pos z.val with h | h
    · exact absurd (Fin.ext h) hz
    · exact h
  -- the branch node and a node of an arm
  have cen : ∀ x y : Cd, x.2 = 0 → y.2 ≠ 0 → y.2.val < A.p y.1 →
      (ext m I h h2 hm hmp hmax).C (gd m I h h2 hm hmp hmax A x) (gd m I h h2 hm hmp hmax A y) = if y.2.val = 1 then -1 else 0 := by
    intro x y h5 h6 h7
    rw [gd_c m I h h2 hm hmp hmax A h5, sy]
    unfold gd
    split_ifs with h8
    · rw [h8]; exact A.adjc y.1
    · exact A.nadjc y.1 _ (by have := v0 _ h6; omega) h7
  rcases hx with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;> rcases hy with ⟨h6, h6'⟩ | ⟨h6, h6'⟩
  · exact absurd (Prod.ext (h5'.trans h6'.symm) (h5.trans h6.symm)) hxy
  · rw [cen x y h5 h6 (by omega)]; simp [h5, h6]
  · rw [sy, cen y x h6 h5 (by omega)]; simp [h5, h6]
  · by_cases h7 : x.1 = y.1
    · have adj : ∀ x y : Cd, x.1 = y.1 → 1 ≤ x.2.val → y.2.val < A.p y.1 → x.2.val + 1 = y.2.val →
          (ext m I h h2 hm hmp hmax).C (gd m I h h2 hm hmp hmax A y) (gd m I h h2 hm hmp hmax A x) = -1 := by
        intro x y h7 h8 h9 h10
        have := A.adj y.1 y.2.val (by omega) h9
        rw [show y.2.val - 1 = x.2.val by omega, ← h7] at this
        unfold gd; rw [← h7]; exact this
      by_cases h8 : x.2.val + 1 = y.2.val
      · rw [ite_eq_left (Or.inr (Or.inr ⟨h7, h5, h6, Or.inl h8⟩)), sy]
        exact adj x y h7 (v0 _ h5) (by omega) h8
      by_cases h9 : y.2.val + 1 = x.2.val
      · rw [ite_eq_left (Or.inr (Or.inr ⟨h7, h5, h6, Or.inr h9⟩))]
        exact adj y x h7.symm (v0 _ h6) (by omega) h9
      rw [ite_eq_right (by simp [h5, h6, h8, h9])]
      refine ((ext m I h h2 hm hmp hmax).off _ _ hne).resolve_right (fun h10 => ?_)
      have h11 : gd m I h h2 hm hmp hmax A y ∈ (ext m I h h2 hm hmp hmax).N (A.y x.1 x.2.val) := by rw [Ext.mem_N]; exact h10
      rcases (A.Ny x.1 x.2.val (v0 _ h5) (by omega) _).mp h11 with h12 | ⟨h13, h12⟩
      · by_cases h14 : x.2.val = 1
        · rw [h14, Nat.sub_self, A.y0] at h12; exact A.ne _ _ (v0 _ h6) (by omega) h12
        · have := (A.inj _ _ _ _ (v0 _ h6) (by omega) (by have := v0 _ h5; omega) (by omega) h12).2
          have := v0 _ h5; omega
      · have := (A.inj _ _ _ _ (v0 _ h6) (by omega) (by omega) h13 h12).2
        omega
    · rw [ite_eq_right (by simp [h5, h6, h7])]
      exact A.nadj' h7 _ _ (v0 _ h5) (by omega) (v0 _ h6) (by omega)

/-- Each node but the added one has a code. -/
theorem gd_cover {k : Option B} (hk : k ≠ none) : ∃ x ∈ nds A.s A.b, gd m I h h2 hm hmp hmax A x = k := by
  by_cases hc : k = A.c
  · exact ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩, by rw [hc]; exact A.y0 0⟩
  obtain ⟨a, j, h1, h3, rfl⟩ := A.cover k hc
  have h4 := ar_p m I h h2 hm hmp hmax A a
  have h5 := ar_le A.hsb A.hb a
  have h6 : j ≤ ar A.s A.b a := by
    by_cases ha : a = 0
    · subst ha
      by_contra h7
      have h8 : j = A.p 0 - 1 := by omega
      apply hk; rw [h8, ← A.ho]; rfl
    · have := h4.2.2.1 ha; omega
  refine ⟨(a, ⟨j, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨?_, h6⟩⟩, rfl⟩
  intro he; have := congrArg Fin.val he; simp only [Fin.val_zero] at this; omega

/-- The nodes of a window. -/
noncomputable def gw (T : Finset Cd) : Finset (Option B) := T.image (gd m I h h2 hm hmp hmax A)

/-- **A line**: all windows are in one class. -/
theorem line {r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ 4) {a c : Fin 3} {z z' : ℤ} (hz : Rg r A.s A.b a c z) (hz' : Rg r A.s A.b a c z') :
    Eqv cs (gw m I h h2 hm hmp hmax A (win r a c z)) (gw m I h h2 hm hmp hmax A (win r a c z')) := by
  have hla := ar_le A.hsb A.hb a; have hlc := ar_le A.hsb A.hb c
  have step : ∀ z, Rg r A.s A.b a c z → Rg r A.s A.b a c (z - 1) →
      Eqv cs (gw m I h h2 hm hmp hmax A (win r a c z)) (gw m I h h2 hm hmp hmax A (win r a c (z - 1))) := by
    intro z h3 h4
    obtain ⟨hac, h5, _⟩ := h3; obtain ⟨_, _, h6⟩ := h4
    have hin : ∀ t : Fin (r + 1), pos a c (z - t.val) ∈ nds A.s A.b := fun t => pos_nds A.hsb A.hb (by omega) (by omega)
    have h7 := slide_r m I h h2 hm hmp hmax hr2 hr (fun t => gd m I h h2 hm hmp hmax A (pos a c (z - t.val)))
      (fun t => gd_ne m I h h2 hm hmp hmax A (hin t)) (fun t t' => by
        have := t.isLt; have := t'.isLt
        rw [gd_C m I h h2 hm hmp hmax A (hin t) (hin t'), pos_ccn a c hac _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
        rw [C_val]
        split_ifs <;> omega)
    have e1 : gw m I h h2 hm hmp hmax A (win r a c z) = Finset.univ.image (fun t : Fin r => gd m I h h2 hm hmp hmax A (pos a c (z - t.castSucc.val))) := by
      unfold gw win; rw [Finset.image_image]; rfl
    have e2 : gw m I h h2 hm hmp hmax A (win r a c (z - 1)) = Finset.univ.image (fun t : Fin r => gd m I h h2 hm hmp hmax A (pos a c (z - t.succ.val))) := by
      unfold gw win; rw [Finset.image_image]
      congr 1; funext t; simp only [Function.comp_apply, Fin.val_succ]; congr 2; push_cast; ring
    rw [e1, e2]; exact h7
  have dn : ∀ n : ℕ, ∀ z, Rg r A.s A.b a c z → Rg r A.s A.b a c (z - n) →
      Eqv cs (gw m I h h2 hm hmp hmax A (win r a c z)) (gw m I h h2 hm hmp hmax A (win r a c (z - n))) := by
    intro n
    induction n with
    | zero => intro z _ _; rw [Nat.cast_zero, sub_zero]; exact Eqv.refl _
    | succ n ih =>
      intro z h3 h4
      have h5 : Rg r A.s A.b a c (z - n) := by unfold Rg at h3 h4 ⊢; push_cast at h4; refine ⟨h3.1, ?_, ?_⟩ <;> omega
      have h6 : z - ((n + 1 : ℕ) : ℤ) = z - n - 1 := by push_cast; ring
      rw [h6] at h4 ⊢
      exact (ih z h3 h5).trans (step _ h5 h4)
  rcases le_total z' z with h3 | h3
  · have := dn (z - z').toNat z hz (by rw [show z - ((z - z').toNat : ℤ) = z' by omega]; exact hz')
    rwa [show z - ((z - z').toNat : ℤ) = z' by omega] at this
  · have := dn (z' - z).toNat z' hz' (by rw [show z' - ((z' - z).toNat : ℤ) = z by omega]; exact hz)
    rw [show z' - ((z' - z).toNat : ℤ) = z by omega] at this
    exact this.symm

/-- **All windows of all lines are in one class.** -/
theorem one_class {r : ℕ} (hP : Pl r A.s A.b) {a c a' c' : Fin 3} {z z' : ℤ} (hz : Rg r A.s A.b a c z) (hz' : Rg r A.s A.b a' c' z') :
    Eqv cs (gw m I h h2 hm hmp hmax A (win r a c z)) (gw m I h h2 hm hmp hmax A (win r a' c' z')) := by
  have hr2 : 2 ≤ r := by rcases hP.cases with h | h | h | h <;> omega
  have hr : r ≤ 4 := by rcases hP.cases with h | h | h | h <;> omega
  -- a common arm
  have com : ∀ a c c' : Fin 3, a ≠ c → a ≠ c' → r ≤ ar A.s A.b a + 1 → ∀ z z', Rg r A.s A.b a c z → Rg r A.s A.b a c' z' →
      Eqv cs (gw m I h h2 hm hmp hmax A (win r a c z)) (gw m I h h2 hm hmp hmax A (win r a c' z')) := by
    intro a c c' h3 h4 h5 z z' h6 h7
    have h8 : ∀ c, a ≠ c → Rg r A.s A.b a c ((r : ℤ) - 1) := fun c hc => ⟨hc, by omega, by omega⟩
    refine (line m I h h2 hm hmp hmax A hr2 hr h6 (h8 c h3)).trans ?_
    rw [win_arm r a c c' (by omega)]
    exact line m I h h2 hm hmp hmax A hr2 hr (h8 c' h4) h7
  have rev : ∀ a c z, Rg r A.s A.b a c z → Rg r A.s A.b c a (r - 1 - z) := fun a c z ⟨h3, h4, h5⟩ => ⟨h3.symm, by omega, by omega⟩
  -- the lines with the arm 1
  have a1 : ∀ z z', Rg r A.s A.b 1 0 z → Rg r A.s A.b 1 2 z' →
      Eqv cs (gw m I h h2 hm hmp hmax A (win r 1 0 z)) (gw m I h h2 hm hmp hmax A (win r 1 2 z')) := by
    by_cases h3 : r ≤ ar A.s A.b 1 + 1
    · exact com 1 0 2 (by decide) (by decide) h3
    · have h4 : r = 4 ∧ A.s = 1 ∧ A.b = 1 := by
        rcases hP.cases with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ | h5
        · rw [h5, h6, h7] at h3; exact absurd (by decide) h3
        · rw [h5, h6, h7] at h3; exact absurd (by decide) h3
        · rw [h5, h6, h7] at h3; exact absurd (by decide) h3
        · exact h5
      obtain ⟨rfl, hs, hb⟩ := h4
      intro z z' h5 h6
      have h7 : Rg 4 A.s A.b 1 0 2 := by rw [hs, hb]; decide
      have h8 : Rg 4 A.s A.b 1 2 2 := by rw [hs, hb]; decide
      refine (line m I h h2 hm hmp hmax A hr2 hr h5 h7).trans (Eqv.trans ?_ (line m I h h2 hm hmp hmax A hr2 hr h8 h6))
      have i1 : ((1, 2) : Cd) ∈ nds A.s A.b := by rw [hs, hb]; decide
      have i2 : ((1, 1) : Cd) ∈ nds A.s A.b := by rw [hs, hb]; decide
      have i3 : ((0, 0) : Cd) ∈ nds A.s A.b := by rw [hs, hb]; decide
      have i4 : ((0, 1) : Cd) ∈ nds A.s A.b := by rw [hs, hb]; decide
      have i5 : ((2, 1) : Cd) ∈ nds A.s A.b := by rw [hs, hb]; decide
      have e1 : win 4 1 0 2 = {((1, 2) : Cd), (1, 1), (0, 0), (0, 1)} := by decide
      have e2 : win 4 1 2 2 = {((1, 2) : Cd), (1, 1), (0, 0), (2, 1)} := by decide
      have cc : ∀ T : Finset Cd, T ⊆ nds A.s A.b → (T.image (gd m I h h2 hm hmp hmax A)).card = T.card := fun T hT =>
        Finset.card_image_of_injOn (fun x hx y hy he => gd_inj m I h h2 hm hmp hmax A (hT hx) (hT hy) he)
      have c1 := cc {((1, 2) : Cd), (1, 1), (0, 0), (0, 1)} (by simp [Finset.insert_subset_iff, i1, i2, i3, i4])
      have c2 := cc {((1, 2) : Cd), (1, 1), (0, 0), (2, 1)} (by simp [Finset.insert_subset_iff, i1, i2, i3, i5])
      rw [e1, e2]
      unfold gw
      simp only [Finset.image_insert, Finset.image_singleton] at c1 c2 ⊢
      have g := fun {x y : Cd} (hx : x ∈ nds A.s A.b) (hy : y ∈ nds A.s A.b) => gd_C m I h h2 hm hmp hmax A hx hy
      refine fork4 m I h h2 hm hmp hmax (gd_ne m I h h2 hm hmp hmax A i1) (gd_ne m I h h2 hm hmp hmax A i2) (gd_ne m I h h2 hm hmp hmax A i3)
        (gd_ne m I h h2 hm hmp hmax A i4) (gd_ne m I h h2 hm hmp hmax A i5) ((g i1 i2).trans (by decide)) ((g i2 i3).trans (by decide)) ((g i3 i4).trans (by decide))
        ((g i3 i5).trans (by decide)) ((g i1 i3).trans (by decide)) ((g i1 i4).trans (by decide)) ((g i1 i5).trans (by decide)) ((g i2 i4).trans (by decide))
        ((g i2 i5).trans (by decide)) ((g i4 i5).trans (by decide)) ?_
      rw [c1, c2]; decide
  have base : Rg r A.s A.b 1 0 2 ∧ Rg r A.s A.b 1 2 2 := by
    rcases hP.cases with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ <;> rw [h5, h6, h7] <;> decide
  -- every line and the line from arm 1 to arm 0
  have all : ∀ a c z, Rg r A.s A.b a c z → Eqv cs (gw m I h h2 hm hmp hmax A (win r a c z)) (gw m I h h2 hm hmp hmax A (win r 1 0 2)) := by
    have l10 : ∀ z, Rg r A.s A.b 1 0 z → Eqv cs (gw m I h h2 hm hmp hmax A (win r 1 0 z)) (gw m I h h2 hm hmp hmax A (win r 1 0 2)) :=
      fun z hz => line m I h h2 hm hmp hmax A hr2 hr hz base.1
    have l12 : ∀ z, Rg r A.s A.b 1 2 z → Eqv cs (gw m I h h2 hm hmp hmax A (win r 1 2 z)) (gw m I h h2 hm hmp hmax A (win r 1 0 2)) :=
      fun z hz => (a1 2 z base.1 hz).symm
    have l01 : ∀ z, Rg r A.s A.b 0 1 z → Eqv cs (gw m I h h2 hm hmp hmax A (win r 0 1 z)) (gw m I h h2 hm hmp hmax A (win r 1 0 2)) :=
      fun z hz => by rw [win_rev]; exact l10 _ (rev _ _ _ hz)
    have l21 : ∀ z, Rg r A.s A.b 2 1 z → Eqv cs (gw m I h h2 hm hmp hmax A (win r 2 1 z)) (gw m I h h2 hm hmp hmax A (win r 1 0 2)) :=
      fun z hz => by rw [win_rev]; exact l12 _ (rev _ _ _ hz)
    have l02 : ∀ z, Rg r A.s A.b 0 2 z → Eqv cs (gw m I h h2 hm hmp hmax A (win r 0 2 z)) (gw m I h h2 hm hmp hmax A (win r 1 0 2)) := by
      intro z hz
      by_cases h3 : r ≤ ar A.s A.b 0 + 1
      · exact (com 0 2 1 (by decide) (by decide) h3 z _ hz (rev _ _ _ base.1)).trans (l01 _ (rev _ _ _ base.1))
      · have h4 : r ≤ ar A.s A.b 2 + 1 := by
          rcases hP.cases with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ <;> rw [h5, h6, h7] at h3 ⊢ <;> revert h3 <;> decide
        rw [win_rev]
        exact (com 2 0 1 (by decide) (by decide) h4 _ _ (rev _ _ _ hz) (rev _ _ _ base.2)).trans (l21 _ (rev _ _ _ base.2))
    have l20 : ∀ z, Rg r A.s A.b 2 0 z → Eqv cs (gw m I h h2 hm hmp hmax A (win r 2 0 z)) (gw m I h h2 hm hmp hmax A (win r 1 0 2)) :=
      fun z hz => by rw [win_rev]; exact l02 _ (rev _ _ _ hz)
    intro a c z hz
    have f3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
    rcases f3 a with rfl | rfl | rfl <;> rcases f3 c with rfl | rfl | rfl
    · exact absurd rfl hz.1
    · exact l01 z hz
    · exact l02 z hz
    · exact l10 z hz
    · exact absurd rfl hz.1
    · exact l12 z hz
    · exact l20 z hz
    · exact l21 z hz
    · exact absurd rfl hz.1
  exact (all a c z hz).trans (all a' c' z' hz').symm

/-- **The number of chains.** The zero set is a window of a line: it is a chain, and its class has at least `5 + b` and at most `5 + b + s`
standard flats. -/
theorem chain_place {r : ℕ} (hP : Pl r A.s A.b) {N : Finset B} {a c : Fin 3} {z : ℤ} (hz : Rg r A.s A.b a c z)
    (hN : hat N = gw m I h h2 hm hmp hmax A (win r a c z)) :
    (∃ v : Fin r → B, Ch Φ r v N) ∧ 5 + A.b ≤ (Cls cs (Λ N)).card ∧ (Cls cs (Λ N)).card ≤ 5 + A.b + A.s := by
  have hla := ar_le A.hsb A.hb
  have hr2 : 2 ≤ r := by rcases hP.cases with h | h | h | h <;> omega
  have hr : r ≤ 4 := by rcases hP.cases with h | h | h | h <;> omega
  have hin : ∀ {a c : Fin 3} {z : ℤ}, Rg r A.s A.b a c z → ∀ t : Fin r, pos a c (z - t.val) ∈ nds A.s A.b := fun {a c z} hz t =>
    pos_nds A.hsb A.hb (by have := hz.2.1; omega) (by have := hz.2.2; have := t.isLt; omega)
  have hsubw : ∀ {a c : Fin 3} {z : ℤ}, Rg r A.s A.b a c z → win r a c z ⊆ nds A.s A.b := fun {a c z} hz x hx => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hin hz t
  have hCw : ∀ t t' : Fin r, (ext m I h h2 hm hmp hmax).C (gd m I h h2 hm hmp hmax A (pos a c (z - t.val))) (gd m I h h2 hm hmp hmax A (pos a c (z - t'.val))) = C r t t' := by
    intro t t'
    have := t.isLt; have := t'.isLt; have := hz.2.1; have := hz.2.2; have := hla a; have := hla c
    rw [gd_C m I h h2 hm hmp hmax A (hin hz t) (hin hz t'), pos_ccn a c hz.1 _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    rw [C_val]
    split_ifs <;> omega
  have hNw : ∀ k, k ∈ hat N ↔ ∃ t : Fin r, gd m I h h2 hm hmp hmax A (pos a c (z - t.val)) = k := by
    intro k
    rw [hN]; unfold gw win; rw [Finset.image_image, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Function.comp_apply]
  have hch := chain_of m I h h2 hm hmp hmax (N := N) (fun t : Fin r => gd m I h h2 hm hmp hmax A (pos a c (z - t.val))) hNw hCw
  have nn : ∀ T ⊆ nds A.s A.b, none ∉ gw m I h h2 hm hmp hmax A T := by
    intro T hT hn
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hn
    exact gd_ne m I h h2 hm hmp hmax A (hT hx) he
  have ginj : ∀ T ⊆ nds A.s A.b, ∀ T' ⊆ nds A.s A.b, gw m I h h2 hm hmp hmax A T = gw m I h h2 hm hmp hmax A T' → T = T' := by
    have : ∀ T ⊆ nds A.s A.b, ∀ T' ⊆ nds A.s A.b, gw m I h h2 hm hmp hmax A T = gw m I h h2 hm hmp hmax A T' → T ⊆ T' := by
      intro T hT T' hT' he x hx
      have : gd m I h h2 hm hmp hmax A x ∈ gw m I h h2 hm hmp hmax A T' := by rw [← he]; exact Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp this
      rwa [← gd_inj m I h h2 hm hmp hmax A (hT' hy) (hT hx) hy']
    exact fun T hT T' hT' he => Finset.Subset.antisymm (this T hT T' hT' he) (this T' hT' T hT he.symm)
  refine ⟨hch, ?_, ?_⟩
  · -- the lower bound
    have hws : ∀ T ∈ wins r A.s A.b, ∃ a c z, Rg r A.s A.b a c z ∧ T = win r a c z := by
      intro T hT
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
      exact ⟨_, _, _, (Finset.mem_filter.mp hx).2, rfl⟩
    have hsub : (wins r A.s A.b).image (fun T => un (gw m I h h2 hm hmp hmax A T)) ⊆ Cls cs (Λ N) := by
      intro U hU
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨a', c', z', h3, rfl⟩ := hws T hT
      rw [mem_Cls, hat_un (nn _ (hsubw h3)), hN]
      exact one_class m I h h2 hm hmp hmax A hP h3 hz
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun T hT T' hT' he => by
      obtain ⟨a1, c1, z1, h4, rfl⟩ := hws T hT
      obtain ⟨a2, c2, z2, h5, rfl⟩ := hws T' hT'
      have := congrArg hat he
      beta_reduce at this
      rw [hat_un (nn _ (hsubw h4)), hat_un (nn _ (hsubw h5))] at this
      exact ginj _ (hsubw h4) _ (hsubw h5) this)] at h3
    exact (card_wins hP).trans h3
  · -- the upper bound
    have hconn : Conn (ext m I h h2 hm hmp hmax) (hat N) := by
      refine conn_of _ _ (fun P hP1 hP2 => ?_)
      have st : ∀ t t' : Fin r, t.val + 1 = t'.val ∨ t'.val + 1 = t.val → P (gd m I h h2 hm hmp hmax A (pos a c (z - t.val))) → P (gd m I h h2 hm hmp hmax A (pos a c (z - t'.val))) :=
        fun t t' ht => hP1 _ ((hNw _).mpr ⟨t, rfl⟩) _ ((hNw _).mpr ⟨t', rfl⟩) (by
          rw [hCw, C_val]; split_ifs <;> omega)
      obtain ⟨k, hk, hk'⟩ := hP2
      obtain ⟨t, rfl⟩ := (hNw k).mp hk
      have up : ∀ n : ℕ, ∀ t' : Fin r, t'.val = t.val + n ∨ t'.val + n = t.val → P (gd m I h h2 hm hmp hmax A (pos a c (z - t'.val))) := by
        intro n
        induction n with
        | zero => intro t' h3; rw [show t' = t from Fin.ext (by omega)]; exact hk'
        | succ n ih =>
          intro t' h3
          have := t'.isLt; have := t.isLt
          rcases h3 with h3 | h3
          · exact st ⟨t'.val - 1, by omega⟩ t' (Or.inl (by simp only; omega)) (ih _ (Or.inl (by simp only; omega)))
          · exact st ⟨t'.val + 1, by omega⟩ t' (Or.inr rfl) (ih _ (Or.inr (by simp only; omega)))
      intro k hk
      obtain ⟨t', rfl⟩ := (hNw k).mp hk
      rcases le_total t'.val t.val with h3 | h3
      · exact up (t.val - t'.val) t' (Or.inr (by omega))
      · exact up (t'.val - t.val) t' (Or.inl (by omega))
    have hcN : (hat N).card = r := by
      have : hat N = Finset.univ.image (fun t : Fin r => gd m I h h2 hm hmp hmax A (pos a c (z - t.val))) := by
        ext k; rw [hNw]; simp
      rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro t t' he
      by_contra hne
      have h3 := hCw t t'
      beta_reduce at he
      rw [← he, hCw t t] at h3
      unfold C at h3
      rw [ite_eq_left rfl, ite_eq_right hne] at h3
      split_ifs at h3 <;> omega
    let cd : Finset B → Finset Cd := fun U => (nds A.s A.b).filter (fun x => gd m I h h2 hm hmp hmax A x ∈ hat U)
    have hcd : ∀ U, gw m I h h2 hm hmp hmax A (cd U) = hat U := by
      intro U
      ext k
      simp only [gw, cd, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hk
        obtain ⟨x, hx, rfl⟩ := gd_cover m I h h2 hm hmp hmax A (k := k) (fun he => none_hat U (by rw [← he]; exact hk))
        exact ⟨x, ⟨hx, hk⟩, rfl⟩
    have hsub : (Cls cs (Λ N)).image cd ⊆ con r A.s A.b := by
      intro T hT
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨w, hw⟩ := mem_Cls.mp hU
      rw [un_hat, un_hat] at hw
      have hT := conn_cls m I h h2 hm hmp hmax hw hconn
      have hcU : (hat U).card = r := by
        have g1 := congrArg (fun X : Submodule ℝ (B →₀ ℝ) => Module.finrank ℝ X) hw
        beta_reduce at g1
        rw [finrank_map, finrank_std, finrank_std] at g1
        have g2 := card_hat U; have g3 := card_hat N
        omega
      have hcs : cd U ⊆ nds A.s A.b := Finset.filter_subset _ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hcs, ?_⟩, ?_⟩
      · rw [← hcU, ← hcd U]
        exact (Finset.card_image_of_injOn (fun x hx y hy he => gd_inj m I h h2 hm hmp hmax A (hcs hx) (hcs hy) he)).symm
      · -- a node that is not the first one has its neighbour in the set, or it is the lowest
        intro x hx
        by_contra hc
        push Not at hc
        obtain ⟨h5, h6, y, hy, h7⟩ := hc
        obtain ⟨i, hi, k, hk, hk1, hC⟩ := hT (gw m I h h2 hm hmp hmax A ((cd U).filter (fun y => y.2 ≠ 0 ∧ y.1 = x.1 ∧ x.2 ≤ y.2)))
          (by rw [← hcd U]; exact Finset.image_subset_image (Finset.filter_subset _ _))
          ⟨gd m I h h2 hm hmp hmax A x, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, h5, rfl, le_rfl⟩)⟩ (fun he => by
            rw [← hcd U] at he
            have h8 := ginj _ ((Finset.filter_subset _ _).trans hcs) _ hcs he
            rw [← h8] at hy
            obtain ⟨_, h9, h10, h11⟩ := Finset.mem_filter.mp hy
            exact absurd h11 (not_le.mpr (h7 h9 h10)))
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hu1, hu2, hu3, hu4⟩ := Finset.mem_filter.mp hu
        rw [← hcd U] at hk
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
        have hv1 : ¬ (v.2 ≠ 0 ∧ v.1 = x.1 ∧ x.2 ≤ v.2) := fun h8 => hk1 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv, h8⟩))
        rw [gd_C m I h h2 hm hmp hmax A (hcs hu1) (hcs hv)] at hC
        have huv : u ≠ v := by rintro rfl; exact hv1 ⟨hu2, hu3, hu4⟩
        rw [ccn, ite_eq_right huv] at hC
        have hv0 := (Finset.mem_filter.mp (hcs hv)).2
        apply h6
        have hx0 : 1 ≤ x.2.val := by
          rcases Nat.eq_zero_or_pos x.2.val with h | h
          · exact absurd (Fin.ext h) h5
          · exact h
        have hu4' : x.2.val ≤ u.2.val := hu4
        have hpv : prd x = v := by
          by_contra hne
          apply hC
          rw [ite_eq_right]
          rintro (⟨h8, _⟩ | ⟨h8, h9⟩ | ⟨h8, _, h9, h10⟩)
          · exact hu2 h8
          · apply hne
            unfold prd
            rw [ite_eq_left (by omega)]
            rcases hv0 with ⟨h10, h11⟩ | ⟨h10, _⟩
            · exact (Prod.ext h11 h10).symm
            · exact absurd h8 h10
          · have h11 : v.2.val < x.2.val := by
              by_contra h12
              exact hv1 ⟨h9, h8.symm.trans hu3, by change x.2.val ≤ v.2.val; omega⟩
            have h13 : 1 ≤ v.2.val := by
              rcases Nat.eq_zero_or_pos v.2.val with h | h
              · exact absurd (Fin.ext h) h9
              · exact h
            apply hne
            unfold prd
            rw [ite_eq_right (by omega)]
            exact Prod.ext (hu3.symm.trans h8) (Fin.ext (by simp only; omega))
        rw [hpv]; exact hv
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun U _ V _ he => by
      have : hat U = hat V := by rw [← hcd U, ← hcd V]; exact congrArg _ he
      rw [← un_hat U, ← un_hat V, this])] at h3
    exact h3.trans (card_con hP)

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms U93Pat U93Chn
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Λ" => P2FCS.YU cs

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

include A in
/-- **The last factor on a flat of type `A_r`.** `S = 2 + 2 s + b` is the greatest mark minus one; the sum of all marks is `6 S`. -/
theorem last_factor {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) {N : Finset B} {r : ℕ} {v : Fin r → B} (c : Ch Φ r v N)
    (hr2 : 2 ≤ r) (hr : r ≤ 4) (he : ∀ x : ℤ, P2T1.chiX cs μ (Λ N) x = P2T1.chiX cs μ X x) (T : Finset ℕ) (hT : Module.finrank ℝ X = T.card + 2)
    (h0 : ∀ t ∈ T, P2T1.chiX cs μ X t = 0) :
    ∃ p q : ℤ, (∀ t : ℤ, P2T1.chiX cs μ X t = (∏ x ∈ T, (t - (x : ℤ))) * (t ^ 2 - p * t + q)) ∧
      2 * (p + ∑ x ∈ T, (x : ℤ)) = (2 + 2 * A.s + A.b) * (6 * ((6 + A.s + A.b) - 2 * r) + (r - 1) * (r - 2)) + r * (r + 1) := by
  have hdim := walls_dim_aux hμ hX (std_flat (cs := cs) N) he
  obtain ⟨p, q, h3, h4⟩ := quad_of_zeros hμ (std_flat (cs := cs) N) T (hdim.trans hT) (fun t ht => by rw [he]; exact h0 t ht)
  refine ⟨p, q, fun t => by rw [← he, h3], ?_⟩
  rw [← h4, card_walls_A m I h h2 hm hmp hmax A c hr (by omega)]
  have h5 : Φ.cor (Pi.single (v ⟨0, by omega⟩) 1) (v ⟨0, by omega⟩) = 2 := by rw [c.hC]; simp [C]
  have hi : ∃ β ∈ Φ.R, ∃ δ ∈ Φ.R, val (Φ.cor β) δ = 0 := by
    let f : B → B → ℤ := fun i j => Φ.cor (Pi.single i 1) j
    have hC0 : A.y 1 1 ≠ none := y_none m I h h2 hm hmp hmax A 1 1 (by have := A.hp 1; omega) (Or.inl (by decide))
    have hC1 : A.y 2 1 ≠ none := y_none m I h h2 hm hmp hmax A 2 1 (by have := A.hp 2; omega) (Or.inl (by decide))
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hC0
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hC1
    have h6 := A.nadj' (a := 1) (b := 2) (by decide) 1 1 le_rfl (by have := A.hp 1; omega) le_rfl (by have := A.hp 2; omega)
    rw [hi, hj] at h6
    exact ⟨_, Φ.simple_mem i, _, Φ.simple_mem j, h6⟩
  obtain ⟨β, hβ, δ, hδ, h7⟩ := hi
  obtain ⟨_, h8, h9⟩ := T4_mark m I h h2 hm hmp hmax A hβ hδ h7
  rw [h8, h9]; ring

/-- One more zero gives the product form. -/
theorem pf_insert {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) (T : Finset ℕ) (hT : Module.finrank ℝ X = T.card + 2)
    (h0 : ∀ t ∈ T, P2T1.chiX cs μ X t = 0) (z : ℕ) (hz : z ∉ T) (h1 : P2T1.chiX cs μ X z = 0) : PF cs μ X := by
  refine factor_of_zeros hμ hX (insert z T) (by rw [Finset.card_insert_of_notMem hz]; omega) (fun t ht => ?_)
  rcases Finset.mem_insert.mp ht with rfl | ht
  exacts [h1, h0 t ht]

/-- **The place.** On a flat of a short dimension the value at the point count `t₀` is zero, or the flat is of type `A_r`, and then the rule at
minus one holds with the number `k` of chains, `5 + b ≤ k ≤ 5 + b + s`. -/
theorem place {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) {r t₀ : ℕ}
    (hr : (r = 3 ∧ t₀ = 5 ∧ A.b = 0 ∧ Module.finrank ℝ X = 3) ∨ (r = 2 + 2 * A.s ∧ t₀ = 7 + 4 * A.b ∧ Module.finrank ℝ X + A.s = 4 + A.b)) :
    P2T1.chiX cs μ X t₀ = 0 ∨ ∃ (N : Finset B) (v : Fin r → B) (k : ℤ), Ch Φ r v N ∧ (∀ x : ℤ, P2T1.chiX cs μ (Λ N) x = P2T1.chiX cs μ X x) ∧
      0 < P2T1.chiX cs μ X t₀ ∧ (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-1) = k * P2T1.chiX cs μ X t₀ ∧ 5 + (A.b : ℤ) ≤ k ∧ k ≤ 5 + A.b + A.s := by
  have hsb := A.hsb; have hb := A.hb
  by_cases hne : P2T1.chiX cs μ X t₀ = 0
  · exact Or.inl hne
  right
  have hP : Pl r A.s A.b := ⟨hsb, hb, by omega⟩
  -- the zero set is a window
  obtain ⟨k1, k2, N, ⟨a, c, z, hz, hN⟩, k4, k5⟩ : 0 < P2T1.chiX cs μ X t₀ ∧ (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-1) = (Cls cs X).card * P2T1.chiX cs μ X t₀ ∧
      ∃ N : Finset B, (∃ a c z, Rg r A.s A.b a c z ∧ hat N = gw m I h h2 hm hmp hmax A (win r a c z)) ∧ (Cls cs X).card = (Cls cs (Λ N)).card ∧
        ∀ x : ℤ, P2T1.chiX cs μ (Λ N) x = P2T1.chiX cs μ X x := by
    have y00 : A.y 0 0 = A.c := A.y0 0
    rcases hr with ⟨rfl, rfl, hb0, hd⟩ | ⟨rfl, rfl, hd⟩
    · have hs : A.s = 0 := by omega
      obtain ⟨k1, k2, N, ⟨d, hN⟩, k4, k5⟩ := ratio5 m I h h2 hm hmp hmax A hs hb0 hμ hX hd (by exact_mod_cast hne)
      refine ⟨by exact_mod_cast k1, by exact_mod_cast k2, N, ?_, k4, k5⟩
      have f3 : ∀ d : Fin 3, ∃ a a' : Fin 3, a ≠ a' ∧ ∀ e, e ≠ d ↔ e = a ∨ e = a' := by decide
      obtain ⟨a, a', haa, had⟩ := f3 d
      have hR : ∀ a a' : Fin 3, a ≠ a' → Rg 3 0 0 a a' 1 := by decide
      have hw : ∀ a a' : Fin 3, win 3 a a' 1 = {(a, 1), (0, 0), (a', 1)} := by decide
      refine ⟨a, a', 1, by rw [hs, hb0]; exact hR a a' haa, ?_⟩
      rw [hw]
      ext k
      refine (hN k).trans ?_
      simp only [gw, gd, Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
      change _ ↔ k = A.y a 1 ∨ k = A.y 0 0 ∨ k = A.y a' 1
      rw [y00]
      constructor
      · rintro (h3 | ⟨e, he, h3⟩)
        · exact Or.inr (Or.inl h3)
        · rcases (had e).mp he with h4 | h4
          · exact Or.inl (by rw [h3, h4])
          · exact Or.inr (Or.inr (by rw [h3, h4]))
      · rintro (h3 | h3 | h3)
        · exact Or.inr ⟨a, (had a).mpr (Or.inl rfl), h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨a', (had a').mpr (Or.inr rfl), h3⟩
    · haveI : NeZero (7 + 4 * A.b) := ⟨by omega⟩
      obtain ⟨k1, k2, N, k3, k4, k5⟩ := ratio m I h h2 hm hmp hmax A (t := 7 + 4 * A.b) (by push_cast; ring) hμ hX hd hne
      refine ⟨k1, k2, N, ?_, k4, k5⟩
      rcases k3 with ⟨hs, hN⟩ | ⟨hs, a, _, hN⟩
      · -- the marks at least four
        have hb1 : A.b = 1 := by omega
        have hw : win 4 0 1 2 = {((0, 2) : Cd), (0, 1), (0, 0), (1, 1)} := by decide
        have hR : Rg 4 1 1 0 1 2 := by decide
        rw [hs, hb1]
        refine ⟨0, 1, 2, hR, ?_⟩
        rw [show 2 + 2 * 1 = 4 from rfl, hw]
        have p0 : A.p 0 = 6 := by have := A.p0; omega
        have p1 : A.p 1 = 3 := by have := A.p1; omega
        have p2 : A.p 2 = 2 := by have := A.p2; omega
        have hM : (ext m I h h2 hm hmp hmax).mu A.c = 6 := by rw [A.M, hs, hb1]; norm_num
        have mk0 := fun k (hk : k < 6) => A.mark 0 k (by omega)
        have mk1 := fun k (hk : k < 3) => A.mark 1 k (by omega)
        have mk2 := fun k (hk : k < 2) => A.mark 2 k (by omega)
        have q1 : A.q 1 = 2 := by rw [A.q1, hs]; norm_num
        have q2 : A.q 2 = 3 := by rw [A.q2, hs, hb1]; norm_num
        rw [hM, A.q0] at mk0; rw [hM, q1] at mk1; rw [hM, q2] at mk2
        ext k
        refine (hN k).trans ?_
        simp only [gw, gd, Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
        change _ ↔ k = A.y 0 2 ∨ k = A.y 0 1 ∨ k = A.y 0 0 ∨ k = A.y 1 1
        rw [y00]
        constructor
        · intro hi
          by_cases hic : k = A.c
          · tauto
          obtain ⟨a, l, g1, g2, rfl⟩ := A.cover k hic
          have f3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
          rcases f3 with rfl | rfl | rfl
          · rw [mk0 l (by omega)] at hi
            have : l = 1 ∨ l = 2 := by omega
            rcases this with rfl | rfl <;> tauto
          · rw [mk1 l (by omega)] at hi
            have : l = 1 := by omega
            subst this; tauto
          · rw [mk2 l (by omega)] at hi; omega
        · rintro (rfl | rfl | rfl | rfl)
          · rw [mk0 2 (by norm_num)]; norm_num
          · rw [mk0 1 (by norm_num)]; norm_num
          · rw [hM]; norm_num
          · rw [mk1 1 (by norm_num)]; norm_num
      · have hR : ∀ a : Fin 3, ∃ c, Rg 2 0 0 a c 1 ∧ Rg 2 0 1 a c 1 ∧ win 2 a c 1 = {(a, 1), (0, 0)} := by decide
        obtain ⟨c, g1, g2, hw⟩ := hR a
        have hbb : A.b = 0 ∨ A.b = 1 := by omega
        rw [hs]
        refine ⟨a, c, 1, by rcases hbb with e | e <;> rw [e]; exacts [g1, g2], ?_⟩
        rw [show 2 + 2 * 0 = 2 from rfl, hw]
        ext k
        refine (hN k).trans ?_
        simp only [gw, gd, Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
        change _ ↔ k = A.y a 1 ∨ k = A.y 0 0
        rw [y00]; exact or_comm
  obtain ⟨⟨v, hc⟩, k6, k7⟩ := chain_place m I h h2 hm hmp hmax A hP hz hN
  rw [← k4] at k6 k7
  exact ⟨N, v, (Cls cs X).card, hc, k5, k1, k2, by exact_mod_cast k6, by exact_mod_cast k7⟩

/-- **The arithmetic of the last factor**, for all places. `d` is the dimension. -/
theorem last_zero {r t₀ s b d : ℕ} {T : Finset ℕ} {p q k : ℤ} (hr : (r = 3 ∧ t₀ = 5 ∧ b = 0 ∧ d = 3) ∨ (r = 2 + 2 * s ∧ t₀ = 7 + 4 * b ∧ d + s = 4 + b))
    (hsb : s ≤ b) (hb : b ≤ 1) (hT : T = if r = 3 then {1} else if b = s then {1, 5 + 2 * s} else {1, 5 + 2 * s, 7})
    (h4 : 2 * (p + ∑ x ∈ T, (x : ℤ)) = (2 + 2 * s + b) * (6 * ((6 + s + b) - 2 * r) + (r - 1) * (r - 2)) + r * (r + 1))
    (k1 : 0 < (∏ x ∈ T, ((t₀ : ℤ) - x)) * ((t₀ : ℤ) ^ 2 - p * t₀ + q))
    (k2 : (-1) ^ d * ((∏ x ∈ T, ((-1 : ℤ) - x)) * ((-1) ^ 2 - p * (-1) + q)) = k * ((∏ x ∈ T, ((t₀ : ℤ) - x)) * ((t₀ : ℤ) ^ 2 - p * t₀ + q)))
    (k6 : 5 + (b : ℤ) ≤ k) (k7 : k ≤ 5 + b + s) :
    (((t₀ - if r = 3 then 2 else 3 : ℕ) : ℤ)) ^ 2 - p * ((t₀ - if r = 3 then 2 else 3 : ℕ) : ℤ) + q = 0 := by
  have hc : (r = 2 ∧ t₀ = 7 ∧ s = 0 ∧ b = 0 ∧ d = 4) ∨ (r = 3 ∧ t₀ = 5 ∧ s = 0 ∧ b = 0 ∧ d = 3) ∨
      (r = 2 ∧ t₀ = 11 ∧ s = 0 ∧ b = 1 ∧ d = 5) ∨ (r = 4 ∧ t₀ = 11 ∧ s = 1 ∧ b = 1 ∧ d = 4) := by omega
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    norm_num at hT <;> subst hT <;> norm_num at h4 k1 k2 k6 k7 ⊢
  · have hp : p = 9 := by linarith
    have hk : k = 5 := by linarith
    subst hp hk; linarith
  · have hp : p = 7 := by linarith
    have hk : k = 5 := by linarith
    subst hp hk; linarith
  · have hp : p = 17 := by linarith
    have hk : k = 6 := by linarith
    subst hp hk; linarith
  · have hp : p = 17 := by linarith
    subst hp
    have : k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl <;> omega

/-- **The last factor.** One computation: `last_factor` gives `p`, the rule at minus one and the number of chains give the constant. -/
theorem pf_short {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) {r t₀ : ℕ}
    (hr : (r = 3 ∧ t₀ = 5 ∧ A.b = 0 ∧ Module.finrank ℝ X = 3) ∨ (r = 2 + 2 * A.s ∧ t₀ = 7 + 4 * A.b ∧ Module.finrank ℝ X + A.s = 4 + A.b))
    (T : Finset ℕ) (hT : Module.finrank ℝ X = T.card + 2) (h0 : ∀ t ∈ T, P2T1.chiX cs μ X t = 0)
    (hT' : T = if r = 3 then {1} else if A.b = A.s then {1, 5 + 2 * A.s} else {1, 5 + 2 * A.s, 7}) : PF cs μ X := by
  have hsb := A.hsb; have hb := A.hb
  rcases place m I h h2 hm hmp hmax A hμ hX hr with h3 | ⟨N, v, k, c, k5, k1, k2, k6, k7⟩
  · refine pf_insert hμ hX T hT h0 t₀ ?_ h3
    rw [hT']; split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  obtain ⟨p, q, h3, h4⟩ := last_factor m I h h2 hm hmp hmax A hμ hX c (by omega) (by omega) k5 T hT h0
  rw [h3] at k1
  rw [h3, h3] at k2
  refine pf_insert hμ hX T hT h0 (t₀ - (if r = 3 then 2 else 3)) ?_ ?_
  · rw [hT']; split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  rw [h3]
  apply mul_eq_zero_of_right
  exact last_zero hr hsb hb hT' h4 k1 k2 k6 k7

include m in
/-- **The product form with one root length and a mark at least three.** -/
theorem pf_all' (hirr : F16.IsIrreducible M) (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (h3 : ∃ i, 3 ≤ mk i)
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) : PF cs μ X := by
  obtain ⟨i, hi⟩ := h3
  obtain ⟨A⟩ := exists_std (E := ext m I h h2 hm hmp hmax) ⟨some i, by change (3 : ℤ) ≤ mk i; exact_mod_cast hi⟩
  have hsb := A.hsb; have hb := A.hb
  by_cases hd0 : X = ⊥
  · exact HXP53AAux.factor_low cs hμ hX (by rw [hd0]; simp)
  have h1 : P2T1.chiX cs μ X 1 = 0 := by
    obtain ⟨q, _, _, hq⟩ := HXP53AAux.exists_monic_quotient cs hμ hX hd0
    rw [hq]; simp
  rcases pf_out m hirr I h h2 hm hmp hmax A hμ hX with h4 | ⟨h4, h5, h6⟩ | ⟨h4, _, T, h5, h6, h7⟩
  · exact h4
  · refine pf_short m I h h2 hm hmp hmax A hμ hX (r := 3) (t₀ := 5) (Or.inl ⟨rfl, rfl, h5, h6⟩) {1} (by rw [h6]; rfl) (fun t ht => ?_) rfl
    rw [Finset.mem_singleton.mp ht]; exact h1
  · refine pf_short m I h h2 hm hmp hmax A hμ hX (r := 2 + 2 * A.s) (t₀ := 7 + 4 * A.b) (Or.inr ⟨rfl, rfl, h4⟩) T h5 h6 ?_
    rw [ite_eq_right (by omega)]
    -- the zeros, from their product
    ext x
    have h8 : x ∈ T ↔ ∏ t ∈ T, ((x : ℤ) - t) = 0 := by
      rw [Finset.prod_eq_zero_iff]
      constructor
      · intro hx; exact ⟨x, hx, sub_self _⟩
      · rintro ⟨y, hy, he⟩
        have : x = y := by have : (x : ℤ) = y := by linarith
                           exact_mod_cast this
        rw [this]; exact hy
    rw [h8, h7]
    split_ifs with hbs
    · rw [mul_one, mul_eq_zero, Finset.mem_insert, Finset.mem_singleton]; omega
    · rw [mul_eq_zero, mul_eq_zero, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]; omega

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms U93Pat
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- A chain `Ch` of nodes with `n + 1` nodes gives, in each real inner
product space `E` with a linear map `f` that takes the geometric form to the inner product, vectors `u 0, ..., u n` with the three clauses of
`CHR.IsChain u`: squared norm two, product `-1` for neighbours, product zero for the other pairs. The clauses are written out, because the module
with the name `CHR.IsChain` is not in the library build. -/
theorem Ch.rootChain {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) (h : SL M s Φ) {n : ℕ} {v : Fin (n + 1) → B} {N : Finset B} (c : Ch Φ (n + 1) v N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : (B →₀ ℝ) →ₗ[ℝ] E)
    (hf : ∀ x y, inner ℝ (f x) (f y) = F16.CoxeterMatrix.geometricForm M x y) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ u : Fin (n + 1) → E, (∀ i, u i = κ • f (s (v i) • F16.simpleRoot (v i))) ∧
      (∀ i, inner ℝ (u i) (u i) = (2 : ℝ)) ∧
      (∀ i j : Fin (n + 1), i.val + 1 = j.val → inner ℝ (u i) (u j) = (-1 : ℝ)) ∧
      (∀ i j : Fin (n + 1), i.val + 1 < j.val → inner ℝ (u i) (u j) = (0 : ℝ)) := by
  obtain ⟨L, hL, hL'⟩ := h
  have hk : (√L)⁻¹ * ((√L)⁻¹ * L) = 1 := by
    have h1 : √L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have h2 := Real.mul_self_sqrt hL.le
    field_simp; nlinarith
  have key : ∀ i j, inner ℝ ((√L)⁻¹ • f (s (v i) • F16.simpleRoot (v i))) ((√L)⁻¹ • f (s (v j) • F16.simpleRoot (v j))) = ((C (n + 1) i j : ℤ) : ℝ) := by
    intro i j
    have h1 := pr_qf m hL hL' (Φ.simple_mem (v i)) (Pi.single (v j) 1)
    rw [val_single, c.hC, qf, sv_single, sv_single] at h1
    rw [real_inner_smul_left, real_inner_smul_right, hf, ← h1]
    calc _ = ((√L)⁻¹ * ((√L)⁻¹ * L)) * ((C (n + 1) i j : ℤ) : ℝ) := by ring
      _ = _ := by rw [hk, one_mul]
  refine ⟨(√L)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hL), _, fun _ => rfl, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · rw [key]; simp [C]
  · rw [key]; unfold C
    rw [if_neg (by rintro rfl; omega), if_pos (Or.inl hij)]; norm_num
  · rw [key]; unfold C
    rw [if_neg (by rintro rfl; omega), if_neg (by omega)]; norm_num

/-- Such a space and such a map exist, so the hypothesis of the bridge can always be met. -/
theorem exists_isometric_map (cs : CoxeterSystem M W) : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (f : (B →₀ ℝ) →ₗ[ℝ] E),
    ∀ x y, inner ℝ (f x) (f y) = F16.CoxeterMatrix.geometricForm M x y := by
  let core : InnerProductSpace.Core ℝ (B →₀ ℝ) :=
    { inner := fun x y => F16.CoxeterMatrix.geometricForm M x y
      conj_inner_symm := fun x y => by
        change (starRingEnd ℝ) (F16.CoxeterMatrix.geometricForm M y x) = F16.CoxeterMatrix.geometricForm M x y
        rw [conj_trivial]
        exact F16.Glue.geometricForm_comm y x
      re_inner_nonneg := fun x => by
        change 0 ≤ RCLike.re (F16.CoxeterMatrix.geometricForm M x x)
        rw [RCLike.re_to_real]
        by_cases hx : x = 0
        · subst hx; simp
        · exact (F16.Glue.geometricForm_pos cs x hx).le
      add_left := fun x y z => LinearMap.map_add₂ (F16.CoxeterMatrix.geometricForm M) x y z
      smul_left := fun x y r => by
        change F16.CoxeterMatrix.geometricForm M (r • x) y = (starRingEnd ℝ) r * F16.CoxeterMatrix.geometricForm M x y
        rw [conj_trivial]
        exact LinearMap.map_smul₂ (F16.CoxeterMatrix.geometricForm M) r x y
      definite := fun x hx => by
        by_contra h0
        exact (F16.Glue.geometricForm_pos cs x h0).ne' hx }
  exact ⟨B →₀ ℝ, @InnerProductSpace.Core.toNormedAddCommGroup ℝ (B →₀ ℝ) _ _ _ core, InnerProductSpace.ofCore core.toCore, LinearMap.id, fun _ _ => rfl⟩

end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- **The product form for every irreducible system**, with the new proof for a mark of at least three. -/
theorem product_form' (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M) {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) : PF cs μ X := by
  by_cases hd : Module.finrank ℝ X ≤ 2
  · exact HXP53AAux.factor_low cs hμ hX hd
  have hle : Module.finrank ℝ X ≤ Fintype.card B := by
    rw [← Module.finrank_finsupp_self (R := ℝ) (ι := B)]; exact Submodule.finrank_le X
  by_cases hn : Fintype.card B ≤ 4
  · exact pf_big hirr (by omega) hμ hX (by omega)
  have hn5 : 5 ≤ Fintype.card B := by omega
  obtain ⟨s, Φ, m⟩ := exists_model cs (P53G.high_rank cs hirr hn5)
  have I := irr_of_model m hirr
  obtain ⟨mk, h1, h2, h3⟩ := highest I
  by_cases h4 : ∀ i, mk i ≤ 2
  · exact roots_of_le_two m I h1 h2 h3 h4 hμ hX
  push Not at h4
  obtain ⟨i₀, hi₀⟩ := h4
  have hle4 := P53D.labels_le_four cs hirr hn5
  have hpos : ∀ i j, M i j ≠ 0 := by
    intro i j h
    have hp := orderOf_pos (cs.simple i * cs.simple j)
    rw [F16.Glue.orderOf_simple_mul_simple, h] at hp
    exact lt_irrefl _ hp
  have hlab : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3 := by
    intro i j
    have h5 : M i j ≠ 4 := fun h => by have := marks_le_two m I hle4 hpos hn5 h h1 h2 h3 i₀; omega
    have := hle4 i j; have := hpos i j; omega
  exact pf_all' m hirr I (sl_of_labels m hirr hlab) (by omega) h1 h2 h3 ⟨i₀, by omega⟩ hμ hX

end L93Glue

open private HXP1K57BAux.exists_mobius from Library.Steps.P1k57

theorem U93PROD.fact53 : P1T53R.FACT53 := by
  intro B W _ _ M _ _ _ cs hirr μ hμ X hX
  exact L93Glue.product_form' cs hirr hμ hX

theorem U93PROD.unitProof_U93PROD : L93PROD.UNIT_L93PROD := by
  classical
  refine ⟨U93PROD.fact53, P1T53R.unitProof_P1T53R U93PROD.fact53, ?_, P1T63.unitProof_P1T63⟩
  intro B W _ _ M _ _ _ cs hir
  refine ⟨HXP1K57BAux.exists_mobius cs, fun μ hμ => ?_⟩
  have h (X : Submodule ℝ (B →₀ ℝ)) : ∃ e : Fin (Module.finrank ℝ X) → ℕ, P2T1.IsFlat cs X →
      ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i : Fin (Module.finrank ℝ X), (t - (e i : ℤ)) := by
    by_cases hX : P2T1.IsFlat cs X
    · obtain ⟨e, he⟩ := U93PROD.fact53 B W M cs hir μ hμ X hX
      exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => 0, fun h => (hX h).elim⟩
  choose b hb using h
  exact ⟨b, fun X hX t => hb X hX t⟩
