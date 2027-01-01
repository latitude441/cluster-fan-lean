/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main
public import Library.Base051.Base
public import Library.Base051.Iota
public import Library.Base051.HalfApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace DihApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem neg_simpleRoot_inj' {i j : B} (h : -simpleRoot i = -simpleRoot j) : i = j := by
  have h' : simpleRoot i = simpleRoot j := neg_injective h
  unfold F16.simpleRoot at h'
  exact Finsupp.single_left_injective one_ne_zero h'

theorem iter_succ' [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (n : ℕ) (x : B →₀ ℝ) :
    (Rphi χ)^[n + 1] x = Rphi χ ((Rphi χ)^[n] x) :=
  Function.iterate_succ_apply' (Rphi χ) n x

theorem iter_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (n : ℕ) (x : B →₀ ℝ) :
    (Rphi χ)^[n + 1] x = (Rphi χ)^[n] (Rphi χ x) :=
  Function.iterate_succ_apply (Rphi χ) n x

theorem iter_add [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m n : ℕ) (x : B →₀ ℝ) :
    (Rphi χ)^[m + n] x = (Rphi χ)^[m] ((Rphi χ)^[n] x) :=
  Function.iterate_add_apply (Rphi χ) m n x

theorem negmem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (j : B) : -simpleRoot j ∈ aPos cs :=
  F47.Shared.neg_simpleRoot_mem_aPos' cs j

theorem iter_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (n : ℕ)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : (Rphi χ)^[n] a ∈ aPos cs := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [iter_succ']
    exact F47.Shared.rphi_mem_aPos cs χ ih

theorem rot_N [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : (Rphi χ)^[χ.order + 2] a = a :=
  (Base.rot_order cs hirr χ).1 a ha

theorem iter_period [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (Rphi χ)^[(χ.order + 2) * t] a = a := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, iter_add, rot_N cs hirr χ ha, ih]

theorem iter_mod [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (k : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (Rphi χ)^[k] a = (Rphi χ)^[k % (χ.order + 2)] a := by
  have hk : (Rphi χ)^[k] a = (Rphi χ)^[k % (χ.order + 2) + (χ.order + 2) * (k / (χ.order + 2))] a := by
    rw [Nat.mod_add_div k (χ.order + 2)]
  rw [hk, iter_add, iter_period cs hirr χ _ ha]

theorem order_pos [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : 0 < χ.order := by
  unfold F16.Bicolouring.order
  exact orderOf_pos _

/-- `-α_j` lies in `Π^(0)` (white) or `Π^(h+1)` (black). -/
theorem neg_mem_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (j : B) :
    -simpleRoot j ∈ lev χ (if χ.colour j = true then χ.order + 1 else 0) := by
  by_cases hj : χ.colour j = true
  · rw [if_pos hj, (F47.Shared.top_levels cs χ (Base.levelsL1_F47 cs hirr χ)).2]
    exact ⟨j, hj, rfl⟩
  · rw [if_neg hj, F47.Shared.lev_zero]
    exact ⟨j, by simpa using hj, rfl⟩

theorem lev_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (k : ℕ) (u v : B) (h : (Rphi χ)^[k] (-simpleRoot u) = -simpleRoot v) :
    ((if χ.colour u = true then χ.order + 1 else 0) + (2 * k) % (χ.order + 2)) % (χ.order + 2) =
      (if χ.colour v = true then χ.order + 1 else 0) := by
  have hL := Base.levelsL1_F47 cs hirr χ
  have hu : (if χ.colour u = true then χ.order + 1 else 0) ≤ χ.order + 1 := by split_ifs <;> omega
  have hv : (if χ.colour v = true then χ.order + 1 else 0) ≤ χ.order + 1 := by split_ifs <;> omega
  have h1 := F47.Shared.lev_iterate cs χ hL hu (neg_mem_lev cs hirr χ u) k
  rw [h] at h1
  have hlt : ((if χ.colour u = true then χ.order + 1 else 0) + 2 * k) % (χ.order + 2) ≤ χ.order + 1 := by
    have := Nat.mod_lt ((if χ.colour u = true then χ.order + 1 else 0) + 2 * k)
      (show χ.order + 2 > 0 by omega)
    omega
  rw [Nat.add_mod_mod]
  exact F47.Shared.lev_unique cs χ hL hlt hv h1 (neg_mem_lev cs hirr χ v)

theorem mod_cases (N x : ℕ) (hx : x < 2 * N) : x % N = x ∨ x % N + N = x := by
  by_cases hc : x < N
  · left; exact Nat.mod_eq_of_lt hc
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The level classification of `R^k` sending a negative simple root to a negative simple root. -/
theorem rot_class [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (k : ℕ) (u v : B) (h : (Rphi χ)^[k] (-simpleRoot u) = -simpleRoot v) :
    ((2 * k) % (χ.order + 2) = 0 ∧ χ.colour u = χ.colour v) ∨
      ((2 * k) % (χ.order + 2) = χ.order + 1 ∧ χ.colour u = false ∧ χ.colour v = true) ∨
      ((2 * k) % (χ.order + 2) = 1 ∧ χ.colour u = true ∧ χ.colour v = false) := by
  have he := lev_eq cs hirr χ k u v h
  have hr : (2 * k) % (χ.order + 2) < χ.order + 2 := Nat.mod_lt _ (by omega)
  have hpos := order_pos χ
  revert he hr
  generalize (2 * k) % (χ.order + 2) = r
  intro he hr
  cases hu : χ.colour u <;> cases hv : χ.colour v <;> rw [hu, hv] at he
  · rw [if_neg Bool.false_ne_true] at he
    rcases mod_cases (χ.order + 2) (0 + r) (by omega) with h1 | h1 <;> rw [he] at h1
    · exact Or.inl ⟨by omega, rfl⟩
    · omega
  · rw [if_neg Bool.false_ne_true, if_pos rfl] at he
    rcases mod_cases (χ.order + 2) (0 + r) (by omega) with h1 | h1 <;> rw [he] at h1
    · exact Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)
    · omega
  · rw [if_pos rfl, if_neg Bool.false_ne_true] at he
    rcases mod_cases (χ.order + 2) (χ.order + 1 + r) (by omega) with h1 | h1 <;> rw [he] at h1
    · omega
    · exact Or.inr (Or.inr ⟨by omega, rfl, rfl⟩)
  · rw [if_pos rfl] at he
    rcases mod_cases (χ.order + 2) (χ.order + 1 + r) (by omega) with h1 | h1 <;> rw [he] at h1
    · exact Or.inl ⟨by omega, rfl⟩
    · omega

theorem mul_mod_two (k N : ℕ) : (2 * (k % N)) % N = (2 * k) % N := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- `R^k` with `(h + 2) ∣ 2k` is the identity or `ι` on `Φ_{≥-1}`. -/
theorem rot_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (k : ℕ) (hr : (2 * k) % (χ.order + 2) = 0) :
    (∀ a ∈ aPos cs, (Rphi χ)^[k] a = a) ∨
      (Even χ.order ∧ ∀ a ∈ aPos cs, (Rphi χ)^[k] a =
        -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a)) := by
  have h2 : (2 * (k % (χ.order + 2))) % (χ.order + 2) = 0 := by rw [mul_mod_two]; exact hr
  have hlt0 := Nat.mod_lt k (show χ.order + 2 > 0 by omega)
  have hlt : 2 * (k % (χ.order + 2)) < 2 * (χ.order + 2) := by omega
  rcases mod_cases _ _ hlt with h1 | h1 <;> rw [h2] at h1
  · left
    intro a ha
    rw [iter_mod cs hirr χ k ha, show k % (χ.order + 2) = 0 by omega]
    rfl
  · right
    have heven : Even χ.order := ⟨k % (χ.order + 2) - 1, by omega⟩
    refine ⟨heven, fun a ha => ?_⟩
    rw [iter_mod cs hirr χ k ha, show k % (χ.order + 2) = (χ.order + 2) / 2 by omega]
    exact F47.rhalf cs hirr χ (Base.levelsL1_F47 cs hirr χ) heven a ha

theorem iota_neg [Finite W] (cs : CoxeterSystem M W) (u : B) :
    -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (-simpleRoot u)) =
      -simpleRoot (F16.opp cs Set.univ u) := by
  rw [map_neg, neg_neg]
  exact F20.Glue.longest_simpleRoot cs u

theorem iota_iota [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ)
      (-(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a))) = a := by
  have h0 : F16.longest cs Set.univ * F16.longest cs Set.univ = 1 := F20.Glue.longest_mul_self cs
  rw [map_neg, neg_neg, ← F16.Glue.geometricRepresentation_mul_apply, h0,
    F16.Glue.geometricRepresentation_one_apply]

theorem iota_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a) ∈ aPos cs := by
  rcases Nat.even_or_odd χ.order with he | ho
  · rw [← F47.rhalf cs hirr χ (Base.levelsL1_F47 cs hirr χ) he a ha]
    exact iter_mem cs χ _ ha
  · rw [← (HalfApi.half_gamma cs hirr χ).2 ho a ha]
    exact F47.Shared.sphi_mem_aPos cs χ (iter_mem cs χ _ ha)

theorem sphi_negWhite [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = false) : Sphi χ (-simpleRoot j) = -simpleRoot j := by
  have h : Sphi χ (-simpleRoot j) = F20.tauC (F20.Glue.ofF16 χ) true (-simpleRoot j) :=
    (F20.tau_eq cs (F20.Glue.ofF16 χ)).1 _
  rw [h]
  exact F20.TauApi.TauInt.tauC_neg_simpleRoot_of_ne (F20.Glue.ofF16 χ) (e := true)
    (by change χ.colour j ≠ true; rw [hj]; simp)

theorem sphi_negBlack [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = true) : Sphi χ (-simpleRoot j) = simpleRoot j := by
  have h : Sphi χ (-simpleRoot j) = F20.tauC (F20.Glue.ofF16 χ) true (-simpleRoot j) :=
    (F20.tau_eq cs (F20.Glue.ofF16 χ)).1 _
  rw [h]
  exact F20.TauApi.TauInt.tauC_neg_simpleRoot_self (F20.Glue.ofF16 χ) (e := true) hj

theorem sr_eq_tau [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : Sphi χ (Rphi χ a) = F20.tauC (F20.Glue.ofF16 χ) false a :=
  (F20.tau_eq cs (F20.Glue.ofF16 χ)).2.2.1 a ha

theorem s_eq_tau [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi χ a = F20.tauC (F20.Glue.ofF16 χ) true a :=
  (F20.tau_eq cs (F20.Glue.ofF16 χ)).1 a

theorem srsr [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : Sphi χ (Rphi χ (Sphi χ (Rphi χ a))) = a :=
  F47.Shared.sr_sr cs χ ha

/-- `R^k (-α_u) = -α_v` forces `R^k ∈ {1, ι, S R ι, S ι}` on `Φ_{≥-1}`. -/
theorem rot_stab [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (k : ℕ) (u v : B) (h : (Rphi χ)^[k] (-simpleRoot u) = -simpleRoot v) :
    ((∀ a ∈ aPos cs, (Rphi χ)^[k] a = a) ∧ u = v) ∨
    ((∀ a ∈ aPos cs, (Rphi χ)^[k] a =
        -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a)) ∧
      F16.opp cs Set.univ u = v) ∨
    (χ.colour v = true ∧ (∀ a ∈ aPos cs, (Rphi χ)^[k] a =
        Sphi χ (Rphi χ (-(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a)))) ∧
      F16.opp cs Set.univ u = v) ∨
    (χ.colour v = false ∧ (∀ a ∈ aPos cs, (Rphi χ)^[k] a =
        Sphi χ (-(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a))) ∧
      F16.opp cs Set.univ u = v) := by
  have hpos := order_pos χ
  have hlt0 := Nat.mod_lt k (show χ.order + 2 > 0 by omega)
  have hlt : 2 * (k % (χ.order + 2)) < 2 * (χ.order + 2) := by omega
  have hm2 := mul_mod_two k (χ.order + 2)
  -- parity: for `h` even, `(2k) mod (h+2)` is even
  have hpar : Even χ.order → (2 * k) % (χ.order + 2) % 2 = 0 := by
    rintro ⟨p, hp⟩
    rw [Nat.mod_mod_of_dvd _ ⟨p + 1, by omega⟩]
    omega
  rcases rot_class cs hirr χ k u v h with ⟨hr, -⟩ | ⟨hr, hu, hv⟩ | ⟨hr, hu, hv⟩
  · rcases rot_zero cs hirr χ k hr with hid | ⟨-, hiota⟩
    · exact Or.inl ⟨hid, neg_simpleRoot_inj' ((hid _ (negmem cs u)).symm.trans h)⟩
    · refine Or.inr (Or.inl ⟨hiota, neg_simpleRoot_inj' ?_⟩)
      rw [← iota_neg cs u, ← hiota _ (negmem cs u), h]
  · -- `2k ≡ h + 1`: `h` odd, `R^k = R^{(h+1)/2} = S R ι`
    have hodd : Odd χ.order := by
      rcases Nat.even_or_odd χ.order with he | ho
      · have := hpar he
        rw [hr] at this
        obtain ⟨p, hp⟩ := he
        omega
      · exact ho
    obtain ⟨p, hp⟩ := hodd
    have hkm : k % (χ.order + 2) = p + 1 := by
      rcases mod_cases _ _ hlt with h1 | h1 <;> rw [hm2, hr] at h1 <;> omega
    have hform : ∀ a ∈ aPos cs, (Rphi χ)^[k] a =
        Sphi χ (Rphi χ (-(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a))) := by
      intro a ha
      rw [← (HalfApi.half_gamma cs hirr χ).2 ⟨p, hp⟩ a ha, show (χ.order + 3) / 2 = p + 1 + 1 by omega,
        iter_succ', srsr cs χ (iter_mem cs χ _ ha), iter_mod cs hirr χ k ha, hkm]
    refine Or.inr (Or.inr (Or.inl ⟨hv, hform, ?_⟩))
    have hc : χ.colour (F16.opp cs Set.univ u) = true := by
      rw [(Iota.opp_colour cs hirr χ).2 ⟨p, hp⟩ u, hu]; rfl
    apply neg_simpleRoot_inj'
    rw [← h, hform _ (negmem cs u), iota_neg cs u, F47.ResApi.sr_negBlack cs χ _ hc]
  · -- `2k ≡ 1`: `h` odd, `R^k = R^{(h+3)/2} = S ι`
    have hodd : Odd χ.order := by
      rcases Nat.even_or_odd χ.order with he | ho
      · have := hpar he
        rw [hr] at this
        omega
      · exact ho
    obtain ⟨p, hp⟩ := hodd
    have hkm : k % (χ.order + 2) = p + 2 := by
      rcases mod_cases _ _ hlt with h1 | h1 <;> rw [hm2, hr] at h1 <;> omega
    have hform : ∀ a ∈ aPos cs, (Rphi χ)^[k] a =
        Sphi χ (-(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a)) := by
      intro a ha
      rw [← (HalfApi.half_gamma cs hirr χ).2 ⟨p, hp⟩ a ha, show (χ.order + 3) / 2 = p + 2 by omega,
        F47.Shared.sphi_sphi cs χ (iter_mem cs χ _ ha), iter_mod cs hirr χ k ha, hkm]
    refine Or.inr (Or.inr (Or.inr ⟨hv, hform, ?_⟩))
    have hc : χ.colour (F16.opp cs Set.univ u) = false := by
      rw [(Iota.opp_colour cs hirr χ).2 ⟨p, hp⟩ u, hu]; rfl
    apply neg_simpleRoot_inj'
    rw [← h, hform _ (negmem cs u), iota_neg cs u, sphi_negWhite cs χ hc]

theorem stab_core [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (k : ℕ) (s : Bool) (u v : B)
    (hg : (if s then Sphi χ else id) ((Rphi χ)^[k] (-simpleRoot u)) = -simpleRoot v) :
    ∃ t e : Bool,
      (∀ a ∈ aPos cs, (if s then Sphi χ else id) ((Rphi χ)^[k] a) =
        (if t then (if χ.colour v then fun x => Sphi χ (Rphi χ x) else Sphi χ) else id)
          ((if e then fun x => -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) x)
            else id) a)) ∧
      (if e then F16.opp cs Set.univ u = v else u = v) := by
  cases s
  · have h : (Rphi χ)^[k] (-simpleRoot u) = -simpleRoot v := hg
    rcases rot_stab cs hirr χ k u v h with ⟨hR, huv⟩ | ⟨hR, huv⟩ | ⟨hv, hR, huv⟩ | ⟨hv, hR, huv⟩
    · exact ⟨false, false, fun a ha => hR a ha, huv⟩
    · exact ⟨false, true, fun a ha => hR a ha, huv⟩
    · refine ⟨true, true, fun a ha => ?_, huv⟩
      rw [if_pos hv]
      exact hR a ha
    · refine ⟨true, true, fun a ha => ?_, huv⟩
      rw [if_neg (show ¬ (χ.colour v = true) by rw [hv]; simp)]
      exact hR a ha
  · have hg' : Sphi χ ((Rphi χ)^[k] (-simpleRoot u)) = -simpleRoot v := hg
    have hmem : (Rphi χ)^[k] (-simpleRoot u) ∈ aPos cs := iter_mem cs χ k (negmem cs u)
    have hy : (Rphi χ)^[k] (-simpleRoot u) = Sphi χ (-simpleRoot v) := by
      rw [← hg', F47.Shared.sphi_sphi cs χ hmem]
    cases hcv : χ.colour v
    · have h : (Rphi χ)^[k] (-simpleRoot u) = -simpleRoot v := hy.trans (sphi_negWhite cs χ hcv)
      rcases rot_stab cs hirr χ k u v h with ⟨hR, huv⟩ | ⟨hR, huv⟩ | ⟨hv', -, -⟩ | ⟨-, hR, huv⟩
      · refine ⟨true, false, fun a ha => ?_, huv⟩
        show Sphi χ ((Rphi χ)^[k] a) = _
        rw [hR a ha]
        rfl
      · refine ⟨true, true, fun a ha => ?_, huv⟩
        show Sphi χ ((Rphi χ)^[k] a) = _
        rw [hR a ha]
        rfl
      · rw [hcv] at hv'
        exact absurd hv' Bool.false_ne_true
      · refine ⟨false, true, fun a ha => ?_, huv⟩
        show Sphi χ ((Rphi χ)^[k] a) = _
        rw [hR a ha, F47.Shared.sphi_sphi cs χ (iota_mem cs hirr χ ha)]
        rfl
    · have hpos : (Rphi χ)^[k] (-simpleRoot u) = simpleRoot v := hy.trans (sphi_negBlack cs χ hcv)
      have e1 : Rphi χ (-simpleRoot v) = simpleRoot v := F47.Shared.rphi_neg_simpleRoot_black χ hcv
      have h : (Rphi χ)^[χ.order + 1 + k] (-simpleRoot u) = -simpleRoot v := by
        rw [iter_add, hpos]
        conv_lhs => rw [← e1]
        rw [← iter_succ]
        exact rot_N cs hirr χ (negmem cs v)
      have hk : ∀ a ∈ aPos cs, (Rphi χ)^[k] a = Rphi χ ((Rphi χ)^[χ.order + 1 + k] a) := by
        intro a ha
        rw [← iter_succ', show χ.order + 1 + k + 1 = k + (χ.order + 2) by omega, iter_add,
          rot_N cs hirr χ ha]
      rcases rot_stab cs hirr χ _ u v h with ⟨hR, huv⟩ | ⟨hR, huv⟩ | ⟨-, hR, huv⟩ | ⟨hv', -, -⟩
      · refine ⟨true, false, fun a ha => ?_, huv⟩
        show Sphi χ ((Rphi χ)^[k] a) = _
        rw [hk a ha, hR a ha]
        rfl
      · refine ⟨true, true, fun a ha => ?_, huv⟩
        show Sphi χ ((Rphi χ)^[k] a) = _
        rw [hk a ha, hR a ha]
        rfl
      · refine ⟨false, true, fun a ha => ?_, huv⟩
        show Sphi χ ((Rphi χ)^[k] a) = _
        rw [hk a ha, hR a ha, srsr cs χ (iota_mem cs hirr χ ha)]
        rfl
      · rw [hcv] at hv'
        simp at hv'

/-! ### Coordinates and `Compat` -/

theorem prod_coord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) (y : B →₀ ℝ)
    (i : B) (hi : χ.colour i ≠ c) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod c) y) i = y i := by
  classical
  rw [F47.ResApi.prod_apply16 cs χ c y, Finsupp.sub_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_zero, sub_zero]
  intro l hl
  have hl' : χ.colour l = c := (Finset.mem_filter.mp hl).2
  have hli : l ≠ i := fun h => hi (h ▸ hl')
  rw [Finsupp.smul_apply]
  unfold F16.simpleRoot
  rw [Finsupp.single_apply, if_neg hli, smul_zero]

theorem prod_id [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)
    (hc : ∀ i, χ.colour i ≠ c) (y : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod c) y = y := by
  rw [F47.ResApi.prod_apply16 cs χ c y]
  have h : Finset.univ.filter (fun i => χ.colour i = c) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun i _ => hc i)
  rw [h, Finset.sum_empty, sub_zero]

theorem tau_coord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) (y : B →₀ ℝ)
    (i : B) (hi : χ.colour i ≠ c) : (F20.tauC (F20.Glue.ofF16 χ) c y) i = y i := by
  unfold F20.tauC
  split_ifs
  · rfl
  · exact prod_coord cs χ c y i hi

theorem tau_id [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)
    (hc : ∀ i, χ.colour i ≠ c) (y : B →₀ ℝ) : F20.tauC (F20.Glue.ofF16 χ) c y = y := by
  unfold F20.tauC
  split_ifs
  · rfl
  · exact prod_id cs χ c hc y

/-- `R S R = S` on `Φ_{≥-1}`. -/
theorem rsr [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {z : B →₀ ℝ}
    (hz : z ∈ aPos cs) : Rphi χ (Sphi χ (Rphi χ z)) = Sphi χ z := by
  have h := (Base.sphi_rphi cs χ).2.2.2 (Sphi χ z) (F47.Shared.sphi_mem_aPos cs χ hz)
  rw [F47.Shared.sphi_sphi cs χ hz] at h
  exact h

theorem rsr_iter [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    {z : B →₀ ℝ} (hz : z ∈ aPos cs) : (Rphi χ)^[m] (Sphi χ ((Rphi χ)^[m] z)) = Sphi χ z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iter_succ, iter_succ', rsr cs χ (iter_mem cs χ m hz), ih]

/-- `R^{h+1} S = S R` on `Φ_{≥-1}`. -/
theorem rN1_s [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {y : B →₀ ℝ} (hy : y ∈ aPos cs) :
    (Rphi χ)^[χ.order + 1] (Sphi χ y) = Sphi χ (Rphi χ y) := by
  rw [← rsr cs χ hy, ← iter_succ]
  exact rot_N cs hirr χ (F47.Shared.sphi_mem_aPos cs χ (F47.Shared.rphi_mem_aPos cs χ hy))

theorem compat_s [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : Compat χ a b) :
    Compat χ (Sphi χ a) (Sphi χ b) := by
  obtain ⟨n, i, hn, hbi⟩ := h
  have hback : ∀ x ∈ aPos cs, (Rphi χ)^[(χ.order + 1) * n] ((Rphi χ)^[n] x) = x := by
    intro x hx
    rw [← iter_add, show (χ.order + 1) * n + n = (χ.order + 2) * n by ring]
    exact iter_period cs hirr χ n hx
  have hS : ∀ x ∈ aPos cs, (Rphi χ)^[(χ.order + 1) * n] (Sphi χ x) = Sphi χ ((Rphi χ)^[n] x) := by
    intro x hx
    have := rsr_iter cs χ ((χ.order + 1) * n) (iter_mem cs χ n hx)
    rw [hback x hx] at this
    exact this
  cases hci : χ.colour i
  · refine ⟨(χ.order + 1) * n, i, ?_, ?_⟩
    · rw [hS a ha, hn, sphi_negWhite cs χ hci]
    · rw [hS b hb, s_eq_tau cs χ, tau_coord cs χ true _ i (by rw [hci]; simp)]
      exact hbi
  · refine ⟨χ.order + 1 + (χ.order + 1) * n, i, ?_, ?_⟩
    · have e2 : Sphi χ (simpleRoot i) = -simpleRoot i := by
        have := F47.Shared.sphi_sphi cs χ (negmem cs i)
        rwa [sphi_negBlack cs χ hci] at this
      rw [iter_add, hS a ha, hn, rN1_s cs hirr χ (negmem cs i), F47.Shared.rphi_neg_simpleRoot_black χ hci, e2]
    · rw [iter_add, hS b hb, rN1_s cs hirr χ (iter_mem cs χ n hb), sr_eq_tau cs χ (iter_mem cs χ n hb),
        tau_coord cs χ false _ i (by rw [hci]; simp)]
      exact hbi

theorem compat_s_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ (Sphi χ a) (Sphi χ b) ↔ Compat χ a b := by
  refine ⟨fun h => ?_, compat_s cs hirr χ ha hb⟩
  have := compat_s cs hirr χ (F47.Shared.sphi_mem_aPos cs χ ha) (F47.Shared.sphi_mem_aPos cs χ hb) h
  rwa [F47.Shared.sphi_sphi cs χ ha, F47.Shared.sphi_sphi cs χ hb] at this

theorem compat_r_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b := by
  constructor
  · rintro ⟨n, i, hn, hbi⟩
    refine ⟨n + 1, i, ?_, ?_⟩
    · rw [iter_succ]; exact hn
    · rw [iter_succ]; exact hbi
  · rintro ⟨n, i, hn, hbi⟩
    have hx : ∀ x ∈ aPos cs, (Rphi χ)^[n + (χ.order + 1)] (Rphi χ x) = (Rphi χ)^[n] x := by
      intro x hx
      rw [iter_add, ← iter_succ]
      exact congrArg _ (rot_N cs hirr χ hx)
    exact ⟨n + (χ.order + 1), i, by rw [hx a ha]; exact hn, by rw [hx b hb]; exact hbi⟩

theorem compat_rk_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (k : ℕ) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) ↔ Compat χ a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ', iter_succ', compat_r_iff cs hirr χ (iter_mem cs χ k ha) (iter_mem cs χ k hb), ih]

theorem dih_compat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (k : ℕ) (s : Bool) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    Compat χ ((if s then Sphi χ else id) ((Rphi χ)^[k] a)) ((if s then Sphi χ else id) ((Rphi χ)^[k] b)) ↔
      Compat χ a b := by
  cases s
  · exact compat_rk_iff cs hirr χ k ha hb
  · exact (compat_s_iff cs hirr χ (iter_mem cs χ k ha) (iter_mem cs χ k hb)).trans
      (compat_rk_iff cs hirr χ k ha hb)

theorem dih_inj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (s : Bool)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (h : (if s then Sphi χ else id) ((Rphi χ)^[k] a) = (if s then Sphi χ else id) ((Rphi χ)^[k] b)) :
    a = b := by
  have hR : ∀ n : ℕ, ∀ x ∈ aPos cs, ∀ y ∈ aPos cs, (Rphi χ)^[n] x = (Rphi χ)^[n] y → x = y := by
    intro n
    induction n with
    | zero => intro x _ y _ hxy; exact hxy
    | succ n ih =>
      intro x hx y hy hxy
      rw [iter_succ', iter_succ'] at hxy
      exact ih x hx y hy ((F47.Shared.rphi_bijOn cs χ).injOn (iter_mem cs χ n hx) (iter_mem cs χ n hy) hxy)
  cases s
  · exact hR k a ha b hb h
  · have h' : Sphi χ ((Rphi χ)^[k] a) = Sphi χ ((Rphi χ)^[k] b) := h
    have h'' := congrArg (Sphi χ) h'
    rw [F47.Shared.sphi_sphi cs χ (iter_mem cs χ k ha), F47.Shared.sphi_sphi cs χ (iter_mem cs χ k hb)] at h''
    exact hR k a ha b hb h''

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- "a
colour-preserving delta in Dih acts trivially on levels, so it lies in the kernel {1, iota}; a colour-reversing delta in
Dih acts as u -> 3 - u ...": for every finite irreducible `W`, a diagram automorphism `δ` (on root labels) that agrees on
`Φ_{≥-1}` with an element `R^k` or `S R^k` of `Dih` is the identity or `ι = -w₀` there.  No named hypothesis. -/
theorem dih_inter_diag [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (δ : Equiv.Perm B) (hδM : ∀ i i', M (δ i) (δ i') = M i i') (k : ℕ) (s : Bool)
    (hg : ∀ a ∈ aPos cs, (if s then Sphi χ else id) ((Rphi χ)^[k] a) = Finsupp.mapDomain δ a) :
    (∀ a ∈ aPos cs, Finsupp.mapDomain δ a = a) ∨
      ∀ a ∈ aPos cs, Finsupp.mapDomain δ a =
        -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a) := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨j⟩⟩
  · left
    intro a _
    exact Subsingleton.elim _ _
  have hgj : (if s then Sphi χ else id) ((Rphi χ)^[k] (-simpleRoot j)) = -simpleRoot (δ j) := by
    rw [hg _ (negmem cs j), F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot]
  obtain ⟨t, e, hT, -⟩ := stab_core cs hirr χ k s j (δ j) hgj
  have hmd : ∀ a ∈ aPos cs, Finsupp.mapDomain δ a =
      (if t then (if χ.colour (δ j) then fun x => Sphi χ (Rphi χ x) else Sphi χ) else id)
        ((if e then fun x => -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) x)
          else id) a) := fun a ha => (hg a ha).symm.trans (hT a ha)
  cases t
  · cases e
    · left
      intro a ha
      exact hmd a ha
    · right
      intro a ha
      exact hmd a ha
  · by_cases hall : ∃ i, χ.colour i ≠ χ.colour (δ j)
    · exfalso
      obtain ⟨i, hi⟩ := hall
      have hτ : (if χ.colour (δ j) then fun x => Sphi χ (Rphi χ x) else Sphi χ) (-simpleRoot i) =
          simpleRoot i := by
        cases hc : χ.colour (δ j)
        · have hci : χ.colour i = true := by
            revert hi
            rw [hc]
            cases χ.colour i <;> simp
          exact sphi_negBlack cs χ hci
        · have hci : χ.colour i = false := by
            revert hi
            rw [hc]
            cases χ.colour i <;> simp
          show Sphi χ (Rphi χ (-simpleRoot i)) = simpleRoot i
          rw [sr_eq_tau cs χ (negmem cs i)]
          exact F20.TauApi.TauInt.tauC_neg_simpleRoot_self (F20.Glue.ofF16 χ) (e := false) hci
      cases e
      · have h1 := hmd _ (negmem cs i)
        rw [F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot] at h1
        exact F47.Shared.simpleRoot_ne_neg_simpleRoot i (δ i) (hτ.symm.trans h1.symm)
      · have h1 := hmd _ (negmem cs (F16.opp cs Set.univ i))
        rw [F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot] at h1
        have h3 : (if χ.colour (δ j) then fun x => Sphi χ (Rphi χ x) else Sphi χ)
            (-(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ)
              (-simpleRoot (F16.opp cs Set.univ i)))) = simpleRoot i := by
          rw [iota_neg cs, (Iota.opp_spec cs).1 i]
          exact hτ
        exact F47.Shared.simpleRoot_ne_neg_simpleRoot i _ (h3.symm.trans h1.symm)
    · push_neg at hall
      have hτid : ∀ x ∈ aPos cs,
          (if χ.colour (δ j) then fun x => Sphi χ (Rphi χ x) else Sphi χ) x = x := by
        intro x hx
        cases hc : χ.colour (δ j)
        · show Sphi χ x = x
          rw [s_eq_tau cs χ]
          exact tau_id cs χ true (fun i => by rw [hall i, hc]; simp) x
        · show Sphi χ (Rphi χ x) = x
          rw [sr_eq_tau cs χ hx]
          exact tau_id cs χ false (fun i => by rw [hall i, hc]; simp) x
      cases e
      · left
        intro a ha
        rw [hmd a ha]
        exact hτid a ha
      · right
        intro a ha
        rw [hmd a ha]
        exact hτid _ (iota_mem cs hirr χ ha)

open Classical in
/-- every `S^s R^k` maps faces of `Γ` to faces and non-faces to
non-faces. -/
theorem gamma_dih [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hC1 : CompatC1 χ) (k : ℕ) (s : Bool) (f : Finset (B →₀ ℝ)) (hf : f ⊆ aPos cs) :
    f ∈ gammaC χ ↔ f.image (fun a => (if s then Sphi χ else id) ((Rphi χ)^[k] a)) ∈ gammaC χ := by
  unfold F16.gammaC
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
  constructor
  · rintro ⟨-, hP⟩
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact Base.dih_mem_aPos cs χ k s a (hf ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact (dih_compat cs hirr χ k s (hf ha) (hf hb)).mpr (hP a ha b hb (fun h => hxy (by rw [h])))
  · rintro ⟨-, hP⟩
    refine ⟨hf, fun a ha b hb hab => ?_⟩
    refine (dih_compat cs hirr χ k s (hf ha) (hf hb)).mp
      (hP _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) ?_)
    intro h
    exact hab (dih_inj cs χ k s (hf ha) (hf hb) h)

end Exports

end DihApi

end F51
