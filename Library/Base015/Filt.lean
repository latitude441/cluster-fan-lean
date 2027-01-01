/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base015.Basic
public import Library.Base015.Glue
public import Library.Base015.Cite
public import Library.Base015.Func
public import Library.Base015.Pair

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15.Filt

open F1 F15

attribute [local instance high] Finset.decidableDforallFinset

section FiltInternal

variable {V : Type} [LinearOrder V]

omit [LinearOrder V] in
/-- along a filtration with `Kf p ⊆ Kf (p + 1)` for `p < N`, `Kf p ⊆ Kf q` whenever `p ≤ q ≤ N`. -/
theorem mono_le (Kf : ℕ → Finset (Finset V)) (N : ℕ) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (p q : ℕ) (hpq : p ≤ q) (hqN : q ≤ N) : Kf p ⊆ Kf q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    have h1 : Kf p ⊆ Kf (p + d) := ih (by omega) (by omega)
    have h2 : Kf (p + d) ⊆ Kf (p + d + 1) := hmono (p + d) (by omega)
    exact h1.trans h2

/-- all submodules of a zero `ℤ`-module coincide. -/
theorem submodule_eq_of_subsingleton {M : Type*} [AddCommGroup M] [Module ℤ M] (hM : Subsingleton M)
    (P Q : Submodule ℤ M) : P = Q := by
  have : Subsingleton (Submodule ℤ M) := (Submodule.subsingleton_iff ℤ).2 hM
  exact Subsingleton.elim P Q

/-- `⊥ = ⊤` among the submodules forces the `ℤ`-module to be zero. -/
theorem subsingleton_of_bot_eq_top_submodule {M : Type*} [AddCommGroup M] [Module ℤ M]
    (h : (⊥ : Submodule ℤ M) = ⊤) : Subsingleton M :=
  (Submodule.subsingleton_iff ℤ).1 (subsingleton_of_bot_eq_top h)

end FiltInternal

section FILT

variable {V : Type} [LinearOrder V]

/--
`p ≤ q ≤ N ⇒ F_p H~_i(K) ≤ F_q H~_i(K)`. -/
theorem filtF_mono (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) (p q : ℕ) (hpq : p ≤ q) (hqN : q ≤ N) :
    filtF K Kf i p ≤ filtF K Kf i q := by
  subst htop
  have hp : p ≤ N := hpq.trans hqN
  have hcomp := Func.inclHom_comp (Kf p) (Kf q) (Kf N) (hKf p hp) (hKf q hqN)
    (mono_le Kf N hmono p q hpq hqN) (mono_le Kf N hmono q N hqN le_rfl) i
  show LinearMap.range (inclHom (Kf p) (Kf N) i) ≤ LinearMap.range (inclHom (Kf q) (Kf N) i)
  rw [← hcomp]
  exact LinearMap.range_comp_le_range _ _

/-- `F_N H~_i(K) = H~_i(K)`. -/
theorem filtF_top (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) : filtF K Kf i N = ⊤ := by
  subst htop
  show LinearMap.range (inclHom (Kf N) (Kf N) i) = ⊤
  rw [Cite.inclHom_self (Kf N) (hKf N le_rfl) i]
  exact LinearMap.range_id

/--
`H~_i(K; ℤ) = 0` iff `F_0 = 0` and `F_p = F_{p-1}` for `1 ≤ p ≤ N` (every `E^∞` term of total degree `i`
vanishes, read as `E^∞_{p,i-p} = F_p / F_{p-1}`). -/
theorem filt_vanish_iff (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) :
    Subsingleton (homology K i) ↔
      filtF K Kf i 0 = ⊥ ∧ ∀ p : ℕ, 1 ≤ p → p ≤ N → filtF K Kf i p = filtF K Kf i (p - 1) := by
  constructor
  · intro hs
    exact ⟨submodule_eq_of_subsingleton hs _ _, fun p _ _ => submodule_eq_of_subsingleton hs _ _⟩
  · rintro ⟨h0, hstep⟩
    have hall : ∀ p : ℕ, p ≤ N → filtF K Kf i p = ⊥ := by
      intro p
      induction p with
      | zero => intro _; exact h0
      | succ q ih =>
        intro hq
        rw [hstep (q + 1) (by omega) hq]
        exact ih (by omega)
    have htopN := filtF_top K Kf N hKf hmono htop i
    rw [hall N le_rfl] at htopN
    exact subsingleton_of_bot_eq_top_submodule htopN

/-- `δ_{i+1}` onto `⟺ E^∞_{0,i} = 0`.** In the setting of (a): -/
theorem filt_ontoAt_iff (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) : OntoAt K (Kf 0) i ↔ filtF K Kf i 0 = ⊥ := by
  subst htop
  rw [Pair.ontoAt_iff_inclHom_eq_zero (Kf 0) (Kf N) (hKf 0 (Nat.zero_le N)) (hKf N le_rfl)
    (mono_le Kf N hmono 0 N (Nat.zero_le N) le_rfl) i]
  exact LinearMap.range_eq_bot.symm

/-- `δ_i` injective `⟺ E^∞_{p,i-p} = 0` for every
`p > 0`.** In the setting of (a): -/
theorem filt_injAt_iff (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) :
    InjAt K (Kf 0) i ↔ ∀ p : ℕ, p ≤ N → filtF K Kf i p = filtF K Kf i 0 := by
  have hF0 : ∀ p : ℕ, p ≤ N → filtF K Kf i 0 ≤ filtF K Kf i p := fun p hp =>
    filtF_mono K Kf N hKf hmono htop i 0 p (Nat.zero_le p) hp
  have hFN := filtF_top K Kf N hKf hmono htop i
  subst htop
  rw [Pair.injAt_iff_surjective_inclHom (Kf 0) (Kf N) (hKf 0 (Nat.zero_le N)) (hKf N le_rfl)
    (mono_le Kf N hmono 0 N (Nat.zero_le N) le_rfl) i, ← LinearMap.range_eq_top]
  change filtF (Kf N) Kf i 0 = ⊤ ↔ _
  constructor
  · intro h p hp
    exact le_antisymm (le_top.trans_eq h.symm) (hF0 p hp)
  · intro h
    rw [← h N le_rfl]
    exact hFN

/-- if `H_i(K_p, K_{p-1}; ℤ) = 0`, then
`F_p H~_i(K) = F_{p-1} H~_i(K)`. -/
theorem filtF_eq_of_rel (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (i : ℤ) (p : ℕ) (hp1 : 1 ≤ p) (hpN : p ≤ N)
    (h : Subsingleton (relHomology (Kf p) (Kf (p - 1)) i)) :
    filtF K Kf i p = filtF K Kf i (p - 1) := by
  subst htop
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 1 := ⟨p - 1, by omega⟩
  have hqN : q ≤ N := by omega
  have hq : Kf q ⊆ Kf (q + 1) := hmono q (by omega)
  have h' : Subsingleton (relHomology (Kf (q + 1)) (Kf q) i) := h
  have hsurj := ((Pair.relHomology_subsingleton_iff (Kf q) (Kf (q + 1)) (hKf q hqN) (hKf (q + 1) hpN)
    hq i).1 h').1
  have hcomp := Func.inclHom_comp (Kf q) (Kf (q + 1)) (Kf N) (hKf q hqN) (hKf (q + 1) hpN) hq
    (mono_le Kf N hmono (q + 1) N hpN le_rfl) i
  show LinearMap.range (inclHom (Kf (q + 1)) (Kf N) i) = LinearMap.range (inclHom (Kf q) (Kf N) i)
  rw [← hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj)]

/-- if `H_n(K_p, K_{p-1}; ℤ) = 0` for every `1 ≤ p ≤ N` and every `n < c`, then
`H_n(K, K_0; ℤ) = 0` for every `n < c`. -/
theorem relchain (K : Finset (Finset V)) (Kf : ℕ → Finset (Finset V)) (N : ℕ)
    (hKf : ∀ p : ℕ, p ≤ N → IsComplex (Kf p)) (hmono : ∀ p : ℕ, p < N → Kf p ⊆ Kf (p + 1))
    (htop : Kf N = K) (c : ℤ)
    (h : ∀ p : ℕ, 1 ≤ p → p ≤ N → ∀ n : ℤ, n < c → Subsingleton (relHomology (Kf p) (Kf (p - 1)) n)) :
    ∀ n : ℤ, n < c → Subsingleton (relHomology K (Kf 0) n) := by
  subst htop
  have key : ∀ p : ℕ, p ≤ N → ∀ n : ℤ, n < c → Subsingleton (relHomology (Kf p) (Kf 0) n) := by
    intro p
    induction p with
    | zero =>
      intro _ n _
      show Subsingleton (homology (Kf 0 \ Kf 0) n)
      rw [Finset.sdiff_self]
      exact Cite.homology_empty_subsingleton n
    | succ q ih =>
      intro hq n hn
      have hq' : q ≤ N := by omega
      have hA := hKf 0 (Nat.zero_le N)
      have hB := hKf q hq'
      have hC := hKf (q + 1) hq
      have h0q : Kf 0 ⊆ Kf q := mono_le Kf N hmono 0 q (Nat.zero_le q) hq'
      have hqq : Kf q ⊆ Kf (q + 1) := hmono q (by omega)
      have hrel : Subsingleton (relHomology (Kf (q + 1)) (Kf q) n) := h (q + 1) (by omega) hq n hn
      obtain ⟨s1, i1⟩ := (Pair.relHomology_subsingleton_iff (Kf 0) (Kf q) hA hB h0q n).1 (ih hq' n hn)
      obtain ⟨s2, i2⟩ := (Pair.relHomology_subsingleton_iff (Kf q) (Kf (q + 1)) hB hC hqq n).1 hrel
      refine (Pair.relHomology_subsingleton_iff (Kf 0) (Kf (q + 1)) hA hC (h0q.trans hqq) n).2 ⟨?_, ?_⟩
      · rw [← Func.inclHom_comp (Kf 0) (Kf q) (Kf (q + 1)) hA hB h0q hqq n, LinearMap.coe_comp]
        exact s2.comp s1
      · rw [← Func.inclHom_comp (Kf 0) (Kf q) (Kf (q + 1)) hA hB h0q hqq (n - 1), LinearMap.coe_comp]
        exact i2.comp i1
  exact key N le_rfl

/-- `H~_i(K; ℤ) = 0` iff `F_0 = 0` and
`F_p = F_{p-1}` for `1 ≤ p ≤ |C|`. -/
theorem filt_vanish_iff_stage [Fintype V] (K : Finset (Finset V)) (C : Finset V) (hK : IsComplex K)
    (i : ℤ) :
    Subsingleton (homology K i) ↔
      filtF K (stage K C) i 0 = ⊥ ∧
        ∀ p : ℕ, 1 ≤ p → p ≤ C.card → filtF K (stage K C) i p = filtF K (stage K C) i (p - 1) := by
  exact filt_vanish_iff K (stage K C) C.card (fun p _ => Cite.stage_isComplex K C p hK)
    (fun p _ => Cite.stage_subset_succ K C p) (Cite.stage_of_card_le K C C.card le_rfl) i

theorem filt_ontoAt_iff_stage [Fintype V] (K : Finset (Finset V)) (C : Finset V) (hK : IsComplex K)
    (i : ℤ) : OntoAt K (induced K Cᶜ) i ↔ filtF K (stage K C) i 0 = ⊥ := by
  rw [← Cite.stage_zero K C]
  exact filt_ontoAt_iff K (stage K C) C.card (fun p _ => Cite.stage_isComplex K C p hK)
    (fun p _ => Cite.stage_subset_succ K C p) (Cite.stage_of_card_le K C C.card le_rfl) i

theorem filt_injAt_iff_stage [Fintype V] (K : Finset (Finset V)) (C : Finset V) (hK : IsComplex K)
    (i : ℤ) :
    InjAt K (induced K Cᶜ) i ↔ ∀ p : ℕ, p ≤ C.card → filtF K (stage K C) i p = filtF K (stage K C) i 0 := by
  rw [← Cite.stage_zero K C]
  exact filt_injAt_iff K (stage K C) C.card (fun p _ => Cite.stage_isComplex K C p hK)
    (fun p _ => Cite.stage_subset_succ K C p) (Cite.stage_of_card_le K C C.card le_rfl) i

end FILT

end F15.Filt
