/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1mc
public import Library.Steps.P1sec34
public import Library.Steps.P1c75ars
public import Library.Base002.JoinChain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P1JB

open F1 F16 FUSS P1OF

/-- **Lemma 2.1 of the earlier paper on shellings, whole**, every finite `W`, `m = 1`.  The labels are the almost positive roots `aPos cs`; `λ` is `TWU.lamV χ`; the
rotation `R` is `RP χ`; -/
def LEM21P : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    -- (i)
    (∀ v : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ v) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true) (TWU.lamV χ v) = v ∧
      TWU.lamV χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod true) (TWU.lamV χ v) ∧
      TWU.lamV χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ v)) ∧
    -- (ii)
    (∀ a ∈ aPos cs, ∃ (n : ℕ) (i : B), (RP χ)^[n] a = -simpleRoot i) ∧
    -- (iii)
    (∀ a ∈ aPos cs, RP χ a = F49.tauC χ false (F49.tauC χ true a)) ∧
    ∀ e : Bool, (∀ a ∈ aPos cs, F49.tauC χ e a ∈ aPos cs ∧ F49.tauC χ e (F49.tauC χ e a) = a) ∧
      ∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
        (CompatP χ 1 (F49.tauC χ e a, 1) (F49.tauC χ e b, 1) ↔ CompatP χ 1 (a, 1) (b, 1))

/-- `R` gives the restriction faces of the listing `F`, `s < N`: a face of `F s` is in no earlier facet if and only if it contains `R s`. -/
def IsRestr {V : Type} (N : ℕ) (F R : ℕ → Finset V) : Prop :=
  ∀ s < N, R s ⊆ F s ∧ ∀ S, S ⊆ F s → ((∀ t < s, ¬ S ⊆ F t) ↔ R s ⊆ S)

/--  The pairs
`(s, t)`, `s < N`, `t < N'`, in lexicographic order are the numbers `k = s N' + t < N N'`, with `s = k / N'` and `t = k % N'`. -/
def LEM54 : Prop :=
  ∀ (V V' : Type) [LinearOrder V] [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) (N N' : ℕ)
    (F R : ℕ → Finset V) (F' R' : ℕ → Finset V'), IsComplex K → IsComplex L →
    SHL.IsShelling K N F → IsRestr N F R → SHL.IsShelling L N' F' → IsRestr N' F' R' →
      SHL.IsShelling (F2.join K L) (N * N') (fun k => F2.joinFace (F (k / N')) (F' (k % N'))) ∧
      IsRestr (N * N') (fun k => F2.joinFace (F (k / N')) (F' (k % N'))) (fun k => F2.joinFace (R (k / N')) (R' (k % N')))

/-- The lexicographic order of tuples. -/
def LexT {r : ℕ} (x y : Fin r → ℕ) : Prop := ∃ i, (∀ j < i, x j = y j) ∧ x i < y i

/-- **Corollary 5.5 of the earlier paper on shellings (the join order), whole.**  `W` is the product of the irreducible `W_i`, `i : Fin r`; the complex
`CPF^(m)(W)` is the join of the `CPF^(m)(W_i)` (Section 5.2: its faces are the unions of one face of each factor, here the disjoint unions
`Finset.univ.sigma S`); the facets of the factor `i` are listed as in Theorem 5.1 (A) (`IsPaperList`), and the facet of the tuple `x` is
`⋃ [C_{i, x i}, z_{i, x i}]`.  In the lexicographic order of the tuples: every face lies in a facet; the faces of a facet in no earlier facet are those that
contain the union of the `[T(C_i, z_i), z_i]`; and the shelling condition holds, so the list is a shelling with these restriction faces. -/
def COR55 : Prop :=
  ∀ (r : ℕ) (B W : Fin r → Type) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] (M : ∀ i, CoxeterMatrix (B i)) [∀ i, Group (W i)]
    [∀ i, Finite (W i)] (cs : ∀ i, CoxeterSystem (M i) (W i)), (∀ i, IsIrreducible (M i)) → ∀ (χ : ∀ i, Bicolouring (cs i)) (m : ℕ),
    1 ≤ m → ∀ ρ : ∀ i, ((B i →₀ ℝ) × ℕ) → ℕ, (∀ i, IsLabOrd (cs i) (χ i) m (ρ i)) →
    ∀ (N : Fin r → ℕ) (Cs : ∀ i, ℕ → Finset ((B i →₀ ℝ) × ℕ)) (zs : ∀ i, ℕ → W i),
      (∀ i, IsPaperList (cs i) (χ i) m (ρ i) (N i) (Cs i) (zs i)) →
      let Fc : (Fin r → ℕ) → Finset (Σ i, FussVtx (B i)) := fun x => Finset.univ.sigma fun i => pf (χ i) (Cs i (x i)) (zs i (x i))
      let Rs : (Fin r → ℕ) → Finset (Σ i, FussVtx (B i)) := fun x =>
        Finset.univ.sigma fun i => pf (χ i) (Tset (cs i) (χ i) m (ρ i) (Cs i (x i)) (zs i (x i))) (zs i (x i))
      let Box : Set (Fin r → ℕ) := {x | ∀ i, x i < N i}
      -- the facets have `n` vertices, `n` the sum of the ranks, and cover the join
      (∀ x ∈ Box, (Fc x).card = ∑ i, Fintype.card (B i)) ∧
      (∀ S : Finset (Σ i, FussVtx (B i)), (∃ T : ∀ i, Finset (FussVtx (B i)), (∀ i, T i ∈ cpfL (cs i) (χ i) m) ∧ S = Finset.univ.sigma T) ↔
        ∃ x ∈ Box, S ⊆ Fc x) ∧
      -- the restriction faces
      (∀ x ∈ Box, Rs x ⊆ Fc x ∧ ∀ S, S ⊆ Fc x → ((∀ y ∈ Box, LexT y x → ¬ S ⊆ Fc y) ↔ Rs x ⊆ S)) ∧
      -- the shelling condition
      ∀ x ∈ Box, ∀ y ∈ Box, LexT y x → Fc y ≠ Fc x ∧
        ∃ z ∈ Box, LexT z x ∧ (∀ v, v ∈ Fc y → v ∈ Fc x → v ∈ Fc z) ∧ ∃ v ∈ Fc x, ∀ u, (u ∈ Fc z ∧ u ∈ Fc x) ↔ (u ∈ Fc x ∧ u ≠ v)

/-- **Lemma 7.4 of the earlier paper on shellings (Baclawski), whole**: if a complex is doubly Cohen-Macaulay over `ℤ`, so is the link of every face. -/
def LEM74 : Prop :=
  ∀ (V : Type) [LinearOrder V] [Fintype V] (K : Finset (Finset V)), P1C75A.IsDCM K → ∀ s ∈ K, P1C75A.IsDCM (link K s)

/-- Lemma 2.1, Lemma 5.4, Corollary 5.5 and Lemma 7.4 of the earlier paper on shellings. -/
def UNIT_P1JB : Prop := LEM21P ∧ LEM54 ∧ COR55 ∧ LEM74

end P1JB

namespace HXP1JBAux

open F1 F16 FUSS P1OF P1JB
open HXP1SEC2Aux (memf)
open private lam_reflect reaches_negative from Library.Steps.P1l42

section Joins

theorem restr_of_listing {V : Type} [LinearOrder V] {N : ℕ} {F R : ℕ → Finset V} (h : IsRestr N F R) {K : Finset (Finset V)}
    (hK : IsComplex K) (hmem : ∀ i < N, F i ∈ K) : ∀ i < N, ∀ S, S ⊆ F i → ((S ∈ K ∧ ∀ j < i, ¬ S ⊆ F j) ↔ R i ⊆ S) :=
  fun i hi S hS => ⟨fun h' => ((h i hi).2 S hS).1 h'.2, fun h' => ⟨hK.2 _ (hmem i hi) S hS, ((h i hi).2 S hS).2 h'⟩⟩

theorem subset_joinFace {V V' : Type} [LinearOrder V] [LinearOrder V'] {A A₁ : Finset V} {A' A₁' : Finset V'} :
    F2.joinFace A A' ⊆ F2.joinFace A₁ A₁' ↔ A ⊆ A₁ ∧ A' ⊆ A₁' := by
  constructor
  · intro h
    constructor
    · intro v hv
      exact (F2.JoinChain.inl_mem_joinFace A₁ A₁' v).mp (h ((F2.JoinChain.inl_mem_joinFace A A' v).mpr hv))
    · intro v hv
      exact (F2.JoinChain.inr_mem_joinFace A₁ A₁' v).mp (h ((F2.JoinChain.inr_mem_joinFace A A' v).mpr hv))
  · rintro ⟨h1, h2⟩ x hx
    rw [← F2.JoinChain.joinFace_joinL_joinR (F2.joinFace A A')] at hx
    revert hx
    refine F2.JoinChain.lex_cases (fun x => x ∈ F2.joinFace (F2.joinL (F2.joinFace A A')) (F2.joinR (F2.joinFace A A')) →
      x ∈ F2.joinFace A₁ A₁') (fun v hv => ?_) (fun v hv => ?_) x
    · rw [F2.JoinChain.inl_mem_joinFace, F2.JoinChain.joinL_joinFace] at hv
      exact (F2.JoinChain.inl_mem_joinFace A₁ A₁' v).mpr (h1 hv)
    · rw [F2.JoinChain.inr_mem_joinFace, F2.JoinChain.joinR_joinFace] at hv
      exact (F2.JoinChain.inr_mem_joinFace A₁ A₁' v).mpr (h2 hv)

theorem lem54 : LEM54 := by
  intro V V' _ _ K L N N' F R F' R' hK hL hF hR hF' hR'
  have hN' : 0 < N' := hF'.1
  have hq : ∀ k < N * N', k / N' < N ∧ k % N' < N' := fun k hk =>
    ⟨(Nat.div_lt_iff_lt_mul hN').mpr hk, Nat.mod_lt _ hN'⟩
  -- the restriction faces
  have hres : IsRestr (N * N') (fun k => F2.joinFace (F (k / N')) (F' (k % N'))) (fun k => F2.joinFace (R (k / N')) (R' (k % N'))) := by
    intro k hk
    obtain ⟨h1, h2⟩ := hq k hk
    refine ⟨subset_joinFace.mpr ⟨(hR _ h1).1, (hR' _ h2).1⟩, fun S hS => ?_⟩
    obtain ⟨A, A', rfl⟩ : ∃ A A', S = F2.joinFace A A' := ⟨_, _, (F2.JoinChain.joinFace_joinL_joinR S).symm⟩
    obtain ⟨hA, hA'⟩ := subset_joinFace.mp hS
    simp only [subset_joinFace]
    rw [← (hR _ h1).2 A hA, ← (hR' _ h2).2 A' hA']
    constructor
    · intro h
      constructor
      · intro s hs hAs
        have hlt : s * N' + k % N' < k := by
          have e := Nat.div_add_mod k N'
          have : (s + 1) * N' ≤ (k / N') * N' := Nat.mul_le_mul_right _ hs
          rw [Nat.add_mul, one_mul, mul_comm (k / N')] at this
          omega
        have hd : (s * N' + k % N') / N' = s := by
          rw [mul_comm, Nat.mul_add_div hN', Nat.div_eq_of_lt h2, add_zero]
        have hm : (s * N' + k % N') % N' = k % N' := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_mod]
        exact h _ hlt (by rw [hd, hm]; exact ⟨hAs, hA'⟩)
      · intro t ht hAt
        have hlt : (k / N') * N' + t < k := by
          have e := Nat.div_add_mod k N'
          rw [mul_comm] at e
          omega
        have ht' : t < N' := ht.trans h2
        have hd : ((k / N') * N' + t) / N' = k / N' := by
          rw [mul_comm, Nat.mul_add_div hN', Nat.div_eq_of_lt ht', add_zero]
        have hm : ((k / N') * N' + t) % N' = t := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht']
        exact h _ hlt (by rw [hd, hm]; exact ⟨hA, hAt⟩)
    · rintro ⟨g1, g2⟩ j hj ⟨a1, a2⟩
      have hle : j / N' ≤ k / N' := Nat.div_le_div_right hj.le
      rcases hle.lt_or_eq with h | h
      · exact g1 _ h a1
      · refine g2 _ ?_ a2
        have e1 := Nat.div_add_mod k N'
        have e2 := Nat.div_add_mod j N'
        rw [h] at e2
        omega
  refine ⟨?_, hres⟩
  have hmemK : ∀ i < N, F i ∈ K := fun i hi => (hF.2.1 _).2 ⟨i, hi, Finset.Subset.rfl⟩
  have hmemL : ∀ i < N', F' i ∈ L := fun i hi => (hF'.2.1 _).2 ⟨i, hi, Finset.Subset.rfl⟩
  have hJ : IsComplex (F2.join K L) := F2.JoinChain.isComplex_join K L hK hL
  have hmem : ∀ k < N * N', F2.joinFace (F (k / N')) (F' (k % N')) ∈ F2.join K L := fun k hk =>
    (F2.JoinChain.joinFace_mem_join K L _ _).mpr ⟨hmemK _ (hq k hk).1, hmemL _ (hq k hk).2⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, dim K + 1 = n := ⟨(F 0).card, (hF.2.2.1 0 hF.1).symm⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, dim L + 1 = n' := ⟨(F' 0).card, (hF'.2.2.1 0 hF'.1).symm⟩
  refine (HXP1SEC34Aux.listing (n := n + n') hJ (fun k hk => ?_) (fun k hk => (hres k hk).1)
    (restr_of_listing hres hJ hmem) fun S hS => ?_).1
  · have h1 := hF.2.2.1 _ (hq k hk).1
    have h2 := hF'.2.2.1 _ (hq k hk).2
    rw [F2.JoinChain.card_joinFace]
    omega
  · obtain ⟨A, A', rfl⟩ : ∃ A A', S = F2.joinFace A A' := ⟨_, _, (F2.JoinChain.joinFace_joinL_joinR S).symm⟩
    obtain ⟨hA, hA'⟩ := (F2.JoinChain.joinFace_mem_join K L _ _).mp hS
    obtain ⟨s, hs, hAs⟩ := (hF.2.1 A).1 hA
    obtain ⟨t, ht, hAt⟩ := (hF'.2.1 A').1 hA'
    refine ⟨s * N' + t, ?_, ?_⟩
    · calc s * N' + t < s * N' + N' := by omega
        _ = (s + 1) * N' := by ring
        _ ≤ N * N' := Nat.mul_le_mul_right _ hs
    · have hd : (s * N' + t) / N' = s := by rw [mul_comm, Nat.mul_add_div hN', Nat.div_eq_of_lt ht, add_zero]
      have hm : (s * N' + t) % N' = t := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      rw [hd, hm]
      exact subset_joinFace.mpr ⟨hAs, hAt⟩

theorem cor55 : COR55 := by
  classical
  intro r B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs zs hL Fc Rs Box
  have h51 := fun i => P1MIN6.thm51a_proved (B i) (W i) (M i) (cs i) (hirr i) (χ i) m hm (ρ i) (hρ i) (N i) (Cs i) (zs i) (hL i)
  have hK := fun i => HXP1T51ASAux.cpfL_complex (cs i) (χ i) m
  have hmemF : ∀ x ∈ Box, ∀ i, pf (χ i) (Cs i (x i)) (zs i (x i)) ∈ cpfL (cs i) (χ i) m := fun x hx i =>
    ((((h51 i).1 (x i) (hx i)).2.2 _ Finset.Subset.rfl).2 ((h51 i).1 (x i) (hx i)).2.1).1
  have hv : ∀ (x : Fin r → ℕ) (v : Σ i, FussVtx (B i)), v ∈ Fc x ↔ v.2 ∈ pf (χ v.1) (Cs v.1 (x v.1)) (zs v.1 (x v.1)) := by
    rintro x ⟨i, v⟩
    simp only [Fc, Finset.mem_sigma, Finset.mem_univ, true_and]
  let cp : Finset (Σ i, FussVtx (B i)) → ∀ i, Finset (FussVtx (B i)) := fun S i => S.preimage (fun v => (⟨i, v⟩ : Σ i, FussVtx (B i))) (fun a _ b _ h => eq_of_heq (Sigma.mk.inj h).2)
  have hcp : ∀ S i v, v ∈ cp S i ↔ (⟨i, v⟩ : Σ i, FussVtx (B i)) ∈ S := fun S i v => Finset.mem_preimage
  have hsub : ∀ (S : Finset (Σ i, FussVtx (B i))) (T : ∀ i, Finset (FussVtx (B i))), S ⊆ Finset.univ.sigma T ↔ ∀ i, cp S i ⊆ T i := by
    intro S T
    constructor
    · intro h i v hv'
      exact (Finset.mem_sigma.mp (h ((hcp S i v).mp hv'))).2
    · rintro h ⟨i, v⟩ hv'
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, h i ((hcp S i v).mpr hv')⟩
  have hsup : ∀ (S : Finset (Σ i, FussVtx (B i))) (T : ∀ i, Finset (FussVtx (B i))), Finset.univ.sigma T ⊆ S ↔ ∀ i, T i ⊆ cp S i := by
    intro S T
    constructor
    · intro h i v hv'
      exact (hcp S i v).mpr (h (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hv'⟩))
    · rintro h ⟨i, v⟩ hv'
      exact (hcp S i v).mp (h i (Finset.mem_sigma.mp hv').2)
  have hcard : ∀ x ∈ Box, (Fc x).card = ∑ i, Fintype.card (B i) := by
    intro x hx
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun i _ => ((h51 i).1 (x i) (hx i)).1
  have hres : ∀ x ∈ Box, Rs x ⊆ Fc x ∧ ∀ S, S ⊆ Fc x → ((∀ y ∈ Box, LexT y x → ¬ S ⊆ Fc y) ↔ Rs x ⊆ S) := by
    intro x hx
    refine ⟨(hsub _ _).mpr fun i v hv' => ((h51 i).1 (x i) (hx i)).2.1 ?_, fun S hS => ?_⟩
    · exact (Finset.mem_sigma.mp ((hcp _ i v).mp hv')).2
    · have hSi := (hsub S _).mp hS
      have hK' : ∀ i, cp S i ∈ cpfL (cs i) (χ i) m := fun i => (hK i).2 _ (hmemF x hx i) _ (hSi i)
      have hi : ∀ i, (∀ j < x i, ¬ cp S i ⊆ pf (χ i) (Cs i j) (zs i j)) ↔
          pf (χ i) (Tset (cs i) (χ i) m (ρ i) (Cs i (x i)) (zs i (x i))) (zs i (x i)) ⊆ cp S i := fun i =>
        ⟨fun h => (((h51 i).1 (x i) (hx i)).2.2 _ (hSi i)).1 ⟨hK' i, h⟩, fun h => ((((h51 i).1 (x i) (hx i)).2.2 _ (hSi i)).2 h).2⟩
      rw [hsup]
      constructor
      · intro h i
        rw [← hi i]
        intro j hj hsj
        refine h (Function.update x i j) (fun k => ?_) ⟨i, fun k hk => ?_, ?_⟩ ((hsub S _).mpr fun k => ?_)
        · by_cases hki : k = i
          · subst hki
            rw [Function.update_self]
            exact hj.trans (hx k)
          · rw [Function.update_of_ne hki]
            exact hx k
        · rw [Function.update_of_ne hk.ne]
        · rw [Function.update_self]
          exact hj
        · by_cases hki : k = i
          · subst hki
            rw [Function.update_self]
            exact hsj
          · rw [Function.update_of_ne hki]
            exact hSi k
      · rintro h y hy ⟨i, _, hlt⟩ hSy
        exact (hi i).mpr (h i) (y i) hlt ((hsub S _).mp hSy i)
  refine ⟨hcard, fun S => ⟨?_, ?_⟩, hres, ?_⟩
  · rintro ⟨T, hT, rfl⟩
    choose x hx hTx using fun i => (h51 i).2 (T i) (hT i)
    exact ⟨x, hx, Finset.sigma_mono Finset.Subset.rfl fun i => hTx i⟩
  · rintro ⟨x, hx, hS⟩
    refine ⟨cp S, fun i => (hK i).2 _ (hmemF x hx i) _ ((hsub S _).mp hS i), ?_⟩
    ext ⟨i, v⟩
    rw [Finset.mem_sigma, hcp]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  · intro x hx y hy hyx
    obtain ⟨hRF, hR⟩ := hres x hx
    have hne : Fc y ≠ Fc x := fun h => ((hR _ Finset.Subset.rfl).2 hRF) y hy hyx h.symm.subset
    refine ⟨hne, ?_⟩
    have hold : ¬ Rs x ⊆ (Fc x).filter fun v => v ∈ Fc y := fun h =>
      ((hR _ (Finset.filter_subset _ _)).2 h) y hy hyx fun v hv' => (Finset.mem_filter.mp hv').2
    obtain ⟨v, hvR, hv'⟩ := Finset.not_subset.mp hold
    have hvF := hRF hvR
    have hvy : v ∉ Fc y := fun h => hv' (Finset.mem_filter.mpr ⟨hvF, h⟩)
    have hold2 : ¬ ∀ z ∈ Box, LexT z x → ¬ (Fc x).erase v ⊆ Fc z := fun h =>
      (Finset.notMem_erase v (Fc x)) (((hR _ (Finset.erase_subset _ _)).1 h) hvR)
    push Not at hold2
    obtain ⟨z, hz, hzx, hsubz⟩ := hold2
    refine ⟨z, hz, hzx, fun u hu hux => hsubz (Finset.mem_erase.mpr ⟨fun e => hvy (e ▸ hu), hux⟩), v, hvF, fun u => ?_⟩
    constructor
    · rintro ⟨hu1, hu2⟩
      refine ⟨hu2, ?_⟩
      rintro rfl
      have hall : Fc x ⊆ Fc z := by
        intro w hw
        by_cases hwu : w = u
        · exact hwu ▸ hu1
        · exact hsubz (Finset.mem_erase.mpr ⟨hwu, hw⟩)
      have heq := Finset.eq_of_subset_of_card_le hall (by rw [hcard z hz, hcard x hx])
      exact ((hR _ Finset.Subset.rfl).2 hRF) z hz hzx heq.subset
    · rintro ⟨hu1, hu2⟩
      exact ⟨hsubz (Finset.mem_erase.mpr ⟨hu2, hu1⟩), hu1⟩

end Joins

section Rot

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "σ" => CoxeterSystem.geometricRepresentation cs

theorem mem_aPos_iff {a : B →₀ ℝ} : a ∈ aPos cs ↔ (a, 1) ∈ labelsM cs 1 := by
  rw [F16.mem_aPos, HXP1T51BAux.Half.label_iff]
  constructor
  · rintro (h | h)
    · exact ⟨le_rfl, le_rfl, Or.inl h⟩
    · exact ⟨le_rfl, le_rfl, Or.inr ⟨h, rfl⟩⟩
  · rintro ⟨-, -, h | h⟩
    · exact Or.inl h
    · exact Or.inr h.1

theorem lam_swap (χ : Bicolouring cs) (v : B →₀ ℝ) : TWU.lamV (P1T51B.swapC χ) v = -TWU.lamV χ v := by
  unfold TWU.lamV
  rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold TWU.epsCol
  cases h : χ.colour i <;> simp [P1T51B.swapC, h]

theorem swap_swap (χ : Bicolouring cs) : P1T51B.swapC (P1T51B.swapC χ) = χ := by
  cases χ
  simp [P1T51B.swapC]

/-- At `m = 1` the half-step is `t_J`. -/
theorem H_one (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : P1T51B.H χ 1 (a, 1) = (F49.tauC χ true a, 1) := by
  rcases (F16.mem_aPos cs a).mp ha with h | ⟨i, rfl⟩
  · have hno : ¬ ∃ i, χ.colour i ≠ true ∧ a = -simpleRoot i := by
      rintro ⟨i, _, h'⟩
      exact HXP1MCAux.not_neg_simple h i h'
    have ht : F49.tauC χ true a = σ (χ.prod true) a := by
      unfold F49.tauC
      rw [ite_eq_right hno]
    rw [ht]
    by_cases hj : ∃ j, χ.colour j = true ∧ a = simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := hj
      rw [HXP1T51BAux.Half.H_simple χ 1 j hj 1, HXP1T51BAux.Half.prod_simpleRoot_self cs χ hj]
      simp
    · exact HXP1T51BAux.Half.H_ord χ 1 h hj 1
  · rw [HXP1T51BAux.Half.H_neg]
    cases hi : χ.colour i with
    | false =>
      have ht : F49.tauC χ true (-simpleRoot i) = -simpleRoot i := by
        unfold F49.tauC
        rw [ite_eq_left ⟨i, by simp [hi], rfl⟩]
      rw [ht]
      simp
    | true =>
      have hno : ¬ ∃ k, χ.colour k ≠ true ∧ (-simpleRoot i : B →₀ ℝ) = -simpleRoot k := by
        rintro ⟨k, hk, h'⟩
        have := HXP1MCAux.simple_inj' (neg_injective h')
        exact hk (this ▸ hi)
      have ht : F49.tauC χ true (-simpleRoot i) = simpleRoot i := by
        unfold F49.tauC
        rw [ite_eq_right hno, map_neg, HXP1T51BAux.Half.prod_simpleRoot_self cs χ hi, neg_neg]
      rw [ht]
      simp

theorem tau_swap (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ) : F49.tauC (P1T51B.swapC χ) e a = F49.tauC χ (!e) a := by
  classical
  unfold F49.tauC
  have h1 : (∃ i, (P1T51B.swapC χ).colour i ≠ e ∧ a = -simpleRoot i) ↔ ∃ i, χ.colour i ≠ (!e) ∧ a = -simpleRoot i := by
    refine exists_congr fun i => and_congr_left fun _ => ?_
    change (!χ.colour i) ≠ e ↔ _
    cases χ.colour i <;> cases e <;> simp
  have h2 : (P1T51B.swapC χ).prod e = χ.prod (!e) := HXP1T51BAux.Half.swap_prod χ e
  rw [h2]
  by_cases h : ∃ i, χ.colour i ≠ (!e) ∧ a = -simpleRoot i
  · rw [ite_eq_left h, ite_eq_left (h1.mpr h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.mp h')]

theorem tau_true (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    F49.tauC χ true a ∈ aPos cs ∧ F49.tauC χ true (F49.tauC χ true a) = a := by
  have h1 := HXP1T51BAux.Half.halfStep_mem_labels χ 1 le_rfl _ (mem_aPos_iff.mp ha)
  rw [H_one χ ha] at h1
  refine ⟨mem_aPos_iff.mpr h1, ?_⟩
  unfold F49.tauC
  by_cases h : ∃ i, χ.colour i ≠ true ∧ a = -simpleRoot i
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h]
    have hno : ¬ ∃ i, χ.colour i ≠ true ∧ σ (χ.prod true) a = -simpleRoot i := by
      rintro ⟨i, hi, h'⟩
      apply h
      refine ⟨i, hi, ?_⟩
      -- the coefficient at `i` is not changed by `c_J`; a positive root would give a contradiction
      rcases (F16.mem_aPos cs a).mp ha with hp | ⟨k, rfl⟩
      · exfalso
        have hc : (σ (χ.prod true) a) i = a i := HXP1T51BAux.Half.prod_apply_of_colour_ne cs χ true _ hi
        rw [h'] at hc
        have := hp.2 i
        rw [← hc] at this
        simp [simpleRoot] at this
        linarith
      · have hk : χ.colour k = true := by
          by_contra hk
          exact h ⟨k, hk, rfl⟩
        rw [map_neg, HXP1T51BAux.Half.prod_simpleRoot_self cs χ hk, neg_neg] at h'
        exfalso
        have := congrArg (fun v : B →₀ ℝ => v k) h'
        by_cases hik : i = k
        · subst hik
          simp [simpleRoot] at this
          linarith
        · simp [simpleRoot, hik] at this
    rw [ite_eq_right hno, HXP1SEC2Aux.act_prod_sq]

theorem tau_inv (χ : Bicolouring cs) (e : Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    F49.tauC χ e a ∈ aPos cs ∧ F49.tauC χ e (F49.tauC χ e a) = a := by
  cases e with
  | true => exact tau_true χ ha
  | false =>
    have h := tau_true (P1T51B.swapC χ) ha
    rw [tau_swap, tau_swap] at h
    exact h

theorem rotP_one (χ : Bicolouring cs) (a : B →₀ ℝ) : rotP χ 1 (a, 1) = (RP χ a, 1) := by
  unfold rotP
  rw [ite_eq_right]
  rintro ⟨_, h⟩
  exact lt_irrefl _ h

theorem rotP_iter (χ : Bicolouring cs) (n : ℕ) (a : B →₀ ℝ) : (rotP χ 1)^[n] (a, 1) = ((RP χ)^[n] a, 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, rotP_one, Function.iterate_succ_apply']

theorem RP_tau (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : RP χ a = F49.tauC χ false (F49.tauC χ true a) := by
  have h := HXP1T51BAux.Half.halfStep_twice χ 1 le_rfl (mem_aPos_iff.mp ha)
  rw [Function.iterate_one, rotP_one, H_one χ ha, H_one (P1T51B.swapC χ) (tau_true χ ha).1, tau_swap] at h
  exact (congrArg Prod.fst h).symm

theorem RP_mem (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : RP χ a ∈ aPos cs := by
  rw [RP_tau χ ha]
  exact (tau_inv χ false (tau_true χ ha).1).1

/-- The rotation of the exchanged colouring is the inverse rotation. -/
theorem RP_swap_inv (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : RP (P1T51B.swapC χ) (RP χ a) = a := by
  rw [RP_tau (P1T51B.swapC χ) (RP_mem χ ha), tau_swap, tau_swap, RP_tau χ ha]
  change F49.tauC χ true (F49.tauC χ false (F49.tauC χ false (F49.tauC χ true a))) = a
  rw [(tau_inv χ false (tau_true χ ha).1).2, (tau_true χ ha).2]

theorem compat_swap_imp (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (h : CompatP (P1T51B.swapC χ) 1 (a, 1) (b, 1)) : CompatP χ 1 (a, 1) (b, 1) := by
  obtain ⟨t, ht⟩ := HXP1T51BAux.Half.undo_full χ 1 le_rfl
  have hmem : ∀ (n : ℕ) (x : B →₀ ℝ), x ∈ aPos cs → (RP χ)^[n] x ∈ aPos cs := by
    intro n
    induction n with
    | zero => exact fun x hx => hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact RP_mem χ (ih x hx)
  have hone : ∀ x ∈ aPos cs, RP (P1T51B.swapC χ) x = (RP χ)^[t] x := by
    intro x hx
    have h1 := ht _ (mem_aPos_iff.mp hx)
    rw [Function.iterate_one, rotP_one, rotP_iter] at h1
    have h2 : (RP χ)^[t] (RP χ x) = x := congrArg Prod.fst h1
    have h3 : RP χ ((RP χ)^[t] x) = x :=
      ((Function.iterate_succ_apply' (RP χ) t x).symm.trans (Function.iterate_succ_apply (RP χ) t x)).trans h2
    conv_lhs => rw [← h3]
    exact RP_swap_inv χ (hmem t x hx)
  have hall : ∀ (n : ℕ) (x : B →₀ ℝ), x ∈ aPos cs → (RP (P1T51B.swapC χ))^[n] x = (RP χ)^[t * n] x := by
    intro n
    induction n with
    | zero => intro x _; rfl
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply', ih x hx, hone _ (hmem _ x hx), ← Function.iterate_add_apply]
      congr 1
      ring
  obtain ⟨n, i, h1, h2⟩ := h
  rw [rotP_iter] at h1 h2
  rw [hall n a ha] at h1
  rw [hall n b hb] at h2
  exact ⟨t * n, i, by rw [rotP_iter]; exact h1, by rw [rotP_iter]; exact h2⟩

theorem compat_swap_iff (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    CompatP (P1T51B.swapC χ) 1 (a, 1) (b, 1) ↔ CompatP χ 1 (a, 1) (b, 1) :=
  ⟨compat_swap_imp χ ha hb, fun h => compat_swap_imp (P1T51B.swapC χ) ha hb (by rw [swap_swap]; exact h)⟩

theorem tau_compat_true (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    CompatP χ 1 (F49.tauC χ true a, 1) (F49.tauC χ true b, 1) ↔ CompatP χ 1 (a, 1) (b, 1) := by
  rw [← compat_swap_iff χ (tau_true χ ha).1 (tau_true χ hb).1, ← H_one χ ha, ← H_one χ hb]
  exact HXP1T51BAux.Half.halfStep_compat χ 1 le_rfl (mem_aPos_iff.mp ha) (mem_aPos_iff.mp hb)

theorem lem21p : LEM21P := by
  intro B W _ _ M _ _ cs χ
  refine ⟨fun v => ⟨HXP1L61Aux.colour_difference cs χ v, ?_, lam_reflect χ v⟩, fun a ha => ?_, fun a ha => RP_tau χ ha, fun e => ⟨fun a ha => tau_inv χ e ha, ?_⟩⟩
  · have h := lam_reflect (P1T51B.swapC χ) v
    have e1 : (P1T51B.swapC χ).prod true = χ.prod false := HXP1T51BAux.Half.swap_prod χ true
    have e2 : (P1T51B.swapC χ).prod false = χ.prod true := HXP1T51BAux.Half.swap_prod χ false
    change TWU.lamV (P1T51B.swapC χ) (CoxeterSystem.geometricRepresentation cs ((P1T51B.swapC χ).prod true) v) =
      -CoxeterSystem.geometricRepresentation cs ((P1T51B.swapC χ).prod false) (TWU.lamV (P1T51B.swapC χ) v) at h
    rw [e1, e2, lam_swap, lam_swap, map_neg] at h
    exact neg_injective h
  · rcases (F16.mem_aPos cs a).mp ha with h | ⟨i, rfl⟩
    · obtain ⟨n, i, h1⟩ := reaches_negative χ 1 le_rfl h 1 le_rfl le_rfl
      rw [rotP_iter] at h1
      exact ⟨n, i, congrArg Prod.fst h1⟩
    · exact ⟨0, i, rfl⟩
  · intro a ha b hb
    cases e with
    | true => exact tau_compat_true χ ha hb
    | false =>
      have h := tau_compat_true (P1T51B.swapC χ) ha hb
      rw [tau_swap, tau_swap] at h
      change CompatP (P1T51B.swapC χ) 1 (F49.tauC χ false a, 1) (F49.tauC χ false b, 1) ↔ _ at h
      rwa [compat_swap_iff χ (tau_inv χ false ha).1 (tau_inv χ false hb).1, compat_swap_iff χ ha hb] at h

end Rot

end HXP1JBAux

theorem P1JB.unitProof_P1JB : P1JB.UNIT_P1JB :=
  ⟨HXP1JBAux.lem21p, HXP1JBAux.lem54, HXP1JBAux.cor55, fun _ _ _ _ hK _ hs => HXP1C75AAux.isDCM_link hK hs⟩
