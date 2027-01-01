/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1mc
public import Library.Steps.P1wally

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P1A7

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

def IsKeyList {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ' : (B →₀ ℝ) × ℕ → ℕ) (key : W → W) (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (ws : ℕ → W) : Prop :=
  (∀ i < N, IsCl χ m (Cs i) ∧ ∀ a ∈ Cs i, a.1 ∈ positiveRoots cs) ∧
  (∀ C w, IsCl χ m C → (∀ a ∈ C, a.1 ∈ positiveRoots cs) → ∃ i < N, Cs i = C ∧ ws i = w) ∧
  (∀ i < N, ∀ j < N, Cs i = Cs j → ws i = ws j → i = j) ∧
  ∀ i j, i < j → j < N →
    cs.length (key (ws i)) ≤ cs.length (key (ws j)) ∧
    (ws i = ws j → lexLt ρ' ((Cs i).image (P1T51B.H χ m)) ((Cs j).image (P1T51B.H χ m)))

/-- **Proposition A.7 of the earlier paper on shellings, whole.**  Type `A_2`, `m = 1`, `J = {j}`, `K = {k}`, `α = α_j`, `β = α_k`.  The facets `[C, w]` of `CPF⁺(W)` are
listed by (a) the length of `w` (`key w = w`) or (b) the length of `u = w c_J` (`key w = w c_J`), inside a sheet by LEX of `(K, J)` on the `H C`.  If the sheet with
`key w = s_α` comes before the other sheet whose key has length 1, the list is not a shelling. -/
def PROPA7 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j k : B),
    j ≠ k → (∀ i, i = j ∨ i = k) → M j k = 3 → χ.colour j = true → χ.colour k = false →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) 1 ρ' →
    ∀ key : W → W, (key = fun w => w) ∨ (key = fun w => w * χ.prod true) →
    ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (ws : ℕ → W), IsKeyList cs χ 1 ρ' key N Cs ws →
      (∀ i < N, ∀ l < N, key (ws i) = cs.simple j → cs.length (key (ws l)) = 1 → key (ws l) ≠ cs.simple j → i < l) →
      ¬ SHL.IsShelling (P1T51B.cpfPos cs χ 1) N (fun i => pf χ (Cs i) (ws i))

/-- Proposition A.7 of the earlier paper on shellings. -/
def UNIT_P1A7 : Prop := PROPA7

end P1A7

namespace HXP1A7Aux

open F1 F16 FUSS P1OF P1A7

attribute [local instance] FUSS.FussVtx.linearOrder

theorem sort_pair {p q : ℕ} (h : p < q) (d : DecidableEq ℕ) : (@insert ℕ (Finset ℕ) (@Finset.instInsert ℕ d) p {q}).sort (· ≤ ·) = [p, q] := by
  have hd : d = instDecidableEqNat := Subsingleton.elim _ _
  subst hd
  rw [Finset.sort_insert (r := (· ≤ ·)) (fun b hb => by rw [Finset.mem_singleton] at hb; omega) (by rw [Finset.mem_singleton]; omega), Finset.sort_singleton]

theorem image_pair {A : Type} (d : DecidableEq A) (ρ : A → ℕ) (p q : A) (e : DecidableEq ℕ) :
    @Finset.image A ℕ e ρ (@insert A (Finset A) (@Finset.instInsert A d) p {q}) = @insert ℕ (Finset ℕ) (@Finset.instInsert ℕ e) (ρ p) {ρ q} := by
  ext x
  simp [eq_comm]

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => CoxeterSystem.geometricRepresentation cs

theorem prod_one (χ : Bicolouring cs) {j : B} (h : ∀ i, χ.colour i = true ↔ i = j) : χ.prod true = cs.simple j := by
  classical
  unfold F16.Bicolouring.prod
  have hs : (Finset.univ.filter fun i => χ.colour i = true) = {j} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton, h i]
    exact and_iff_right (Finset.mem_univ _)
  exact (Finset.noncommProd_congr hs (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)

theorem lam_add (χ : Bicolouring cs) (x y : B →₀ ℝ) : TWU.lamV χ (x + y) = TWU.lamV χ x + TWU.lamV χ y := by
  unfold TWU.lamV
  refine Finsupp.sum_add_index' (fun i => ?_) fun i a b => ?_
  · simp
  · simp only [mul_add, add_mul, add_smul]

theorem core (χ : Bicolouring cs) (j k : B) (hjk : j ≠ k) (hB : ∀ i, i = j ∨ i = k) (hM : M j k = 3) (hj : χ.colour j = true)
    (hk : χ.colour k = false) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs (P1T51B.swapC χ) 1 ρ') (key : W → W)
    (hkey : (key = fun w => w) ∨ (key = fun w => w * χ.prod true)) (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (ws : ℕ → W)
    (hL : IsKeyList cs χ 1 ρ' key N Cs ws)
    (hsheet : ∀ i < N, ∀ l < N, key (ws i) = cs.simple j → cs.length (key (ws l)) = 1 → key (ws l) ≠ cs.simple j → i < l)
    (hS : SHL.IsShelling (P1T51B.cpfPos cs χ 1) N (fun i => pf χ (Cs i) (ws i))) : False := by
  classical
  have hirr : IsIrreducible M := by
    refine ⟨⟨j⟩, ?_⟩
    have hadj : (coxeterGraph M).Adj j k := ⟨hjk, Or.inl (by change M j k ≠ 2; rw [hM]; norm_num)⟩
    have hne : Nonempty B := ⟨j⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    rcases hB x with rfl | rfl <;> rcases hB y with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  let κ := P1T51B.swapC χ
  have κj : κ.colour j = false := by change (!χ.colour j) = false; rw [hj]; rfl
  have κk : κ.colour k = true := by change (!χ.colour k) = true; rw [hk]; rfl
  -- the reflection of `α`
  have hprod : χ.prod true = cs.simple j := by
    refine prod_one χ fun i => ⟨fun h => (hB i).resolve_right fun e => ?_, fun h => by rw [h]; exact hj⟩
    rw [e, hk] at h
    exact absurd h (by decide)
  have hform : G (simpleRoot j) (simpleRoot k) = -(1 / 2) := by
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]
    push_cast
    rw [Real.cos_pi_div_three]
  have hsk : σ (cs.simple j) (simpleRoot k) = simpleRoot j + simpleRoot k := by
    rw [F16.Glue.geometricRepresentation_simple_apply, hform]
    norm_num
    exact add_comm _ _
  have hsj : σ (cs.simple j) (simpleRoot j) = -simpleRoot j := F16.Glue.geometricRepresentation_simple_simpleRoot cs j
  have hsq : cs.simple j * cs.simple j = 1 := cs.simple_mul_simple_self j
  have hpj : simpleRoot j ∈ positiveRoots cs := HXP1L41Aux.simpleRoot_mem_positiveRoots cs j
  have hpk : simpleRoot k ∈ positiveRoots cs := HXP1L41Aux.simpleRoot_mem_positiveRoots cs k
  have hpt : simpleRoot j + simpleRoot k ∈ positiveRoots cs := by
    refine ⟨⟨cs.simple j, k, hsk⟩, fun i => ?_⟩
    rw [Finsupp.add_apply]
    exact add_nonneg (hpj.2 i) (hpk.2 i)
  have hjne : simpleRoot j + simpleRoot k ≠ (simpleRoot j : B →₀ ℝ) := by
    intro h
    have := congrArg (fun v : B →₀ ℝ => v k) h
    simp [simpleRoot, hjk] at this
  -- the labels of the first cluster and their images
  let f : Finset ((B →₀ ℝ) × ℕ) := {(simpleRoot j, 1), (simpleRoot j + simpleRoot k, 1)}
  let a0 : (B →₀ ℝ) × ℕ := (-simpleRoot j, 1)
  let b0 : (B →₀ ℝ) × ℕ := (simpleRoot k, 1)
  have hab : a0 ≠ b0 := fun h => HXP1MCAux.not_neg_simple hpk j (congrArg Prod.fst h).symm
  have hH1 : P1T51B.H χ 1 (simpleRoot j, 1) = a0 := by
    rw [HXP1T51BAux.Half.H_simple χ 1 j hj 1]
    simp [a0]
  have hH2 : P1T51B.H χ 1 (simpleRoot j + simpleRoot k, 1) = b0 := by
    rw [HXP1T51BAux.Half.H_ord χ 1 hpt (by
      rintro ⟨i, hi, h⟩
      rcases hB i with rfl | rfl
      · exact hjne h
      · rw [hk] at hi; cases hi) 1]
    change (σ (χ.prod true) (simpleRoot j + simpleRoot k), 1) = b0
    rw [hprod, map_add, hsk, hsj]
    simp [b0]
  have hfl : f ⊆ labelsM cs 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact HXP1MCAux.pos_lab le_rfl le_rfl hpj
    · rw [Finset.mem_singleton.mp hx]
      exact HXP1MCAux.pos_lab le_rfl le_rfl hpt
  have hfim : f.image (P1T51B.H χ 1) = {a0, b0} := by
    change ({(simpleRoot j, 1), (simpleRoot j + simpleRoot k, 1)} : Finset ((B →₀ ℝ) × ℕ)).image _ = _
    rw [Finset.image_insert, Finset.image_singleton, hH1, hH2]
  have ha0 : a0 ∈ labelsM cs 1 := by
    rw [← hH1]
    exact HXP1T51BAux.Half.halfStep_mem_labels χ 1 le_rfl _ (hfl (Finset.mem_insert_self _ _))
  have hb0 : b0 ∈ labelsM cs 1 := HXP1MCAux.pos_lab le_rfl le_rfl hpk
  have hcab : CompatP κ 1 a0 b0 := ⟨0, j, rfl, by simp [b0, simpleRoot, hjk.symm]⟩
  have hfcard : Fintype.card B = 2 := by
    rw [← Finset.card_univ]
    have : (Finset.univ : Finset B) = {j, k} := by
      ext i
      simp [hB i]
    rw [this, Finset.card_pair hjk]
  have hfcl : IsCl χ 1 f := by
    rw [← HXP1T51BAux.halfStep_cluster_iff χ le_rfl hfl, hfim]
    refine ⟨HXP1T51BAux.face_iff κ |>.mpr ⟨?_, ?_⟩, by rw [Finset.card_pair hab, hfcard]⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha0
      · rw [Finset.mem_singleton.mp hx]; exact hb0
    · intro x hx y hy hne
      have hx' := Finset.mem_insert.mp hx
      have hy' := Finset.mem_insert.mp hy
      rw [Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hne
      · exact hcab
      · exact HXP1MCAux.compat_symm κ hirr le_rfl ha0 hb0 hab hcab
      · exact absurd rfl hne
  have hfpos : ∀ a ∈ f, a.1 ∈ positiveRoots cs := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hpj
    · rw [Finset.mem_singleton.mp hx]; exact hpt
  -- the positions
  have hord : 0 < κ.order := orderOf_pos _
  have hpa : pos κ 1 a0 = 0 := by
    unfold pos
    rw [ite_eq_left ⟨j, κj, rfl⟩]
  have hpb : pos κ 1 b0 = 1 := by
    rw [(HXP1MCAux.pos_formula hirr κ 1 hpk 1).1, HXP1L41Aux.simple_slice κ hirr k, κk]
    simp
  have hlow : ∀ x ∈ labelsM cs 1, x ≠ a0 → x ≠ b0 → 2 ≤ pos κ 1 x := by
    rintro ⟨x, c⟩ hx h1 h2
    obtain ⟨c1, c2, hc⟩ := (HXP1T51BAux.Half.label_iff 1 x c).mp hx
    obtain rfl : c = 1 := by omega
    rcases hc with hc | ⟨⟨i, rfl⟩, -⟩
    · by_contra hp
      have h3 := HXP1MCAux.one_le_pos hirr κ hc hx
      have h4 : pos κ 1 (x, 1) = 1 := by omega
      rw [(HXP1MCAux.pos_formula hirr κ 1 hc 1).1] at h4
      have h5 : sliceOf κ x = 1 := by simpa using h4
      have hne : {s | InSlice κ s x}.Nonempty := by
        by_contra hn
        rw [Set.not_nonempty_iff_eq_empty] at hn
        unfold sliceOf at h5
        rw [hn, Nat.sInf_empty] at h5
        omega
      have h6 := Nat.sInf_mem hne
      change InSlice κ (sliceOf κ x) x at h6
      rw [h5] at h6
      obtain ⟨-, -, i, hi, hx'⟩ := h6
      have hx'' : simpleRoot i = x := by
        have e : (altProd (κ.prod true) (κ.prod false) (1 - 1) : W) = 1 := rfl
        rw [e, map_one] at hx'
        exact hx'
      rcases hB i with rfl | rfl
      · rw [κj] at hi; simp at hi
      · exact h2 (by rw [← hx''])
    · rcases hB i with rfl | rfl
      · exact (h1 rfl).elim
      · unfold pos
        rw [ite_eq_right (by
          rintro ⟨i', hi', h⟩
          have := HXP1MCAux.simple_inj' (neg_injective h)
          rw [← this, κk] at hi'
          cases hi'), ite_eq_left ⟨_, κk, rfl⟩]
        omega
  have hr1 : ρ' a0 < ρ' b0 := hρ.2 _ ha0 _ hb0 (by rw [hpa, hpb]; norm_num)
  have hr2 : ∀ x ∈ labelsM cs 1, x ≠ a0 → x ≠ b0 → ρ' b0 < ρ' x := fun x hx h1 h2 =>
    hρ.2 _ hb0 _ hx (by rw [hpb]; exact hlow x hx h1 h2)
  -- no pair of labels comes before `{a0, b0}`
  have hfirst : ∀ E ⊆ labelsM cs 1, E.card = 2 → ¬ lexLt ρ' E {a0, b0} := by
    intro E hE hE2 hlt
    have main : ∀ p q, p ∈ labelsM cs 1 → q ∈ labelsM cs 1 → ρ' p < ρ' q → ¬ lexLt ρ' {p, q} {a0, b0} := by
      intro p q hp hq hpq h
      unfold lexLt at h
      rw [image_pair, image_pair, sort_pair hpq, sort_pair hr1] at h
      have h1 : ρ' a0 ≤ ρ' p := by
        by_cases e1 : p = a0
        · rw [e1]
        · by_cases e2 : p = b0
          · rw [e2]; exact hr1.le
          · exact (hr1.trans (hr2 p hp e1 e2)).le
      have h2 : ρ' b0 ≤ ρ' q := by
        by_cases e1 : q = a0
        · rw [e1] at hpq; omega
        · by_cases e2 : q = b0
          · rw [e2]
          · exact (hr2 q hq e1 e2).le
      have h' := List.lex_lt.1 h
      rw [List.cons_lt_cons_iff, List.cons_lt_cons_iff] at h'
      rcases h' with h' | ⟨-, h' | ⟨-, h'⟩⟩
      · omega
      · omega
      · exact absurd h' (lt_irrefl _)
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hE2
    have hp := hE (Finset.mem_insert_self _ _)
    have hq := hE (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    rcases lt_trichotomy (ρ' p) (ρ' q) with h | h | h
    · exact main p q hp hq h hlt
    · exact hpq (hρ.1 hp hq h)
    · rw [Finset.pair_comm] at hlt
      exact main q p hq hp h hlt
  -- the key
  have hkb : ∀ w w', key w = key w' → w = w' := by
    rcases hkey with rfl | rfl
    · exact fun w w' h => h
    · exact fun w w' h => mul_right_cancel h
  have hks : ∀ x, ∃ w, key w = x := by
    rcases hkey with rfl | rfl
    · exact fun x => ⟨x, rfl⟩
    · exact fun x => ⟨x * (χ.prod true)⁻¹, by simp⟩
  have hk1 : ∀ w w', key w = 1 → key w' = cs.simple j → w' = w * cs.simple j := by
    rcases hkey with rfl | rfl
    · rintro w w' h1 h2
      simp only at h1 h2
      rw [h1, h2, one_mul]
    · rintro w w' h1 h2
      simp only [hprod] at h1 h2
      have e1 : w' = 1 := mul_eq_right.mp h2
      rw [e1, h1]
  obtain ⟨w1, hw1⟩ := hks (cs.simple j)
  obtain ⟨w0, hw0⟩ := hks 1
  obtain ⟨i, hi, eC, eW⟩ := hL.2.1 f w1 hfcl hfpos
  obtain ⟨i0, hi0, eC0, eW0⟩ := hL.2.1 f w0 hfcl hfpos
  have hl1 : cs.length (cs.simple j) = 1 := cs.length_simple j
  have hl0 : cs.length (1 : W) = 0 := cs.length_one
  have hlt : i0 < i := by
    rcases lt_trichotomy i0 i with h | h | h
    · exact h
    · exfalso
      rw [h, eW] at eW0
      rw [eW0, hw0] at hw1
      rw [← hw1, hl0] at hl1
      omega
    · have h' := (hL.2.2.2 i i0 h hi0).1
      rw [eW, eW0, hw0, hw1, hl0, hl1] at h'
      omega
  -- the ridge
  obtain ⟨-, l, hli, -, x, hx, hrid⟩ := hS.2.2.2 i0 i hlt hi
  have hcardF : (pf χ (Cs i) (ws i)).card = 2 := by
    have h := hS.2.2.1 i hi
    have h0 : (pf χ (Cs i) (ws i)).card = (Cs i).card := by
      unfold pf
      refine Finset.card_image_of_injective _ fun a b h => ?_
      simp only [FussVtx.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    rw [h0, eC, hfcl.2, hfcard]
  have hne : ((pf χ (Cs i) (ws i)).erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx, hcardF]
    norm_num
  obtain ⟨v, hv⟩ := hne
  rw [← hrid, Finset.mem_inter] at hv
  obtain ⟨hv1, hv2⟩ := hv
  -- the earlier facet has the key `1`
  have hlN : l < N := hli.trans hi
  have hlen := (hL.2.2.2 l i hli hi).1
  rw [eW, hw1, hl1] at hlen
  have hwl : key (ws l) = 1 := by
    by_contra hn
    have h1 : cs.length (key (ws l)) = 1 := by
      have : cs.length (key (ws l)) ≠ 0 := fun h => hn (cs.length_eq_zero_iff.mp h)
      omega
    by_cases h2 : key (ws l) = cs.simple j
    · have h3 : ws l = ws i := hkb _ _ (by rw [h2, eW, hw1])
      have h4 := (hL.2.2.2 l i hli hi).2 h3
      rw [eC] at h4
      have h5 : lexLt ρ' ((Cs l).image (P1T51B.H χ 1)) {a0, b0} := by
        rw [← hfim]
        convert h4
      obtain ⟨hlc, -⟩ := hL.1 l hlN
      have hlab : Cs l ⊆ labelsM cs 1 := (HXP1T51BAux.face_iff χ).mp hlc.1 |>.1
      refine hfirst _ (fun y hy => ?_) ?_ h5
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        exact HXP1T51BAux.Half.halfStep_mem_labels χ 1 le_rfl a (hlab ha)
      · rw [Finset.card_image_of_injOn (fun a ha b hb h => HXP1T51BAux.halfStep_injOn χ le_rfl (hlab ha) (hlab hb) h), hlc.2, hfcard]
    · have := hsheet i hi l hlN (by rw [eW, hw1]) h1 h2
      omega
  have hw : ws i = ws l * cs.simple j := hk1 _ _ hwl (by rw [eW, hw1])
  -- a common vertex gives a vector orthogonal to `α`
  obtain ⟨a, ha, hav⟩ := HXP1SEC2Aux.mem_pf.mp hv2
  obtain ⟨b, hb, hbv⟩ := HXP1SEC2Aux.mem_pf.mp hv1
  rw [← hbv] at hav
  simp only [FussVtx.mk.injEq] at hav
  obtain ⟨e1, e2, e3⟩ := hav
  have e3' : σ (cs.simple j) (lamL χ a) = lamL χ a := by
    have h1 : lamL χ b = lamL χ a := by
      unfold lamL
      rw [e1]
    rw [h1, hw, HXP1SEC2Aux.act_mul] at e3
    have h2 := congrArg (σ (ws l)⁻¹) e3
    rw [← HXP1SEC2Aux.act_mul, ← HXP1SEC2Aux.act_mul, inv_mul_cancel, one_mul, ← HXP1SEC2Aux.act_mul, inv_mul_cancel, map_one] at h2
    exact h2
  have hG : G (simpleRoot j) (lamL χ a) = 0 := by
    rw [F16.Glue.geometricRepresentation_simple_apply, sub_eq_self] at e3'
    have := congrArg (fun v : B →₀ ℝ => v j) e3'
    simpa [simpleRoot] using this
  have hwt : ∀ i j' : B, 2 * G (simpleRoot j') (TWM.fundW M i) = if j' = i then 1 else 0 := fun i j' => by
    have h := HXP1WALLYAux.weight_spec (cs := cs) i j'
    convert h
    rfl
  have hlj : TWU.lamV χ (simpleRoot j) = TWM.fundW M j := by
    simp [TWU.lamV, F16.simpleRoot, TWU.epsCol, hj]
  have hlk : TWU.lamV χ (simpleRoot k) = -TWM.fundW M k := by
    simp [TWU.lamV, F16.simpleRoot, TWU.epsCol, hk]
  have hladd : TWU.lamV χ (simpleRoot j + simpleRoot k) = TWM.fundW M j - TWM.fundW M k := by
    have h := lam_add χ (simpleRoot j) (simpleRoot k)
    rw [h, hlj, hlk, sub_eq_add_neg]
  have hjj := hwt j j
  have hkj := hwt k j
  rw [ite_eq_left rfl] at hjj
  rw [ite_eq_right hjk] at hkj
  rw [eC] at ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · unfold lamL at hG
    simp only at hG
    rw [hlj] at hG
    linarith
  · rw [Finset.mem_singleton.mp ha] at hG
    unfold lamL at hG
    simp only at hG
    rw [hladd, map_sub] at hG
    linarith

theorem propA7 : PROPA7 := by
  intro B W _ _ M _ _ cs χ j k hjk hB hM hj hk ρ' hρ key hkey N Cs ws hL hsheet hS
  exact core χ j k hjk hB hM hj hk ρ' hρ key hkey N Cs ws hL hsheet hS

end HXP1A7Aux

theorem P1A7.unitProof_P1A7 : P1A7.UNIT_P1A7 := HXP1A7Aux.propA7
