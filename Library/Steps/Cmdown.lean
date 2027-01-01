/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Chain
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Library.Steps.Oddlem
public import Library.StepsL3s.Ld7r

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CMDOWN

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Chains
variable {V : Type*} [LinearOrder V] {U : Type*} [LinearOrder U]

/-- the boundary on the free abelian group on all finite subsets of `V` -/
noncomputable def bdy (V : Type*) [LinearOrder V] : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset V →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s => ∑ v ∈ s, F1.sign s v • Finsupp.single (s.erase v) (1 : ℤ)

/-- the chains on the sets of `X` with `n` elements -/
noncomputable def Sn (X : Set (Finset V)) (n : ℕ) : Submodule ℤ (Finset V →₀ ℤ) := Finsupp.supported ℤ ℤ {s | s ∈ X ∧ s.card = n}

/-- every cycle of `X` is a boundary in `X` (all degrees, the empty set included) -/
def Acy (X : Set (Finset V)) : Prop := ∀ n, ∀ c ∈ Sn X n, bdy V c = 0 → ∃ d ∈ Sn X (n + 1), bdy V d = c

/-- closed under subsets -/
def Dn (X : Set (Finset V)) : Prop := ∀ s ∈ X, ∀ t, t ⊆ s → t ∈ X

local notation "δ[" s "]" => Finsupp.single s (1 : ℤ)

theorem bdy_single (s : Finset V) : bdy V δ[s] = ∑ v ∈ s, F1.sign s v • δ[s.erase v] := by
  unfold bdy; rw [Finsupp.linearCombination_single, one_smul]

theorem bdy_empty : bdy V δ[∅] = 0 := by rw [bdy_single]; simp

theorem bdy_bdy_single (s : Finset V) : bdy V (bdy V δ[s]) = 0 := by
  rw [bdy_single, map_sum]
  have h1 : ∀ v ∈ s, bdy V (F1.sign s v • δ[s.erase v]) = ∑ w ∈ s.erase v, (F1.sign s v * F1.sign (s.erase v) w) • δ[(s.erase v).erase w] := by
    intro v _
    rw [map_smul, bdy_single, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [smul_smul]
  rw [Finset.sum_congr rfl h1]
  ext t
  rw [Finsupp.finsetSum_apply]
  have h2 : ∀ v ∈ s, (∑ w ∈ s.erase v, (F1.sign s v * F1.sign (s.erase v) w) • δ[(s.erase v).erase w]) t =
      ∑ w ∈ s.erase v, (F1.sign s v * F1.sign (s.erase v) w) * (δ[(s.erase v).erase w] : Finset V →₀ ℤ) t := by
    intro v _
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun w _ => by rw [Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl h2, Finsupp.zero_apply]
  refine F1.Chain.sum_erase_antisymm s _ fun v hv w hw hvw => ?_
  rw [F1.Chain.sign_erase_swap s v w hv hw hvw, Finset.erase_right_comm]; ring

theorem bdy_bdy (c : Finset V →₀ ℤ) : bdy V (bdy V c) = 0 := by
  have : (bdy V) ∘ₗ (bdy V) = 0 := Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by simpa using bdy_bdy_single s)
  exact LinearMap.congr_fun this c

theorem mem_Sn {X : Set (Finset V)} {n : ℕ} {c : Finset V →₀ ℤ} : c ∈ Sn X n ↔ ∀ s, c s ≠ 0 → s ∈ X ∧ s.card = n := by
  unfold Sn; rw [Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hs)), fun h s hs => h s (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hs))⟩

theorem single_Sn {X : Set (Finset V)} {s : Finset V} (h : s ∈ X) : δ[s] ∈ Sn X s.card := by
  unfold Sn; exact Finsupp.single_mem_supported ℤ 1 ⟨h, rfl⟩

theorem Sn_mono {X Y : Set (Finset V)} (h : X ⊆ Y) (n : ℕ) : Sn X n ≤ Sn Y n :=
  Finsupp.supported_mono fun _ hs => ⟨h hs.1, hs.2⟩

/-- a linear map on chains is controlled by its values on the sets -/
theorem map_Sn {X : Set (Finset V)} {n : ℕ} (F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ)) (S : Submodule ℤ (Finset U →₀ ℤ))
    (h : ∀ s ∈ X, s.card = n → F δ[s] ∈ S) : ∀ c ∈ Sn X n, F c ∈ S := by
  intro c hc
  have h1 : Sn X n ≤ S.comap F := by
    unfold Sn
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs.1 hs.2
  exact h1 hc

/-- two linear maps that agree on the sets of `X` agree on its chains -/
theorem eq_on_Sn {X : Set (Finset V)} {n : ℕ} (F G : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ))
    (h : ∀ s ∈ X, s.card = n → F δ[s] = G δ[s]) : ∀ c ∈ Sn X n, F c = G c := by
  intro c hc
  have := map_Sn (F - G) ⊥ (fun s hs hn => by rw [Submodule.mem_bot, LinearMap.sub_apply, h s hs hn, sub_self]) c hc
  rw [Submodule.mem_bot, LinearMap.sub_apply] at this
  exact sub_eq_zero.1 this

theorem bdy_Sn {X : Set (Finset V)} (hX : Dn X) (n : ℕ) : ∀ c ∈ Sn X (n + 1), bdy V c ∈ Sn X n :=
  map_Sn _ _ fun s hs hn => by
    rw [bdy_single]
    refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
    have h1 : (s.erase v).card = n := by rw [Finset.card_erase_of_mem hv, hn]; rfl
    rw [← h1]; exact single_Sn (hX s hs _ (Finset.erase_subset _ _))

theorem bdy_S0 {X : Set (Finset V)} : ∀ c ∈ Sn X 0, bdy V c = 0 := by
  intro c hc
  have := map_Sn (bdy V) ⊥ (fun s _ hn => by rw [Finset.card_eq_zero.1 hn, bdy_empty]; exact Submodule.zero_mem _) c hc
  rwa [Submodule.mem_bot] at this

theorem bdy_ne {s : Finset V} (hs : s.Nonempty) {k : ℤ} (h : k • bdy V δ[s] = 0) : k = 0 := by
  obtain ⟨v, hv⟩ := hs
  have h1 := DFunLike.congr_fun h (s.erase v)
  rw [bdy_single, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem v hv, Finsupp.smul_apply, Finsupp.single_eq_same] at h1
  · have h2 := F1.Chain.sign_mul_self s v
    simp only [smul_eq_mul, mul_one, Finsupp.zero_apply] at h1
    calc k = k * F1.sign s v * F1.sign s v := by rw [mul_assoc, h2, mul_one]
      _ = 0 := by rw [h1, zero_mul]
  · intro w hw hne
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    intro he
    exact hne (by
      by_contra hwv
      have : w ∈ s.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
      rw [he] at this
      exact Finset.notMem_erase w s this)

/-- **cones are acyclic** -/
theorem acy_cone {X : Set (Finset V)} (v0 : V) (hv : ∀ s ∈ X, insert v0 s ∈ X) : Acy X := by
  classical
  intro n c hc hb
  let H : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset V →₀ ℤ) := Finsupp.linearCombination ℤ fun s => if v0 ∈ s then 0 else F1.sign (insert v0 s) v0 • δ[insert v0 s]
  have hH : ∀ s, H δ[s] = if v0 ∈ s then 0 else F1.sign (insert v0 s) v0 • δ[insert v0 s] := fun s => by
    change Finsupp.linearCombination ℤ _ _ = _
    rw [Finsupp.linearCombination_single, one_smul]
  have key : ∀ s : Finset V, bdy V (H δ[s]) + H (bdy V δ[s]) = δ[s] := by
    intro s
    by_cases h : v0 ∈ s
    · rw [hH, if_pos h, map_zero, zero_add, bdy_single, map_sum, Finset.sum_eq_single_of_mem v0 h]
      · rw [map_smul, hH, if_neg (Finset.notMem_erase v0 s), Finset.insert_erase h, smul_smul, F1.Chain.sign_mul_self, one_smul]
      · intro w _ hne
        rw [map_smul, hH, if_pos (Finset.mem_erase.2 ⟨hne.symm, h⟩), smul_zero]
    · rw [hH, if_neg h, map_smul, bdy_single, Finset.sum_insert h, smul_add, smul_smul, F1.Chain.sign_mul_self, one_smul, Finset.erase_insert h, add_assoc,
        bdy_single, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_zero, add_zero]
      intro w hw
      have hne : w ≠ v0 := fun e => h (e ▸ hw)
      have h2 : v0 ∉ s.erase w := fun e => h (Finset.mem_of_mem_erase e)
      have h3 : insert v0 (s.erase w) = (insert v0 s).erase w := (Finset.erase_insert_of_ne hne.symm).symm
      have h4 := F1.Chain.sign_erase_swap (insert v0 s) v0 w (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hw) hne.symm
      rw [Finset.erase_insert h] at h4
      rw [map_smul, hH, if_neg h2, h3, smul_smul, smul_smul, ← _root_.add_smul]
      have h5 := F1.Chain.sign_mul_self (insert v0 s) v0
      have h6 := F1.Chain.sign_mul_self (insert v0 s) w
      have h7 : F1.sign (insert v0 s) v0 * F1.sign (insert v0 s) w + F1.sign s w * F1.sign ((insert v0 s).erase w) v0 = 0 := by
        have e1 : F1.sign s w = -(F1.sign (insert v0 s) v0 * (F1.sign (insert v0 s) w * F1.sign ((insert v0 s).erase w) v0)) := by
          rw [← mul_neg, ← h4, ← mul_assoc, h5, one_mul]
        have h8 := F1.Chain.sign_mul_self ((insert v0 s).erase w) v0
        rw [e1]
        linear_combination (-(F1.sign (insert v0 s) v0 * F1.sign (insert v0 s) w)) * h8
      rw [h7, zero_smul]
  have hsum : bdy V (H c) + H (bdy V c) = c := by
    have := eq_on_Sn (X := X) (n := n) (bdy V ∘ₗ H + H ∘ₗ bdy V) LinearMap.id (fun s _ _ => key s) c hc
    exact this
  refine ⟨H c, map_Sn H _ (fun s hs hn => ?_) c hc, by rw [hb, map_zero, add_zero] at hsum; exact hsum⟩
  rw [hH]
  split_ifs with h
  · exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    have : (insert v0 s).card = n + 1 := by rw [Finset.card_insert_of_notMem h, hn]
    rw [← this]; exact single_Sn (hv s hs)

/-- the full simplex on a nonempty set is acyclic -/
theorem acy_simplex {t : Finset V} (ht : t.Nonempty) : Acy {s : Finset V | s ⊆ t} := by
  obtain ⟨v, hv⟩ := ht
  exact acy_cone v fun s hs => Finset.insert_subset hv hs

/-- **Mayer-Vietoris for acyclicity** -/
theorem acy_union {X Y : Set (Finset V)} (hX : Dn X) (hY : Dn Y) (aX : Acy X) (aY : Acy Y) (aXY : Acy (X ∩ Y)) : Acy (X ∪ Y) := by
  classical
  intro n c hc hb
  set a := c.filter (· ∈ X) with ha
  set b := c.filter (fun s => ¬ s ∈ X) with hbd
  have hab : a + b = c := Finsupp.filter_add_filter_not c _
  have h1 : a ∈ Sn X n := mem_Sn.2 fun s hs => by
    by_cases h : s ∈ X
    · rw [ha, Finsupp.filter_apply_pos _ _ h] at hs
      exact ⟨h, (mem_Sn.1 hc s hs).2⟩
    · rw [ha, Finsupp.filter_apply_neg _ _ h] at hs; exact absurd rfl hs
  have h2 : b ∈ Sn Y n := mem_Sn.2 fun s hs => by
    by_cases h : s ∈ X
    · rw [hbd, Finsupp.filter_apply_neg (fun s => ¬ s ∈ X) c (not_not.2 h)] at hs; exact absurd rfl hs
    · rw [hbd, Finsupp.filter_apply_pos (fun s => ¬ s ∈ X) c h] at hs
      obtain ⟨h3, h4⟩ := mem_Sn.1 hc s hs
      exact ⟨h3.resolve_left h, h4⟩
  have fin : ∀ e ∈ Sn (X ∩ Y) n, bdy V a = bdy V e → ∃ d ∈ Sn (X ∪ Y) (n + 1), bdy V d = c := by
    intro e he hae
    have hbe : bdy V (b + e) = 0 := by rw [map_add, ← hae, ← map_add, add_comm, hab, hb]
    obtain ⟨d1, d2, d3⟩ := aX n (a - e) (Submodule.sub_mem _ h1 (Sn_mono Set.inter_subset_left n he)) (by rw [map_sub, hae, sub_self])
    obtain ⟨e1, e2, e3⟩ := aY n (b + e) (Submodule.add_mem _ h2 (Sn_mono Set.inter_subset_right n he)) hbe
    refine ⟨d1 + e1, Submodule.add_mem _ (Sn_mono Set.subset_union_left _ d2) (Sn_mono Set.subset_union_right _ e2), ?_⟩
    rw [map_add, d3, e3, ← hab]; abel
  rcases n with _ | n
  · exact fin 0 (Submodule.zero_mem _) (by rw [bdy_S0 a h1, map_zero])
  · have h3 : bdy V a ∈ Sn (X ∩ Y) n := by
      have h4 := bdy_Sn hX n a h1
      have h5 : bdy V a = -bdy V b := by
        rw [eq_neg_iff_add_eq_zero, ← map_add, hab, hb]
      have h6 : bdy V a ∈ Sn Y n := by rw [h5]; exact Submodule.neg_mem _ (bdy_Sn hY n b h2)
      exact mem_Sn.2 fun s hs => ⟨⟨(mem_Sn.1 h4 s hs).1, (mem_Sn.1 h6 s hs).1⟩, (mem_Sn.1 h4 s hs).2⟩
    obtain ⟨e, he, hee⟩ := aXY n _ h3 (bdy_bdy a)
    exact fin e he hee.symm

/-- the values of a carried chain map on the sets, by recursion on the number of elements -/
noncomputable def cf (Γ : Finset V → Set (Finset U)) (s : Finset V) : Finset U →₀ ℤ :=
  if s = ∅ then δ[∅] else
    Classical.epsilon fun d : Finset U →₀ ℤ => d ∈ Sn (Γ s) s.card ∧ bdy U d = ∑ v ∈ s.attach, F1.sign s v.1 • cf Γ (s.erase v.1)
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem v.2

/-- a monotone family of acyclic carriers carries a chain map -/
theorem carrier {K : Set (Finset V)} (hK : Dn K) (Γ : Finset V → Set (Finset U)) (hm : ∀ s ∈ K, ∀ t, t ⊆ s → t.Nonempty → Γ t ⊆ Γ s)
    (he : ∀ s ∈ K, s.Nonempty → ∅ ∈ Γ s) (ha : ∀ s ∈ K, s.Nonempty → Acy (Γ s)) :
    ∃ F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ), F δ[∅] = δ[∅] ∧ (∀ s ∈ K, s.Nonempty → F δ[s] ∈ Sn (Γ s) s.card) ∧
      ∀ s ∈ K, bdy U (F δ[s]) = F (bdy V δ[s]) := by
  classical
  let F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ) := Finsupp.linearCombination ℤ (cf Γ)
  have hF : ∀ s, F δ[s] = cf Γ s := fun s => by
    change Finsupp.linearCombination ℤ _ _ = _
    rw [Finsupp.linearCombination_single, one_smul]
  have h0 : F δ[∅] = δ[∅] := by rw [hF, cf, if_pos rfl]
  have main : ∀ n : ℕ, ∀ s ∈ K, s.card = n → (s.Nonempty → F δ[s] ∈ Sn (Γ s) s.card) ∧ bdy U (F δ[s]) = F (bdy V δ[s]) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs hn
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun h => absurd h Finset.not_nonempty_empty, by rw [h0, bdy_empty, bdy_empty, map_zero]⟩
      have hsum : F (bdy V δ[s]) = ∑ v ∈ s.attach, F1.sign s v.1 • cf Γ (s.erase v.1) := by
        rw [bdy_single, map_sum, Finset.sum_attach s fun v => F1.sign s v • cf Γ (s.erase v)]
        exact Finset.sum_congr rfl fun v _ => by rw [map_smul, hF]
      obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by have := hne.card_pos; omega⟩
      have hc : F (bdy V δ[s]) ∈ Sn (Γ s) k := by
        rw [bdy_single, map_sum]
        refine Submodule.sum_mem _ fun v hv => ?_
        rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        have hcard : (s.erase v).card = k := by rw [Finset.card_erase_of_mem hv, hk]; rfl
        rcases (s.erase v).eq_empty_or_nonempty with h | h
        · rw [h] at hcard ⊢
          rw [h0, ← hcard]
          have := single_Sn (he s hs hne)
          simpa using this
        · have h1 := (ih _ (by rw [← hn]; exact Finset.card_erase_lt_of_mem hv) (s.erase v) (hK s hs _ (Finset.erase_subset _ _)) rfl).1 h
          rw [hcard] at h1
          exact Sn_mono (hm s hs _ (Finset.erase_subset _ _) h) k h1
      have hz : bdy U (F (bdy V δ[s])) = 0 := by
        have h1 : bdy U (F (bdy V δ[s])) = F (bdy V (bdy V δ[s])) := by
          rw [bdy_single, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [map_smul, map_smul, map_smul, map_smul,
            (ih _ (by rw [← hn]; exact Finset.card_erase_lt_of_mem hv) (s.erase v) (hK s hs _ (Finset.erase_subset _ _)) rfl).2]
        rw [h1, bdy_bdy, map_zero]
      obtain ⟨d, hd1, hd2⟩ := ha s hs hne k _ hc hz
      have hex : ∃ d : Finset U →₀ ℤ, d ∈ Sn (Γ s) s.card ∧ bdy U d = ∑ v ∈ s.attach, F1.sign s v.1 • cf Γ (s.erase v.1) := ⟨d, by rw [hk]; exact hd1, by rw [hd2, hsum]⟩
      have hsp := Classical.epsilon_spec hex
      have hcf : F δ[s] = Classical.epsilon fun d : Finset U →₀ ℤ => d ∈ Sn (Γ s) s.card ∧ bdy U d = ∑ v ∈ s.attach, F1.sign s v.1 • cf Γ (s.erase v.1) := by
        rw [hF, cf, if_neg hne.ne_empty]
      rw [← hcf] at hsp
      exact ⟨fun _ => hsp.1, by rw [hsp.2, hsum]⟩
  exact ⟨F, h0, fun s hs hne => (main _ s hs rfl).1 hne, fun s hs => (main _ s hs rfl).2⟩

/-- a chain map of a complex to itself that is carried by the simplices is the identity -/
theorem carried_id {K : Set (Finset V)} (hK : Dn K) (F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset V →₀ ℤ)) (h0 : F δ[∅] = δ[∅])
    (h1 : ∀ s ∈ K, s.Nonempty → F δ[s] ∈ Sn {t | t ⊆ s} s.card) (h2 : ∀ s ∈ K, bdy V (F δ[s]) = F (bdy V δ[s])) : ∀ s ∈ K, F δ[s] = δ[s] := by
  classical
  have main : ∀ n : ℕ, ∀ s ∈ K, s.card = n → F δ[s] = δ[s] := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs hn
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact h0
      have h3 : F δ[s] = (F δ[s] s) • δ[s] := by
        ext t
        rw [Finsupp.smul_apply]
        by_cases ht : t = s
        · rw [ht, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        · rw [Finsupp.single_eq_of_ne ht, smul_zero]
          by_contra h
          obtain ⟨h4, h5⟩ := mem_Sn.1 (h1 s hs hne) t h
          exact ht (Finset.eq_of_subset_of_card_le h4 h5.ge)
      have h4 : F (bdy V δ[s]) = bdy V δ[s] := by
        rw [bdy_single, map_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [map_smul, ih _ (by rw [← hn]; exact Finset.card_erase_lt_of_mem hv) (s.erase v) (hK s hs _ (Finset.erase_subset _ _)) rfl]
      have h5 := h2 s hs
      rw [h4, h3, map_smul] at h5
      have h6 : (F δ[s] s - 1) • bdy V δ[s] = 0 := by rw [sub_smul, h5, one_smul, sub_self]
      rw [h3, sub_eq_zero.1 (bdy_ne hne h6), one_smul]
  exact fun s hs => main _ s hs rfl

/-- the chain of a complex as a chain on all finite sets -/
noncomputable def toC (K : Finset (Finset V)) (n : ℤ) : Chains K n →ₗ[ℤ] (Finset V →₀ ℤ) :=
  ∑ s : faces K n, (Finsupp.lsingle s.1 : ℤ →ₗ[ℤ] (Finset V →₀ ℤ)) ∘ₗ LinearMap.proj s

/-- the restriction to the `n`-faces -/
noncomputable def ofC (K : Finset (Finset V)) (n : ℤ) : (Finset V →₀ ℤ) →ₗ[ℤ] Chains K n := LinearMap.pi fun s => Finsupp.lapply s.1

theorem ofC_apply (K : Finset (Finset V)) (n : ℤ) (c : Finset V →₀ ℤ) (s : faces K n) : ofC K n c s = c s.1 := rfl

theorem toC_apply (K : Finset (Finset V)) (n : ℤ) (c : Chains K n) (t : Finset V) : toC K n c t = if h : t ∈ faces K n then c ⟨t, h⟩ else 0 := by
  classical
  unfold toC
  rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
  have h1 : ∀ s : faces K n, (((Finsupp.lsingle s.1 : ℤ →ₗ[ℤ] (Finset V →₀ ℤ)) ∘ₗ LinearMap.proj s) c) t = if s.1 = t then c s else 0 := fun s => by
    change (Finsupp.single s.1 (c s)) t = _
    rw [Finsupp.single_apply]
  rw [Finset.sum_congr rfl fun s _ => h1 s]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨t, h⟩ : faces K n)]
    · rw [if_pos rfl]
    · intro s _ hne; exact if_neg fun e => hne (Subtype.ext e)
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · exact Finset.sum_eq_zero fun s _ => if_neg fun (e : s.1 = t) => h (e ▸ s.2)

theorem ofC_toC (K : Finset (Finset V)) (n : ℤ) (c : Chains K n) : ofC K n (toC K n c) = c := by
  funext s; rw [ofC_apply, toC_apply, dif_pos s.2]

theorem mem_faces {K : Finset (Finset V)} {n : ℤ} {s : Finset V} : s ∈ faces K n ↔ s ∈ K ∧ (s.card : ℤ) = n + 1 := Finset.mem_filter

/-- chains on the `n`-faces -/
noncomputable def Fn (K : Finset (Finset V)) (n : ℤ) : Submodule ℤ (Finset V →₀ ℤ) := Finsupp.supported ℤ ℤ {s | s ∈ faces K n}

theorem mem_Fn {K : Finset (Finset V)} {n : ℤ} {c : Finset V →₀ ℤ} : c ∈ Fn K n ↔ ∀ s, c s ≠ 0 → s ∈ faces K n := by
  unfold Fn; rw [Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hs)), fun h s hs => h s (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hs))⟩

theorem toC_mem (K : Finset (Finset V)) (n : ℤ) (c : Chains K n) : toC K n c ∈ Fn K n := mem_Fn.2 fun s hs => by
  by_contra h; rw [toC_apply, dif_neg h] at hs; exact hs rfl

theorem toC_ofC {K : Finset (Finset V)} {n : ℤ} {c : Finset V →₀ ℤ} (hc : c ∈ Fn K n) : toC K n (ofC K n c) = c := by
  ext t
  rw [toC_apply]
  split_ifs with h
  · rfl
  · by_contra h'; exact h (mem_Fn.1 hc t (Ne.symm h'))

/-- the boundary of the complex is the boundary of the chains -/
theorem ofC_bdy (K : Finset (Finset V)) (m n : ℤ) (c : Chains K m) : ofC K n (bdy V (toC K m c)) = bd K m n c := by
  classical
  funext t
  rw [ofC_apply]
  have h1 : toC K m c = ∑ s : faces K m, c s • δ[s.1] := by
    unfold toC
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    change Finsupp.single s.1 (c s) = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_sum, Finsupp.finsetSum_apply]
  change _ = (bdMatrix K m n).mulVec c t
  unfold Matrix.mulVec dotProduct bdMatrix
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, Finsupp.smul_apply, bdy_single, Finsupp.finsetSum_apply, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp

theorem bdy_Fn {K : Finset (Finset V)} (hK : IsComplex K) (n : ℤ) {c : Finset V →₀ ℤ} (hc : c ∈ Fn K (n + 1)) : bdy V c ∈ Fn K n := by
  have h1 : Fn K (n + 1) ≤ (Fn K n).comap (bdy V) := by
    unfold Fn
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨h2, h3⟩ := mem_faces.1 hs
    change bdy V δ[s] ∈ Finsupp.supported ℤ ℤ {s : Finset V | s ∈ faces K n}
    rw [bdy_single]
    refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
    have h5 : s.erase v ∈ {s : Finset V | s ∈ faces K n} := by
      refine mem_faces.2 ⟨hK.2 s h2 _ (Finset.erase_subset _ _), ?_⟩
      have := Finset.card_erase_add_one hv
      push_cast [← this] at h3
      linarith
    exact Finsupp.single_mem_supported ℤ (1 : ℤ) h5
  exact h1 hc

theorem toC_bd {K : Finset (Finset V)} (hK : IsComplex K) (n : ℤ) (c : Chains K (n + 1)) : toC K n (bd K (n + 1) n c) = bdy V (toC K (n + 1) c) := by
  rw [← ofC_bdy, toC_ofC (bdy_Fn hK n (toC_mem K (n + 1) c))]

/-- a graded chain map from `K` to `L` -/
structure CMap (K : Finset (Finset V)) (L : Finset (Finset U)) (F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ)) : Prop where
  sp : ∀ s ∈ K, F δ[s] ∈ Sn {t | t ∈ L} s.card
  comm : ∀ s ∈ K, bdy U (F δ[s]) = F (bdy V δ[s])

theorem CMap.map_Fn {K : Finset (Finset V)} {L : Finset (Finset U)} {F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ)} (h : CMap K L F) (n : ℤ)
    {c : Finset V →₀ ℤ} (hc : c ∈ Fn K n) : F c ∈ Fn L n ∧ bdy U (F c) = F (bdy V c) := by
  have h1 : Fn K n ≤ (Fn L n).comap F ⊓ LinearMap.ker (bdy U ∘ₗ F - F ∘ₗ bdy V) := by
    unfold Fn
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨h2, h3⟩ := mem_faces.1 hs
    refine ⟨?_, ?_⟩
    · refine mem_Fn.2 fun t ht => ?_
      obtain ⟨h4, h5⟩ := mem_Sn.1 (h.sp s h2) t ht
      exact mem_faces.2 ⟨h4, by rw [h5]; exact h3⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, h.comm s h2, sub_self]
  obtain ⟨h2, h3⟩ := h1 hc
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h3
  exact ⟨h2, h3⟩

/-- the map on chains -/
noncomputable def chm (K : Finset (Finset V)) (L : Finset (Finset U)) (F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ)) (n : ℤ) : Chains K n →ₗ[ℤ] Chains L n :=
  ofC L n ∘ₗ F ∘ₗ toC K n

theorem chm_bd {K : Finset (Finset V)} {L : Finset (Finset U)} {F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ)} (h : CMap K L F) (hK : IsComplex K) (n : ℤ)
    (c : Chains K (n + 1)) : bd L (n + 1) n (chm K L F (n + 1) c) = chm K L F n (bd K (n + 1) n c) := by
  obtain ⟨h1, h2⟩ := h.map_Fn (n + 1) (toC_mem K (n + 1) c)
  change bd L (n + 1) n (ofC L (n + 1) (F (toC K (n + 1) c))) = ofC L n (F (toC K n (bd K (n + 1) n c)))
  rw [toC_bd hK, ← h2, ← ofC_bdy, toC_ofC h1]

theorem chm_ker {K : Finset (Finset V)} {L : Finset (Finset U)} {F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ)} (h : CMap K L F) (hK : IsComplex K) (n : ℤ) :
    ∀ c ∈ LinearMap.ker (bd K n (n - 1)), chm K L F n c ∈ LinearMap.ker (bd L n (n - 1)) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by ring⟩
  have h1 := chm_bd h hK k c
  rw [add_sub_cancel_right] at hc ⊢
  rw [h1, hc, map_zero]

/-- the map on homology -/
noncomputable def hmap {K : Finset (Finset V)} {L : Finset (Finset U)} {F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ)} (h : CMap K L F) (hK : IsComplex K) (n : ℤ) :
    homology K n →ₗ[ℤ] homology L n :=
  Submodule.mapQ _ _ ((chm K L F n).restrict (chm_ker h hK n)) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨chm K L F (n + 1) y, ?_⟩
    rw [chm_bd h hK, hy]; rfl)

/-- **a retraction of chains gives a retraction in homology** -/
theorem retract_hom {K : Finset (Finset V)} {L : Finset (Finset U)} (hK : IsComplex K) (hL : IsComplex L) {F : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset U →₀ ℤ)}
    {G : (Finset U →₀ ℤ) →ₗ[ℤ] (Finset V →₀ ℤ)} (hF : CMap K L F) (hG : CMap L K G) (hGF : ∀ s ∈ K, G (F δ[s]) = δ[s]) (n : ℤ) :
    hmap hG hL n ∘ₗ hmap hF hK n = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  obtain ⟨x, hx⟩ := x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  refine Subtype.ext ?_
  change ofC K n (G (toC L n (ofC L n (F (toC K n x))))) = x
  rw [toC_ofC (hF.map_Fn n (toC_mem K n x)).1]
  have h1 : Fn K n ≤ LinearMap.ker (G ∘ₗ F - LinearMap.id) := by
    unfold Fn
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, hGF s (mem_faces.1 hs).1, LinearMap.id_apply, sub_self]
  have h2 := h1 (toC_mem K n x)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero, LinearMap.id_apply] at h2
  rw [h2, ofC_toC]

end Chains

end CMDOWN

namespace CMDOWN

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Cone
variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- the finite sets of points of `X` on which no functional of `A` takes both signs -/
def Dc (A : Finset (P →ₗ[ℝ] ℝ)) (X : Set P) : Set (Finset P) := {T | (∀ x ∈ T, x ∈ X) ∧ ∀ h ∈ A, (∀ x ∈ T, 0 ≤ h x) ∨ ∀ x ∈ T, h x ≤ 0}

/-- closed under sums and positive multiples -/
def CC (X : Set P) : Prop := (∀ x ∈ X, ∀ y ∈ X, x + y ∈ X) ∧ ∀ x ∈ X, ∀ r : ℝ, 0 < r → r • x ∈ X

theorem Dc_mono (A : Finset (P →ₗ[ℝ] ℝ)) {X Y : Set P} (h : X ⊆ Y) : Dc A X ⊆ Dc A Y := fun _ hT => ⟨fun x hx => h (hT.1 x hx), hT.2⟩

theorem Dc_dn' {A : Finset (P →ₗ[ℝ] ℝ)} {X : Set P} {T T' : Finset P} (hT : T ∈ Dc A X) (ht : T' ⊆ T) : T' ∈ Dc A X :=
  ⟨fun x hx => hT.1 x (ht hx), fun h hh => (hT.2 h hh).imp (fun h1 x hx => h1 x (ht hx)) fun h1 x hx => h1 x (ht hx)⟩

variable [LinearOrder P]

theorem Dc_dn (A : Finset (P →ₗ[ℝ] ℝ)) (X : Set P) : Dn (Dc A X) := fun _ hT _ ht =>
  ⟨fun x hx => hT.1 x (ht hx), fun h hh => (hT.2 h hh).imp (fun h1 x hx => h1 x (ht hx)) fun h1 x hx => h1 x (ht hx)⟩

/-- **the sample complex of a convex cone is acyclic** -/
theorem acy_Dc (A : Finset (P →ₗ[ℝ] ℝ)) {X : Set P} (hX : CC X) (hne : X.Nonempty) : Acy (Dc A X) := by
  classical
  let cut : Set P → Finset (P →ₗ[ℝ] ℝ) := fun X => A.filter fun h => (∃ x ∈ X, 0 < h x) ∧ ∃ x ∈ X, h x < 0
  have main : ∀ n : ℕ, ∀ X : Set P, CC X → X.Nonempty → (cut X).card = n → Acy (Dc A X) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X hX hne hn
      rcases (cut X).eq_empty_or_nonempty with h0 | ⟨h0, hh0⟩
      · obtain ⟨x0, hx0⟩ := hne
        refine acy_cone x0 fun T hT => ⟨fun x hx => ?_, fun h hh => ?_⟩
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hx0
          · exact hT.1 x hx
        · have hsub : ∀ x ∈ insert x0 T, x ∈ X := fun x hx => by
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hx0
            · exact hT.1 x hx
          by_cases h1 : ∃ x ∈ X, 0 < h x
          · left
            intro x hx
            by_contra h2
            have : h ∈ cut X := Finset.mem_filter.2 ⟨hh, h1, x, hsub x hx, not_le.1 h2⟩
            rw [h0] at this
            exact Finset.notMem_empty _ this
          · right
            intro x hx
            by_contra h2
            exact h1 ⟨x, hsub x hx, not_le.1 h2⟩
      · obtain ⟨hA, ⟨a, ha, ha0⟩, ⟨b, hb, hb0⟩⟩ := Finset.mem_filter.1 hh0
        have small : ∀ X' : Set P, X' ⊆ X → ¬ ((∃ x ∈ X', 0 < h0 x) ∧ ∃ x ∈ X', h0 x < 0) → (cut X').card < n := by
          intro X' hs hno
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun h hh => ?_) |>.2 ⟨h0, hh0, fun h => hno (Finset.mem_filter.1 h).2⟩)
          obtain ⟨h1, ⟨x, hx, hx0⟩, ⟨y, hy, hy0⟩⟩ := Finset.mem_filter.1 hh
          exact Finset.mem_filter.2 ⟨h1, ⟨x, hs hx, hx0⟩, ⟨y, hs hy, hy0⟩⟩
        let Xp : Set P := {x | x ∈ X ∧ 0 ≤ h0 x}
        let Xm : Set P := {x | x ∈ X ∧ h0 x ≤ 0}
        let Xz : Set P := {x | x ∈ X ∧ h0 x = 0}
        have e1 : Dc A X = Dc A Xp ∪ Dc A Xm := by
          ext T
          constructor
          · intro hT
            rcases hT.2 h0 hA with h | h
            · exact Or.inl ⟨fun x hx => ⟨hT.1 x hx, h x hx⟩, hT.2⟩
            · exact Or.inr ⟨fun x hx => ⟨hT.1 x hx, h x hx⟩, hT.2⟩
          · rintro (h | h)
            · exact ⟨fun x hx => (h.1 x hx).1, h.2⟩
            · exact ⟨fun x hx => (h.1 x hx).1, h.2⟩
        have e2 : Dc A Xp ∩ Dc A Xm = Dc A Xz := by
          ext T
          constructor
          · rintro ⟨h, h'⟩
            exact ⟨fun x hx => ⟨(h.1 x hx).1, le_antisymm (h'.1 x hx).2 (h.1 x hx).2⟩, h.2⟩
          · intro h
            exact ⟨⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.ge⟩, h.2⟩, ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.le⟩, h.2⟩⟩
        have cp : Acy (Dc A Xp) := ih _ (small Xp (fun x hx => hx.1) fun h => by
            obtain ⟨-, x, hx, hx0⟩ := h; exact absurd hx.2 (not_le.2 hx0)) Xp
          ⟨fun x hx y hy => ⟨hX.1 x hx.1 y hy.1, by rw [map_add]; exact add_nonneg hx.2 hy.2⟩,
            fun x hx r hr => ⟨hX.2 x hx.1 r hr, by rw [map_smul]; exact mul_nonneg hr.le hx.2⟩⟩ ⟨a, ha, ha0.le⟩ rfl
        have cm : Acy (Dc A Xm) := ih _ (small Xm (fun x hx => hx.1) fun h => by
            obtain ⟨⟨x, hx, hx0⟩, -⟩ := h; exact absurd hx.2 (not_le.2 hx0)) Xm
          ⟨fun x hx y hy => ⟨hX.1 x hx.1 y hy.1, by rw [map_add]; exact add_nonpos hx.2 hy.2⟩,
            fun x hx r hr => ⟨hX.2 x hx.1 r hr, by rw [map_smul]; exact mul_nonpos_of_nonneg_of_nonpos hr.le hx.2⟩⟩ ⟨b, hb, hb0.le⟩ rfl
        have cz : Acy (Dc A Xz) := ih _ (small Xz (fun x hx => hx.1) fun h => by
            obtain ⟨⟨x, hx, hx0⟩, -⟩ := h; exact absurd hx.2 hx0.ne') Xz
          ⟨fun x hx y hy => ⟨hX.1 x hx.1 y hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩,
            fun x hx r hr => ⟨hX.2 x hx.1 r hr, by rw [map_smul, hx.2, smul_zero]⟩⟩
          ⟨(-h0 b) • a + h0 a • b, hX.1 _ (hX.2 a ha _ (neg_pos.2 hb0)) _ (hX.2 b hb _ ha0), by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring⟩ rfl
        rw [e1]
        exact acy_union (Dc_dn A Xp) (Dc_dn A Xm) cp cm (by rw [e2]; exact cz)
  exact main _ X hX hne rfl

end Cone

section Sep
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- finitely many functionals decide the closed cone of an independent family, up to a specialization of signs -/
theorem sep {V : Type*} (t : Finset V) (w : V → E) (hi : ∀ c : V → ℝ, ∑ v ∈ t, c v • w v = 0 → ∀ v ∈ t, c v = 0) :
    ∃ A : Finset (E →ₗ[ℝ] ℝ), ∀ x y : E, (∀ h ∈ A, (0 < h x → 0 < h y) ∧ (h x < 0 → h y < 0)) →
      (∃ c : V → ℝ, (∀ v ∈ t, 0 ≤ c v) ∧ y = ∑ v ∈ t, c v • w v) → ∃ c : V → ℝ, (∀ v ∈ t, 0 ≤ c v) ∧ x = ∑ v ∈ t, c v • w v := by
  classical
  let Φ : (t → ℝ) →ₗ[ℝ] E := ∑ v : t, (LinearMap.toSpanSingleton ℝ E (w v)) ∘ₗ LinearMap.proj v
  have hΦ : ∀ c, Φ c = ∑ v : t, c v • w v := fun c => by
    change (∑ v : t, (LinearMap.toSpanSingleton ℝ E (w v)) ∘ₗ LinearMap.proj v) c = _
    rw [LinearMap.sum_apply]; rfl
  have hΦ' : ∀ c : V → ℝ, Φ (fun v : t => c v) = ∑ v ∈ t, c v • w v := fun c => by
    rw [hΦ]; exact Finset.sum_coe_sort t fun v => c v • w v
  have hinj : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    let c' : V → ℝ := fun v => if h : v ∈ t then c ⟨v, h⟩ else 0
    have hcc : (fun v : t => c' v) = c := by
      funext v; exact dif_pos v.2
    have h1 := hi c' (by rw [← hΦ', hcc, hc])
    funext v
    rw [← hcc]; exact h1 v v.2
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Φ hinj
  have hg' : ∀ c, g (Φ c) = c := fun c => LinearMap.congr_fun hg c
  let b := Module.finBasis ℝ E
  let R : E →ₗ[ℝ] E := LinearMap.id - Φ ∘ₗ g
  refine ⟨(Finset.univ.image fun v : t => (LinearMap.proj v : (t → ℝ) →ₗ[ℝ] ℝ) ∘ₗ g) ∪ Finset.univ.image fun i => (b.coord i) ∘ₗ R, ?_⟩
  rintro x y hs ⟨c, hc, hy⟩
  have hgy : g y = fun v : t => c v := by rw [hy, ← hΦ', hg']
  have hRy : R y = 0 := by
    change y - Φ (g y) = 0
    rw [hgy, hΦ', ← hy, sub_self]
  have hRx : R x = 0 := by
    refine b.ext_elem fun i => ?_
    obtain ⟨h1, h2⟩ := hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    change (0 < b.repr (R x) i → 0 < b.repr (R y) i) at h1
    change (b.repr (R x) i < 0 → b.repr (R y) i < 0) at h2
    rw [hRy] at h1 h2
    simp only [map_zero, Finsupp.zero_apply, lt_irrefl, imp_false, not_lt] at h1 h2 ⊢
    exact le_antisymm h1 h2
  refine ⟨fun v => if h : v ∈ t then g x ⟨v, h⟩ else 0, fun v hv => ?_, ?_⟩
  · dsimp only
    rw [dif_pos hv]
    obtain ⟨-, h2⟩ := hs _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨v, hv⟩ : t))))
    change (g x ⟨v, hv⟩ < 0 → g y ⟨v, hv⟩ < 0) at h2
    by_contra h3
    have h4 := h2 (not_le.1 h3)
    rw [hgy] at h4
    exact absurd (hc v hv) (not_le.2 h4)
  · rw [← hΦ']
    have h1 : (fun v : t => (fun v => if h : v ∈ t then g x ⟨v, h⟩ else 0) (v : V)) = g x := by
      funext v; exact dif_pos v.2
    rw [h1]
    exact sub_eq_zero.1 hRx

end Sep

section Abstract
variable {U V E : Type*} [LinearOrder U] [LinearOrder V] [AddCommGroup E] [Module ℝ E]

/-- `ι` embeds the complex `K` in the complex `L`; `p` gives a vector for each vertex of `L`; `F s t` says that the face `t` of `K` lives on the face `s` of `L`.
The vectors of a face of `L` are independent; each positive combination of the vectors of a face `s` of `L` lies in the open cone of exactly one face `t` of `K` that lives on `s`. -/
structure RD (L : Finset (Finset U)) (K : Finset (Finset V)) (ι : V → U) (p : U → E) (F : Finset U → Finset V → Prop) : Prop where
  hL : IsComplex L
  hK : IsComplex K
  inj : ∀ a b, {a} ∈ K → {b} ∈ K → ι a = ι b → a = b
  mem : ∀ s t, F s t → t ∈ K
  down : ∀ s t t', F s t → t' ⊆ t → F s t'
  mono : ∀ s s' t, s' ∈ L → s ⊆ s' → F s t → F s' t
  emb : ∀ t ∈ K, t.image ι ∈ L ∧ F (t.image ι) t
  ind : ∀ s ∈ L, ∀ c : U → ℝ, ∑ u ∈ s, c u • p u = 0 → ∀ u ∈ s, c u = 0
  uniq : ∀ s ∈ L, ∀ t t', F s t → F s t' → ∀ c c' : V → ℝ, (∀ v ∈ t, 0 < c v) → (∀ v ∈ t', 0 < c' v) → ∑ v ∈ t, c v • p (ι v) = ∑ v ∈ t', c' v • p (ι v) → t = t'
  ex : ∀ s ∈ L, ∀ c : U → ℝ, (∀ u ∈ s, 0 < c u) → ∃ t, F s t ∧ ∃ d : V → ℝ, (∀ v ∈ t, 0 < d v) ∧ ∑ u ∈ s, c u • p u = ∑ v ∈ t, d v • p (ι v)

variable {L : Finset (Finset U)} {K : Finset (Finset V)} {ι : V → U} {p : U → E} {F : Finset U → Finset V → Prop}

/-- the vector of a chain of coordinates -/
noncomputable def Pm (L : Finset (Finset U)) (p : U → E) : (U → ℝ) →ₗ[ℝ] E := ∑ u ∈ L.biUnion id, (LinearMap.toSpanSingleton ℝ E (p u)) ∘ₗ LinearMap.proj u

theorem Pm_apply (y : U → ℝ) : Pm L p y = ∑ u ∈ L.biUnion id, y u • p u := by
  unfold Pm; rw [LinearMap.sum_apply]; rfl

theorem Pm_on {s : Finset U} (hs : s ∈ L) {y : U → ℝ} (hy : ∀ u, u ∉ s → y u = 0) : Pm L p y = ∑ u ∈ s, y u • p u := by
  rw [Pm_apply]
  exact (Finset.sum_subset (fun u hu => Finset.mem_biUnion.2 ⟨s, hs, hu⟩) fun u _ hu => by rw [hy u hu, zero_smul]).symm

/-- `t` is the carrier of the point `y` in the faces that live on `s` -/
def Car (L : Finset (Finset U)) (ι : V → U) (p : U → E) (F : Finset U → Finset V → Prop) (y : U → ℝ) (s : Finset U) (t : Finset V) : Prop :=
  F s t ∧ ∃ d : V → ℝ, (∀ v ∈ t, 0 < d v) ∧ Pm L p y = ∑ v ∈ t, d v • p (ι v)

theorem link_cx {V : Type*} [LinearOrder V] {K : Finset (Finset V)} (hK : IsComplex K) {s : Finset V} (hs : s ∈ K) : IsComplex (link K s) := by
  refine ⟨Finset.mem_filter.2 ⟨hK.1, Finset.disjoint_empty_left s, by rwa [Finset.empty_union]⟩, fun t ht t' h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
  exact Finset.mem_filter.2 ⟨hK.2 t h1 t' h, Finset.disjoint_of_subset_left h h2, hK.2 _ h3 _ (Finset.union_subset_union_left h)⟩

theorem mem_link {V : Type*} [LinearOrder V] {K : Finset (Finset V)} {s t : Finset V} : t ∈ link K s ↔ t ∈ K ∧ Disjoint t s ∧ t ∪ s ∈ K := Finset.mem_filter

namespace RD
variable (h : RD L K ι p F)
include h

theorem injOn {t : Finset V} (ht : t ∈ K) : ∀ a ∈ t, ∀ b ∈ t, ι a = ι b → a = b := fun a ha b hb he =>
  h.inj a b (h.hK.2 t ht _ (Finset.singleton_subset_iff.2 ha)) (h.hK.2 t ht _ (Finset.singleton_subset_iff.2 hb)) he

theorem lift {t : Finset V} (ht : t ∈ K) (d : V → ℝ) : ∃ d' : U → ℝ, (∀ v ∈ t, d' (ι v) = d v) ∧ ∀ u, u ∉ t.image ι → d' u = 0 := by
  classical
  refine ⟨fun u => if hu : ∃ v ∈ t, ι v = u then d hu.choose else 0, fun v hv => ?_, fun u hu => ?_⟩
  · have hu : ∃ v' ∈ t, ι v' = ι v := ⟨v, hv, rfl⟩
    dsimp only
    rw [dif_pos hu, h.injOn ht _ hu.choose_spec.1 v hv hu.choose_spec.2]
  · exact dif_neg fun ⟨v, hv, e⟩ => hu (Finset.mem_image.2 ⟨v, hv, e⟩)

theorem sum_ι {t : Finset V} (ht : t ∈ K) (y : U → ℝ) : ∑ u ∈ t.image ι, y u • p u = ∑ v ∈ t, y (ι v) • p (ι v) :=
  Finset.sum_image fun a ha b hb e => h.injOn ht a ha b hb e

theorem ind_t {t : Finset V} (ht : t ∈ K) (c : V → ℝ) (hc : ∑ v ∈ t, c v • p (ι v) = 0) : ∀ v ∈ t, c v = 0 := by
  obtain ⟨c', h1, -⟩ := h.lift ht c
  intro v hv
  rw [← h1 v hv]
  refine h.ind _ (h.emb t ht).1 c' ?_ _ (Finset.mem_image_of_mem _ hv)
  rw [h.sum_ι ht, ← hc]
  exact Finset.sum_congr rfl fun v hv => by rw [h1 v hv]

theorem car_ex {s : Finset U} (hs : s ∈ L) {y : U → ℝ} (h0 : ∀ u, 0 ≤ y u) (hy : ∀ u, u ∉ s → y u = 0) : ∃ t, Car L ι p F y s t := by
  classical
  have hs' : s.filter (fun u => 0 < y u) ∈ L := h.hL.2 s hs _ (Finset.filter_subset _ _)
  obtain ⟨t, h1, d, h2, h3⟩ := h.ex _ hs' y fun u hu => (Finset.mem_filter.1 hu).2
  refine ⟨t, h.mono _ _ t hs (Finset.filter_subset _ _) h1, d, h2, ?_⟩
  rw [← h3]
  refine Pm_on hs' fun u hu => ?_
  by_contra hne
  exact hu (Finset.mem_filter.2 ⟨by by_contra h'; exact hne (hy u h'), lt_of_le_of_ne (h0 u) (Ne.symm hne)⟩)

theorem car_uniq {s : Finset U} (hs : s ∈ L) {y : U → ℝ} {t t' : Finset V} (h1 : Car L ι p F y s t) (h2 : Car L ι p F y s t') : t = t' := by
  obtain ⟨a1, d, a2, a3⟩ := h1
  obtain ⟨b1, d', b2, b3⟩ := h2
  exact h.uniq s hs t t' a1 b1 d d' a2 b2 (by rw [← a3, ← b3])

theorem car_mono' {s s' : Finset U} (hs : s' ∈ L) (hss : s ⊆ s') {y : U → ℝ} {t : Finset V} (h1 : Car L ι p F y s t) : Car L ι p F y s' t :=
  ⟨h.mono s s' t hs hss h1.1, h1.2⟩

theorem car_indep {s s' : Finset U} (hs : s ∈ L) (hs' : s' ∈ L) {y : U → ℝ} (h0 : ∀ u, 0 ≤ y u) (hy : ∀ u, u ∉ s → y u = 0) (hy' : ∀ u, u ∉ s' → y u = 0)
    {t t' : Finset V} (h1 : Car L ι p F y s t) (h2 : Car L ι p F y s' t') : t = t' := by
  obtain ⟨t0, h3⟩ := h.car_ex (h.hL.2 s hs (s ∩ s') Finset.inter_subset_left) h0 fun u hu => by
    by_cases hu1 : u ∈ s
    · exact hy' u fun hu2 => hu (Finset.mem_inter.2 ⟨hu1, hu2⟩)
    · exact hy u hu1
  rw [h.car_uniq hs h1 (h.car_mono' hs Finset.inter_subset_left h3), h.car_uniq hs' h2 (h.car_mono' hs' Finset.inter_subset_right h3)]

/-- the carrier of a point of `K` -/
theorem car_ι {t : Finset V} (ht : t ∈ K) {y : U → ℝ} (h0 : ∀ u, 0 ≤ y u) (hy : ∀ u, u ∉ t.image ι → y u = 0) :
    Car L ι p F y (t.image ι) (t.filter fun v => 0 < y (ι v)) := by
  classical
  obtain ⟨h1, h2⟩ := h.emb t ht
  refine ⟨h.down _ _ _ h2 (Finset.filter_subset _ _), fun v => y (ι v), fun v hv => (Finset.mem_filter.1 hv).2, ?_⟩
  rw [Pm_on h1 hy, h.sum_ι ht]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun v hv hv' => ?_).symm
  have : y (ι v) = 0 := le_antisymm (not_lt.1 fun h' => hv' (Finset.mem_filter.2 ⟨hv, h'⟩)) (h0 _)
  rw [this, zero_smul]

variable [FiniteDimensional ℝ E]

/-- finitely many functionals control the carriers -/
theorem sepAll : ∃ A : Finset (E →ₗ[ℝ] ℝ), ∀ s ∈ L, ∀ y y' : U → ℝ, ∀ t t', Car L ι p F y s t → Car L ι p F y' s t' →
    (∀ g ∈ A, (0 < g (Pm L p y) → 0 < g (Pm L p y')) ∧ (g (Pm L p y) < 0 → g (Pm L p y') < 0)) → t ⊆ t' := by
  classical
  have h1 : ∀ t : Finset V, ∃ A : Finset (E →ₗ[ℝ] ℝ), t ∈ K → ∀ x y : E, (∀ h ∈ A, (0 < h x → 0 < h y) ∧ (h x < 0 → h y < 0)) →
      (∃ c : V → ℝ, (∀ v ∈ t, 0 ≤ c v) ∧ y = ∑ v ∈ t, c v • p (ι v)) → ∃ c : V → ℝ, (∀ v ∈ t, 0 ≤ c v) ∧ x = ∑ v ∈ t, c v • p (ι v) := by
    intro t
    by_cases ht : t ∈ K
    · obtain ⟨A, hA⟩ := sep t (fun v => p (ι v)) (h.ind_t ht)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h' => absurd h' ht⟩
  choose A hA using h1
  refine ⟨K.biUnion A, fun s hs y y' t t' c c' hg => ?_⟩
  have ht' := h.mem s t' c'.1
  obtain ⟨d, d1, d2⟩ := c'.2
  obtain ⟨e, e1, e2⟩ := hA t' ht' (Pm L p y) (Pm L p y') (fun g hgA => hg g (Finset.mem_biUnion.2 ⟨t', ht', hgA⟩)) ⟨d, fun v hv => (d1 v hv).le, d2⟩
  have h2 : Car L ι p F y s (t'.filter fun v => 0 < e v) := by
    refine ⟨h.down _ _ _ c'.1 (Finset.filter_subset _ _), e, fun v hv => (Finset.mem_filter.1 hv).2, e2.trans ?_⟩
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun v hv hv' => ?_).symm
    have : e v = 0 := le_antisymm (not_lt.1 fun h' => hv' (Finset.mem_filter.2 ⟨hv, h'⟩)) (e1 v hv)
    rw [this, zero_smul]
  rw [h.car_uniq hs c h2]
  exact Finset.filter_subset _ _

end RD

/-- the nonzero nonnegative coordinates supported on `s` -/
def Xs (s : Finset U) : Set (U → ℝ) := {z | (∀ u, 0 ≤ z u) ∧ (∀ u, u ∉ s → z u = 0) ∧ ∃ u, 0 < z u}

theorem Xs_cc (s : Finset U) : CC (Xs s) := by
  refine ⟨fun x hx y hy => ⟨fun u => add_nonneg (hx.1 u) (hy.1 u), fun u hu => ?_, ?_⟩, fun x hx r hr => ⟨fun u => mul_nonneg hr.le (hx.1 u), fun u hu => ?_, ?_⟩⟩
  · rw [Pi.add_apply, hx.2.1 u hu, hy.2.1 u hu, add_zero]
  · obtain ⟨u, hu⟩ := hx.2.2
    exact ⟨u, add_pos_of_pos_of_nonneg hu (hy.1 u)⟩
  · rw [Pi.smul_apply, hx.2.1 u hu, smul_zero]
  · obtain ⟨u, hu⟩ := hx.2.2
    exact ⟨u, mul_pos hr hu⟩

theorem Xs_ne {s : Finset U} (hs : s.Nonempty) : (Xs s).Nonempty := by
  classical
  obtain ⟨u, hu⟩ := hs
  exact ⟨fun u => if u ∈ s then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, fun u hu => if_neg hu, u, by dsimp only; rw [if_pos hu]; norm_num⟩

theorem Xs_mono {s s' : Finset U} (hs : s ⊆ s') : Xs s ⊆ Xs s' := fun _ hz => ⟨hz.1, fun u hu => hz.2.1 u fun h => hu (hs h), hz.2.2⟩

theorem Xs_sum {s : Finset U} {T : Finset (U → ℝ)} (hT : ∀ z ∈ T, z ∈ Xs s) (hne : T.Nonempty) : ∑ z ∈ T, z ∈ Xs s := by
  refine ⟨fun u => ?_, fun u hu => ?_, ?_⟩
  · rw [Finset.sum_apply]; exact Finset.sum_nonneg fun z hz => (hT z hz).1 u
  · rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun z hz => (hT z hz).2.1 u hu
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨u, hu⟩ := (hT z hz).2.2
    refine ⟨u, ?_⟩
    rw [Finset.sum_apply]
    exact Finset.sum_pos' (fun z hz => (hT z hz).1 u) ⟨z, hz, hu⟩

/-- a finite set `B` of functionals and a map `c` from the samples to the faces of the link of `s1` -/
theorem RD.germ [FiniteDimensional ℝ E] (h : RD L K ι p F) {s1 : Finset V} (hs1 : s1 ∈ K) :
    ∃ (B : Finset ((U → ℝ) →ₗ[ℝ] ℝ)) (c : Finset (U → ℝ) → Finset V), ∀ s ∈ link L (s1.image ι), ∀ T ∈ Dc B (Xs s), T.Nonempty →
      (c T).Nonempty ∧ c T ∈ link K s1 ∧ (∀ T', T' ⊆ T → T'.Nonempty → c T' ⊆ c T) ∧ ∀ t1 ∈ link K s1, s = t1.image ι → c T ⊆ t1 := by
  classical
  obtain ⟨A, hA⟩ := h.sepAll
  set s0 := s1.image ι with hs0
  have hs0L : s0 ∈ L := (h.emb s1 hs1).1
  let y0 : U → ℝ := fun u => if u ∈ s0 then 1 else 0
  have y00 : ∀ u, 0 ≤ y0 u := fun u => by change 0 ≤ (if u ∈ s0 then (1 : ℝ) else 0); split_ifs <;> norm_num
  have y01 : ∀ u, u ∉ s0 → y0 u = 0 := fun u hu => if_neg hu
  set v1 := Pm L p y0 with hv1
  have car0 : ∀ s ∈ L, s0 ⊆ s → Car L ι p F y0 s s1 := by
    intro s hs hss
    have h1 := h.car_ι hs1 y00 y01
    have h2 : (s1.filter fun v => 0 < y0 (ι v)) = s1 := Finset.filter_true_of_mem fun v hv => by
      change 0 < (if ι v ∈ s0 then (1 : ℝ) else 0)
      rw [if_pos (Finset.mem_image_of_mem _ hv)]; norm_num
    rw [h2] at h1
    exact h.car_mono' hs hss h1
  let B : Finset ((U → ℝ) →ₗ[ℝ] ℝ) := (A.filter fun g => g v1 = 0).image fun g => g ∘ₗ Pm L p
  let Nn : (U → ℝ) → ℝ := fun z => 1 + ∑ g ∈ A, |g (Pm L p z)| / |g v1|
  let yy : (U → ℝ) → U → ℝ := fun z => Nn z • y0 + z
  have hN : ∀ z, 1 ≤ Nn z := fun z => le_add_of_nonneg_right (Finset.sum_nonneg fun g _ => by positivity)
  have hPy : ∀ z, Pm L p (yy z) = Nn z • v1 + Pm L p z := fun z => by
    change Pm L p (Nn z • y0 + z) = _
    rw [map_add, map_smul]
  have sg : ∀ z, ∀ g ∈ A, (0 < g v1 → 0 < g (Pm L p (yy z))) ∧ (g v1 < 0 → g (Pm L p (yy z)) < 0) := by
    intro z g hg
    have h1 : g v1 ≠ 0 → |g (Pm L p z)| < Nn z * |g v1| := by
      intro hne
      have h2 : |g (Pm L p z)| / |g v1| < Nn z := by
        have h3 := Finset.single_le_sum (f := fun g => |g (Pm L p z)| / |g v1|) (fun g _ => by positivity) hg
        have h4 : Nn z = 1 + ∑ g ∈ A, |g (Pm L p z)| / |g v1| := rfl
        linarith
      exact (div_lt_iff₀ (abs_pos.2 hne)).1 h2
    rw [hPy, map_add, map_smul, smul_eq_mul]
    constructor
    · intro h2
      have h3 := h1 h2.ne'
      rw [abs_of_pos h2] at h3
      have := neg_abs_le (g (Pm L p z))
      linarith
    · intro h2
      have h3 := h1 h2.ne
      rw [abs_of_neg h2] at h3
      have := le_abs_self (g (Pm L p z))
      linarith
  have yyn : ∀ s, ∀ z ∈ Xs s, (∀ u, 0 ≤ yy z u) ∧ ∀ u, u ∉ s ∪ s0 → yy z u = 0 := by
    intro s z hz
    refine ⟨fun u => add_nonneg (mul_nonneg (zero_le_one.trans (hN z)) (y00 u)) (hz.1 u), fun u hu => ?_⟩
    change Nn z * y0 u + z u = 0
    rw [Finset.mem_union, not_or] at hu
    rw [y01 u hu.2, hz.2.1 u hu.1, mul_zero, add_zero]
  let Cr : Finset (U → ℝ) → Finset V → Prop := fun T t => ∃ s ∈ link L s0, T ∈ Dc B (Xs s) ∧ T.Nonempty ∧ Car L ι p F (yy (∑ z ∈ T, z)) (s ∪ s0) t
  let c0 : Finset (U → ℝ) → Finset V := fun T => if hT : ∃ t, Cr T t then hT.choose else ∅
  have hc0 : ∀ s ∈ link L s0, ∀ T ∈ Dc B (Xs s), T.Nonempty → Car L ι p F (yy (∑ z ∈ T, z)) (s ∪ s0) (c0 T) := by
    intro s hs T hT hne
    obtain ⟨-, -, hsL⟩ := mem_link.1 hs
    obtain ⟨n1, n2⟩ := yyn s _ (Xs_sum hT.1 hne)
    obtain ⟨t, ht⟩ := h.car_ex hsL n1 n2
    have hex : ∃ t, Cr T t := ⟨t, s, hs, hT, hne, ht⟩
    obtain ⟨s', hs', hT', -, ht'⟩ := hex.choose_spec
    have e : c0 T = hex.choose := dif_pos hex
    rw [← e] at ht'
    obtain ⟨-, n2'⟩ := yyn s' _ (Xs_sum hT'.1 hne)
    rw [← h.car_indep hsL (mem_link.1 hs').2.2 n1 n2 n2' ht ht']
    exact ht
  refine ⟨B, fun T => c0 T \ s1, fun s hs T hT hne => ?_⟩
  obtain ⟨hsL', hdis, hsL⟩ := mem_link.1 hs
  have hcar := hc0 s hs T hT hne
  have hX := Xs_sum hT.1 hne
  have hcK := h.mem _ _ hcar.1
  have hsub : s1 ⊆ c0 T := hA _ hsL y0 _ s1 _ (car0 _ hsL Finset.subset_union_right) hcar fun g hg => sg _ g hg
  have hlk : c0 T \ s1 ∈ link K s1 := mem_link.2 ⟨h.hK.2 _ hcK _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset hsub]⟩
  refine ⟨?_, hlk, fun T' hT' hne' => ?_, fun t1 ht1 he => ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have he : c0 T = s1 := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 h0) hsub
    rw [he] at hcar
    obtain ⟨-, d, -, hd⟩ := hcar
    obtain ⟨d', d1, d2⟩ := h.lift hs1 d
    have h1 : Pm L p d' = ∑ v ∈ s1, d v • p (ι v) := by
      rw [Pm_on hs0L d2, h.sum_ι hs1]
      exact Finset.sum_congr rfl fun v hv => by rw [d1 v hv]
    have h2 : Pm L p (yy (∑ z ∈ T, z) - d') = 0 := by rw [map_sub, hd, h1, sub_self]
    obtain ⟨u, hu⟩ := hX.2.2
    have hus : u ∈ s := by
      by_contra hu'; rw [hX.2.1 u hu'] at hu; exact lt_irrefl _ hu
    have hu0 : u ∉ s0 := Finset.disjoint_left.1 hdis hus
    rw [Pm_on hsL fun u hu => by
      rw [Pi.sub_apply, (yyn s _ hX).2 u hu, d2 u fun hu' => hu (Finset.mem_union_right _ hu'), sub_zero]] at h2
    have h3 := h.ind _ hsL _ h2 u (Finset.mem_union_left _ hus)
    rw [Pi.sub_apply, d2 u hu0, sub_zero] at h3
    change Nn _ * y0 u + _ = 0 at h3
    rw [y01 u hu0, mul_zero, zero_add] at h3
    exact hu.ne' h3
  · refine Finset.sdiff_subset_sdiff ?_ (Finset.Subset.refl _)
    refine hA _ hsL _ _ _ _ (hc0 s hs T' (Dc_dn' hT hT') hne') hcar fun g hg => ?_
    obtain ⟨a1, a2⟩ := sg (∑ z ∈ T', z) g hg
    obtain ⟨b1, b2⟩ := sg (∑ z ∈ T, z) g hg
    rcases lt_trichotomy (g v1) 0 with h1 | h1 | h1
    · exact ⟨fun h2 => absurd (a2 h1) (not_lt.2 h2.le), fun _ => b2 h1⟩
    · have hB : g ∘ₗ Pm L p ∈ B := Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hg, h1⟩)
      have e : ∀ S : Finset (U → ℝ), g (Pm L p (yy (∑ z ∈ S, z))) = ∑ z ∈ S, (g ∘ₗ Pm L p) z := by
        intro S
        rw [hPy, map_add, map_smul, h1, smul_zero, zero_add, map_sum, map_sum]; rfl
      rw [e, e]
      rcases hT.2 _ hB with h2 | h2
      · exact ⟨fun h3 => h3.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hT' fun z hz _ => h2 z hz),
          fun h3 => absurd (Finset.sum_nonneg fun z hz => h2 z (hT' hz)) (not_le.2 h3)⟩
      · refine ⟨fun h3 => absurd (Finset.sum_nonpos fun z hz => h2 z (hT' hz)) (not_le.2 h3), fun h3 => lt_of_le_of_lt ?_ h3⟩
        have := Finset.sum_le_sum_of_subset_of_nonneg hT' (f := fun z => -(g ∘ₗ Pm L p) z) fun z hz _ => neg_nonneg.2 (h2 z hz)
        rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib] at this
        exact neg_le_neg_iff.1 this
    · exact ⟨fun _ => b1 h1, fun h2 => absurd (a1 h1) (not_lt.2 h2.le)⟩
  · obtain ⟨-, -, htK⟩ := mem_link.1 ht1
    have e : (t1 ∪ s1).image ι = s ∪ s0 := by rw [Finset.image_union, he]
    obtain ⟨n1, n2⟩ := yyn s _ hX
    have h1 := h.car_ι htK n1 (by rw [e]; exact n2)
    rw [e] at h1
    change c0 T \ s1 ⊆ t1
    rw [h.car_uniq hsL hcar h1]
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
    exact (Finset.mem_union.1 (Finset.mem_filter.1 hv1).1).resolve_right hv2

/-- for each face `s1` of `K` and each degree, the reduced homology of the link of `s1` in `K` is a direct summand of the
reduced homology of the link of the image of `s1` in `L`. -/
theorem RD.link_retract [FiniteDimensional ℝ E] (h : RD L K ι p F) {s1 : Finset V} (hs1 : s1 ∈ K) (n : ℤ) :
    ∃ (i : homology (link K s1) n →ₗ[ℤ] homology (link L (s1.image ι)) n) (r : homology (link L (s1.image ι)) n →ₗ[ℤ] homology (link K s1) n), r ∘ₗ i = LinearMap.id := by
  classical
  let _ : LinearOrder (U → ℝ) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨B, c, hc⟩ := h.germ hs1
  have hs0L := (h.emb s1 hs1).1
  have cxK := link_cx h.hK hs1
  have cxL := link_cx h.hL hs0L
  set K1 := link K s1 with hK1
  set L1 := link L (s1.image ι) with hL1
  have hι : ∀ t ∈ K1, t.image ι ∈ L1 := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := mem_link.1 ht
    refine mem_link.2 ⟨(h.emb t h1).1, ?_, by rw [← Finset.image_union]; exact (h.emb _ h3).1⟩
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hb, he⟩ := Finset.mem_image.1 hu'
    have := h.injOn h3 b (Finset.mem_union_right _ hb) a (Finset.mem_union_left _ ha) he
    exact Finset.disjoint_left.1 h2 ha (this ▸ hb)
  -- the subdivision into samples
  obtain ⟨S, S0, S1, S2⟩ := carrier (K := {s | s ∈ L1}) (fun s hs t ht => cxL.2 s hs t ht) (fun s => Dc B (Xs s))
    (fun s _ t ht _ => Dc_mono B (Xs_mono ht)) (fun s _ _ => ⟨fun x hx => absurd hx (Finset.notMem_empty x), fun g _ => Or.inl fun x hx => absurd hx (Finset.notMem_empty x)⟩)
    fun s _ hne => acy_Dc B (Xs_cc s) (Xs_ne hne)
  -- the samples go to the link of `s1`
  let DD : Set (Finset (U → ℝ)) := {T | T = ∅ ∨ ∃ s ∈ L1, T ∈ Dc B (Xs s)}
  obtain ⟨Ψ, P0, P1, P2⟩ := carrier (K := DD) (by
      rintro T (rfl | ⟨s, hs, hT⟩) T' hT'
      · exact Or.inl (Finset.subset_empty.1 hT')
      · exact Or.inr ⟨s, hs, Dc_dn' hT hT'⟩) (fun T => {t | t ⊆ c T}) (by
      rintro T (rfl | ⟨s, hs, hT⟩) T' hT' hne t ht
      · exact absurd (Finset.subset_empty.1 hT') hne.ne_empty
      · exact Finset.Subset.trans ht ((hc s hs T hT (hne.mono hT')).2.2.1 T' hT' hne)) (fun T _ _ => Finset.empty_subset _) (by
      rintro T (rfl | ⟨s, hs, hT⟩) hne
      · exact absurd rfl hne.ne_empty
      · exact acy_simplex (hc s hs T hT hne).1)
  -- the embedding
  obtain ⟨I, I0, I1, I2⟩ := carrier (K := {t | t ∈ K1}) (fun s hs t ht => cxK.2 s hs t ht) (fun t => {s | s ⊆ t.image ι})
    (fun s _ t ht _ x hx => Finset.Subset.trans hx (Finset.image_subset_image ht)) (fun s _ _ => Finset.empty_subset _) fun s _ hne => acy_simplex (hne.image ι)
  have hG1 : ∀ s ∈ L1, s.Nonempty → ∀ X : Set (Finset V), (∀ T ∈ Dc B (Xs s), T.Nonempty → {t | t ⊆ c T} ⊆ X) → Ψ (S (Finsupp.single s 1)) ∈ Sn X s.card := by
    intro s hs hne X hX
    refine map_Sn Ψ _ (fun T hT hn => ?_) _ (S1 s hs hne)
    have hTne : T.Nonempty := Finset.card_pos.1 (by rw [hn]; exact hne.card_pos)
    rw [← hn]
    exact Sn_mono (hX T hT hTne) _ (P1 T (Or.inr ⟨s, hs, hT⟩) hTne)
  have hG : CMap L1 K1 (Ψ ∘ₗ S) := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rcases s.eq_empty_or_nonempty with rfl | hne
      · change Ψ (S _) ∈ _
        rw [S0, P0]; exact single_Sn cxK.1
      · exact hG1 s hs hne _ fun T hT hTne t ht => cxK.2 _ (hc s hs T hT hTne).2.1 t ht
    · change bdy V (Ψ (S _)) = Ψ (S _)
      rw [← S2 s hs]
      rcases s.eq_empty_or_nonempty with rfl | hne
      · rw [S0, P0, bdy_empty, bdy_empty, map_zero]
      · exact eq_on_Sn (X := Dc B (Xs s)) (n := s.card) (bdy V ∘ₗ Ψ) (Ψ ∘ₗ bdy (U → ℝ)) (fun T hT _ => P2 T (Or.inr ⟨s, hs, hT⟩)) _ (S1 s hs hne)
  have hI : CMap K1 L1 I := by
    refine ⟨fun s hs => ?_, I2⟩
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [I0]; exact single_Sn cxL.1
    · exact Sn_mono (fun t ht => cxL.2 _ (hι s hs) t ht) _ (I1 s hs hne)
  have hid : ∀ s ∈ K1, (Ψ ∘ₗ S) (I (Finsupp.single s 1)) = Finsupp.single s 1 := by
    refine carried_id (K := {t | t ∈ K1}) (fun s hs t ht => cxK.2 s hs t ht) ((Ψ ∘ₗ S) ∘ₗ I) ?_ (fun t ht hne => ?_) fun t ht => ?_
    · change Ψ (S (I _)) = _
      rw [I0, S0, P0]
    · refine map_Sn (Ψ ∘ₗ S) _ (fun s hs hn => ?_) _ (I1 t ht hne)
      have hs' : s = t.image ι := Finset.eq_of_subset_of_card_le hs (by rw [hn]; exact Finset.card_image_le)
      have hsne : s.Nonempty := Finset.card_pos.1 (by rw [hn]; exact hne.card_pos)
      have hsL : s ∈ L1 := by rw [hs']; exact hι t ht
      rw [← hn]
      exact hG1 s hsL hsne _ fun T hT hTne x hx => Finset.Subset.trans hx ((hc s hsL T hT hTne).2.2.2 t ht hs')
    · change bdy V ((Ψ ∘ₗ S) (I _)) = (Ψ ∘ₗ S) (I _)
      rw [← I2 t ht]
      exact eq_on_Sn (X := {s | s ∈ L1}) (n := t.card) (bdy V ∘ₗ (Ψ ∘ₗ S)) ((Ψ ∘ₗ S) ∘ₗ bdy U) (fun s hs _ => hG.comm s hs) _ (hI.sp t ht)
  exact ⟨hmap hI cxK n, hmap hG cxL n, retract_hom cxK cxL hI hG hid n⟩

/-- the dimension of a link does not go down under the embedding -/
theorem RD.dim_le (h : RD L K ι p F) {s1 : Finset V} (hs1 : s1 ∈ K) : dim (link K s1) ≤ dim (link L (s1.image ι)) := by
  classical
  unfold dim
  have : (link K s1).sup Finset.card ≤ (link L (s1.image ι)).sup Finset.card := by
    refine Finset.sup_le fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := mem_link.1 ht
    have hc : (t.image ι).card = t.card := Finset.card_image_of_injOn fun a ha b hb e => h.injOn h1 a ha b hb e
    rw [← hc]
    refine Finset.le_sup (f := Finset.card) (mem_link.2 ⟨(h.emb t h1).1, ?_, by rw [← Finset.image_union]; exact (h.emb _ h3).1⟩)
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hb, he⟩ := Finset.mem_image.1 hu'
    have := h.injOn h3 b (Finset.mem_union_right _ hb) a (Finset.mem_union_left _ ha) he
    exact Finset.disjoint_left.1 h2 ha (this ▸ hb)
  omega

/-- **Cohen-Macaulayness goes down** -/
theorem RD.cm_down [FiniteDimensional ℝ E] (h : RD L K ι p F) (hc : IsCM L) : IsCM K := by
  refine ⟨h.hK, fun s hs i hi => ?_⟩
  obtain ⟨a, r, hr⟩ := h.link_retract hs i
  have h1 := hc.2 _ (h.emb s hs).1 i (lt_of_lt_of_le hi (h.dim_le hs))
  refine ⟨fun x y => ?_⟩
  have h2 := LinearMap.congr_fun hr
  rw [← LinearMap.id_apply (R := ℤ) x, ← LinearMap.id_apply (R := ℤ) y, ← h2 x, ← h2 y]
  exact congrArg r (Subsingleton.elim _ _)

end Abstract

end CMDOWN

namespace CMDOWN

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Orb
variable {V : Type} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V} {E : Type} [AddCommGroup E] [Module ℝ E]

theorem val_atom {s : Finset (AtomOf V)} (hs : s ∈ orbitC Y T) {a : AtomOf V} (ha : a ∈ s) : a.val ∈ atoms Y T := atom_mem.1 ((mem_orbitC_iff.1 hs).1 ha)

/-- a sum over the atoms of a face is a sum over its vertices -/
theorem flat_sum (hY : IsComplex Y) {s : Finset (AtomOf V)} (hs : s ∈ orbitC Y T) (c : AtomOf V → ℝ) :
    ∃ e : V → ℝ, (∀ a ∈ s, ∀ v ∈ a.val, e v = c a) ∧ ∀ f : V → E, ∑ a ∈ s, c a • ∑ v ∈ a.val, f v = ∑ v ∈ s.biUnion AtomOf.val, e v • f v := by
  classical
  have dis : ∀ a ∈ s, ∀ b ∈ s, ∀ v ∈ a.val, v ∈ b.val → a = b := fun a ha b hb v h1 h2 => atom_ext (atom_eq_of_mem hY (val_atom hs ha) (val_atom hs hb) h1 h2)
  let e : V → ℝ := fun v => if h : ∃ a ∈ s, v ∈ a.val then c h.choose else 0
  have he : ∀ a ∈ s, ∀ v ∈ a.val, e v = c a := by
    intro a ha v hv
    have h : ∃ a ∈ s, v ∈ a.val := ⟨a, ha, hv⟩
    have h1 : e v = c h.choose := dif_pos h
    rw [h1, dis _ h.choose_spec.1 a ha v h.choose_spec.2 hv]
  refine ⟨e, he, fun f => ?_⟩
  rw [Finset.sum_biUnion fun a ha b hb hab => Finset.disjoint_left.2 fun v h1 h2 => hab (dis a ha b hb v h1 h2)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun v hv => by rw [he a ha v hv]

/-- an invariant function on the vertices comes from a function on the atoms -/
theorem lift_atoms (e : V → ℝ) {c : Finset V} (he : ∀ v ∈ c, e (T v) = e v) : ∃ d : AtomOf V → ℝ, ∀ a ∈ os T c, ∀ v ∈ a.val, d a = e v := by
  classical
  refine ⟨fun a => if h : a.val.Nonempty then e h.choose else 0, fun a ha v hv => ?_⟩
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
  have key : ∀ x ∈ (AtomOf.emb V {u, T u}).val, e x = e u := by
    intro x hx
    change x ∈ ({u, T u} : Finset V) at hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rfl
    · rw [Finset.mem_singleton.1 hx, he u hu]
  have hne : (AtomOf.emb V {u, T u}).val.Nonempty := ⟨v, hv⟩
  dsimp only
  rw [dif_pos hne, key _ hne.choose_spec, key v hv]

/-- the map of atoms of a vertex map -/
def am (ψ : V → V) (a : AtomOf V) : AtomOf V := AtomOf.emb V (a.val.image ψ)

theorem am_val (ψ : V → V) (a : AtomOf V) : (am ψ a).val = a.val.image ψ := rfl

theorem os_am {T' : V → V} (ψ : V → V) {c : Finset V} (h : ∀ v ∈ c, T' (ψ v) = ψ (T v)) : (os T c).image (am ψ) = os T' (c.image ψ) := by
  classical
  unfold os
  rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image, Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun v hv => ?_
  change am ψ (AtomOf.emb V {v, T v}) = AtomOf.emb V {ψ v, T' (ψ v)}
  rw [h v hv]
  refine atom_ext ?_
  change ({v, T v} : Finset V).image ψ = {ψ v, ψ (T v)}
  rw [Finset.image_insert, Finset.image_singleton]

theorem am_union (ψ : V → V) (s : Finset (AtomOf V)) : (s.image (am ψ)).biUnion AtomOf.val = (s.biUnion AtomOf.val).image ψ := by
  classical
  rw [Finset.image_biUnion, Finset.biUnion_image]
  rfl

end Orb

section Grp
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

variable {m : ℕ}

theorem io_pt (z : Q.G) (x : Lb) : (io Q m z x).pt = grp Q z (LL Q (io Q m z x).root) := by
  change grp Q z (vec Q m true x) = grp Q z (LL Q (icode Q m x).1)
  unfold vec icode
  split_ifs with h
  · rfl
  · dsimp only
    rw [map_neg, map_neg, map_neg]; rfl

theorem fc_pt {h : Finset Lb} {z : Q.G} {v : Vx} (hv : v ∈ fc Q m h z) : v.pt = grp Q z (LL Q v.root) := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
  exact io_pt Q z x

theorem root_mid {x : Lb} (h : 1 ≤ x.2 ∧ x.2 ≤ m) : (icode Q m x).1 = x.1 := by unfold icode; rw [if_pos h]
theorem root_last (b : Vs) : (icode Q m (b, m + 1)).1 = -b := by unfold icode; rw [if_neg (by dsimp only; omega)]

/-- the labels of a stable face: the positive ones and the `-α_j` -/
theorem sum_split {w z : Q.G} {h : Finset Lb} (hh : ∀ x ∈ h, Gd Q m w z h x) {E : Type} [AddCommMonoid E] (φ : Lb → E) :
    ∑ x ∈ h, φ x = ∑ x ∈ pl Q m h, φ x + ∑ j ∈ Nh Q m h, φ (simpleRoot j, m + 1) := by
  classical
  unfold pl
  rw [← Finset.sum_filter_add_sum_filter_not h fun x : Lb => 1 ≤ x.2 ∧ x.2 ≤ m]
  congr 1
  have e : (h.filter fun x : Lb => ¬ (1 ≤ x.2 ∧ x.2 ≤ m)) = (Nh Q m h).image fun j => (simpleRoot j, m + 1) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hn⟩
      rcases hh x hx with ⟨h1, j, hj, he, -⟩ | ⟨h1, h2, -⟩
      · have hx' : (simpleRoot j, m + 1) = x := Prod.ext he.symm h1.symm
        exact ⟨j, (mem_Nh Q).2 ⟨hj, hx' ▸ hx⟩, hx'⟩
      · exact absurd ⟨h1, h2⟩ hn
    · rintro ⟨j, hj, rfl⟩
      exact ⟨((mem_Nh Q).1 hj).2, fun h => by have := h.2; dsimp only at this; omega⟩
  rw [e, Finset.sum_image fun a _ b _ he => simple_inj Q (congrArg Prod.fst he)]

/-- the roots of the labels of a stable face are independent -/
theorem root_ind (hm : 1 ≤ m) {A : Set Vs} {w z : Q.G} {h : Finset Lb} (hf : Face Q m true h) (hh : ∀ x ∈ h, Gd Q m w z h x)
    (hF : Fr Q A w (Nh Q m h) (Sp Q (pl Q m h)) z) (ε : Lb → ℝ) (h0 : ∑ x ∈ h, ε x • (icode Q m x).1 = 0) : ∀ x ∈ h, ε x = 0 := by
  classical
  rw [sum_split Q hh] at h0
  have hN : ∀ j ∈ Nh Q m h, ε (simpleRoot j, m + 1) = 0 := by
    intro j hj
    have h1 := congrArg (Finsupp.lapply j : Vs →ₗ[ℝ] ℝ) h0
    rw [map_add, map_sum, map_sum, map_zero, Finset.sum_eq_zero (s := pl Q m h), zero_add, Finset.sum_eq_single j] at h1
    · rw [map_smul, root_last, map_neg, Finsupp.lapply_apply, simple_self, smul_eq_mul] at h1
      linarith
    · intro i _ hij
      rw [map_smul, root_last, map_neg, Finsupp.lapply_apply, simple_ne Q hij, neg_zero, smul_zero]
    · intro h; exact absurd hj h
    · intro x hx
      rw [map_smul, root_mid Q ((mem_pl Q).1 hx).2, Finsupp.lapply_apply, hF.zero j hj _ (Submodule.subset_span ⟨x, hx, rfl⟩), smul_zero]
  have h1 : ∑ x ∈ pl Q m h, ε x • x.1 = 0 := by
    rw [Finset.sum_eq_zero (s := Nh Q m h) fun j hj => by rw [hN j hj, zero_smul], _root_.add_zero] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun x hx => by rw [root_mid Q ((mem_pl Q).1 hx).2]
  have hp : ∀ x ∈ pl Q m h, IsPosRoot Q x.1 ∧ 1 ≤ x.2 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_pl Q).1 hx
    rcases hh x h1 with ⟨h4, -⟩ | ⟨-, -, h4, -⟩
    · omega
    · exact ⟨h4, h2⟩
  obtain ⟨-, -, -, hfr⟩ := frame_mov Q (pl Q m h) (fun x hx => (hp x hx).1.1) (face_ord Q hf (Finset.filter_subset _ _) hp)
  have hli := Fintype.linearIndependent_iff.1 (sp_ind Q _ hfr) (fun x => ε x.1) (by
    rw [← h1]; exact Finset.sum_coe_sort (pl Q m h) fun x => ε x • x.1)
  intro x hx
  rcases hh x hx with ⟨h1, j, hj, he, -⟩ | ⟨h1, h2, -⟩
  · have hx' : (simpleRoot j, m + 1) = x := Prod.ext he.symm h1.symm
    rw [← hx']; exact hN j ((mem_Nh Q).2 ⟨hj, hx' ▸ hx⟩)
  · exact hli ⟨x, (mem_pl Q).2 ⟨hx, h1, h2⟩⟩

theorem sum_fc {h : Finset Lb} (hl : ∀ x ∈ h, Lab Q m true x) (z : Q.G) {E : Type} [AddCommMonoid E] (φ : Vx → E) : ∑ v ∈ fc Q m h z, φ v = ∑ x ∈ h, φ (io Q m z x) := by
  unfold fc
  exact Finset.sum_image fun x hx y hy he => (io_inj Q (hl x hx) (hl y hy) he).1

include hχ in
/-- **the coded form of a face of the orbit complex** -/
theorem coded_face (ho : Odd m) (A : Set Vs) (w : Q.G) {s : Finset (AtomOf Vx)} (hs : s ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w)) :
    ∃ h z, Face Q m true h ∧ (∀ x ∈ h, Gd Q m w z h x) ∧ s.biUnion AtomOf.val = fc Q m h z ∧ Fr Q A w (Nh Q m h) (Sp Q (pl Q m h)) z ∧ s = os (Tw Q χ m false w) (fc Q m h z) ∧
      ∀ v ∈ fc Q m h z, Tw Q χ m false w (Tw Q χ m false w v) = v := by
  obtain ⟨h1, h2⟩ := union_stable hs
  obtain ⟨h3, h4⟩ := (mem_Yf Q).1 h1
  obtain ⟨h, z, hf, he⟩ := (mem_cpfL_d Q m (rl Q hχ) ho.pos _).1 h3
  have he' : s.biUnion AtomOf.val = fc Q m h z := he
  rw [he'] at h2 h3 h4
  have hg := gd_of Q hχ ho.pos ho hf h3 h2
  have h5 := (gd_stable Q hχ ho.pos hg).2
  refine ⟨h, z, hf, hg, he', fr_of Q ho.pos hf hg h4, ?_, h5⟩
  rw [← he'] at h5 ⊢
  exact os_eq (Yf_cx Q hχ ho.pos A) hs h5

/-- the vector of an atom: the sum of the roots of its vertices -/
noncomputable def pv (a : AtomOf Vx) : Vs := ∑ v ∈ a.val, v.root

include hχ in
/-- the vectors of the atoms of a face are independent -/
theorem pv_ind (ho : Odd m) (A : Set Vs) (w : Q.G) {s : Finset (AtomOf Vx)} (hs : s ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w))
    (c : AtomOf Vx → ℝ) (h0 : ∑ a ∈ s, c a • pv Q a = 0) : ∀ a ∈ s, c a = 0 := by
  obtain ⟨h, z, hf, hg, hu, hF, -, -⟩ := coded_face Q hχ ho A w hs
  obtain ⟨e, h1, h2⟩ := flat_sum (E := Vs) (Yf_cx Q hχ ho.pos A) hs c
  have h3 := h2 fun v => v.root
  rw [hu, sum_fc Q hf.1] at h3
  have h4 := root_ind Q ho.pos hf hg hF (fun x => e (io Q m z x)) (h3.symm.trans h0)
  intro a ha
  obtain ⟨v, hv⟩ := (mem_atoms_iff.1 (val_atom hs ha)).2.1
  have hv' : v ∈ fc Q m h z := by rw [← hu]; exact Finset.mem_biUnion.2 ⟨a, ha, hv⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv'
  rw [← h1 a ha _ hv]; exact h4 x hx

/-- the face `t` of the level one complex lives on the face `s`: each vertex of `t` is, with its root and its point, in the span of the vertices of `s` -/
def Liv (S1 : Finset (Finset (AtomOf Vx))) (s t : Finset (AtomOf Vx)) : Prop :=
  t ∈ S1 ∧ ∀ v ∈ t.biUnion AtomOf.val, (v.root, v.pt) ∈ Submodule.span ℝ {q : Vs × Vs | ∃ u ∈ s.biUnion AtomOf.val, q = (u.root, u.pt)}

theorem liv_pt {S1 : Finset (Finset (AtomOf Vx))} {s t : Finset (AtomOf Vx)} (h : Liv Q S1 s t) (G : Vs →ₗ[ℝ] Vs) (hG : ∀ u ∈ s.biUnion AtomOf.val, u.pt = G u.root) :
    ∀ v ∈ t.biUnion AtomOf.val, v.pt = G v.root := by
  intro v hv
  have h1 : Submodule.span ℝ {q : Vs × Vs | ∃ u ∈ s.biUnion AtomOf.val, q = (u.root, u.pt)} ≤ LinearMap.graph G := by
    refine Submodule.span_le.2 ?_
    rintro q ⟨u, hu, rfl⟩
    exact (LinearMap.mem_graph_iff G _).2 (hG u hu)
  exact (LinearMap.mem_graph_iff G _).1 (h1 (h.2 v hv))

include hχ in
/-- the roots of a face at level one -/
theorem lvl_one {c : Finset Vx} (hc : c ∈ P1OF.cpfL Q.cs χ 1) : ∃ R ∈ F16.gammaC Q.chi, ∃ φ : Vs → Vx, c = R.image φ ∧ ∀ a, (φ a).root = a ∧ (φ a).colour = 1 := by
  classical
  let _ : Fintype Q.G := Fintype.ofFinite Q.G
  unfold P1OF.cpfL at hc
  obtain ⟨p, hp, he⟩ := Finset.mem_image.1 hc
  have hp1 := (Finset.mem_product.1 hp).1
  rw [gammaP_eq Q hχ, P1MK.gamma_one, Finset.mem_image] at hp1
  obtain ⟨R, hR, h1⟩ := hp1
  refine ⟨R, hR, fun a => ⟨a, 1, grp Q p.2 (P1OF.lamL χ (a, 1))⟩, ?_, fun a => ⟨rfl, rfl⟩⟩
  rw [← he, ← h1]
  unfold P1OF.pf
  rw [Finset.image_image]
  rfl

include hχ in
/-- **the carrier of a vector is unique** -/
theorem car_uq {c c' : Finset Vx} (hc : c ∈ P1OF.cpfL Q.cs χ 1) (hc' : c' ∈ P1OF.cpfL Q.cs χ 1) (G : Vs → Vs) (hG : ∀ v ∈ c, v.pt = G v.root) (hG' : ∀ v ∈ c', v.pt = G v.root)
    (e e' : Vx → ℝ) (he : ∀ v ∈ c, 0 < e v) (he' : ∀ v ∈ c', 0 < e' v) (hs : ∑ v ∈ c, e v • v.root = ∑ v ∈ c', e' v • v.root) : c = c' := by
  classical
  obtain ⟨R, hR, φ, rfl, h1⟩ := lvl_one Q hχ hc
  obtain ⟨R', hR', φ', rfl, h1'⟩ := lvl_one Q hχ hc'
  have i1 : Function.Injective φ := fun a b h => by rw [← (h1 a).1, h, (h1 b).1]
  have i2 : Function.Injective φ' := fun a b h => by rw [← (h1' a).1, h, (h1' b).1]
  rw [Finset.sum_image fun a _ b _ h => i1 h, Finset.sum_image fun a _ b _ h => i2 h] at hs
  have key := S9NC.fan_uniq Q.cs Q.chi hR hR' (fun b => if b ∈ R then e (φ b) else 0) (fun b => if b ∈ R' then e' (φ' b) else 0)
    (fun v => by split_ifs with hv; exacts [(he _ (Finset.mem_image_of_mem _ hv)).le, le_rfl]) (fun v => by split_ifs with hv; exacts [(he' _ (Finset.mem_image_of_mem _ hv)).le, le_rfl])
    (fun v hv => if_neg hv) (fun v hv => if_neg hv) (by
      rw [Finset.sum_congr rfl fun b hb => by rw [if_pos hb], Finset.sum_congr (s₁ := R') rfl fun b hb => by rw [if_pos hb]]
      refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (hs.trans (Finset.sum_congr rfl fun b _ => ?_))
      · rw [(h1 b).1]
      · rw [(h1' b).1])
  have hRR : R = R' := by
    ext b
    have h2 : (if b ∈ R then e (φ b) else 0) = if b ∈ R' then e' (φ' b) else 0 := congrFun key b
    constructor
    · intro hb
      by_contra hn
      rw [if_pos hb, if_neg hn] at h2
      exact (he _ (Finset.mem_image_of_mem _ hb)).ne' h2
    · intro hb
      by_contra hn
      rw [if_pos hb, if_neg hn] at h2
      exact (he' _ (Finset.mem_image_of_mem _ hb)).ne h2
  subst hRR
  refine Finset.image_congr fun b hb => ?_
  have p1 := hG _ (Finset.mem_image_of_mem _ hb)
  have p2 := hG' _ (Finset.mem_image_of_mem _ hb)
  rw [(h1 b).1] at p1
  rw [(h1' b).1] at p2
  have q1 : ∀ v v' : Vx, v.root = v'.root → v.colour = v'.colour → v.pt = v'.pt → v = v' := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h1 h2 h3
    dsimp only at h1 h2 h3
    subst h1 h2 h3; rfl
  exact q1 _ _ ((h1 b).1.trans (h1' b).1.symm) ((h1 b).2.trans (h1' b).2.symm) (p1.trans p2.symm)

include hχ in
/-- **the carrier of a positive combination exists** -/
theorem car_make (ho : Odd m) (A : Set Vs) (w : Q.G) {s : Finset (AtomOf Vx)} (hs : s ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w))
    (c : AtomOf Vx → ℝ) (hc : ∀ a ∈ s, 0 < c a) : ∃ t, Liv Q (orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w)) s t ∧
      ∃ d : AtomOf Vx → ℝ, (∀ a ∈ t, 0 < d a) ∧ ∑ a ∈ s, c a • pv Q a = ∑ a ∈ t, d a • pv Q a := by
  classical
  have hm := ho.pos
  obtain ⟨h, z, hf, hg, hu, hF, -, -⟩ := coded_face Q hχ ho A w hs
  obtain ⟨e, e1, e2⟩ := flat_sum (E := Vs) (Yf_cx Q hχ hm A) hs c
  have e3 := e2 fun v => v.root
  rw [hu, sum_fc Q hf.1, sum_split Q hg] at e3
  have at_x : ∀ x ∈ h, ∃ a ∈ s, io Q m z x ∈ a.val := by
    intro x hx
    have : io Q m z x ∈ s.biUnion AtomOf.val := by rw [hu]; exact Finset.mem_image_of_mem _ hx
    exact Finset.mem_biUnion.1 this
  have εp : ∀ x ∈ h, 0 < e (io Q m z x) := by
    intro x hx
    obtain ⟨a, ha, hv⟩ := at_x x hx
    rw [e1 a ha _ hv]; exact hc a ha
  have ετ : ∀ x ∈ h, e (io Q m z (tau Q m x)) = e (io Q m z x) := by
    intro x hx
    obtain ⟨a, ha, hv⟩ := at_x x hx
    have h1 := OrbitApi.mem_of_image_eq (mem_atoms_iff.1 (val_atom hs ha)).2.2.1 hv
    rw [(Tw_io Q hχ hm hg hx).1] at h1
    rw [e1 a ha _ hv, e1 a ha _ h1]
  obtain ⟨-, v2⟩ := pl_facts Q hχ hm hf hg
  have hp : ∀ x ∈ pl Q m h, x ∈ h ∧ IsPosRoot Q x.1 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_pl Q).1 hx
    rcases hg x h1 with ⟨h4, -⟩ | ⟨-, -, h4, -⟩
    · omega
    · exact ⟨h1, h4⟩
  obtain ⟨u, hu1, hu2⟩ := hF.nc
  obtain ⟨T, c1, c2, σ, c3, c4⟩ := cone Q (U := Sp Q (pl Q m h)) (hu2 ▸ nc_mov Q hu1).2 (pl Q m h) Prod.fst (fun x => e (io Q m z x))
    (fun x hx => ⟨(hp x hx).2, Submodule.subset_span ⟨x, hx, rfl⟩⟩) fun x hx => (εp x (hp x hx).1).le
  have hqy : col Q true (∑ b ∈ T, σ b • b) = ∑ b ∈ T, σ b • b := by
    rw [← c4, map_sum]
    refine Finset.sum_bij' (fun x _ => tau Q m x) (fun x _ => tau Q m x) (fun x hx => (v2 x hx).1) (fun x hx => (v2 x hx).1) (fun x hx => (v2 x hx).2.1) (fun x hx => (v2 x hx).2.1) fun x hx => ?_
    rw [map_smul, ετ x (hp x hx).1, (v2 x hx).2.2]
  have c5 := fix_cone Q c1 σ c3 hqy
  have σq : ∀ b ∈ T, σ (col Q true b) = σ b := by
    intro b hb
    have h1 := gc_uniq Q c1 c1 σ (fun b => σ (col Q true b)) (fun b hb => (c3 b hb).le) (fun b hb => (c3 _ (c5 b hb)).le) (by
      conv_lhs => rw [← hqy, map_sum]
      refine Finset.sum_bij' (fun x _ => col Q true x) (fun x _ => col Q true x) c5 c5 (fun x _ => col_col Q true x) (fun x _ => col_col Q true x) fun x hx => ?_
      rw [map_smul, col_col]) b
    rw [if_pos hb, if_pos hb] at h1
    exact h1.symm
  -- the face at level one
  obtain ⟨p1, p2, p3⟩ := face_of Q (m := 1) le_rfl hF (D := on Q T) (fun x hx => by
    obtain ⟨h1, h2⟩ := (ODDLEM.mem_on Q).1 hx
    exact ⟨c1.1 _ h1, h2.ge, h2.le, c2 _ h1, (ODDLEM.mem_on Q).2 ⟨c5 _ h1, by dsimp only; omega⟩⟩) (on_face Q c1).2
  have hY1 := (mem_Yf Q).2 ⟨fc_cpf Q hχ le_rfl p1 z, p3⟩
  have hst := gd_stable Q hχ le_rfl (z := z) p2
  have hut := os_union hst.1
  have ht := os_mem (Yf_cx Q hχ le_rfl A) hY1 hst.1 hst.2
  have n1 : Nh Q 1 (lb Q 1 (on Q T) (Nh Q m h)) = Nh Q m h := by
    ext j
    rw [mem_Nh, mem_lb]
    constructor
    · rintro ⟨h1, h2 | ⟨j', h2, h3⟩⟩
      · have := ((ODDLEM.mem_on Q).1 h2).2; dsimp only at this; omega
      · rw [← simple_inj Q (congrArg Prod.fst h3)]; exact h2
    · intro h1; exact ⟨((mem_Nh Q).1 h1).1, Or.inr ⟨j, h1, rfl⟩⟩
  have n2 : pl Q 1 (lb Q 1 (on Q T) (Nh Q m h)) = on Q T := by
    ext x
    rw [mem_pl, mem_lb]
    constructor
    · rintro ⟨h1 | ⟨j, h1, rfl⟩, h2, h3⟩
      · exact h1
      · dsimp only at h3; omega
    · intro h1; exact ⟨Or.inl h1, ((ODDLEM.mem_on Q).1 h1).2.ge, ((ODDLEM.mem_on Q).1 h1).2.le⟩
  have r1 : ∀ b : Vs, (io Q 1 z (b, 1)).root = b := fun b => root_mid Q (m := 1) (x := (b, 1)) ⟨le_rfl, le_rfl⟩
  have r2 : ∀ b : Vs, (io Q 1 z (b, 1 + 1)).root = -b := fun b => root_last Q b
  let e' : Vx → ℝ := fun v => if v.root ∈ T then σ v.root else e (io Q m z (-v.root, m + 1))
  have f1 : ∀ b ∈ T, e' (io Q 1 z (b, 1)) = σ b := fun b hb => by
    change (if (io Q 1 z (b, 1)).root ∈ T then σ (io Q 1 z (b, 1)).root else _) = _
    rw [r1, if_pos hb]
  have f2 : ∀ j, e' (io Q 1 z (simpleRoot j, 1 + 1)) = e (io Q m z (simpleRoot j, m + 1)) := fun j => by
    change (if (io Q 1 z (simpleRoot j, 1 + 1)).root ∈ T then _ else e (io Q m z (-(io Q 1 z (simpleRoot j, 1 + 1)).root, m + 1))) = _
    rw [r2, if_neg fun hn => neg_not_pos Q j (c1.1 _ hn), neg_neg]
  have inv : ∀ v ∈ fc Q 1 (lb Q 1 (on Q T) (Nh Q m h)) z, e' (Tw Q χ 1 false w v) = e' v ∧ 0 < e' v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    rw [(Tw_io Q hχ le_rfl p2 hx).1]
    rcases (mem_lb Q).1 hx with hx | ⟨j, hj, rfl⟩
    · obtain ⟨h1, h2⟩ := (ODDLEM.mem_on Q).1 hx
      have hx' : x = (x.1, 1) := Prod.ext rfl h2
      have ht : tau Q 1 (x.1, 1) = (col Q true x.1, 1) := if_neg (by dsimp only; omega)
      rw [hx', ht, f1 _ h1, f1 _ (c5 _ h1), σq _ h1]
      exact ⟨rfl, c3 _ h1⟩
    · have ht : tau Q 1 (simpleRoot j, 1 + 1) = ((simpleRoot j : Vs), 1 + 1) := if_pos rfl
      rw [ht, f2]
      exact ⟨rfl, εp _ ((mem_Nh Q).1 hj).2⟩
  obtain ⟨d, hd⟩ := lift_atoms (T := Tw Q χ 1 false w) e' fun v hv => (inv v hv).1
  refine ⟨_, ⟨ht, ?_⟩, d, ?_, ?_⟩
  · intro v hv
    rw [hut] at hv
    have hG := fc_pt Q hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    have mem_u : ∀ y ∈ h, io Q m z y ∈ s.biUnion AtomOf.val := fun y hy => by rw [hu]; exact Finset.mem_image_of_mem _ hy
    let G2 : Vs →ₗ[ℝ] Vs × Vs := LinearMap.prod LinearMap.id ((grp Q z) ∘ₗ LL Q)
    rcases (mem_lb Q).1 hx with hx | ⟨j, hj, rfl⟩
    · obtain ⟨h1, h2⟩ := (ODDLEM.mem_on Q).1 hx
      have hx' : x = (x.1, 1) := Prod.ext rfl h2
      rw [hG, hx', r1]
      have h3 : Sp Q (pl Q m h) ≤ (Submodule.span ℝ {q : Vs × Vs | ∃ u ∈ s.biUnion AtomOf.val, q = (u.root, u.pt)}).comap G2 := by
        refine Submodule.span_le.2 ?_
        rintro b ⟨y, hy, rfl⟩
        refine Submodule.subset_span ⟨io Q m z y, mem_u y (hp y hy).1, ?_⟩
        rw [io_pt, show (io Q m z y).root = y.1 from root_mid Q ((mem_pl Q).1 hy).2]
        rfl
      exact h3 (c2 _ h1)
    · rw [hG, r2]
      refine Submodule.subset_span ⟨io Q m z (simpleRoot j, m + 1), mem_u _ ((mem_Nh Q).1 hj).2, ?_⟩
      rw [io_pt, show (io Q m z (simpleRoot j, m + 1)).root = -simpleRoot j from root_last Q _]
  · intro a ha
    obtain ⟨v, hv⟩ := (mem_atoms_iff.1 (val_atom ht ha)).2.1
    rw [hd a ha v hv]
    exact (inv v (by rw [← hut]; exact Finset.mem_biUnion.2 ⟨a, ha, hv⟩)).2
  · obtain ⟨e'', g1, g2⟩ := flat_sum (E := Vs) (Yf_cx Q hχ le_rfl A) ht d
    have g3 := g2 fun v => v.root
    have g4 : ∑ v ∈ (os (Tw Q χ 1 false w) (fc Q 1 (lb Q 1 (on Q T) (Nh Q m h)) z)).biUnion AtomOf.val, e'' v • v.root =
        ∑ v ∈ fc Q 1 (lb Q 1 (on Q T) (Nh Q m h)) z, e' v • v.root := by
      refine Finset.sum_congr hut fun v hv => ?_
      rw [← hut] at hv
      obtain ⟨a, ha, hv'⟩ := Finset.mem_biUnion.1 hv
      rw [g1 a ha v hv', hd a ha v hv']
    rw [g4, sum_fc Q p1.1, sum_split Q p2, n1, n2] at g3
    refine e3.trans (Eq.trans ?_ g3.symm)
    congr 1
    · unfold on
      rw [Finset.sum_image fun a _ b _ he => congrArg Prod.fst he]
      refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) (c4.trans (Finset.sum_congr rfl fun b hb => ?_))
      · rw [show (io Q m z x).root = x.1 from root_mid Q ((mem_pl Q).1 hx).2]
      · rw [f1 b hb, r1]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [f2, r2, show (io Q m z (simpleRoot j, m + 1)).root = -simpleRoot j from root_last Q _]

section Lev
variable {k : ℕ} (hk : 1 ≤ k) (w : Q.G) (A : Set (Q.B →₀ ℝ))

theorem psi_rp {y : Lb} (hy : Good Q false y) (p : Vs) : (psi Q k false (cv Q 1 (y, p))).root = (cv Q 1 (y, p)).root ∧ (psi Q k false (cv Q 1 (y, p))).pt = (cv Q 1 (y, p)).pt := by
  rw [psi_cv Q k false hy]
  change (icode Q (2 * k + 1) (ODDLEM.kap k false y)).1 = (icode Q 1 y).1 ∧ ODDLEM.sg false y • p = p
  refine ⟨?_, by simp [ODDLEM.sg]⟩
  obtain ⟨b, c⟩ := y
  rcases good_S Q hy with ⟨-, h2⟩ | ⟨-, -, h2⟩ <;> dsimp only at h2 <;> subst h2
  · rw [show ODDLEM.kap k false (b, 2) = (b, 2 * k + 1 + 1) by simp [ODDLEM.kap, kc], root_last, root_last Q (m := 1)]
  · rw [show ODDLEM.kap k false (b, 1) = (b, k + 1) by simp [ODDLEM.kap, kc], root_mid Q (by dsimp only; omega), root_mid Q (by dsimp only; omega)]

include hχ in
theorem psi_on {c : Finset Vx} (hc : c ∈ P1OF.cpfL Q.cs χ 1) (hT : c.image (Tw Q χ 1 false w) = c) {v : Vx} (hv : v ∈ c) :
    (psi Q k false v).root = v.root ∧ (psi Q k false v).pt = v.pt := by
  obtain ⟨y, p, hy, rfl⟩ := lvl1 Q hχ false w hc hT hv
  exact psi_rp Q hy p

include hχ hk in
/-- the vector of an atom does not change -/
theorem pv_am {t : Finset (AtomOf Vx)} (ht : t ∈ orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w)) {a : AtomOf Vx} (ha : a ∈ t) : pv Q (am (psi Q k false) a) = pv Q a := by
  classical
  have h1 := mem_atoms_iff.1 (val_atom ht ha)
  have h2 := ((mem_Yf Q).1 h1.1).1
  unfold pv
  rw [am_val, Finset.sum_image fun u hu v hv he => psi_inj Q hχ hk false w h2 h1.2.2.1 h2 h1.2.2.1 hu hv he]
  exact Finset.sum_congr rfl fun v hv => (psi_on Q hχ w h2 h1.2.2.1 hv).1

include hχ hk in
/-- **the retraction data of level `2 k + 1` over level one** -/
theorem rd_level : RD (orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (Tw Q χ (2 * k + 1) false w)) (orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w))
    (am (psi Q k false)) (pv Q) (Liv Q (orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w))) := by
  classical
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  have cx1 := Yf_cx Q hχ (m := 1) le_rfl A
  have hU : ∀ t ∈ orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w), t.biUnion AtomOf.val ∈ P1OF.cpfL Q.cs χ 1 := fun t ht => ((mem_Yf Q).1 (union_stable ht).1).1
  refine ⟨OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ ho.pos A), OrbitApi.orbitC_isComplex _ _ cx1, fun a b ha hb he => ?_, fun s t h => h.1, fun s t t' h htt => ?_, fun s s' t _ hss h => ?_, fun t ht => ?_,
    fun s hs c h0 => pv_ind Q hχ ho A w hs c h0, fun s hs t t' h h' c c' hc hc' hsum => ?_, fun s hs c hc => ?_⟩
  · have h1 := mem_atoms_iff.1 (val_atom ha (Finset.mem_singleton_self a))
    have h2 := mem_atoms_iff.1 (val_atom hb (Finset.mem_singleton_self b))
    have he' : a.val.image (psi Q k false) = b.val.image (psi Q k false) := congrArg AtomOf.val he
    have key : ∀ a b : AtomOf Vx, a.val ∈ atoms (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w) → b.val ∈ atoms (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w) →
        a.val.image (psi Q k false) = b.val.image (psi Q k false) → a.val ⊆ b.val := by
      intro a b h1 h2 he v hv
      have h1 := mem_atoms_iff.1 h1
      have h2 := mem_atoms_iff.1 h2
      have h3 : psi Q k false v ∈ b.val.image (psi Q k false) := by rw [← he]; exact Finset.mem_image_of_mem _ hv
      obtain ⟨v', hv', h4⟩ := Finset.mem_image.1 h3
      rw [← psi_inj Q hχ hk false w ((mem_Yf Q).1 h2.1).1 h2.2.2.1 ((mem_Yf Q).1 h1.1).1 h1.2.2.1 hv' hv h4]; exact hv'
    exact atom_ext (Finset.Subset.antisymm (key a b (mem_atoms_iff.2 h1) (mem_atoms_iff.2 h2) he') (key b a (mem_atoms_iff.2 h2) (mem_atoms_iff.2 h1) he'.symm))
  · exact ⟨(OrbitApi.orbitC_isComplex _ _ cx1).2 t h.1 t' htt, fun v hv => h.2 v (Finset.biUnion_subset_biUnion_of_subset_left _ htt hv)⟩
  · refine ⟨h.1, fun v hv => Submodule.span_mono ?_ (h.2 v hv)⟩
    rintro q ⟨u, hu, rfl⟩
    exact ⟨u, Finset.biUnion_subset_biUnion_of_subset_left _ hss hu, rfl⟩
  · obtain ⟨h0, z, hf, hg, hu, hF, hos, h2⟩ := coded_face Q hχ odd_one A w ht
    obtain ⟨u1, u2⟩ := union_stable ht
    have hc1 := hU t ht
    rw [hu] at u1 u2 hc1
    obtain ⟨f1, f2⟩ := psi_face Q hχ hk false w A u1 u2
    have hcom := fun v (hv : v ∈ fc Q 1 h0 z) => psi_comm Q hχ hk false w hc1 u2 hv
    refine ⟨?_, ht, fun v hv => Submodule.subset_span ⟨psi Q k false v, ?_, ?_⟩⟩
    · rw [hos, os_am _ hcom]
      refine os_mem (Yf_cx Q hχ ho.pos A) f1 f2 fun v hv => ?_
      obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.1 hv
      rw [hcom v1 hv1, hcom _ (OrbitApi.mem_of_image_eq u2 hv1), h2 v1 hv1]
    · rw [am_union]; exact Finset.mem_image_of_mem _ hv
    · rw [hu] at hv
      obtain ⟨q1, q2⟩ := psi_on Q hχ (k := k) w hc1 u2 hv
      rw [q1, q2]
  · obtain ⟨h0, z, -, -, hu, -, -, -⟩ := coded_face Q hχ ho A w hs
    have hG : ∀ u ∈ s.biUnion AtomOf.val, u.pt = ((grp Q z) ∘ₗ LL Q) u.root := fun u hu' => by rw [hu] at hu'; exact fc_pt Q hu'
    obtain ⟨e, e1, e2⟩ := flat_sum (E := Vs) cx1 h.1 c
    obtain ⟨e', e1', e2'⟩ := flat_sum (E := Vs) cx1 h'.1 c'
    have h3 : t.biUnion AtomOf.val = t'.biUnion AtomOf.val := by
      refine car_uq Q hχ (hU t h.1) (hU t' h'.1) _ (liv_pt Q h _ hG) (liv_pt Q h' _ hG) e e' (fun v hv => ?_) (fun v hv => ?_) ?_
      · obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.1 hv
        rw [e1 a ha v hv]; exact hc a ha
      · obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.1 hv
        rw [e1' a ha v hv]; exact hc' a ha
      · rw [← e2 fun v => v.root, ← e2' fun v => v.root]
        refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_) (hsum.trans (Finset.sum_congr rfl fun a ha => ?_))
        · rw [pv_am Q hχ hk w A h.1 ha]; rfl
        · rw [pv_am Q hχ hk w A h'.1 ha]; rfl
    obtain ⟨_, _, -, -, hu1, -, hos1, -⟩ := coded_face Q hχ odd_one A w h.1
    obtain ⟨_, _, -, -, hu2, -, hos2, -⟩ := coded_face Q hχ odd_one A w h'.1
    rw [hos1, hos2, ← hu1, ← hu2, h3]
  · obtain ⟨t, h1, d, h2, h3⟩ := car_make Q hχ ho A w hs c hc
    refine ⟨t, h1, d, h2, h3.trans (Finset.sum_congr rfl fun a ha => ?_)⟩
    rw [pv_am Q hχ hk w A h1.1 ha]

end Lev

end Grp

end CMDOWN

namespace CMDOWN

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM

attribute [local instance high] Finset.decidableDforallFinset

section Abs
variable {U V E : Type} [LinearOrder U] [LinearOrder V] [AddCommGroup E] [Module ℝ E]

/-- `ι` embeds the complex `K` in the complex `L` (faces go to faces, vertices stay different), and for each face `s` of `K`, the empty face included, and each degree `n` the reduced homology
`H~_n(lk(s, K); ℤ)` is a direct summand of `H~_n(lk(ι s, L); ℤ)`: there are linear maps `i` and `r` with `r ∘ i = id`. -/
def LinkSummand (K : Finset (Finset V)) (L : Finset (Finset U)) (ι : V → U) : Prop :=
  (∀ s ∈ K, s.image ι ∈ L) ∧ (∀ a b, {a} ∈ K → {b} ∈ K → ι a = ι b → a = b) ∧
    ∀ s ∈ K, ∀ n : ℤ, ∃ (i : homology (link K s) n →ₗ[ℤ] homology (link L (s.image ι)) n) (r : homology (link L (s.image ι)) n →ₗ[ℤ] homology (link K s) n),
      r ∘ₗ i = LinearMap.id

theorem LinkSummand.congr {K : Finset (Finset V)} {L : Finset (Finset U)} {ι ι' : V → U} (hK : IsComplex K) (h : LinkSummand K L ι) (he : ∀ a, {a} ∈ K → ι' a = ι a) : LinkSummand K L ι' := by
  have hi : ∀ s ∈ K, s.image ι' = s.image ι := fun s hs => Finset.image_congr fun a ha => he a (hK.2 s hs _ (Finset.singleton_subset_iff.2 ha))
  refine ⟨fun s hs => by rw [hi s hs]; exact h.1 s hs, fun a b ha hb e => h.2.1 a b ha hb (by rw [← he a ha, ← he b hb]; exact e), fun s hs n => ?_⟩
  rw [hi s hs]; exact h.2.2 s hs n

theorem LinkSummand.refl (K : Finset (Finset V)) : LinkSummand K K id := by
  refine ⟨fun s hs => by rwa [Finset.image_id], fun a b _ _ h => h, fun s _ n => ?_⟩
  rw [Finset.image_id]
  exact ⟨LinearMap.id, LinearMap.id, rfl⟩

variable {L : Finset (Finset U)} {K : Finset (Finset V)} {ι : V → U} {p : U → E} {F : Finset U → Finset V → Prop} [FiniteDimensional ℝ E]

theorem RD.ls (h : RD L K ι p F) : LinkSummand K L ι := ⟨fun s hs => (h.emb s hs).1, h.inj, fun _ hs n => h.link_retract hs n⟩

theorem link_facet {V : Type} [LinearOrder V] {K : Finset (Finset V)} (hK : IsComplex K) {s : Finset V} (hs : s ∈ K) (hm : ∀ t ∈ K, s ⊆ t → s = t) : link K s = {∅} := by
  ext t
  rw [mem_link, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h2, h3⟩
    have h4 := hm _ h3 Finset.subset_union_right
    have h5 : t ⊆ s := by rw [h4]; exact Finset.subset_union_left
    exact Finset.eq_empty_of_forall_notMem fun x hx => Finset.disjoint_left.1 h2 hx (h5 hx)
  · rintro rfl
    exact ⟨hK.1, Finset.disjoint_empty_left s, by rwa [Finset.empty_union]⟩

/-- a facet of `K` goes to a facet of `L` if `L` is Cohen-Macaulay -/
theorem RD.facet_up (h : RD L K ι p F) (hc : IsCM L) {s : Finset V} (hs : s ∈ facets K) : s.image ι ∈ facets L := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  have hL := (h.emb s h1).1
  refine Finset.mem_filter.2 ⟨hL, fun t ht hst => ?_⟩
  by_contra hne
  obtain ⟨i, r, hr⟩ := h.link_retract h1 (-1)
  have h3 : Subsingleton (homology (link L (s.image ι)) (-1)) := by
    refine hc.2 _ hL (-1) ?_
    have hv : (t \ s.image ι) ∈ link L (s.image ι) := mem_link.2 ⟨h.hL.2 t ht _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset hst]⟩
    have hpos : 0 < (t \ s.image ι).card := by
      rw [Finset.card_pos, Finset.sdiff_nonempty]
      exact fun h' => hne (Finset.Subset.antisymm hst h')
    have h4 := Finset.le_sup (f := Finset.card) hv
    unfold dim
    omega
  have h5 : Subsingleton (homology (link K s) (-1)) := ⟨fun x y => by
    have h2 := LinearMap.congr_fun hr
    rw [← LinearMap.id_apply (R := ℤ) x, ← LinearMap.id_apply (R := ℤ) y, ← h2 x, ← h2 y]
    exact congrArg r (Subsingleton.elim _ _)⟩
  rw [link_facet h.hK h1 h2] at h5
  exact F1.Sphere.homology_empty_neg1_not_subsingleton h5

theorem exists_top {V : Type} [LinearOrder V] {K : Finset (Finset V)} (hK : IsComplex K) : ∃ s ∈ facets K, (s.card : ℤ) - 1 = dim K := by
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup K ⟨∅, hK.1⟩ Finset.card
  refine ⟨s, Finset.mem_filter.2 ⟨hs, fun t ht hst => Finset.eq_of_subset_of_card_le hst ?_⟩, ?_⟩
  · rw [← he]; exact Finset.le_sup (f := Finset.card) ht
  · unfold dim; rw [he]

/-- the dimension does not change -/
theorem RD.dim_eq (h : RD L K ι p F) (hc : IsCM L) : dim K = dim L := by
  obtain ⟨s, hs, he⟩ := exists_top h.hK
  have h1 := F31.PureGlue.isPure_of_isCM _ hc _ (h.facet_up hc hs)
  have h2 := (Finset.mem_filter.1 hs).1
  rw [Finset.card_image_of_injOn fun a ha b hb e => h.injOn h2 a ha b hb e] at h1
  rw [← he, h1]

end Abs

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Defs
variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- a vertex with a positive root gets the colour `(m + 1) / 2` (the centre of the `m = 2 k + 1` copies); a vertex with a negative simple root does not change. -/
noncomputable def mid (cs : CoxeterSystem M W) (m : ℕ) (v : FUSS.FussVtx B) : FUSS.FussVtx B := if v.root ∈ positiveRoots cs then ⟨v.root, (m + 1) / 2, v.pt⟩ else v

theorem mid_in {cs : CoxeterSystem M W} (m : ℕ) {v : FUSS.FussVtx B} (h : v.root ∈ positiveRoots cs) : mid cs m v = ⟨v.root, (m + 1) / 2, v.pt⟩ := if_pos h
theorem mid_out {cs : CoxeterSystem M W} (m : ℕ) {v : FUSS.FussVtx B} (h : v.root ∉ positiveRoots cs) : mid cs m v = v := if_neg h

/-- the map `ι` of the atoms: each vertex of the atom goes to the centre copy -/
noncomputable def iota (cs : CoxeterSystem M W) (m : ℕ) (a : AtomOf (FUSS.FussVtx B)) : AtomOf (FUSS.FussVtx B) := ⟨a.val.image (mid cs m)⟩

/-- For every finite irreducible Coxeter system, both colourings, every set `A` of vectors with flat `Y`, every `w` and every odd `m`: the centre-copy map `ι`
embeds `K_S(1)` in `K_S(m)`, and for each face `s` of `K_S(1)` (the empty face included) and each `n`, `H~_n(lk(s, K_S(1)); ℤ)` is a direct summand of `H~_n(lk(ι s, K_S(m)); ℤ)`. -/
def THMR_S : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m →
      LinkSummand (R3EVEN.KG cs χ 1 (R3EVEN.fuS χ 1) A w) (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w) (iota cs m)

/-- Cohen-Macaulayness goes down from each odd level to level one, and the dimension is the same. -/
def THMR1_S : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m → IsCM (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w) →
      IsCM (R3EVEN.KG cs χ 1 (R3EVEN.fuS χ 1) A w) ∧ dim (R3EVEN.KG cs χ 1 (R3EVEN.fuS χ 1) A w) = dim (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w)

end Defs

section Grp
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

include hχ in
theorem mid_psi {k : ℕ} (w : Q.G) {c : Finset Vx} (hc : c ∈ P1OF.cpfL Q.cs χ 1) (hT : c.image (Tw Q χ 1 false w) = c) {v : Vx} (hv : v ∈ c) :
    mid Q.cs (2 * k + 1) v = psi Q k false v := by
  obtain ⟨y, p, hy, rfl⟩ := lvl1 Q hχ false w hc hT hv
  have h3 := psi_cv Q k false hy p
  rw [h3]
  obtain ⟨b, c⟩ := y
  have hc : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rcases good_S Q hy with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ <;> dsimp only at h1 h2 <;> subst h2
  · obtain ⟨j, hj, rfl⟩ := h1
    have e1 : (cv Q 1 ((simpleRoot j, 2), p)) = ⟨-simpleRoot j, 1, p⟩ := by unfold cv icode; rw [if_neg (by dsimp only; omega)]
    rw [e1, mid_out (cs := Q.cs) (v := ⟨-simpleRoot j, 1, p⟩) _ (neg_not_pos Q j), show ODDLEM.kap k false ((simpleRoot j : Q.B →₀ ℝ), 2) = (simpleRoot j, 2 * k + 1 + 1) by simp [ODDLEM.kap, kc]]
    unfold cv icode
    rw [if_neg (by dsimp only; omega)]
    simp [ODDLEM.sg]
  · have e1 : (cv Q 1 ((b, 1), p)) = ⟨b, 1, p⟩ := by unfold cv icode; rw [if_pos (by dsimp only; omega)]
    rw [e1, mid_in (cs := Q.cs) (v := ⟨b, 1, p⟩) _ h1, hc, show ODDLEM.kap k false (b, 1) = (b, k + 1) by simp [ODDLEM.kap, kc]]
    unfold cv icode
    rw [if_pos (by dsimp only; omega)]
    simp [ODDLEM.sg]

include hχ in
theorem mid_one (w : Q.G) {c : Finset Vx} (hc : c ∈ P1OF.cpfL Q.cs χ 1) (hT : c.image (Tw Q χ 1 false w) = c) {v : Vx} (hv : v ∈ c) :
    mid Q.cs 1 v = v := by
  obtain ⟨y, p, hy, rfl⟩ := lvl1 Q hχ false w hc hT hv
  obtain ⟨b, c⟩ := y
  rcases good_S Q hy with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ <;> dsimp only at h1 h2 <;> subst h2
  · obtain ⟨j, hj, rfl⟩ := h1
    have e1 : (cv Q 1 ((simpleRoot j, 2), p)) = ⟨-simpleRoot j, 1, p⟩ := by unfold cv icode; rw [if_neg (by dsimp only; omega)]
    rw [e1, mid_out (cs := Q.cs) (v := ⟨-simpleRoot j, 1, p⟩) _ (neg_not_pos Q j)]
  · have e1 : (cv Q 1 ((b, 1), p)) = ⟨b, 1, p⟩ := by unfold cv icode; rw [if_pos (by dsimp only; omega)]
    rw [e1, mid_in (cs := Q.cs) (v := ⟨b, 1, p⟩) _ h1]

include hχ in
theorem rs_core (A : Set (Q.B →₀ ℝ)) (w : Q.G) {m : ℕ} (ho : Odd m) :
    LinkSummand (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuS χ 1) A w) (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) (iota Q.cs m) ∧
      (IsCM (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) →
        IsCM (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuS χ 1) A w) ∧ dim (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuS χ 1) A w) = dim (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w)) := by
  obtain ⟨k, rfl⟩ := ho
  have hK : IsComplex (orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w)) := OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ le_rfl A)
  have hv : ∀ a, {a} ∈ orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w) → a.val ∈ P1OF.cpfL Q.cs χ 1 ∧ a.val.image (Tw Q χ 1 false w) = a.val := by
    intro a ha
    have h1 := mem_atoms_iff.1 (val_atom ha (Finset.mem_singleton_self a))
    exact ⟨((mem_Yf Q).1 h1.1).1, h1.2.2.1⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨LinkSummand.congr hK (LinkSummand.refl _) fun a ha => ?_, fun h => ⟨h, rfl⟩⟩
    obtain ⟨h1, h2⟩ := hv a ha
    refine atom_ext ?_
    change a.val.image (mid Q.cs 1) = a.val
    conv_rhs => rw [← Finset.image_id (s := a.val)]
    exact Finset.image_congr fun v hv => mid_one Q hχ w h1 h2 hv
  · have h := rd_level Q hχ hk w A
    refine ⟨LinkSummand.congr hK h.ls fun a ha => ?_, fun hc => ⟨h.cm_down hc, h.dim_eq hc⟩⟩
    obtain ⟨h1, h2⟩ := hv a ha
    refine atom_ext ?_
    exact Finset.image_congr fun v hv => mid_psi Q hχ w h1 h2 hv

end Grp

theorem unitProof_THMR_S : THMR_S := by
  intro B W _ _ M _ _ cs hirr χ A w m ho
  convert (rs_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl A w ho).1

theorem unitProof_THMR1_S : THMR1_S := by
  intro B W _ _ M _ _ cs hirr χ A w m ho hc
  convert (rs_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl A w ho).2 (by convert hc)

end CMDOWN

namespace CMDOWN

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Fill
variable (Q : CoxFactor)

local notation "Vs" => Q.B →₀ ℝ
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

/-- **a full face of a moved space**: a moved space is the span of a level one face of positive roots -/
theorem fill {U : Submodule ℝ Vs} (hN : Nc Q U) : ∃ T, Gc Q T ∧ (∀ b ∈ T, b ∈ U) ∧ ∀ y ∈ U, y ∈ Submodule.span ℝ (T : Set Vs) := by
  classical
  let P : Finset Vs → Prop := fun T => Gc Q T ∧ ∀ b ∈ T, b ∈ U
  have hsub : ∀ T, Gc Q T → T ⊆ aPos Q.cs := fun T h b hb => (F16.mem_aPos Q.cs b).2 (Or.inl (h.1 b hb))
  have hX' : ∅ ∈ (aPos Q.cs).powerset.filter P := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), ⟨by simp, by simp⟩, by simp⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨∅, hX'⟩
  obtain ⟨h1, h3⟩ := (Finset.mem_filter.1 hT).2
  refine ⟨T, h1, h3, fun y hy => ?_⟩
  by_contra hn
  obtain ⟨b, hb, hbU, hz⟩ : ∃ b, IsPosRoot Q b ∧ b ∈ U ∧ b ∉ Submodule.span ℝ (T : Set Vs) := by
    by_contra hall
    push Not at hall
    obtain ⟨⟨v, hv⟩, -⟩ := hN
    have h5 : Submodule.span ℝ {b | IsPosRoot Q b ∧ b ∈ U} ≤ Submodule.span ℝ (T : Set Vs) := Submodule.span_le.2 fun b hb => hall b hb.1 hb.2
    exact hn (h5 (root_span Q hv hy))
  set x := ∑ t ∈ T, t with hx
  have step : ∀ n : ℕ, ∃ T', Gc Q T' ∧ (∀ b ∈ T', b ∈ U) ∧ ∃ s : Vs → ℝ, (∀ b ∈ T', 0 < s b) ∧ x + (1 / ((n : ℝ) + 1)) • b = ∑ b ∈ T', s b • b := by
    intro n
    have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨T', c1, c2, s, c3, c4⟩ := cone Q hN.2 (T.disjSum (Finset.univ : Finset Unit)) (Sum.elim (fun t : Vs => t) fun _ => b)
      (Sum.elim (fun _ => 1) fun _ => 1 / ((n : ℝ) + 1)) (by
        rintro (t | c) hi
        · have ht := Finset.inl_mem_disjSum.1 hi
          exact ⟨h1.1 t ht, h3 t ht⟩
        · exact ⟨hb, hbU⟩) (by
        rintro (t | c) hi
        · exact zero_le_one
        · exact hε)
    refine ⟨T', c1, c2, s, c3, ?_⟩
    rw [← c4, Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, one_smul, Finset.univ_unique, Finset.sum_singleton]
    rw [hx]
  choose F f1 f2 s f4 f5 using step
  let G : ℕ → (aPos Q.cs).powerset := fun n => ⟨F n, Finset.mem_powerset.2 (hsub _ (f1 n))⟩
  obtain ⟨T', hinf⟩ := Finite.exists_infinite_fiber G
  have hS : (G ⁻¹' {T'}).Infinite := Set.infinite_coe_iff.1 hinf
  have hF : ∀ n ∈ G ⁻¹' {T'}, F n = T'.1 := fun n hn => congrArg Subtype.val hn
  obtain ⟨n1, hn1⟩ := hS.nonempty
  obtain ⟨n2, hn2, hlt⟩ := hS.exists_gt n1
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have hel : e n2 < e n1 := by
    have : (n1 : ℝ) < n2 := by exact_mod_cast hlt
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hd : e n1 - e n2 ≠ 0 := (sub_pos.2 hel).ne'
  have g1 : Gc Q T'.1 := hF n1 hn1 ▸ f1 n1
  have g5 : ∀ n ∈ G ⁻¹' {T'}, x + e n • b = ∑ b ∈ T'.1, s n b • b := fun n hn => by rw [← hF n hn]; exact f5 n
  have g4 : ∀ n ∈ G ⁻¹' {T'}, ∀ b ∈ T'.1, 0 < s n b := fun n hn b hb => f4 n b (by rw [hF n hn]; exact hb)
  let r : Vs → ℝ := fun b => (e n1 - e n2)⁻¹ * (s n1 b - s n2 b)
  let p : Vs → ℝ := fun b => s n1 b - e n1 * r b
  have hr : ∑ b ∈ T'.1, r b • b = b := by
    have h5 : ∑ b ∈ T'.1, r b • b = (e n1 - e n2)⁻¹ • (∑ b ∈ T'.1, s n1 b • b - ∑ b ∈ T'.1, s n2 b • b) := by
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [← sub_smul, smul_smul]
    rw [h5, ← g5 n1 hn1, ← g5 n2 hn2, add_sub_add_left_eq_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hp : ∑ b ∈ T'.1, p b • b = x := by
    have h5 : ∑ b ∈ T'.1, p b • b = ∑ b ∈ T'.1, s n1 b • b - e n1 • ∑ b ∈ T'.1, r b • b := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [sub_smul, smul_smul]
    rw [h5, hr, ← g5 n1 hn1, add_sub_cancel_right]
  have hpn : ∀ b ∈ T'.1, 0 ≤ p b := by
    intro b hb
    by_contra hneg
    push Not at hneg
    obtain ⟨N, hN'⟩ := exists_nat_gt (|r b| / -p b)
    obtain ⟨n, hn, hNn⟩ := hS.exists_gt N
    have h5 := gc_zero Q g1 (fun b => s n b - (p b + e n * r b)) (by
      have h6 : ∑ b ∈ T'.1, (s n b - (p b + e n * r b)) • b = ∑ b ∈ T'.1, s n b • b - (∑ b ∈ T'.1, p b • b + e n • ∑ b ∈ T'.1, r b • b) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [sub_smul, _root_.add_smul, smul_smul]
      rw [h6, hr, hp, g5 n hn, sub_self]) b hb
    have h7 := g4 n hn b hb
    have h8 : |r b| < -p b * ((n : ℝ) + 1) := by
      have h9 : (N : ℝ) < n := by exact_mod_cast hNn
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < -p b)).1 hN'
      nlinarith
    have h9 : e n * r b < -p b := by
      have h10 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [he]
      dsimp only
      rw [one_div, inv_mul_lt_iff₀ h10]
      have := le_abs_self (r b)
      linarith
    linarith
  have hTT : T ⊆ T'.1 := by
    intro t ht
    have h5 := gc_uniq Q h1 g1 (fun _ => 1) p (fun _ _ => zero_le_one) hpn (by rw [hp, hx]; exact Finset.sum_congr rfl fun b _ => one_smul ℝ b) t
    rw [if_pos ht] at h5
    by_contra hnt
    rw [if_neg hnt] at h5
    exact one_ne_zero h5
  have hne : T ≠ T'.1 := by
    intro h5
    apply hz
    rw [← hr, h5]
    exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span hb)
  have h6 := hmax T'.1 (Finset.mem_filter.2 ⟨T'.2, g1, hF n1 hn1 ▸ f2 n1⟩)
  exact absurd (Finset.card_lt_card (lt_of_le_of_ne hTT hne)) (not_lt.2 h6)

/-- zeros of the form `E` pass to spans, on the right -/
theorem Ez_right {D : Finset Lb} {a : Vs} (h : ∀ x ∈ D, E Q true a x.1 = 0) : ∀ y ∈ Sp Q D, E Q true a y = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨x, hx, rfl⟩ := hy; exact h x hx
  | zero => exact E0 Q a
  | add y z _ _ h1 h2 => rw [Ea, h1, h2, _root_.add_zero]
  | smul c y _ h1 => rw [Es, h1, mul_zero]

/-- zeros of the form `E` pass to spans, on the left -/
theorem Ez_left {D : Finset Lb} {a : Vs} (h : ∀ x ∈ D, E Q true x.1 a = 0) : ∀ y ∈ Sp Q D, E Q true y a = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨x, hx, rfl⟩ := hy; exact h x hx
  | zero => exact oE Q a
  | add y z _ _ h1 h2 => rw [aE, h1, h2, _root_.add_zero]
  | smul c y _ h1 => rw [sE, h1, mul_zero]

theorem Ez_col {D : Finset Lb} {a : Vs} (h : ∀ x ∈ D, E Q true (col Q true x.1) a = 0) : ∀ y ∈ Sp Q D, E Q true (col Q true y) a = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨x, hx, rfl⟩ := hy; exact h x hx
  | zero => rw [map_zero]; exact oE Q a
  | add y z _ _ h1 h2 => rw [map_add, aE, h1, h2, _root_.add_zero]
  | smul c y _ h1 => rw [map_smul, sE, h1, mul_zero]

theorem pos_ne {b : Vs} (h : IsPosRoot Q b) : b ≠ 0 := by
  intro h0
  have h1 := Eself Q h.1
  rw [h0, E0] at h1
  norm_num at h1

/-- the positive labels of a stable face at level `2 k + 1` give positive labels with the same span at each level `2 l + 1`, `l ≥ 1`, and labels above the centre
exist on both sides or on none -/
theorem transfer {k l : ℕ} (hl : 1 ≤ l) {w z : Q.G} {h : Finset Lb} (hf : Face Q (2 * k + 1) true h) (hg : ∀ x ∈ h, Gd Q (2 * k + 1) w z h x) :
    ∃ D : Finset Lb, (∀ x ∈ D, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 * l + 1 ∧ x.1 ∈ Sp Q (pl Q (2 * k + 1) h) ∧ (col Q true x.1, 2 * l + 1 + 1 - x.2) ∈ D) ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → Rel Q true x y) ∧ Sp Q D = Sp Q (pl Q (2 * k + 1) h) ∧ ((∃ x ∈ D, l + 1 < x.2) ↔ ∃ x ∈ pl Q (2 * k + 1) h, k + 1 < x.2) := by
  classical
  set P := pl Q (2 * k + 1) h with hP
  have hp : ∀ x ∈ P, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 * k + 1 ∧ (col Q true x.1, 2 * k + 1 + 1 - x.2) ∈ P := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_pl Q).1 hx
    rcases hg x h1 with ⟨h4, -⟩ | ⟨-, -, h4, h5, -⟩
    · omega
    · exact ⟨h4, h2, h3, (mem_pl Q).2 ⟨h5, by dsimp only; omega⟩⟩
  have hR : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Rel Q true x y := fun x hx y hy => hf.2 x ((mem_pl Q).1 hx).1 y ((mem_pl Q).1 hy).1
  let U := P.filter fun x => k + 1 < x.2
  let X := P.filter fun x => x.2 = k + 1
  have hU : ∀ x ∈ U, x ∈ P ∧ k + 1 < x.2 := fun x hx => Finset.mem_filter.1 hx
  have hX : ∀ x ∈ X, x ∈ P ∧ x.2 = k + 1 := fun x hx => Finset.mem_filter.1 hx
  have lt0 : ∀ x ∈ P, ∀ y ∈ P, x.2 < y.2 → E Q true x.1 y.1 = 0 := fun x hx y hy hlt => (hR x hx y hy fun he => by rw [he] at hlt; exact lt_irrefl _ hlt).1 hlt
  have hUU : Sp Q U ≤ Sp Q P := Submodule.span_mono (by rintro b ⟨x, hx, rfl⟩; exact ⟨x, (hU x hx).1, rfl⟩)
  -- (i) and (ii)
  have i1 : ∀ y ∈ Sp Q U, ∀ y' ∈ Sp Q U, E Q true (col Q true y) y' = 0 := by
    intro y hy y' hy'
    refine Ez_col Q (fun x hx => Ez_right Q (fun x' hx' => ?_) y' hy') y hy
    exact lt0 _ (hp x (hU x hx).1).2.2.2 x' (hU x' hx').1 (by have := (hU x hx).2; have := (hU x' hx').2; dsimp only; omega)
  have i2 : ∀ y ∈ Sp Q U, ∀ c ∈ X, E Q true (col Q true y) c.1 = 0 := by
    intro y hy c hc
    refine Ez_col Q (fun x hx => ?_) y hy
    exact lt0 _ (hp x (hU x hx).1).2.2.2 c (hX c hc).1 (by have := (hU x hx).2; have := (hX c hc).2; dsimp only; omega)
  have i3 : ∀ y ∈ Sp Q U, ∀ c ∈ X, E Q true c.1 y = 0 := by
    intro y hy c hc
    refine Ez_right Q (fun x hx => ?_) y hy
    exact lt0 c (hX c hc).1 x (hU x hx).1 (by have := (hU x hx).2; have := (hX c hc).2; omega)
  -- the full face of the upper labels
  obtain ⟨u, u1, u2, -⟩ := frame_mov Q U (fun x hx => (hp x (hU x hx).1).1.1) (face_ord Q hf (fun x hx => ((mem_pl Q).1 (hU x hx).1).1) fun x hx => ⟨(hp x (hU x hx).1).1, (hp x (hU x hx).1).2.1⟩)
  obtain ⟨T, t1, t2, t3⟩ := fill Q (U := Sp Q U) (u2 ▸ nc_mov Q u1)
  have qpos : ∀ b ∈ T, IsPosRoot Q (col Q true b) := by
    intro b hb
    refine col_pos Q (t1.1 b hb) ?_
    rintro j hj rfl
    have h1 := i1 _ (t2 _ hb) _ (t2 _ hb)
    rw [col_simple Q hj, neg_E, Eself Q (simple_pos Q j).1] at h1
    norm_num at h1
  let D : Finset Lb := (T.image fun b => (b, l + 2)) ∪ (T.image fun b => (col Q true b, l)) ∪ X.image fun x => (x.1, l + 1)
  have memD : ∀ x, x ∈ D ↔ (x.1 ∈ T ∧ x.2 = l + 2) ∨ (col Q true x.1 ∈ T ∧ x.2 = l) ∨ ((x.1, k + 1) ∈ X ∧ x.2 = l + 1) := by
    intro x
    change x ∈ (T.image fun b => (b, l + 2)) ∪ (T.image fun b => (col Q true b, l)) ∪ X.image (fun x => (x.1, l + 1)) ↔ _
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ((⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨y, hy, rfl⟩)
      · exact Or.inl ⟨hb, rfl⟩
      · exact Or.inr (Or.inl ⟨by dsimp only; rw [col_col]; exact hb, rfl⟩)
      · have : y = (y.1, k + 1) := Prod.ext rfl (hX y hy).2
        exact Or.inr (Or.inr ⟨this ▸ hy, rfl⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl ⟨x.1, h1, Prod.ext rfl h2.symm⟩)
      · exact Or.inl (Or.inr ⟨_, h1, Prod.ext (col_col Q true x.1) h2.symm⟩)
      · exact Or.inr ⟨_, h1, Prod.ext rfl h2.symm⟩
  have stab : ∀ y ∈ Sp Q P, col Q true y ∈ Sp Q P := by
    intro y hy
    have h1 : Sp Q P ≤ (Sp Q P).comap (col Q true) := Submodule.span_le.2 (by
      rintro b ⟨x, hx, rfl⟩; exact Submodule.subset_span ⟨_, (hp x hx).2.2.2, rfl⟩)
    exact h1 hy
  have hD : ∀ x ∈ D, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 * l + 1 ∧ x.1 ∈ Sp Q P ∧ (col Q true x.1, 2 * l + 1 + 1 - x.2) ∈ D := by
    intro x hx
    rcases (memD x).1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨t1.1 _ h1, by omega, by omega, hUU (t2 _ h1), (memD _).2 (Or.inr (Or.inl ⟨by dsimp only; rw [col_col]; exact h1, by dsimp only; omega⟩))⟩
    · refine ⟨?_, by omega, by omega, ?_, (memD _).2 (Or.inl ⟨h1, by dsimp only; omega⟩)⟩
      · have := qpos _ h1; rwa [col_col] at this
      · have := stab _ (hUU (t2 _ h1)); rwa [col_col] at this
    · obtain ⟨p1, p2, p3, p4⟩ := hp _ (hX _ h1).1
      refine ⟨p1, by omega, by omega, Submodule.subset_span ⟨_, (hX _ h1).1, rfl⟩, (memD _).2 (Or.inr (Or.inr ⟨Finset.mem_filter.2 ⟨?_, rfl⟩, by dsimp only; omega⟩))⟩
      have e : 2 * k + 1 + 1 - (k + 1) = k + 1 := by omega
      dsimp only at p4 ⊢
      rwa [e] at p4
  refine ⟨D, hD, ?_, le_antisymm ?_ ?_, ?_⟩
  · have main : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (x.2 < y.2 → E Q true x.1 y.1 = 0) ∧ (x.2 = y.2 → 0 ≤ E Q true x.1 y.1) := by
      intro x hx y hy hne
      have hne' : x.2 = y.2 → x.1 ≠ y.1 := fun h1 h2 => hne (Prod.ext h2 h1)
      rcases (memD x).1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases (memD y).1 hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        refine ⟨fun hlt => ?_, fun heq => ?_⟩ <;> try omega
      · exact t1.2 _ h1 _ h3 (hne' heq)
      · have := i1 _ (t2 _ h1) _ (t2 _ h3); rwa [col_col] at this
      · rw [← E_colcol]
        exact t1.2 _ h3 _ h1 fun h => hne' heq (by rw [← col_col Q true x.1, ← h, col_col])
      · have := i2 _ (t2 _ h1) _ h3; rwa [col_col] at this
      · exact i3 _ (t2 _ h3) (x.1, k + 1) h1
      · exact ((hR (x.1, k + 1) (hX _ h1).1 (y.1, k + 1) (hX _ h3).1 fun h => hne' heq (Prod.mk.inj h).1).2.2 rfl).1
    intro x hx y hy hne
    exact ⟨(main x hx y hy hne).1, (main y hy x hx hne.symm).1, fun h => ⟨(main x hx y hy hne).2 h, (main y hy x hx hne.symm).2 h.symm⟩⟩
  · refine Submodule.span_le.2 ?_
    rintro b ⟨x, hx, rfl⟩
    exact (hD x hx).2.2.2.1
  · have hT : ∀ y ∈ Sp Q U, y ∈ Sp Q D ∧ col Q true y ∈ Sp Q D := by
      intro y hy
      have h1 : Submodule.span ℝ (T : Set Vs) ≤ Sp Q D ⊓ (Sp Q D).comap (col Q true) := Submodule.span_le.2 fun b hb =>
        ⟨Submodule.subset_span ⟨(b, l + 2), (memD _).2 (Or.inl ⟨hb, rfl⟩), rfl⟩,
          Submodule.subset_span ⟨(col Q true b, l), (memD _).2 (Or.inr (Or.inl ⟨by dsimp only; rw [col_col]; exact hb, rfl⟩)), rfl⟩⟩
      exact h1 (t3 y hy)
    refine Submodule.span_le.2 ?_
    rintro b ⟨x, hx, rfl⟩
    rcases Nat.lt_trichotomy x.2 (k + 1) with h1 | h1 | h1
    · have h2 : (col Q true x.1, 2 * k + 1 + 1 - x.2) ∈ U := Finset.mem_filter.2 ⟨(hp x hx).2.2.2, by dsimp only; omega⟩
      have h3 := (hT _ (Submodule.subset_span ⟨_, h2, rfl⟩)).2
      dsimp only at h3
      rwa [col_col] at h3
    · have hx' : x = (x.1, k + 1) := Prod.ext rfl h1
      exact Submodule.subset_span ⟨(x.1, l + 1), (memD _).2 (Or.inr (Or.inr ⟨Finset.mem_filter.2 ⟨hx' ▸ hx, rfl⟩, rfl⟩)), rfl⟩
    · exact (hT _ (Submodule.subset_span ⟨x, Finset.mem_filter.2 ⟨hx, h1⟩, rfl⟩)).1
  · constructor
    · rintro ⟨x, hx, hlt⟩
      rcases (memD x).1 hx with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
      · by_contra hn
        have hU0 : U = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => hn ⟨y, hU y hy⟩
        have h3 := t2 _ h1
        rw [hU0] at h3
        have h4 : Sp Q (∅ : Finset Lb) = ⊥ := Submodule.span_eq_bot.2 (by rintro b ⟨y, hy, -⟩; exact absurd hy (Finset.notMem_empty y))
        rw [h4] at h3
        exact pos_ne Q (t1.1 _ h1) ((Submodule.mem_bot ℝ).1 h3)
      · omega
      · omega
    · rintro ⟨x, hx, hlt⟩
      have h1 := t3 _ (Submodule.subset_span ⟨x, Finset.mem_filter.2 ⟨hx, hlt⟩, rfl⟩)
      obtain ⟨b, hb⟩ : T.Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.1 hn, Finset.coe_empty, Submodule.span_empty] at h1
        exact pos_ne Q (hp x hx).1 ((Submodule.mem_bot ℝ).1 h1)
      exact ⟨(b, l + 2), (memD _).2 (Or.inl ⟨hb, rfl⟩), by dsimp only; omega⟩

end Fill

section Defs
variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `(N, V, g)` is the frame `(N_f, V_f, g)` of a stable face `[f, g]` at level `m`, all of whose points lie in `Y`, that is, of a simplex of `K_S(m)`. -/
def Realized [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) (N : Finset B) (V : Submodule ℝ (B →₀ ℝ)) (g : W) : Prop :=
  ∃ s ∈ R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w, ∃ f ∈ P1OF.gammaP χ m, s.biUnion AtomOf.val = P1OF.pf χ f g ∧ negJ χ f = N ∧ rootSp cs f = V

/-- one of its labels is a positive root in a copy above the centre copy `(m + 1) / 2` -/
def HasOuter (cs : CoxeterSystem M W) (m : ℕ) (s : Finset (AtomOf (FUSS.FussVtx B))) : Prop := ∃ a ∈ s, ∃ v ∈ a.val, v.root ∈ positiveRoots cs ∧ (m + 1) / 2 < v.colour

/-- if `K_S(1)` is pure and `s` is a facet of `K_S(m)` with an outer pair, then `s` has the largest number of
vertices of a simplex of `K_S(m)`. This is a definition; the sentence is not proved here. -/
def O3 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) : Prop :=
  IsPure (R3EVEN.KG cs χ 1 (R3EVEN.fuS χ 1) A w) → ∀ s ∈ facets (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w), HasOuter cs m s → (s.card : ℤ) - 1 = dim (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w)

/-- all odd levels `m ≥ 3` have the same frames. For every finite irreducible Coxeter system, both colourings, every set `A` of vectors with flat `Y`, every `w` and all odd
`m, m' ≥ 3`: a triple `(N, V, g)` is the frame of a simplex of `K_S(m)` if and only if it is the frame of a simplex of `K_S(m')`; the two complexes have the same set of numbers of vertices
of facets; they have the same dimension; one is pure if and only if the other is; -/
def THMM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m m' : ℕ), Odd m → 3 ≤ m → Odd m' → 3 ≤ m' →
      (∀ N V g, Realized χ A w m N V g ↔ Realized χ A w m' N V g) ∧
      (∀ n : ℕ, (∃ s ∈ facets (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w), s.card = n) ↔ ∃ s ∈ facets (R3EVEN.KG cs χ m' (R3EVEN.fuS χ m') A w), s.card = n) ∧
      dim (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w) = dim (R3EVEN.KG cs χ m' (R3EVEN.fuS χ m') A w) ∧
      (IsPure (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w) ↔ IsPure (R3EVEN.KG cs χ m' (R3EVEN.fuS χ m') A w)) ∧
      (O3 χ A w m ↔ O3 χ A w m')

end Defs

section Mm
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

variable {m : ℕ}

include hχ in
/-- a coded face is the coded form of a face of the cluster complex -/
theorem uncode (hm : 1 ≤ m) {h : Finset Lb} (hf : Face Q m true h) (z : Q.G) :
    ∃ f ∈ P1OF.gammaP χ m, P1OF.pf χ f z = fc Q m h z ∧ negJ χ f = Nh Q m h ∧ rootSp Q.cs f = Sp Q (pl Q m h) := by
  classical
  have hc : ∀ x ∈ h, code Q m (icode Q m x) = x := fun x hx => cod_code Q m (icode_cod Q m (hf.1 x hx))
  have hi : (h.image (icode Q m)).image (code Q m) = h := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := h)]
    exact Finset.image_congr fun x hx => hc x hx
  have hfg : h.image (icode Q m) ∈ P1OF.gammaP χ m := by
    rw [gammaP_eq Q hχ]
    refine (P1MK.mem_gamma Q m hm).2 ⟨fun a ha => ?_, by rw [hi]; exact hf⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    rw [P1MK.mem_labels Q m hm, hc x hx]
    exact icode_cod Q m (hf.1 x hx)
  obtain ⟨h', p1, p2, p3, p4, -⟩ := coded Q hχ hm hfg z
  have e := pf_fc Q hχ hm hf.1 z
  have he : fc Q m h' z = fc Q m h z := p2.symm.trans e
  have sub : ∀ {a b : Finset Lb}, Face Q m true a → Face Q m true b → fc Q m a z = fc Q m b z → a ⊆ b := by
    intro a b ha hb he x hx
    have h1 : io Q m z x ∈ fc Q m b z := by rw [← he]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨y, hy, h2⟩ := Finset.mem_image.1 h1
    rw [← (io_inj Q (hb.1 y hy) (ha.1 x hx) h2).1]; exact hy
  have hh : h' = h := Finset.Subset.antisymm (sub p1 hf he) (sub hf p1 he.symm)
  subst hh
  exact ⟨_, hfg, e, p3, p4⟩

include hχ in
/-- a simplex at an odd level gives a simplex with the same frame at each odd level at least three -/
theorem same_frame {k l : ℕ} (hl : 1 ≤ l) (A : Set Vs) (w : Q.G) {h : Finset Lb} {z : Q.G} (hf : Face Q (2 * k + 1) true h) (hg : ∀ x ∈ h, Gd Q (2 * k + 1) w z h x)
    (hF : Fr Q A w (Nh Q (2 * k + 1) h) (Sp Q (pl Q (2 * k + 1) h)) z) :
    ∃ s ∈ orbitC (R3EVEN.cpfmY Q.cs χ (2 * l + 1) A) (Tw Q χ (2 * l + 1) false w), ∃ h', Face Q (2 * l + 1) true h' ∧ s.biUnion AtomOf.val = fc Q (2 * l + 1) h' z ∧
      Nh Q (2 * l + 1) h' = Nh Q (2 * k + 1) h ∧ Sp Q (pl Q (2 * l + 1) h') = Sp Q (pl Q (2 * k + 1) h) ∧ (∀ x ∈ h', Gd Q (2 * l + 1) w z h' x) ∧
        ((∃ x ∈ pl Q (2 * l + 1) h', l + 1 < x.2) ↔ ∃ x ∈ pl Q (2 * k + 1) h, k + 1 < x.2) := by
  obtain ⟨D, d1, d2, d3, d4⟩ := transfer Q hl hf hg
  have hm : 1 ≤ 2 * l + 1 := by omega
  obtain ⟨p1, p2, p3⟩ := face_of Q hm hF d1 d2
  have hY := (mem_Yf Q).2 ⟨fc_cpf Q hχ hm p1 z, p3⟩
  have hst := gd_stable Q hχ hm (z := z) p2
  have e : pl Q (2 * l + 1) (lb Q (2 * l + 1) D (Nh Q (2 * k + 1) h)) = D := by
    ext x
    rw [mem_pl, mem_lb]
    constructor
    · rintro ⟨h1 | ⟨j, h1, rfl⟩, h2, h3⟩
      · exact h1
      · dsimp only at h3; omega
    · intro h1; exact ⟨Or.inl h1, (d1 x h1).2.1, (d1 x h1).2.2.1⟩
  refine ⟨_, os_mem (Yf_cx Q hχ hm A) hY hst.1 hst.2, _, p1, os_union hst.1, ?_, by rw [e, d3], p2, by rw [e]; exact d4⟩
  ext j
  rw [mem_Nh, mem_lb]
  constructor
  · rintro ⟨h1, h2 | ⟨j', h2, h3⟩⟩
    · have := (d1 _ h2).2.2.1; dsimp only at this; omega
    · rw [← simple_inj Q (congrArg Prod.fst h3)]; exact h2
  · intro h1; exact ⟨((mem_Nh Q).1 h1).1, Or.inr ⟨j, h1, rfl⟩⟩

/-- the outer pairs in the coded form -/
theorem outer_iff {k : ℕ} {w z : Q.G} {h : Finset Lb} (hg : ∀ x ∈ h, Gd Q (2 * k + 1) w z h x) {s : Finset (AtomOf Vx)} (hu : s.biUnion AtomOf.val = fc Q (2 * k + 1) h z) :
    HasOuter Q.cs (2 * k + 1) s ↔ ∃ x ∈ pl Q (2 * k + 1) h, k + 1 < x.2 := by
  have e : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hr : ∀ x : Lb, (1 ≤ x.2 ∧ x.2 ≤ 2 * k + 1) → icode Q (2 * k + 1) x = x := fun x hx => by unfold icode; rw [if_pos hx]
  constructor
  · rintro ⟨a, ha, v, hv, h1, h2⟩
    have h3 : v ∈ fc Q (2 * k + 1) h z := by rw [← hu]; exact Finset.mem_biUnion.2 ⟨a, ha, hv⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h3
    change IsPosRoot Q (icode Q (2 * k + 1) x).1 at h1
    change (2 * k + 1 + 1) / 2 < (icode Q (2 * k + 1) x).2 at h2
    rcases hg x hx with ⟨h4, j, -, h5, -⟩ | ⟨h4, h5, -⟩
    · have h6 : x = (simpleRoot j, 2 * k + 1 + 1) := Prod.ext h5 h4
      rw [h6, root_last] at h1
      exact absurd h1 (neg_not_pos Q j)
    · rw [hr x ⟨h4, h5⟩] at h2
      exact ⟨x, (mem_pl Q).2 ⟨hx, h4, h5⟩, by omega⟩
  · rintro ⟨x, hx, h1⟩
    obtain ⟨h2, h3⟩ := (mem_pl Q).1 hx
    have h4 : io Q (2 * k + 1) z x ∈ s.biUnion AtomOf.val := by rw [hu]; exact Finset.mem_image_of_mem _ h2
    obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.1 h4
    refine ⟨a, ha, _, hv, ?_, ?_⟩
    · change IsPosRoot Q (icode Q (2 * k + 1) x).1
      rw [hr x h3]
      rcases hg x h2 with ⟨h5, -⟩ | ⟨-, -, h5, -⟩
      · omega
      · exact h5
    · change (2 * k + 1 + 1) / 2 < (icode Q (2 * k + 1) x).2
      rw [hr x h3, e]; exact h1

include hχ in
theorem real_mono {m m' : ℕ} (ho : Odd m) (ho' : Odd m') (h3 : 3 ≤ m') (A : Set Vs) (w : Q.G) {N : Finset Q.B} {V : Submodule ℝ Vs} {g : Q.G}
    (h : Realized χ A w m N V g) : Realized χ A w m' N V g := by
  obtain ⟨s, hs, f, hf, hu, rfl, rfl⟩ := h
  obtain ⟨h, q1, q2, q3, q4, -⟩ := coded Q hχ ho.pos hf g
  have hs' : s ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w) := hs
  have hu' := hu.trans q2
  obtain ⟨u1, u2⟩ := union_stable hs'
  rw [hu'] at u1 u2
  have hg := gd_of Q hχ ho.pos ho q1 ((mem_Yf Q).1 u1).1 u2
  have hF := fr_of Q ho.pos q1 hg ((mem_Yf Q).1 u1).2
  obtain ⟨k, rfl⟩ := ho
  obtain ⟨l, rfl⟩ := ho'
  obtain ⟨s', r1, h', r2, r3, r4, r5, -⟩ := same_frame Q hχ (l := l) (by omega) A w q1 hg hF
  obtain ⟨f', v1, v2, v3, v4⟩ := uncode Q hχ (by omega) r2 g
  exact ⟨s', r1, f', v1, r3.trans v2.symm, by rw [v3, r4, q3], by rw [v4, r5, q4]⟩

include hχ in
theorem facet_mono {m m' : ℕ} (ho : Odd m) (ho' : Odd m') (h3 : 3 ≤ m') (A : Set Vs) (w : Q.G) {s : Finset (AtomOf Vx)}
    (h : s ∈ facets (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w)) :
    ∃ s' ∈ facets (R3EVEN.KG Q.cs χ m' (R3EVEN.fuS χ m') A w), s'.card = s.card ∧ (HasOuter Q.cs m' s' ↔ HasOuter Q.cs m s) := by
  have hs : s ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w) := (Finset.mem_filter.1 h).1
  have hmax := (facets_iff (K := R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) hs).1 h
  obtain ⟨h, z, hf, hg, hu, hF, -, -⟩ := coded_face Q hχ ho A w hs
  obtain ⟨-, c2, c3⟩ := lem6 Q hχ ho.pos ho A w hs hf hu
  obtain ⟨k, rfl⟩ := ho
  obtain ⟨l, rfl⟩ := id ho'
  obtain ⟨s', r1, h', r2, r3, r4, r5, r6, r7⟩ := same_frame Q hχ (l := l) (by omega) A w hf hg hF
  obtain ⟨-, e2, e3⟩ := lem6 Q hχ (by omega) ho' A w r1 r2 r3
  rw [r4, r5] at e2 e3
  exact ⟨s', (facets_iff (K := R3EVEN.KG Q.cs χ (2 * l + 1) (R3EVEN.fuS χ (2 * l + 1)) A w) r1).2 (e3.2 (c3.1 hmax)), e2.symm.trans c2, by rw [outer_iff Q r6 r3, outer_iff Q hg hu, r7]⟩

end Mm

/-- complexes with the same numbers of vertices of facets -/
theorem same_sizes {V V' : Type} [LinearOrder V] [LinearOrder V'] {K : Finset (Finset V)} {K' : Finset (Finset V')} (hK : IsComplex K) (hK' : IsComplex K')
    (h : ∀ s ∈ facets K, ∃ s' ∈ facets K', s'.card = s.card) (h' : ∀ s ∈ facets K', ∃ s' ∈ facets K, s'.card = s.card) : dim K = dim K' ∧ (IsPure K ↔ IsPure K') := by
  have le : ∀ {V V' : Type} [LinearOrder V] [LinearOrder V'] {K : Finset (Finset V)} {K' : Finset (Finset V')}, IsComplex K →
      (∀ s ∈ facets K, ∃ s' ∈ facets K', s'.card = s.card) → dim K ≤ dim K' := by
    intro V V' _ _ K K' hK h
    obtain ⟨s, hs, he⟩ := exists_top hK
    obtain ⟨s', hs', he'⟩ := h s hs
    have := Finset.le_sup (f := Finset.card) (Finset.mem_filter.1 hs').1
    rw [← he, ← he']
    unfold dim
    omega
  have hd := le_antisymm (le hK h) (le hK' h')
  refine ⟨hd, fun hp s hs => ?_, fun hp s hs => ?_⟩
  · obtain ⟨s', hs', he⟩ := h' s hs
    rw [← he, hp s' hs', hd]
  · obtain ⟨s', hs', he⟩ := h s hs
    rw [← he, hp s' hs', hd]

theorem thmm_core (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) (A : Set (Q.B →₀ ℝ)) (w : Q.G) {m m' : ℕ} (ho : Odd m) (h3 : 3 ≤ m) (ho' : Odd m') (h3' : 3 ≤ m') :
    (∀ N V g, Realized χ A w m N V g ↔ Realized χ A w m' N V g) ∧
      (∀ n : ℕ, (∃ s ∈ facets (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w), s.card = n) ↔ ∃ s ∈ facets (R3EVEN.KG Q.cs χ m' (R3EVEN.fuS χ m') A w), s.card = n) ∧
      dim (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) = dim (R3EVEN.KG Q.cs χ m' (R3EVEN.fuS χ m') A w) ∧
      (IsPure (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) ↔ IsPure (R3EVEN.KG Q.cs χ m' (R3EVEN.fuS χ m') A w)) ∧ (O3 χ A w m ↔ O3 χ A w m') := by
  have a : ∀ s ∈ facets (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w), ∃ s' ∈ facets (R3EVEN.KG Q.cs χ m' (R3EVEN.fuS χ m') A w), s'.card = s.card := fun s hs => by
    obtain ⟨s', h1, h2, -⟩ := facet_mono Q hχ ho ho' h3' A w hs; exact ⟨s', h1, h2⟩
  have b : ∀ s ∈ facets (R3EVEN.KG Q.cs χ m' (R3EVEN.fuS χ m') A w), ∃ s' ∈ facets (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w), s'.card = s.card := fun s hs => by
    obtain ⟨s', h1, h2, -⟩ := facet_mono Q hχ ho' ho h3 A w hs; exact ⟨s', h1, h2⟩
  have c := same_sizes (OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ ho.pos A)) (OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ ho'.pos A)) a b
  refine ⟨fun N V g => ⟨real_mono Q hχ ho ho' h3' A w, real_mono Q hχ ho' ho h3 A w⟩, fun n => ⟨?_, ?_⟩, c.1, c.2, fun h hp s hs ho2 => ?_, fun h hp s hs ho2 => ?_⟩
  · rintro ⟨s, hs, rfl⟩; exact a s hs
  · rintro ⟨s, hs, rfl⟩; exact b s hs
  · obtain ⟨s', h1, h2, h4⟩ := facet_mono Q hχ ho' ho h3 A w hs
    rw [← h2, h hp s' h1 (h4.2 ho2)]; exact c.1
  · obtain ⟨s', h1, h2, h4⟩ := facet_mono Q hχ ho ho' h3' A w hs
    rw [← h2, h hp s' h1 (h4.2 ho2)]; exact c.1.symm

theorem unitProof_THMM : THMM := by
  intro B W _ _ M _ _ cs hirr χ A w m m' ho h3 ho' h3'
  convert thmm_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl A w ho h3 ho' h3'

end CMDOWN

namespace CMDOWN

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Pairs
variable (Q : CoxFactor) {m : ℕ}

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

theorem RR_it (d : Bool) (b p : Vs) (j : ℕ) : ∀ c, 1 ≤ c → c + j ≤ m → (RR Q m d)^[j] ((b, c), p) = ((b, c + j), p) := by
  induction j with
  | zero => intro c _ _; rfl
  | succ j ih =>
    intro c h1 h2
    rw [Function.iterate_succ_apply', ih c h1 (by omega), RR_mid d b p (by omega) (by omega)]
    rfl

/-- **`R^m` is two half-steps** -/
theorem RRm (hm : 1 ≤ m) {d : Bool} {v : Lb × Vs} (hv : Lab Q m d v.1) : (RR Q m d)^[m] v = HS Q m (!d) (HS Q m d v) := by
  have itm : ∀ (a b : ℕ) (u : Lb × Vs), a + b = m → (RR Q m d)^[m] u = (RR Q m d)^[a] ((RR Q m d)^[b] u) := fun a b u h => by
    rw [← Function.iterate_add_apply, h]
  obtain ⟨x, p⟩ := v
  rcases lab_cases Q m hv with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · rw [itm (m - 1) 1 _ (by omega)]
    rw [Function.iterate_one, RR_zero, RR_it Q d _ _ _ 1 le_rfl (by omega), HS_zero, HS_fst (by rw [hi]; cases d <;> simp) (by omega), if_neg (by omega)]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    dsimp only; omega
  · have hF : P1MK.Fst Q d (simpleRoot j) := ⟨j, hj, rfl⟩
    have hnF : ¬ P1MK.Fst Q (!d) (simpleRoot j) := by
      rintro ⟨j', hj', he⟩
      rw [← simple_inj Q he] at hj'
      cases d <;> simp_all
    by_cases hc : c = m + 1
    · subst hc
      rw [itm (m - 1) 1 _ (by omega)]
      rw [Function.iterate_one, RR_fst_last hF, RR_it Q d _ _ _ 1 le_rfl (by omega), HS_fst hj (by omega), if_neg (by omega), HS_ord hnF (by omega), Bool.not_not]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      dsimp only; omega
    · by_cases hc1 : c = 1
      · subst hc1
        rw [itm 1 (m - 1) _ (by omega), RR_it Q d _ _ _ 1 le_rfl (by omega), show 1 + (m - 1) = m by omega]
        change RR Q m d _ = _
        rw [RR_fst_m hF hm, HS_fst hj le_rfl, if_neg (by omega), HS_zero]
      · rw [itm (c - 2 + 1 + 1) (m - c) _ (by omega), RR_it Q d _ _ _ c h1 (by omega), show c + (m - c) = m by omega, Function.iterate_succ_apply, Function.iterate_succ_apply,
          RR_fst_m hF hm, RR_fst_last hF, RR_it Q d _ _ _ 1 le_rfl (by omega), HS_fst hj h1, if_pos (by omega), HS_ord hnF (by omega), Bool.not_not]
        refine Prod.ext (Prod.ext rfl ?_) rfl
        dsimp only; omega
  · rw [HS_ord hf h1]
    by_cases hs : HXR3EVENAux.Sn Q d (col Q (!d) b)
    · obtain ⟨i, hi, he⟩ := id hs
      have hR : RR Q m d ((b, m), p) = ((col Q (!d) b, 0), p) := by rw [RR_ord_m hf hm, if_pos hs]
      rw [he] at hR ⊢
      rw [HS_fst (d := !d) (by rw [hi]; cases d <;> simp) h1]
      by_cases hc1 : c = 1
      · subst hc1
        rw [itm 1 (m - 1) _ (by omega), RR_it Q d _ _ _ 1 le_rfl (by omega), show 1 + (m - 1) = m by omega]
        change RR Q m d _ = _
        rw [hR, if_neg (by omega)]
      · rw [itm (c - 2 + 1 + 1) (m - c) _ (by omega), RR_it Q d _ _ _ c h1 (by omega), show c + (m - c) = m by omega, Function.iterate_succ_apply, Function.iterate_succ_apply,
          hR, RR_zero, RR_it Q d _ _ _ 1 le_rfl (by omega), if_pos (by omega)]
        refine Prod.ext (Prod.ext rfl ?_) rfl
        dsimp only; omega
    · have hR : RR Q m d ((b, m), p) = ((col Q d (col Q (!d) b), 1), p) := by rw [RR_ord_m hf hm, if_neg hs]
      rw [HS_ord (d := !d) (fun h => hs (fst_bb.1 h)) h1, Bool.not_not, itm (c - 1 + 1) (m - c) _ (by omega), RR_it Q d _ _ _ c h1 (by omega), show c + (m - c) = m by omega,
        Function.iterate_succ_apply, hR, RR_it Q d _ _ _ 1 le_rfl (by omega)]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      dsimp only; omega

theorem HS_eta (d : Bool) (x : Lb) (p : Vs) : HS Q m d (x, p) = (H Q m d x, ηs Q m d x • p) := by
  unfold HS ηs
  dsimp only
  split_ifs <;> simp

theorem ηs_sq (d : Bool) (x : Lb) : ηs Q m d x * ηs Q m d x = 1 := by unfold ηs; split_ifs <;> norm_num

theorem HS_inj {d : Bool} {u u' : Lb × Vs} (h : Lab Q m d u.1) (h' : Lab Q m d u'.1) (he : HS Q m d u = HS Q m d u') : u = u' := by
  obtain ⟨x, p⟩ := u
  obtain ⟨x', p'⟩ := u'
  rw [HS_eta, HS_eta] at he
  have h1 : x = x' := H_inj Q m h h' (congrArg Prod.fst he)
  subst h1
  have h2 : ηs Q m d x • p = ηs Q m d x • p' := congrArg Prod.snd he
  have h3 : ηs Q m d x • ηs Q m d x • p = ηs Q m d x • ηs Q m d x • p' := by rw [h2]
  rw [smul_smul, smul_smul, ηs_sq, one_smul, one_smul] at h3
  rw [h3]

theorem cvd_inj {d : Bool} {u u' : Lb × Vs} (h : Lab Q m d u.1) (h' : Lab Q m d u'.1) (he : cv Q m u = cv Q m u') : u = u' := by
  have h1 : icode Q m u.1 = icode Q m u'.1 := Prod.ext (congrArg FUSS.FussVtx.root he) (congrArg FUSS.FussVtx.colour he)
  exact Prod.ext (icode_inj_d h h' h1) (congrArg FUSS.FussVtx.pt he)

theorem RRn_lab (hm : 1 ≤ m) {d : Bool} (n : ℕ) {u : Lb × Vs} (h : Lab Q m d u.1) : Lab Q m d ((RR Q m d)^[n] u).1 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact RR_lab hm ih

end Pairs

section Swap
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

open Classical in
/-- the half-step on vertices -/
noncomputable def sw (m : ℕ) (v : Vx) : Vx := if h : ∃ u : Lb × Vs, Lab Q m true u.1 ∧ v = cv Q m u then cv Q m (HS Q m true h.choose) else v

theorem sw_cv {u : Lb × Vs} (hu : Lab Q m true u.1) : sw Q m (cv Q m u) = cv Q m (HS Q m true u) := by
  have h : ∃ u' : Lb × Vs, Lab Q m true u'.1 ∧ cv Q m u = cv Q m u' := ⟨u, hu, rfl⟩
  have e : sw Q m (cv Q m u) = cv Q m (HS Q m true h.choose) := dif_pos h
  rw [e, ← cvd_inj Q hu h.choose_spec.1 h.choose_spec.2]

include hχ in
/-- the exchanged colouring in the other frame -/
theorem rl' : Rl Q false (P1MKB.swapC χ) := ⟨fun i => by rw [hχ], by rw [hχ], by rw [hχ]; rfl⟩

/-- `S R^m w` -/
noncomputable def T0 (χ : Bicolouring Q.cs) (m : ℕ) (w : Q.G) (v : Vx) : Vx := R3EVEN.fuS χ m ((R3EVEN.fuR χ m)^[m] (R3EVEN.fuAct Q.cs w v))

include hχ hm in
theorem Rit_cv (n : ℕ) {u : Lb × Vs} (hu : Lab Q m true u.1) : (R3EVEN.fuR χ m)^[n] (cv Q m u) = cv Q m ((RR Q m true)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, fuR_cv (rl Q hχ) hm (RRn_lab Q hm n hu), Function.iterate_succ_apply']

include hχ hm in
theorem T0_cv (w : Q.G) {x : Lb} (hx : Lab Q m true x) (p : Vs) : T0 Q χ m w (cv Q m (x, p)) = cv Q m (SS Q m true ((RR Q m true)^[m] (x, grp Q w p))) := by
  unfold T0
  change R3EVEN.fuS χ m ((R3EVEN.fuR χ m)^[m] (cv Q m (x, grp Q w p))) = _
  rw [Rit_cv Q hχ hm m (u := (x, _)) hx, fuS_cv (rl Q hχ) hm (RRn_lab Q hm m (u := (x, _)) hx)]

include hχ hm in
/-- the half-step carries `S R^m w` to the reflection `S w` of the other colouring -/
theorem sw_comm (w : Q.G) {x : Lb} (hx : Lab Q m true x) (p : Vs) :
    sw Q m (T0 Q χ m w (cv Q m (x, p))) = Tw Q (P1MKB.swapC χ) m false w (sw Q m (cv Q m (x, p))) := by
  have hl := RRn_lab Q hm m (u := (x, grp Q w p)) hx
  rw [T0_cv Q hχ hm w hx, sw_cv Q (SS_lab hl), sw_cv Q (u := (x, p)) hx, RRm Q hm (v := (x, _)) hx]
  have h1 := HSH hm (d := false) (v := HS Q m true (x, grp Q w p)) (H_mem Q m (d := true) hx)
  rw [Bool.not_false] at h1
  rw [Bool.not_true, h1, HS_eta, HS_eta]
  change _ = R3EVEN.fuS (P1MKB.swapC χ) m (cv Q m (H Q m true x, grp Q w (ηs Q m true x • p)))
  rw [map_smul]
  exact (fuS_cv (rl' Q hχ) hm (v := (H Q m true x, _)) (H_mem Q m (d := true) hx)).symm

/-- the half-step on faces -/
theorem sw_face (hm : 1 ≤ m) {g : Finset Lb} (hg : Face Q m true g) : ∃ w0 : Q.G, ∀ z, (g.image fun y => cv Q m (y, grp Q z (vec Q m true y))).image (sw Q m) =
    (g.image (H Q m true)).image fun y => cv Q m (y, grp Q (z * w0⁻¹) (vec Q m false y)) := by
  obtain ⟨w0, h0⟩ := turnS Q m hm hg
  refine ⟨w0, fun z => ?_⟩
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun y hy => ?_
  change sw Q m (cv Q m (y, _)) = cv Q m (H Q m true y, _)
  have h1 := h0 y hy
  rw [Bool.not_true] at h1
  rw [sw_cv Q (hg.1 y hy), HS_eta, h1, map_smul, grp_mul, ODDLEM.grp_inv]

include hχ hm in
/-- the orbit complexes of `S R^m w` for `χ` and of `S w` for the exchanged colouring are isomorphic -/
theorem isoB (w : Q.G) (A : Set (Q.B →₀ ℝ)) :
    SimpIso (orbitC (R3EVEN.cpfmY Q.cs χ m A) (T0 Q χ m w)) (orbitC (R3EVEN.cpfmY Q.cs (P1MKB.swapC χ) m A) (Tw Q (P1MKB.swapC χ) m false w)) := by
  classical
  have cod : ∀ c ∈ R3EVEN.cpfmY Q.cs χ m A, ∀ v ∈ c, ∃ x p, Lab Q m true x ∧ v = cv Q m (x, p) := by
    intro c hc v hv
    obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m (rl Q hχ) hm _).1 ((mem_Yf Q).1 hc).1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨y, _, hg.1 y hy, rfl⟩
  have inj : ∀ {x x' : Lb} {p p' : Vs}, Lab Q m true x → Lab Q m true x' → sw Q m (cv Q m (x, p)) = sw Q m (cv Q m (x', p')) → cv Q m (x, p) = cv Q m (x', p') := by
    intro x x' p p' hx hx' he
    rw [sw_cv Q (u := (x, p)) hx, sw_cv Q (u := (x', p')) hx'] at he
    have h1 := cvd_inj Q (d := false) (u := HS Q m true (x, p)) (u' := HS Q m true (x', p')) (H_mem Q m (d := true) hx) (H_mem Q m (d := true) hx') he
    rw [HS_inj Q (u := (x, p)) (u' := (x', p')) hx hx' h1]
  have flt : ∀ {x : Lb} {p : Vs}, Lab Q m true x → ((sw Q m (cv Q m (x, p))).pt ∈ R3EVEN.flat Q.M A ↔ p ∈ R3EVEN.flat Q.M A) := by
    intro x p hx
    rw [sw_cv Q (u := (x, p)) hx, HS_eta]
    change ηs Q m true x • p ∈ _ ↔ _
    refine ⟨fun h => ?_, fun h => Submodule.smul_mem _ _ h⟩
    have h1 := Submodule.smul_mem _ (ηs Q m true x) h
    rwa [smul_smul, ηs_sq, one_smul] at h1
  have T0lab : ∀ {x : Lb} {p : Vs}, Lab Q m true x → ∃ x' p', Lab Q m true x' ∧ T0 Q χ m w (cv Q m (x, p)) = cv Q m (x', p') := by
    intro x p hx
    exact ⟨_, _, SS_lab (RRn_lab Q hm m (u := (x, grp Q w p)) hx), T0_cv Q hχ hm w hx p⟩
  have cx' : IsComplex (R3EVEN.cpfmY Q.cs (P1MKB.swapC χ) m A) := Yf_cx (Qx Q (P1MKB.swapC χ)) (χ := P1MKB.swapC χ) rfl hm A
  refine orbit_iso (Yf_cx Q hχ hm A) cx' (sw Q m) ?_ ?_ ?_
  · intro c hc _ c' hc' _ v hv v' hv' he
    obtain ⟨x, p, hx, rfl⟩ := cod c hc v hv
    obtain ⟨x', p', hx', rfl⟩ := cod c' hc' v' hv'
    exact inj hx hx' he
  · intro c hc hT
    refine ⟨(mem_Yf Q).2 ⟨?_, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨g, z, hg, he⟩ := (mem_cpfL_d Q m (rl Q hχ) hm _).1 ((mem_Yf Q).1 hc).1
      obtain ⟨w0, h0⟩ := sw_face Q hm hg
      exact (mem_cpfL_d Q m (rl' Q hχ) hm _).2 ⟨g.image (H Q m true), z * w0⁻¹, (face_H Q m hg.1).1 hg, by rw [he]; exact h0 z⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      have h1 := ((mem_Yf Q).1 hc).2 u hu
      obtain ⟨x, p, hx, rfl⟩ := cod c hc u hu
      exact (flt hx).2 h1
    · rw [Finset.image_image]
      conv_rhs => rw [← hT, Finset.image_image]
      refine Finset.image_congr fun v hv => ?_
      obtain ⟨x, p, hx, rfl⟩ := cod c hc v hv
      exact (sw_comm Q hχ hm w hx p).symm
  · intro c' hc' hT'
    obtain ⟨h1, h2⟩ := (mem_Yf Q).1 hc'
    obtain ⟨g', z', hg', he'⟩ := (mem_cpfL_d Q m (rl' Q hχ) hm _).1 h1
    obtain ⟨g, hg, hgg⟩ := Hl_surj Q m 1 true g' hg'
    have hgg' : g.image (H Q m true) = g' := hgg
    obtain ⟨w0, h0⟩ := sw_face Q hm hg
    have hc : (g.image fun y => cv Q m (y, grp Q (z' * w0) (vec Q m true y))) ∈ P1OF.cpfL Q.cs χ m := (mem_cpfL_d Q m (rl Q hχ) hm _).2 ⟨g, _, hg, rfl⟩
    have him := h0 (z' * w0)
    rw [hgg', mul_inv_cancel_right, ← he'] at him
    set c := g.image fun y => cv Q m (y, grp Q (z' * w0) (vec Q m true y)) with hcd
    have codc : ∀ v ∈ c, ∃ x p, Lab Q m true x ∧ v = cv Q m (x, p) := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨y, _, hg.1 y hy, rfl⟩
    refine ⟨c, (mem_Yf Q).2 ⟨hc, fun v hv => ?_⟩, Finset.Subset.antisymm ?_ ?_, him⟩
    · have h3 := h2 (sw Q m v) (by rw [← him]; exact Finset.mem_image_of_mem _ hv)
      obtain ⟨x, p, hx, rfl⟩ := codc v hv
      exact (flt hx).1 h3
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      have h3 : Tw Q (P1MKB.swapC χ) m false w (sw Q m u) ∈ c.image (sw Q m) := by
        rw [him]; exact OrbitApi.mem_of_image_eq hT' (by rw [← him]; exact Finset.mem_image_of_mem _ hu)
      obtain ⟨x, p, hx, rfl⟩ := codc u hu
      rw [← sw_comm Q hχ hm w hx] at h3
      obtain ⟨u', hu', h4⟩ := Finset.mem_image.1 h3
      obtain ⟨x1, p1, hx1, e1⟩ := T0lab (p := p) hx
      obtain ⟨x2, p2, hx2, rfl⟩ := codc u' hu'
      rw [e1] at h4 ⊢
      rw [← inj hx2 hx1 h4]; exact hu'
    · intro v hv
      have h3 : sw Q m v ∈ c' := by rw [← him]; exact Finset.mem_image_of_mem _ hv
      rw [← hT'] at h3
      obtain ⟨y, hy, h4⟩ := Finset.mem_image.1 h3
      rw [← him] at hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
      refine Finset.mem_image.2 ⟨u, hu, ?_⟩
      obtain ⟨x, p, hx, rfl⟩ := codc u hu
      obtain ⟨x2, p2, hx2, rfl⟩ := codc v hv
      obtain ⟨x1, p1, hx1, e1⟩ := T0lab (p := p) hx
      rw [← sw_comm Q hχ hm w hx, e1] at h4
      rw [e1]; exact inj hx1 hx2 h4

end Swap

end CMDOWN

namespace CMDOWN

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM

attribute [local instance high] Finset.decidableDforallFinset

section Transport

/-- a vertex map that is an isomorphism of `X'` onto `X` -/
structure IM {U' U : Type} [LinearOrder U'] [LinearOrder U] (X' : Finset (Finset U')) (X : Finset (Finset U)) (g : U' → U) : Prop where
  a : ∀ s ∈ X', s.image g ∈ X
  b : ∀ a b, {a} ∈ X' → {b} ∈ X' → g a = g b → a = b
  c : ∀ s ∈ X, ∃ s' ∈ X', s'.image g = s

theorem im_of_iso {U : Type} [LinearOrder U] {X' X : Finset (Finset U)} (h : SimpIso X' X) : ∃ g, IM X' X g := by
  classical
  obtain ⟨e, h1, h2, h3⟩ := h
  let g : U → U := fun a => if h : a ∈ verts X' then (e ⟨a, h⟩).1 else a
  have hg : ∀ a : verts X', g a.1 = (e a).1 := fun a => dif_pos a.2
  have key : ∀ u : Finset (verts X'), (u.map (Function.Embedding.subtype _)).image g = (u.map e.toEmbedding).map (Function.Embedding.subtype _) := by
    intro u
    ext x
    simp only [Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, (hg a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a.1, ⟨a, ha, rfl⟩, hg a⟩
  have hs1 : ∀ s ∈ X', (s.subtype (· ∈ verts X')).map (Function.Embedding.subtype _) = s := fun s hs => Finset.subtype_map_of_mem fun x hx => h1 s hs hx
  have hs2 : ∀ s ∈ X, (s.subtype (· ∈ verts X)).map (Function.Embedding.subtype _) = s := fun s hs => Finset.subtype_map_of_mem fun x hx => h2 s hs hx
  refine ⟨g, ⟨fun s hs => ?_, fun a b ha hb he => ?_, fun s hs => ?_⟩⟩
  · rw [← hs1 s hs, key]
    exact (h3 _).1 (by rw [hs1 s hs]; exact hs)
  · have ha' : a ∈ verts X' := (F18.JoinApi.mem_verts_iff _ _).2 ha
    have hb' : b ∈ verts X' := (F18.JoinApi.mem_verts_iff _ _).2 hb
    have h4 := hg ⟨a, ha'⟩
    have h5 := hg ⟨b, hb'⟩
    dsimp only at h4 h5
    rw [h4, h5] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  · let u := (s.subtype (· ∈ verts X)).map e.symm.toEmbedding
    have hu : u.map e.toEmbedding = s.subtype (· ∈ verts X) := by
      change ((s.subtype (· ∈ verts X)).map e.symm.toEmbedding).map e.toEmbedding = _
      rw [Finset.map_map]; convert Finset.map_refl using 2; ext x; simp
    refine ⟨u.map (Function.Embedding.subtype _), (h3 u).2 (by rw [hu, hs2 s hs]; exact hs), ?_⟩
    rw [key, hu, hs2 s hs]

theorem IM.inj {U' U : Type} [LinearOrder U'] [LinearOrder U] {X' : Finset (Finset U')} {X : Finset (Finset U)} {g : U' → U} (h : IM X' X g) (hX : IsComplex X') {s : Finset U'} (hs : s ∈ X') :
    ∀ a ∈ s, ∀ b ∈ s, g a = g b → a = b := fun a ha b hb he => h.b a b (hX.2 s hs _ (Finset.singleton_subset_iff.2 ha)) (hX.2 s hs _ (Finset.singleton_subset_iff.2 hb)) he

theorem IM.sub {U' U : Type} [LinearOrder U'] [LinearOrder U] {X' : Finset (Finset U')} {X : Finset (Finset U)} {g : U' → U} (h : IM X' X g) (hX : IsComplex X') {s t : Finset U'}
    (hs : s ∈ X') (ht : t ∈ X') (he : s.image g ⊆ t.image g) : s ⊆ t := by
  intro a ha
  obtain ⟨b, hb, h1⟩ := Finset.mem_image.1 (he (Finset.mem_image_of_mem g ha))
  rw [← h.b b a (hX.2 t ht _ (Finset.singleton_subset_iff.2 hb)) (hX.2 s hs _ (Finset.singleton_subset_iff.2 ha)) h1]; exact hb

/-- facets correspond, with their numbers of vertices -/
theorem IM.facet {U' U : Type} [LinearOrder U'] [LinearOrder U] {X' : Finset (Finset U')} {X : Finset (Finset U)} {g : U' → U} (h : IM X' X g) (hX : IsComplex X') :
    (∀ s ∈ facets X', ∃ s' ∈ facets X, s'.card = s.card) ∧ ∀ s ∈ facets X, ∃ s' ∈ facets X', s'.card = s.card := by
  have hc : ∀ s ∈ X', (s.image g).card = s.card := fun s hs => Finset.card_image_of_injOn fun a ha b hb he => h.inj hX hs a ha b hb he
  constructor
  · intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    refine ⟨s.image g, Finset.mem_filter.2 ⟨h.a s h1, fun t ht hst => ?_⟩, hc s h1⟩
    obtain ⟨t', ht', rfl⟩ := h.c t ht
    rw [← h2 t' ht' (h.sub hX h1 ht' hst)]
  · intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨s', hs', rfl⟩ := h.c s h1
    refine ⟨s', Finset.mem_filter.2 ⟨hs', fun t ht hst => ?_⟩, (hc s' hs').symm⟩
    exact Finset.Subset.antisymm hst (h.sub hX ht hs' (h2 _ (h.a t ht) (Finset.image_subset_image hst)).ge)

theorem push {U' U : Type} {s : Finset U'} {g : U' → U} (h : ∀ a ∈ s, ∀ b ∈ s, g a = g b → a = b) (c : U' → ℝ) : ∃ c' : U → ℝ, ∀ a ∈ s, c' (g a) = c a := by
  classical
  refine ⟨fun x => if hx : ∃ a ∈ s, g a = x then c hx.choose else 0, fun a ha => ?_⟩
  have hx : ∃ b ∈ s, g b = g a := ⟨a, ha, rfl⟩
  dsimp only
  rw [dif_pos hx, h _ hx.choose_spec.1 a ha hx.choose_spec.2]

variable {U V U' V' E : Type} [LinearOrder U] [LinearOrder V] [LinearOrder U'] [LinearOrder V'] [AddCommGroup E] [Module ℝ E]
variable {L : Finset (Finset U)} {K : Finset (Finset V)} {ι : V → U} {p : U → E} {F : Finset U → Finset V → Prop}

/-- retraction data go along isomorphisms -/
theorem RD.iso [Nonempty U'] (h : RD L K ι p F) {L' : Finset (Finset U')} {K' : Finset (Finset V')} (hL' : IsComplex L') (hK' : IsComplex K') {gL : U' → U} {gK : V' → V}
    (iL : IM L' L gL) (iK : IM K' K gK) : ∃ ι' : V' → U', RD L' K' ι' (fun u => p (gL u)) (fun s t => t ∈ K' ∧ F (s.image gL) (t.image gK)) := by
  classical
  have ex1 : ∀ a, {a} ∈ K' → ∃ b, {b} ∈ L' ∧ gL b = ι (gK a) := by
    intro a ha
    have h1 := (h.emb _ (iK.a _ ha)).1
    rw [Finset.image_singleton, Finset.image_singleton] at h1
    obtain ⟨s, hs, he⟩ := iL.c _ h1
    have h2 : ι (gK a) ∈ s.image gL := by rw [he]; exact Finset.mem_singleton_self _
    obtain ⟨b, hb, h3⟩ := Finset.mem_image.1 h2
    exact ⟨b, hL'.2 s hs _ (Finset.singleton_subset_iff.2 hb), h3⟩
  let ι' : V' → U' := fun a => Classical.epsilon fun b => {b} ∈ L' ∧ gL b = ι (gK a)
  have hι : ∀ a, {a} ∈ K' → {ι' a} ∈ L' ∧ gL (ι' a) = ι (gK a) := fun a ha => Classical.epsilon_spec (ex1 a ha)
  have vt : ∀ t ∈ K', ∀ a ∈ t, {a} ∈ K' := fun t ht a ha => hK'.2 t ht _ (Finset.singleton_subset_iff.2 ha)
  have him : ∀ t ∈ K', (t.image ι').image gL = (t.image gK).image ι := by
    intro t ht
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a ha => (hι a (vt t ht a ha)).2
  have hemb : ∀ t ∈ K', t.image ι' ∈ L' := by
    intro t ht
    obtain ⟨s, hs, he⟩ := iL.c _ (h.emb _ (iK.a t ht)).1
    have : t.image ι' = s := by
      ext b
      constructor
      · intro hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        obtain ⟨h1, h2⟩ := hι a (vt t ht a ha)
        have h3 : gL (ι' a) ∈ s.image gL := by rw [he, h2]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
        obtain ⟨b, hb, h4⟩ := Finset.mem_image.1 h3
        rw [← iL.b b _ (hL'.2 s hs _ (Finset.singleton_subset_iff.2 hb)) h1 h4]; exact hb
      · intro hb
        have h3 : gL b ∈ (t.image gK).image ι := by rw [← he]; exact Finset.mem_image_of_mem _ hb
        rw [← him t ht] at h3
        obtain ⟨b', hb', h4⟩ := Finset.mem_image.1 h3
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb'
        rw [← iL.b _ b (hι a (vt t ht a ha)).1 (hL'.2 s hs _ (Finset.singleton_subset_iff.2 hb)) h4]; exact hb'
    rw [this]; exact hs
  have sumK : ∀ t ∈ K', ∀ (c : V' → ℝ) (c' : V → ℝ), (∀ a ∈ t, c' (gK a) = c a) → ∑ v ∈ t, c v • p (gL (ι' v)) = ∑ v ∈ t.image gK, c' v • p (ι v) := by
    intro t ht c c' hc
    rw [Finset.sum_image fun a ha b hb e => iK.inj hK' ht a ha b hb e]
    exact Finset.sum_congr rfl fun a ha => by rw [hc a ha, (hι a (vt t ht a ha)).2]
  have sumL : ∀ s ∈ L', ∀ (c : U' → ℝ) (c' : U → ℝ), (∀ a ∈ s, c' (gL a) = c a) → ∑ v ∈ s, c v • p (gL v) = ∑ v ∈ s.image gL, c' v • p v := by
    intro s hs c c' hc
    rw [Finset.sum_image fun a ha b hb e => iL.inj hL' hs a ha b hb e]
    exact Finset.sum_congr rfl fun a ha => by rw [hc a ha]
  refine ⟨ι', hL', hK', fun a b ha hb he => ?_, fun s t h => h.1, fun s t t' hF htt => ⟨hK'.2 t hF.1 t' htt, h.down _ _ _ hF.2 (Finset.image_subset_image htt)⟩,
    fun s s' t hs hss hF => ⟨hF.1, h.mono _ _ _ (iL.a s' hs) (Finset.image_subset_image hss) hF.2⟩, fun t ht => ⟨hemb t ht, ht, by rw [him t ht]; exact (h.emb _ (iK.a t ht)).2⟩,
    fun s hs c h0 => ?_, fun s hs t t' hF hF' c c' hc hc' hsum => ?_, fun s hs c hc => ?_⟩
  · refine iK.b a b ha hb (h.inj _ _ ?_ ?_ ?_)
    · have := iK.a _ ha; rwa [Finset.image_singleton] at this
    · have := iK.a _ hb; rwa [Finset.image_singleton] at this
    · rw [← (hι a ha).2, ← (hι b hb).2, he]
  · obtain ⟨c', h1⟩ := push (iL.inj hL' hs) c
    rw [sumL s hs c c' h1] at h0
    intro u hu
    rw [← h1 u hu]
    exact h.ind _ (iL.a s hs) c' h0 _ (Finset.mem_image_of_mem _ hu)
  · obtain ⟨d, h1⟩ := push (iK.inj hK' hF.1) c
    obtain ⟨d', h1'⟩ := push (iK.inj hK' hF'.1) c'
    rw [sumK t hF.1 c d h1, sumK t' hF'.1 c' d' h1'] at hsum
    have h2 := h.uniq _ (iL.a s hs) _ _ hF.2 hF'.2 d d' (fun v hv => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv; rw [h1 a ha]; exact hc a ha) (fun v hv => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv; rw [h1' a ha]; exact hc' a ha) hsum
    exact Finset.Subset.antisymm (iK.sub hK' hF.1 hF'.1 h2.le) (iK.sub hK' hF'.1 hF.1 h2.ge)
  · obtain ⟨c', h1⟩ := push (iL.inj hL' hs) c
    obtain ⟨t, h2, d, h3, h4⟩ := h.ex _ (iL.a s hs) c' fun u hu => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu; rw [h1 a ha]; exact hc a ha
    obtain ⟨t', ht', rfl⟩ := iK.c t (h.mem _ _ h2)
    refine ⟨t', ⟨ht', h2⟩, fun v => d (gK v), fun v hv => h3 _ (Finset.mem_image_of_mem _ hv), ?_⟩
    rw [sumL s hs c c' h1, h4, sumK t' ht' (fun v => d (gK v)) d fun _ _ => rfl]

end Transport

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section StepA
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "Vx" => FUSS.FussVtx Q.B
local notation "XX" => P1OF.cpfL Q.cs χ m

include hχ hm in
theorem Rit_vert (j : ℕ) {v : Vx} (hv : v ∈ verts XX) : (R3EVEN.fuR χ m)^[j] v ∈ verts XX := by
  induction j with
  | zero => exact hv
  | succ j ih => rw [Function.iterate_succ_apply']; exact R_vert Q hχ hm ih

include hχ hm in
theorem RSR {v : Vx} (hv : v ∈ verts XX) : R3EVEN.fuR χ m (R3EVEN.fuS χ m (R3EVEN.fuR χ m v)) = R3EVEN.fuS χ m v := by
  have h1 := (group_rel Q hχ hm hv).2.2.2
  have h2 := (group_rel Q hχ hm (R_vert Q hχ hm (S_vert Q hχ hm (R_vert Q hχ hm hv)))).2.2.1
  rw [h1] at h2; exact h2.symm

include hχ hm in
theorem RjS (j : ℕ) : ∀ {v : Vx}, v ∈ verts XX → (R3EVEN.fuR χ m)^[j] (R3EVEN.fuS χ m ((R3EVEN.fuR χ m)^[j] v)) = R3EVEN.fuS χ m v := by
  induction j with
  | zero => intro v _; rfl
  | succ j ih =>
    intro v hv
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', RSR Q hχ hm (Rit_vert Q hχ hm j hv), ih hv]

theorem act_Rit (j : ℕ) (w : Q.G) (v : Vx) : (R3EVEN.fuR χ m)^[j] (R3EVEN.fuAct Q.cs w v) = R3EVEN.fuAct Q.cs w ((R3EVEN.fuR χ m)^[j] v) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, act_R, Function.iterate_succ_apply']

include hχ in
/-- a power of the rotation carries `T w` to `S R^m w` -/
theorem isoA (hirr : IsIrreducible Q.M) {k : ℕ} (hk : 1 ≤ k) (w : Q.G) (A : Set (Q.B →₀ ℝ)) :
    SimpIso (orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (Tw Q χ (2 * k + 1) true w)) (orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (T0 Q χ (2 * k + 1) w)) := by
  classical
  have hm : 1 ≤ 2 * k + 1 := by omega
  have hm2 : 2 ≤ 2 * k + 1 := by omega
  obtain ⟨n, hn⟩ : ∃ n, n + k = (2 * k + 1) * χ.order + 2 := by
    have h2 := SGINST.two_le_order Q.cs χ hirr
    exact ⟨(2 * k + 1) * χ.order + 2 - k, by nlinarith [Nat.sub_add_cancel (show k ≤ (2 * k + 1) * χ.order + 2 by nlinarith)]⟩
  have per : ∀ {v : Vx}, v ∈ verts (P1OF.cpfL Q.cs χ (2 * k + 1)) → (R3EVEN.fuR χ (2 * k + 1))^[n + k] v = v := fun hv => by rw [hn]; exact (group_rel Q hχ hm hv).1
  have vv : ∀ {c : Finset Vx}, c ∈ R3EVEN.cpfmY Q.cs χ (2 * k + 1) A → ∀ v ∈ c, v ∈ verts (P1OF.cpfL Q.cs χ (2 * k + 1)) := fun hc v hv => face_vert Q hχ hm ((mem_Yf Q).1 hc).1 hv
  have rot : ∀ (j : ℕ) {c : Finset Vx}, c ∈ R3EVEN.cpfmY Q.cs χ (2 * k + 1) A → c.image ((R3EVEN.fuR χ (2 * k + 1))^[j]) ∈ R3EVEN.cpfmY Q.cs χ (2 * k + 1) A := by
    intro j c hc
    obtain ⟨h1, h2⟩ := (mem_Yf Q).1 hc
    refine (mem_Yf Q).2 ⟨face_Rit Q hχ hm2 hirr j h1, fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rcases pt_Rit χ (2 * k + 1) j u with h | h <;> rw [h]
    · exact h2 u hu
    · exact Submodule.neg_mem _ (h2 u hu)
  -- both orders of the two rotations give the identity
  have c1 : ∀ {v : Vx}, v ∈ verts (P1OF.cpfL Q.cs χ (2 * k + 1)) →
      T0 Q χ (2 * k + 1) w ((R3EVEN.fuR χ (2 * k + 1))^[n] v) = (R3EVEN.fuR χ (2 * k + 1))^[n] (Tw Q χ (2 * k + 1) true w v) := by
    intro v hv
    have hu := W_vert Q hχ hm w hv
    change R3EVEN.fuS χ _ ((R3EVEN.fuR χ _)^[2 * k + 1] (R3EVEN.fuAct Q.cs w ((R3EVEN.fuR χ _)^[n] v))) = (R3EVEN.fuR χ _)^[n] (R3EVEN.fuS χ _ (R3EVEN.fuR χ _ (R3EVEN.fuAct Q.cs w v)))
    rw [← act_Rit]
    generalize R3EVEN.fuAct Q.cs w v = u at hu ⊢
    rw [← Function.iterate_add_apply, show 2 * k + 1 + n = k + 1 + (n + k) by omega, Function.iterate_add_apply, per hu,
      ← RjS Q hχ hm k (R_vert Q hχ hm hu), ← Function.iterate_add_apply, ← Function.iterate_succ_apply]
    exact (per (S_vert Q hχ hm (Rit_vert Q hχ hm (k + 1) hu))).symm
  have c2 : ∀ {v : Vx}, v ∈ verts (P1OF.cpfL Q.cs χ (2 * k + 1)) →
      Tw Q χ (2 * k + 1) true w ((R3EVEN.fuR χ (2 * k + 1))^[k] v) = (R3EVEN.fuR χ (2 * k + 1))^[k] (T0 Q χ (2 * k + 1) w v) := by
    intro v hv
    have hu := W_vert Q hχ hm w hv
    change R3EVEN.fuS χ _ (R3EVEN.fuR χ _ (R3EVEN.fuAct Q.cs w ((R3EVEN.fuR χ _)^[k] v))) = (R3EVEN.fuR χ _)^[k] (R3EVEN.fuS χ _ ((R3EVEN.fuR χ _)^[2 * k + 1] (R3EVEN.fuAct Q.cs w v)))
    rw [← act_Rit]
    generalize R3EVEN.fuAct Q.cs w v = u at hu ⊢
    have e : (R3EVEN.fuR χ (2 * k + 1))^[2 * k + 1] u = (R3EVEN.fuR χ (2 * k + 1))^[k] ((R3EVEN.fuR χ (2 * k + 1))^[k + 1] u) := by
      rw [← Function.iterate_add_apply, show k + (k + 1) = 2 * k + 1 by omega]
    rw [← Function.iterate_succ_apply' (R3EVEN.fuR χ (2 * k + 1)) k u, e]
    exact (RjS Q hχ hm k (Rit_vert Q hχ hm (k + 1) hu)).symm
  have inv1 : ∀ {v : Vx}, v ∈ verts (P1OF.cpfL Q.cs χ (2 * k + 1)) → (R3EVEN.fuR χ (2 * k + 1))^[n] ((R3EVEN.fuR χ (2 * k + 1))^[k] v) = v := fun hv => by
    rw [← Function.iterate_add_apply]; exact per hv
  have inv2 : ∀ {v : Vx}, v ∈ verts (P1OF.cpfL Q.cs χ (2 * k + 1)) → (R3EVEN.fuR χ (2 * k + 1))^[k] ((R3EVEN.fuR χ (2 * k + 1))^[n] v) = v := fun hv => by
    rw [← Function.iterate_add_apply, Nat.add_comm k n]; exact per hv
  have cx := Yf_cx Q hχ hm A
  refine orbit_iso cx cx ((R3EVEN.fuR χ (2 * k + 1))^[n]) (fun c hc _ c' hc' _ v hv v' hv' he => ?_) (fun c hc hT => ⟨rot n hc, ?_⟩) fun c' hc' hT' => ⟨c'.image ((R3EVEN.fuR χ (2 * k + 1))^[k]), rot k hc', ?_, ?_⟩
  · rw [← inv2 (vv hc v hv), he, inv2 (vv hc' v' hv')]
  · rw [Finset.image_image]
    conv_rhs => rw [← hT, Finset.image_image]
    exact Finset.image_congr fun v hv => c1 (vv hc v hv)
  · rw [Finset.image_image]
    conv_rhs => rw [← hT', Finset.image_image]
    exact Finset.image_congr fun v hv => c2 (vv hc' v hv)
  · rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := c')]
    exact Finset.image_congr fun v hv => inv1 (vv hc' v hv)

include hχ in
theorem swap_core (hirr : IsIrreducible Q.M) {m : ℕ} (ho : Odd m) (w : Q.G) (A : Set (Q.B →₀ ℝ)) :
    ∃ g, IM (orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m true w)) (orbitC (R3EVEN.cpfmY Q.cs (P1MKB.swapC χ) m A) (Tw Q (P1MKB.swapC χ) m false w)) g := by
  have comp : ∀ {X1 X2 X3 : Finset (Finset (AtomOf Vx))} {g g'}, IsComplex X1 → IM X1 X2 g → IM X2 X3 g' → IM X1 X3 (g' ∘ g) := by
    intro X1 X2 X3 g g' _ h h'
    refine ⟨fun s hs => by rw [← Finset.image_image]; exact h'.a _ (h.a s hs), fun a b ha hb he => h.b a b ha hb (h'.b _ _ ?_ ?_ he), fun s hs => ?_⟩
    · have := h.a _ ha; rwa [Finset.image_singleton] at this
    · have := h.a _ hb; rwa [Finset.image_singleton] at this
    · obtain ⟨s', h1, rfl⟩ := h'.c s hs
      obtain ⟨s'', h2, rfl⟩ := h.c s' h1
      exact ⟨s'', h2, by rw [Finset.image_image]⟩
  obtain ⟨g', hg'⟩ := im_of_iso (isoB Q hχ ho.pos w A)
  obtain ⟨k, rfl⟩ := ho
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨g', hg'⟩
  · obtain ⟨g, hg⟩ := im_of_iso (isoA Q hχ hirr hk w A)
    exact ⟨_, comp (OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ (by omega) A)) hg hg'⟩

end StepA

end CMDOWN

namespace CMDOWN

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Defs

def THMR_T : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m →
      ∃ ι : AtomOf (FUSS.FussVtx B) → AtomOf (FUSS.FussVtx B), LinkSummand (R3EVEN.KG cs χ 1 (R3EVEN.fuT χ 1) A w) (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) A w) ι

def THMR1_T : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m → IsCM (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) A w) →
      IsCM (R3EVEN.KG cs χ 1 (R3EVEN.fuT χ 1) A w) ∧ dim (R3EVEN.KG cs χ 1 (R3EVEN.fuT χ 1) A w) = dim (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) A w)

/-- numbers of vertices of facets, dimension and purity -/
def THMM_T : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m m' : ℕ), Odd m → 3 ≤ m → Odd m' → 3 ≤ m' →
      (∀ n : ℕ, (∃ s ∈ facets (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) A w), s.card = n) ↔ ∃ s ∈ facets (R3EVEN.KG cs χ m' (R3EVEN.fuT χ m') A w), s.card = n) ∧
      dim (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) A w) = dim (R3EVEN.KG cs χ m' (R3EVEN.fuT χ m') A w) ∧
      (IsPure (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) A w) ↔ IsPure (R3EVEN.KG cs χ m' (R3EVEN.fuT χ m') A w))

end Defs

section Core
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

include hχ in
/-- retraction data for `T` -/
theorem rd_T (hirr : IsIrreducible Q.M) {k : ℕ} (hk : 1 ≤ k) (w : Q.G) (A : Set (Q.B →₀ ℝ)) :
    ∃ (ι : AtomOf (FUSS.FussVtx Q.B) → AtomOf (FUSS.FussVtx Q.B)) (p : AtomOf (FUSS.FussVtx Q.B) → Q.B →₀ ℝ) (F : _),
      RD (orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (Tw Q χ (2 * k + 1) true w)) (orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 true w)) ι p F := by
  obtain ⟨g1, h1⟩ := swap_core Q hχ hirr (m := 1) odd_one w A
  obtain ⟨g2, h2⟩ := swap_core Q hχ hirr (m := 2 * k + 1) ⟨k, rfl⟩ w A
  have h := rd_level (Qx Q (P1MKB.swapC χ)) (χ := P1MKB.swapC χ) rfl hk w A
  have : Nonempty (AtomOf (FUSS.FussVtx Q.B)) := ⟨⟨∅⟩⟩
  obtain ⟨ι, h3⟩ := RD.iso h (OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ (by omega) A)) (OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ le_rfl A)) h2 h1
  exact ⟨ι, _, _, h3⟩

include hχ in
theorem rt_core (hirr : IsIrreducible Q.M) {m : ℕ} (ho : Odd m) (w : Q.G) (A : Set (Q.B →₀ ℝ)) :
    (∃ ι, LinkSummand (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuT χ 1) A w) (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w) ι) ∧
      (IsCM (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w) → IsCM (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuT χ 1) A w) ∧
        dim (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuT χ 1) A w) = dim (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w)) := by
  obtain ⟨k, rfl⟩ := ho
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨⟨id, LinkSummand.refl _⟩, fun h => ⟨h, rfl⟩⟩
  · obtain ⟨ι, p, F, h⟩ := rd_T Q hχ hirr hk w A
    exact ⟨⟨ι, h.ls⟩, fun hc => ⟨h.cm_down hc, h.dim_eq hc⟩⟩

include hχ in
theorem facet_T (hirr : IsIrreducible Q.M) {m m' : ℕ} (ho : Odd m) (ho' : Odd m') (h3 : 3 ≤ m') (A : Set (Q.B →₀ ℝ)) (w : Q.G) :
    ∀ s ∈ facets (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w), ∃ s' ∈ facets (R3EVEN.KG Q.cs χ m' (R3EVEN.fuT χ m') A w), s'.card = s.card := by
  intro s hs
  obtain ⟨g1, h1⟩ := swap_core Q hχ hirr ho w A
  obtain ⟨g2, h2⟩ := swap_core Q hχ hirr ho' w A
  obtain ⟨s1, p1, e1⟩ := (h1.facet (OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ ho.pos A))).1 s hs
  obtain ⟨s2, p2, e2, -⟩ := facet_mono (Qx Q (P1MKB.swapC χ)) (χ := P1MKB.swapC χ) rfl ho ho' h3 A w p1
  obtain ⟨s3, p3, e3⟩ := (h2.facet (OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ ho'.pos A))).2 s2 p2
  exact ⟨s3, p3, by rw [e3, e2, e1]⟩

include hχ in
theorem mt_core (hirr : IsIrreducible Q.M) {m m' : ℕ} (ho : Odd m) (h3 : 3 ≤ m) (ho' : Odd m') (h3' : 3 ≤ m') (A : Set (Q.B →₀ ℝ)) (w : Q.G) :
    (∀ n : ℕ, (∃ s ∈ facets (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w), s.card = n) ↔ ∃ s ∈ facets (R3EVEN.KG Q.cs χ m' (R3EVEN.fuT χ m') A w), s.card = n) ∧
      dim (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w) = dim (R3EVEN.KG Q.cs χ m' (R3EVEN.fuT χ m') A w) ∧
      (IsPure (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w) ↔ IsPure (R3EVEN.KG Q.cs χ m' (R3EVEN.fuT χ m') A w)) := by
  have a := facet_T Q hχ hirr ho ho' h3' A w
  have b := facet_T Q hχ hirr ho' ho h3 A w
  refine ⟨fun n => ⟨?_, ?_⟩, same_sizes (OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ ho.pos A)) (OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ ho'.pos A)) a b⟩
  · rintro ⟨s, hs, rfl⟩; exact a s hs
  · rintro ⟨s, hs, rfl⟩; exact b s hs

end Core

theorem unitProof_THMR_T : THMR_T := by
  intro B W _ _ M _ _ cs hirr χ A w m ho
  convert (rt_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hirr ho w A).1

theorem unitProof_THMR1_T : THMR1_T := by
  intro B W _ _ M _ _ cs hirr χ A w m ho hc
  convert (rt_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hirr ho w A).2 (by convert hc)

theorem unitProof_THMM_T : THMM_T := by
  intro B W _ _ M _ _ cs hirr χ A w m m' ho h3 ho' h3'
  convert mt_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hirr ho h3 ho' h3' A w

end CMDOWN

namespace CMDOWN

open F1

section Real
variable {V : Type} [LinearOrder V]

/-- points of the realization: nonnegative coordinates with sum one, zero outside a face -/
theorem mem_real {Δ : Finset (Finset V)} {x : V → ℝ} : x ∈ LSTOPK.realize Δ ↔ ∃ s ∈ Δ, (∀ v, 0 ≤ x v) ∧ (∀ v, v ∉ s → x v = 0) ∧ ∑ v ∈ s, x v = 1 := by
  classical
  unfold LSTOPK.realize
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨s, hs, hx⟩
    refine ⟨s, hs, ?_⟩
    let C : Set (V → ℝ) := {x | (∀ v, 0 ≤ x v) ∧ (∀ v, v ∉ s → x v = 0) ∧ ∑ v ∈ s, x v = 1}
    have hC : Convex ℝ C := by
      rintro x ⟨h1, h2, h3⟩ y ⟨h4, h5, h6⟩ a b ha hb hab
      refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
      · exact add_nonneg (mul_nonneg ha (h1 v)) (mul_nonneg hb (h4 v))
      · change a * x v + b * y v = 0
        rw [h2 v hv, h5 v hv]; ring
      · change ∑ v ∈ s, (a * x v + b * y v) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h6]; linarith
    refine convexHull_min ?_ hC hx
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨fun w => ?_, fun w hw => ?_, ?_⟩
    · dsimp only
      by_cases h : w = v
      · subst h; rw [Pi.single_eq_same]; exact zero_le_one
      · rw [Pi.single_eq_of_ne h]
    · exact Pi.single_eq_of_ne (fun h : w = v => hw (by rw [h]; exact hv)) _
    · dsimp only
      rw [Finset.sum_eq_single_of_mem v hv fun w _ hw => Pi.single_eq_of_ne hw _, Pi.single_eq_same]
  · rintro ⟨s, hs, h1, h2, h3⟩
    refine ⟨s, hs, ?_⟩
    have h4 : x = ∑ v ∈ s, x v • (Pi.single v (1 : ℝ) : V → ℝ) := by
      ext w
      rw [Finset.sum_apply]
      by_cases hw : w ∈ s
      · rw [Finset.sum_eq_single_of_mem w hw fun v _ hv => by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hv), smul_zero], Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · rw [h2 w hw]
        refine (Finset.sum_eq_zero fun v hv => ?_).symm
        rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hw (by rw [h]; exact hv)), smul_zero]
    rw [h4]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => h1 v) h3 fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩

end Real

section Push
variable {U V : Type} [LinearOrder U] [LinearOrder V]

/-- the coordinates of the image of the point `y` under the vertex map `ι`: the coordinate at `u` is the sum of the coordinates of `y` at the vertices `v` of `K` with `ι v = u` -/
def pushC (K : Finset (Finset V)) (ι : V → U) (y : V → ℝ) (u : U) : ℝ := ∑ v ∈ (K.biUnion id).filter fun v => ι v = u, y v

/-- the vertex map `ι` maps faces to faces and is injective on vertices, and there are continuous maps `i : |K| → |L|` and `ρ : |L| → |K|` of the
geometric realizations such that `i` is the linear extension of `ι` and `ρ (i y) = y` for all `y`. -/
def Retract (K : Finset (Finset V)) (L : Finset (Finset U)) (ι : V → U) : Prop :=
  (∀ s ∈ K, s.image ι ∈ L) ∧ (∀ a b, {a} ∈ K → {b} ∈ K → ι a = ι b → a = b) ∧
    ∃ (i : C(LSTOPK.realize K, LSTOPK.realize L)) (ρ : C(LSTOPK.realize L, LSTOPK.realize K)), (∀ y, (i y).1 = pushC K ι y.1) ∧ ∀ y, ρ (i y) = y

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L : Finset (Finset U)} {K : Finset (Finset V)} {ι : V → U} {p : U → E} {F : Finset U → Finset V → Prop}

theorem pushC_cont : Continuous (pushC K ι) := by
  refine continuous_pi fun u => ?_
  exact continuous_finsetSum _ fun v _ => continuous_apply v

/-- the push of a point supported on `t` -/
theorem pushC_on (h : RD L K ι p F) {t : Finset V} (ht : t ∈ K) {y : V → ℝ} (hy : ∀ v, v ∉ t → y v = 0) :
    (∀ v ∈ t, pushC K ι y (ι v) = y v) ∧ ∀ u, u ∉ t.image ι → pushC K ι y u = 0 := by
  classical
  constructor
  · intro v hv
    unfold pushC
    refine (Finset.sum_eq_single_of_mem v (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, ht, hv⟩, rfl⟩) fun v' hv' hne => ?_)
    refine hy v' fun h' => hne (h.injOn ht _ h' _ hv (Finset.mem_filter.1 hv').2)
  · intro u hu
    refine Finset.sum_eq_zero fun v hv => hy v fun h' => hu (Finset.mem_image.2 ⟨v, h', (Finset.mem_filter.1 hv).2⟩)

/-- `c` is the coordinate function of the image of the point `x` -/
def Rep (L : Finset (Finset U)) (ι : V → U) (p : U → E) (F : Finset U → Finset V → Prop) (x : U → ℝ) (c : V → ℝ) (s : Finset U) (t : Finset V) : Prop :=
  s ∈ L ∧ F s t ∧ (∀ u, u ∉ s → x u = 0) ∧ (∀ v, 0 ≤ c v) ∧ (∀ v, v ∉ t → c v = 0) ∧ Pm L p x = ∑ v ∈ t, c v • p (ι v)

theorem RD.rep_ex (h : RD L K ι p F) {x : U → ℝ} (h0 : ∀ u, 0 ≤ x u) {s : Finset U} (hs : s ∈ L) (hx : ∀ u, u ∉ s → x u = 0) : ∃ c t, Rep L ι p F x c s t := by
  classical
  obtain ⟨t, h1, d, h2, h3⟩ := h.car_ex hs h0 hx
  refine ⟨fun v => if v ∈ t then d v else 0, t, hs, h1, hx, fun v => ?_, fun v hv => if_neg hv, ?_⟩
  · dsimp only
    split_ifs with hv
    · exact (h2 v hv).le
    · exact le_rfl
  · rw [h3]; exact Finset.sum_congr rfl fun v hv => by dsimp only; rw [if_pos hv]

theorem RD.rep_uniq (h : RD L K ι p F) {x : U → ℝ} (h0 : ∀ u, 0 ≤ x u) {c c' : V → ℝ} {s s' : Finset U} {t t' : Finset V} (h1 : Rep L ι p F x c s t) (h2 : Rep L ι p F x c' s' t') :
    c = c' := by
  classical
  have pos : ∀ {c : V → ℝ} {s : Finset U} {t : Finset V}, Rep L ι p F x c s t →
      Car L ι p F x s (t.filter fun v => 0 < c v) ∧ Pm L p x = ∑ v ∈ t.filter (fun v => 0 < c v), c v • p (ι v) ∧ ∀ v, v ∉ t.filter (fun v => 0 < c v) → c v = 0 := by
    rintro c s t ⟨a1, a2, a3, a4, a5, a6⟩
    have a7 : ∀ v, v ∉ t.filter (fun v => 0 < c v) → c v = 0 := by
      intro v hv
      by_cases hvt : v ∈ t
      · exact le_antisymm (not_lt.1 fun h' => hv (Finset.mem_filter.2 ⟨hvt, h'⟩)) (a4 v)
      · exact a5 v hvt
    have a8 : Pm L p x = ∑ v ∈ t.filter (fun v => 0 < c v), c v • p (ι v) := by
      rw [a6]
      exact (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => by rw [a7 v hv, zero_smul]).symm
    exact ⟨⟨h.down _ _ _ a2 (Finset.filter_subset _ _), c, fun v hv => (Finset.mem_filter.1 hv).2, a8⟩, a8, a7⟩
  obtain ⟨p1, p2, p3⟩ := pos h1
  obtain ⟨q1, q2, q3⟩ := pos h2
  have e := h.car_indep h1.1 h2.1 h0 h1.2.2.1 h2.2.2.1 p1 q1
  rw [← e] at q2 q3
  have hK := h.mem _ _ p1.1
  ext v
  by_cases hv : v ∈ t.filter fun v => 0 < c v
  · have h5 := h.ind_t hK (fun v => c v - c' v) (by
      simp only [sub_smul]
      rw [Finset.sum_sub_distrib, ← p2, ← q2, sub_self]) v hv
    exact sub_eq_zero.1 h5
  · rw [p3 v hv, q3 v hv]

theorem Pm_cont (ψ : E →ₗ[ℝ] ℝ) : Continuous fun x : U → ℝ => ψ (Pm L p x) := by
  have : (fun x : U → ℝ => ψ (Pm L p x)) = fun x => ∑ u ∈ L.biUnion id, x u * ψ (p u) := by
    ext x
    rw [Pm_apply, map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
  rw [this]
  exact continuous_finsetSum _ fun u _ => (continuous_apply u).mul continuous_const

/-- on the points with a representation over `(s, t)` the coordinates are linear, and the set of these points is closed -/
theorem RD.rep_lin (h : RD L K ι p F) {s : Finset U} (hs : s ∈ L) {t : Finset V} (hF : F s t) :
    IsClosed {x : U → ℝ | ∃ c, Rep L ι p F x c s t} ∧ ∃ g : V → (U → ℝ) → ℝ, (∀ v, Continuous (g v)) ∧ ∀ x c, Rep L ι p F x c s t → ∀ v, c v = g v x := by
  classical
  let Φ : (t → ℝ) →ₗ[ℝ] E := ∑ v : t, (LinearMap.toSpanSingleton ℝ E (p (ι v))) ∘ₗ LinearMap.proj v
  have hΦ : ∀ c : t → ℝ, Φ c = ∑ v : t, c v • p (ι v) := fun c => by
    change (∑ v : t, (LinearMap.toSpanSingleton ℝ E (p (ι v))) ∘ₗ LinearMap.proj v) c = _
    rw [LinearMap.sum_apply]; rfl
  have hΦ' : ∀ c : V → ℝ, Φ (fun v : t => c v) = ∑ v ∈ t, c v • p (ι v) := fun c => by
    rw [hΦ]; exact Finset.sum_coe_sort t fun v => c v • p (ι v)
  have hker : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun c hc => ?_
    have h1 : ∑ v ∈ t, (fun v => if hv : v ∈ t then c ⟨v, hv⟩ else 0) v • p (ι v) = 0 := by
      rw [← hΦ', ← hc]
      congr 1
      ext v
      exact dif_pos v.2
    ext v
    have h2 := h.ind_t (h.mem _ _ hF) _ h1 v.1 v.2
    rw [dif_pos v.2] at h2
    exact h2
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Φ hker
  have hG' : ∀ c, G (Φ c) = c := fun c => by rw [← LinearMap.comp_apply, hG]; rfl
  have cG : ∀ v : t, Continuous fun x : U → ℝ => G (Pm L p x) v := fun v => Pm_cont ((LinearMap.proj v).comp G)
  have key : ∀ x c, Rep L ι p F x c s t → ∀ v : t, c v = G (Pm L p x) v := by
    rintro x c ⟨-, -, -, -, -, h6⟩ v
    rw [h6, ← hΦ', hG']
  constructor
  · have e : {x : U → ℝ | ∃ c, Rep L ι p F x c s t} = (⋂ u : {u // u ∉ s}, {x | x u.1 = 0}) ∩ ((⋂ v : t, {x | 0 ≤ G (Pm L p x) v}) ∩ ⋂ ψ : E →ₗ[ℝ] ℝ, {x | ψ (Pm L p x) = (ψ ∘ₗ Φ ∘ₗ G) (Pm L p x)}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨-, -, h3, h4, h5, h6⟩ := id hc
        refine ⟨fun u => h3 u.1 u.2, fun v => by rw [← key x c hc v]; exact h4 v, fun ψ => ?_⟩
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        congr 1
        rw [h6, ← hΦ', hG']
      · rintro ⟨h1, h2, h3⟩
        have h4 : Pm L p x = Φ (G (Pm L p x)) := by
          rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
          intro ψ
          rw [map_sub, sub_eq_zero]; exact h3 ψ
        refine ⟨fun v => if hv : v ∈ t then G (Pm L p x) ⟨v, hv⟩ else 0, hs, hF, fun u hu => h1 ⟨u, hu⟩, fun v => ?_, fun v hv => dif_neg hv, ?_⟩
        · dsimp only
          split_ifs with hv
          · exact h2 ⟨v, hv⟩
          · exact le_rfl
        · rw [← hΦ']
          refine h4.trans ?_
          congr 1
          ext v
          rw [dif_pos v.2]
    rw [e]
    refine IsClosed.inter (isClosed_iInter fun u => isClosed_eq (continuous_apply _) continuous_const) (IsClosed.inter (isClosed_iInter fun v => isClosed_le continuous_const (cG v))
      (isClosed_iInter fun ψ => isClosed_eq (Pm_cont ψ) (Pm_cont _)))
  · refine ⟨fun v x => if hv : v ∈ t then G (Pm L p x) ⟨v, hv⟩ else 0, fun v => ?_, fun x c hc v => ?_⟩
    · by_cases hv : v ∈ t
      · simp only [dif_pos hv]; exact cG ⟨v, hv⟩
      · simp only [dif_neg hv]; exact continuous_const
    · by_cases hv : v ∈ t
      · simp only [dif_pos hv]; exact key x c hc ⟨v, hv⟩
      · simp only [dif_neg hv]; exact hc.2.2.2.2.1 v hv

theorem RD.retract (h : RD L K ι p F) : Retract K L ι := by
  classical
  refine ⟨fun s hs => (h.emb s hs).1, h.inj, ?_⟩
  have pt : ∀ x : LSTOPK.realize L, (∀ u, 0 ≤ x.1 u) ∧ ∃ c s t, Rep L ι p F x.1 c s t := by
    intro x
    obtain ⟨s, hs, h1, h2, -⟩ := mem_real.1 x.2
    obtain ⟨c, t, h3⟩ := h.rep_ex h1 hs h2
    exact ⟨h1, c, s, t, h3⟩
  choose h0 c s t hc using pt
  -- the coordinates depend continuously on the point
  let I := {q : Finset U × Finset V // q ∈ L ×ˢ K ∧ F q.1 q.2}
  have : Finite I := Finite.of_injective (β := (L ×ˢ K : Finset (Finset U × Finset V))) (fun q => ⟨q.1, q.2.1⟩) fun a b hab => Subtype.ext (Subtype.mk.inj hab)
  have hcont : ∀ v, Continuous fun x => c x v := by
    intro v
    let A : I → Set (LSTOPK.realize L) := fun q => {x | ∃ c, Rep L ι p F x.1 c q.1.1 q.1.2}
    refine LocallyFinite.continuous (f := A) (locallyFinite_of_finite A) ?_ (fun q => ?_) fun q => ?_
    · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⟨(s x, t x), Finset.mem_product.2 ⟨(hc x).1, h.mem _ _ (hc x).2.1⟩, (hc x).2.1⟩, c x, hc x⟩
    · exact (h.rep_lin (Finset.mem_product.1 q.2.1).1 q.2.2).1.preimage continuous_subtype_val
    · obtain ⟨g, g1, g2⟩ := (h.rep_lin (Finset.mem_product.1 q.2.1).1 q.2.2).2
      refine ((g1 v).comp continuous_subtype_val).continuousOn.congr ?_
      rintro x ⟨c', hc'⟩
      dsimp only
      rw [h.rep_uniq (h0 x) (hc x) hc']
      exact g2 _ _ hc' v
  let N : LSTOPK.realize L → ℝ := fun x => ∑ v ∈ K.biUnion id, c x v
  have hNt : ∀ x, N x = ∑ v ∈ t x, c x v := fun x => (Finset.sum_subset (fun v hv => Finset.mem_biUnion.2 ⟨t x, h.mem _ _ (hc x).2.1, hv⟩) fun v _ hv => (hc x).2.2.2.2.1 v hv).symm
  have hN : ∀ x, 0 < N x := by
    intro x
    refine lt_of_le_of_ne (Finset.sum_nonneg fun v _ => (hc x).2.2.2.1 v) fun hz => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => (hc x).2.2.2.1 v).1 ((hNt x).symm.trans hz.symm)
    obtain ⟨s', hs', -, h2, h3⟩ := mem_real.1 x.2
    have h4 : Pm L p x.1 = 0 := by
      rw [(hc x).2.2.2.2.2]
      exact Finset.sum_eq_zero fun v hv => by rw [h1 v hv, zero_smul]
    rw [Pm_on hs' h2] at h4
    rw [Finset.sum_eq_zero (h.ind s' hs' _ h4)] at h3
    exact zero_ne_one h3
  have hmem : ∀ x, (fun v => c x v / N x) ∈ LSTOPK.realize K := by
    intro x
    refine mem_real.2 ⟨t x, h.mem _ _ (hc x).2.1, fun v => div_nonneg ((hc x).2.2.2.1 v) (hN x).le, fun v hv => ?_, ?_⟩
    · rw [(hc x).2.2.2.2.1 v hv, zero_div]
    · rw [← Finset.sum_div, ← hNt, div_self (hN x).ne']
  have himem : ∀ y : LSTOPK.realize K, pushC K ι y.1 ∈ LSTOPK.realize L := by
    intro y
    obtain ⟨t', ht', h1, h2, h3⟩ := mem_real.1 y.2
    obtain ⟨p1, p2⟩ := pushC_on h ht' h2
    refine mem_real.2 ⟨t'.image ι, (h.emb t' ht').1, fun u => Finset.sum_nonneg fun v _ => h1 v, p2, ?_⟩
    rw [Finset.sum_image fun a ha b hb e => h.injOn ht' a ha b hb e, ← h3]
    exact Finset.sum_congr rfl p1
  refine ⟨⟨fun y => ⟨pushC K ι y.1, himem y⟩, (pushC_cont.comp continuous_subtype_val).subtype_mk _⟩, ⟨fun x => ⟨fun v => c x v / N x, hmem x⟩,
    (continuous_pi fun v => (hcont v).div (continuous_finsetSum _ fun v _ => hcont v) fun x => (hN x).ne').subtype_mk _⟩, fun y => rfl, fun y => ?_⟩
  obtain ⟨t', ht', h1, h2, h3⟩ := mem_real.1 y.2
  obtain ⟨p1, p2⟩ := pushC_on h ht' h2
  let x : LSTOPK.realize L := ⟨pushC K ι y.1, himem y⟩
  have hr : Rep L ι p F x.1 y.1 (t'.image ι) t' := by
    refine ⟨(h.emb t' ht').1, (h.emb t' ht').2, p2, h1, h2, ?_⟩
    rw [Pm_on (h.emb t' ht').1 p2, h.sum_ι ht']
    exact Finset.sum_congr rfl fun v hv => by rw [p1 v hv]
  have hcy : c x = y.1 := h.rep_uniq (h0 x) (hc x) hr
  have hNx : N x = 1 := by
    rw [hNt x, hcy, ← h3]
    have : ∀ {t1 t2 : Finset V}, (∀ v, v ∉ t1 → y.1 v = 0) → (∀ v, v ∉ t2 → y.1 v = 0) → ∑ v ∈ t1, y.1 v = ∑ v ∈ t2, y.1 v := by
      intro t1 t2 e1 e2
      rw [Finset.sum_subset Finset.subset_union_left fun v _ hv => e1 v hv, Finset.sum_subset (s₁ := t2) Finset.subset_union_right fun v _ hv => e2 v hv]
    exact this (fun v hv => by rw [← hcy]; exact (hc x).2.2.2.2.1 v hv) h2
  apply Subtype.ext
  ext v
  change c x v / N x = y.1 v
  rw [hNx, hcy, div_one]

end Push

end CMDOWN

namespace CMDOWN

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM

attribute [local instance high] Finset.decidableDforallFinset

section Retr
variable {U V : Type} [LinearOrder U] [LinearOrder V]

theorem Retract.congr {K : Finset (Finset V)} {L : Finset (Finset U)} {ι ι' : V → U} (hK : IsComplex K) (h : Retract K L ι) (he : ∀ a, {a} ∈ K → ι' a = ι a) : Retract K L ι' := by
  classical
  obtain ⟨h1, h2, i, ρ, h3, h4⟩ := h
  have hv : ∀ s ∈ K, ∀ a ∈ s, ι' a = ι a := fun s hs a ha => he a (hK.2 s hs _ (Finset.singleton_subset_iff.2 ha))
  refine ⟨fun s hs => ?_, fun a b ha hb e => h2 a b ha hb (by rw [← he a ha, ← he b hb, e]), i, ρ, fun y => ?_, h4⟩
  · have : s.image ι' = s.image ι := Finset.image_congr fun a ha => hv s hs a ha
    rw [this]; exact h1 s hs
  · rw [h3 y]
    ext u
    unfold pushC
    congr 1
    refine Finset.filter_congr fun v hvv => ?_
    obtain ⟨s, hs, h5⟩ := Finset.mem_biUnion.1 hvv
    rw [hv s hs v h5]

theorem Retract.refl (K : Finset (Finset V)) : Retract K K id := by
  classical
  refine ⟨fun s hs => by rwa [Finset.image_id], fun a b _ _ h => h, ContinuousMap.id _, ContinuousMap.id _, fun y => ?_, fun y => rfl⟩
  obtain ⟨t, ht, -, h2, -⟩ := mem_real.1 y.2
  ext u
  change y.1 u = ∑ v ∈ (K.biUnion id).filter fun v => v = u, y.1 v
  by_cases hu : u ∈ K.biUnion id
  · have hm : u ∈ (K.biUnion id).filter fun v => v = u := Finset.mem_filter.2 ⟨hu, rfl⟩
    exact (Finset.sum_eq_single_of_mem u hm fun v hv hne => absurd (Finset.mem_filter.1 hv).2 hne).symm
  · rw [h2 u fun h => hu (Finset.mem_biUnion.2 ⟨t, ht, h⟩)]
    refine (Finset.sum_eq_zero fun v hv => ?_).symm
    obtain ⟨h3, rfl⟩ := Finset.mem_filter.1 hv
    exact absurd h3 hu

end Retr

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Defs

/-- the complex `K_S(1)` is a retract
of `K_S(m)` along the map `iota`, which puts the positive labels in the centre copy `(m + 1) / 2`, and for each simplex `s` of `K_S(1)` (the empty one included) the reduced integral
homology of the link of `s` is a direct summand of that of the link of its image. The same holds for `K_T(1)` and `K_T(m)` along some vertex map. -/
def THMR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m →
      (Retract (R3EVEN.KG cs χ 1 (R3EVEN.fuS χ 1) A w) (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w) (iota cs m) ∧
        LinkSummand (R3EVEN.KG cs χ 1 (R3EVEN.fuS χ 1) A w) (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w) (iota cs m)) ∧
      ∃ ι : AtomOf (FUSS.FussVtx B) → AtomOf (FUSS.FussVtx B),
        Retract (R3EVEN.KG cs χ 1 (R3EVEN.fuT χ 1) A w) (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) A w) ι ∧
          LinkSummand (R3EVEN.KG cs χ 1 (R3EVEN.fuT χ 1) A w) (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) A w) ι

/-- if `K_S(m)` is Cohen-Macaulay over `ℤ`, then `K_S(1)` is Cohen-Macaulay over `ℤ`, of the same dimension. The same for `K_T`. -/
def THMR1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m →
      (IsCM (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w) →
        IsCM (R3EVEN.KG cs χ 1 (R3EVEN.fuS χ 1) A w) ∧ dim (R3EVEN.KG cs χ 1 (R3EVEN.fuS χ 1) A w) = dim (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w)) ∧
      (IsCM (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) A w) →
        IsCM (R3EVEN.KG cs χ 1 (R3EVEN.fuT χ 1) A w) ∧ dim (R3EVEN.KG cs χ 1 (R3EVEN.fuT χ 1) A w) = dim (R3EVEN.KG cs χ m (R3EVEN.fuT χ m) A w))

def UNIT_CMDOWN : Prop := THMR ∧ THMR1 ∧ THMM ∧ THMM_T

end Defs

section Core
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

include hχ in
theorem retr_S (A : Set (Q.B →₀ ℝ)) (w : Q.G) {m : ℕ} (ho : Odd m) :
    Retract (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuS χ 1) A w) (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) (iota Q.cs m) := by
  obtain ⟨k, rfl⟩ := ho
  have hK : IsComplex (orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w)) := OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ le_rfl A)
  have hv : ∀ a, {a} ∈ orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w) → a.val ∈ P1OF.cpfL Q.cs χ 1 ∧ a.val.image (Tw Q χ 1 false w) = a.val := by
    intro a ha
    have h1 := mem_atoms_iff.1 (val_atom ha (Finset.mem_singleton_self a))
    exact ⟨((mem_Yf Q).1 h1.1).1, h1.2.2.1⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine Retract.congr hK (Retract.refl _) fun a ha => ?_
    obtain ⟨h1, h2⟩ := hv a ha
    refine atom_ext ?_
    change a.val.image (mid Q.cs 1) = a.val
    conv_rhs => rw [← Finset.image_id (s := a.val)]
    exact Finset.image_congr fun v hv => mid_one Q hχ w h1 h2 hv
  · refine Retract.congr hK (rd_level Q hχ hk w A).retract fun a ha => ?_
    obtain ⟨h1, h2⟩ := hv a ha
    refine atom_ext ?_
    exact Finset.image_congr fun v hv => mid_psi Q hχ w h1 h2 hv

include hχ in
theorem retr_T (hirr : IsIrreducible Q.M) (A : Set (Q.B →₀ ℝ)) (w : Q.G) {m : ℕ} (ho : Odd m) :
    ∃ ι : AtomOf (FUSS.FussVtx Q.B) → AtomOf (FUSS.FussVtx Q.B), Retract (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuT χ 1) A w) (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w) ι ∧
      LinkSummand (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuT χ 1) A w) (R3EVEN.KG Q.cs χ m (R3EVEN.fuT χ m) A w) ι := by
  obtain ⟨k, rfl⟩ := ho
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨id, Retract.refl _, LinkSummand.refl _⟩
  · obtain ⟨ι, p, F, h⟩ := rd_T Q hχ hirr hk w A
    exact ⟨ι, h.retract, h.ls⟩

end Core

theorem unitProof_THMR : THMR := by
  intro B W _ _ M _ _ cs hirr χ A w m ho
  refine ⟨⟨?_, unitProof_THMR_S B W M cs hirr χ A w m ho⟩, ?_⟩
  · convert retr_S (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl A w ho
  · convert retr_T (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hirr A w ho

theorem unitProof_THMR1 : THMR1 := fun B W _ _ M _ _ cs hirr χ A w m ho =>
  ⟨unitProof_THMR1_S B W M cs hirr χ A w m ho, unitProof_THMR1_T B W M cs hirr χ A w m ho⟩

theorem unitProof_CMDOWN : UNIT_CMDOWN := ⟨unitProof_THMR, unitProof_THMR1, unitProof_THMM, unitProof_THMM_T⟩

end CMDOWN
