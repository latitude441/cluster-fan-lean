/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Library.Base008.BR
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LeanExpC235

open Module

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- the reduced Euler characteristic `χ~(K) = -f_K(-1)`, where `f_K(t) = ∑_{s ∈ K} t^|s|` is the face
polynomial (the empty face included). -/
def redEuler (K : Finset (Finset V)) : ℤ := -∑ s ∈ K, (-1 : ℤ) ^ s.card

/-- the rank of the cycles `Z_i = ker (∂ : C~_i → C~_{i-1})`. -/
noncomputable def zr (K : Finset (Finset V)) (i : ℤ) : ℕ :=
  finrank ℤ (LinearMap.ker (F1.bd K i (i - 1)))

theorem finrank_chains (K : Finset (Finset V)) (n : ℤ) :
    finrank ℤ (F1.Chains K n) = (F1.faces K n).card := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Rank-nullity for the boundary map over `ℤ`. -/
theorem rank_nullity (K : Finset (Finset V)) (m n : ℤ) :
    finrank ℤ (LinearMap.ker (F1.bd K m n)) + finrank ℤ (LinearMap.range (F1.bd K m n)) =
      (F1.faces K m).card := by
  rw [← finrank_chains K m, ← (LinearMap.quotKerEquivRange (F1.bd K m n)).finrank_eq, add_comm]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker (F1.bd K m n))

theorem faces_eq_empty (K : Finset (Finset V)) (n : ℤ) (h : ∀ s ∈ K, (s.card : ℤ) ≠ n + 1) :
    F1.faces K n = ∅ := by
  unfold F1.faces
  exact Finset.filter_false_of_mem h

theorem finrank_range_eq_zero_of (K : Finset (Finset V)) (m n : ℤ) (h : F1.faces K n = ∅) :
    finrank ℤ (LinearMap.range (F1.bd K m n)) = 0 := by
  have h1 := Submodule.finrank_le (LinearMap.range (F1.bd K m n))
  have h2 : (F1.faces K n).card = 0 := by simp [h]
  rw [finrank_chains] at h1
  omega

/-- Exactness at degree `k` from vanishing reduced homology there (`∂∂ = 0` from the library). -/
theorem range_eq_ker (K : Finset (Finset V)) (hK : F1.IsComplex K) (k : ℤ)
    (hH : Subsingleton (F1.homology K k)) :
    LinearMap.range (F1.bd K (k + 1) k) = LinearMap.ker (F1.bd K k (k - 1)) := by
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff]
    refine LinearMap.ext fun c => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    exact F8.BR.bdBd K hK.2 (k + 1) k (k - 1) c
  · have h1 := Submodule.Quotient.subsingleton_iff.mp hH
    exact Submodule.comap_subtype_eq_top.mp h1

theorem finrank_range_eq (K : Finset (Finset V)) (hK : F1.IsComplex K) (m k j : ℤ) (hm : m = k + 1)
    (hj : j = k - 1) (hH : Subsingleton (F1.homology K k)) :
    finrank ℤ (LinearMap.range (F1.bd K m k)) = finrank ℤ (LinearMap.ker (F1.bd K k j)) := by
  subst hm hj
  rw [range_eq_ker K hK k hH]

/-- In the top degree (no faces one dimension up) the homology is the cycle group. -/
theorem finrank_top (K : Finset (Finset V)) (d : ℤ) (h : F1.faces K (d + 1) = ∅) :
    finrank ℤ (F1.homology K d) = finrank ℤ (LinearMap.ker (F1.bd K d (d - 1))) := by
  have hE : IsEmpty (F1.faces K (d + 1)) :=
    ⟨fun ⟨s, hs⟩ => by rw [h] at hs; simp at hs⟩
  have hR : LinearMap.range (F1.bd K (d + 1) d) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    refine LinearMap.ext fun c => ?_
    rw [Subsingleton.elim c 0, map_zero, LinearMap.zero_apply]
  have hB : (LinearMap.range (F1.bd K (d + 1) d)).comap
      (LinearMap.ker (F1.bd K d (d - 1))).subtype = ⊥ := by
    rw [hR]
    simp
  exact (Submodule.quotEquivOfEqBot _ hB).finrank_eq

theorem card_eq_zr_of_neg_one (K : Finset (Finset V)) (i : ℤ) (hi : i = -1) :
    ((F1.faces K i).card : ℤ) = (zr K i : ℤ) := by
  have h1 := rank_nullity K i (i - 1)
  have h2 : finrank ℤ (LinearMap.range (F1.bd K i (i - 1))) = 0 :=
    finrank_range_eq_zero_of K i (i - 1) (faces_eq_empty K (i - 1) (fun s _ => by omega))
  unfold zr
  omega

theorem card_eq_step (K : Finset (Finset V)) (hK : F1.IsComplex K) (i : ℤ)
    (hH : Subsingleton (F1.homology K (i - 1))) :
    ((F1.faces K i).card : ℤ) = (zr K i : ℤ) + (zr K (i - 1) : ℤ) := by
  have h1 := rank_nullity K i (i - 1)
  have h2 := finrank_range_eq K hK i (i - 1) (i - 1 - 1) (by ring) rfl hH
  unfold zr
  omega

/-- The telescoping (Euler–Poincaré below the top degree). -/
theorem tele (K : Finset (Finset V)) (hK : F1.IsComplex K) (d : ℤ)
    (hH : ∀ i : ℤ, i < d → Subsingleton (F1.homology K i)) (j : ℕ) :
    (j : ℤ) - 1 ≤ d →
      ∑ l ∈ Finset.range (j + 1), (-1 : ℤ) ^ l * ((F1.faces K ((l : ℤ) - 1)).card : ℤ) =
        (-1 : ℤ) ^ j * (zr K ((j : ℤ) - 1) : ℤ) := by
  induction j with
  | zero =>
    intro _
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
    exact card_eq_zr_of_neg_one K _ (by simp)
  | succ j ih =>
    intro hj
    rw [Finset.sum_range_succ, ih (by omega)]
    have hs := card_eq_step K hK (((j + 1 : ℕ) : ℤ) - 1) (hH _ (by omega))
    have he : zr K (((j + 1 : ℕ) : ℤ) - 1 - 1) = zr K ((j : ℤ) - 1) := by
      congr 1
      push_cast
      ring
    rw [hs, he]
    ring

theorem card_faces (K : Finset (Finset V)) (l : ℕ) :
    (F1.faces K ((l : ℤ) - 1)).card = (K.filter (fun s => s.card = l)).card := by
  unfold F1.faces
  congr 1
  exact Finset.filter_congr (fun s _ => by constructor <;> intro h <;> omega)

theorem sum_sign_eq (K : Finset (Finset V)) (N : ℕ) (hle : ∀ s ∈ K, s.card ≤ N) :
    ∑ s ∈ K, (-1 : ℤ) ^ s.card =
      ∑ l ∈ Finset.range (N + 1), (-1 : ℤ) ^ l * ((F1.faces K ((l : ℤ) - 1)).card : ℤ) := by
  have hmaps : ∀ s ∈ K, s.card ∈ Finset.range (N + 1) :=
    fun s hs => Finset.mem_range.2 (Nat.lt_succ_of_le (hle s hs))
  have h := Finset.sum_fiberwise_of_maps_to' hmaps (fun l => (-1 : ℤ) ^ l)
  rw [← h]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_faces, mul_comm]

/-- **Top Betti number from χ~, acyclic form.** A complex `K` of dimension `d` whose reduced homology over `ℤ`
vanishes in every degree `i < d` has `rank H~_d(K; ℤ) = (-1)^d χ~(K)`. -/
theorem top_betti_of_acyclic (K : Finset (Finset V)) (d : ℤ) (hK : F1.IsComplex K)
    (hd : F1.dim K = d) (hH : ∀ i : ℤ, i < d → Subsingleton (F1.homology K i)) :
    (finrank ℤ (F1.homology K d) : ℤ) = ((d.negOnePow : ℤˣ) : ℤ) * redEuler K := by
  obtain ⟨N, hN⟩ : ∃ N, K.sup Finset.card = N := ⟨_, rfl⟩
  have hle : ∀ s ∈ K, s.card ≤ N := fun s hs => by rw [← hN]; exact Finset.le_sup hs
  have hdN : d = (N : ℤ) - 1 := by rw [← hd]; unfold F1.dim; rw [hN]
  subst hdN
  have htop : F1.faces K ((N : ℤ) - 1 + 1) = ∅ :=
    faces_eq_empty K _ (fun s hs => by have := hle s hs; omega)
  rw [finrank_top K _ htop]
  have hT := tele K hK ((N : ℤ) - 1) hH N le_rfl
  have hsum := sum_sign_eq K N hle
  have hu : ((((N : ℤ) - 1).negOnePow : ℤˣ) : ℤ) = -((-1 : ℤ) ^ N) := by
    have h1 := Int.negOnePow_succ ((N : ℤ) - 1)
    rw [sub_add_cancel] at h1
    have h2 : ((N : ℤ) - 1).negOnePow = -(N : ℤ).negOnePow := by rw [h1, neg_neg]
    rw [h2, Units.val_neg, Int.coe_negOnePow_natCast]
  have hpp : (-1 : ℤ) ^ N * (-1 : ℤ) ^ N = 1 := by
    rw [← mul_pow]
    norm_num
  unfold redEuler
  rw [hu, hsum, hT]
  unfold zr
  rw [neg_mul_neg, ← mul_assoc, hpp, one_mul]

theorem link_empty (K : Finset (Finset V)) : F1.link K ∅ = K := by
  unfold F1.link
  exact Finset.filter_true_of_mem
    (fun s hs => ⟨Finset.disjoint_empty_right s, by rw [Finset.union_empty]; exact hs⟩)

/-- For a Cohen-Macaulay complex `K` of dimension `d`: `rank H~_d(K; ℤ) = (-1)^d χ~(K)`. -/
theorem C235_top_betti (K : Finset (Finset V)) (d : ℤ) (hCM : F1.IsCM K) (hd : F1.dim K = d) :
    (finrank ℤ (F1.homology K d) : ℤ) = ((d.negOnePow : ℤˣ) : ℤ) * redEuler K := by
  refine top_betti_of_acyclic K d hCM.1 hd (fun i hi => ?_)
  have h := hCM.2 ∅ hCM.1.1 i (by rw [link_empty, hd]; exact hi)
  rwa [link_empty] at h

/-- `Rec` is not among lean/proj's libraries. -/
theorem C235_top_betti_IsCMd (K : Finset (Finset V)) (d : ℤ)
    (h : F1.IsComplex K ∧ F1.dim K = d ∧ ∀ s ∈ K, ∀ i : ℤ, i < d - (s.card : ℤ) →
      Subsingleton (F1.homology (F1.link K s) i)) :
    (finrank ℤ (F1.homology K d) : ℤ) = ((d.negOnePow : ℤˣ) : ℤ) * redEuler K := by
  refine top_betti_of_acyclic K d h.1 h.2.1 (fun i hi => ?_)
  have h' := h.2.2 ∅ h.1.1 i (by simpa using hi)
  rwa [link_empty] at h'

end LeanExpC235
