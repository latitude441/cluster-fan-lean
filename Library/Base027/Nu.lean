/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace Nu

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Conjugation by `w₁ = w₀(K + t)` maps the simple reflections `s_k`, `k ∈ K`, onto `s_{ι k}`
(`Glue.longest_conj_simple`, `K ⊆ K + t`). -/
theorem conj_image_simple [Finite W] (cs : CoxeterSystem M W) (K : Set B) (t : B) :
    (MulAut.conj (longest cs (insert t K))).toMonoidHom '' (cs.simple '' K) =
      cs.simple '' (opp cs (insert t K) '' K) := by
  rw [Set.image_image, Set.image_image]
  apply Set.image_congr
  intro k hk
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact Glue.longest_conj_simple cs (insert t K) (Set.mem_insert_of_mem t hk)

/-- `ι_J(K) = J - ι_J t` for `J = K + t`, `t ∉ K` (`ι_J` is an involution of `J`). -/
theorem opp_image_eq [Finite W] (cs : CoxeterSystem M W) (K : Set B) (t : B) (ht : t ∉ K) :
    opp cs (insert t K) '' K = insert t K \ {opp cs (insert t K) t} := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Glue.opp_mem cs (insert t K) (Set.mem_insert_of_mem t hk), ?_⟩
    intro hx
    rw [Set.mem_singleton_iff] at hx
    have h2 := congrArg (opp cs (insert t K)) hx
    rw [Glue.opp_opp cs (insert t K) (Set.mem_insert_of_mem t hk),
      Glue.opp_opp cs (insert t K) (Set.mem_insert t K)] at h2
    exact ht (h2 ▸ hk)
  · rintro ⟨hxJ, hxne⟩
    refine ⟨opp cs (insert t K) x, ?_, Glue.opp_opp cs (insert t K) hxJ⟩
    rcases Set.mem_insert_iff.mp (Glue.opp_mem cs (insert t K) hxJ) with h | h
    · exfalso
      apply hxne
      rw [Set.mem_singleton_iff]
      calc x = opp cs (insert t K) (opp cs (insert t K) x) :=
            (Glue.opp_opp cs (insert t K) hxJ).symm
        _ = opp cs (insert t K) t := by rw [h]
    · exact h

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- It fixes F_{S-K-t}
pointwise", F_J := {ω_j : For finite `W`, fundamental weights `ω`, `K ⊆ B`, `t`
and `j ∉ K + t`: `w₁ = w₀(K + t)` fixes `ω_j`. (The library's `t ∉ K` is not needed here.) -/
theorem flipNu_fix [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (K : Set B) (t j : B) (hj : j ∉ insert t K) :
    CoxeterSystem.geometricRepresentation cs (longest cs (insert t K)) (ω j) = ω j := by
  have hle : parabolic cs (insert t K) ≤ parabolic cs ({j}ᶜ : Set B) := by
    rw [Glue.parabolic_le_iff]
    intro i hi
    apply Glue.simple_mem_parabolic
    rw [Set.mem_compl_singleton_iff]
    rintro rfl
    exact hj hi
  have hmem : longest cs (insert t K) ∈ parabolic cs ({j}ᶜ : Set B) :=
    hle (Glue.longest_mem_parabolic cs (insert t K))
  exact (Glue.fixer_fundamentalWeights cs hω {j} _).2 hmem j (Set.mem_singleton j)

/-- so w1 W_K w1 = W_{nu(K,t)}"; For finite `W`, `K ⊆ B` and `t ∉ K`, with `J = K + t` and `ι_J = opp cs J`:
`w₁ W_K w₁⁻¹ = W_{J - ι_J t}` (`w₁ = w₀(J)`). -/
theorem flipNu_conj [Finite W] (cs : CoxeterSystem M W) (K : Set B) (t : B) (ht : t ∉ K) :
    (parabolic cs K).map (MulAut.conj (longest cs (insert t K))).toMonoidHom =
      parabolic cs (insert t K \ {opp cs (insert t K) t}) := by
  have himage : (MulAut.conj (longest cs (insert t K))).toMonoidHom '' (cs.simple '' K) =
      cs.simple '' (opp cs (insert t K) '' K) :=
    conj_image_simple cs K t
  have hset : opp cs (insert t K) '' K = insert t K \ {opp cs (insert t K) t} :=
    opp_image_eq cs K t ht
  show (Subgroup.closure (cs.simple '' K)).map (MulAut.conj (longest cs (insert t K))).toMonoidHom =
    Subgroup.closure (cs.simple '' (insert t K \ {opp cs (insert t K) t}))
  rw [MonoidHom.map_closure, himage, hset]

/-- For finite `W`, fundamental weights `ω`,
`K ⊆ B` and `t`: `w₀(K + t)` moves `ω_t`. (The library's `t ∉ K` is not needed.) -/
theorem flipNu_move [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (K : Set B) (t : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs (insert t K)) (ω t) ≠ ω t := by
  intro heq
  have hinv := Glue.geometricForm_geometricRepresentation cs (longest cs (insert t K))
    (simpleRoot t) (ω t)
  have hroot := (Glue.longest_simpleRoot_parabolic cs (insert t K)
    (Glue.finite_parabolic cs (insert t K)) (Set.mem_insert t K)).2
  rw [heq, hroot, LinearMap.map_neg₂, hω t (opp cs (insert t K) t), hω t t] at hinv
  by_cases hιt : opp cs (insert t K) t = t
  · norm_num [hιt] at hinv
  · norm_num [hιt] at hinv

end Exports

end Nu

end F27
