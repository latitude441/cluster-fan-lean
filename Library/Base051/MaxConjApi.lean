/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base051.Iota
public import Library.Base051.Coweight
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

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace MaxConjApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Aux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "GR" => F16.CoxeterSystem.geometricRepresentation

open Classical in

theorem eq_of_pos [Finite W] (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (q : W) (k m : B) (t : ℝ) (ht : 0 < t) (h : GR cs q (ω k) = t • ω m) : m = k := by
  have hk : ω k ∈ F9.closedChamber M := by
    intro l
    show 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot l) (ω k)
    rw [hω]; split_ifs <;> norm_num
  have hm : t • ω m ∈ F9.closedChamber M := by
    intro l
    show 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot l) (t • ω m)
    rw [map_smul, hω, smul_eq_mul]; split_ifs <;> simp [ht.le]
  have hq : GR cs q (ω k) ∈ F9.closedChamber M := by rw [h]; exact hm
  have h2 : GR cs q (ω k) = ω k :=
    F9.Glue.eq_of_mem_closedChamber cs hk hq
  have h3 : ω k = t • ω m := h2.symm.trans h
  by_contra hne
  have h4 := congrArg (fun v => F16.CoxeterMatrix.geometricForm M (simpleRoot k) v) h3
  simp only [map_smul, hω, smul_eq_mul] at h4
  have hkm : ¬ k = m := fun e => hne e.symm
  simp [hkm] at h4

end Aux

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every finite irreducible `W` and `k, j`, `W_{S-k}` and `W_{S-j}` are conjugate iff
`j = k` or `j = ι k` (`ι = opp cs Set.univ`, `σ(w₀) α_k = -α_{ι k}`). -/
theorem maxconj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (k j : B) :
    (∃ q : W, (F16.parabolic cs {k}ᶜ).map (MulAut.conj q).toMonoidHom = F16.parabolic cs {j}ᶜ) ↔
      (j = k ∨ j = F16.opp cs Set.univ k) := by
  classical
  obtain ⟨ω, hω⟩ := Coweight.exists_coweights (B := B) cs
  have hι := Iota.opp_spec cs
  have hinv : (F16.longest cs Set.univ)⁻¹ = F16.longest cs Set.univ := F20.Glue.longest_inv cs
  constructor
  · rintro ⟨q, hq⟩
    have hfix : ∀ w ∈ F16.parabolic cs {j}ᶜ,
        F16.CoxeterSystem.geometricRepresentation cs w (F16.CoxeterSystem.geometricRepresentation cs q (ω k)) =
          F16.CoxeterSystem.geometricRepresentation cs q (ω k) := by
      intro w hw
      rw [← hq] at hw
      obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hw
      have hu' := ((Coweight.stab_coweight cs ω hω k).1 u).2 hu
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [← F16.Glue.geometricRepresentation_mul_apply, show q * u * q⁻¹ * q = q * u by group,
        F16.Glue.geometricRepresentation_mul_apply, hu']
    obtain ⟨t, ht⟩ := ((Coweight.stab_coweight cs ω hω j).2 _).1 hfix
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ht
      have h0 : ω k = 0 := by
        apply F16.Glue.geometricRepresentation_apply_injective cs q
        rw [ht, map_zero]
      have := hω k k
      rw [h0, if_pos rfl] at this
      simp at this
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · right
      have h2 : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ * q) (ω k) =
          (-t) • ω (F16.opp cs Set.univ j) := by
        rw [F16.Glue.geometricRepresentation_mul_apply, ht, map_smul, Coweight.longest_coweight cs ω hω]
        simp
      have := eq_of_pos cs ω hω _ k _ (-t) (by linarith) h2
      rw [← this, hι.1]
    · left
      exact eq_of_pos cs ω hω q k j t hpos ht
  · rintro (rfl | rfl)
    · refine ⟨1, ?_⟩
      ext x
      simp [Subgroup.mem_map]
    · refine ⟨F16.longest cs Set.univ, ?_⟩
      unfold F16.parabolic
      rw [MonoidHom.map_closure]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        refine ⟨F16.opp cs Set.univ i, ?_, ?_⟩
        · intro h; apply hi
          have := congrArg (F16.opp cs Set.univ) h
          rwa [hι.1, hι.1] at this
        · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hinv]
          exact (hι.2.2 i).symm
      · rintro ⟨m, hm, rfl⟩
        refine ⟨_, ⟨F16.opp cs Set.univ m, ?_, rfl⟩, ?_⟩
        · intro h; apply hm
          have := congrArg (F16.opp cs Set.univ) h
          rwa [hι.1] at this
        · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hinv]
          rw [hι.2.2, hι.1]

end Exports

end MaxConjApi

end F51
