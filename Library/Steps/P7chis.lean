/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7V

/-- Characters determine finite-dimensional complex representations of a finite group. -/
def UNIT_P7CHIS : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W),
    (∀ g, LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ W (σ g)) →
      ∃ e : V ≃ₗ[ℂ] W, ∀ (g : G) (v : V), e (ρ g v) = σ g (e v)

end P7V

namespace HXP7CHISAux

open Representation Module

private theorem exists_complement {G V : Type} [Group G] [Finite G] [AddCommGroup V]
    [Module ℂ V] [NeZero (Nat.card G : ℂ)] {ρ : Representation ℂ G V}
    (P : Subrepresentation ρ) : ∃ Q : Subrepresentation ρ, IsCompl P.toSubmodule Q.toSubmodule := by
  obtain ⟨Q, h⟩ := exists_isCompl P
  exact ⟨Q, ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩⟩

private theorem split_representation {G V : Type} [Monoid G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {P Q : Subrepresentation ρ}
    (h : IsCompl P.toSubmodule Q.toSubmodule) :
    Nonempty ((P.toRepresentation.prod Q.toRepresentation).Equiv ρ) := by
  refine ⟨Representation.Equiv.mk (Submodule.prodEquivOfIsCompl _ _ h) (fun g => ?_)⟩
  apply LinearMap.ext
  intro x
  change ρ g (x.1 : V) + ρ g (x.2 : V) = ρ g ((x.1 : V) + (x.2 : V))
  exact (map_add (ρ g) _ _).symm

private theorem complement_equiv_range {G V W : Type} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) {Q : Subrepresentation ρ}
    (h : IsCompl f.ker.toSubmodule Q.toSubmodule) :
    Nonempty (Q.toRepresentation.Equiv f.range.toRepresentation) := by
  let f' : Q.toRepresentation.IntertwiningMap f.range.toRepresentation :=
    { toLinearMap := f.toLinearMap.rangeRestrict.domRestrict Q.toSubmodule
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact IntertwiningMap.isIntertwining ρ σ f g x }
  refine ⟨IntertwiningMap.ofBijective f' ⟨?_, ?_⟩⟩
  · intro x y hxy
    have hker : ((x : V) - (y : V)) ∈ f.ker.toSubmodule := by
      change f.toLinearMap ((x : V) - (y : V)) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    apply Subtype.ext
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp h.disjoint _ hker
      (Q.toSubmodule.sub_mem x.property y.property))
  · intro y
    obtain ⟨v, hv⟩ := (LinearMap.mem_range.mp y.property)
    obtain ⟨⟨k, q⟩, hsum⟩ := (Submodule.prodEquivOfIsCompl _ _ h).surjective v
    change (k : V) + (q : V) = v at hsum
    have hk : f.toLinearMap (k : V) = 0 := k.property
    refine ⟨q, Subtype.ext ?_⟩
    change f.toLinearMap (q : V) = (y : W)
    rw [← hv, ← hsum, map_add, hk, zero_add]

private theorem character_prod {G V W : Type} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (g : G) :
    (ρ.prod σ).character g = ρ.character g + σ.character g :=
  LinearMap.trace_prodMap' (ρ g) (σ g)

private theorem exists_nonzero_intertwiningMap {G V W : Type} [Group G] [Fintype G]
    [Invertible (Nat.card G : ℂ)] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (h : ρ.character = σ.character)
    (hV : 0 < finrank ℂ V) : ∃ f : ρ.IntertwiningMap σ, f ≠ 0 := by
  have hcast : (finrank ℂ (ρ.IntertwiningMap ρ) : ℂ) = (finrank ℂ (ρ.IntertwiningMap σ) : ℂ) := by
    rw [← card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ,
      ← card_inv_mul_sum_char_mul_char_eq_finrank ρ σ, h]
  have hd := Nat.cast_injective (R := ℂ) hcast
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hV
  have hid : IntertwiningMap.id ρ ≠ 0 := fun hzero => hv (DFunLike.congr_fun hzero v)
  exact Module.finrank_pos_iff_exists_ne_zero.mp
    (hd ▸ Module.finrank_pos_iff_exists_ne_zero.mpr ⟨IntertwiningMap.id ρ, hid⟩)

private theorem equiv_of_character_eq (G : Type) [Group G] [Fintype G]
    [NeZero (Nat.card G : ℂ)] [Invertible (Nat.card G : ℂ)] (n : ℕ) :
    ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρ : Representation ℂ G V) (σ : Representation ℂ G W),
      finrank ℂ V = n → ρ.character = σ.character → Nonempty (ρ.Equiv σ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V W _ _ _ _ _ _ ρ σ hn hχ
    by_cases hz : finrank ℂ V = 0
    · have hd : finrank ℂ V = finrank ℂ W := by
        have h := congrFun hχ 1
        simpa only [Representation.char_one, Nat.cast_inj] using h
      let : Subsingleton V := Module.finrank_zero_iff.mp hz
      let : Subsingleton W := Module.finrank_zero_iff.mp (hd.symm.trans hz)
      exact ⟨Representation.Equiv.mk (LinearEquiv.ofSubsingleton V W)
        (fun _ => Subsingleton.elim _ _)⟩
    · obtain ⟨f, hf⟩ := exists_nonzero_intertwiningMap hχ (Nat.pos_of_ne_zero hz)
      obtain ⟨Q, hQ⟩ := exists_complement f.ker
      obtain ⟨C, hC⟩ := exists_complement f.range
      obtain ⟨eV⟩ := split_representation hQ
      obtain ⟨eW⟩ := split_representation hC.symm
      obtain ⟨eQ⟩ := complement_equiv_range f hQ
      have hχ' : f.ker.toRepresentation.character = C.toRepresentation.character := by
        funext g
        have hV := congrFun (Representation.char_iso eV) g
        have hW := congrFun (Representation.char_iso eW) g
        rw [character_prod] at hV hW
        rw [← Representation.char_iso eQ] at hW
        exact add_right_cancel (hV.trans ((congrFun hχ g).trans hW.symm))
      have hker : f.ker.toSubmodule ≠ ⊤ := fun ht =>
        hf (IntertwiningMap.ext (LinearMap.ker_eq_top.mp ht))
      have hlt : finrank ℂ f.ker.toSubmodule < n := hn ▸ Submodule.finrank_lt hker
      obtain ⟨eK⟩ := ih _ hlt f.ker.toRepresentation C.toRepresentation rfl hχ'
      let eProd : (f.ker.toRepresentation.prod Q.toRepresentation).Equiv
          (C.toRepresentation.prod f.range.toRepresentation) :=
        Representation.Equiv.mk (eK.toLinearEquiv.prodCongr eQ.toLinearEquiv) (fun g => by
          apply LinearMap.ext
          intro x
          exact Prod.ext (IntertwiningMap.isIntertwining _ _ eK.toIntertwiningMap g x.1)
            (IntertwiningMap.isIntertwining _ _ eQ.toIntertwiningMap g x.2))
      exact ⟨eV.symm.trans (eProd.trans eW)⟩

end HXP7CHISAux

theorem P7V.unitProof_P7CHIS : P7V.UNIT_P7CHIS := by
  intro G _ _ V W _ _ _ _ _ _ ρ σ h
  let : Fintype G := Fintype.ofFinite G
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨e⟩ := HXP7CHISAux.equiv_of_character_eq G (Module.finrank ℂ V) ρ σ rfl (funext h)
  exact ⟨e.toLinearEquiv, Representation.IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap⟩
