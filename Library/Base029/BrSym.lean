/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29

namespace BrSym

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for finite `W` the stabiliser of `ω_a` is `W_{{a}ᶜ}` (`Glue.fixer_fundamentalWeights` at `T = {a}`). -/
theorem fix_iff [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (a : B) (v : W) :
    CoxeterSystem.geometricRepresentation cs v (ω a) = ω a ↔ v ∈ parabolic cs {a}ᶜ := by
  constructor
  · intro h
    refine (Glue.fixer_fundamentalWeights cs hω {a} v).1 ?_
    intro t ht
    rw [Set.mem_singleton_iff.1 ht]
    exact h
  · intro h
    exact (Glue.fixer_fundamentalWeights cs hω {a} v).2 h a (Set.mem_singleton a)

/-- The orbit of a subgroup `H` does not change when its base point is moved by an element of `H`. -/
theorem image_shift (cs : CoxeterSystem M W) (H : Subgroup W) {u : W} (hu : u ∈ H)
    (x : B →₀ ℝ) :
    (fun u' => CoxeterSystem.geometricRepresentation cs u'
        (CoxeterSystem.geometricRepresentation cs u x)) '' (H : Set W) =
      (fun u' => CoxeterSystem.geometricRepresentation cs u' x) '' (H : Set W) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨u', hu', rfl⟩
    exact ⟨u' * u, H.mul_mem hu' hu, Glue.geometricRepresentation_mul_apply cs u' u x⟩
  · rintro ⟨u', hu', rfl⟩
    refine ⟨u' * u⁻¹, H.mul_mem hu' (H.inv_mem hu), ?_⟩
    rw [Glue.geometricRepresentation_mul_apply cs u' u⁻¹ (CoxeterSystem.geometricRepresentation cs u x),
      Glue.geometricRepresentation_inv_apply_apply]

/-- A point lies in its own orbit. -/
theorem mem_image_self (cs : CoxeterSystem M W) (H : Subgroup W) (x : B →₀ ℝ) :
    x ∈ (fun u => CoxeterSystem.geometricRepresentation cs u x) '' (H : Set W) :=
  ⟨1, H.one_mem, Glue.geometricRepresentation_one_apply cs x⟩

/-- the `W_{{b}ᶜ}`-orbits of `σ w ω_a` and `σ w' ω_a` agree iff `w' ∈ W_{{b}ᶜ} w W_{{a}ᶜ}`. -/
theorem orbit_eq_iff [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (a b : B) (w w' : W) :
    (fun u => CoxeterSystem.geometricRepresentation cs u
        (CoxeterSystem.geometricRepresentation cs w (ω a))) '' (parabolic cs {b}ᶜ : Set W) =
      (fun u => CoxeterSystem.geometricRepresentation cs u
        (CoxeterSystem.geometricRepresentation cs w' (ω a))) '' (parabolic cs {b}ᶜ : Set W) ↔
    ∃ u ∈ parabolic cs {b}ᶜ, ∃ v ∈ parabolic cs {a}ᶜ, w' = u * w * v := by
  constructor
  · intro h
    have hmem := mem_image_self cs (parabolic cs {b}ᶜ)
      (CoxeterSystem.geometricRepresentation cs w' (ω a))
    rw [← h] at hmem
    obtain ⟨u, hu, hux⟩ := hmem
    have hux' : CoxeterSystem.geometricRepresentation cs u
        (CoxeterSystem.geometricRepresentation cs w (ω a)) =
        CoxeterSystem.geometricRepresentation cs w' (ω a) := hux
    refine ⟨u, hu, (u * w)⁻¹ * w', ?_, (mul_inv_cancel_left (u * w) w').symm⟩
    rw [← fix_iff cs hω a, Glue.geometricRepresentation_mul_apply cs (u * w)⁻¹ w' (ω a), ← hux',
      ← Glue.geometricRepresentation_mul_apply cs u w (ω a),
      Glue.geometricRepresentation_inv_apply_apply]
  · rintro ⟨u, hu, v, hv, rfl⟩
    have hfix : CoxeterSystem.geometricRepresentation cs v (ω a) = ω a := (fix_iff cs hω a v).2 hv
    have hx : CoxeterSystem.geometricRepresentation cs (u * w * v) (ω a) =
        CoxeterSystem.geometricRepresentation cs u
          (CoxeterSystem.geometricRepresentation cs w (ω a)) := by
      rw [Glue.geometricRepresentation_mul_apply cs (u * w) v (ω a), hfix,
        Glue.geometricRepresentation_mul_apply cs u w (ω a)]
    rw [hx]
    exact (image_shift cs (parabolic cs {b}ᶜ) hu _).symm

/-- `B(ω_b, σ w ω_a) = B(ω_a, σ w⁻¹ ω_b)` (form invariance with `w⁻¹`, then symmetry of `B`). -/
theorem form_perp_symm (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (a b : B) (w : W) :
    CoxeterMatrix.geometricForm M (ω b) (CoxeterSystem.geometricRepresentation cs w (ω a)) =
      CoxeterMatrix.geometricForm M (ω a) (CoxeterSystem.geometricRepresentation cs w⁻¹ (ω b)) := by
  rw [← Glue.geometricForm_geometricRepresentation cs w⁻¹ (ω b)
      (CoxeterSystem.geometricRepresentation cs w (ω a)),
    Glue.geometricRepresentation_inv_apply_apply]
  exact Glue.geometricForm_comm _ _

/-- The members of the orbit set of `orbitCount cs {b}ᶜ (perpOrbit cs ω a b)`, by representatives `w`. -/
theorem mem_orbitSet_iff (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (a b : B) (O : Set (B →₀ ℝ)) :
    (∃ x ∈ perpOrbit cs ω a b,
        O = (fun u => CoxeterSystem.geometricRepresentation cs u x) '' (parabolic cs {b}ᶜ : Set W)) ↔
      ∃ w : W, CoxeterMatrix.geometricForm M (ω b) (CoxeterSystem.geometricRepresentation cs w (ω a)) = 0 ∧
        O = (fun u => CoxeterSystem.geometricRepresentation cs u
          (CoxeterSystem.geometricRepresentation cs w (ω a))) '' (parabolic cs {b}ᶜ : Set W) := by
  constructor
  · rintro ⟨x, ⟨⟨w, rfl⟩, hperp⟩, rfl⟩
    exact ⟨w, hperp, rfl⟩
  · rintro ⟨w, hperp, rfl⟩
    exact ⟨_, ⟨⟨w, rfl⟩, hperp⟩, rfl⟩

/-- BR-SYM, the bijection: `σ(W_{S-i}) σ(w) ω_s ↦ σ(W_{S-s}) σ(w⁻¹) ω_i` between the two orbit sets
(`Set.ncard_congr`; a representative `w` of each source orbit is chosen). -/
theorem brSym_aux [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (s i : B) :
    orbitCount cs {i}ᶜ (perpOrbit cs ω s i) = orbitCount cs {s}ᶜ (perpOrbit cs ω i s) := by
  unfold orbitCount
  have key : ∀ O ∈ {O : Set (B →₀ ℝ) | ∃ x ∈ perpOrbit cs ω s i,
      O = (fun u => CoxeterSystem.geometricRepresentation cs u x) '' (parabolic cs {i}ᶜ : Set W)},
      ∃ w : W, CoxeterMatrix.geometricForm M (ω i) (CoxeterSystem.geometricRepresentation cs w (ω s)) = 0 ∧
        O = (fun u => CoxeterSystem.geometricRepresentation cs u
          (CoxeterSystem.geometricRepresentation cs w (ω s))) '' (parabolic cs {i}ᶜ : Set W) :=
    fun O hO => (mem_orbitSet_iff cs ω s i O).1 hO
  choose rep hrep using key
  refine Set.ncard_congr (fun O hO => (fun u => CoxeterSystem.geometricRepresentation cs u
      (CoxeterSystem.geometricRepresentation cs (rep O hO)⁻¹ (ω i))) '' (parabolic cs {s}ᶜ : Set W))
    ?_ ?_ ?_
  · -- the image is an orbit of the target set
    intro O hO
    refine (mem_orbitSet_iff cs ω i s _).2 ⟨(rep O hO)⁻¹, ?_, rfl⟩
    rw [← form_perp_symm cs ω s i (rep O hO)]
    exact (hrep O hO).1
  · -- injective
    intro O₁ O₂ hO₁ hO₂ heq
    have heq' : (fun u => CoxeterSystem.geometricRepresentation cs u
          (CoxeterSystem.geometricRepresentation cs (rep O₁ hO₁)⁻¹ (ω i))) '' (parabolic cs {s}ᶜ : Set W) =
        (fun u => CoxeterSystem.geometricRepresentation cs u
          (CoxeterSystem.geometricRepresentation cs (rep O₂ hO₂)⁻¹ (ω i))) '' (parabolic cs {s}ᶜ : Set W) :=
      heq
    obtain ⟨u, hu, v, hv, h⟩ := (orbit_eq_iff cs hω i s _ _).1 heq'
    have h' : rep O₂ hO₂ = v⁻¹ * rep O₁ hO₁ * u⁻¹ := by
      calc rep O₂ hO₂ = ((rep O₂ hO₂)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (u * (rep O₁ hO₁)⁻¹ * v)⁻¹ := by rw [h]
        _ = v⁻¹ * rep O₁ hO₁ * u⁻¹ := by simp only [mul_inv_rev, inv_inv, mul_assoc]
    refine (hrep O₁ hO₁).2.trans (Eq.trans ?_ (hrep O₂ hO₂).2.symm)
    exact (orbit_eq_iff cs hω s i _ _).2
      ⟨v⁻¹, (parabolic cs _).inv_mem hv, u⁻¹, (parabolic cs _).inv_mem hu, h'⟩
  · -- surjective
    intro O' hO'
    obtain ⟨w', hperp', rfl⟩ := (mem_orbitSet_iff cs ω i s O').1 hO'
    have hO : (fun u => CoxeterSystem.geometricRepresentation cs u
        (CoxeterSystem.geometricRepresentation cs w'⁻¹ (ω s))) '' (parabolic cs {i}ᶜ : Set W) ∈
        {O : Set (B →₀ ℝ) | ∃ x ∈ perpOrbit cs ω s i,
          O = (fun u => CoxeterSystem.geometricRepresentation cs u x) '' (parabolic cs {i}ᶜ : Set W)} := by
      refine (mem_orbitSet_iff cs ω s i _).2 ⟨w'⁻¹, ?_, rfl⟩
      rw [form_perp_symm cs ω s i w'⁻¹, inv_inv]
      exact hperp'
    refine ⟨_, hO, ?_⟩
    obtain ⟨u, hu, v, hv, h⟩ := (orbit_eq_iff cs hω s i _ _).1 (hrep _ hO).2
    show (fun u => CoxeterSystem.geometricRepresentation cs u
        (CoxeterSystem.geometricRepresentation cs (rep _ hO)⁻¹ (ω i))) '' (parabolic cs {s}ᶜ : Set W) =
      (fun u => CoxeterSystem.geometricRepresentation cs u
        (CoxeterSystem.geometricRepresentation cs w' (ω i))) '' (parabolic cs {s}ᶜ : Set W)
    refine (orbit_eq_iff cs hω i s _ _).2 ⟨v, hv, u, hu, ?_⟩
    rw [h]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W`, fundamental weights `ω` and
all `s`, `i`: the number of `W_{S-i}`-orbits on `W ω_s ∩ ω_i^⊥` equals the number of `W_{S-s}`-orbits on
`W ω_i ∩ ω_s^⊥`. -/
theorem brSym [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (s i : B) :
    orbitCount cs {i}ᶜ (perpOrbit cs ω s i) = orbitCount cs {s}ᶜ (perpOrbit cs ω i s) := by
  exact brSym_aux cs hω s i

end Exports

end BrSym

end F29
