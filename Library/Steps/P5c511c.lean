/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base075.Main
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5C511C

open F1 F2 F16 F18 F75

attribute [local instance] F16.AtomOf.linearOrder

/-- The dimension `dim ker(σ(u) ∘ d - 1)` of the fixed space of the twisted element. -/
noncomputable def fixDim {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) (d : Equiv.Perm B) : ℤ :=
  (Module.finrank ℝ (LinearMap.ker
    ((CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) : ℤ)

/-- FAN: for a complete simplicial fan in `E` of dimension `d ≥ 1`, `H~_i(Φ[A]; ℤ) ≅ H~^{d-2-i}(Φ[Aᶜ]; ℤ)` for every `i`. -/
def FAN : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] [Fintype ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)),
    F75.IsCompleteFan E ρ Φ → 1 ≤ Module.finrank ℝ E →
      ∀ (A : Finset ι) (i : ℤ),
        Nonempty (F1.homology (F1.induced Φ A) i ≃ₗ[ℤ]
          F1.cohomology (F1.induced Φ Aᶜ) ((Module.finrank ℝ E : ℤ) - 2 - i))

/-- a complete simplicial fan in a space of dimension `0` has only the empty face. -/
def ZERO : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)),
    F75.IsCompleteFan E ρ Φ → Module.finrank ℝ E = 0 → Φ = {∅}

/-- FIX: on the fixed sphere `O_{coxAct u d}(Σ(W))`, with `D = fixDim cs u d ≥ 1`, for two disjoint vertex sets `A`, `B'`
covering every face, `H~_i(Δ[A]; ℤ) ≅ H~^{D-2-i}(Δ[B']; ℤ)` for every `i`. -/
def FIX : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] (u : W) (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j),
    1 ≤ fixDim cs u d →
      ∀ (A B' : Finset (AtomOf (CoxVertex cs))), Disjoint A B' →
        (∀ s ∈ orbitC (coxeterComplex cs) (coxAct cs u d hd), s ⊆ A ∪ B') →
          ∀ i : ℤ, Nonempty (F1.homology (F1.induced (orbitC (coxeterComplex cs) (coxAct cs u d hd)) A) i ≃ₗ[ℤ]
            F1.cohomology (F1.induced (orbitC (coxeterComplex cs) (coxAct cs u d hd)) B') (fixDim cs u d - 2 - i))

def UNIT_P5C511C : Prop := FAN ∧ ZERO ∧ FIX

end P5C511C

namespace HXP5C511CAux

attribute [local instance] F16.AtomOf.linearOrder

theorem fan_duality : P5C511C.FAN := by
  intro U _ _ ι _ _ E _ ρ Φ hΦ _ A i
  have hdegree : ((Module.finrank ℝ E : ℤ) - 1) - 1 - i =
      (Module.finrank ℝ E : ℤ) - 2 - i := by omega
  rw [← hdegree]
  exact F1.alexander_duality Φ _ (F75.fanSphere U ι E ρ Φ hΦ) A i

theorem zero_fan : P5C511C.ZERO := by
  intro U _ _ ι _ E _ ρ Φ hΦ hdim
  have hE : E = ⊥ := Submodule.finrank_eq_zero.mp hdim
  ext c
  simp only [Finset.mem_singleton]
  constructor
  · intro hc
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    have hρ : ρ a ∈ E := hΦ.2.1 c hc a ha
    rw [hE, Submodule.mem_bot] at hρ
    exact LinearIndependent.ne_zero (⟨a, ha⟩ : c) (hΦ.2.2.1 c hc) hρ
  · rintro rfl
    exact hΦ.1.1

theorem fixed_duality : P5C511C.FIX := by
  intro B W _ _ _ _ M cs _ u d hd _ A B' hAB hcover i
  let : Fintype (F2.CoxVertex cs) := Fintype.ofFinite _
  let : Fintype (F16.AtomOf (F2.CoxVertex cs)) :=
    Fintype.ofEquiv (Finset (F2.CoxVertex cs))
      ⟨F16.AtomOf.mk, F16.AtomOf.val, fun _ => rfl, fun _ => rfl⟩
  let Δ := F16.orbitC (F2.coxeterComplex cs) (F75.coxAct cs u d hd)
  have hB : F1.induced Δ Aᶜ = F1.induced Δ B' := by
    ext s
    simp only [F1.induced, Finset.mem_filter]
    constructor
    · rintro ⟨hs, hsA⟩
      refine ⟨hs, ?_⟩
      intro a ha
      exact (Finset.mem_union.mp (hcover s hs ha)).resolve_left
        (Finset.mem_compl.mp (hsA ha))
    · rintro ⟨hs, hsB⟩
      refine ⟨hs, ?_⟩
      intro a ha
      exact Finset.mem_compl.mpr fun haA => Finset.disjoint_left.mp hAB haA (hsB ha)
  have hΔ : F1.IsHomologySphere Δ (P5C511C.fixDim cs u d - 1) :=
    F75.fixedFan_isHomologySphere cs u d hd
  have hdegree : (P5C511C.fixDim cs u d - 1) - 1 - i =
      P5C511C.fixDim cs u d - 2 - i := by omega
  have h := F1.alexander_duality Δ _ hΔ A i
  rw [hB, hdegree] at h
  exact h

end HXP5C511CAux

theorem P5C511C.unitProof_P5C511C : P5C511C.UNIT_P5C511C := by
  exact ⟨HXP5C511CAux.fan_duality, HXP5C511CAux.zero_fan, HXP5C511CAux.fixed_duality⟩
