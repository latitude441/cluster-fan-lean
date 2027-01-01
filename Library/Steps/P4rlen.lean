/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.Carter
public import Library.Base009.CarterRoot
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PaperIV

open scoped BigOperators

universe u v

/-- The reflection-length sentence in Section 2. -/
def ReflectionLengthStatement : Prop :=
  ∀ (I : Type u) (W : Type v) [Group W] [Finite W]
      (M : CoxeterMatrix I) (cs : CoxeterSystem M W) (w : W),
    let ρ := F9.CoxeterSystem.geometricRepresentation cs
    let ℓ := F9.reflLength cs w
    LinearMap.det (ρ w) = (-1 : ℝ) ^ ℓ ∧
      Module.finrank ℝ (LinearMap.ker (ρ w - LinearMap.id)) = Nat.card I - ℓ

variable {I W : Type*} [Group W] {M : CoxeterMatrix I}

/-- In the simple-root basis, a simple reflection changes only its own row of the identity. -/
private theorem determinant_simple [Fintype I] (cs : CoxeterSystem M W) (i : I) :
    LinearMap.det (F9.CoxeterSystem.geometricRepresentation cs (cs.simple i)) = -1 := by
  classical
  let b : Module.Basis I ℝ (I →₀ ℝ) := Finsupp.basisSingleOne
  let A := LinearMap.toMatrix b b (F9.CoxeterSystem.geometricRepresentation cs (cs.simple i))
  have hentry (j k : I) :
      A j k = (F9.CoxeterSystem.geometricRepresentation cs (cs.simple i) (F9.simpleRoot k)) j := by
    simp only [A, LinearMap.toMatrix_apply]
    rfl
  have hupdate : A = (1 : Matrix I I ℝ).updateRow i (A i) := by
    ext j k
    by_cases hj : j = i
    · subst j
      simp
    · rw [Matrix.updateRow_ne hj, hentry, F9.Glue.geometricRepresentation_simple_apply]
      simp [F9.simpleRoot, Finsupp.single_apply, Matrix.one_apply, hj, eq_comm]
  have hrow : (∑ k : I, (A i k) • (1 : Matrix I I ℝ) k) = A i := by
    funext k
    simp [Matrix.one_apply, Finset.sum_apply, Pi.smul_apply]
  have hdiag : A i i = -1 := by
    rw [hentry, F9.Glue.geometricRepresentation_simple_simpleRoot]
    simp [F9.simpleRoot]
  calc
    _ = A.det := (LinearMap.det_toMatrix b _).symm
    _ = ((1 : Matrix I I ℝ).updateRow i (A i)).det := congrArg Matrix.det hupdate
    _ = A i i := by
      simpa only [hrow, Matrix.det_one, smul_eq_mul, mul_one] using
        Matrix.det_updateRow_sum (1 : Matrix I I ℝ) i (A i)
    _ = -1 := hdiag

private noncomputable def determinantCharacter (cs : CoxeterSystem M W) : W →* ℝ :=
  LinearMap.det.comp (F9.CoxeterSystem.geometricRepresentation cs)

private theorem determinant_reflection [Fintype I] (cs : CoxeterSystem M W) {t : W}
    (ht : cs.IsReflection t) : determinantCharacter cs t = -1 := by
  obtain ⟨g, i, rfl⟩ := ht
  let δ := determinantCharacter cs
  calc
    δ (g * cs.simple i * g⁻¹) = δ (g * g⁻¹) * δ (cs.simple i) := by
      simp only [map_mul]
      ac_rfl
    _ = δ (cs.simple i) := by simp
    _ = -1 := determinant_simple cs i

private theorem determinant_reflection_product [Fintype I] (cs : CoxeterSystem M W)
    (ts : List W) (hts : ∀ t ∈ ts, cs.IsReflection t) :
    determinantCharacter cs ts.prod = (-1 : ℝ) ^ ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht : cs.IsReflection t := hts t (by simp)
    have htail : ∀ s ∈ ts, cs.IsReflection s := fun s hs => hts s (by simp [hs])
    rw [List.prod_cons, map_mul, determinant_reflection cs ht, ih htail,
      List.length_cons, pow_succ']

theorem reflectionLengthStatement : ReflectionLengthStatement.{u, v} := by
  intro I W _ _ M cs w
  have : Finite I := F9.Glue.finite_index cs
  have : Fintype I := Fintype.ofFinite I
  dsimp only
  constructor
  · obtain ⟨ts, hlen, hts, hprod⟩ := F9.Carter.exists_list_reflLength cs w
    change determinantCharacter cs w = _
    rw [← hlen, ← hprod]
    exact determinant_reflection_product cs ts hts
  · have h := F9.Carter.carter_reflLength_add_finrank_ker' cs
      (F9.CarterRoot.exists_root_perp_fix' cs) w
    rw [Nat.card_eq_fintype_card]
    omega

end PaperIV
