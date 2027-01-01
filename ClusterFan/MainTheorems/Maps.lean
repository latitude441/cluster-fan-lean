/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.Challenge
public import Library.Steps.Rem8
public import Library.Steps.Fanzeta
public import Library.Steps.Fussfanab
public import Library.Steps.Signcut
public import Library.Steps.Reflhbase
public import Library.Steps.Fandih
public import Library.Base056.Rot

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The maps `R` and `S` of the separately written statements

=== HAND PROOF
`rho_ray`: the vector `ρ_ν(v)` of the statement is the ray `xiRay` of the library, because the printed position of the label `b` is its level, and this is the value of each
decoration at `b`. `exists_RS`: the theorem `REM8.dih1` gives the permutations `R`, `S` and `S_2 = R⁻¹ S` with the printed formulas, the dihedral relations, and the commutation with
`W`. From `R S R⁻¹ = R² S` and `S² = 1` follows `S R S = R⁻¹`. The maps are automorphisms of the complex by the theorems on `Rx` and `Sx`. By `FANZETA.unitProof_FANZETA`
multiplication by `ζ` sends the ray of `v` in the first copy to the ray of `v` in the second copy, and this one to the ray of `R v` in the first copy; twice this is `ζ²`. The same theorem
gives the two formulas for the complex conjugation. `after_eq` and `KF_congr`: the map `F ∘ w` of the statement has the printed values at the vertices, and an orbit complex depends only on
the values at the vertices. `isGood_of`: the strong Cohen-Macaulay property of the library contains the four clauses of `IsGood`.

=== FIDELITY
The lemmas are auxiliary. `exists_RS` proves each clause of `Challenge.IsRS`, and these clauses are the printed facts on `R` and `S`.
-/

namespace ClusterFan.MainTheorems

open F1 F16 F74 F18 ClusterFan.Challenge
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M)

/-- the data of one group, as the library bundles them -/
def QQ : CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hM }

include hM in
theorem rho_ray {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) (ν : Bool) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    rho cs χ ν v = xiRay χ k ⟨ν, v⟩ := by
  have ha : v.root ∈ aPos cs := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  have h1 : (P1OF.pos χ 1 (v.root, 1) : ℝ) = ((k v.root).val : ℝ) := by
    rw [FUSSFIX.pos_lev cs χ hM ha, SGC.kval cs χ hM hk ha]
  unfold rho xiRay xiAngle ROTCM.rotL
  rw [h1]
  simp

include hM in
theorem exists_dec : ∃ k, IsDecoration cs χ k := F78.decorationExists_glue B W M cs hM χ

theorem rotL_add (a b : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : ROTCM.rotL B a (ROTCM.rotL B b z) = ROTCM.rotL B (a + b) z := by
  unfold ROTCM.rotL
  ext i <;> simp [Real.cos_add, Real.sin_add] <;> ring

include hM in
theorem aut_iff {F : Equiv.Perm (Vt cs χ)} {T : CPFVtx B → CPFVtx B} (hF : ∀ v, (F v).1 = T v.1) (hT : IsSimpAut (cpf cs χ) T) (A : Finset (Vt cs χ)) :
    (A.image fun v => (F v).1) ∈ cpf cs χ ↔ (A.image fun v => v.1) ∈ cpf cs χ := by
  have hs : (A.image fun v => v.1) ⊆ verts (cpf cs χ) := by
    intro x hx; obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx; exact v.2
  rw [hT.2 _ hs, Finset.image_image]
  have : (A.image fun v => (F v).1) = A.image (T ∘ fun v => v.1) := Finset.image_congr fun v _ => hF v
  rw [this]

include hM in
theorem exists_RS : ∃ ρ σ : Equiv.Perm (Vt cs χ), IsRS cs χ ρ σ ∧ REM8.IsDih (χ.order + 2) ρ σ (ρ⁻¹ * σ) ∧
    (∀ v, ((ρ⁻¹ * σ) v).1 = SRx χ v.1) := by
  obtain ⟨R, S, S₂, hR, hS, hS₂, hD, hc⟩ := REM8.dih1 B W M cs hM χ
  obtain ⟨hord, hSS, hS2, -⟩ := id hD
  obtain ⟨k, hk⟩ := exists_dec cs χ hM
  subst hS2
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have hz := (FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).2
  have hRSR : S * R * S = R⁻¹ := by
    have h := (hD.2.2.2.2.2.2.2.1 1).1
    have e : R * S * R⁻¹ = R ^ 2 * S := by simpa using h
    have e2 : S * R⁻¹ = R * S := by
      have := congrArg (fun x => R⁻¹ * x) e
      simpa [mul_assoc, pow_two] using this
    calc S * R * S = S * (R * S) := by rw [mul_assoc]
      _ = S * (S * R⁻¹) := by rw [e2]
      _ = R⁻¹ := by rw [← mul_assoc, hSS, one_mul]
  have hRv : ∀ v : Vt cs χ, Rx χ v.1 ∈ verts (cpf cs χ) := fun v => hR v ▸ (R v).2
  refine ⟨R, S, ⟨hR, hS, ?_, ?_, ⟨hSS, hRSR, by rw [← hord]; exact pow_orderOf_eq_one R⟩, ?_, ?_⟩, hD, hS₂⟩
  · intro A F hF
    rcases hF with rfl | rfl
    · exact aut_iff cs χ hM hR (F56.Rot.rx_isSimpAut (QQ cs χ hM)) A
    · exact aut_iff cs χ hM hS (F56.Base.fx_isSimpAut (QQ cs χ hM) Refl.S) A
  · intro w v v' hv
    have h0 : v' = ⟨act cs w v.1, (hc w).choose v.1 v.2⟩ := Subtype.ext hv
    have h1 := (hc w).choose_spec.1
    rw [h0]
    exact ⟨h1 R (Subgroup.subset_closure (by simp)) v, h1 S (Subgroup.subset_closure (by simp)) v⟩
  · intro v ν
    rw [rho_ray cs χ hM hk ν v.2, rho_ray cs χ hM hk ν (R v).2, hR]
    obtain ⟨-, ⟨-, z1, z2⟩, -⟩ := hz v.1 v.2
    have h2 : ROTCM.rotL B (2 * Real.pi / ((χ.order : ℝ) + 2)) (xiRay χ k ⟨ν, v.1⟩) = FANZETA.zmul χ (FANZETA.zmul χ (xiRay χ k ⟨ν, v.1⟩)) := by
      rw [FANZETA.zmul_eq, FANZETA.zmul_eq, rotL_add]; congr 2; ring
    rw [h2]
    cases ν
    · rw [z1, z2]
    · rw [z2, ← (hz _ (hRv v)).2.1.2.1]
  · intro v
    obtain ⟨-, -, -, -, c1, c2⟩ := hz v.1 v.2
    rw [rho_ray cs χ hM hk false v.2, rho_ray cs χ hM hk false (S v).2, rho_ray cs χ hM hk true v.2, rho_ray cs χ hM hk true ((R⁻¹ * S) v).2, hS, hS₂]
    exact ⟨c1, c2⟩

/-- the map of the statement is the map of the library on the vertices -/
theorem after_eq (F : Equiv.Perm (Vt cs χ)) (w : W) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    ∃ h : act cs w v ∈ verts (cpf cs χ), after cs χ F w v = (F ⟨act cs w v, h⟩).1 := by
  have h := F44.Vert.act_mem_verts cs χ w hv
  exact ⟨h, by unfold after; rw [dif_pos h]⟩

/-- the orbit complex depends only on the values of the map on the vertices -/
theorem KF_congr (F : Equiv.Perm (Vt cs χ)) (w : W) {T : CPFVtx B → CPFVtx B} (h : ∀ v ∈ verts (cpf cs χ), after cs χ F w v = T v) :
    Challenge.KF cs χ F w = orbitC (cpf cs χ) T :=
  FANDIH.orbit_congr fun s hs v hv => h v (cpf_face_subset_verts cs χ s hs hv)

theorem isGood_of {V : Type} [LinearOrder V] {K : Finset (Finset V)} {n : ℤ} (h : REFLH.HCMW K n) : IsGood K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h4, h3, fun A hA => ?_⟩
  obtain ⟨-, a, b⟩ := h5 A hA
  exact ⟨_, a ▸ b⟩

theorem dimSq_eq (w : W) : dimSq cs w = Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w ^ 2 - 1)) := by
  unfold dimSq; rw [map_mul, pow_two]
end

end ClusterFan.MainTheorems
