/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.K8n
public import Library.Steps.P4t23
public import Library.Steps.P4l32w

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7T53

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **The earlier paper on parabolic geometry and homology, Theorem (Spectral rank).** -/
def UNIT_P7T53 : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    (∀ F : F16.Refl,
      SHL.Shellable (Kfw Q.cs Q.chi F w) ∧
      IsCM (Kfw Q.cs Q.chi F w) ∧
      (∀ A ∈ Kfw Q.cs Q.chi F w, (∀ A' ∈ Kfw Q.cs Q.chi F w, A ⊆ A' → A' = A) →
        2 * (A.card : ℤ) = 2 * sizeJ Q F - (PRINTBR.reflLen Q.cs (w * w) : ℤ) - corrJ Q F w ∧
        2 * (A.card : ℤ) = fixP Q w + fixN Q w + sizeJ Q F - sizeJ' Q F - corrJ Q F w) ∧
      (2 : ℤ) ∣ corrJ Q F w ∧ Int.ModEq 2 (corrJ Q F w / 2) (bw Q w : ℤ)) ∧
    (sizeJ' Q F16.Refl.S = sizeJ Q F16.Refl.SR ∧ sizeJ' Q F16.Refl.SR = sizeJ Q F16.Refl.S ∧
      sizeJ Q F16.Refl.S + sizeJ Q F16.Refl.SR = (Fintype.card Q.B : ℤ)) ∧
    (twoR Q F16.Refl.S w + twoR Q F16.Refl.SR w =
        2 * (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) ∧
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) =
        (Fintype.card Q.B : ℤ) - (PRINTBR.reflLen Q.cs (w * w) : ℤ)) ∧
    corrJ Q F16.Refl.S w + corrJ Q F16.Refl.SR w = 0 ∧
    bw Q w ≤ 1 ∧
    (PRINTBR.reflLen Q.cs (w * w) = 2 * (nonreal Q w / 2) ∧ nonreal Q w = 2 * (nonreal Q w / 2))

end P7T53

namespace P7T53

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `J'` of `S` is `J` of `SR`, and conversely; the two classes partition the nodes. -/
theorem sizes (Q : CoxFactor) :
    sizeJ' Q F16.Refl.S = sizeJ Q F16.Refl.SR ∧ sizeJ' Q F16.Refl.SR = sizeJ Q F16.Refl.S ∧
      sizeJ Q F16.Refl.S + sizeJ Q F16.Refl.SR = (Fintype.card Q.B : ℤ) := by
  classical
  have h1 : sizeJ' Q F16.Refl.S = sizeJ Q F16.Refl.SR := by
    unfold sizeJ' sizeJ
    congr 2
    apply Finset.filter_congr
    intro j _
    simp [HXRF.InJ]
  have h2 : sizeJ' Q F16.Refl.SR = sizeJ Q F16.Refl.S := by
    unfold sizeJ' sizeJ
    congr 2
    apply Finset.filter_congr
    intro j _
    simp [HXRF.InJ]
  refine ⟨h1, h2, ?_⟩
  rw [← h1]
  unfold sizeJ sizeJ'
  rw [← Finset.card_univ]
  exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => HXRF.InJ Q F16.Refl.S j)

theorem unitProof_P7T53 : UNIT_P7T53 := by
  intro Q w
  have hD := P4T23.unitProof_P4T23.1
  obtain ⟨_, _, ⟨hb, _⟩, hL⟩ := P4L32W.unitProof_P4L32W Q w
  have hR := RHOP.unitProof_RHOP.2.1 Q w
  have hS := sizes Q
  have hDS := hD Q F16.Refl.S w
  have hDSR := hD Q F16.Refl.SR w
  have hLS := hL F16.Refl.S
  have hLSR := hL F16.Refl.SR
  have hsum : corrJ Q F16.Refl.S w + corrJ Q F16.Refl.SR w = 0 := hLS.2.1
  have hrefl : PRINTBR.reflLen Q.cs (w * w) = 2 * (nonreal Q w / 2) := by
    have h1 := hDS.1
    have h2 := hDS.2.1
    omega
  have htwo : ∀ F : F16.Refl, twoR Q F w = 2 * (dim (Kfw Q.cs Q.chi F w) + 1) := by
    intro F
    have h1 := (hD Q F w).1
    have h2 := (hL F).2.2
    have h3 := (hL F).1
    linarith
  have htwoL : ∀ F : F16.Refl,
      twoR Q F w = 2 * sizeJ Q F - (PRINTBR.reflLen Q.cs (w * w) : ℤ) - corrJ Q F w := by
    intro F
    rw [htwo F]
    exact (hD Q F w).2.1
  have hE1 : twoR Q F16.Refl.S w + twoR Q F16.Refl.SR w =
      2 * (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) := by
    have h1 := htwo F16.Refl.S
    have h2 := htwo F16.Refl.SR
    have h3 := hDS.2.2
    omega
  have hE2 : (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) =
      (Fintype.card Q.B : ℤ) - (PRINTBR.reflLen Q.cs (w * w) : ℤ) := by
    have h1 := htwoL F16.Refl.S
    have h2 := htwoL F16.Refl.SR
    have h3 := hS.2.2
    omega
  have hnon : nonreal Q w = 2 * (nonreal Q w / 2) := by
    have h1 : twoR Q F16.Refl.S w + twoR Q F16.Refl.SR w = 2 * (fixP Q w + fixN Q w) := by
      have a := hS.1
      have b := hS.2.1
      unfold twoR
      omega
    have h2 := hR.2.2
    omega
  refine ⟨?_, hS, ⟨hE1, hE2⟩, hsum, hb, ⟨hrefl, hnon⟩⟩
  intro F
  have hK := K8N.unitProof_K8N Q F w
  have hcorr : corrJ Q F w = -2 * P4DIMB.epsJ Q F * (bw Q w : ℤ) := (hL F).1
  have heps : P4DIMB.epsJ Q F = 1 ∨ P4DIMB.epsJ Q F = -1 := by
    unfold P4DIMB.epsJ
    split_ifs <;> simp
  refine ⟨hK.1, hK.2.2, ?_, ?_, ?_⟩
  · intro A hA hmax
    have h := hK.2.1 A hA hmax
    refine ⟨by rw [h]; exact htwoL F, by rw [h]; rfl⟩
  · rcases heps with e | e <;> rw [hcorr, e] <;> omega
  · unfold Int.ModEq
    rcases heps with e | e <;> rw [hcorr, e] <;> omega

end P7T53
