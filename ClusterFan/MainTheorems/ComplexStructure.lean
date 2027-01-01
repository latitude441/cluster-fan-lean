/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.MainTheorems.Homeomorphism
public import Library.Steps.Fliso3
public import Library.Steps.Holall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem C of the geometry paper

=== HAND PROOF
The proof uses `HOLALL.unitProof_HOLALL` (`ClusterFan.Theorem_10_9_a`) and `FLISO3.unitProof_FLISO3` (`ClusterFan.Theorem_10_9_b`). The matrix `G` of a cluster is unique, so the sets `U(C, A)` and the charts of the statement are those of the library. `FLISO3` says that they cover the
space, that each chart is an open embedding, and that a change of charts is a real invertible matrix, applied to complex vectors; such a map is analytic. `HOLALL` gives the homeomorphism of the orbit space onto the cluster stability space that is, near each regular point and in each chart, an analytic
map with an invertible derivative. The matrix `K` of the statement satisfies the definition of the library, and it gives the same second coordinate.

=== FIDELITY
`sol_GeoC` proves the whole of `Challenge.Theorem_GeoC`. The statement is in charts: no Lean object "complex manifold" is used, and the complex structure of the orbit space is the one of the coordinates of `V_ℂ`.
-/

namespace ClusterFan.MainTheorems

open F1 F16 F74 F18 ClusterFan.Challenge CLSTAB CLCHART VIII10A CLJUMP
open FANCHAR (Lists)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem sol_GeoC : Challenge.Theorem_GeoC := by
  classical
  intro B W _ _ _ _ M cs χ hM
  obtain ⟨hd, ⟨hc1, hc2⟩, -⟩ := FLISO3.unitProof_FLISO3 B W M cs hM χ
  have hSW := SW_eq cs χ hM
  have hset : ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (G : B → VIII10A.Lbl cs → ℝ) (β : Finset B), IsG χ c G → chartSet cs χ hc G β = FLISO3.UA χ hc β := by
    intro c hc G β hG
    obtain rfl := (isG_GG cs χ hM hc).1 hG
    rfl
  have hch : ∀ (c : B → B →₀ ℝ) (_ : Lists χ c) (G K : B → VIII10A.Lbl cs → ℝ), IsG χ c G → chart cs χ G K = FLISO3.wC χ c K := by
    intro c hc G K hG
    obtain rfl := (isG_GG cs χ hM hc).1 hG
    rfl
  refine ⟨fun z hz => ?_, fun c hc G K β hG hK => ?_, fun c c' hc hc' G K G' K' β β' hG hK hG' hK' z hz => ?_, ?_⟩
  · rw [hSW] at hz
    obtain ⟨c, hc, β, h⟩ := (hc2 z).1 hz
    obtain ⟨K, hK, -⟩ := hc1.1 c hc
    exact ⟨c, hc, _, K, β, (isG_GG cs χ hM hc).2 rfl, hK, h⟩
  · rw [hset c hc G β hG, hch c hc G K hG]
    obtain ⟨⟨-, h1, h2⟩, -⟩ := hc1.2 c hc K hK
    refine ⟨h2 β, fun z hz => ?_, h1.isOpenEmbedding.comp (h2 β).isOpenEmbedding_subtypeVal⟩
    rw [hSW]; exact (hc2 z).2 ⟨c, hc, β, hz⟩
  · rw [hset c hc G β hG, hset c' hc' G' β' hG'] at hz
    obtain ⟨N, -, hN⟩ := (hc1.2 c hc K hK).2.2.1 β c' hc' β' K' hK' z hz
    refine ⟨fun x => (N.map ((↑) : ℝ → ℂ)).mulVec x, ?_, ?_⟩
    · exact ((Matrix.mulVecLin (N.map ((↑) : ℝ → ℂ))).toContinuousLinearMap).analyticAt _
    · rw [hch c hc G K hG, hch c' hc' G' K' hG']; exact hN
  · obtain ⟨Φ, hΦ⟩ := (HOLALL.unitProof_HOLALL B W M cs hM χ).1
    refine ⟨Φ.trans (Homeomorph.setCongr hSW.symm), fun e c hc G K β hG hK he => ?_⟩
    rw [hset c hc G β hG] at he
    obtain ⟨g, h1, h2, h3, -⟩ := hΦ e (⟨c, hc⟩, β) he
    refine ⟨g, analyticAt_pi_iff.2 fun i => (h2 i).1, h3, h1.mono fun e' h => ?_⟩
    rw [← h, hch c hc G K hG]
    have hq := (hd.2.2.2.2 c hc K).2 hK
    funext i
    show ((CLHALF.q χ c (Φ (CLFOLDOPP.oc cs e')).1.1.1 i : ℝ) : ℂ) + ((FLISO3.qbar K (Φ (CLFOLDOPP.oc cs e')).1.2.1 i : ℝ) : ℂ) * Complex.I = _
    rw [hq]; rfl

end ClusterFan.MainTheorems
