/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n
public import Library.Steps.Oddsph
public import Library.Steps.P4l37w

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L37F

def UNIT_P4L37F : Prop := ODDSPH.DJCHAR → P4L37W.FULL

end P4L37F

namespace HXP4L37FAux

open Finset F1 F16 F18 LTJ Classical

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private card_orbit_faces euler_cast euler_mod_two finsetCongr_pow from Library.Steps.Oddsph

/-- The faces fixed by the square and moved by the original permutation occur in pairs. -/
theorem rchi_square_mod_two {V : Type} [Fintype V] (X : Finset (Finset V))
    (g : Equiv.Perm V) (hX : LCTRO.IsCx X) (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X) :
    (LCTRE.rchi (LCTRO.K X g) : ZMod 2) = (LCTRE.rchi (LCTRO.K X (g ^ 2)) : ZMod 2) := by
  classical
  rw [euler_mod_two, euler_mod_two, card_orbit_faces X g hX, card_orbit_faces X (g ^ 2) hX]
  apply (ZMod.natCast_eq_natCast_iff _ _ 2).2
  simpa only [pow_one, finsetCongr_pow] using
    HXODDSPHAux.fixed_count_pow_two X g.finsetCongr hg 1

theorem square_action (Q : CoxFactor) (F : Refl) (w : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) (v : Vt Q) :
    ((g ^ 2) v : CPFVtx Q.B) = act Q.cs (w * w) v := by
  rw [pow_two]
  calc
    (g (g v) : CPFVtx Q.B) = Fx Q.chi F (act Q.cs w (g v)) := hg (g v)
    _ = act Q.cs w (Fx Q.chi F (g v)) := F52.Shared.fx_act Q F w (g v).2
    _ = act Q.cs w (act Q.cs w v) := by
      rw [hg v, Tmap, F52.Shared.fx_fx Q F (F52.Shared.act_mem_verts Q w v.2)]
    _ = act Q.cs (w * w) v := (F52.Shared.act_mul Q.cs w w v).symm

theorem det_square (Q : CoxFactor) (w : Q.G) :
    LinearMap.det (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w)) = 1 := by
  have hn : 0 ≤ LinearMap.det (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w)) := by
    rw [map_mul, map_mul]
    exact mul_self_nonneg _
  apply (pow_eq_one_iff_of_nonneg hn (orderOf_pos (w * w)).ne').mp
  rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]

theorem square_euler (dj : ODDSPH.DJCHAR) (Q : CoxFactor) (F : Refl) (w : Q.G)
    (g : Equiv.Perm (Vt Q)) (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) :
    LCTRE.rchi (LCTRO.K (Xc Q) (g ^ 2)) = (-1 : ℤ) ^ (Fintype.card Q.B + 1) *
      (((Q.chi.order + 1) ^ Module.finrank ℝ
        (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℕ) : ℤ) := by
  classical
  let d := Module.finrank ℝ
    (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1))
  have hmap := HXLTJAux.xc_map Q F w g hg
  have hmap₂ (s) (hs : s ∈ Xc Q) : s.map (g ^ 2).toEmbedding ∈ Xc Q := by
    change (g ^ 2).finsetCongr s ∈ Xc Q
    rw [finsetCongr_pow, pow_two]
    exact hmap _ (hmap s hs)
  have hT := LCTRO.unitProof_TRO (Vt Q) (Xc Q) (g ^ 2) (HXLTJAux.xc_isCx Q) hmap₂
  obtain ⟨φ, hφ⟩ := hT.1
  have hc := dj Q (w * w) (g ^ 2) (square_action Q F w g hg) φ hφ
  rw [det_square, one_mul] at hc
  change ((LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) : ℚ) : ℝ) =
    ((Q.chi.order : ℝ) + 1) ^ (d : ℤ) at hc
  rw [zpow_natCast] at hc
  have htrace : LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
      (((Q.chi.order + 1) ^ d : ℕ) : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hc
  have heuler : LCTRO.rchiK (Xc Q) (g ^ 2) =
      (-1 : ℚ) ^ (Fintype.card Q.B + 1) * (((Q.chi.order + 1) ^ d : ℕ) : ℚ) := by
    rw [← hT.2 φ hφ, Finset.sum_eq_single (Fintype.card Q.B)]
    · rw [htrace]
    · intro k _ hk
      have := G1D.unitProof_G1D Q k hk
      rw [HXLTJAux.trace_zero_of_sub, mul_zero]
    · intro hn
      have hlt : Fintype.card (Vt Q) < Fintype.card Q.B := by
        simp only [Finset.mem_range] at hn
        omega
      have := HXLTJAux.H_sub_of_gt Q _ hlt
      rw [HXLTJAux.trace_zero_of_sub, mul_zero]
  exact_mod_cast (euler_cast (Xc Q) (g ^ 2)).symm.trans heuler

theorem parity (dj : ODDSPH.DJCHAR) (Q : CoxFactor) (F : Refl) (w : Q.G) :
    P4L37W.PAR Q F w := by
  classical
  obtain ⟨g, hg⟩ := HXLTJAux.exists_g Q F w
  let a : ℤ := LCTRJ.sgn (SG3N.rJ Q F w - 1) * LCTRE.rchi (Kfw Q.cs Q.chi F w)
  let b : ℕ := (Q.chi.order + 1) ^ Module.finrank ℝ
    (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1))
  have ha : SG3N.NF Q F w = (a : ℚ) := by simp [a, SG3N.NF, HXLTJAux.sg_eq]
  have heq : LCTRE.rchi (Kfw Q.cs Q.chi F w) = LCTRE.rchi (LCTRO.K (Xc Q) g) := by
    exact_mod_cast (HXLTJAux.rchiK_eq Q F w g hg).symm.trans (euler_cast _ _)
  have hsign : (LCTRJ.sgn (SG3N.rJ Q F w - 1) : ZMod 2) = 1 := by
    unfold LCTRJ.sgn
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (SG3N.rJ Q F w - 1)) with h | h <;> rw [h] <;> decide
  have hsquare : LCTRE.rchi (LCTRO.K (Xc Q) (g ^ 2)) =
      (-1 : ℤ) ^ (Fintype.card Q.B + 1) * (b : ℤ) := square_euler dj Q F w g hg
  have hmod : (a : ZMod 2) = ((b : ℤ) : ZMod 2) := calc
    (a : ZMod 2) = (LCTRE.rchi (LCTRO.K (Xc Q) g) : ZMod 2) := by
      simp only [a, Int.cast_mul, hsign, one_mul, heq]
    _ = (LCTRE.rchi (LCTRO.K (Xc Q) (g ^ 2)) : ZMod 2) :=
      rchi_square_mod_two _ g (HXLTJAux.xc_isCx Q) (HXLTJAux.xc_map Q F w g hg)
    _ = ((b : ℤ) : ZMod 2) := by
      rw [hsquare, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul]
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (b : ℤ) a 2).mp hmod.symm
  refine ⟨m, ?_⟩
  change SG3N.NF Q F w - (b : ℚ) = 2 * (m : ℚ)
  rw [ha]
  exact_mod_cast hm

end HXP4L37FAux

theorem P4L37F.unitProof_P4L37F : P4L37F.UNIT_P4L37F := by
  intro dj Q F w
  exact HXP4L37FAux.parity dj Q F w
