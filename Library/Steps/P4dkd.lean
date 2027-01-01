/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4dimb
public import Library.Steps.P4p34r
public import Library.Steps.P4sg5w

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4DKD

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Proposition 3.4, the last sentences of (c) and (d): the data determine `dim K(S, w)` and `dim K(SR, w)`. -/
def UNIT_P4DKD : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Q : CoxFactor) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] LCDNE.Vec n), SG5BR.IsDModel Q n T →
    ∀ (w w' : Q.G) (v v' : LCDNE.SPerm n), LCDNE.InD v → LCDNE.InD v' →
      (∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v (T x)) →
      (∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w' x) = LCDNE.act v' (T x)) →
      P4P34R.SameType v v' →
      (((P4P34.matV v).charpoly = (P4P34.matV v').charpoly) → ∀ F : F16.Refl,
          dim (Kfw Q.cs Q.chi F w) = dim (Kfw Q.cs Q.chi F w')) ∧
      (P4P34R.kappa v = P4P34R.kappa v' → ∀ F : F16.Refl,
          dim (Kfw Q.cs Q.chi F w) = dim (Kfw Q.cs Q.chi F w'))

end P4DKD

namespace HXP4DKDAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private theorem geom_charpoly {n : ℕ} (Q : CoxFactor)
    (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] LCDNE.Vec n) (w : Q.G) (v : LCDNE.SPerm n)
    (hT : ∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v (T x)) :
    (HXRF.grp Q w).charpoly = (P4P34.matV v).charpoly.map (Int.castRingHom ℝ) := by
  classical
  let b := (Pi.basisFun ℝ (Fin n)).map T.symm
  have hrepr (x : Q.B →₀ ℝ) (i : Fin n) : b.repr x i = T x i := by
    change (Pi.basisFun ℝ (Fin n)).repr (T x) i = _
    simp [Pi.basisFun_repr]
  rw [← LinearMap.charpoly_toMatrix _ b, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, hrepr]
  have hb : T (b j) = Pi.single j (1 : ℝ) := by
    change T (T.symm ((Pi.basisFun ℝ (Fin n)) j)) = _
    rw [T.apply_symm_apply, Pi.basisFun_apply]
  change T (CoxeterSystem.geometricRepresentation Q.cs w (b j)) i = _
  rw [hT, hb]
  by_cases h : v.σ j = i
  · have hj : v.σ.symm i = j := (v.σ.eq_symm_apply.mpr h).symm
    simp [LCDNE.act, P4P34.matV, Matrix.map_apply, h, hj]
  · have hj : v.σ.symm i ≠ j := fun e => h (v.σ.eq_symm_apply.mp e.symm)
    simp [LCDNE.act, P4P34.matV, Matrix.map_apply, h, hj]

theorem half_nonreal_eq {n : ℕ} (Q : CoxFactor)
    (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] LCDNE.Vec n) (w : Q.G) (v : LCDNE.SPerm n)
    (hT : ∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v (T x)) :
    RHOP.nonreal Q w / 2 = P4P34R.pD v := by
  classical
  have hpow : (HXRF.grp Q w) ^ orderOf w = 1 := by
    rw [HXRF.grp, ← map_pow, pow_orderOf_eq_one, map_one]
  have hsem : Module.End.IsSemisimple (HXRF.grp Q w) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ orderOf w - 1)
    · have hs := Polynomial.separable_X_pow_sub_C (1 : ℝ)
        (Nat.cast_ne_zero.mpr (orderOf_pos w).ne') one_ne_zero
      simpa only [Polynomial.C_1] using hs.squarefree
    · simp [hpow]
  have hfin := Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hsem
  have hmult (s : ℤ) : Module.finrank ℝ (Module.End.eigenspace (HXRF.grp Q w) (s : ℝ)) =
      (P4P34.matV v).charpoly.rootMultiplicity s := by
    rw [← hfin.maxGenEigenspace_eq_eigenspace (s : ℝ),
      LinearMap.finrank_maxGenEigenspace_eq, geom_charpoly Q T w v hT]
    exact (Polynomial.eq_rootMultiplicity_map (f := Int.castRingHom ℝ) Int.cast_injective s).symm
  have hfixP : Module.End.eigenspace (HXRF.grp Q w) 1 =
      LinearMap.ker (HXRF.grp Q w - LinearMap.id) := by
    ext x
    simp [sub_eq_zero]
  have hfixN : Module.End.eigenspace (HXRF.grp Q w) (-1) =
      LinearMap.ker (HXRF.grp Q w + LinearMap.id) := by
    ext x
    simp [add_eq_zero_iff_eq_neg]
  have hcastP : ((1 : ℤ) : ℝ) = 1 := by norm_num
  have hcastN : ((-1 : ℤ) : ℝ) = -1 := by norm_num
  have hpos := hmult 1
  have hneg := hmult (-1)
  rw [hcastP] at hpos
  rw [hcastN] at hneg
  have hcard := T.finrank_eq
  change Module.finrank ℝ (Q.B →₀ ℝ) = Module.finrank ℝ (Fin n → ℝ) at hcard
  rw [Module.finrank_finsupp_self, Module.finrank_fin_fun] at hcard
  have hspec := (RHOP.unitProof_RHOP.2.1 Q w).2.2
  rw [hcard, RHOP.fixP, RHOP.fixN, ← hfixP, ← hfixN, hpos, hneg] at hspec
  have hnonreal : RHOP.nonreal Q w = n - (P4P34.matV v).charpoly.rootMultiplicity 1 -
      (P4P34.matV v).charpoly.rootMultiplicity (-1) := by omega
  exact congrArg (fun k : ℕ => k / 2) hnonreal

theorem dim_eq (Q : CoxFactor) (F : F16.Refl) (w w' : Q.G)
    (hp : RHOP.nonreal Q w / 2 = RHOP.nonreal Q w' / 2)
    (hb : RHOP.bw Q w = RHOP.bw Q w') :
    dim (Kfw Q.cs Q.chi F w) = dim (Kfw Q.cs Q.chi F w') := by
  rw [(P4DIMB.unitProof_P4DIMB Q F w).1, (P4DIMB.unitProof_P4DIMB Q F w').1, hp, hb]

end HXP4DKDAux

theorem P4DKD.unitProof_P4DKD : P4DKD.UNIT_P4DKD := by
  intro n hn Q T hModel w w' v v' hv hv' hT hT' hType
  have hb : RHOP.bw Q w = P4P34R.bD v := SG5BR.unitProof_SG5BR n hn Q T hModel w v hT
  have hb' : RHOP.bw Q w' = P4P34R.bD v' := SG5BR.unitProof_SG5BR n hn Q T hModel w' v' hT'
  have hp := P4P34R.unitProof_P4P34R.2.1 n v v' hn hv hv' hType
  have hhalf := (HXP4DKDAux.half_nonreal_eq Q T w v hT).trans
    (hp.trans (HXP4DKDAux.half_nonreal_eq Q T w' v' hT').symm)
  constructor
  · intro hc F
    have hbD := P4P34R.unitProof_P4P34R.1 n v v' hn hv hv' hc hType
    exact HXP4DKDAux.dim_eq Q F w w' hhalf (hb.trans (hbD.trans hb'.symm))
  · intro hk F
    have hbD := P4P34R.unitProof_P4P34R.2.2.1 n v v' hn hv hv' hType hk
    exact HXP4DKDAux.dim_eq Q F w w' hhalf (hb.trans (hbD.trans hb'.symm))
