/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Printbr

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace KPNCF

/-- Below the bipartite Coxeter element, inclusion of fixed spaces forces the absolute order. -/
def NCFIX : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (x y : W),
    PRINTBR.absOrd cs x (PRINTBR.coxC χ) → PRINTBR.absOrd cs y (PRINTBR.coxC χ) →
      PRINTBR.fixSp cs y ≤ PRINTBR.fixSp cs x → PRINTBR.absOrd cs x y

/-- no hypothesis. -/
def UNIT_KPNCF : Prop := NCFIX

end KPNCF

namespace HXKPNCFAux

open HXPRINTBR PRINTBR Module

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private theorem mem_fix_quotient_iff (cs : CoxeterSystem M W) {a b : W} {v : B →₀ ℝ} :
    v ∈ fixSp cs (a⁻¹ * b) ↔ sg cs a v = sg cs b v := by
  rw [mem_fix, sg_mul]
  constructor
  · intro h
    have h' := congrArg (sg cs a) h
    rw [sg_sg_inv] at h'
    exact h'.symm
  · intro h
    rw [← h, sg_inv_sg]

variable [Fintype B] [Finite W]

/-- The fixed spaces of a prefix and its right complement split the representation space. -/
private theorem prefix_fixed_splitting (cs : CoxeterSystem M W) {w c : W}
    (hc : fixSp cs c = ⊥) (hw : absOrd cs w c) :
    IsCompl (fixSp cs w) (fixSp cs (w⁻¹ * c)) ∧
      finrank ℝ (fixSp cs (w⁻¹ * c)) = reflLen cs w := by
  have hcard (g : W) : reflLen cs g + finrank ℝ (fixSp cs g) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs g
  have hlenC := hcard c
  rw [hc, finrank_bot, add_zero] at hlenC
  have hlenW := hcard w
  have hlenK := hcard (w⁻¹ * c)
  change reflLen cs w + reflLen cs (w⁻¹ * c) = reflLen cs c at hw
  have hdimK : finrank ℝ (fixSp cs (w⁻¹ * c)) = reflLen cs w := by omega
  have hdis : Disjoint (fixSp cs w) (fixSp cs (w⁻¹ * c)) := by
    rw [Submodule.disjoint_def]
    intro v hv hk
    have he := (mem_fix_quotient_iff cs).mp hk
    have hvc : v ∈ fixSp cs c := mem_fix.mpr (he.symm.trans (mem_fix.mp hv))
    rw [hc, Submodule.mem_bot] at hvc
    exact hvc
  refine ⟨⟨hdis, ?_⟩, hdimK⟩
  rw [codisjoint_iff]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_finsupp_self]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (fixSp cs w) (fixSp cs (w⁻¹ * c))
  rw [hdis.eq_bot, finrank_bot, add_zero, hdimK] at hsum
  omega

/-- Taking right complements reverses inclusion of fixed spaces below a fixed-point-free element. -/
private theorem fixed_complement_mono (cs : CoxeterSystem M W) {x y c : W}
    (hc : fixSp cs c = ⊥) (hx : absOrd cs x c) (hy : absOrd cs y c)
    (hfix : fixSp cs y ≤ fixSp cs x) : fixSp cs (x⁻¹ * c) ≤ fixSp cs (y⁻¹ * c) := by
  let D : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := sg cs c - LinearMap.id
  let G := F16.CoxeterMatrix.geometricForm M
  have hD : Function.Injective D :=
    LinearMap.ker_eq_bot.mp (show LinearMap.ker D = ⊥ from hc)
  have hG : G.Nondegenerate := F73.RootApi.geometricForm_nondegenerate cs
  -- The common map `c - 1` sends each right-complement fixed space to an orthogonal complement.
  have himage (w : W) (hw : absOrd cs w c) :
      (fixSp cs (w⁻¹ * c)).map D = G.orthogonal (fixSp cs w) := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro z hz
      change G z (sg cs c v - v) = 0
      rw [LinearMap.BilinForm.sub_right, ← (mem_fix_quotient_iff cs).mp hv]
      have hi : G (sg cs w z) (sg cs w v) = G z v :=
        F16.Glue.geometricForm_geometricRepresentation cs w z v
      rw [mem_fix.mp hz] at hi
      exact sub_eq_zero.mpr hi
    · rw [G.finrank_orthogonal hG, Module.finrank_finsupp_self,
        ← (Submodule.equivMapOfInjective D hD (fixSp cs (w⁻¹ * c))).finrank_eq,
        (prefix_fixed_splitting cs hc hw).2]
      have hcard : reflLen cs w + finrank ℝ (fixSp cs w) = Fintype.card B :=
        F9.carter_reflLength_add_finrank_ker cs w
      omega
  apply (Submodule.map_le_map_iff_of_injective hD _ _).mp
  rw [himage x hx, himage y hy]
  exact G.orthogonal_le hfix

theorem absOrd_of_fixed_le (cs : CoxeterSystem M W) {x y c : W}
    (hc : fixSp cs c = ⊥) (hx : absOrd cs x c) (hy : absOrd cs y c)
    (hfix : fixSp cs y ≤ fixSp cs x) : absOrd cs x y := by
  have hxsplit := prefix_fixed_splitting cs hc hx
  have hk := fixed_complement_mono cs hc hx hy hfix
  have hY : fixSp cs y ≤ fixSp cs (x⁻¹ * y) := by
    intro v hv
    exact (mem_fix_quotient_iff cs).mpr ((mem_fix.mp (hfix hv)).trans (mem_fix.mp hv).symm)
  have hK : fixSp cs (x⁻¹ * c) ≤ fixSp cs (x⁻¹ * y) := by
    intro v hv
    exact (mem_fix_quotient_iff cs).mpr
      (((mem_fix_quotient_iff cs).mp hv).trans ((mem_fix_quotient_iff cs).mp (hk hv)).symm)
  have hsum : fixSp cs (x⁻¹ * y) = fixSp cs y ⊔ fixSp cs (x⁻¹ * c) := by
    apply le_antisymm _ (sup_le hY hK)
    intro v hv
    have hv' : v ∈ fixSp cs x ⊔ fixSp cs (x⁻¹ * c) := by
      rw [hxsplit.1.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv'
    have hab := (mem_fix_quotient_iff cs).mp hv
    have hb' := (mem_fix_quotient_iff cs).mp (hK hb)
    rw [map_add, map_add, hb'] at hab
    have ha' : a ∈ fixSp cs y :=
      mem_fix.mpr ((add_right_cancel hab).symm.trans (mem_fix.mp ha))
    exact Submodule.add_mem_sup ha' hb
  have hdis : Disjoint (fixSp cs y) (fixSp cs (x⁻¹ * c)) := hxsplit.1.disjoint.mono_left hfix
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (fixSp cs y) (fixSp cs (x⁻¹ * c))
  rw [hdis.eq_bot, finrank_bot, add_zero, ← hsum, hxsplit.2] at hr
  have hcard (w : W) : reflLen cs w + finrank ℝ (fixSp cs w) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs w
  have hlen := hcard (x⁻¹ * y)
  have hlenY := hcard y
  change reflLen cs x + reflLen cs (x⁻¹ * y) = reflLen cs y
  omega

end HXKPNCFAux

theorem KPNCF.unitProof_KPNCF : KPNCF.UNIT_KPNCF := by
  intro B W _ _ _ _ _ M cs χ x y hx hy hfix
  exact HXKPNCFAux.absOrd_of_fixed_le cs (HXPRINTBR.fix_c_bot cs χ) hx hy hfix
