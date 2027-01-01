/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L41A

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `U(w)`: the orthogonal complement, for the form `( , )` of the geometric representation, of `Fix(w) + Fix(-w)`. -/
noncomputable def Uw (Q : CoxFactor) (w : Q.G) : Submodule ℝ (Q.B →₀ ℝ) :=
  (F16.CoxeterMatrix.geometricForm Q.M).orthogonal
    (LinearMap.ker (grp Q w - LinearMap.id) ⊔ LinearMap.ker (grp Q w + LinearMap.id))

/-- **Lemma 4.1 (a).** For every finite irreducible Coxeter system with a colouring (`Q`) and every `w`:
(1) `w` maps `U(w)` to itself; (2) `w` has no real eigenvalue on `U(w)`; (3) `dim U(w) = 2 p(w)` (`p(w)` half the
number of non-real eigenvalues, `nonreal`); (4) `dim U(w) = l_T(w^2)`; (5) a root lies in `U(w)` exactly when it is in the
library's set `RP` of roots orthogonal to `Fix(w) ∪ Fix(-w)` (so `Z(w)` is that set); (6) if `w^2 = 1`, `Z(w)` is empty. -/
def UNIT_P4L41A : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    (∀ x ∈ Uw Q w, grp Q w x ∈ Uw Q w) ∧
    (∀ (μ : ℝ) (x : Q.B →₀ ℝ), x ∈ Uw Q w → grp Q w x = μ • x → x = 0) ∧
    (Module.finrank ℝ (Uw Q w) : ℤ) = 2 * ((nonreal Q w / 2 : ℕ) : ℤ) ∧
    (Module.finrank ℝ (Uw Q w) : ℤ) = (PRINTBR.reflLen Q.cs (w * w) : ℤ) ∧
    (∀ g, g ∈ RP Q {x | grp Q w x = x ∨ grp Q w x = -x} ↔ g ∈ roots Q.cs ∧ g ∈ Uw Q w) ∧
    (w * w = 1 → RP Q {x | grp Q w x = x ∨ grp Q w x = -x} = ∅)

end P4L41A

namespace P4L41AAux

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP P4L41A

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem g_inv_g (Q : CoxFactor) (t : Q.G) (x : Q.B →₀ ℝ) : grp Q t⁻¹ (grp Q t x) = x :=
  F16.Glue.geometricRepresentation_inv_apply_apply Q.cs t x

theorem g_g_inv (Q : CoxFactor) (t : Q.G) (x : Q.B →₀ ℝ) : grp Q t (grp Q t⁻¹ x) = x :=
  F16.Glue.geometricRepresentation_apply_inv_apply Q.cs t x

theorem bfg (Q : CoxFactor) (g : Q.G) (x y : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (grp Q g x) (grp Q g y) = F16.CoxeterMatrix.geometricForm Q.M x y :=
  F16.Glue.geometricForm_geometricRepresentation Q.cs g x y

theorem fcomm (Q : CoxFactor) (x y : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M x y = F16.CoxeterMatrix.geometricForm Q.M y x :=
  F16.Glue.geometricForm_comm x y

theorem fpos (Q : CoxFactor) (x : Q.B →₀ ℝ) (hx : x ≠ 0) : 0 < F16.CoxeterMatrix.geometricForm Q.M x x :=
  F16.Glue.geometricForm_pos Q.cs x hx

theorem memA (Q : CoxFactor) (w : Q.G) (x : Q.B →₀ ℝ) :
    x ∈ LinearMap.ker (grp Q w - LinearMap.id) ↔ grp Q w x = x := by
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem memB (Q : CoxFactor) (w : Q.G) (x : Q.B →₀ ℝ) :
    x ∈ LinearMap.ker (grp Q w + LinearMap.id) ↔ grp Q w x = -x := by
  simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]

theorem memU (Q : CoxFactor) (w : Q.G) (x : Q.B →₀ ℝ) :
    x ∈ Uw Q w ↔ ∀ n ∈ LinearMap.ker (grp Q w - LinearMap.id) ⊔ LinearMap.ker (grp Q w + LinearMap.id),
      F16.CoxeterMatrix.geometricForm Q.M n x = 0 := by
  unfold Uw
  exact LinearMap.BilinForm.mem_orthogonal_iff

theorem inv_mem (Q : CoxFactor) (w : Q.G) (n : Q.B →₀ ℝ)
    (hn : n ∈ LinearMap.ker (grp Q w - LinearMap.id) ⊔ LinearMap.ker (grp Q w + LinearMap.id)) :
    grp Q w⁻¹ n ∈ LinearMap.ker (grp Q w - LinearMap.id) ⊔ LinearMap.ker (grp Q w + LinearMap.id) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
  have ha' := (memA Q w a).1 ha
  have hb' := (memB Q w b).1 hb
  have h1 : grp Q w⁻¹ a = a := by
    have e := g_inv_g Q w a
    rwa [ha'] at e
  have h2 : grp Q w⁻¹ b = -b := by
    have e := g_inv_g Q w b
    rw [hb', map_neg] at e
    exact neg_eq_iff_eq_neg.mp e
  rw [map_add, h1, h2]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right (Submodule.neg_mem _ hb))

theorem part1 (Q : CoxFactor) (w : Q.G) : ∀ x ∈ Uw Q w, grp Q w x ∈ Uw Q w := by
  intro x hx
  rw [memU] at hx ⊢
  intro n hn
  have e := bfg Q w (grp Q w⁻¹ n) x
  rw [g_g_inv] at e
  rw [e]
  exact hx _ (inv_mem Q w n hn)

theorem part2 (Q : CoxFactor) (w : Q.G) :
    ∀ (μ : ℝ) (x : Q.B →₀ ℝ), x ∈ Uw Q w → grp Q w x = μ • x → x = 0 := by
  intro μ x hx hμ
  by_contra hne
  have hp := fpos Q x hne
  have e := bfg Q w x x
  rw [hμ] at e
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
  have h3 : (μ * μ - 1) * F16.CoxeterMatrix.geometricForm Q.M x x = 0 := by linear_combination e
  rcases mul_eq_zero.1 h3 with h | h
  · have hS : x ∈ LinearMap.ker (grp Q w - LinearMap.id) ⊔ LinearMap.ker (grp Q w + LinearMap.id) := by
      rcases mul_self_eq_one_iff.1 (sub_eq_zero.1 h) with h1 | h1
      · rw [h1, one_smul] at hμ
        exact Submodule.mem_sup_left ((memA Q w x).2 hμ)
      · rw [h1, neg_one_smul] at hμ
        exact Submodule.mem_sup_right ((memB Q w x).2 hμ)
    have h0 := (memU Q w x).1 hx x hS
    exact hp.ne' h0
  · exact hp.ne' h

theorem nondeg (Q : CoxFactor) : (F16.CoxeterMatrix.geometricForm Q.M).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · by_contra hne
    exact (fpos Q x hne).ne' (hx x)
  · by_contra hne
    exact (fpos Q y hne).ne' (hy y)

theorem finrankU (Q : CoxFactor) (w : Q.G) :
    (Module.finrank ℝ (Uw Q w) : ℤ) = (Fintype.card Q.B : ℤ) - fixP Q w - fixN Q w := by
  have hinf := (COR152.unitProof_C152.1 Q w).1
  have key := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (grp Q w - LinearMap.id))
    (LinearMap.ker (grp Q w + LinearMap.id))
  rw [hinf, finrank_bot, add_zero] at key
  have ho := LinearMap.BilinForm.finrank_orthogonal (nondeg Q)
    (LinearMap.ker (grp Q w - LinearMap.id) ⊔ LinearMap.ker (grp Q w + LinearMap.id))
  have hle := Submodule.finrank_le
    (LinearMap.ker (grp Q w - LinearMap.id) ⊔ LinearMap.ker (grp Q w + LinearMap.id))
  rw [Module.finrank_finsupp_self] at ho hle
  unfold Uw fixP fixN
  rw [ho, Nat.cast_sub hle, key]
  push_cast
  ring

theorem part5 (Q : CoxFactor) (w : Q.G) (g : Q.B →₀ ℝ) :
    g ∈ RP Q {x | grp Q w x = x ∨ grp Q w x = -x} ↔ g ∈ roots Q.cs ∧ g ∈ Uw Q w := by
  constructor
  · rintro ⟨hg, hx⟩
    refine ⟨hg, (memU Q w g).2 ?_⟩
    intro n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
    have h1 : bf Q g a = 0 := hx a (Or.inl ((memA Q w a).1 ha))
    have h2 : bf Q g b = 0 := hx b (Or.inr ((memB Q w b).1 hb))
    unfold bf at h1 h2
    rw [map_add, LinearMap.add_apply, fcomm Q a g, fcomm Q b g, h1, h2, add_zero]
  · rintro ⟨hg, hU⟩
    refine ⟨hg, fun x hx => ?_⟩
    have hxS : x ∈ LinearMap.ker (grp Q w - LinearMap.id) ⊔ LinearMap.ker (grp Q w + LinearMap.id) := by
      rcases hx with h | h
      · exact Submodule.mem_sup_left ((memA Q w x).2 h)
      · exact Submodule.mem_sup_right ((memB Q w x).2 h)
    unfold bf
    rw [fcomm]
    exact (memU Q w g).1 hU x hxS

theorem part6 (Q : CoxFactor) (w : Q.G) (h : w * w = 1) :
    RP Q {x | grp Q w x = x ∨ grp Q w x = -x} = ∅ := by
  have hsup := (COR152.unitProof_C152.1 Q w).2
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hg
  obtain ⟨hr, hU⟩ := (part5 Q w g).1 hg
  have hk : g ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, h, F16.Glue.geometricRepresentation_one_apply]
    simp
  have h0 := (memU Q w g).1 hU g (by rw [hsup]; exact hk)
  exact (fpos Q g (F16.Glue.root_ne_zero Q.cs hr)).ne' h0

end P4L41AAux

theorem P4L41A.unitProof_P4L41A : P4L41A.UNIT_P4L41A := by
  intro Q w
  have hB := COR152.unitProof_C152.2.1 Q w
  have hU := P4L41AAux.finrankU Q w
  refine ⟨P4L41AAux.part1 Q w, P4L41AAux.part2 Q w, ?_, ?_, P4L41AAux.part5 Q w, P4L41AAux.part6 Q w⟩
  · rw [hU]; linarith [hB.1, hB.2.2.2]
  · rw [hU]; linarith [hB.1]
