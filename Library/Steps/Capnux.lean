/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4thiv
public import Library.StepsTwo.P2wfr

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAPNUX

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The span of the vertex vectors of a face. -/
noncomputable def spanOf (Q : CoxFactor) (S : Finset (CPFVtx Q.B)) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ ((S.image (fun v => v.pt) : Finset (Q.B →₀ ℝ)) : Set (Q.B →₀ ℝ))

open Classical in
/-- `phi_X`: the number of non-empty faces of the parking complex of span exactly `X`. -/
noncomputable def phiX (Q : CoxFactor) (X : Submodule ℝ (Q.B →₀ ℝ)) : ℕ :=
  ((cpf Q.cs Q.chi).filter (fun S => S.Nonempty ∧ spanOf Q S = X)).card

open Classical in
/-- The number of faces of the cluster complex whose span lies in the orbit `[X]`: the number of distinct label sets of the non-empty faces of the parking complex whose span is in `[X]`. -/
noncomputable def clusterFaces (Q : CoxFactor) (X : Submodule ℝ (Q.B →₀ ℝ)) : ℕ :=
  (((cpf Q.cs Q.chi).filter (fun S => S.Nonempty ∧ P2L2.SameType Q.cs X (spanOf Q S))).image
    (fun S => S.image (fun v => v.root))).card

/-- Part (a): `phi_X / nu(X) = #faces of the cluster complex with span in [X]`, as `phi_X |W_X| = |N(X)| #faces`. -/
def UNIT_CAPNUX : Prop :=
  ∀ (Q : CoxFactor) (X : Submodule ℝ (Q.B →₀ ℝ)), P2T1.IsFlat Q.cs X →
    (phiX Q X : ℤ) * P2T1.cardWX Q.cs X = P2T1.cardN Q.cs X * (clusterFaces Q X : ℤ)

end CAPNUX

namespace HXCAPNUXAux

open Classical Finset F16 F18
open scoped BigOperators

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "V" => (Q.B →₀ ℝ)
local notation "Face" => Finset (CPFVtx Q.B)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "labelSet" => Finset.image (CPFVtx.root : CPFVtx Q.B → V)

private theorem labels_translate (S : Face) (u : Q.G) :
    labelSet (S.image (act Q.cs u)) = labelSet S := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun _ _ => rfl)

private theorem span_translate (S : Face) (u : Q.G) :
    CAPNUX.spanOf Q (S.image (act Q.cs u)) = (CAPNUX.spanOf Q S).map (ρ u) := by
  unfold CAPNUX.spanOf
  rw [Submodule.map_span, Finset.image_image]
  simp only [Finset.coe_image, Set.image_image]
  rfl

private theorem translate_mul (S : Face) (u v : Q.G) :
    (S.image (act Q.cs v)).image (act Q.cs u) = S.image (act Q.cs (u * v)) := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun x _ => (F52.Shared.act_mul Q.cs u v x).symm)

/-- Two faces with the same label set differ by a single group element. -/
private theorem exists_translate {S T : Face} (hS : S ∈ cpf Q.cs Q.chi)
    (hT : T ∈ cpf Q.cs Q.chi) (hlabels : labelSet S = labelSet T) :
    ∃ u : Q.G, S.image (act Q.cs u) = T := by
  unfold cpf at hS hT
  obtain ⟨⟨f, u⟩, _, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨⟨g, v⟩, _, rfl⟩ := Finset.mem_image.mp hT
  have hfg : f = g := by
    simpa only [Finset.image_image, Function.comp_def, Finset.image_id'] using hlabels
  subst g
  refine ⟨v * u⁻¹, ?_⟩
  rw [Finset.image_image]
  apply Finset.image_congr
  intro a _
  change (⟨a, ρ (v * u⁻¹) (ρ u (xv Q.chi a))⟩ : CPFVtx Q.B) = ⟨a, ρ v (xv Q.chi a)⟩
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]

/-- Fixing the face is equivalent to fixing its span pointwise. -/
private theorem translate_fixes_iff {S : Face} (hS : S ∈ cpf Q.cs Q.chi) (u : Q.G) :
    S.image (act Q.cs u) = S ↔ ∀ x ∈ CAPNUX.spanOf Q S, ρ u x = x := by
  change u ∈ F18.stabF Q.cs S ↔ _
  rw [F18.mem_stabF_iff Q.cs Q.chi S hS]
  constructor
  · intro h x hx
    have hpts : Set.EqOn (ρ u) (LinearMap.id : V →ₗ[ℝ] V) (S.image CPFVtx.pt : Set V) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact congrArg CPFVtx.pt (h v hv)
    exact LinearMap.eqOn_span hpts hx
  · intro h v hv
    have hpt : v.pt ∈ CAPNUX.spanOf Q S :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem CPFVtx.pt hv))
    cases v with
    | mk root pt => exact congrArg (CPFVtx.mk root) (h pt hpt)

/-- Every label set of the orbit type occurs on a face with span exactly `X`. -/
private theorem label_image_of_type (X : Submodule ℝ V) :
    ((cpf Q.cs Q.chi).filter (fun S => S.Nonempty ∧ CAPNUX.spanOf Q S = X)).image labelSet =
    ((cpf Q.cs Q.chi).filter (fun S =>
      S.Nonempty ∧ P2L2.SameType Q.cs X (CAPNUX.spanOf Q S))).image labelSet := by
  ext f
  constructor
  · intro hf
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hface, hne, hspan⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hface, hne, 1, ?_⟩, rfl⟩
    rw [hspan, map_one, Module.End.one_eq_id, Submodule.map_id]
  · intro hf
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hface, hne, u, hspan⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_image.mpr ⟨S.image (act Q.cs u⁻¹), ?_, labels_translate Q S u⁻¹⟩
    refine Finset.mem_filter.mpr ⟨F16.act_mem_cpf Q.cs Q.chi S hface u⁻¹,
      Finset.image_nonempty.mpr hne, ?_⟩
    rw [span_translate, hspan, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_eq_id, Submodule.map_id]

theorem count_faces (X : Submodule ℝ V) :
    (CAPNUX.phiX Q X : ℤ) * P2T1.cardWX Q.cs X =
      P2T1.cardN Q.cs X * (CAPNUX.clusterFaces Q X : ℤ) := by
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let faces := (cpf Q.cs Q.chi).filter (fun S => S.Nonempty ∧ CAPNUX.spanOf Q S = X)
  let normalizer := (Finset.univ : Finset Q.G).filter (fun u => X.map (ρ u) = X)
  let fixes := (Finset.univ : Finset Q.G).filter (fun u => ∀ x ∈ X, ρ u x = x)
  -- Act on one lift of each label set by the setwise stabilizer of `X`.
  have hperLabel (f : Finset V) (hf : f ∈ faces.image labelSet) :
      normalizer.card = (faces.filter (fun T => labelSet T = f)).card * fixes.card := by
    obtain ⟨S, hS, hlabel⟩ := Finset.mem_image.mp hf
    obtain ⟨hface, hne, hspan⟩ := Finset.mem_filter.mp hS
    have hnormalizer (u : Q.G) : u ∈ normalizer ↔ CAPNUX.spanOf Q (S.image (act Q.cs u)) = X := by
      rw [span_translate, hspan]
      simp [normalizer]
    have hmaps : (normalizer : Set Q.G).MapsTo (fun u => S.image (act Q.cs u))
        (faces.filter (fun T => labelSet T = f) : Set Face) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨F16.act_mem_cpf Q.cs Q.chi S hface u,
        Finset.image_nonempty.mpr hne, (hnormalizer u).mp hu⟩, (labels_translate Q S u).trans hlabel⟩
    have hfiber (T : Face) (hT : T ∈ faces.filter (fun T => labelSet T = f)) :
        (normalizer.filter (fun u => S.image (act Q.cs u) = T)).card = fixes.card := by
      obtain ⟨hT, hTlabel⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTface, _, hTspan⟩ := Finset.mem_filter.mp hT
      obtain ⟨u, hu⟩ := exists_translate Q hface hTface (hlabel.trans hTlabel.symm)
      -- Right translation by `u⁻¹` identifies the fiber over `T` with the pointwise stabilizer.
      refine Finset.card_equiv (Equiv.mulRight u⁻¹) ?_
      intro v
      have htranslate : T.image (act Q.cs (v * u⁻¹)) = S.image (act Q.cs v) := by
        rw [← hu, translate_mul, mul_assoc, inv_mul_cancel, mul_one]
      have hfix : v * u⁻¹ ∈ fixes ↔ T.image (act Q.cs (v * u⁻¹)) = T := by
        simp only [fixes, Finset.mem_filter, Finset.mem_univ, true_and,
          translate_fixes_iff Q hTface, hTspan]
      change v ∈ normalizer.filter (fun w => S.image (act Q.cs w) = T) ↔ v * u⁻¹ ∈ fixes
      rw [hfix, htranslate, Finset.mem_filter]
      refine ⟨And.right, fun h => ⟨(hnormalizer v).mpr ?_, h⟩⟩
      rw [h, hTspan]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_const_nat hfiber
  have hcount : faces.card * fixes.card = normalizer.card * (faces.image labelSet).card := by
    rw [Finset.card_eq_sum_card_image labelSet faces, Finset.sum_mul]
    exact (Finset.sum_const_nat fun f hf => (hperLabel f hf).symm).trans (Nat.mul_comm _ _)
  have hN : (normalizer.card : ℤ) = P2T1.cardN Q.cs X := by
    have he : (normalizer : Set Q.G) = {u : Q.G | X.map (ρ u) = X} := by
      ext u
      simp [normalizer]
    rw [P2T1.cardN, ← he, Set.ncard_coe_finset]
  have hWX : (fixes.card : ℤ) = P2T1.cardWX Q.cs X := by
    have he : (fixes : Set Q.G) = {u : Q.G | ∀ x ∈ X, ρ u x = x} := by
      ext u
      simp [fixes]
    rw [P2T1.cardWX, ← he, Set.ncard_coe_finset]
  change (faces.card : ℤ) * P2T1.cardWX Q.cs X = _
  unfold CAPNUX.clusterFaces
  rw [← hWX, ← hN, ← label_image_of_type Q X]
  exact_mod_cast hcount

end HXCAPNUXAux

theorem CAPNUX.unitProof_CAPNUX : CAPNUX.UNIT_CAPNUX := by
  intro Q X _
  exact HXCAPNUXAux.count_faces Q X
