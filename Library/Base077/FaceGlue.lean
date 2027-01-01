/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base077.Frame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Glue

/--  Glue:
`aNodes`, `frameT`, `.g`, `.H` agree by unfolding. -/
theorem frames_t40 (Q : CoxFactor) (w : Q.G) :
    (∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H) ∧
    (∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x) ∧
    (∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) x = x) ∧
    (∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1)) =
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1))) := by
  exact ⟨fun s hs fr => (HXT40.frame_keep Q w s hs (Fr.to40 Q w s fr) (fun i hi => HXT35.frameT_fix_A Q w s i hi)
      (fun a ha haw => HXT35.frameT_point Q w s (Fr.to35 Q w s fr) a ha haw)).1,
    fun s hs fr => HXT40.frame_tg_fix Q w s hs (Fr.to40 Q w s fr) (fun i hi => HXT35.frameT_fix_A Q w s i hi)
      (fun a ha haw => HXT35.frameT_point Q w s (Fr.to35 Q w s fr) a ha haw),
    fun s hs fr => HXT40.frame_fixSq Q w s hs (Fr.to40 Q w s fr) (fun i hi => HXT35.frameT_fix_A Q w s i hi)
      (fun a ha haw => HXT35.frameT_point Q w s (Fr.to35 Q w s fr) a ha haw),
    fun s fr => HXT40.eFix_frame_g Q w s (Fr.to40 Q w s fr)⟩

theorem frames_t35 :
    (∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
      (hs : s ∈ Kfw Q.cs Q.chi Refl.S w), Nonempty (FaceFrame Q w s)) ∧
    (∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
      (hs : s ∈ Kfw Q.cs Q.chi Refl.S w)
      (hkind : ∀ s ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi Refl.S w),
        (s.card = 1 ∨ s.card = 2) ∧
          ∃! k : F39.Kind, F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) s k)
      (fr : FaceFrame Q w s),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) + 1) ⊓
          (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H : Submodule ℝ (Q.B →₀ ℝ)) + s.card =
        nCol Q.chi false) := by
  exact ⟨fun Q w s hs => (HXT35.exists_faceFrame Q w s hs).elim fun fr => ⟨Fr.of35 Q w s fr⟩,
    fun Q w s hs hkind fr => HXT35.actual_face_index Q w s hs hkind (Fr.to35 Q w s fr)⟩

end Glue

end F77
