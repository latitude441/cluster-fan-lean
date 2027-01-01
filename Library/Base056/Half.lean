/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

namespace Half

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem lemma_half (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ) (heven : Q.chi.order % 2 = 0) :
    LemmaHalf Q θ := by
  exact (Base.lemmaHalf_iff_half Q θ hθ (Base.isOpp_invol Q θ hθ)).mpr
    (F47.half_cpf Q.cs Q.irr Q.chi (Base.levelsL1_47 Q) ((Base.heven_iff Q).mp heven))

/--
Route (AM step 6): `hHALF` at `x = act (u w₀) (dact δ v)` (a vertex), then `σ(w₀) = -P_θ` (`Base.sig_w0_eq`),
`θ² = 1` (`Base.isOpp_invol`), `dact_mul`, `act_mul`. -/
theorem twist_absorb_of_half (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ)
    (heven : Q.chi.order % 2 = 0) (hHALF : LemmaHalf Q θ) :
    TwistAbsorb Q θ := by
  intro F u δ hδ v hv
  have hinv := Base.isOpp_invol Q θ hθ
  show Fx Q.chi F (act Q.cs u (dact (θ * δ) v)) = Fx Q.chi F (Dx Q (act Q.cs (u * longest Q.cs Set.univ) (dact δ v)))
  have hy := Base.dact_mem_verts Q hδ hv
  have hx := Base.act_mem_verts Q (u * longest Q.cs Set.univ) hy
  rw [hHALF _ hx, Base.dact_mul]
  congr 1
  generalize dact δ v = y
  obtain ⟨r, p⟩ := y
  show (⟨Finsupp.mapDomain θ r, F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain θ p)⟩ : CPFVtx Q.B) =
    ⟨Finsupp.mapDomain θ r, F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ)
      (Finsupp.mapDomain θ (F16.CoxeterSystem.geometricRepresentation Q.cs (u * longest Q.cs Set.univ) p))⟩
  congr 1
  rw [Base.sig_w0_eq Q θ hθ, ← Finsupp.mapDomain_comp]
  have hc : (⇑θ ∘ ⇑θ) = id := funext hinv
  rw [hc, Finsupp.mapDomain_id, F16.Glue.geometricRepresentation_mul_apply, Base.sig_w0_eq Q θ hθ, map_neg, neg_neg]

end Half

end F56
