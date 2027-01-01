/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Library.Base016.Basic
public import Library.Base016.Glue
public import Library.Base018.OptApi
public import Library.Base043.Main
public import Library.Base044.MainOpt
public import Mathlib
public import Library.StepsL1l.M102

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace GROUPISOAux

open F1 F16 UCore

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Ext

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Two bicolourings with the same colours are equal. -/
private theorem bicolouring_ext {cs : CoxeterSystem M W} {χ χ' : Bicolouring cs}
    (h : ∀ i, χ.colour i = χ'.colour i) : χ = χ' := by
  cases χ with
  | mk c p =>
    cases χ' with
    | mk c' p' =>
      have hc : c = c' := funext h
      subst hc
      rfl

end Ext

section Iso

variable {B W W' : Type} [Group W] [Group W'] {M : CoxeterMatrix B}

/-- the colouring of the second system with the same colours. -/
def mapCol {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) : Bicolouring cs' where
  colour := χ.colour
  comm := fun i j h => by
    rw [← hι i, ← hι j]
    exact (χ.comm i j h).map ι

/-- the geometric representation. -/
theorem rep_iso (cs : CoxeterSystem M W) (cs' : CoxeterSystem M W') (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) (u : W) :
    ∀ v : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs' (ι u) v =
      F16.CoxeterSystem.geometricRepresentation cs u v := by
  refine cs.simple_induction_left (p := fun u => ∀ v : B →₀ ℝ,
    F16.CoxeterSystem.geometricRepresentation cs' (ι u) v =
      F16.CoxeterSystem.geometricRepresentation cs u v) u ?_ ?_
  · intro v
    rw [map_one ι, F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  · intro u0 i ih v
    rw [map_mul ι (cs.simple i) u0, hι, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_mul_apply, ih, F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricRepresentation_simple_apply]

/-- the same roots. -/
theorem roots_iso (cs : CoxeterSystem M W) (cs' : CoxeterSystem M W') (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) : roots cs' = roots cs := by
  ext a
  constructor
  · rintro ⟨u', i, h⟩
    refine ⟨ι.symm u', i, ?_⟩
    rw [← rep_iso cs cs' ι hι, MulEquiv.apply_symm_apply]
    exact h
  · rintro ⟨u, i, h⟩
    exact ⟨ι u, i, by rw [rep_iso cs cs' ι hι]; exact h⟩

end Iso

section IsoSys

variable {B W W' : Type} [Fintype B] [Group W] [Finite W] [Group W'] [Finite W'] {M : CoxeterMatrix B}

/-- the same almost positive roots. -/
theorem aPos_iso (cs : CoxeterSystem M W) (cs' : CoxeterSystem M W') (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) : aPos cs' = aPos cs := by
  ext a
  rw [F44.Bridge.mem_aPos, F44.Bridge.mem_aPos]
  have h : a ∈ positiveRoots cs' ↔ a ∈ positiveRoots cs := by
    show (a ∈ roots cs' ∧ IsNonneg a) ↔ (a ∈ roots cs ∧ IsNonneg a)
    rw [roots_iso cs cs' ι hι]
  rw [h]

omit [Finite W] [Finite W'] in

/-- the colour products. -/
theorem prod_mapCol {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) (b : Bool) : (mapCol χ ι hι).prod b = ι (χ.prod b) := by
  unfold Bicolouring.prod
  refine Eq.trans ?_ (Finset.map_noncommProd _ _ _ ι).symm
  exact Finset.noncommProd_congr rfl (fun i _ => (hι i).symm) _

omit [Finite W] [Finite W'] in

/-- the same rotation. -/
theorem rphi_iso {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) (a : B →₀ ℝ) : Rphi (mapCol χ ι hι) a = Rphi χ a := by
  unfold Rphi
  rw [prod_mapCol, prod_mapCol, ← map_mul ι, rep_iso cs cs' ι hι]
  rfl

omit [Finite W] [Finite W'] in
/-- the same reflection. -/
theorem sphi_iso {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) (a : B →₀ ℝ) : Sphi (mapCol χ ι hι) a = Sphi χ a := by
  unfold Sphi
  rw [prod_mapCol, rep_iso cs cs' ι hι]
  rfl

omit [Finite W] [Finite W'] in
/-- the same rotation, as maps. -/
theorem rphi_fun_iso {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) : Rphi (mapCol χ ι hι) = Rphi χ :=
  funext (rphi_iso χ ι hι)

omit [Finite W] [Finite W'] in
/-- the same compatibility. -/
theorem compat_iso {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) (a b : B →₀ ℝ) :
    Compat (mapCol χ ι hι) a b ↔ Compat χ a b := by
  unfold Compat
  rw [rphi_fun_iso χ ι hι]

/-- the same points. -/
theorem xv_iso {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) (a : B →₀ ℝ) : xv (mapCol χ ι hι) a = xv χ a := by
  have hx := (F44.Bridge.xv_eq_iff cs χ a (xv χ a)).mp rfl
  rw [F44.Bridge.xv_eq_iff, prod_mapCol, prod_mapCol, ← map_mul ι, rep_iso cs cs' ι hι]
  exact hx

/-- the same orbit points. -/
theorem pt_iso {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) (u : W) (a : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs' (ι u) (xv (mapCol χ ι hι) a) =
      F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) := by
  rw [xv_iso, rep_iso cs cs' ι hι]

/-- the same compatible sets. -/
theorem gammaC_iso {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) : gammaC (mapCol χ ι hι) = gammaC χ := by
  ext f
  rw [F44.Bridge.mem_gammaC_iff, F44.Bridge.mem_gammaC_iff, aPos_iso cs cs' ι hι]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h a ha b hb hab
    exact (compat_iso χ ι hι a b).mp (h a ha b hb hab)
  · intro h a ha b hb hab
    exact (compat_iso χ ι hι a b).mpr (h a ha b hb hab)

/-- the same cluster parking complex. -/
theorem cpf_iso {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) : cpf cs' (mapCol χ ι hι) = cpf cs χ := by
  ext s
  rw [F44.Bridge.mem_cpf_iff, F44.Bridge.mem_cpf_iff, gammaC_iso χ ι hι]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u', hu⟩
    have hp : ∀ a, F16.CoxeterSystem.geometricRepresentation cs (ι.symm u') (xv χ a) =
        F16.CoxeterSystem.geometricRepresentation cs' u' (xv (mapCol χ ι hι) a) := fun a => by
      rw [← pt_iso χ ι hι, MulEquiv.apply_symm_apply]
    refine ⟨ι.symm u', fun v => ?_⟩
    rw [hu v]
    simp only [hp]
  · rintro ⟨u, hu⟩
    refine ⟨ι u, fun v => ?_⟩
    rw [hu v]
    simp only [pt_iso χ ι hι]

/-- `CPF` is a coordinate model of itself. -/
theorem cpfModel_id (cs : CoxeterSystem M W) (χ : Bicolouring cs) : CpfModel cs χ (cpf cs χ) id where
  complex := F44.Bridge.cpf_isComplex cs χ
  bij := Set.bijOn_id _
  face := fun t _ => by rw [Finset.image_id]

/-- `F ∘ w` is `F ∘ ι w` of the second system on the vertices. -/
theorem modelsT_iso {cs : CoxeterSystem M W} {cs' : CoxeterSystem M W'} (χ : Bicolouring cs) (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) (hirr : IsIrreducible M) (F : Refl) (w : W) :
    ModelsT cs χ id F w (Tmap (mapCol χ ι hι) F (ι w)) := by
  intro v hv
  have hwv : act cs w v ∈ verts (cpf cs χ) :=
    Finset.mem_coe.mp ((F18.OptApi.isSimpAut_act cs χ w).1.mapsTo (Finset.mem_coe.mpr hv))
  have hact : act cs' (ι w) v = act cs w v := congrArg (CPFVtx.mk v.root) (rep_iso cs cs' ι hι w v.pt)
  show Fx χ F (act cs w v) = Fx (mapCol χ ι hι) F (act cs' (ι w) v)
  rw [hact]
  generalize act cs w v = z at hwv ⊢
  have hz' : z ∈ verts (cpf cs' (mapCol χ ι hι)) := by
    rw [cpf_iso χ ι hι]
    exact hwv
  cases F with
  | S =>
    show Sx χ z = Sx (mapCol χ ι hι) z
    rw [F44.SLift.slift cs χ z hwv, F44.SLift.slift cs' (mapCol χ ι hι) z hz', sphi_iso]
    rfl
  | SR =>
    show SRx χ z = SRx (mapCol χ ι hι) z
    rw [(F44.RLift.rlift cs χ (F44.OptApi.levelsL1_at cs hirr χ) z hwv).2,
      (F44.RLift.rlift cs' (mapCol χ ι hι) (F44.OptApi.levelsL1_at cs' hirr (mapCol χ ι hι)) z hz').2, rphi_iso,
      sphi_iso]
    rfl

end IsoSys

/-- the member at `w` is the member of the second system at `ι w`. -/
theorem groupIso {B W W' : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] [Group W']
    [Finite W'] (cs : CoxeterSystem M W) (cs' : CoxeterSystem M W') (ι : W ≃* W')
    (hι : ∀ i, ι (cs.simple i) = cs'.simple i) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (w : W) :
    SimpIso (Kfw cs χ F w) (Kfw cs' (mapCol χ ι hι) F (ι w)) := by
  have hm : CpfModel cs χ (cpf cs' (mapCol χ ι hι)) id := by
    rw [cpf_iso χ ι hι]
    exact cpfModel_id cs χ
  exact hm.simpIso hirr F w (Tmap (mapCol χ ι hι) F (ι w)) (modelsT_iso χ ι hι hirr F w)

/-- The canonical isomorphism of two systems with the same matrix carries simple reflections to simple reflections. -/
theorem canonIso_simple {B W W' : Type} [Group W] [Group W'] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M W') (i : B) : (cs.mulEquiv.trans cs'.mulEquiv.symm) (cs.simple i) = cs'.simple i := by
  show cs'.mulEquiv.symm (cs.mulEquiv (cs.mulEquiv.symm (PresentedGroup.of i))) =
    cs'.mulEquiv.symm (PresentedGroup.of i)
  exact congrArg cs'.mulEquiv.symm (cs.mulEquiv.apply_symm_apply _)

theorem groupIso_named : GROUPISO := by
  intro B W W' _ _ M _ _ _ _ cs cs' ι hι hirr χ χ' hχ F w
  have h : χ' = mapCol χ ι hι := bicolouring_ext (fun i => hχ i)
  rw [h]
  exact groupIso cs cs' ι hι hirr χ F w

end GROUPISOAux

theorem unitProof_GROUPISO : UCore.GROUPISO := by
  exact GROUPISOAux.groupIso_named
