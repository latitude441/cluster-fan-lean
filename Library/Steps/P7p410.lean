/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7moeb
public import Library.Steps.P7pflat
public import Library.Steps.Ltj
public import Library.Steps.Capnux
public import Library.Steps.Printbr
public import Library.StepsTwo.P2t1
public import Library.Steps.P2l5x

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7P410

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in

noncomputable def XY (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)) : Finset (Finset (LTJ.Vt Q)) :=
  (Finset.univ : Finset (Finset (LTJ.Vt Q))).filter (fun s => s.map (Function.Embedding.subtype _) ∈ P7PFLAT.cpfFlat Q Y)

def IndY (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)) (g : Equiv.Perm (LTJ.Vt Q))
    (φ : (k : ℕ) → (LCTRO.H (LTJ.Vt Q) (XY Q Y) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (XY Q Y) k)) : Prop :=
  ∀ (k : ℕ) (z z' : LCTRO.Z (LTJ.Vt Q) (XY Q Y) k),
    (z' : LCTRO.Fc (LTJ.Vt Q) (XY Q Y) k → ℚ) = LCTRO.gC (XY Q Y) g k z →
      φ k (LCTRO.hcls (LTJ.Vt Q) (XY Q Y) k z) = LCTRO.hcls (LTJ.Vt Q) (XY Q Y) k z'

/-- The span of the vertex vectors of a face of `CPF` given on `LTJ.Vt Q`. -/
noncomputable def spanF (Q : CoxFactor) (s : Finset (LTJ.Vt Q)) : Submodule ℝ (Q.B →₀ ℝ) :=
  CAPNUX.spanOf Q (s.map (Function.Embedding.subtype _))

open Classical in
/-- `a_X(d, w)` for the vertex map `g = d w`: the sum, over the faces of span exactly `X` mapped onto themselves by `g`, of the sign of the permutation `g` induces on their vertices. -/
noncomputable def aX (Q : CoxFactor) (X : Submodule ℝ (Q.B →₀ ℝ)) (g : Equiv.Perm (LTJ.Vt Q)) : ℚ :=
  ∑ s ∈ (LTJ.Xc Q).filter (fun s => spanF Q s = X),
    if h : ∀ x, g x ∈ s ↔ x ∈ s then (((Equiv.Perm.sign (g.subtypePerm (p := fun x => x ∈ s) h) : ℤˣ) : ℤ) : ℚ) else 0

/-- The poset of `w`-stable flats, ordered by inclusion. -/
abbrev StableFlat (Q : CoxFactor) (w : Q.G) : Type :=
  {Y : Submodule ℝ (Q.B →₀ ℝ) // P2T1.IsFlat Q.cs Y ∧ Y.map (CoxeterSystem.geometricRepresentation Q.cs w) = Y}

noncomputable instance (Q : CoxFactor) (w : Q.G) : Fintype (StableFlat Q w) :=
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  letI : DecidableEq Q.G := Classical.decEq Q.G
  letI : Fintype (P2L5X.Flat Q.cs) := P2L5X.flatFintype Q.cs
  haveI : Finite (StableFlat Q w) :=
    Finite.of_injective (fun Y : StableFlat Q w => (⟨Y.1, Y.2.1⟩ : P2L5X.Flat Q.cs))
      (fun a b h => Subtype.ext (congrArg (fun z : P2L5X.Flat Q.cs => z.1) h))
  Fintype.ofFinite _

noncomputable instance (Q : CoxFactor) (w : Q.G) : LocallyFiniteOrder (StableFlat Q w) :=
  LocallyFiniteOrder.ofFiniteIcc (fun a b => Set.toFinite _)

open Classical in
/-- Proposition 4.10 at `m = 1` for the full complex. -/
def PROP410 : Prop :=
  ∀ (Q : CoxFactor) (d : Equiv.Perm (LTJ.Vt Q)),
    (∀ s : Finset (LTJ.Vt Q), s ∈ LTJ.Xc Q ↔ s.map d.toEmbedding ∈ LTJ.Xc Q) →
    (∀ (u : Q.G) (v v' : LTJ.Vt Q), (v' : CPFVtx Q.B) = act Q.cs u (v : CPFVtx Q.B) →
        (d v' : CPFVtx Q.B) = act Q.cs u (d v : CPFVtx Q.B)) →
    (∀ s ∈ LTJ.Xc Q, spanF Q (s.map d.toEmbedding) = spanF Q s) →
    (∀ w : Q.G,
      (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v v' : LTJ.Vt Q, (v' : CPFVtx Q.B) = act Q.cs w (v : CPFVtx Q.B) → g v = d v') ∧
      ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v v' : LTJ.Vt Q, (v' : CPFVtx Q.B) = act Q.cs w (v : CPFVtx Q.B) → g v = d v') →
        (∀ Y : StableFlat Q w, ∃ φ, IndY Q Y.1 g φ) ∧
        ∀ Lam : StableFlat Q w → ℚ,
          (∀ (Y : StableFlat Q w) φ, IndY Q Y.1 g φ → Lam Y = LinearMap.trace ℚ _ (φ (Module.finrank ℝ Y.1))) →
          (∀ Y : StableFlat Q w,
            (-1 : ℚ) ^ Module.finrank ℝ Y.1 * Lam Y =
              ∑ X ∈ (Finset.univ : Finset (StableFlat Q w)).filter (fun X => X ≤ Y),
                (-1 : ℚ) ^ Module.finrank ℝ X.1 * aX Q X.1 g) ∧
          (∀ Y : StableFlat Q w,
            aX Q Y.1 g =
              ∑ X ∈ (Finset.univ : Finset (StableFlat Q w)).filter (fun X => X ≤ Y),
                (-1 : ℚ) ^ (Module.finrank ℝ Y.1 + Module.finrank ℝ X.1) * IncidenceAlgebra.mu ℚ X Y * Lam X)) ∧
    (∀ (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q)),
      (∀ v v' : LTJ.Vt Q, (v' : CPFVtx Q.B) = act Q.cs w (v : CPFVtx Q.B) → g v = v') →
      ∀ X : Submodule ℝ (Q.B →₀ ℝ), P2T1.IsFlat Q.cs X →
        aX Q X g = if X ≤ PRINTBR.fixSp Q.cs w then (((LTJ.Xc Q).filter (fun s => spanF Q s = X)).card : ℚ) else 0)

/-- Proposition 4.10 (character-valued flat measure) at `m = 1`, full complex. -/
def UNIT_P7P410 : Prop := PROP410

end P7P410

namespace HXP7P410Aux

open Finset F1 F16 F18 P7P410

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open private HXP7PFLATAux.paper_vertex HXP7PFLATAux.paper_full_image
  HXP7PFLATAux.paper_span from Library.Steps.P7pflat
open private HXCAPNUXAux.span_translate from Library.Steps.Capnux
open private HXTROAux.hopf HXTROAux.gC_trace HXTROAux.sum_by_size
  HXTROAux.invariant_iff HXTROAux.osign_prod HXTROAux.pairSign HXTROAux.signRat
  HXTROAux.signRat_fin from Library.Steps.Ltj

local notation:max "ρ" Q:max => F16.CoxeterSystem.geometricRepresentation (CoxFactor.cs Q)
local notation:max "pt" Q:max => (fun v : LTJ.Vt Q => CPFVtx.pt (Subtype.val v))

private theorem sign_independent {V : Type} [Fintype V] (d₁ d₂ : DecidableEq V) :
    (letI := d₁; (Equiv.Perm.sign : Equiv.Perm V →* ℤˣ)) =
      (letI := d₂; (Equiv.Perm.sign : Equiv.Perm V →* ℤˣ)) := by
  have h : d₁ = d₂ := Subsingleton.elim _ _
  subst d₂
  rfl

open Classical in
private noncomputable def faceSign {V : Type} (g : Equiv.Perm V) (s : Finset V) : ℚ :=
  if h : ∀ x, g x ∈ s ↔ x ∈ s then
    (((Equiv.Perm.sign (g.subtypePerm (p := fun x => x ∈ s) h) : ℤˣ) : ℤ) : ℚ)
  else 0

open Classical in
private theorem aX_eq_sum (Q : CoxFactor) (X : Submodule ℝ (Q.B →₀ ℝ))
    (g : Equiv.Perm (LTJ.Vt Q)) :
    aX Q X g = ∑ s ∈ (LTJ.Xc Q).filter (fun s => spanF Q s = X), faceSign g s := by
  classical
  unfold aX
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold faceSign
  by_cases h : ∀ x, g x ∈ s ↔ x ∈ s
  · simp only [dite_eq_left h]
    congr 3
    exact sign_independent _ _
  · simp only [dite_eq_right h]

private theorem span_le_iff (Q : CoxFactor) (s : Finset (LTJ.Vt Q))
    (Y : Submodule ℝ (Q.B →₀ ℝ)) :
    spanF Q s ≤ Y ↔ ∀ v ∈ s, pt Q v ∈ Y := by
  classical
  unfold spanF CAPNUX.spanOf
  rw [Submodule.span_le]
  constructor
  · intro h v hv
    exact h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_map.mpr ⟨v, hv, rfl⟩)))
  · intro h x hx
    obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.mp (Finset.mem_coe.mp hx)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact h u hu

private theorem mem_XY_iff {Q : CoxFactor} {Y : Submodule ℝ (Q.B →₀ ℝ)}
    {s : Finset (LTJ.Vt Q)} :
    s ∈ XY Q Y ↔ s ∈ LTJ.Xc Q ∧ spanF Q s ≤ Y := by
  classical
  rw [HXLTJAux.mem_xc, span_le_iff]
  simp only [XY, P7PFLAT.cpfFlat, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h v hv
    exact h v (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
  · intro h v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact h u hu

private theorem xy_complex (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)) :
    LCTRO.IsCx (XY Q Y) := by
  intro s hs t ht
  obtain ⟨hs, hspan⟩ := mem_XY_iff.mp hs
  exact mem_XY_iff.mpr ⟨HXLTJAux.xc_isCx Q s hs t ht,
    (span_le_iff Q t Y).2 (fun v hv => (span_le_iff Q s Y).1 hspan v (ht hv))⟩

private theorem span_flat_rank (Q : CoxFactor) {s : Finset (LTJ.Vt Q)}
    (hs : s ∈ LTJ.Xc Q) :
    P2T1.IsFlat Q.cs (spanF Q s) ∧ Module.finrank ℝ (spanF Q s) = s.card := by
  classical
  let t := s.map (Function.Embedding.subtype _)
  let e := HXP7PFLATAux.paper_vertex Q 1
  have ht : t ∈ cpf Q.cs Q.chi := HXLTJAux.mem_xc.mp hs
  have he : t.map e ∈ P1OF.cpfL Q.cs (P1T51B.swapC Q.chi) 1 := by
    rw [HXP7PFLATAux.paper_full_image Q 1]
    exact P1FCP.mem_image_any.mpr ⟨t, ht, rfl⟩
  have hspan : P1BLC.spanPts (t.map e) = CAPNUX.spanOf Q t := by
    apply le_antisymm
    · unfold P1BLC.spanPts
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.mp (Finset.mem_coe.mp hx)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      change -(ρ Q 1 u.pt) ∈ CAPNUX.spanOf Q t
      rw [F16.Glue.geometricRepresentation_one_apply]
      exact Submodule.neg_mem _ (Submodule.subset_span
        (Finset.mem_coe.mpr (P1FCP.mem_image_any.mpr ⟨u, hu, rfl⟩)))
    · unfold CAPNUX.spanOf
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨u, hu, rfl⟩ := P1FCP.mem_image_any.mp (Finset.mem_coe.mp hx)
      have hp : (e u).pt ∈ P1BLC.spanPts (t.map e) := by
        unfold P1BLC.spanPts
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (P1FCP.mem_image_any.mpr ⟨e u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩))
      change -(ρ Q 1 u.pt) ∈ P1BLC.spanPts (t.map e) at hp
      rw [F16.Glue.geometricRepresentation_one_apply] at hp
      change u.pt ∈ P1BLC.spanPts (t.map e)
      simpa only [neg_neg] using Submodule.neg_mem _ hp
  have h := HXP7PFLATAux.paper_span he
  change P2T1.IsFlat Q.cs (CAPNUX.spanOf Q t) ∧
    Module.finrank ℝ (CAPNUX.spanOf Q t) = s.card
  constructor
  · rw [← hspan]
    exact h.1
  · calc
      _ = Module.finrank ℝ (P1BLC.spanPts (t.map e)) :=
        congrArg (fun X : Submodule ℝ (Q.B →₀ ℝ) => Module.finrank ℝ X) hspan.symm
      _ = (t.map e).card := h.2
      _ = s.card := by simp only [t, Finset.card_map]

private theorem exists_action (Q : CoxFactor) (w : Q.G) :
    ∃ e : Equiv.Perm (LTJ.Vt Q), ∀ v, (e v : CPFVtx Q.B) = act Q.cs w v := by
  classical
  let f (v : LTJ.Vt Q) : LTJ.Vt Q := ⟨act Q.cs w v, by
    have hv : ({(v : CPFVtx Q.B)} : Finset _) ∈ cpf Q.cs Q.chi :=
      (Finset.mem_filter.mp v.property).2
    have ha : ({act Q.cs w v} : Finset _) ∈ cpf Q.cs Q.chi := by
      simpa only [Finset.image_singleton] using
        act_mem_cpf Q.cs Q.chi _ hv w
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨_, ha, Finset.mem_singleton_self _⟩, ha⟩⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have h : act Q.cs w u = act Q.cs w v := congrArg Subtype.val huv
    have hroot := congrArg CPFVtx.root h
    change (u : CPFVtx Q.B).root = (v : CPFVtx Q.B).root at hroot
    have hp := congrArg CPFVtx.pt h
    change ρ Q w (pt Q u) = ρ Q w (pt Q v) at hp
    have hpt := F16.Glue.geometricRepresentation_apply_injective Q.cs w hp
    rcases u with ⟨⟨a, x⟩, _⟩
    rcases v with ⟨⟨b, y⟩, _⟩
    change a = b at hroot
    change x = y at hpt
    subst b
    subst y
    rfl
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩

private theorem action_image (Q : CoxFactor) (w : Q.G) (e : Equiv.Perm (LTJ.Vt Q))
    (he : ∀ v, (e v : CPFVtx Q.B) = act Q.cs w v) (s : Finset (LTJ.Vt Q)) :
    (s.map e.toEmbedding).map (Function.Embedding.subtype _) =
      (s.map (Function.Embedding.subtype _)).image (act Q.cs w) := by
  classical
  rw [Finset.map_map, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr (fun v _ => he v)

private theorem dw_face (Q : CoxFactor) (w : Q.G) (d e : Equiv.Perm (LTJ.Vt Q))
    (he : ∀ v, (e v : CPFVtx Q.B) = act Q.cs w v)
    (hd : ∀ s : Finset (LTJ.Vt Q), s ∈ LTJ.Xc Q ↔ s.map d.toEmbedding ∈ LTJ.Xc Q)
    (hspan : ∀ s ∈ LTJ.Xc Q, spanF Q (s.map d.toEmbedding) = spanF Q s)
    {s : Finset (LTJ.Vt Q)} (hs : s ∈ LTJ.Xc Q) :
    s.map (e.trans d).toEmbedding ∈ LTJ.Xc Q ∧
      spanF Q (s.map (e.trans d).toEmbedding) = (spanF Q s).map (ρ Q w) := by
  have hse : s.map e.toEmbedding ∈ LTJ.Xc Q := by
    rw [HXLTJAux.mem_xc, action_image Q w e he]
    exact act_mem_cpf Q.cs Q.chi _ (HXLTJAux.mem_xc.mp hs) w
  have hm : s.map (e.trans d).toEmbedding = (s.map e.toEmbedding).map d.toEmbedding := by
    rw [Finset.map_map]
    rfl
  refine ⟨by rw [hm]; exact (hd _).mp hse, ?_⟩
  rw [hm, hspan _ hse]
  unfold spanF
  rw [action_image Q w e he, HXCAPNUXAux.span_translate]

private theorem xy_map (Q : CoxFactor) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q))
    (hface : ∀ s ∈ LTJ.Xc Q, s.map g.toEmbedding ∈ LTJ.Xc Q ∧
      spanF Q (s.map g.toEmbedding) = (spanF Q s).map (ρ Q w))
    (Y : StableFlat Q w) {s : Finset (LTJ.Vt Q)} (hs : s ∈ XY Q Y.1) :
    s.map g.toEmbedding ∈ XY Q Y.1 := by
  obtain ⟨hs, hle⟩ := mem_XY_iff.mp hs
  obtain ⟨hmap, hspan⟩ := hface s hs
  refine mem_XY_iff.mpr ⟨hmap, ?_⟩
  rw [hspan, ← Y.2.2]
  exact Submodule.map_mono hle

private theorem xy_image (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)) :
    (XY Q Y).image (Finset.map (Function.Embedding.subtype _)) = P7PFLAT.cpfFlat Q Y := by
  classical
  ext t
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa only [XY, Finset.mem_filter, Finset.mem_univ, true_and] using hs
  · intro ht
    have ht' : t ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp ht).1
    have hv := HXLTJAux.face_sub_verts Q ht'
    let s := t.subtype (fun x => x ∈ verts (cpf Q.cs Q.chi))
    have he : s.map (Function.Embedding.subtype _) = t := Finset.subtype_map_of_mem hv
    refine ⟨s, ?_, he⟩
    simp only [XY, Finset.mem_filter, Finset.mem_univ, true_and, he]
    exact ht

private theorem rational_vanish (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ))
    (hY : P2T1.IsFlat Q.cs Y) (k : ℕ) (hk : k ≠ Module.finrank ℝ Y) :
    Subsingleton (LCTRO.H (LTJ.Vt Q) (XY Q Y) k) := by
  let e : LTJ.Vt Q ↪o CPFVtx Q.B :=
    { toFun := Subtype.val, inj' := Subtype.val_injective, map_rel_iff' := Iff.rfl }
  obtain ⟨iso⟩ := HXSHCMAux.push_homology_equiv e (XY Q Y) ((k : ℤ) - 1)
  have he : (XY Q Y).image (Finset.map e.toEmbedding) = P7PFLAT.cpfFlat Q Y := xy_image Q Y
  have hZ := (P7PFLAT.unitProof_P7PFLAT Q Y hY).1 ((k : ℤ) - 1) (by omega)
  have : Subsingleton (F1.homology ((XY Q Y).image (Finset.map e.toEmbedding)) ((k : ℤ) - 1)) :=
    he.symm ▸ hZ
  exact HXG1DAux.hq_of_hz (XY Q Y) k iso.symm.injective.subsingleton

private theorem trace_high {V : Type} [Fintype V] [LinearOrder V]
    {K : Finset (Finset V)} {k : ℕ} (hk : Fintype.card V < k)
    (f : LCTRO.H V K k →ₗ[ℚ] LCTRO.H V K k) :
    LinearMap.trace ℚ _ f = 0 := by
  have : IsEmpty (LCTRO.Fc V K k) := ⟨fun s => hk.not_ge (s.2.2 ▸ s.1.card_le_univ)⟩
  have : Subsingleton (LCTRO.Z V K k) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have : Subsingleton (LCTRO.H V K k) := by
    unfold LCTRO.H
    exact (Submodule.mkQ_surjective _).subsingleton
  exact HXLTJAux.trace_zero_of_sub f

private theorem orientation_eq {V : Type} [LinearOrder V] (g : Equiv.Perm V) (s : Finset V)
    (h : ∀ x, g x ∈ s ↔ x ∈ s) :
    LCTRO.osign g s = faceSign g s := by
  classical
  rw [faceSign, dite_eq_left h]
  let e := s.orderIsoOfFin (k := s.card) rfl
  let p : Equiv.Perm s := g.subtypePerm h
  let q : Equiv.Perm (Fin s.card) := e.symm.toEquiv.permCongr p
  let a := s.orderEmbOfFin (k := s.card) rfl
  have hag (i) : a (q i) = g (a i) := by
    change ((e (e.symm (p (e i)))) : V) = _
    rw [e.apply_symm_apply]
    rfl
  have hsign : LCTRO.osign g s = HXTROAux.signRat p.sign := by
    rw [← Equiv.Perm.sign_permCongr e.symm.toEquiv p]
    change LCTRO.osign g s = HXTROAux.signRat q.sign
    rw [HXTROAux.signRat_fin, HXTROAux.osign_prod]
    have hen (f : V → ℚ) : ∏ x ∈ s, f x = ∏ i, f (a i) := calc
      _ = ∏ x ∈ univ.map a.toEmbedding, f x :=
        congrArg (fun t : Finset V => ∏ x ∈ t, f x) (s.map_orderEmbOfFin_univ rfl).symm
      _ = _ := Finset.prod_map _ _ _
    simp_rw [hen]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [HXTROAux.pairSign, ← hag, a.lt_iff_lt]
  have hcast (u : ℤˣ) : HXTROAux.signRat u = ((u : ℤ) : ℚ) := rfl
  rw [hcast] at hsign
  convert hsign using 4
  exact sign_independent _ _

private theorem chain_sum {V : Type} [Fintype V] [LinearOrder V]
    (K : Finset (Finset V)) (g : Equiv.Perm V) :
    (∑ k ∈ range (Fintype.card V + 1), (-1 : ℚ) ^ (k + 1) * LinearMap.trace ℚ _ (LCTRO.gC K g k)) =
      ∑ s ∈ K, -((-1 : ℚ) ^ s.card * faceSign g s) := by
  classical
  have hd (k : ℕ) : (-1 : ℚ) ^ (k + 1) * LinearMap.trace ℚ _ (LCTRO.gC K g k) =
      ∑ s : LCTRO.Fc V K k, -((-1 : ℚ) ^ s.1.card * faceSign g s.1) := by
    rw [HXTROAux.gC_trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s.1 = s.1.map g.toEmbedding
    · rw [ite_eq_left h, orientation_eq g s.1 ((HXTROAux.invariant_iff g s.1).mp h),
        s.2.2, pow_succ]
      ring
    · have hh : ¬ ∀ x, g x ∈ s.1 ↔ x ∈ s.1 := mt (HXTROAux.invariant_iff g s.1).mpr h
      simp only [ite_eq_right h, faceSign, dite_eq_right hh, mul_zero, neg_zero]
  simp_rw [hd]
  exact HXTROAux.sum_by_size (V := V) (X := K) (fun s => -((-1 : ℚ) ^ s.card * faceSign g s))

set_option maxHeartbeats 1200000 in
private theorem top_trace (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ))
    (hY : P2T1.IsFlat Q.cs Y) (g : Equiv.Perm (LTJ.Vt Q))
    (hg : ∀ s ∈ XY Q Y, s.map g.toEmbedding ∈ XY Q Y)
    (φ : (k : ℕ) → LCTRO.H (LTJ.Vt Q) (XY Q Y) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (XY Q Y) k)
    (hφ : IndY Q Y g φ) :
    (-1 : ℚ) ^ Module.finrank ℝ Y * LinearMap.trace ℚ _ (φ (Module.finrank ℝ Y)) =
      ∑ s ∈ XY Q Y, (-1 : ℚ) ^ s.card * faceSign g s := by
  classical
  let n := Module.finrank ℝ Y
  have ht : (∑ k ∈ range (Fintype.card (LTJ.Vt Q) + 1),
      (-1 : ℚ) ^ (k + 1) * LinearMap.trace ℚ _ (φ k)) =
      (-1 : ℚ) ^ (n + 1) * LinearMap.trace ℚ _ (φ n) := by
    rw [Finset.sum_eq_single n]
    · intro k _ hk
      have := rational_vanish Q Y hY k hk
      rw [HXLTJAux.trace_zero_of_sub, mul_zero]
    · intro hn
      rw [Finset.mem_range, not_lt] at hn
      rw [trace_high (by omega) (φ n), mul_zero]
  have h := (HXTROAux.hopf g (xy_complex Q Y) hg φ hφ).trans (chain_sum (XY Q Y) g)
  rw [ht, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, neg_inj] at h
  exact h

set_option maxHeartbeats 1200000 in
open Classical in
private theorem group_by_span (Q : CoxFactor) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q))
    (hface : ∀ s ∈ LTJ.Xc Q, s.map g.toEmbedding ∈ LTJ.Xc Q ∧
      spanF Q (s.map g.toEmbedding) = (spanF Q s).map (ρ Q w))
    (Y : StableFlat Q w) :
    (∑ s ∈ XY Q Y.1, (-1 : ℚ) ^ s.card * faceSign g s) =
      ∑ X ∈ (Finset.univ : Finset (StableFlat Q w)).filter (fun X => X ≤ Y),
        (-1 : ℚ) ^ Module.finrank ℝ X.1 * aX Q X.1 g := by
  classical
  let fixed (s : Finset (LTJ.Vt Q)) := ∀ x, g x ∈ s ↔ x ∈ s
  let S := (XY Q Y.1).filter fixed
  let D := (Finset.univ : Finset (StableFlat Q w)).filter (fun X => X ≤ Y)
  let weight (s : Finset (LTJ.Vt Q)) := (-1 : ℚ) ^ s.card * faceSign g s
  have hs_data {s} (hs : s ∈ S) :
      s ∈ LTJ.Xc Q ∧ spanF Q s ≤ Y.1 ∧ fixed s := by
    obtain ⟨h, hf⟩ := Finset.mem_filter.mp hs
    exact ⟨(mem_XY_iff.mp h).1, (mem_XY_iff.mp h).2, hf⟩
  have hstable {s} (hs : s ∈ S) : (spanF Q s).map (ρ Q w) = spanF Q s := by
    rw [← (hface s (hs_data hs).1).2, ← (HXTROAux.invariant_iff g s).mpr (hs_data hs).2.2]
  let key (s : Finset (LTJ.Vt Q)) : StableFlat Q w :=
    if hs : s ∈ S then ⟨spanF Q s, (span_flat_rank Q (hs_data hs).1).1, hstable hs⟩ else Y
  have hkey {s} (hs : s ∈ S) : (key s).1 = spanF Q s := by
    simp only [key, dite_eq_left hs]
  have hto : ∀ s ∈ S, key s ∈ D := by
    intro s hs
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (key s).1 ≤ Y.1
    rw [hkey hs]
    exact (hs_data hs).2.1
  have hfiber (X : StableFlat Q w) (hX : X ∈ D) :
      S.filter (fun s => key s = X) =
        ((LTJ.Xc Q).filter (fun s => spanF Q s = X.1)).filter fixed := by
    ext s
    constructor
    · intro hs
      obtain ⟨hS, hk⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(hs_data hS).1, (hkey hS).symm.trans (congrArg Subtype.val hk)⟩, (hs_data hS).2.2⟩
    · intro hs
      obtain ⟨h, hf⟩ := Finset.mem_filter.mp hs
      obtain ⟨hface', hspan⟩ := Finset.mem_filter.mp h
      have hle : X.1 ≤ Y.1 := (Finset.mem_filter.mp hX).2
      have hle' : spanF Q s ≤ Y.1 := by rw [hspan]; exact hle
      have hYs : s ∈ XY Q Y.1 := mem_XY_iff.mpr ⟨hface', hle'⟩
      have hS : s ∈ S := Finset.mem_filter.mpr ⟨hYs, hf⟩
      exact Finset.mem_filter.mpr ⟨hS, Subtype.ext ((hkey hS).trans hspan)⟩
  have hrestrict (T : Finset (Finset (LTJ.Vt Q))) :
      ∑ s ∈ T.filter fixed, weight s = ∑ s ∈ T, weight s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hf : fixed s
    · rw [ite_eq_left hf]
    · have hz : weight s = 0 := by
        simp only [weight, faceSign, dite_eq_right (show ¬ ∀ x, g x ∈ s ↔ x ∈ s from hf), mul_zero]
      rw [ite_eq_right hf, hz]
  calc
    _ = ∑ s ∈ S, weight s := (hrestrict (XY Q Y.1)).symm
    _ = ∑ X ∈ D, ∑ s ∈ S.filter (fun s => key s = X), weight s :=
      (Finset.sum_fiberwise_of_maps_to hto weight).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun X hX => ?_
      rw [hfiber X hX, hrestrict, aX_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hs
      have hr := (span_flat_rank Q hs).2
      rw [he] at hr
      simp only [weight, hr]

open Classical in
private theorem action_face_sign (Q : CoxFactor) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs w v) {s : Finset (LTJ.Vt Q)}
    (hs : s ∈ LTJ.Xc Q) :
    faceSign g s = if spanF Q s ≤ PRINTBR.fixSp Q.cs w then 1 else 0 := by
  classical
  have pointwise (h : ∀ x, g x ∈ s ↔ x ∈ s) (v : LTJ.Vt Q) (hv : v ∈ s) : g v = v := by
    have hroot := congrArg CPFVtx.root (hg v)
    change ((g v : LTJ.Vt Q) : CPFVtx Q.B).root = (v : CPFVtx Q.B).root at hroot
    apply Subtype.ext
    exact cpf_root_injOn Q.cs Q.chi _ (HXLTJAux.mem_xc.mp hs) _
      (Finset.mem_map.mpr ⟨g v, (h v).mpr hv, rfl⟩) _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩) hroot
  by_cases h : spanF Q s ≤ PRINTBR.fixSp Q.cs w
  · have hfix (v : LTJ.Vt Q) (hv : v ∈ s) : g v = v := by
      have hp := HXPRINTBR.mem_fix.mp ((span_le_iff Q s _).mp h v hv)
      apply Subtype.ext
      rw [hg v]
      rcases v with ⟨⟨r, p⟩, _⟩
      change ρ Q w p = p at hp
      exact congrArg (CPFVtx.mk r) hp
    have hset (x : LTJ.Vt Q) : g x ∈ s ↔ x ∈ s := by
      constructor
      · intro hx
        simpa only [g.injective (hfix (g x) hx)] using hx
      · intro hx
        rwa [hfix x hx]
    have hperm : g.subtypePerm (p := fun x => x ∈ s) hset = 1 := by
      apply Equiv.ext
      intro v
      exact Subtype.ext (hfix v.1 v.2)
    rw [faceSign, dite_eq_left hset, hperm, ite_eq_left h]
    simp
  · have hn : ¬ ∀ x, g x ∈ s ↔ x ∈ s := by
      intro hset
      apply h
      apply (span_le_iff Q s _).mpr
      intro v hv
      exact HXPRINTBR.mem_fix.mpr (congrArg CPFVtx.pt ((hg v).symm.trans
        (congrArg Subtype.val (pointwise hset v hv))))
    rw [faceSign, dite_eq_right hn, ite_eq_right h]

set_option maxHeartbeats 1200000 in
open Classical in
private theorem action_count (Q : CoxFactor) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs w v) (X : Submodule ℝ (Q.B →₀ ℝ)) :
    aX Q X g = if X ≤ PRINTBR.fixSp Q.cs w then
      (((LTJ.Xc Q).filter (fun s => spanF Q s = X)).card : ℚ) else 0 := by
  classical
  rw [aX_eq_sum]
  let T := (LTJ.Xc Q).filter (fun s => spanF Q s = X)
  by_cases h : X ≤ PRINTBR.fixSp Q.cs w
  · rw [ite_eq_left h]
    calc
      _ = ∑ _s ∈ T, (1 : ℚ) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨hc, he⟩ := Finset.mem_filter.mp hs
        rw [action_face_sign Q w g hg hc, he, ite_eq_left h]
      _ = (T.card : ℚ) := by simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨hc, he⟩ := Finset.mem_filter.mp hs
    rw [action_face_sign Q w g hg hc, he, ite_eq_right h]

end HXP7P410Aux

open HXP7P410Aux P7P410 F16 F18 in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite in
theorem P7P410.unitProof_P7P410 : P7P410.UNIT_P7P410 := by
  classical
  intro Q d hd _hdcomm hspan
  constructor
  · intro w
    obtain ⟨e, he⟩ := exists_action Q w
    refine ⟨⟨e.trans d, ?_⟩, ?_⟩
    · intro v v' hv
      exact congrArg d (Subtype.ext ((he v).trans hv.symm))
    intro g hg
    have hge : g = e.trans d := Equiv.ext fun v => hg v (e v) (he v)
    subst g
    have hface s hs := dw_face Q w d e he hd hspan (s := s) hs
    have hT (Y : StableFlat Q w) := LCTRO.unitProof_TRO (LTJ.Vt Q) (XY Q Y.1) (e.trans d)
      (xy_complex Q Y.1) (fun _ hs => xy_map Q w (e.trans d) hface Y hs)
    refine ⟨fun Y => (hT Y).1, fun Lam hLam => ?_⟩
    have htrace (Y : StableFlat Q w) :
        (-1 : ℚ) ^ Module.finrank ℝ Y.1 * Lam Y =
          ∑ X ∈ (Finset.univ : Finset (StableFlat Q w)).filter (fun X => X ≤ Y),
            (-1 : ℚ) ^ Module.finrank ℝ X.1 * aX Q X.1 (e.trans d) := by
      obtain ⟨φ, hφ⟩ := (hT Y).1
      rw [hLam Y φ hφ]
      exact (top_trace Q Y.1 Y.2.1 (e.trans d)
        (fun _ hs => xy_map Q w (e.trans d) hface Y hs) φ hφ).trans
          (group_by_span Q w (e.trans d) hface Y)
    exact ⟨htrace, (P7V.unitProof_P7MOEB (StableFlat Q w)
      (fun X => Module.finrank ℝ X.1) Lam (fun X => aX Q X.1 (e.trans d))).mp htrace⟩
  · intro w g hg X _
    obtain ⟨e, he⟩ := exists_action Q w
    exact action_count Q w g
      (fun v => (congrArg Subtype.val (hg v (e v) (he v))).trans (he v)) X
