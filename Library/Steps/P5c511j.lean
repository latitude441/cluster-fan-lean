/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P5c511c
public import Library.Steps.P5c511d
public import Library.Steps.P5fano
public import Library.Steps.Sg3n
public import Library.Steps.P3htop

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5C511J

open F1 F2 F16 F18 F75 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `w` has no eigenvalue `1` on the reflection representation. -/
def NoOne (Q : CoxFactor) (w : Q.G) : Prop :=
  ∀ v : Q.B →₀ ℝ, CoxeterSystem.geometricRepresentation Q.cs w v = v → v = 0

/-- The colour of the class `D(F)`: the class other than `J(F)` if `4` divides `h`, else `J(F)`. -/
noncomputable def colD (Q : CoxFactor) (F : Refl) : Bool :=
  if 4 ∣ Q.chi.order then !(P5P63.jcol F) else P5P63.jcol F

/-- Theorem 5.10, first sentence (the isomorphism onto the fixed slice of `-w`). -/
def PREM_T510 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G), NoOne Q w →
    ∀ ω : Q.B → (Q.B →₀ ℝ), P5FANO.IsFundW Q.M ω → ∀ [LinearOrder (CoxVertex Q.cs)],
      SimpIso (Kfw Q.cs Q.chi F w) (P5FANO.fixedSliceNeg Q.cs Q.chi ω (colD Q F) w)

/-- `Σ_{-w}`: the orbit complex of the action of `(w w0, ι)` on the coset Coxeter complex. -/
noncomputable def SigNeg (Q : CoxFactor) (w w0 : Q.G) (ι : Equiv.Perm Q.B)
    (hι : ∀ i j, Q.M (ι i) (ι j) = Q.M i j) [LinearOrder (CoxVertex Q.cs)] :
    Finset (Finset (AtomOf (CoxVertex Q.cs))) :=
  orbitC (coxeterComplex Q.cs) (coxAct Q.cs (w * w0) ι hι)

/-- The vertices of `Σ_{-w}` whose types have colour `b`. -/
noncomputable def atomsC (Q : CoxFactor) (w w0 : Q.G) (ι : Equiv.Perm Q.B)
    (hι : ∀ i j, Q.M (ι i) (ι j) = Q.M i j) [LinearOrder (CoxVertex Q.cs)] (b : Bool) :
    Finset (AtomOf (CoxVertex Q.cs)) :=
  ((SigNeg Q w w0 ι hι).biUnion id).filter fun a => ∀ v ∈ a.val, Q.chi.colour v.1 = b

def UNIT_P5C511J : Prop :=
  (∀ Q : CoxFactor, ∃ (w0 : Q.G) (ι : Equiv.Perm Q.B), (∀ i j, Q.M (ι i) (ι j) = Q.M i j) ∧
    ∀ v : Q.B →₀ ℝ, CoxeterSystem.geometricRepresentation Q.cs w0 v = -(Finsupp.lmapDomain ℝ ℝ ι v)) ∧
  (PREM_T510 →
    ∀ (Q : CoxFactor) (w w0 : Q.G) (ι : Equiv.Perm Q.B) (hι : ∀ i j, Q.M (ι i) (ι j) = Q.M i j),
      (∀ v : Q.B →₀ ℝ, CoxeterSystem.geometricRepresentation Q.cs w0 v = -(Finsupp.lmapDomain ℝ ℝ ι v)) →
      NoOne Q w → ∀ [LinearOrder (CoxVertex Q.cs)],
        P5C511C.fixDim Q.cs (w * w0) ι =
          (Module.finrank ℝ (LinearMap.ker
            (CoxeterSystem.geometricRepresentation Q.cs w + LinearMap.id)) : ℤ) ∧
        (∀ F : Refl, SimpIso (Kfw Q.cs Q.chi F w)
          (induced (SigNeg Q w w0 ι hι) (atomsC Q w w0 ι hι (colD Q F)))) ∧
        Disjoint (atomsC Q w w0 ι hι (colD Q Refl.S)) (atomsC Q w w0 ι hι (colD Q Refl.SR)) ∧
        (∀ s ∈ SigNeg Q w w0 ι hι,
          s ⊆ atomsC Q w w0 ι hι (colD Q Refl.S) ∪ atomsC Q w w0 ι hι (colD Q Refl.SR)) ∧
        (1 ≤ P5C511C.fixDim Q.cs (w * w0) ι →
          IsHomologySphere (SigNeg Q w w0 ι hι) (P5C511C.fixDim Q.cs (w * w0) ι - 1) ∧
          (∀ i : ℤ, Nonempty (homology (Kfw Q.cs Q.chi Refl.S w) i ≃ₗ[ℤ]
            cohomology (Kfw Q.cs Q.chi Refl.SR w) (P5C511C.fixDim Q.cs (w * w0) ι - 2 - i))) ∧
          LCTRE.rchi (Kfw Q.cs Q.chi Refl.S w) =
            (-1 : ℤ) ^ (P5C511C.fixDim Q.cs (w * w0) ι).toNat * LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR w) ∧
          SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w) ∧
        (P5C511C.fixDim Q.cs (w * w0) ι = 0 → ∀ F : Refl, Kfw Q.cs Q.chi F w = {∅}))

end P5C511J

namespace HXP5C511JAux

open F1 F2 F16 F18 F75 P5C511J

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

private theorem opposition (Q : CoxFactor) :
    ∃ (w0 : Q.G) (ι : Equiv.Perm Q.B), (∀ i j, Q.M (ι i) (ι j) = Q.M i j) ∧
      ∀ v : Q.B →₀ ℝ, ρ Q.cs w0 v = -(Finsupp.lmapDomain ℝ ℝ ι v) := by
  obtain ⟨hinv, hdiag⟩ := F9.opp_univ_involutive Q.cs
  let ι : Equiv.Perm Q.B := ⟨_, _, hinv, hinv⟩
  refine ⟨longest Q.cs Set.univ, ι, hdiag, ?_⟩
  intro v
  rw [Finsupp.lmapDomain_apply]
  exact F56.Base.sig_w0_eq Q ι (fun i => F9.longest_simpleRoot Q.cs i) v

private theorem fundW_iff (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) :
    P5FANO.IsFundW Q.M ω ↔ HXT29.IsFundamentalWeights Q.M ω := by
  constructor <;> intro hω i j
  all_goals
    have h := hω i j
    by_cases hij : j = i
    · simpa only [ite_eq_left hij] using h
    · simpa only [ite_eq_right hij] using h

private theorem twisted_action (Q : CoxFactor) (w w0 : Q.G) (ι : Equiv.Perm Q.B)
    (hι : ∀ i j, Q.M (ι i) (ι j) = Q.M i j)
    (hw0 : ∀ v : Q.B →₀ ℝ, ρ Q.cs w0 v = -(Finsupp.lmapDomain ℝ ℝ ι v))
    (ω : Q.B → Q.B →₀ ℝ) (hω : P5FANO.IsFundW Q.M ω) :
    ι * ι = 1 ∧ (ρ Q.cs (w * w0)).comp (Finsupp.lmapDomain ℝ ℝ ι) = -(ρ Q.cs w) := by
  have hF := P5FANO.unitProof_P5FANO Q.B Q.G Q.M Q.cs Q.irr ω hω
  have hw (i : Q.B) : ρ Q.cs w0 (ω i) = -ω (ι i) := by
    rw [hw0, Finsupp.lmapDomain_apply,
      HXT29.mapDomain_fundamentalWeights ι hι ω ((fundW_iff Q ω).mp hω)]
  have hi (i : Q.B) : ι (ι i) = i := by
    have h : ρ Q.cs (w0 * w0) (ω i) = ρ Q.cs 1 (ω (ι (ι i))) := by
      rw [F16.Glue.geometricRepresentation_mul_apply, hw, map_neg, hw, neg_neg,
        F16.Glue.geometricRepresentation_one_apply]
    exact (hF.2.2 _ _ _ _ h).symm
  refine ⟨Equiv.ext hi, LinearMap.ext fun v => ?_⟩
  change ρ Q.cs (w * w0) (Finsupp.mapDomain ι v) = -(ρ Q.cs w v)
  rw [F16.Glue.geometricRepresentation_mul_apply, hw0, Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_comp, show ((ι : Q.B → Q.B) ∘ ι) = id from funext hi,
    Finsupp.mapDomain_id, map_neg]

private theorem fixDim_eq (Q : CoxFactor) (w w0 : Q.G) (ι : Equiv.Perm Q.B)
    (h : (ρ Q.cs (w * w0)).comp (Finsupp.lmapDomain ℝ ℝ ι) = -(ρ Q.cs w)) :
    P5C511C.fixDim Q.cs (w * w0) ι =
      (Module.finrank ℝ (LinearMap.ker (ρ Q.cs w + LinearMap.id)) : ℤ) := by
  have hneg : -(ρ Q.cs w) - LinearMap.id = -(ρ Q.cs w + LinearMap.id) := by
    apply LinearMap.ext
    intro v
    change -(ρ Q.cs w v) - v = -(ρ Q.cs w v + v)
    abel
  unfold P5C511C.fixDim
  rw [h, hneg, LinearMap.ker_neg]

private theorem fanPt_eq_coxRay (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ)
    (hω : P5FANO.IsFundW Q.M ω) :
    P5FANO.fanPt Q.cs ω = HXT29.coxRay Q.cs ω := by
  have hF := P5FANO.unitProof_P5FANO Q.B Q.G Q.M Q.cs Q.irr ω hω
  funext v
  rcases v with ⟨t, q⟩
  refine Quotient.inductionOn q ?_
  intro g
  exact (hF.1 t g).trans (HXT29.coxRay_rep Q.cs ω ((fundW_iff Q ω).mp hω) t g).symm

private theorem colour_complement (Q : CoxFactor) :
    colD Q Refl.S ≠ colD Q Refl.SR := by
  by_cases h : 4 ∣ Q.chi.order <;> simp [colD, P5P63.jcol, h]

section Slices

variable (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)]
variable (w w0 : Q.G) (ι : Equiv.Perm Q.B) (hι : ∀ i j, Q.M (ι i) (ι j) = Q.M i j)

local notation "Δ" => coxeterComplex Q.cs
local notation "T" => coxAct Q.cs (w * w0) ι hι
local notation "Σ" => SigNeg Q w w0 ι hι

private theorem singleton_atoms (ω : Q.B → Q.B →₀ ℝ) (hω : P5FANO.IsFundW Q.M ω)
    (hNo : NoOne Q w) (hι₂ : ι * ι = 1)
    (hlin : (ρ Q.cs (w * w0)).comp (Finsupp.lmapDomain ℝ ℝ ι) = -(ρ Q.cs w)) :
    ∀ s ∈ atoms Δ T, ∃ v, s = {v} ∧ T v = v := by
  have hω' := (fundW_iff Q ω).mp hω
  have hneg (v : Q.B →₀ ℝ)
      (hv : ρ Q.cs (w * w0) (Finsupp.mapDomain ι v) = -v) : v = 0 := by
    apply hNo v
    rw [show ρ Q.cs (w * w0) (Finsupp.mapDomain ι v) = -(ρ Q.cs w v) from
      LinearMap.congr_fun hlin v] at hv
    exact neg_injective hv
  have h := HXT29.atoms_coxAct Q.cs (w * w0) ι hι ω hω'
    (HXT28.coxRay_injective Q.cs ω hω') hι₂ hneg
  exact h

omit [LinearOrder (CoxVertex Q.cs)] in
private theorem mem_fixed_slice (ω : Q.B → Q.B →₀ ℝ) (b : Bool)
    (s : Finset (CoxVertex Q.cs)) :
    s ∈ P5FANO.fixedSliceNeg Q.cs Q.chi ω b w ↔
      s ∈ Δ ∧ ∀ v ∈ s, Q.chi.colour v.1 = b ∧
        -(ρ Q.cs w (P5FANO.fanPt Q.cs ω v)) = P5FANO.fanPt Q.cs ω v := by
  let p (t : Finset (CoxVertex Q.cs)) : Prop :=
    ∀ v ∈ t, Q.chi.colour v.1 = b ∧
      -(ρ Q.cs w (P5FANO.fanPt Q.cs ω v)) = P5FANO.fanPt Q.cs ω v
  have h : P5FANO.fixedSliceNeg Q.cs Q.chi ω b w = Finset.filter p Δ := by
    unfold P5FANO.fixedSliceNeg
    exact Finset.filter_congr_decidable Δ p _
  rw [h, Finset.mem_filter]

private theorem slice_iso (ω : Q.B → Q.B →₀ ℝ) (hω : P5FANO.IsFundW Q.M ω)
    (hNo : NoOne Q w) (hι₂ : ι * ι = 1)
    (hlin : (ρ Q.cs (w * w0)).comp (Finsupp.lmapDomain ℝ ℝ ι) = -(ρ Q.cs w))
    (b : Bool) :
    SimpIso (P5FANO.fixedSliceNeg Q.cs Q.chi ω b w)
      (induced Σ (atomsC Q w w0 ι hι b)) := by
  classical
  let : DecidableEq (CoxVertex Q.cs) := (inferInstance : LinearOrder (CoxVertex Q.cs)).toDecidableEq
  have hpt := fanPt_eq_coxRay Q ω hω
  have hω' := (fundW_iff Q ω).mp hω
  have hinj : Function.Injective (HXT29.coxRay Q.cs ω) :=
    HXT28.coxRay_injective Q.cs ω hω'
  have hsingle := singleton_atoms Q w w0 ι hι ω hω hNo hι₂ hlin
  have hfix (v : CoxVertex Q.cs) :
      T v = v ↔ -(ρ Q.cs w (P5FANO.fanPt Q.cs ω v)) = P5FANO.fanPt Q.cs ω v := by
    have hr := HXT29.coxAct_ray Q.cs (w * w0) ι hι ω hω' v
    rw [show ρ Q.cs (w * w0) (Finsupp.mapDomain ι (HXT29.coxRay Q.cs ω v)) =
      -(ρ Q.cs w (HXT29.coxRay Q.cs ω v)) from LinearMap.congr_fun hlin _] at hr
    rw [hpt, ← hr]
    exact hinj.eq_iff.symm
  let e : CoxVertex Q.cs ↪ AtomOf (CoxVertex Q.cs) :=
    ⟨fun v => ⟨{v}⟩, fun _ _ he => by
      simpa using congrArg AtomOf.val he⟩
  have hat (a : AtomOf (CoxVertex Q.cs))
      (ha : a ∈ (atoms Δ T).map (AtomOf.emb _)) : ∃ v, a = e v ∧ T v = v := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, rfl, hv⟩ := hsingle s hs
    exact ⟨v, rfl, hv⟩
  have hval (s : Finset (CoxVertex Q.cs)) : (s.map e).biUnion AtomOf.val = s := by
    ext v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hv⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp ha
      have hvt : v = t := Finset.mem_singleton.mp hv
      rwa [hvt]
    · intro hv
      exact ⟨e v, Finset.mem_map_of_mem e hv, Finset.mem_singleton_self v⟩
  have hcx : IsComplex Δ := F2.coxeterComplex_isComplex Q.cs
  let X := P5FANO.fixedSliceNeg Q.cs Q.chi ω b w
  have hXmem (s : Finset (CoxVertex Q.cs)) : s ∈ X ↔
      s ∈ Δ ∧ ∀ v ∈ s, Q.chi.colour v.1 = b ∧
        -(ρ Q.cs w (P5FANO.fanPt Q.cs ω v)) = P5FANO.fanPt Q.cs ω v :=
    mem_fixed_slice Q w ω b s
  have hX : IsComplex X := by
    refine ⟨(hXmem _).mpr ⟨hcx.1, by simp⟩, ?_⟩
    intro s hs t ht
    obtain ⟨hs, h⟩ := (hXmem s).mp hs
    exact (hXmem t).mpr ⟨hcx.2 s hs t ht, fun v hv => h v (ht hv)⟩
  have hImage : X.image (Finset.map e) = induced Σ (atomsC Q w w0 ι hι b) := by
    ext A
    simp only [Finset.mem_image, F1.induced, Finset.mem_filter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs, hsprop⟩ := (hXmem s).mp hs
      have horb : s.map e ∈ Σ := by
        apply F16.OrbitApi.mem_orbitC_iff.mpr
        refine ⟨?_, by rwa [hval]⟩
        intro a ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
        refine Finset.mem_map.mpr ⟨{v}, F16.OrbitApi.mem_atoms_iff.mpr ?_, rfl⟩
        refine ⟨hcx.2 s hs _ (Finset.singleton_subset_iff.mpr hv), by simp,
          by simp [(hfix v).mpr (hsprop v hv).2], ?_⟩
        intro t _ hsub ht _
        obtain ⟨x, hx⟩ := ht
        have h := Finset.mem_singleton.mp (hsub hx)
        subst x
        exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hx)
      refine ⟨horb, ?_⟩
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_biUnion.mpr ⟨s.map e, horb, ha⟩, ?_⟩
      change ∀ t ∈ ({v} : Finset (CoxVertex Q.cs)), Q.chi.colour t.1 = b
      simpa only [Finset.mem_singleton, forall_eq] using (hsprop v hv).1
    · rintro ⟨hA, hcol⟩
      obtain ⟨ha, hU⟩ := F16.OrbitApi.mem_orbitC_iff.mp hA
      refine ⟨A.biUnion AtomOf.val, (hXmem _).mpr ⟨hU, ?_⟩, ?_⟩
      · intro v hv
        obtain ⟨a, haA, hva⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨t, rfl, ht⟩ := hat a (ha haA)
        have hvt : v = t := Finset.mem_singleton.mp hva
        subst v
        exact ⟨(Finset.mem_filter.mp (hcol haA)).2 t (Finset.mem_singleton_self t), (hfix t).mp ht⟩
      · ext a
        constructor
        · intro hm
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hm
          obtain ⟨a, haA, hva⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨t, rfl, _⟩ := hat a (ha haA)
          have hvt : v = t := Finset.mem_singleton.mp hva
          rwa [hvt]
        · intro haA
          obtain ⟨t, rfl, _⟩ := hat a (ha haA)
          exact Finset.mem_map.mpr
            ⟨t, Finset.mem_biUnion.mpr ⟨e t, haA, Finset.mem_singleton_self t⟩, rfl⟩
  rw [← hImage]
  exact F11.Iso.simpIso_image e X hX

private theorem colour_partition (hatom : ∀ s ∈ atoms Δ T, ∃ v, s = {v} ∧ T v = v) :
    Disjoint (atomsC Q w w0 ι hι (colD Q Refl.S)) (atomsC Q w w0 ι hι (colD Q Refl.SR)) ∧
      ∀ s ∈ Σ, s ⊆ atomsC Q w w0 ι hι (colD Q Refl.S) ∪
        atomsC Q w w0 ι hι (colD Q Refl.SR) := by
  classical
  have hsingle (s : Finset (AtomOf (CoxVertex Q.cs))) (hs : s ∈ Σ) {a} (ha : a ∈ s) :
      ∃ v, a.val = {v} := by
    have hm := (F16.OrbitApi.mem_orbitC_iff.mp hs).1 ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hm
    obtain ⟨v, htv, _⟩ := hatom t ht
    exact ⟨v, htv⟩
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro a ha hb
    obtain ⟨hs, hS⟩ := Finset.mem_filter.mp ha
    obtain ⟨s, hs, has⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨v, hv⟩ := hsingle s hs has
    have hmem : v ∈ a.val := hv ▸ Finset.mem_singleton_self v
    exact colour_complement Q ((hS v hmem).symm.trans ((Finset.mem_filter.mp hb).2 v hmem))
  · intro s hs a ha
    obtain ⟨v, hv⟩ := hsingle s hs ha
    have hmem : a ∈ Σ.biUnion id := Finset.mem_biUnion.mpr ⟨s, hs, ha⟩
    have hin (b : Bool) (hb : Q.chi.colour v.1 = b) :
        a ∈ atomsC Q w w0 ι hι b := by
      exact Finset.mem_filter.mpr ⟨hmem, by simpa [hv] using hb⟩
    by_cases h : Q.chi.colour v.1 = colD Q Refl.S
    · exact Finset.mem_union_left _ (hin _ h)
    · have other (x a b : Bool) (hab : a ≠ b) (hxa : x ≠ a) : x = b := by
        cases x <;> cases a <;> cases b <;> simp_all
      exact Finset.mem_union_right _ (hin _ (other _ _ _ (colour_complement Q) h))

end Slices

private theorem push_cohomology {V W : Type} [LinearOrder V] [LinearOrder W]
    (f : V ↪o W) (K : Finset (Finset V)) (i : ℤ) :
    Nonempty (cohomology K i ≃ₗ[ℤ] cohomology (F10.push f K) i) := by
  have h (n m : ℤ) (x : Cochains K n) :
      (F10.Stellar.pchainEquiv f K m).dualMap (cobd K n m x) =
        cobd (F10.push f K) n m ((F10.Stellar.pchainEquiv f K n).dualMap x) := by
    apply LinearMap.ext
    intro y
    change x (bd K m n (F10.Stellar.pchainEquiv f K m y)) =
      x (F10.Stellar.pchainEquiv f K n (bd (F10.push f K) m n y))
    rw [F10.Stellar.bd_pchainEquiv]
  exact F4.RelChain.homologyLike_equiv _ _ _ _
    (F10.Stellar.pchainEquiv f K (i - 1)).dualMap
    (F10.Stellar.pchainEquiv f K i).dualMap
    (F10.Stellar.pchainEquiv f K (i + 1)).dualMap (h _ _) (h _ _)

private theorem cohomology_of_simpIso {V W : Type} [LinearOrder V] [LinearOrder W]
    {X : Finset (Finset V)} {Y : Finset (Finset W)} (h : SimpIso X Y) (i : ℤ) :
    Nonempty (cohomology X i ≃ₗ[ℤ] cohomology Y i) := by
  obtain ⟨e, he⟩ := (F16.Glue.simpIso_iff_F11 X Y).mp h
  obtain ⟨hX, hY, h⟩ := (F11.Iso.isSimpIsoMap_iff_relabel X Y e).mp he
  have h₁ := push_cohomology (OrderEmbedding.subtype (fun x => x ∈ F11.verts X)) (F11.Iso.res X) i
  have h₂ := push_cohomology (OrderEmbedding.subtype (fun x => x ∈ F11.verts Y)) (F11.Iso.res Y) i
  have h₃ := F4.RelChain.relabel_cohomology' e (F11.Iso.res X) i
  rw [F11.Iso.push_res X hX] at h₁
  rw [F11.Iso.push_res Y hY] at h₂
  rw [h] at h₃
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨e₃⟩ := h₃
  exact ⟨e₁.symm.trans (e₃.trans e₂)⟩

private theorem rank_middle {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module.Finite ℤ B] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : g.comp f = 0) :
    Module.finrank ℤ (g.ker ⧸ f.range.comap g.ker.subtype) +
        (Module.finrank ℤ f.range + Module.finrank ℤ g.range) = Module.finrank ℤ B := by
  have hle := LinearMap.range_le_ker_iff.mpr h
  have h₁ := (f.range.comap g.ker.subtype).finrank_quotient_add_finrank
  have h₂ := g.ker.finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h₁
  rw [g.quotKerEquivRange.finrank_eq] at h₂
  omega

private theorem alternating_boundary_sum (r : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (r k + r (k + 1))) =
      r 0 - (-1 : ℤ) ^ m * r m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private theorem euler_rank_sum {V : Type} [LinearOrder V] (X : Finset (Finset V)) (N : ℕ)
    (hN : ∀ s ∈ X, s.card ≤ N) (h r : ℕ → ℤ) (h₀ : r 0 = 0) (h₁ : r (N + 1) = 0)
    (hcard : ∀ k : ℕ, ((faces X ((k : ℤ) - 1)).card : ℤ) = h k + (r k + r (k + 1))) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * h k) := by
  have hm : ∀ s ∈ X, s.card ∈ Finset.range (N + 1) :=
    fun s hs => Finset.mem_range.mpr (by have := hN s hs; omega)
  have hsum : (∑ s ∈ X, (-1 : ℤ) ^ s.card) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * ((faces X ((k : ℤ) - 1)).card : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to' hm (fun k => (-1 : ℤ) ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hf : X.filter (fun s => s.card = k) = faces X ((k : ℤ) - 1) := by
      unfold faces
      apply Finset.filter_congr
      intro s _
      omega
    rw [hf]
  have hadd :
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (h k + (r k + r (k + 1)))) =
        (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * h k) +
          ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (r k + r (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  calc
    LCTRE.rchi X = -(∑ s ∈ X, (-1 : ℤ) ^ s.card) := by
      simp [LCTRE.rchi, Finset.sum_neg_distrib]
    _ = _ := by
      rw [hsum]
      simp_rw [hcard]
      rw [hadd, alternating_boundary_sum, h₀, h₁, mul_zero, sub_zero, add_zero]

private theorem no_faces_above {V : Type} [LinearOrder V] (X : Finset (Finset V)) (N : ℕ)
    (hN : ∀ s ∈ X, s.card ≤ N) : IsEmpty (faces X (N : ℤ)) := by
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  obtain ⟨hX, hc⟩ := (F1.Sphere.mem_faces X (N : ℤ) s).mp hs
  have := hN s hX
  omega

private theorem euler_homology {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (N : ℕ) (hN : ∀ s ∈ X, s.card ≤ N) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * (Module.finrank ℤ (homology X ((k : ℤ) - 1)) : ℤ)) := by
  let r (k : ℕ) : ℤ := Module.finrank ℤ (bd X ((k : ℤ) - 1) ((k : ℤ) - 2)).range
  let : IsEmpty (faces X (-2)) := F1.Sphere.isEmpty_faces_of_lt X (-2) (by norm_num)
  let : IsEmpty (faces X (N : ℤ)) := no_faces_above X N hN
  have h₀ : r 0 = 0 := by
    have hzero : bd X (-1) (-2) = 0 := Subsingleton.elim _ _
    change (Module.finrank ℤ (bd X (-1) (-2)).range : ℤ) = 0
    simp [hzero]
  have h₁ : r (N + 1) = 0 := by
    dsimp only [r]
    rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega]
    have hzero : bd X (N : ℤ) (((N + 1 : ℕ) : ℤ) - 2) = 0 := Subsingleton.elim _ _
    rw [hzero]
    simp
  refine euler_rank_sum X N hN _ r h₀ h₁ (fun k => ?_)
  let n : ℤ := (k : ℤ) - 1
  have hzero : (bd X n (n - 1)).comp (bd X (n + 1) n) = 0 :=
    LinearMap.ext fun x => F8.BR.bdBd X hX.2 (n + 1) n (n - 1) x
  have h := rank_middle _ _ hzero
  have hchain : Module.finrank ℤ (Chains X n) = (faces X n).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [hchain] at h
  dsimp only [r]
  rw [show (k : ℤ) - 2 = n - 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 1 = n + 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 2 = n by dsimp [n]; omega]
  change ((faces X n).card : ℤ) = (Module.finrank ℤ (homology X n) : ℤ) +
    ((Module.finrank ℤ (bd X n (n - 1)).range : ℤ) +
      (Module.finrank ℤ (bd X (n + 1) n).range : ℤ))
  change Module.finrank ℤ (homology X n) +
    (Module.finrank ℤ (bd X (n + 1) n).range + Module.finrank ℤ (bd X n (n - 1)).range) =
    (faces X n).card at h
  omega

private theorem euler_cohomology {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (N : ℕ) (hN : ∀ s ∈ X, s.card ≤ N) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * (Module.finrank ℤ (cohomology X ((k : ℤ) - 1)) : ℤ)) := by
  let r (k : ℕ) : ℤ := Module.finrank ℤ (cobd X ((k : ℤ) - 2) ((k : ℤ) - 1)).range
  let : IsEmpty (faces X (-2)) := F1.Sphere.isEmpty_faces_of_lt X (-2) (by norm_num)
  let : IsEmpty (faces X (N : ℤ)) := no_faces_above X N hN
  have h₀ : r 0 = 0 := by
    have hzero : cobd X (-2) (-1) = 0 := Subsingleton.elim _ _
    change (Module.finrank ℤ (cobd X (-2) (-1)).range : ℤ) = 0
    simp [hzero]
  have h₁ : r (N + 1) = 0 := by
    dsimp only [r]
    rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega]
    have hzero : cobd X (((N + 1 : ℕ) : ℤ) - 2) (N : ℤ) = 0 := Subsingleton.elim _ _
    rw [hzero]
    simp
  refine euler_rank_sum X N hN _ r h₀ h₁ (fun k => ?_)
  let n : ℤ := (k : ℤ) - 1
  have hzero : (cobd X n (n + 1)).comp (cobd X (n - 1) n) = 0 := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (bd X n (n - 1) (bd X (n + 1) n x)) = 0
    rw [F8.BR.bdBd X hX.2, map_zero]
  have h := rank_middle _ _ hzero
  have hchain : Module.finrank ℤ (Cochains X n) = (faces X n).card := by
    rw [(LinearEquiv.piRing ℤ ℤ (faces X n) ℤ).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [hchain] at h
  dsimp only [r]
  rw [show (k : ℤ) - 2 = n - 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 1 = n + 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 2 = n by dsimp [n]; omega]
  change ((faces X n).card : ℤ) = (Module.finrank ℤ (cohomology X n) : ℤ) +
    ((Module.finrank ℤ (cobd X (n - 1) n).range : ℤ) +
      (Module.finrank ℤ (cobd X n (n + 1)).range : ℤ))
  change Module.finrank ℤ (cohomology X n) +
    (Module.finrank ℤ (cobd X (n - 1) n).range + Module.finrank ℤ (cobd X n (n + 1)).range) =
    (faces X n).card at h
  omega

private theorem euler_duality {V W : Type} [LinearOrder V] [LinearOrder W]
    (X : Finset (Finset V)) (Y : Finset (Finset W)) (hX : IsComplex X) (hY : IsComplex Y)
    (N : ℕ) (hNX : ∀ s ∈ X, s.card ≤ N) (hNY : ∀ s ∈ Y, s.card ≤ N)
    (hdual : ∀ i : ℤ, Nonempty (homology X i ≃ₗ[ℤ] cohomology Y ((N : ℤ) - 2 - i))) :
    LCTRE.rchi X = (-1 : ℤ) ^ N * LCTRE.rchi Y := by
  let H (k : ℕ) : ℤ := Module.finrank ℤ (homology X ((k : ℤ) - 1))
  let C (k : ℕ) : ℤ := Module.finrank ℤ (cohomology Y ((k : ℤ) - 1))
  have hsum : (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * H k) =
      (-1 : ℤ) ^ N * (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * C k) := by
    calc
      _ = ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ N * ((-1 : ℤ) ^ (N - k) * C (N - k)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : k ≤ N := by have := Finset.mem_range.mp hk; omega
        have hC : H k = C (N - k) := by
          obtain ⟨e⟩ := hdual ((k : ℤ) - 1)
          have hdeg : (N : ℤ) - 2 - ((k : ℤ) - 1) = ((N - k : ℕ) : ℤ) - 1 := by
            rw [Nat.cast_sub hle]
            ring
          rw [hdeg] at e
          exact congrArg (fun n : ℕ => (n : ℤ)) e.finrank_eq
        have hsign : (-1 : ℤ) ^ N * (-1 : ℤ) ^ (N - k) = (-1 : ℤ) ^ k := by
          have hsplit : N = k + (N - k) := by omega
          conv_lhs => lhs; rw [hsplit, pow_add]
          rw [mul_assoc, ← mul_pow]
          norm_num
        rw [hC, ← mul_assoc, hsign]
      _ = _ := by
        rw [Finset.mul_sum]
        simpa only [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun k => (-1 : ℤ) ^ N * ((-1 : ℤ) ^ k * C k)) (N + 1))
  rw [euler_homology X hX N hNX, euler_cohomology Y hY N hNY]
  change -(∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * H k) =
    (-1 : ℤ) ^ N * -(∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * C k)
  rw [hsum, mul_neg]

private theorem nf_eq_abs (Q : CoxFactor) (F : Refl) (w : Q.G) :
    SG3N.NF Q F w = |(LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℚ)| := by
  calc
    SG3N.NF Q F w = |SG3N.NF Q F w| := (abs_of_nonneg (SG3N.unitProof_SG3N.2 Q F w)).symm
    _ = _ := by
      rw [SG3N.NF, abs_mul]
      let a := LTJ.sg (SG3N.rJ Q F w - 1)
      have hs : a * a = 1 := HXLTJAux.sg_sq _
      have ha : |a| = 1 := by
        nlinarith [sq_abs a, abs_nonneg a]
      rw [show |LTJ.sg (SG3N.rJ Q F w - 1)| = 1 from ha, one_mul]

end HXP5C511JAux

theorem P5C511J.unitProof_P5C511J : P5C511J.UNIT_P5C511J := by
  constructor
  · exact HXP5C511JAux.opposition
  · intro prem Q w w0 ι hι hw0 hNo order
    let : Fintype Q.B := Q.instFintype
    let : DecidableEq Q.B := Q.instDecEq
    let : Group Q.G := Q.instGroup
    let : Finite Q.G := Q.instFinite
    let : LinearOrder (F16.CPFVtx Q.B) := F16.CPFVtx.linearOrder Q.B
    let : LinearOrder (F16.AtomOf (F16.CPFVtx Q.B)) := F16.AtomOf.linearOrder _
    let : LinearOrder (F16.AtomOf (F2.CoxVertex Q.cs)) := F16.AtomOf.linearOrder _
    obtain ⟨ω, hω'⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
    have hω := (HXP5C511JAux.fundW_iff Q ω).mpr hω'
    obtain ⟨hι₂, hlin⟩ := HXP5C511JAux.twisted_action Q w w0 ι hι hw0 ω hω
    have hdim := HXP5C511JAux.fixDim_eq Q w w0 ι hlin
    let Δ := P5C511J.SigNeg Q w w0 ι hι
    let d := P5C511C.fixDim Q.cs (w * w0) ι
    let K (F : F16.Refl) := F16.Kfw Q.cs Q.chi F w
    let A (F : F16.Refl) := P5C511J.atomsC Q w w0 ι hι (P5C511J.colD Q F)
    let Y (F : F16.Refl) := F1.induced Δ (A F)
    have hIso (F : F16.Refl) : F16.SimpIso (K F) (Y F) :=
      F16.Glue.simpIso_trans _ _ _ (prem Q F w hNo ω hω)
        (HXP5C511JAux.slice_iso Q w w0 ι hι ω hω hNo hι₂ hlin (P5C511J.colD Q F))
    obtain ⟨hdis, hcov⟩ := HXP5C511JAux.colour_partition Q w w0 ι hι
      (HXP5C511JAux.singleton_atoms Q w w0 ι hι ω hω hNo hι₂ hlin)
    have hsphere : F1.IsHomologySphere Δ (d - 1) :=
      F75.fixedFan_isHomologySphere Q.cs (w * w0) ι hι
    have hComplex (F : F16.Refl) : F1.IsComplex (K F) :=
      (F16.Glue.simpIso_isComplex _ _ (hIso F)).mpr
        (F1.Sphere.isComplex_induced Δ (A F) hsphere.1)
    have hbound (F : F16.Refl) (s : Finset (F16.AtomOf (F16.CPFVtx Q.B))) (hs : s ∈ K F) :
        (s.card : ℤ) ≤ d := by
      obtain ⟨e, he⟩ := (F16.Glue.simpIso_iff_F11 _ _).mp (hIso F)
      obtain ⟨ht, hc⟩ := (F11.Iso.faces_onto_of_map _ _ e he).1 s hs
      have hb := F1.Sphere.sphere_card_le Δ (d - 1) hsphere _ (Finset.mem_filter.mp ht).1
      omega
    refine ⟨hdim, hIso, hdis, hcov, ?_, ?_⟩
    · intro hd
      have hdual (i : ℤ) : Nonempty (F1.homology (K F16.Refl.S) i ≃ₗ[ℤ]
          F1.cohomology (K F16.Refl.SR) (d - 2 - i)) := by
        obtain ⟨e₁⟩ := (F16.Glue.simpIso_homIso _ _ (hIso F16.Refl.S)).2 i
        obtain ⟨e₂⟩ := P5C511C.unitProof_P5C511C.2.2 Q.B Q.G Q.M Q.cs (w * w0) ι hι
          hd (A F16.Refl.S) (A F16.Refl.SR) hdis hcov i
        obtain ⟨e₃⟩ := HXP5C511JAux.cohomology_of_simpIso (hIso F16.Refl.SR) (d - 2 - i)
        exact ⟨e₁.trans (e₂.trans e₃.symm)⟩
      have hto : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
      have hbound' (F : F16.Refl) (s) (hs : s ∈ K F) : s.card ≤ d.toNat := by
        have := hbound F s hs
        omega
      have hχ := HXP5C511JAux.euler_duality _ _ (hComplex F16.Refl.S) (hComplex F16.Refl.SR)
        d.toNat (hbound' F16.Refl.S) (hbound' F16.Refl.SR) (fun i => by rw [hto]; exact hdual i)
      refine ⟨hsphere, hdual, hχ, ?_⟩
      have hrat : (LCTRE.rchi (K F16.Refl.S) : ℚ) =
          (-1 : ℚ) ^ d.toNat * (LCTRE.rchi (K F16.Refl.SR) : ℚ) := by
        exact_mod_cast hχ
      rw [HXP5C511JAux.nf_eq_abs, HXP5C511JAux.nf_eq_abs, hrat, abs_mul, abs_pow]
      simp [K]
    · intro hd F
      apply Finset.ext
      intro s
      rw [Finset.mem_singleton]
      constructor
      · intro hs
        have := hbound F s hs
        exact Finset.card_eq_zero.mp (by omega)
      · rintro rfl
        exact (hComplex F).1
