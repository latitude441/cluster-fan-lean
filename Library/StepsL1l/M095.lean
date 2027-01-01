/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Library.Base016.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Library.Base016.Glue
public import Library.Base018.OptApi
public import Library.Base043.Main
public import Library.Base044.MainOpt
public import Mathlib.Tactic
public import Library.StepsL1l.M094

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- flagC_isComplex, isoOn_iff, IsoOn.simpIso, IsoOn.isCM_iff, atomIso, fx_facts, tmap_mapsTo, CpfModel.simpIso, conj,
-- isCM_conj, irr_reindex, topCore, cmStd_of_reps, bicolouring_ext, twoCol, cmStd_of_swap. Use them; do not edit them.

namespace UCore

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## Rule-table complexes -/

section Flag

/-- Membership in the flag complex of a rule table, unfolded. -/
theorem mem_flagC_iff {X : Type*} [DecidableEq X] {vs : Finset X} {adj : X → X → Bool} {σ : Finset X} :
    σ ∈ flagC vs adj ↔ σ ⊆ vs ∧ ∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → adj x x' = true := by
  unfold flagC
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- The flag complex of a rule table is a complex. -/
theorem flagC_isComplex {X : Type*} [LinearOrder X] [DecidableEq X] (vs : Finset X) (adj : X → X → Bool) :
    IsComplex (flagC vs adj) := by
  refine ⟨mem_flagC_iff.2 ⟨Finset.empty_subset _, fun x hx => absurd hx (by simp)⟩, ?_⟩
  intro s hs t hts
  obtain ⟨h1, h2⟩ := mem_flagC_iff.1 hs
  exact mem_flagC_iff.2 ⟨hts.trans h1, fun x hx x' hx' hne => h2 x (hts hx) x' (hts hx') hne⟩

/-- Every valid vertex of a rule table is a vertex of its flag complex. -/
theorem singleton_mem_flagC {X : Type*} [DecidableEq X] {vs : Finset X} (adj : X → X → Bool) {x : X}
    (hx : x ∈ vs) : ({x} : Finset X) ∈ flagC vs adj := by
  refine mem_flagC_iff.2 ⟨Finset.singleton_subset_iff.2 hx, ?_⟩
  intro a ha b hb hne
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hne

end Flag

/-! ## Isomorphisms by vertex maps -/

/-- `IsoOn` as the conjunction of its three clauses (the form in which the model statements of the families are
written). -/
theorem isoOn_iff {V V' : Type*} [DecidableEq V'] (X : Finset (Finset V)) (Y : Finset (Finset V'))
    (A : Finset V) (A' : Finset V') (φ : V → V') (ψ : V' → V) :
    IsoOn X Y A A' φ ψ ↔ (∀ a ∈ A, φ a ∈ A' ∧ ψ (φ a) = a) ∧ (∀ x ∈ A', ψ x ∈ A ∧ φ (ψ x) = x) ∧
      ∀ s : Finset V, s ⊆ A → (s ∈ X ↔ s.image φ ∈ Y) :=
  ⟨fun h => ⟨h.fwd, h.bwd, h.face⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

section Iso

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

/-- An isomorphism by a pair of vertex maps on the vertex sets is a simplicial isomorphism. -/
theorem IsoOn.simpIso {X : Finset (Finset V)} {Y : Finset (Finset V')} {φ : V → V'} {ψ : V' → V}
    (h : IsoOn X Y (verts X) (verts Y) φ ψ) (hX : ∀ s ∈ X, s ⊆ verts X) (hY : ∀ t ∈ Y, t ⊆ verts Y) :
    SimpIso X Y := by
  refine F18.JoinApi.simpIso_of_bijOn X Y hX hY φ (fun v hv => (h.fwd v hv).1) ?_ ?_
    (fun s hs => h.face s hs)
  · intro v hv v' hv' hvv'
    rw [← (h.fwd v hv).2, hvv', (h.fwd v' hv').2]
  · intro w hw
    exact ⟨ψ w, (h.bwd w hw).1, (h.bwd w hw).2⟩

/-- Cohen-Macaulayness transfers along an isomorphism by a pair of vertex maps (complexes). -/
theorem IsoOn.isCM_iff {X : Finset (Finset V)} {Y : Finset (Finset V')} {φ : V → V'} {ψ : V' → V}
    (h : IsoOn X Y (verts X) (verts Y) φ ψ) (hX : IsComplex X) (hY : IsComplex Y) : IsCM X ↔ IsCM Y :=
  F16.Glue.simpIso_isCM X Y
    (h.simpIso (F18.JoinApi.face_subset_verts X hX) (F18.JoinApi.face_subset_verts Y hY))

end Iso

/-! ## The atom model -/

section Atom

theorem atomIso : ATOMISO := by
  intro V X _ _ Y T Q atm _hY hQ h
  have hQv : ∀ σ ∈ Q, σ ⊆ verts Q := F18.JoinApi.face_subset_verts Q hQ
  -- the block of a vertex is a `T`-fixed face
  have hfix : ∀ x ∈ verts Q, atm x ∈ Y ∧ (atm x).image T = atm x := by
    intro x hx
    have hx1 : ({x} : Finset X) ∈ Q := (F18.JoinApi.mem_verts_iff Q x).1 hx
    have h2 := (h.face {x} (Finset.singleton_subset_iff.2 hx)).1 hx1
    rw [Finset.singleton_biUnion] at h2
    exact h2
  -- the block of a vertex is an atom
  have hatom : ∀ x ∈ verts Q, atm x ∈ atoms Y T := by
    intro x hx
    refine F16.OrbitApi.mem_atoms_iff.2 ⟨(hfix x hx).1, h.nonempty x hx, (hfix x hx).2, ?_⟩
    intro t htY hts htne htT
    obtain ⟨σ, hσ, rfl⟩ := h.cover t htY htT
    have hσx : ∀ y ∈ σ, y = x := by
      intro y hy
      by_contra hne
      have hyv : y ∈ verts Q := hQv σ hσ hy
      obtain ⟨z, hz⟩ := h.nonempty y hyv
      exact Finset.disjoint_left.1 (h.disjoint y hyv x hx hne) hz
        (hts (Finset.mem_biUnion.2 ⟨y, hy, hz⟩))
    obtain ⟨z, hz⟩ := htne
    obtain ⟨y, hy, -⟩ := Finset.mem_biUnion.1 hz
    have hσeq : σ = {x} := by
      ext y'
      rw [Finset.mem_singleton]
      exact ⟨fun hy' => hσx y' hy', fun hy' => by rw [hy', ← hσx y hy]; exact hy⟩
    rw [hσeq, Finset.singleton_biUnion]
  refine F18.JoinApi.simpIso_of_bijOn Q (orbitC Y T) hQv (F18.JoinApi.orbitC_face_subset Y T)
    (fun x => (⟨atm x⟩ : AtomOf V)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [F18.JoinApi.mem_verts_orbitC_iff]
    exact hatom x hx
  · intro x hx x' hx' hxx'
    have hval : atm x = atm x' := congrArg AtomOf.val hxx'
    by_contra hne
    obtain ⟨z, hz⟩ := h.nonempty x hx
    exact Finset.disjoint_left.1 (h.disjoint x hx x' hx' hne) hz (hval ▸ hz)
  · intro a ha
    rw [F18.JoinApi.mem_verts_orbitC_iff] at ha
    obtain ⟨haY, hane, haT, hamin⟩ := F16.OrbitApi.mem_atoms_iff.1 ha
    obtain ⟨σ, hσ, hσa⟩ := h.cover a.val haY haT
    obtain ⟨z, hz⟩ := hane
    rw [hσa] at hz
    obtain ⟨y, hy, -⟩ := Finset.mem_biUnion.1 hz
    have hyv : y ∈ verts Q := hQv σ hσ hy
    have hsub : atm y ⊆ a.val := by
      rw [hσa]
      exact Finset.subset_biUnion_of_mem atm hy
    have hya : atm y = a.val := hamin (atm y) (hfix y hyv).1 hsub (h.nonempty y hyv) (hfix y hyv).2
    refine ⟨y, hyv, ?_⟩
    cases a
    exact congrArg AtomOf.mk hya
  · intro σ hσ
    rw [F16.OrbitApi.mem_orbitC_iff]
    have himg : (σ.image (fun x => (⟨atm x⟩ : AtomOf V))).biUnion AtomOf.val = σ.biUnion atm :=
      Finset.image_biUnion
    rw [himg]
    constructor
    · intro hq
      refine ⟨?_, ((h.face σ hσ).1 hq).1⟩
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_map.2 ⟨atm x, hatom x (hσ hx), rfl⟩
    · rintro ⟨-, hu⟩
      refine (h.face σ hσ).2 ⟨hu, ?_⟩
      rw [Finset.biUnion_image]
      exact Finset.biUnion_congr rfl (fun x hx => (hfix x (hσ hx)).2)

end Atom

/-! ## The transforms on the members `K(F, w)` -/

section Members

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem fx_facts (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) :
    F18.IsSimpAut (cpf cs χ) (Fx χ F) ∧
      ∀ u : W, ∀ v ∈ verts (cpf cs χ), Fx χ F (act cs u v) = act cs u (Fx χ F v) := by
  obtain ⟨hsa, hcomm, -⟩ := F44.jvtgt { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr } F
  exact ⟨hsa, hcomm⟩

/-- `F ∘ w` maps vertices of `CPF(W)` to vertices. -/
theorem tmap_mapsTo (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (w : W) :
    Set.MapsTo (Tmap χ F w) (verts (cpf cs χ) : Set (CPFVtx B)) (verts (cpf cs χ) : Set (CPFVtx B)) :=
  fun _ hv => (fx_facts cs hirr χ F).1.1.mapsTo ((F18.OptApi.isSimpAut_act cs χ w).1.mapsTo hv)

theorem CpfModel.simpIso {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hirr : IsIrreducible M) {V' : Type}
    [LinearOrder V'] {Y' : Finset (Finset V')} {Ψ : CPFVtx B → V'} (h : CpfModel cs χ Y' Ψ) (F : Refl) (w : W)
    (g' : V' → V') (hg : ModelsT cs χ Ψ F w g') : SimpIso (Kfw cs χ F w) (orbitC Y' g') :=
  F43.orbitC_transport (cpf cs χ) Y' (Tmap χ F w) g' Ψ (F16.CpfApi.cpf_isComplex cs χ) h.complex
    (tmap_mapsTo cs hirr χ F w) h.bij h.face hg

theorem conj : CONJ := by
  intro B W _ _ M _ _ cs hirr χ F w u
  have hcomm := (fx_facts cs hirr χ F).2
  have hact := fun g : W => F18.OptApi.isSimpAut_act cs χ g
  refine F43.orbitC_transport (cpf cs χ) (cpf cs χ) (Tmap χ F w) (Tmap χ F (u * w * u⁻¹)) (act cs u)
    (F16.CpfApi.cpf_isComplex cs χ) (F16.CpfApi.cpf_isComplex cs χ) (tmap_mapsTo cs hirr χ F w)
    (hact u).1 (hact u).2 ?_
  intro v hv
  have hwv : act cs w v ∈ verts (cpf cs χ) := (hact w).1.mapsTo hv
  calc act cs u (Fx χ F (act cs w v)) = Fx χ F (act cs u (act cs w v)) := (hcomm u _ hwv).symm
    _ = Fx χ F (act cs (u * w) v) := by rw [F18.OptApi.act_act]
    _ = Fx χ F (act cs (u * w * u⁻¹ * u) v) := by rw [inv_mul_cancel_right]
    _ = Fx χ F (act cs (u * w * u⁻¹) (act cs u v)) := by rw [F18.OptApi.act_act]

/-- Cohen-Macaulayness of `K(F, w)` depends only on the conjugacy class of `w`. -/
theorem isCM_conj (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (w u : W) :
    IsCM (Kfw cs χ F (u * w * u⁻¹)) ↔ IsCM (Kfw cs χ F w) :=
  (F16.Glue.simpIso_isCM _ _ (conj B W M cs hirr χ F w u)).symm

end Members

/-! ## The end theorem on core objects -/

section Top

/-- Relabelling keeps irreducibility. -/
theorem irr_reindex {B B' : Type} (M : CoxeterMatrix B) (e : B ≃ B') (h : IsIrreducible M) :
    IsIrreducible (CoxeterMatrix.reindex e M) := by
  obtain ⟨⟨b⟩, hc⟩ := h
  refine ⟨⟨e b⟩, ?_⟩
  let f : coxeterGraph M →g coxeterGraph (CoxeterMatrix.reindex e M) :=
    { toFun := e
      map_rel' := by
        intro a b hab
        unfold coxeterGraph at hab ⊢
        rw [SimpleGraph.fromRel_adj] at hab ⊢
        refine ⟨fun hne => hab.1 (e.injective hne), ?_⟩
        simpa [CoxeterMatrix.reindex_apply] using hab.2 }
  exact hc.map f e.surjective

theorem topCore : TOPCORE := by
  intro hC hR hT B W _ _ M _ _ cs hirr χ F w
  obtain ⟨T, e, hv, he⟩ := hC B W M cs hirr
  have h1 : IsCM (Kfw (cs.reindex e) (reindexCol χ e) F w) :=
    hT T hv W (CoxeterMatrix.reindex e M) (cs.reindex e) he (irr_reindex M e hirr) (reindexCol χ e) F w
  exact (F16.Glue.simpIso_isCM _ _ (hR B (Fin T.rank) W M cs e hirr χ F w)).2 h1

/-- a family statement follows from one colouring `χ₀` of each system and, for every `w`, one
conjugate of `w`. -/
theorem cmStd_of_reps (hS : COLSWAP) (h2 : TWOCOL) (T : TypeName)
    (h : ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin T.rank)) (cs : CoxeterSystem M W),
      HasEntries T M → IsIrreducible M →
        ∃ χ₀ : Bicolouring cs, ∀ (F : Refl) (w : W), ∃ u : W, IsCM (Kfw cs χ₀ F (u * w * u⁻¹))) :
    CMStd T := by
  intro W _ _ M cs hE hirr χ F w
  obtain ⟨χ₀, h0⟩ := h W M cs hE hirr
  have key : ∀ (F : Refl) (w : W), IsCM (Kfw cs χ₀ F w) := by
    intro F w
    obtain ⟨u, hu⟩ := h0 F w
    exact (isCM_conj cs hirr χ₀ F w u).1 hu
  rcases h2 (Fin T.rank) W M cs hirr χ₀ χ with rfl | rfl
  · exact key F w
  · exact (F16.Glue.simpIso_isCM _ _ (hS (Fin T.rank) W M cs hirr χ₀ F w)).2 (key (swapRefl F) w)

end Top

/-! ## The two colourings -/

section TwoCol

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Two bicolourings with the same colours are equal. -/
theorem bicolouring_ext {cs : CoxeterSystem M W} {χ χ' : Bicolouring cs}
    (h : ∀ i, χ.colour i = χ'.colour i) : χ = χ' := by
  cases χ with
  | mk c p =>
    cases χ' with
    | mk c' p' =>
      have hc : c = c' := funext h
      subst hc
      rfl

theorem bool_flip {a b a' b' : Bool} (h : a ≠ b) (h' : a' ≠ b') : (a' = a ↔ b' = b) := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all

theorem twoCol : TWOCOL := by
  intro B W _ _ M _ _ cs hirr χ χ'
  obtain ⟨⟨i0⟩, hconn⟩ := hirr
  have hedge : ∀ ψ : Bicolouring cs, ∀ i j, (coxeterGraph M).Adj i j → ψ.colour i ≠ ψ.colour j := by
    intro ψ i j hadj hc
    unfold coxeterGraph at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    obtain ⟨hne, h | h⟩ := hadj
    · exact h (F16.Glue.coxeterMatrix_eq_two_of_colour_eq ψ hne hc)
    · exact h (F16.Glue.coxeterMatrix_eq_two_of_colour_eq ψ hne.symm hc.symm)
  have hwalk : ∀ i j, (coxeterGraph M).Reachable i j →
      ((χ'.colour i = χ.colour i) ↔ (χ'.colour j = χ.colour j)) := by
    intro i j hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact Iff.rfl
    | @cons u v w hadj _ ih => exact (bool_flip (hedge χ u v hadj) (hedge χ' u v hadj)).trans ih
  by_cases h0 : χ'.colour i0 = χ.colour i0
  · left
    exact bicolouring_ext fun i => (hwalk i0 i (hconn.preconnected i0 i)).1 h0
  · right
    refine bicolouring_ext fun i => ?_
    have hi : χ'.colour i ≠ χ.colour i := mt (hwalk i0 i (hconn.preconnected i0 i)).2 h0
    show χ'.colour i = !χ.colour i
    revert hi
    cases χ'.colour i <;> cases χ.colour i <;> simp

/-- the family statement of `T` follows from the
colour swap law and, for one colouring, one representative of every conjugacy class. -/
theorem cmStd_of_swap (hS : COLSWAP) (T : TypeName)
    (h : ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin T.rank)) (cs : CoxeterSystem M W),
      HasEntries T M → IsIrreducible M →
        ∃ χ₀ : Bicolouring cs, ∀ (F : Refl) (w : W), ∃ u : W, IsCM (Kfw cs χ₀ F (u * w * u⁻¹))) :
    CMStd T :=
  cmStd_of_reps hS twoCol T h

end TwoCol

end UCore

namespace ATOMISOAux

end ATOMISOAux

theorem unitProof_ATOMISO : UCore.ATOMISO := by
  exact UCore.atomIso
