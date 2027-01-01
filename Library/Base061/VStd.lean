/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base061.LinkTr
public import Library.Base016.Main
public import Library.Base016.MainOpt
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base049.Main
public import Library.Base049.MainOpt
public import Library.Base058.Main
public import Library.Base053.Shared
public import Library.Base053.EmbApi
public import Library.Base053.PresApi
public import Library.Base053.WtApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace VStd

/-- Composing a link isomorphism `φ : X → Y` with the inverse of a vertex bijection `ι1 : Z → Y` (faces iff) gives a
vertex bijection `X → Z` with faces iff (any complexes). -/
theorem comp_link {V V1 V2 : Type*} [LinearOrder V] [LinearOrder V1] [LinearOrder V2] [DecidableEq V2]
    [Nonempty V2] (X : Finset (Finset V)) (Y : Finset (Finset V1)) (Z : Finset (Finset V2)) (φ : V → V1)
    (ι1 : V2 → V1) (hφ : Set.BijOn φ ↑(verts X) ↑(verts Y)) (hφf : ∀ t ⊆ verts X, t ∈ X ↔ t.image φ ∈ Y)
    (hι : Set.BijOn ι1 ↑(verts Z) ↑(verts Y)) (hιf : ∀ t ⊆ verts Z, t ∈ Z ↔ t.image ι1 ∈ Y) :
    Set.BijOn (Function.invFunOn ι1 ↑(verts Z) ∘ φ) ↑(verts X) ↑(verts Z) ∧
      ∀ t ⊆ verts X, t ∈ X ↔ t.image (Function.invFunOn ι1 ↑(verts Z) ∘ φ) ∈ Z := by
  have hinvOn := hι.invOn_invFunOn
  have hinv : Set.BijOn (Function.invFunOn ι1 ↑(verts Z)) ↑(verts Y) ↑(verts Z) := hι.symm hinvOn.symm
  refine ⟨hinv.comp hφ, fun t ht => ?_⟩
  have hu : t.image φ ⊆ verts Y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact hφ.mapsTo (ht hx)
  have hs : (t.image φ).image (Function.invFunOn ι1 ↑(verts Z)) ⊆ verts Z := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
    exact hinv.mapsTo (hu hy)
  have hback : ((t.image φ).image (Function.invFunOn ι1 ↑(verts Z))).image ι1 = t.image φ := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := t.image φ)]
    apply Finset.image_congr
    intro y hy
    exact hinvOn.2 (hu hy)
  rw [hφf t ht, ← hback, ← hιf _ hs, Finset.image_image]

/-- Equivariance through the inverse of a vertex bijection: if `φ ∘ a = a1 ∘ φ` on `SX`, `ι1 ∘ a2 = a1 ∘ ι1` on `SZ`,
`φ` maps `SX` into `SY`, `ι1` is a bijection `SZ → SY` and `a2` maps `SZ` into itself, then
`ι1⁻¹ ∘ φ ∘ a = a2 ∘ ι1⁻¹ ∘ φ` on `SX`. -/
theorem comp_equiv {V V1 V2 : Type*} [Nonempty V2] (SX : Set V) (SY : Set V1) (SZ : Set V2) (φ : V → V1)
    (ι1 : V2 → V1) (hφ : Set.MapsTo φ SX SY) (hι : Set.BijOn ι1 SZ SY) (a : V → V) (a1 : V1 → V1) (a2 : V2 → V2)
    (hφa : ∀ x ∈ SX, φ (a x) = a1 (φ x)) (hιa : ∀ p ∈ SZ, ι1 (a2 p) = a1 (ι1 p))
    (ha2 : ∀ p ∈ SZ, a2 p ∈ SZ) :
    ∀ x ∈ SX, Function.invFunOn ι1 SZ (φ (a x)) = a2 (Function.invFunOn ι1 SZ (φ x)) := by
  intro x hx
  have hy : φ x ∈ SY := hφ hx
  have hpZ : Function.invFunOn ι1 SZ (φ x) ∈ SZ := hι.surjOn.mapsTo_invFunOn hy
  have hιp : ι1 (Function.invFunOn ι1 SZ (φ x)) = φ x := Function.invFunOn_eq (hι.surjOn hy)
  generalize Function.invFunOn ι1 SZ (φ x) = p at hpZ hιp ⊢
  rw [hφa x hx, ← hιp, ← hιa _ hpZ]
  exact hι.injOn.leftInvOn_invFunOn (ha2 _ hpZ)

/-- A presentation of rank `0` has no factor (every factor's index set is nonempty, `IsIrreducible`), so its vertex
type `PVtx pres` is empty. -/
theorem isEmpty_pvtx_of_rankP_eq_zero {B W : Type} [Group W] (pres : ParaPres B W) (h : rankP pres = 0) :
    IsEmpty (PVtx pres) := by
  refine ⟨fun x => ?_⟩
  have hne : Nonempty (pres.Q (ofLex x).1).B := (pres.Q (ofLex x).1).irr.1
  have hpos : 0 < Fintype.card (pres.Q (ofLex x).1).B := Fintype.card_pos
  have hle : Fintype.card (pres.Q (ofLex x).1).B ≤ rankP pres := by
    unfold rankP
    exact Finset.single_le_sum (f := fun j => Fintype.card (pres.Q j).B) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  omega

/-- the rank count forces `rankP pres = 0`, so `PVtx pres` is empty
(`isEmpty_pvtx_of_rankP_eq_zero`), and no map `Ψ : -/
theorem not_vlink_concl_of_card_eq_one (Q : CoxFactor) (v : CPFVtx Q.B) (h1 : Fintype.card Q.B = 1) :
    ¬ ∃ (pres : ParaPres Q.B Q.G) (Ψ : CPFVtx Q.B → PVtx pres),
      IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      Set.BijOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) ↑(verts (cpfP pres)) ∧
      (∀ t ⊆ verts (link (cpf Q.cs Q.chi) {v}), t ∈ link (cpf Q.cs Q.chi) {v} ↔ t.image Ψ ∈ cpfP pres) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v}),
        Ψ (act Q.cs (pelt pres g) x) = pact pres g (Ψ x) := by
  rintro ⟨pres, Ψ, -, hrk, -⟩
  have h0 : rankP pres = 0 := by omega
  exact (isEmpty_pvtx_of_rankP_eq_zero pres h0).false (Ψ v)

/-- the route of the module doc. -/
theorem vlink_std_of_two_le (Q : CoxFactor) (l : Q.B) (v : CPFVtx Q.B)
    (hv : v = ⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩) (h2 : 2 ≤ Fintype.card Q.B) :
    ∃ (pres : ParaPres Q.B Q.G) (Ψ : CPFVtx Q.B → PVtx pres),
      IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      Set.BijOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) ↑(verts (cpfP pres)) ∧
      (∀ t ⊆ verts (link (cpf Q.cs Q.chi) {v}), t ∈ link (cpf Q.cs Q.chi) {v} ↔ t.image Ψ ∈ cpfP pres) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v}),
        Ψ (act Q.cs (pelt pres g) x) = pact pres g (Ψ x) := by
  subst hv
  -- the complement `C = S - {l}` and the parabolic `W_C` as its own Coxeter system
  obtain ⟨C, hC⟩ : ∃ C : Finset Q.B, C = Finset.univ.erase l := ⟨_, rfl⟩
  have hmemC : ∀ k, k ∈ C ↔ k ≠ l := by
    intro k
    rw [hC, Finset.mem_erase]
    exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ k⟩⟩
  have hcardC : Fintype.card C + 1 = Fintype.card Q.B := by
    rw [Fintype.card_coe, hC, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ]
    have : 0 < Fintype.card Q.B := by omega
    omega
  obtain ⟨G, instG, MC, csC, ι, hMC, hιs, hιinj⟩ := F53.EmbApi.restrict_embed Q.cs C
  have : Finite G := Finite.of_injective ι hιinj
  -- the restricted colouring
  let χC : Bicolouring csC :=
    { colour := fun k => Q.chi.colour k
      comm := fun i j h => by
        show csC.simple i * csC.simple j = csC.simple j * csC.simple i
        apply hιinj
        rw [map_mul, map_mul, hιs, hιs]
        exact (Q.chi.comm i j h).eq }

  have hJ0 : ∀ i ∈ ({l} : Finset Q.B), Q.chi.colour i = Q.chi.colour l := by
    intro i hi
    rw [Finset.mem_singleton.1 hi]
  have hrange : ∀ k, k ∉ ({l} : Finset Q.B) ↔ ∃ k' : C, (k' : Q.B) = k := by
    intro k
    rw [Finset.mem_singleton]
    constructor
    · intro hk
      exact ⟨⟨k, (hmemC k).2 hk⟩, rfl⟩
    · rintro ⟨k', rfl⟩
      exact (hmemC k'.1).1 k'.2
  have hσ : ({l} : Finset Q.B).image (fun i => (⟨-simpleRoot i, xv Q.chi (-simpleRoot i)⟩ : CPFVtx Q.B)) =
      {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)} := Finset.image_singleton _ _
  have hiso := F58.psi_iso Q.cs Q.chi {l} (Q.chi.colour l) hJ0 csC χC Subtype.val Subtype.val_injective hrange
    (fun k k' => hMC k k') (fun k => rfl)
  have hequiv := F58.psi_equiv Q.cs Q.chi {l} (Q.chi.colour l) hJ0 csC χC Subtype.val Subtype.val_injective
    hrange (fun k k' => hMC k k') (fun k => rfl) ι hιs
  have hstabJ0 := F49.stab_sigmaJ0 Q.cs Q.chi {l} (Q.chi.colour l) hJ0
  obtain ⟨z, hz⟩ : ∃ z : Q.G,
      z = if Q.chi.colour l = true then 1 else (List.map Q.cs.simple ({l} : Finset Q.B).toList).prod :=
    ⟨_, rfl⟩
  have hbijψ : Set.BijOn (F58.psiJ0 Q.cs (Subtype.val : C → Q.B) {l} (Q.chi.colour l))
      (verts (link (cpf Q.cs Q.chi) {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)}) : Set (CPFVtx Q.B))
      (verts (cpf csC χC) : Set (CPFVtx C)) := by
    have h := hiso.1
    rwa [hσ] at h
  have hfaceψ : ∀ t ⊆ verts (link (cpf Q.cs Q.chi) {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)}),
      t ∈ link (cpf Q.cs Q.chi) {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)} ↔
        t.image (F58.psiJ0 Q.cs (Subtype.val : C → Q.B) {l} (Q.chi.colour l)) ∈ cpf csC χC := by
    have h := hiso.2.1
    rwa [hσ] at h
  have heqψ : ∀ q' : G, ∀ x ∈ verts (link (cpf Q.cs Q.chi)
      {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)}),
      F58.psiJ0 Q.cs (Subtype.val : C → Q.B) {l} (Q.chi.colour l) (act Q.cs (z * ι q' * z⁻¹) x) =
        act csC q' (F58.psiJ0 Q.cs (Subtype.val : C → Q.B) {l} (Q.chi.colour l) x) := by
    have h := hequiv.2
    rw [hσ, ← hz] at h
    exact h
  have hstab : stabF Q.cs {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)} =
      (F16.parabolic Q.cs (↑({l} : Finset Q.B))ᶜ).map (MulAut.conj z).toMonoidHom := by
    rw [← hσ, hstabJ0, ← hz]

  have hstab0 : stabF csC (∅ : Finset (CPFVtx C)) =
      (F16.parabolic csC ((Finset.univ : Finset C) : Set C)).map (MulAut.conj (1 : G)).toMonoidHom := by
    rw [F18.stabF_empty, Finset.coe_univ]
    have htop : F16.parabolic csC Set.univ = ⊤ := by
      unfold F16.parabolic
      rw [Set.image_univ]
      exact csC.subgroup_closure_range_simple
    rw [htop, Subgroup.map_top_of_surjective _ (MulAut.conj (1 : G)).surjective]
  obtain ⟨pres0, hP0, hrk0⟩ := F53.PresApi.pres_core csC χC ∅ 1 Finset.univ hstab0
  obtain ⟨hgen0, hmat0, hcol0, hinj0, hcross0, hiota0, -⟩ := hP0
  let pres1 : ParaPres C G :=
    { r := pres0.r, Q := pres0.Q, y := 1, e := pres0.e,
      iota := fun k => (MulAut.conj pres0.y⁻¹).toMonoidHom.comp (pres0.iota k) }
  have hgen1 : ∀ j i, pres1.iota j ((pres1.Q j).cs.simple i) = csC.simple (pres1.e j i) := by
    intro j i
    show (MulAut.conj pres0.y⁻¹) (pres0.iota j ((pres0.Q j).cs.simple i)) = csC.simple (pres0.e j i)
    rw [hgen0 j i, MulAut.conj_apply]
    group
  have hcardS : Fintype.card (Σ j, (pres0.Q j).B) = Fintype.card C := by
    rw [Fintype.card_sigma]
    have h := hrk0
    unfold rankP at h
    rw [h, Finset.card_univ]
  have hbij0 := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj0, hcardS⟩
  have hcov1 : ∀ b, ∃ j i, pres1.e j i = b := by
    intro b
    obtain ⟨⟨j, i⟩, h⟩ := hbij0.2 b
    exact ⟨j, i, h⟩
  have hprod := F49.prod_cpf csC χC pres1 hgen1 hmat0 hcol0 hinj0 hcross0 hcov1
  -- `PVtx pres1` is inhabited (rank `≥ 1`)
  have hrkpos : 0 < rankP pres0 := by
    rw [hrk0, Finset.card_univ]
    omega
  have hne : Nonempty (Fin pres0.r) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : rankP pres0 = 0 := by
      unfold rankP
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  obtain ⟨j0⟩ := hne
  have : Nonempty (PVtx pres1) :=
    ⟨toLex (⟨j0, ⟨0, 0⟩⟩ : Σ j, CPFVtx (pres1.Q j).B)⟩
  -- the presentation of `Stab_Q({v}) = z W_C z⁻¹`
  let pres : ParaPres Q.B Q.G :=
    { r := pres1.r, Q := pres1.Q, y := z, e := fun k i => ((pres1.e k i : C) : Q.B),
      iota := fun k => (MulAut.conj z).toMonoidHom.comp (ι.comp (pres1.iota k)) }
  have hU : (⋃ j, Set.range (fun i : (pres0.Q j).B => ((pres0.e j i : C) : Q.B))) =
      (↑({l} : Finset Q.B) : Set Q.B)ᶜ := by
    ext k
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton]
    constructor
    · rintro ⟨j, i, rfl⟩
      exact (hmemC _).1 (pres0.e j i).2
    · intro hk
      obtain ⟨j, i, h⟩ := hcov1 ⟨k, (hmemC k).2 hk⟩
      exact ⟨j, i, by rw [show pres0.e j i = pres1.e j i from rfl, h]⟩
  have hP : IsParaPres Q.cs Q.chi {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)} pres := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j i
      show (MulAut.conj z) (ι (pres1.iota j ((pres1.Q j).cs.simple i))) = z * Q.cs.simple (pres0.e j i : Q.B) * z⁻¹
      rw [hgen1 j i, hιs, MulAut.conj_apply]
    · intro j i i'
      show (pres0.Q j).M i i' = Q.M (pres0.e j i : Q.B) (pres0.e j i' : Q.B)
      rw [hmat0 j i i', hMC]
    · intro j i
      exact hcol0 j i
    · intro p p' h
      exact hinj0 (Subtype.val_injective h)
    · intro j j' i i' hjj
      show Q.M (pres0.e j i : Q.B) (pres0.e j' i' : Q.B) = 2
      rw [← hMC]
      exact hcross0 j j' i i' hjj
    · intro j
      show Function.Injective
        (fun x => (MulAut.conj z) (ι ((MulAut.conj pres0.y⁻¹) (pres0.iota j x))))
      exact (MulAut.conj z).injective.comp (hιinj.comp ((MulAut.conj pres0.y⁻¹).injective.comp (hiota0 j)))
    · show stabF Q.cs {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)} =
        (F16.parabolic Q.cs (⋃ j, Set.range (fun i : (pres0.Q j).B => ((pres0.e j i : C) : Q.B)))).map
          (MulAut.conj z).toMonoidHom
      rw [hU]
      exact hstab
  have hrk : rankP pres + 1 = Fintype.card Q.B := by
    have h : rankP pres = rankP pres0 := rfl
    rw [h, hrk0, Finset.card_univ]
    exact hcardC
  have hcomp := comp_link (link (cpf Q.cs Q.chi) {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)})
    (cpf csC χC) (cpfP pres1) (F58.psiJ0 Q.cs (Subtype.val : C → Q.B) {l} (Q.chi.colour l)) _ hbijψ hfaceψ
    hprod.1 hprod.2.1
  have hpelt : ∀ g : ∀ k, (pres1.Q k).G, pelt pres g = z * ι (pelt pres1 g) * z⁻¹ := by
    intro g
    have h := (map_list_prod ((MulAut.conj z).toMonoidHom.comp ι) (List.ofFn fun j => pres1.iota j (g j))).symm
    rw [List.map_ofFn] at h
    exact h
  refine ⟨pres, Function.invFunOn _ ↑(verts (cpfP pres1)) ∘
    F58.psiJ0 Q.cs (Subtype.val : C → Q.B) {l} (Q.chi.colour l), hP, hrk, hcomp.1, hcomp.2, ?_⟩
  intro g x hx
  rw [hpelt g]
  exact comp_equiv _ _ _ _ _ hbijψ.mapsTo hprod.1 (act Q.cs (z * ι (pelt pres1 g) * z⁻¹))
    (act csC (pelt pres1 g)) (pact pres1 g) (heqψ (pelt pres1 g)) (hprod.2.2 g)
    (fun p hp => F53.Shared.pact_mem_verts pres1 g hp) x hx

/-- **The true rank-one content** (for a corrected statement): -/
theorem vlink_rank_one (Q : CoxFactor) (l : Q.B) (v : CPFVtx Q.B)
    (hv : v = ⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩) (h1 : Fintype.card Q.B = 1) :
    ∃ pres : ParaPres Q.B Q.G, IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      pres.r = 0 ∧ link (cpf Q.cs Q.chi) {v} = {∅} := by
  subst hv
  have hall : ∀ k : Q.B, k = l := fun k => Fintype.card_le_one_iff.1 h1.le k l
  obtain ⟨C, hC⟩ : ∃ C : Finset Q.B, C = Finset.univ.erase l := ⟨_, rfl⟩
  have hmemC : ∀ k, k ∈ C ↔ k ≠ l := by
    intro k
    rw [hC, Finset.mem_erase]
    exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ k⟩⟩
  have hCe : IsEmpty C := ⟨fun k => (hmemC k.1).1 k.2 (hall k.1)⟩
  obtain ⟨G, instG, MC, csC, ι, hMC, hιs, hιinj⟩ := F53.EmbApi.restrict_embed Q.cs C
  have : Finite G := Finite.of_injective ι hιinj
  let χC : Bicolouring csC :=
    { colour := fun k => Q.chi.colour k
      comm := fun i j h => by
        show csC.simple i * csC.simple j = csC.simple j * csC.simple i
        apply hιinj
        rw [map_mul, map_mul, hιs, hιs]
        exact (Q.chi.comm i j h).eq }
  have hJ0 : ∀ i ∈ ({l} : Finset Q.B), Q.chi.colour i = Q.chi.colour l := by
    intro i hi
    rw [Finset.mem_singleton.1 hi]
  have hrange : ∀ k, k ∉ ({l} : Finset Q.B) ↔ ∃ k' : C, (k' : Q.B) = k := by
    intro k
    rw [Finset.mem_singleton]
    constructor
    · intro hk
      exact ⟨⟨k, (hmemC k).2 hk⟩, rfl⟩
    · rintro ⟨k', rfl⟩
      exact (hmemC k'.1).1 k'.2
  have hσ : ({l} : Finset Q.B).image (fun i => (⟨-simpleRoot i, xv Q.chi (-simpleRoot i)⟩ : CPFVtx Q.B)) =
      {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)} := Finset.image_singleton _ _
  have hiso := F58.psi_iso Q.cs Q.chi {l} (Q.chi.colour l) hJ0 csC χC Subtype.val Subtype.val_injective hrange
    (fun k k' => hMC k k') (fun k => rfl)
  have hbijψ : Set.BijOn (F58.psiJ0 Q.cs (Subtype.val : C → Q.B) {l} (Q.chi.colour l))
      (verts (link (cpf Q.cs Q.chi) {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)}) : Set (CPFVtx Q.B))
      (verts (cpf csC χC) : Set (CPFVtx C)) := by
    have h := hiso.1
    rwa [hσ] at h
  -- `CPF` of the empty Coxeter system has no vertex (no root)
  have hvC : verts (cpf csC χC) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [F18.OptApi.mem_verts_iff_singleton, F16.singleton_mem_cpf] at hw
    rcases (F16.mem_aPos csC w.root).1 hw.1 with hpos | ⟨i, -⟩
    · obtain ⟨⟨g, i, -⟩, -⟩ := hpos
      exact hCe.false i
    · exact hCe.false i
  have hvl : verts (link (cpf Q.cs Q.chi) {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)}) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have h := hbijψ.mapsTo hx
    rw [hvC] at h
    exact Finset.notMem_empty _ h
  have hvX : ({(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)} : Finset (CPFVtx Q.B)) ∈
      cpf Q.cs Q.chi := by
    rw [F16.singleton_mem_cpf]
    exact ⟨(F16.mem_aPos _ _).2 (Or.inr ⟨l, rfl⟩), 1, by simp⟩
  have hlinkc := LinkTr.isComplex_link (cpf Q.cs Q.chi) (F16.cpf_isComplex Q.cs Q.chi) _ hvX
  have hlink : link (cpf Q.cs Q.chi) {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)} = {∅} := by
    ext t
    rw [Finset.mem_singleton]
    constructor
    · intro ht
      have hsub := F18.JoinApi.face_subset_verts _ hlinkc t ht
      rw [hvl] at hsub
      exact Finset.subset_empty.1 hsub
    · rintro rfl
      exact hlinkc.1

  obtain ⟨z, hz⟩ : ∃ z : Q.G,
      z = if Q.chi.colour l = true then 1 else (List.map Q.cs.simple ({l} : Finset Q.B).toList).prod :=
    ⟨_, rfl⟩
  have hstab : stabF Q.cs {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)} =
      (F16.parabolic Q.cs (↑({l} : Finset Q.B))ᶜ).map (MulAut.conj z).toMonoidHom := by
    rw [← hσ, F49.stab_sigmaJ0 Q.cs Q.chi {l} (Q.chi.colour l) hJ0, ← hz]
  let pres : ParaPres Q.B Q.G :=
    { r := 0, Q := fun j => j.elim0, y := z, e := fun j => j.elim0, iota := fun j => j.elim0 }
  have hU : (⋃ j : Fin 0, Set.range (pres.e j)) = (↑({l} : Finset Q.B) : Set Q.B)ᶜ := by
    ext k
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton]
    constructor
    · rintro ⟨j, -⟩
      exact j.elim0
    · intro hk
      exact (hk (hall k)).elim
  refine ⟨pres, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, hlink⟩
  · intro j
    exact j.elim0
  · intro j
    exact j.elim0
  · intro j
    exact j.elim0
  · intro p
    exact p.1.elim0
  · intro j
    exact j.elim0
  · intro j
    exact j.elim0
  · show stabF Q.cs {(⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ : CPFVtx Q.B)} =
      (F16.parabolic Q.cs (⋃ j : Fin 0, Set.range (pres.e j))).map (MulAut.conj z).toMonoidHom
    rw [hU]
    exact hstab
  · show (∑ j : Fin 0, Fintype.card (pres.Q j).B) + 1 = Fintype.card Q.B
    rw [Finset.univ_eq_empty, Finset.sum_empty, h1]

theorem vlink_std_or (Q : CoxFactor) (l : Q.B) (v : CPFVtx Q.B)
    (hv : v = ⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩) :
    ∃ pres : ParaPres Q.B Q.G, IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      ((pres.r = 0 ∧ link (cpf Q.cs Q.chi) {v} = {∅}) ∨
        ∃ Ψ : CPFVtx Q.B → PVtx pres,
          Set.BijOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) ↑(verts (cpfP pres)) ∧
          (∀ t ⊆ verts (link (cpf Q.cs Q.chi) {v}), t ∈ link (cpf Q.cs Q.chi) {v} ↔ t.image Ψ ∈ cpfP pres) ∧
          ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v}),
            Ψ (act Q.cs (pelt pres g) x) = pact pres g (Ψ x)) := by
  by_cases h2 : 2 ≤ Fintype.card Q.B
  · obtain ⟨pres, Ψ, hP, hrk, hb, hf, he⟩ := vlink_std_of_two_le Q l v hv h2
    exact ⟨pres, hP, hrk, Or.inr ⟨Ψ, hb, hf, he⟩⟩
  · have hpos : 0 < Fintype.card Q.B := by
      have := Q.irr.1
      exact Fintype.card_pos
    obtain ⟨pres, hP, hrk, hr, hl⟩ := vlink_rank_one Q l v hv (by omega)
    exact ⟨pres, hP, hrk, Or.inl ⟨hr, hl⟩⟩

/-- the
corrected form for every rank is `vlink_std_or`. -/
theorem vlink_std (Q : CoxFactor) (l : Q.B) (v : CPFVtx Q.B)
    (hv : v = ⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩) (h2 : 2 ≤ Fintype.card Q.B) :
    ∃ (pres : ParaPres Q.B Q.G) (Ψ : CPFVtx Q.B → PVtx pres),
      IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      Set.BijOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) ↑(verts (cpfP pres)) ∧
      (∀ t ⊆ verts (link (cpf Q.cs Q.chi) {v}), t ∈ link (cpf Q.cs Q.chi) {v} ↔ t.image Ψ ∈ cpfP pres) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v}),
        Ψ (act Q.cs (pelt pres g) x) = pact pres g (Ψ x) :=
  vlink_std_of_two_le Q l v hv h2

end VStd

end F61
