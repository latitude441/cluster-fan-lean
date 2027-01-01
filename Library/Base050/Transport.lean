/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base050.Basic
public import Library.Base050.Common
public import Library.Base050.Opening
public import Library.Base018.Main
public import Library.Base018.OptApi
public import Library.Base016.Main
public import Library.Base016.Opt
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F50

namespace Transport

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Internal

/-- `Ψ`, `Ψ'` mutually inverse on the vertex sets of `L` and
`X'`, matching the faces; then any `T'` equal to `Ψ ∘ T ∘ Ψ'` on the vertices of `X'` is a simplicial automorphism
of `X'` (values off the vertices are irrelevant). -/
theorem isSimpAut_conj {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (L : Finset (Finset V)) (X' : Finset (Finset V')) (T : V → V) (hT : IsSimpAut L T)
    (Ψ : V → V') (Ψ' : V' → V)
    (hΨ : Set.MapsTo Ψ ↑(verts L) ↑(verts X'))
    (hΨ' : Set.MapsTo Ψ' ↑(verts X') ↑(verts L))
    (hinv : Set.InvOn Ψ' Ψ ↑(verts L) ↑(verts X'))
    (hface : ∀ s ⊆ verts L, s ∈ L ↔ s.image Ψ ∈ X')
    (T' : V' → V') (hT' : ∀ x ∈ verts X', T' x = Ψ (T (Ψ' x))) :
    IsSimpAut X' T' := by
  obtain ⟨⟨hmaps, hinj, hsurj⟩, hfaces⟩ := hT
  refine ⟨⟨fun x hx => ?_, fun x hx x' hx' hxx' => ?_, fun z hz => ?_⟩, fun s hs => ?_⟩
  · -- maps to
    have hx0 : x ∈ verts X' := hx
    show T' x ∈ verts X'
    rw [hT' x hx0]
    exact hΨ (hmaps (hΨ' hx))
  · -- injective
    have hx0 : x ∈ verts X' := hx
    have hx0' : x' ∈ verts X' := hx'
    rw [hT' x hx0, hT' x' hx0'] at hxx'
    have h1 : T (Ψ' x) = T (Ψ' x') := by
      have h2 := congrArg Ψ' hxx'
      rwa [hinv.1 (hmaps (hΨ' hx)), hinv.1 (hmaps (hΨ' hx'))] at h2
    have h3 : Ψ' x = Ψ' x' := hinj (hΨ' hx) (hΨ' hx') h1
    calc x = Ψ (Ψ' x) := (hinv.2 hx).symm
      _ = Ψ (Ψ' x') := by rw [h3]
      _ = x' := hinv.2 hx'
  · -- surjective
    obtain ⟨v, hv, hTv⟩ := hsurj (hΨ' hz)
    have hv0 : v ∈ verts L := hv
    have hz0 : z ∈ verts X' := hz
    refine ⟨Ψ v, hΨ hv, ?_⟩
    have hΨv : Ψ v ∈ verts X' := hΨ hv
    show T' (Ψ v) = z
    rw [hT' (Ψ v) hΨv, hinv.1 hv, hTv, hinv.2 hz]
  · -- faces
    have htv : s.image Ψ' ⊆ verts L := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact hΨ' (hs hx)
    have htTv : (s.image Ψ').image T ⊆ verts L := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact hmaps (htv hw)
    have hts : (s.image Ψ').image Ψ = s := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := s)]
      exact Finset.image_congr (fun x hx => hinv.2 (hs hx))
    have himg : ((s.image Ψ').image T).image Ψ = s.image T' := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr (fun x hx => (hT' x (hs hx)).symm)
    calc s ∈ X' ↔ (s.image Ψ').image Ψ ∈ X' := by rw [hts]
      _ ↔ s.image Ψ' ∈ L := (hface _ htv).symm
      _ ↔ (s.image Ψ').image T ∈ L := hfaces _ htv
      _ ↔ ((s.image Ψ').image T).image Ψ ∈ X' := hface _ htTv
      _ ↔ s.image T' ∈ X' := by rw [himg]

theorem image_pact_mem {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G)
    (s : Finset (PVtx pres)) (hs : s ∈ cpfP pres) : s.image (pact pres g) ∈ cpfP pres := by
  have hs' := (F18.mem_joinF_iff (fun j => cpf (pres.Q j).cs (pres.Q j).chi) s).mp hs
  refine (F18.mem_joinF_iff (fun j => cpf (pres.Q j).cs (pres.Q j).chi) _).mpr fun j => ?_
  obtain ⟨t, ht, hst⟩ := hs' j
  refine ⟨_, F16.act_mem_cpf (pres.Q j).cs (pres.Q j).chi t ht (g j), fun v => ?_⟩
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hxv⟩
    obtain ⟨k, w⟩ := x
    have hxv' : (toLex ⟨k, act (pres.Q k).cs (g k) w⟩ : PVtx pres) = toLex ⟨j, v⟩ := hxv
    obtain ⟨rfl, hvw⟩ := Sigma.mk.inj_iff.mp (toLex.injective hxv')
    obtain rfl := eq_of_heq hvw
    exact ⟨w, (hst w).mp hx, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨toLex ⟨j, w⟩, (hst w).mpr hw, rfl⟩

theorem pact_mem_verts_link {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G)
    (τ : Finset (PVtx pres)) (hgτ : τ.image (pact pres g) = τ) (v : PVtx pres)
    (hv : v ∈ verts (link (cpfP pres) τ)) : pact pres g v ∈ verts (link (cpfP pres) τ) := by
  rw [F50.Common.mem_verts_link] at hv ⊢
  obtain ⟨hvX, hvτ, hins⟩ := hv
  refine ⟨F50.Common.pact_mem_verts pres g v hvX, fun hmem => hvτ ?_, ?_⟩
  · rw [← hgτ] at hmem
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hmem
    have hwv' : w = v := by
      have h1 := congrArg (pact pres g⁻¹) hwv
      rwa [F50.Common.pact_inv_pact, F50.Common.pact_inv_pact] at h1
    rw [← hwv']
    exact hw
  · have h := image_pact_mem pres g _ hins
    rw [Finset.image_insert, hgτ] at h
    exact h

/-- the export `transport` applies it to
`restr_inv`. -/
theorem transport_of_restr {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (hP' : IsParaPres cs χ σ' pres')
    (T : PVtx pres → PVtx pres) (n : W) (g2 : ∀ j, (pres.Q j).G)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (τ : Finset (PVtx pres))
    (hri : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
        (τ.image (pact pres g) = τ ↔ τ.image (pact pres g') = τ))
    (hg2τ : τ.image (pact pres g2) = τ)
    (hTL : IsSimpAut (link (cpfP pres) τ) T)
    (hT2L : ∀ v ∈ verts (link (cpfP pres) τ), T (T v) = pact pres g2 v)
    (Ψ : PVtx pres → PVtx pres') (Ψ' : PVtx pres' → PVtx pres)
    (hΨ : Set.MapsTo Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')))
    (hΨ' : Set.MapsTo Ψ' ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) τ)))
    (hinv : Set.InvOn Ψ' Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')))
    (hface : ∀ s ⊆ verts (link (cpfP pres) τ), s ∈ link (cpfP pres) τ ↔ s.image Ψ ∈ cpfP pres')
    (y : W)
    (hstab : ∀ u : W, u ∈ stabF cs σ' ↔
      ∃ g : ∀ j, (pres.Q j).G, pelt pres g = y * u * y⁻¹ ∧ τ.image (pact pres g) = τ)
    (hequiv : ∀ (g : ∀ j, (pres.Q j).G) (g' : ∀ k, (pres'.Q k).G), pelt pres g = y * pelt pres' g' * y⁻¹ →
      τ.image (pact pres g) = τ →
        ∀ v ∈ verts (link (cpfP pres) τ), Ψ (pact pres g v) = pact pres' g' (Ψ v))
    (T' : PVtx pres' → PVtx pres') (hT' : ∀ x ∈ verts (cpfP pres'), T' x = Ψ (T (Ψ' x))) :
    IsSimpAut (cpfP pres') T' ∧
      (y⁻¹ * n * y ∈ Subgroup.normalizer (stabF cs σ' : Set W) ∧
        ∀ g g' : ∀ k, (pres'.Q k).G, pelt pres' g' = (y⁻¹ * n * y) * pelt pres' g * (y⁻¹ * n * y)⁻¹ →
          ∀ x ∈ verts (cpfP pres'), T' (pact pres' g x) = pact pres' g' (T' x)) ∧
      ∃ g2' : ∀ k, (pres'.Q k).G, pelt pres' g2' = y⁻¹ * pelt pres g2 * y ∧
        ∀ x ∈ verts (cpfP pres'), T' (T' x) = pact pres' g2' x := by
  have hLX : ∀ v ∈ verts (link (cpfP pres) τ), v ∈ verts (cpfP pres) :=
    fun v hv => F50.Common.verts_link_subset (cpfP pres) τ hv

  have hT1 : IsSimpAut (cpfP pres') T' :=
    isSimpAut_conj (link (cpfP pres) τ) (cpfP pres') T hTL Ψ Ψ' hΨ hΨ' hinv hface T' hT'
  refine ⟨hT1, ⟨?_, ?_⟩, ?_⟩
  ·
    refine Subgroup.mem_normalizer_iff.mpr fun u => ?_
    show u ∈ stabF cs σ' ↔ y⁻¹ * n * y * u * (y⁻¹ * n * y)⁻¹ ∈ stabF cs σ'
    constructor
    · intro hu
      obtain ⟨g, hg, hgτ⟩ := (hstab u).mp hu
      have hgσ : pelt pres g ∈ stabF cs σ := F50.Common.mem_stabF_pelt cs χ σ pres hP g
      have hngσ : n * pelt pres g * n⁻¹ ∈ stabF cs σ :=
        (Subgroup.mem_normalizer_iff.mp hn (pelt pres g)).mp hgσ
      obtain ⟨g', hg'⟩ := F50.Common.exists_pelt cs χ σ pres hP _ hngσ
      have hg'τ : τ.image (pact pres g') = τ := (hri g g' hg').mp hgτ
      refine (hstab (y⁻¹ * n * y * u * (y⁻¹ * n * y)⁻¹)).mpr ⟨g', ?_, hg'τ⟩
      rw [hg', hg]
      group
    · intro hu
      obtain ⟨g', hg', hg'τ⟩ := (hstab _).mp hu
      have hg'σ : pelt pres g' ∈ stabF cs σ := F50.Common.mem_stabF_pelt cs χ σ pres hP g'
      have hninv : n⁻¹ ∈ Subgroup.normalizer (stabF cs σ : Set W) := Subgroup.inv_mem _ hn
      have h1 : n⁻¹ * pelt pres g' * n⁻¹⁻¹ ∈ stabF cs σ :=
        (Subgroup.mem_normalizer_iff.mp hninv (pelt pres g')).mp hg'σ
      obtain ⟨g, hg⟩ := F50.Common.exists_pelt cs χ σ pres hP _ h1
      have hgg' : pelt pres g' = n * pelt pres g * n⁻¹ := by
        rw [hg]
        group
      have hgτ : τ.image (pact pres g) = τ := (hri g g' hgg').mpr hg'τ
      refine (hstab u).mpr ⟨g, ?_, hgτ⟩
      rw [hg, hg']
      group
  ·
    intro g g' hgg' x hx
    obtain ⟨h, hh, hhτ⟩ := (hstab (pelt pres' g)).mp (F50.Common.mem_stabF_pelt cs χ σ' pres' hP' g)
    obtain ⟨h', hh', hh'τ⟩ :=
      (hstab (pelt pres' g')).mp (F50.Common.mem_stabF_pelt cs χ σ' pres' hP' g')
    have hhh' : pelt pres h' = n * pelt pres h * n⁻¹ := by
      rw [hh', hh, hgg']
      group
    have hv : Ψ' x ∈ verts (link (cpfP pres) τ) := hΨ' hx
    have hx' : Ψ (Ψ' x) = x := hinv.2 hx
    have hpv : pact pres h (Ψ' x) ∈ verts (link (cpfP pres) τ) :=
      pact_mem_verts_link pres h τ hhτ _ hv
    have hTv : T (Ψ' x) ∈ verts (link (cpfP pres) τ) := hTL.1.mapsTo hv
    have e1 : pact pres' g x = Ψ (pact pres h (Ψ' x)) := by
      rw [hequiv h g hh hhτ (Ψ' x) hv, hx']
    have hgx : pact pres' g x ∈ verts (cpfP pres') := F50.Common.pact_mem_verts pres' g x hx
    rw [hT' _ hgx, e1, hinv.1 hpv, hA1 h h' hhh' _ (hLX _ hv), hequiv h' g' hh' hh'τ _ hTv, hT' x hx]
  ·
    have hu : y⁻¹ * pelt pres g2 * y ∈ stabF cs σ' :=
      (hstab (y⁻¹ * pelt pres g2 * y)).mpr ⟨g2, by group, hg2τ⟩
    obtain ⟨g2', hg2'⟩ := F50.Common.exists_pelt cs χ σ' pres' hP' _ hu
    refine ⟨g2', hg2', fun x hx => ?_⟩
    have hv : Ψ' x ∈ verts (link (cpfP pres) τ) := hΨ' hx
    have hTv : T (Ψ' x) ∈ verts (link (cpfP pres) τ) := hTL.1.mapsTo hv
    have hT'x : T' x ∈ verts (cpfP pres') := hT1.1.mapsTo hx
    have hpelt : pelt pres g2 = y * pelt pres' g2' * y⁻¹ := by
      rw [hg2']
      group
    rw [hT' _ hT'x, hT' x hx, hinv.1 hTv, hT2L _ hv, hequiv g2 g2' hpelt hg2τ _ hv, hinv.2 hx]

end Internal

section Exports

/-- lk(τ) → CPF(P')` a
simplicial isomorphism (inverse `Ψ'` on vertices) with `Ψ(q v) = φ(q) Ψ(v)` for `q ∈ Q = Stab_P(τ)`,
`φ = Ad(y⁻¹) : Q → Q' = Stab_W(σ')`. -/
theorem transport {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (hP' : IsParaPres cs χ σ' pres')
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T) (n : W) (g2 : ∀ j, (pres.Q j).G)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (τ : Finset (PVtx pres)) (hτ : τ ∈ cpfP pres) (hTτ : τ.image T = τ)
    (Ψ : PVtx pres → PVtx pres') (Ψ' : PVtx pres' → PVtx pres)
    (hΨ : Set.MapsTo Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')))
    (hΨ' : Set.MapsTo Ψ' ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) τ)))
    (hinv : Set.InvOn Ψ' Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')))
    (hface : ∀ s ⊆ verts (link (cpfP pres) τ), s ∈ link (cpfP pres) τ ↔ s.image Ψ ∈ cpfP pres')
    (y : W)
    (hstab : ∀ u : W, u ∈ stabF cs σ' ↔
      ∃ g : ∀ j, (pres.Q j).G, pelt pres g = y * u * y⁻¹ ∧ τ.image (pact pres g) = τ)
    (hequiv : ∀ (g : ∀ j, (pres.Q j).G) (g' : ∀ k, (pres'.Q k).G), pelt pres g = y * pelt pres' g' * y⁻¹ →
      τ.image (pact pres g) = τ →
        ∀ v ∈ verts (link (cpfP pres) τ), Ψ (pact pres g v) = pact pres' g' (Ψ v))
    (T' : PVtx pres' → PVtx pres') (hT' : ∀ x ∈ verts (cpfP pres'), T' x = Ψ (T (Ψ' x))) :
    IsSimpAut (cpfP pres') T' ∧
      (y⁻¹ * n * y ∈ Subgroup.normalizer (stabF cs σ' : Set W) ∧
        ∀ g g' : ∀ k, (pres'.Q k).G, pelt pres' g' = (y⁻¹ * n * y) * pelt pres' g * (y⁻¹ * n * y)⁻¹ →
          ∀ x ∈ verts (cpfP pres'), T' (pact pres' g x) = pact pres' g' (T' x)) ∧
      ∃ g2' : ∀ k, (pres'.Q k).G, pelt pres' g2' = y⁻¹ * pelt pres g2 * y ∧
        ∀ x ∈ verts (cpfP pres'), T' (T' x) = pact pres' g2' x := by
  obtain ⟨hri, hg2τ, hTL, hT2L⟩ := F50.Opening.restr_inv pres T n g2 hT hA1 hA2 τ hτ hTτ
  exact transport_of_restr cs χ σ σ' pres pres' hP hP' T n g2 hn hA1 τ hri hg2τ hTL hT2L Ψ Ψ' hΨ hΨ' hinv
    hface y hstab hequiv T' hT'

end Exports

end Transport

end F50
