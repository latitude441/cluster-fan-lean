/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base050.Basic
public import Library.Base050.Common
public import Library.Base018.Main
public import Library.Base018.OptApi
public import Library.Base016.Main
public import Library.Base016.Opt
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F50

namespace Opening

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- Equal images of two finite subsets of a set on which `f` is injective are equal sets. -/
theorem aux_image_eq_image_iff {α β : Type*} [DecidableEq β] {f : α → β} {V : Set α}
    (hf : Set.InjOn f V) {A C : Finset α} (hA : (A : Set α) ⊆ V) (hC : (C : Set α) ⊆ V) :
    A.image f = C.image f ↔ A = C := by
  constructor
  · intro h
    have h' : f '' (A : Set α) = f '' (C : Set α) := by
      rw [← Finset.coe_image, ← Finset.coe_image, h]
    exact Finset.coe_injective ((Set.InjOn.image_eq_image_iff hf hA hC).mp h')
  · intro h
    rw [h]

/-- The `W` action of one element is injective on the whole vertex type (`act u⁻¹` is a left inverse). -/
theorem aux_act_injective {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u : W) :
    Function.Injective (act cs u) := by
  intro a b h
  rw [← F18.OptApi.act_inv_act cs u a, h, F18.OptApi.act_inv_act]

theorem aux_mem_stabF_iff {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (s : Finset (CPFVtx B)) (u : W) : u ∈ stabF cs s ↔ s.image (act cs u) = s :=
  Iff.rfl

/-- a simplicial automorphism `T` of `X`
and a set `τ` of vertices with `T(τ) = τ` (in membership form, free of a `DecidableEq` instance): `T` is a
simplicial automorphism of `lk(τ)`. -/
theorem aux_link_isSimpAut {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T : V → V)
    (hT : IsSimpAut X T) (τ : Finset V) (hτV : τ ⊆ verts X)
    (hTτ : ∀ x, (∃ a ∈ τ, T a = x) ↔ x ∈ τ) : IsSimpAut (link X τ) T := by
  have hTτ' : τ.image T = τ := Finset.ext fun x => by rw [Finset.mem_image]; exact hTτ x
  have hTmaps : Set.MapsTo T (verts X : Set V) (verts X) := hT.1.mapsTo
  have hTinj : Set.InjOn T (verts X : Set V) := hT.1.injOn
  have hTsurj : Set.SurjOn T (verts X : Set V) (verts X) := hT.1.surjOn
  -- for a vertex `v`: `T v ∈ τ ↔ v ∈ τ`
  have hTmemτ : ∀ v ∈ verts X, (T v ∈ τ ↔ v ∈ τ) := by
    intro v hv
    constructor
    · intro h
      obtain ⟨u, hu, huv⟩ := (hTτ (T v)).mpr h
      have hvu : u = v := hTinj (Finset.mem_coe.mpr (hτV hu)) (Finset.mem_coe.mpr hv) huv
      rw [← hvu]
      exact hu
    · intro h
      exact (hTτ (T v)).mp ⟨v, h, rfl⟩
  -- `insert v τ` is a face iff `insert (T v) τ` is
  have hins : ∀ v ∈ verts X, (insert v τ ∈ X ↔ insert (T v) τ ∈ X) := by
    intro v hv
    have hsub : insert v τ ⊆ verts X := Finset.insert_subset hv hτV
    rw [hT.2 (insert v τ) hsub, Finset.image_insert, hTτ']
  have hMaps : Set.MapsTo T (verts (link X τ) : Set V) (verts (link X τ)) := by
    intro v hv
    rw [Finset.mem_coe, F50.Common.mem_verts_link] at hv ⊢
    obtain ⟨hvX, hvτ, hvins⟩ := hv
    exact ⟨Finset.mem_coe.mp (hTmaps (Finset.mem_coe.mpr hvX)), fun h => hvτ ((hTmemτ v hvX).mp h),
      (hins v hvX).mp hvins⟩
  refine ⟨⟨hMaps, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    exact hTinj (Finset.mem_coe.mpr (F50.Common.verts_link_subset _ _ (Finset.mem_coe.mp ha)))
      (Finset.mem_coe.mpr (F50.Common.verts_link_subset _ _ (Finset.mem_coe.mp hb))) hab
  · intro v hv
    rw [Finset.mem_coe, F50.Common.mem_verts_link] at hv
    obtain ⟨hvX, hvτ, hvins⟩ := hv
    obtain ⟨u, hu, rfl⟩ := hTsurj (Finset.mem_coe.mpr hvX)
    have huX : u ∈ verts X := Finset.mem_coe.mp hu
    refine ⟨u, ?_, rfl⟩
    rw [Finset.mem_coe, F50.Common.mem_verts_link]
    exact ⟨huX, fun h => hvτ ((hTmemτ u huX).mpr h), (hins u huX).mpr hvins⟩
  · intro s hs
    have hsX : s ⊆ verts X := hs.trans (F50.Common.verts_link_subset _ _)
    have hsT : s.image T ⊆ verts (link X τ) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_coe.mp (hMaps (Finset.mem_coe.mpr (hs hv)))
    -- a set of vertices of the link is disjoint from `τ`
    have hdisj : ∀ t : Finset V, t ⊆ verts (link X τ) → Disjoint t τ := by
      intro t ht
      rw [Finset.disjoint_left]
      intro x hx hxτ
      exact ((F50.Common.mem_verts_link _ _ x).mp (ht hx)).2.1 hxτ
    have hsuX : s ∪ τ ⊆ verts X := Finset.union_subset hsX hτV
    have hunion : (s ∪ τ).image T = s.image T ∪ τ := by
      rw [Finset.image_union, hTτ']
    rw [F1.Sphere.mem_link, F1.Sphere.mem_link, ← hT.2 s hsX, ← hunion, ← hT.2 (s ∪ τ) hsuX]
    have hd1 := hdisj s hs
    have hd2 := hdisj _ hsT
    exact ⟨fun ⟨ha, _, hc⟩ => ⟨ha, hd2, hc⟩, fun ⟨ha, _, hc⟩ => ⟨ha, hd1, hc⟩⟩

section Exports

/-- for `g = F ∘ w` and a `g`-invariant face `σ` of `CPF(W)`: `Stab_W(F σ) = P_σ`, `w ∈ N_W(P_σ)` and
`w² ∈ P_σ`. "F commutes with W, Thm 1.2; -/
theorem opening (hT : JVTGT) (Wc : CoxFactor) (F : F16.Refl) (w : Wc.G) (σ : Finset (CPFVtx Wc.B))
    (hσ : σ ∈ cpf Wc.cs Wc.chi) (hg : σ.image (Tmap Wc.chi F w) = σ) :
    stabF Wc.cs (σ.image (Fx Wc.chi F)) = stabF Wc.cs σ ∧
      w ∈ Subgroup.normalizer (stabF Wc.cs σ : Set Wc.G) ∧ w * w ∈ stabF Wc.cs σ := by
  obtain ⟨hSA, hcomm, hinv⟩ := hT Wc F
  have hσV : σ ⊆ verts (cpf Wc.cs Wc.chi) := F16.cpf_face_subset_verts Wc.cs Wc.chi σ hσ
  have hactV : ∀ u : Wc.G, ∀ v ∈ verts (cpf Wc.cs Wc.chi), act Wc.cs u v ∈ verts (cpf Wc.cs Wc.chi) :=
    fun u v hv => F18.OptApi.act_mem_verts Wc.cs Wc.chi u v hv
  have hFinj : Set.InjOn (Fx Wc.chi F) (verts (cpf Wc.cs Wc.chi) : Set (CPFVtx Wc.B)) := hSA.1.injOn
  -- KEY: `σ.image (act w) = σ.image F` (apply `F` to `hg`; `F` is an involution on the vertices)
  have key : σ.image (act Wc.cs w) = σ.image (Fx Wc.chi F) := by
    conv_rhs => rw [← hg]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro v hv
    show act Wc.cs w v = Fx Wc.chi F (Fx Wc.chi F (act Wc.cs w v))
    rw [hinv _ (hactV w v (hσV (Finset.mem_coe.mp hv)))]
  -- (1) `Stab_W(F σ) = Stab_W(σ)` (`F` commutes with `W` on the vertices and is injective there)
  have hstab : stabF Wc.cs (σ.image (Fx Wc.chi F)) = stabF Wc.cs σ := by
    ext u
    rw [aux_mem_stabF_iff, aux_mem_stabF_iff]
    have hc : (σ.image (Fx Wc.chi F)).image (act Wc.cs u) =
        (σ.image (act Wc.cs u)).image (Fx Wc.chi F) := by
      rw [Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro v hv
      exact (hcomm u v (hσV (Finset.mem_coe.mp hv))).symm
    rw [hc]
    apply aux_image_eq_image_iff hFinj
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (hactV u v (hσV hv))
    · intro x hx
      exact Finset.mem_coe.mpr (hσV (Finset.mem_coe.mp hx))
  -- conjugation: `u ∈ Stab_W(σ) ↔ w u w⁻¹ ∈ Stab_W(w σ)`
  have hconj : ∀ u : Wc.G, u ∈ stabF Wc.cs σ ↔
      w * u * w⁻¹ ∈ stabF Wc.cs (σ.image (act Wc.cs w)) := by
    intro u
    rw [aux_mem_stabF_iff, aux_mem_stabF_iff]
    have hc : (σ.image (act Wc.cs w)).image (act Wc.cs (w * u * w⁻¹)) =
        (σ.image (act Wc.cs u)).image (act Wc.cs w) := by
      rw [Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro v _
      show act Wc.cs (w * u * w⁻¹) (act Wc.cs w v) = act Wc.cs w (act Wc.cs u v)
      rw [F18.OptApi.act_act, F18.OptApi.act_act, inv_mul_cancel_right]
    rw [hc]
    exact (Finset.image_inj (aux_act_injective Wc.cs w)).symm
  -- (2) `w ∈ N_W(Stab_W(σ))`
  have hnorm : w ∈ Subgroup.normalizer (stabF Wc.cs σ : Set Wc.G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro u
    rw [hconj u, key, hstab]
  -- (3) `w * w ∈ Stab_W(σ)` (NOT `w`: P-OPa)
  have hsq : w * w ∈ stabF Wc.cs σ := by
    rw [aux_mem_stabF_iff]
    have e1 : σ.image (act Wc.cs (w * w)) = (σ.image (act Wc.cs w)).image (act Wc.cs w) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro v _
      exact (F18.OptApi.act_act Wc.cs w w v).symm
    rw [e1, key, Finset.image_image]
    conv_rhs => rw [← hg]
    apply Finset.image_congr
    intro v hv
    show act Wc.cs w (Fx Wc.chi F v) = Fx Wc.chi F (act Wc.cs w v)
    exact (hcomm w v (hσV (Finset.mem_coe.mp hv))).symm
  exact ⟨hstab, hnorm, hsq⟩

/-- for `T` a simplicial automorphism of
`CPF(P)`, `n`-semilinear, with `T² = p2` on vertices, and a `T`-invariant face `τ`: (i) `n Q n⁻¹ = Q` for
`Q = Stab_P(τ)` (an element fixes `τ` iff its `n`-conjugate does); (ii) `p2 ∈ Q`; (iii) `T` maps `lk(τ)` onto itself
as a simplicial automorphism; (iv) `T²` acts on the link as `p2`. -/
theorem restr_inv {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (n : W)
    (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (τ : Finset (PVtx pres)) (hτ : τ ∈ cpfP pres) (hTτ : τ.image T = τ) :
    (∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
        (τ.image (pact pres g) = τ ↔ τ.image (pact pres g') = τ)) ∧
      τ.image (pact pres g2) = τ ∧
      IsSimpAut (link (cpfP pres) τ) T ∧
      ∀ v ∈ verts (link (cpfP pres) τ), T (T v) = pact pres g2 v := by
  have hτV : τ ⊆ verts (cpfP pres) := F18.cpfP_face_subset_verts pres τ hτ
  have hTinj : Set.InjOn T (verts (cpfP pres) : Set (PVtx pres)) := hT.1.injOn

  have hi : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      (τ.image (pact pres g) = τ ↔ τ.image (pact pres g') = τ) := by
    intro g g' hgg'
    have hc : τ.image (pact pres g') = (τ.image (pact pres g)).image T := by
      conv_lhs => rw [← hTτ]
      rw [Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro v hv
      exact (hA1 g g' hgg' v (hτV (Finset.mem_coe.mp hv))).symm
    rw [hc]
    constructor
    · intro h
      rw [h, hTτ]
    · intro h
      have h' : (τ.image (pact pres g)).image T = τ.image T := h.trans hTτ.symm
      refine (aux_image_eq_image_iff hTinj ?_ ?_).mp h'
      · intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact Finset.mem_coe.mpr (F50.Common.pact_mem_verts pres g v (hτV hv))
      · intro x hx
        exact Finset.mem_coe.mpr (hτV (Finset.mem_coe.mp hx))
  -- (ii) `p2 ∈ Stab_P(τ)`
  have hii : τ.image (pact pres g2) = τ := by
    have hc : τ.image (pact pres g2) = (τ.image T).image T := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro v hv
      exact (hA2 v (hτV (Finset.mem_coe.mp hv))).symm
    rw [hc, hTτ, hTτ]
  -- (iii) `T` restricts to a simplicial automorphism of `lk(τ)` (generic lemma `aux_link_isSimpAut`)
  have hTτmem : ∀ x, (∃ a ∈ τ, T a = x) ↔ x ∈ τ := fun x => by
    rw [← Finset.mem_image, hTτ]
  have hiii : IsSimpAut (link (cpfP pres) τ) T := aux_link_isSimpAut (cpfP pres) T hT τ hτV hTτmem
  -- (iv) `T² = p2` on the link's vertices
  have hiv : ∀ v ∈ verts (link (cpfP pres) τ), T (T v) = pact pres g2 v :=
    fun v hv => hA2 v (F50.Common.verts_link_subset _ _ hv)
  exact ⟨hi, hii, hiii, hiv⟩

end Exports

end Opening

end F50
