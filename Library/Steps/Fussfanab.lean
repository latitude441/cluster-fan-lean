/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussred
public import Mathlib
public import Library.Steps.Fusspl
public import Library.Base053.WtApi
public import Library.Steps.P1m7
public import Library.Steps.Ii2
public import Library.Tools084.Main
public import Library.Tools041.Main
public import Library.Steps.Fussa1
public import Library.Steps.L73foldx

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Fixed parts of complete simplicial fans -/

namespace FUSSFIX

open F1 F16 F74 F18 ROTCM

section Generic

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- a set `ℋ` of symmetries of `Φ`: pairs (vertex map, linear map) that agree on the rays and map faces to faces, such that a face that every vertex map maps onto itself
is fixed vertex by vertex -/
structure IsPureSym (ρ : ι → U) (Φ : Finset (Finset ι)) (ℋ : Set ((ι → ι) × (U →ₗ[ℝ] U))) : Prop where
  ray : ∀ p ∈ ℋ, ∀ c ∈ Φ, ∀ a ∈ c, ρ (p.1 a) = p.2 (ρ a)
  face : ∀ p ∈ ℋ, ∀ c ∈ Φ, c.image p.1 ∈ Φ
  rigid : ∀ c ∈ Φ, (∀ p ∈ ℋ, c.image p.1 = c) → ∀ p ∈ ℋ, ∀ a ∈ c, p.1 a = a

/-- the common fixed space in `E` of the linear maps of `ℋ` -/
def fixE (E : Submodule ℝ U) (ℋ : Set ((ι → ι) × (U →ₗ[ℝ] U))) : Submodule ℝ U := E ⊓ ⨅ p ∈ ℋ, LinearMap.ker (p.2 - 1)

open Classical in
/-- the faces of `Φ` all of whose vertices are fixed by every vertex map of `ℋ` -/
noncomputable def fixF (Φ : Finset (Finset ι)) (ℋ : Set ((ι → ι) × (U →ₗ[ℝ] U))) : Finset (Finset ι) := Φ.filter fun c => ∀ p ∈ ℋ, ∀ a ∈ c, p.1 a = a

theorem mem_fixE {E : Submodule ℝ U} {ℋ : Set ((ι → ι) × (U →ₗ[ℝ] U))} {x : U} : x ∈ fixE E ℋ ↔ x ∈ E ∧ ∀ p ∈ ℋ, p.2 x = x := by
  simp [fixE, Submodule.mem_inf, Submodule.mem_iInf, sub_eq_zero]

theorem mem_fixF {Φ : Finset (Finset ι)} {ℋ : Set ((ι → ι) × (U →ₗ[ℝ] U))} {c : Finset ι} : c ∈ fixF Φ ℋ ↔ c ∈ Φ ∧ ∀ p ∈ ℋ, ∀ a ∈ c, p.1 a = a := by
  classical
  unfold fixF; simp only [Finset.mem_filter]

/-- Then the faces of `Φ` with only fixed vertices are, with the same rays, a complete simplicial fan in the common fixed space. -/
theorem fixed_fan {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ) {ℋ : Set ((ι → ι) × (U →ₗ[ℝ] U))}
    (hS : IsPureSym ρ Φ ℋ) : IsCompleteFan (fixE E ℋ) ρ (fixF Φ ℋ) := by
  obtain ⟨hcx, hE, hli, hint, hcov⟩ := hF
  refine ⟨⟨mem_fixF.2 ⟨hcx.1, by simp⟩, fun s hs t hts => ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := mem_fixF.1 hs
    exact mem_fixF.2 ⟨hcx.2 s h1 t hts, fun p hp a ha => h2 p hp a (hts ha)⟩
  · intro c hc a ha
    obtain ⟨h1, h2⟩ := mem_fixF.1 hc
    exact mem_fixE.2 ⟨hE c h1 a ha, fun p hp => by rw [← hS.ray p hp c h1 a ha, h2 p hp a ha]⟩
  · exact fun c hc => hli c (mem_fixF.1 hc).1
  · exact fun c hc c' hc' => hint c (mem_fixF.1 hc).1 c' (mem_fixF.1 hc').1
  · intro x hx
    obtain ⟨hxE, hxf⟩ := mem_fixE.1 hx
    obtain ⟨c, hc, l, hl, hxl⟩ := hcov x hxE
    -- the face of the vertices with a positive coefficient
    let c0 := c.filter fun a => 0 < l a
    have hc0 : c0 ∈ Φ := hcx.2 c hc c0 (Finset.filter_subset _ _)
    have hpos : ∀ a ∈ c0, 0 < l a := fun a ha => (Finset.mem_filter.1 ha).2
    have hx0 : x = ∑ a ∈ c0, l a • ρ a := by
      rw [hxl]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hn => ?_).symm
      have : l a = 0 := le_antisymm (not_lt.1 fun h => hn (Finset.mem_filter.2 ⟨ha, h⟩)) (hl a ha)
      rw [this, zero_smul]
    have hinv : ∀ p ∈ ℋ, c0.image p.1 = c0 := by
      intro p hp
      have hd := hS.face p hp c0 hc0
      -- `x` is in the cone over the image
      have h1 : x ∈ coneOf ρ (c0.image p.1) := by
        refine ⟨fun b => ∑ a ∈ c0 with p.1 a = b, l a, fun b _ => Finset.sum_nonneg fun a ha => (hpos a (Finset.mem_filter.1 ha).1).le, ?_⟩
        rw [← hxf p hp, hx0, map_sum, ← Finset.sum_fiberwise_of_maps_to (g := p.1) (t := c0.image p.1) (fun a ha => Finset.mem_image_of_mem _ ha)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
        rw [map_smul, ← hS.ray p hp c0 hc0 a ha1, ha2]
      have h2 : x ∈ coneOf ρ c0 := ⟨l, fun a ha => (hpos a ha).le, hx0⟩
      have h3 : x ∈ coneOf ρ (c0 ∩ c0.image p.1) := by rw [← hint c0 hc0 _ hd]; exact ⟨h2, h1⟩
      obtain ⟨m, _, hm⟩ := h3
      have hsub : c0 ⊆ c0.image p.1 := by
        intro a ha
        by_contra hn
        have e : ∑ b ∈ c0, l b • ρ b = ∑ b ∈ c0, (if b ∈ c0 ∩ c0.image p.1 then m b else 0) • ρ b := by
          rw [← hx0, hm]
          simp only [ite_smul, zero_smul]
          rw [Finset.sum_ite_mem, ← Finset.inter_assoc, Finset.inter_self]
        have h4 := eq_of (hli c0 hc0) e ha
        rw [if_neg fun h => hn (Finset.mem_inter.1 h).2] at h4
        exact (hpos a ha).ne' h4
      exact (Finset.eq_of_subset_of_card_le hsub Finset.card_image_le).symm
    exact ⟨c0, mem_fixF.2 ⟨hc0, hS.rigid c0 hc0 hinv⟩, l, fun a ha => (hpos a ha).le, hx0⟩

theorem transfer {U' : Type*} [AddCommGroup U'] [Module ℝ U'] {ι' : Type*} [LinearOrder ι'] {E' : Submodule ℝ U'} {ρ' : ι' → U'} {Φ' : Finset (Finset ι')}
    (hF : IsCompleteFan E' ρ' Φ') (Λ : U →ₗ[ℝ] U') (hΛ : Function.Injective Λ) (hE : LinearMap.range Λ = E') (ρ : ι → U) (V₀ : Finset ι) (ν : ι → ι')
    (hν : Set.InjOn ν V₀) (hr : ∀ a ∈ V₀, ρ' (ν a) = Λ (ρ a)) (hsur : ∀ c ∈ Φ', ∀ a' ∈ c, ∃ a ∈ V₀, ν a = a') :
    IsCompleteFan ⊤ ρ (V₀.powerset.filter fun c => c.image ν ∈ Φ') := by
  obtain ⟨hcx, -, hli, hint, hcov⟩ := hF
  have hmem : ∀ {c : Finset ι}, c ∈ V₀.powerset.filter (fun c => c.image ν ∈ Φ') ↔ c ⊆ V₀ ∧ c.image ν ∈ Φ' := by
    intro c; rw [Finset.mem_filter, Finset.mem_powerset]
  have hsum : ∀ {c : Finset ι}, c ⊆ V₀ → ∀ l : ι' → ℝ, ∑ b ∈ c.image ν, l b • ρ' b = Λ (∑ a ∈ c, l (ν a) • ρ a) := by
    intro c hc l
    rw [Finset.sum_image fun a ha b hb h => hν (hc ha) (hc hb) h, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hr a (hc ha)]
  -- the cone downstairs is the image of the cone upstairs
  have hcone : ∀ {c : Finset ι}, c ⊆ V₀ → ∀ x, Λ x ∈ coneOf ρ' (c.image ν) ↔ x ∈ coneOf ρ c := by
    intro c hc x
    constructor
    · rintro ⟨l, hl, hx⟩
      rw [hsum hc] at hx
      exact ⟨fun a => l (ν a), fun a ha => hl _ (Finset.mem_image_of_mem _ ha), hΛ hx⟩
    · rintro ⟨l, hl, rfl⟩
      classical
      let g : ι' → ℝ := fun b => if h : ∃ a ∈ c, ν a = b then l h.choose else 0
      have hg : ∀ a ∈ c, g (ν a) = l a := by
        intro a ha
        have h : ∃ a' ∈ c, ν a' = ν a := ⟨a, ha, rfl⟩
        simp only [g, dif_pos h]
        rw [hν (hc h.choose_spec.1) (hc ha) h.choose_spec.2]
      refine ⟨g, fun b hb => ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        rw [hg a ha]; exact hl a ha
      · rw [hsum hc]
        exact congrArg Λ (Finset.sum_congr rfl fun a ha => by rw [hg a ha])
  refine ⟨⟨hmem.2 ⟨Finset.empty_subset _, by simpa using hcx.1⟩, fun s hs t hts => ?_⟩, fun _ _ _ _ => Submodule.mem_top, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hmem.1 hs
    exact hmem.2 ⟨hts.trans h1, hcx.2 _ h2 _ (Finset.image_subset_image hts)⟩
  · intro c hc
    obtain ⟨h1, h2⟩ := hmem.1 hc
    let e : c → (c.image ν : Finset ι') := fun a => ⟨ν a, Finset.mem_image_of_mem _ a.2⟩
    have he : Function.Injective e := fun a b h => Subtype.ext (hν (h1 a.2) (h1 b.2) (congrArg Subtype.val h))
    have h3 := (hli _ h2).comp e he
    have h4 : ((fun b : (c.image ν : Finset ι') => ρ' (b : ι')) ∘ e) = Λ ∘ fun a : c => ρ (a : ι) := funext fun a => hr a (h1 a.2)
    rw [h4] at h3
    exact LinearIndependent.of_comp Λ h3
  · intro c hc c' hc'
    obtain ⟨h1, h2⟩ := hmem.1 hc
    obtain ⟨h1', h2'⟩ := hmem.1 hc'
    have hi : (c ∩ c').image ν = c.image ν ∩ c'.image ν := by
      ext b
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, ha', rfl⟩⟩
      · rintro ⟨⟨a, ha, rfl⟩, ⟨a', ha', h⟩⟩
        have : a' = a := hν (h1' ha') (h1 ha) h
        exact ⟨a, ⟨ha, this ▸ ha'⟩, rfl⟩
    ext x
    rw [Set.mem_inter_iff, ← hcone h1, ← hcone h1', ← hcone (Finset.inter_subset_left.trans h1), hi, ← hint _ h2 _ h2', Set.mem_inter_iff]
  · intro x _
    obtain ⟨c', hc', hx⟩ := hcov (Λ x) (hE ▸ LinearMap.mem_range_self Λ x)
    classical
    let c := V₀.filter fun a => ν a ∈ c'
    have hcV : c ⊆ V₀ := Finset.filter_subset _ _
    have hc : c.image ν = c' := by
      ext b
      constructor
      · intro h
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 ha).2
      · intro h
        obtain ⟨a, ha, rfl⟩ := hsur c' hc' b h
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, h⟩)
    exact ⟨c, hmem.2 ⟨hcV, hc ▸ hc'⟩, (hcone hcV x).1 (hc ▸ hx)⟩

end Generic

end FUSSFIX

/-! # The part of the doubled cluster fan over a fixed space -/

namespace FUSSFIX

open F1 F16 F74 F18 ROTCM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

open Classical in
/-- the faces of the doubled cluster fan `Ξ(W)` with all points in the space `Y` that `D ⊆ W` fixes -/
noncomputable def xiOn (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) (D : Set Q.G) : Finset (Finset (XiVtx Q.B)) :=
  (Xi Q.cs Q.chi ω k).filter fun c => ∀ v ∈ c, v.vtx.pt ∈ fixSet Q.cs D

/-- Then the cones of the doubled cluster fan with all rays over `Y` are a complete simplicial fan in `Y ⊗ ℂ = Y × Y`. In each of the two copies its faces are the faces of `CPF(W)`
over `Y`. It is invariant under `z ↦ u z` for each `u ∈ W` that maps `Y` into `Y`. -/
def PARTFAN : Prop :=
  ∀ (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ), IsFundamentalWeights Q.M ω → ∀ k, IsDecoration Q.cs Q.chi k → ∀ D : Set Q.G,
    IsCompleteFan ((fixSet Q.cs D).prod (fixSet Q.cs D)) (xiRay Q.chi k) (xiOn Q ω k D) ∧
    (∀ (b : Bool) (s : Finset (CPFVtx Q.B)), s.image (XiVtx.mk b) ∈ xiOn Q ω k D ↔ s ∈ cpfOn Q.cs Q.chi (fixSet Q.cs D)) ∧
    ∀ u : Q.G, (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ fixSet Q.cs D) →
      ∀ c ∈ xiOn Q ω k D, c.image (liftXi (act Q.cs u)) ∈ xiOn Q ω k D

theorem mem_xiOn {Q : CoxFactor} {ω : Q.B → Q.B →₀ ℝ} {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} {D : Set Q.G} {c : Finset (XiVtx Q.B)} :
    c ∈ xiOn Q ω k D ↔ c ∈ Xi Q.cs Q.chi ω k ∧ ∀ v ∈ c, v.vtx.pt ∈ fixSet Q.cs D := by
  classical
  unfold xiOn; simp only [Finset.mem_filter]

theorem act_fix_iff (Q : CoxFactor) (g : Q.G) (a : XiVtx Q.B) : liftXi (act Q.cs g) a = a ↔ F16.CoxeterSystem.geometricRepresentation Q.cs g a.vtx.pt = a.vtx.pt := by
  obtain ⟨b, r, y⟩ := a
  constructor
  · intro h
    exact congrArg (fun v : XiVtx Q.B => v.vtx.pt) h
  · intro h
    change (⟨b, ⟨r, F16.CoxeterSystem.geometricRepresentation Q.cs g y⟩⟩ : XiVtx Q.B) = ⟨b, ⟨r, y⟩⟩
    rw [show F16.CoxeterSystem.geometricRepresentation Q.cs g y = y from h]

theorem partFan : PARTFAN := by
  classical
  intro Q ω hω k hk D
  have hF : IsCompleteFan ⊤ (xiRay Q.chi k) (Xi Q.cs Q.chi ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hU := ROTCM.u1e Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hX : ∀ (b : Bool) (s : Finset (CPFVtx Q.B)), s.image (XiVtx.mk b) ∈ Xi Q.cs Q.chi ω k ↔ s ∈ cpf Q.cs Q.chi := F74.xi_half_faces Q.cs Q.chi ω k hU
  have hact : ∀ (u : Q.G) {c : Finset (XiVtx Q.B)}, c ∈ Xi Q.cs Q.chi ω k → c.image (liftXi (act Q.cs u)) ∈ Xi Q.cs Q.chi ω k := fun u c hc =>
    Xi_row Q hω k hk (0, u) hc
  let ℋ : Set ((XiVtx Q.B → XiVtx Q.B) × (((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)))) := (fun g => (liftXi (act Q.cs g), rowL Q.chi (0, g))) '' D
  have hS : IsPureSym (xiRay Q.chi k) (Xi Q.cs Q.chi ω k) ℋ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨g, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact (ray_row Q.cs Q.chi k hk b (0, g) (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc ha)).1
    · rintro _ ⟨g, _, rfl⟩ c hc
      exact hact g hc
    · rintro c hc hinv _ ⟨g, hg, rfl⟩ ⟨b, v⟩ ha
      have h1 : liftXi (act Q.cs g) ⟨b, v⟩ ∈ c := by
        have := hinv _ ⟨g, hg, rfl⟩
        exact this ▸ Finset.mem_image_of_mem _ ha
      have h2 : ({act Q.cs g v, v} : Finset (CPFVtx Q.B)).image (XiVtx.mk b) ∈ Xi Q.cs Q.chi ω k := by
        refine hF.1.2 c hc _ fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact h1
        · rw [Finset.mem_singleton.1 hy]; exact ha
      have h3 := root_inj Q ((hX b _).1 h2) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) rfl
      change (⟨b, act Q.cs g v⟩ : XiVtx Q.B) = ⟨b, v⟩
      rw [h3]
  have hT := fixed_fan hF hS
  have e1 : fixF (Xi Q.cs Q.chi ω k) ℋ = xiOn Q ω k D := by
    ext c
    rw [mem_fixF, mem_xiOn]
    refine and_congr_right fun _ => ⟨fun h v hv => ?_, ?_⟩
    · rw [mem_fixSet]
      exact fun g hg => (act_fix_iff Q g v).1 (h _ ⟨g, hg, rfl⟩ v hv)
    · rintro h _ ⟨g, hg, rfl⟩ v hv
      exact (act_fix_iff Q g v).2 ((mem_fixSet Q D _).1 (h v hv) g hg)
  have hrow : ∀ (g : Q.G) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)), rowL Q.chi (0, g) z =
      (F16.CoxeterSystem.geometricRepresentation Q.cs g z.1, F16.CoxeterSystem.geometricRepresentation Q.cs g z.2) := by
    intro g z
    change rotL Q.B (2 * Real.pi * ((0 : ℕ) : ℝ) / ((Q.chi.order : ℝ) + 2)) (F16.CoxeterSystem.geometricRepresentation Q.cs g z.1, F16.CoxeterSystem.geometricRepresentation Q.cs g z.2) = _
    simp [rotL_apply]
  have e2 : fixE (⊤ : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) ℋ = (fixSet Q.cs D).prod (fixSet Q.cs D) := by
    ext z
    rw [mem_fixE, Submodule.mem_prod, mem_fixSet, mem_fixSet]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨fun g hg => by have := h _ ⟨g, hg, rfl⟩; rw [hrow] at this; exact congrArg Prod.fst this,
        fun g hg => by have := h _ ⟨g, hg, rfl⟩; rw [hrow] at this; exact congrArg Prod.snd this⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      change rowL Q.chi (0, g) z = z
      rw [hrow]
      exact Prod.ext (h1 g hg) (h2 g hg)
  rw [e1, e2] at hT
  refine ⟨hT, fun b s => ?_, fun u hu c hc => ?_⟩
  · unfold cpfOn
    rw [mem_xiOn, hX, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h v hv => h ⟨b, v⟩ (Finset.mem_image_of_mem _ hv), fun h x hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    exact h v hv
  · obtain ⟨h1, h2⟩ := mem_xiOn.1 hc
    refine mem_xiOn.2 ⟨hact u h1, fun x hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    exact hu _ (h2 v hv)

end FUSSFIX

/-! # Laminar families of sets are determined by their sizes -/

namespace FUSSFIX

open Finset

section Tree

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] [Nonempty β]

/-- two subsets of `Ω` do not cross: one of the four regions is empty -/
def NC (Ω A A' : Finset α) : Prop := A ⊆ A' ∨ A' ⊆ A ∨ Disjoint A A' ∨ Ω ⊆ A ∪ A'

/-- `|Ω| = |Ω'|`, `|A i| = |S i|`, `|A i ∩ A j| = |S i ∩ S j|`. Then one bijection of `Ω` onto
`Ω'` maps each `A i` onto `S i`. -/
theorem tree (I : Finset ι) : ∀ (Ω : Finset α) (Ω' : Finset β) (A : ι → Finset α) (S : ι → Finset β), Ω.card = Ω'.card → (∀ i ∈ I, A i ⊆ Ω) → (∀ i ∈ I, S i ⊆ Ω') →
    (∀ i ∈ I, ∀ j ∈ I, NC Ω (A i) (A j)) → (∀ i ∈ I, ∀ j ∈ I, (A i ∩ A j).card = (S i ∩ S j).card) →
    ∃ f : α → β, Set.InjOn f Ω ∧ Ω.image f = Ω' ∧ ∀ i ∈ I, (A i).image f = S i := by
  induction I using Finset.strongInduction with
  | H I ih =>
    intro Ω Ω' A S hΩ hA hS hN hc
    have hcA : ∀ i ∈ I, (A i).card = (S i).card := fun i hi => by have := hc i hi i hi; rwa [inter_self, inter_self] at this
    rcases I.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨e⟩ : Nonempty (Ω ≃ Ω') := ⟨Finset.equivOfCardEq hΩ⟩
      rcases Ω.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
      · have : Ω' = ∅ := by rw [← Finset.card_eq_zero, ← hΩ, Finset.card_empty]
        subst this
        exact ⟨fun _ => Classical.arbitrary β, by simp, by simp, by simp⟩
      · refine ⟨fun a => if h : a ∈ Ω then (e ⟨a, h⟩ : β) else (e ⟨a0, ha0⟩ : β), ?_, ?_, by simp⟩
        · intro a ha b hb h
          have ha' : a ∈ Ω := ha
          have hb' : b ∈ Ω := hb
          simp only [dif_pos ha', dif_pos hb'] at h
          exact congrArg Subtype.val (e.injective (Subtype.ext h))
        · ext b
          simp only [mem_image]
          constructor
          · rintro ⟨a, ha, rfl⟩; rw [dif_pos ha]; exact (e ⟨a, ha⟩).2
          · intro hb
            refine ⟨(e.symm ⟨b, hb⟩ : α), (e.symm ⟨b, hb⟩).2, ?_⟩
            rw [dif_pos (e.symm ⟨b, hb⟩).2]; simp
    · -- the smallest set among the `A i` and their complements
      let P : ι × Bool → Finset α := fun p => if p.2 then A p.1 else Ω \ A p.1
      let P' : ι × Bool → Finset β := fun p => if p.2 then S p.1 else Ω' \ S p.1
      obtain ⟨⟨i, b⟩, hib, hmin⟩ := Finset.exists_min_image (I ×ˢ (univ : Finset Bool)) (fun p => (P p).card) (hne.product univ_nonempty)
      have hi : i ∈ I := (mem_product.1 hib).1
      set X := P (i, b) with hX
      set Y := P' (i, b) with hY
      have hXΩ : X ⊆ Ω := by rw [hX]; cases b <;> simp [P, hA i hi]
      have hYΩ : Y ⊆ Ω' := by rw [hY]; cases b <;> simp [P', hS i hi]
      have hXj : ∀ j ∈ I, (X ∩ A j).card = (Y ∩ S j).card := by
        intro j hj
        rw [hX, hY]
        cases b
        · have h1 : (Ω \ A i) ∩ A j = A j \ (A i ∩ A j) := by
            ext x; simp only [mem_inter, mem_sdiff]; constructor
            · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, fun h => h2 h.1⟩
            · rintro ⟨h3, h2⟩; exact ⟨⟨hA j hj h3, fun h => h2 ⟨h, h3⟩⟩, h3⟩
          have h2 : (Ω' \ S i) ∩ S j = S j \ (S i ∩ S j) := by
            ext x; simp only [mem_inter, mem_sdiff]; constructor
            · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, fun h => h2 h.1⟩
            · rintro ⟨h3, h2⟩; exact ⟨⟨hS j hj h3, fun h => h2 ⟨h, h3⟩⟩, h3⟩
          change ((Ω \ A i) ∩ A j).card = ((Ω' \ S i) ∩ S j).card
          rw [h1, h2, card_sdiff_of_subset inter_subset_right, card_sdiff_of_subset inter_subset_right, hc i hi j hj, hcA j hj]
        · exact hc i hi j hj
      have hXY : X.card = Y.card := by
        rw [hX, hY]
        cases b
        · change (Ω \ A i).card = (Ω' \ S i).card
          rw [card_sdiff_of_subset (hA i hi), card_sdiff_of_subset (hS i hi), hΩ, hcA i hi]
        · exact hcA i hi
      -- `X` lies on one side of each `A j`
      have hside : ∀ j ∈ I, X ⊆ A j ∨ Disjoint X (A j) := by
        intro j hj
        have m1 : X.card ≤ (A j).card := hmin (j, true) (mem_product.2 ⟨hj, mem_univ _⟩)
        have m2 : X.card ≤ (Ω \ A j).card := hmin (j, false) (mem_product.2 ⟨hj, mem_univ _⟩)
        have key : ∀ Z : Finset α, Z ⊆ X → X.card ≤ Z.card → X = Z := fun Z h1 h2 => (eq_of_subset_of_card_le h1 h2).symm
        have hAi := hA i hi
        have hAj := hA j hj
        cases b
        · have e : X = Ω \ A i := rfl
          rcases hN i hi j hj with h | h | h | h
          · right
            rw [key (Ω \ A j) (e ▸ sdiff_subset_sdiff (Subset.refl _) h) m2]
            exact sdiff_disjoint
          · right
            rw [e]; exact (sdiff_disjoint).mono_right h
          · left
            exact (key (A j) (e ▸ fun x hx => mem_sdiff.2 ⟨hAj hx, fun hx' => disjoint_left.1 h hx' hx⟩) m1).subset
          · left
            rw [e]; intro x hx
            obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
            exact (mem_union.1 (h h1)).resolve_left h2
        · have e : X = A i := rfl
          rcases hN i hi j hj with h | h | h | h
          · left; rw [e]; exact h
          · left; exact (key (A j) (e ▸ h) m1).subset
          · right; rw [e]; exact h
          · right
            rw [key (Ω \ A j) (e ▸ fun x hx => (mem_union.1 (h (mem_sdiff.1 hx).1)).resolve_right (mem_sdiff.1 hx).2) m2]
            exact sdiff_disjoint
      have hside' : ∀ j ∈ I, (X ⊆ A j ∧ Y ⊆ S j) ∨ (Disjoint X (A j) ∧ Disjoint Y (S j)) := by
        intro j hj
        have h0 := hXj j hj
        rcases hside j hj with h | h
        · left
          refine ⟨h, ?_⟩
          rw [inter_eq_left.2 h] at h0
          exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by omega))
        · right
          refine ⟨h, ?_⟩
          rw [disjoint_iff_inter_eq_empty.1 h, card_empty] at h0
          exact disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h0.symm)
      -- the rest
      obtain ⟨f, hf1, hf2, hf3⟩ := ih (I.erase i) (erase_ssubset hi) (Ω \ X) (Ω' \ Y) (fun j => A j \ X) (fun j => S j \ Y)
        (by rw [card_sdiff_of_subset hXΩ, card_sdiff_of_subset hYΩ, hΩ, hXY])
        (fun j hj => sdiff_subset_sdiff (hA j (mem_of_mem_erase hj)) (Subset.refl _)) (fun j hj => sdiff_subset_sdiff (hS j (mem_of_mem_erase hj)) (Subset.refl _))
        (by
          intro j hj l hl
          rcases hN j (mem_of_mem_erase hj) l (mem_of_mem_erase hl) with h | h | h | h
          · exact Or.inl (sdiff_subset_sdiff h (Subset.refl _))
          · exact Or.inr (Or.inl (sdiff_subset_sdiff h (Subset.refl _)))
          · exact Or.inr (Or.inr (Or.inl (h.mono sdiff_subset sdiff_subset)))
          · refine Or.inr (Or.inr (Or.inr fun x hx => ?_))
            obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
            rcases mem_union.1 (h h1) with h3 | h3
            · exact mem_union_left _ (mem_sdiff.2 ⟨h3, h2⟩)
            · exact mem_union_right _ (mem_sdiff.2 ⟨h3, h2⟩))
        (by
          intro j hj l hl
          have hj' := mem_of_mem_erase hj
          have hl' := mem_of_mem_erase hl
          have e1 : (A j \ X) ∩ (A l \ X) = (A j ∩ A l) \ X := by ext x; simp only [mem_inter, mem_sdiff]; tauto
          have e2 : (S j \ Y) ∩ (S l \ Y) = (S j ∩ S l) \ Y := by ext x; simp only [mem_inter, mem_sdiff]; tauto
          rw [e1, e2]
          have h0 := hc j hj' l hl'
          rcases hside' j hj' with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · rcases hside' l hl' with ⟨b1, b2⟩ | ⟨b1, b2⟩
            · rw [card_sdiff_of_subset (subset_inter a1 b1), card_sdiff_of_subset (subset_inter a2 b2), h0, hXY]
            · rw [sdiff_eq_self_of_disjoint (b1.symm.mono_left inter_subset_right), sdiff_eq_self_of_disjoint (b2.symm.mono_left inter_subset_right), h0]
          · rw [sdiff_eq_self_of_disjoint (a1.symm.mono_left inter_subset_left), sdiff_eq_self_of_disjoint (a2.symm.mono_left inter_subset_left), h0])
      obtain ⟨g, hg1, hg2, -⟩ := ih ∅ (Finset.empty_ssubset.2 hne) X Y (fun _ => ∅) (fun _ => ∅) hXY (by simp) (by simp) (by simp) (by simp)
      let F : α → β := fun a => if a ∈ X then g a else f a
      have FX : ∀ Z : Finset α, Z ⊆ X → Z.image F = Z.image g := fun Z hZ => image_congr fun a ha => by
        have : a ∈ X := hZ ha
        simp only [F, if_pos this]
      have FO : ∀ Z : Finset α, Disjoint X Z → Z.image F = Z.image f := fun Z hZ => image_congr fun a ha => by
        have : a ∉ X := fun h => disjoint_left.1 hZ h ha
        simp only [F, if_neg this]
      have hsplit : ∀ Z : Finset α, X ⊆ Z → Z.image F = Y ∪ (Z \ X).image f := by
        intro Z hZ
        conv_lhs => rw [← union_sdiff_of_subset hZ]
        rw [image_union, FX X (Subset.refl _), hg2, FO _ disjoint_sdiff]
      refine ⟨F, ?_, ?_, ?_⟩
      · intro a ha c hcc h
        have ha' : a ∈ Ω := ha
        have hc' : c ∈ Ω := hcc
        have mY : ∀ z ∈ X, g z ∈ Y := fun z hz => hg2 ▸ mem_image_of_mem _ hz
        have mO : ∀ z ∈ Ω, z ∉ X → f z ∈ Ω' \ Y := fun z hz hzX => hf2 ▸ mem_image_of_mem _ (mem_sdiff.2 ⟨hz, hzX⟩)
        by_cases h1 : a ∈ X <;> by_cases h2 : c ∈ X <;> simp only [F, h1, h2, if_true, if_false] at h
        · exact hg1 h1 h2 h
        · exact absurd (mY a h1) (h ▸ (mem_sdiff.1 (mO c hc' h2)).2)
        · exact absurd (mY c h2) (h ▸ (mem_sdiff.1 (mO a ha' h1)).2)
        · exact hf1 (mem_coe.2 (mem_sdiff.2 ⟨ha', h1⟩)) (mem_coe.2 (mem_sdiff.2 ⟨hc', h2⟩)) h
      · rw [hsplit Ω hXΩ, hf2, union_sdiff_of_subset hYΩ]
      · intro j hj
        by_cases hji : j = i
        · subst hji
          cases b
          · have e : X = Ω \ A j := rfl
            have e' : Y = Ω' \ S j := rfl
            have hd : Disjoint X (A j) := e ▸ sdiff_disjoint
            rw [FO _ hd]
            have h1 : Ω \ X = A j := by rw [e]; exact _root_.sdiff_sdiff_eq_self (hA j hi)
            have h2 : Ω' \ Y = S j := by rw [e']; exact _root_.sdiff_sdiff_eq_self (hS j hi)
            rw [← h1, hf2, h2]
          · have e : X = A j := rfl
            have e' : Y = S j := rfl
            rw [← e, FX X (Subset.refl _), hg2, e']
        · have hj' : j ∈ I.erase i := mem_erase.2 ⟨hji, hj⟩
          have h3 := hf3 j hj'
          rcases hside' j hj with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · rw [hsplit _ a1]
            rw [show (A j \ X).image f = S j \ Y from h3, union_sdiff_of_subset a2]
          · rw [FO _ a1]
            have h4 : (A j \ X).image f = S j \ Y := h3
            rwa [sdiff_eq_self_of_disjoint a1.symm, sdiff_eq_self_of_disjoint a2.symm] at h4

end Tree

end FUSSFIX

/-! # The letters of type A and the place model -/

namespace FUSSFIX

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL Finset

theorem irr_typeA {n : ℕ} (hn : 0 < n) : IsIrreducible (CoxeterMatrix.A n) := by
  let o : Fin n := ⟨0, hn⟩
  have adj : ∀ {i j : Fin n}, i.val + 1 = j.val → (coxeterGraph (CoxeterMatrix.A n)).Adj i j := by
    intro i j h
    have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl (by simp [CoxeterMatrix.A, hij, h])⟩
  have reach : ∀ z : Fin n, (coxeterGraph (CoxeterMatrix.A n)).Reachable o z := by
    rintro ⟨z, hz⟩
    induction z with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ z ih =>
      have hz' : z < n := by omega
      exact (ih hz').trans (adj (i := ⟨z, hz'⟩) (j := ⟨z + 1, hz⟩) rfl).reachable
  let _ : Nonempty (Fin n) := ⟨o⟩
  exact ⟨inferInstance, { preconnected := fun u v => (reach u).symm.trans (reach v) }⟩

section Letters

variable {n : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs)

local notation "V" => (Fin n →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bil" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n)

theorem formA (i j : Fin n) : bil (simpleRoot i) (simpleRoot j) = if i = j then 1 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -(1 / 2) else 0 := by
  have h : bil (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / (CoxeterMatrix.A n) i j) := by
    simp [F16.CoxeterMatrix.geometricForm, simpleRoot]
  rw [h]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    by_cases ha : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · rw [if_pos ha, show (CoxeterMatrix.A n) i j = 3 by
        simp only [CoxeterMatrix.A, Matrix.of_apply]; rw [if_neg hij, if_pos (by rcases ha with h | h <;> simp [h])]]
      norm_num [Real.cos_pi_div_three]
    · rw [if_neg ha, show (CoxeterMatrix.A n) i j = 2 by
        simp only [CoxeterMatrix.A, Matrix.of_apply]; rw [if_neg hij, if_neg (by tauto)]]
      norm_num [Real.cos_pi_div_two]

include cs χ in
theorem form_fund (i j : Fin n) : bil (simpleRoot i) (TWM.fundW (CoxeterMatrix.A n) j) = if i = j then 1 / 2 else 0 := by
  have hn : 0 < n := i.pos
  let Q : F18.CoxFactor := ⟨Fin n, CoxeterMatrix.A n, W, cs, P1MKB.swapC χ, irr_typeA hn⟩
  have h := FUSSPL.fund_eq Q (χ := χ) rfl (m := 1) le_rfl j
  have h2 := FUSSRAY.bf_om Q i j
  rw [← h] at h2
  exact h2

/-- `ω_j`, with `ω_j = 0` for `j` outside `0, ..., n - 1` -/
noncomputable def om' (n : ℕ) (j : ℤ) : Fin n →₀ ℝ := if h : 0 ≤ j ∧ j < n then TWM.fundW (CoxeterMatrix.A n) ⟨j.toNat, by omega⟩ else 0

theorem om'_nat (i : Fin n) : om' n (i : ℕ) = TWM.fundW (CoxeterMatrix.A n) i := by
  unfold om'
  rw [dif_pos ⟨by omega, by exact_mod_cast i.2⟩]; congr 1

theorem om'_out {j : ℤ} (h : ¬ (0 ≤ j ∧ j < n)) : om' n j = 0 := by unfold om'; rw [dif_neg h]

include cs χ in
theorem form_om' (i : Fin n) (j : ℤ) : bil (simpleRoot i) (om' n j) = if (i : ℤ) = j then 1 / 2 else 0 := by
  by_cases h : 0 ≤ j ∧ j < n
  · unfold om'
    rw [dif_pos h, form_fund cs χ]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · rw [e]; simp [h.1]
    · apply Fin.ext; simp only; omega
  · rw [om'_out h, map_zero, if_neg]
    rintro rfl
    exact h ⟨by omega, by exact_mod_cast i.2⟩

include cs χ in
theorem root_om (i : Fin n) : simpleRoot i = (2 : ℝ) • om' n (i : ℤ) - om' n ((i : ℤ) + 1) - om' n ((i : ℤ) - 1) := by
  apply LD1Aux.gram_ext cs
  intro k
  rw [map_sub, map_sub, map_smul, form_om' cs χ, form_om' cs χ, form_om' cs χ, formA]
  by_cases h1 : k = i
  · subst h1; rw [if_pos rfl, if_pos rfl, if_neg (by omega), if_neg (by omega)]; norm_num
  · have h1' : (k : ℤ) ≠ i := fun h => h1 (Fin.ext (by exact_mod_cast h))
    rw [if_neg h1, if_neg h1']
    by_cases h2 : (k : ℕ) + 1 = i
    · rw [if_pos (Or.inl h2), if_neg (by omega), if_pos (by omega)]; norm_num
    · by_cases h3 : (i : ℕ) + 1 = k
      · rw [if_pos (Or.inr h3), if_pos (by omega), if_neg (by omega)]; norm_num
      · rw [if_neg (by tauto), if_neg (by omega), if_neg (by omega)]; norm_num

theorem Fw_succ (t : ℤ) : Fw χ (t + 1) = Fw χ t * χ.prod (decide (t % 2 = 1)) := by
  unfold Fw
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) / 2 = t / 2 by omega, if_neg (by omega), if_pos h, decide_eq_false (by omega), mul_one]
  · rw [show (t + 1) / 2 = t / 2 + 1 by omega, if_pos (by omega), if_neg (by omega), decide_eq_true h, zpow_add_one, mul_one, mul_assoc]

/-- `F_t ω_j` -/
noncomputable def Lt (t j : ℤ) : V := ρ (Fw χ t) (om' n j)

theorem Lt_succ (t j : ℤ) : Lt cs χ (t + 1) j = ρ (Fw χ t) (ρ (χ.prod (decide (t % 2 = 1))) (om' n j)) := by
  unfold Lt; rw [Fw_succ, F16.Glue.geometricRepresentation_mul_apply]

theorem fix_om (b : Bool) (i : Fin n) (h : χ.colour i ≠ b) : ρ (χ.prod b) (om' n (i : ℕ)) = om' n (i : ℕ) := by
  rw [om'_nat]
  exact F53.WtApi.prod_fix_of_colour_ne cs χ (fun k l hkl => by rw [form_fund cs χ, if_neg hkl]) b i h

theorem flip_om (b : Bool) (i : Fin n) (h : χ.colour i = b) : ρ (χ.prod b) (om' n (i : ℕ)) = om' n (i : ℕ) - simpleRoot i := by
  have h1 := F53.WtApi.prod_flip_of_colour_eq cs χ (ω := fun j => (2 : ℝ) • TWM.fundW (CoxeterMatrix.A n) j)
    (fun l => by rw [map_smul, form_fund cs χ, if_pos rfl]; norm_num) (fun k l hkl => by rw [map_smul, form_fund cs χ, if_neg hkl, smul_zero]) b i h
  simp only [map_smul] at h1
  rw [om'_nat]
  have h2 := congrArg (fun v : V => (1 / 2 : ℝ) • v) h1
  simp only [smul_sub, smul_smul] at h2
  norm_num at h2
  exact h2

/-- colours alternate along the path -/
theorem col_alt (i j : Fin n) (h : (i : ℕ) + 1 = j) : χ.colour j = !χ.colour i := by
  by_contra hc
  have he : χ.colour i = χ.colour j := by
    revert hc; cases χ.colour i <;> cases χ.colour j <;> simp
  have h1 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (i := i) (j := j) (fun e => by subst e; omega) he
  rw [formA, if_neg (fun e => by subst e; omega), if_pos (Or.inl h)] at h1
  norm_num at h1

/-- `0` or `1`: the colour of the first node -/
def c0 (hn : 0 < n) : ℤ := if χ.colour ⟨0, hn⟩ then 1 else 0

theorem c0_cases (hn : 0 < n) : c0 cs χ hn = 0 ∨ c0 cs χ hn = 1 := by unfold c0; split_ifs <;> simp

theorem col_eq (hn : 0 < n) (i : Fin n) : χ.colour i = decide ((c0 cs χ hn + (i : ℕ)) % 2 = 1) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => unfold c0; cases h : χ.colour ⟨0, hn⟩ <;> simp [h]
  | succ i ih =>
    rw [col_alt cs χ ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl, ih (by omega)]
    simp only
    by_cases h : (c0 cs χ hn + (i : ℤ)) % 2 = 1
    · rw [decide_eq_true h, decide_eq_false (by push_cast; omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by push_cast; omega)]; rfl

/-- the mesh relation -/
theorem mesh (hn : 0 < n) (t : ℤ) (i : Fin n) (ht : (t - c0 cs χ hn - (i : ℕ)) % 2 = 0) :
    Lt cs χ (t + 2) (i : ℕ) + Lt cs χ t (i : ℕ) = Lt cs χ (t + 1) ((i : ℕ) + 1) + Lt cs χ (t + 1) ((i : ℕ) - 1) ∧
      ρ (Fw χ t) (simpleRoot i) = Lt cs χ t (i : ℕ) - Lt cs χ (t + 2) (i : ℕ) := by
  have hcol : χ.colour i = decide (t % 2 = 1) := by rw [col_eq cs χ hn]; exact decide_eq_decide.2 (by omega)
  have h2 : Lt cs χ (t + 2) (i : ℕ) = ρ (Fw χ t) (om' n (i : ℕ) - simpleRoot i) := by
    rw [show t + 2 = t + 1 + 1 by ring, Lt_succ, fix_om, Fw_succ, F16.Glue.geometricRepresentation_mul_apply, flip_om _ _ _ _ hcol]
    rw [hcol]
    by_cases h : t % 2 = 1
    · rw [decide_eq_true h, decide_eq_false (by omega)]; decide
    · rw [decide_eq_false h, decide_eq_true (by omega)]; decide
  have h3 : ∀ j : ℤ, (j = (i : ℕ) + 1 ∨ j = (i : ℕ) - 1) → Lt cs χ (t + 1) j = ρ (Fw χ t) (om' n j) := by
    intro j hj
    rw [Lt_succ]
    by_cases h : 0 ≤ j ∧ j < n
    · have e : j = ((⟨j.toNat, by omega⟩ : Fin n) : ℕ) := by simp [h.1]
      rw [e, fix_om]
      rw [← hcol]
      rcases hj with hj | hj
      · rw [col_alt cs χ i ⟨j.toNat, by omega⟩ (by simp only; omega)]; simp
      · rw [col_alt cs χ ⟨j.toNat, by omega⟩ i (by simp only; omega)]; simp
    · rw [om'_out h, map_zero]
  have h1 := root_om cs χ i
  constructor
  · rw [h2, h3 _ (Or.inl rfl), h3 _ (Or.inr rfl)]
    unfold Lt
    rw [← map_add, ← map_add, h1]
    congr 1
    module
  · rw [h2]; unfold Lt; rw [← map_sub]; congr 1; abel

/-- the letter at the integer position `a` -/
noncomputable def ez (hn : 0 < n) (a : ℤ) : V := Lt cs χ (2 * a + c0 cs χ hn) 0

theorem Lt_out (t j : ℤ) (h : ¬ (0 ≤ j ∧ j < n)) : Lt cs χ t j = 0 := by unfold Lt; rw [om'_out h, map_zero]

theorem sum_Ico_split {M : Type*} [AddCommGroup M] (f : ℤ → M) {a b : ℤ} (h : a < b) : ∑ p ∈ Ico a b, f p = f a + ∑ p ∈ Ico (a + 1) b, f p := by
  rw [← Finset.sum_insert (by simp)]
  congr 1
  ext p; simp only [mem_Ico, mem_insert]; omega

theorem sum_Ico_split' {M : Type*} [AddCommGroup M] (f : ℤ → M) {a b : ℤ} (h : a < b) : ∑ p ∈ Ico a b, f p = ∑ p ∈ Ico a (b - 1), f p + f (b - 1) := by
  rw [add_comm, ← Finset.sum_insert (by simp)]
  congr 1
  ext p; simp only [mem_Ico, mem_insert]; omega

/-- **the weights are the sums of the letters over arcs** -/
theorem Lt_sum (hn : 0 < n) (j : ℕ) : j ≤ n → ∀ a b : ℤ, b - a = j + 1 → Lt cs χ (a + b - 1 + c0 cs χ hn) j = ∑ p ∈ Ico a b, ez cs χ hn p := by
  induction j using Nat.twoStepInduction with
  | zero =>
    intro _ a b hab
    obtain rfl : b = a + 1 := by push_cast at hab; omega
    rw [show Ico a (a + 1) = {a} by ext; simp only [mem_Ico, mem_singleton]; omega, sum_singleton]
    unfold ez; congr 1; ring
  | one =>
    intro _ a b hab
    obtain rfl : b = a + 2 := by push_cast at hab; omega
    have h := (mesh cs χ hn (2 * a + c0 cs χ hn) ⟨0, hn⟩ (by simp)).1
    simp only [Nat.cast_zero, zero_add, zero_sub] at h
    rw [Lt_out cs χ _ (-1) (by omega), add_zero] at h
    rw [sum_Ico_split _ (by omega), show Ico (a + 1) (a + 2) = {a + 1} by ext; simp only [mem_Ico, mem_singleton]; omega, sum_singleton]
    unfold ez
    rw [show a + (a + 2) - 1 + c0 cs χ hn = 2 * a + c0 cs χ hn + 1 by ring, show 2 * (a + 1) + c0 cs χ hn = 2 * a + c0 cs χ hn + 2 by ring, add_comm (Lt cs χ (2 * a + c0 cs χ hn) 0), h]
    simp
  | more j ih1 ih2 =>
    intro hj a b hab
    push_cast at hab
    have h := (mesh cs χ hn (a + b - 1 + c0 cs χ hn - 1) ⟨j + 1, by omega⟩ (by simp only; push_cast; omega)).1
    simp only at h
    have e1 := ih2 (by omega) (a + 1) b (by push_cast; omega)
    have e2 := ih2 (by omega) a (b - 1) (by push_cast; omega)
    have e3 := ih1 (by omega) (a + 1) (b - 1) (by omega)
    rw [show a + b - 1 + c0 cs χ hn - 1 + 2 = a + 1 + b - 1 + c0 cs χ hn by ring, show a + b - 1 + c0 cs χ hn - 1 = a + (b - 1) - 1 + c0 cs χ hn by ring, e1, e2,
      show a + (b - 1) - 1 + c0 cs χ hn + 1 = a + b - 1 + c0 cs χ hn by ring, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℕ) by push_cast; ring,
      show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) by push_cast; ring] at h
    rw [show a + 1 + (b - 1) - 1 + c0 cs χ hn = a + b - 1 + c0 cs χ hn by ring] at e3
    rw [e3] at h
    rw [eq_sub_of_add_eq h.symm, sum_Ico_split _ (show a < b by omega), sum_Ico_split _ (show a < b - 1 by omega)]
    abel

theorem ez_sum_zero (hn : 0 < n) (a : ℤ) : ∑ p ∈ Ico a (a + n + 1), ez cs χ hn p = 0 := by
  rw [← Lt_sum cs χ hn n le_rfl a (a + n + 1) (by ring)]
  exact Lt_out cs χ _ _ (by omega)

theorem ez_period (hn : 0 < n) (a : ℤ) : ez cs χ hn (a + n + 1) = ez cs χ hn a := by
  have h1 := ez_sum_zero cs χ hn a
  have h2 := ez_sum_zero cs χ hn (a + 1)
  rw [sum_Ico_split _ (by omega)] at h1
  rw [sum_Ico_split' _ (by omega), show a + 1 + (n : ℤ) + 1 - 1 = a + n + 1 by ring] at h2
  rw [← sub_eq_zero]
  have := congrArg₂ (· - ·) h2 h1
  simp only [sub_zero] at this
  rw [← this]; abel

end Letters

end FUSSFIX

/-! # The letters of type A, indexed by residues -/

namespace FUSSFIX

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL Finset

section Letters

variable {n : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (hn : 0 < n)

local notation "V" => (Fin n →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bil" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n)

/-- the letter of a residue modulo `n + 1` -/
noncomputable def lz (p : ZMod (n + 1)) : V := ez cs χ hn (p.val : ℤ)

theorem ez_mul (a k : ℤ) : ez cs χ hn (a + k * (n + 1)) = ez cs χ hn a := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← ih, show a + ((k : ℤ) + 1) * (n + 1) = a + k * (n + 1) + n + 1 by ring, ez_period]
  | pred k ih => rw [← ih, ← ez_period cs χ hn (a + (-(k : ℤ) - 1) * (n + 1))]; congr 1; ring

theorem lz_cast (a : ℤ) : lz cs χ hn (a : ZMod (n + 1)) = ez cs χ hn a := by
  unfold lz
  have h : (((a : ZMod (n + 1)).val : ℤ)) = a % ((n + 1 : ℕ) : ℤ) := ZMod.val_intCast a
  rw [h, ← ez_mul cs χ hn (a % ((n + 1 : ℕ) : ℤ)) (a / ((n + 1 : ℕ) : ℤ))]
  congr 1
  have := Int.emod_add_mul_ediv a ((n + 1 : ℕ) : ℤ)
  push_cast at this ⊢
  linarith

theorem om_sum (j : ℕ) (hj : j ≤ n) (a b : ℤ) (hab : b - a = j + 1) (ht : a + b - 1 + c0 cs χ hn = 0 ∨ a + b - 1 + c0 cs χ hn = 1) :
    om' n (j : ℤ) = ∑ p ∈ Ico a b, ez cs χ hn p := by
  rw [← Lt_sum cs χ hn j hj a b hab]
  unfold Lt
  rcases ht with h | h
  · rw [h, show Fw χ 0 = 1 by simp [Fw], F16.Glue.geometricRepresentation_one_apply]
  · rw [h, show Fw χ 1 = χ.prod false by simp [Fw]]
    by_cases hjn : j < n
    · have := fix_om cs χ false ⟨j, hjn⟩ (by rw [col_eq cs χ hn, decide_eq_true (by simp only; omega)]; decide)
      exact this.symm
    · rw [om'_out (by omega), map_zero]

/-- the position of the `j`-th standard letter -/
def Pj (j : ℕ) : ℤ := if c0 cs χ hn = 0 then (if j % 2 = 0 then -((j / 2 : ℕ) : ℤ) else ((j / 2 : ℕ) : ℤ) + 1) else (if j % 2 = 0 then ((j / 2 : ℕ) : ℤ) else -((j / 2 : ℕ) : ℤ) - 1)

theorem ez_P (j : ℕ) (hj : j ≤ n) : ez cs χ hn (Pj cs χ hn j) = om' n (j : ℤ) - om' n ((j : ℤ) - 1) := by
  have key : ∀ a b : ℤ, b - a = j + 1 → (a + b - 1 + c0 cs χ hn = 0 ∨ a + b - 1 + c0 cs χ hn = 1) →
      (a + 1 + b - 1 + c0 cs χ hn = 0 ∨ a + 1 + b - 1 + c0 cs χ hn = 1 → ez cs χ hn a = om' n (j : ℤ) - om' n ((j : ℤ) - 1)) ∧
      (a + b - 2 + c0 cs χ hn = 0 ∨ a + b - 2 + c0 cs χ hn = 1 → ez cs χ hn (b - 1) = om' n (j : ℤ) - om' n ((j : ℤ) - 1)) := by
    intro a b hab ht
    have h1 := om_sum cs χ hn j hj a b hab ht
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · obtain rfl : b = a + 1 := by push_cast at hab; omega
      have h0 : om' n (((0 : ℕ) : ℤ) - 1) = 0 := om'_out (by omega)
      rw [h0, h1, show Ico a (a + 1) = {a} by ext; simp only [mem_Ico, mem_singleton]; omega, sum_singleton, sub_zero]
      exact ⟨fun _ => rfl, fun _ => by congr 1; ring⟩
    · have e : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
      constructor
      · intro h
        rw [e, om_sum cs χ hn (j - 1) (by omega) (a + 1) b (by omega) h, h1, sum_Ico_split _ (by omega)]; abel
      · intro h
        rw [e, om_sum cs χ hn (j - 1) (by omega) a (b - 1) (by omega) (by rcases h with h | h <;> [left; right] <;> linarith), h1, sum_Ico_split' _ (by omega)]; abel
  unfold Pj
  rcases c0_cases cs χ hn with h | h
  · rw [if_pos h]
    by_cases hp : j % 2 = 0
    · rw [if_pos hp]
      exact (key (-((j / 2 : ℕ) : ℤ)) (((j / 2 : ℕ) : ℤ) + 1) (by omega) (by omega)).1 (by omega)
    · rw [if_neg hp]
      have := (key (-((j / 2 : ℕ) : ℤ)) (((j / 2 : ℕ) : ℤ) + 2) (by omega) (by omega)).2 (by omega)
      rwa [show ((j / 2 : ℕ) : ℤ) + 2 - 1 = ((j / 2 : ℕ) : ℤ) + 1 by ring] at this
  · rw [if_neg (by omega)]
    by_cases hp : j % 2 = 0
    · rw [if_pos hp]
      have := (key (-((j / 2 : ℕ) : ℤ)) (((j / 2 : ℕ) : ℤ) + 1) (by omega) (by omega)).2 (by omega)
      rwa [add_sub_cancel_right] at this
    · rw [if_neg hp]
      exact (key (-((j / 2 : ℕ) : ℤ) - 1) (((j / 2 : ℕ) : ℤ) + 1) (by omega) (by omega)).1 (by omega)

/-- the residue of the `j`-th standard letter -/
def tau (j : Fin (n + 1)) : ZMod (n + 1) := (Pj cs χ hn j : ZMod (n + 1))

theorem tau_inj : Function.Injective (tau cs χ hn) := by
  intro i j h
  unfold tau at h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have hi := i.2
  have hj := j.2
  have hb : |Pj cs χ hn j - Pj cs χ hn i| < ((n + 1 : ℕ) : ℤ) := by
    rw [abs_lt]; unfold Pj; split_ifs <;> constructor <;> push_cast <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd h hb
  apply Fin.ext
  unfold Pj at h0
  split_ifs at h0 <;> omega

/-- the standard numbering of the letters -/
noncomputable def taue : Fin (n + 1) ≃ ZMod (n + 1) :=
  Equiv.ofBijective (tau cs χ hn) ((Fintype.bijective_iff_injective_and_card _).2 ⟨tau_inj cs χ hn, by rw [Fintype.card_fin, ZMod.card]⟩)

theorem lz_tau (j : Fin (n + 1)) : lz cs χ hn (taue cs χ hn j) = om' n ((j : ℕ) : ℤ) - om' n (((j : ℕ) : ℤ) - 1) := by
  change lz cs χ hn ((Pj cs χ hn j : ℤ) : ZMod (n + 1)) = _
  rw [lz_cast, ez_P cs χ hn j (by omega)]

theorem form_lz (i : Fin n) (j : Fin (n + 1)) : bil (simpleRoot i) (lz cs χ hn (taue cs χ hn j)) = (if j = i.castSucc then 1 / 2 else 0) - (if j = i.succ then 1 / 2 else 0) := by
  rw [lz_tau, map_sub, form_om' cs χ, form_om' cs χ]
  congr 1
  · exact if_congr ⟨fun h => Fin.ext (by simp only [Fin.val_castSucc]; omega), fun h => by rw [h]; simp⟩ rfl rfl
  · exact if_congr ⟨fun h => Fin.ext (by simp only [Fin.val_succ]; omega), fun h => by rw [h]; simp⟩ rfl rfl

theorem root_lz (i : Fin n) : simpleRoot i = lz cs χ hn (taue cs χ hn i.castSucc) - lz cs χ hn (taue cs χ hn i.succ) := by
  rw [lz_tau, lz_tau, root_om cs χ i]
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [show ((i : ℕ) + 1 : ℕ) - (1 : ℤ) = (i : ℕ) by push_cast; ring]
  push_cast; module

theorem simple_lz (i : Fin n) (j : Fin (n + 1)) :
    ρ (cs.simple i) (lz cs χ hn (taue cs χ hn j)) = lz cs χ hn (taue cs χ hn (Equiv.swap i.castSucc i.succ j)) := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [F16.Glue.geometricRepresentation_simple_apply, form_lz, root_lz cs χ hn i]
  by_cases h1 : j = i.castSucc
  · subst h1; rw [Equiv.swap_apply_left, if_pos rfl, if_neg hne]; norm_num
  · by_cases h2 : j = i.succ
    · subst h2; rw [Equiv.swap_apply_right, if_neg hne.symm, if_pos rfl]; norm_num
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h1, if_neg h2]; simp

/-- **`W` permutes the letters** -/
theorem perm_of (w : W) : ∃ σ : Equiv.Perm (ZMod (n + 1)), ∀ p, ρ w (lz cs χ hn p) = lz cs χ hn (σ p) := by
  induction w using cs.simple_induction with
  | simple i =>
    refine ⟨(taue cs χ hn).permCongr (Equiv.swap i.castSucc i.succ), fun p => ?_⟩
    have h := simple_lz cs χ hn i ((taue cs χ hn).symm p)
    rw [Equiv.apply_symm_apply] at h
    exact h
  | one => exact ⟨1, fun p => by rw [F16.Glue.geometricRepresentation_one_apply]; rfl⟩
  | mul w w' h h' =>
    obtain ⟨σ, hσ⟩ := h
    obtain ⟨σ', hσ'⟩ := h'
    exact ⟨σ * σ', fun p => by rw [F16.Glue.geometricRepresentation_mul_apply, hσ', hσ]; rfl⟩

/-- **each permutation of the letters comes from `W`** -/
theorem of_perm (σ : Equiv.Perm (ZMod (n + 1))) : ∃ w : W, ∀ p, ρ w (lz cs χ hn p) = lz cs χ hn (σ p) := by
  have h : ∀ π : Equiv.Perm (Fin (n + 1)), ∃ w : W, ∀ j, ρ w (lz cs χ hn (taue cs χ hn j)) = lz cs χ hn (taue cs χ hn (π j)) := by
    intro π
    have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hπ using Submonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨cs.simple i, simple_lz cs χ hn i⟩
    | one => exact ⟨1, fun j => by rw [F16.Glue.geometricRepresentation_one_apply]; rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨w, hw⟩ := hx
      obtain ⟨w', hw'⟩ := hy
      exact ⟨w * w', fun j => by rw [F16.Glue.geometricRepresentation_mul_apply, hw', hw]; rfl⟩
  obtain ⟨w, hw⟩ := h ((taue cs χ hn).symm.permCongr σ)
  refine ⟨w, fun p => ?_⟩
  have := hw ((taue cs χ hn).symm p)
  simpa [Equiv.permCongr_apply] using this

/-- **the only relation**: a combination of the letters is `0` only if all coefficients are equal -/
theorem ker_lz (x : ZMod (n + 1) → ℝ) (h : ∑ p, x p • lz cs χ hn p = 0) (p q : ZMod (n + 1)) : x p = x q := by
  have h1 : ∑ j, x (taue cs χ hn j) • lz cs χ hn (taue cs χ hn j) = 0 := by rw [← h]; exact Equiv.sum_comp (taue cs χ hn) fun p => x p • lz cs χ hn p
  have h2 : ∀ i : Fin n, x (taue cs χ hn i.castSucc) = x (taue cs χ hn i.succ) := by
    intro i
    have h3 := congrArg (bil (simpleRoot i)) h1
    rw [map_sum, map_zero] at h3
    simp only [map_smul, form_lz, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
    linarith
  have h3 : ∀ j : Fin (n + 1), x (taue cs χ hn j) = x (taue cs χ hn 0) := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← h2, ih]
  have h4 := h3 ((taue cs χ hn).symm p)
  have h5 := h3 ((taue cs χ hn).symm q)
  rw [Equiv.apply_symm_apply] at h4 h5
  rw [h4, h5]

theorem sum_lz : ∑ p, lz cs χ hn p = 0 := by
  rw [← Equiv.sum_comp (taue cs χ hn)]
  simp only [lz_tau]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => om' n (j : ℤ) - om' n ((j : ℤ) - 1)) (n + 1)]
  have : ∀ k : ℕ, ∑ j ∈ range (k + 1), (om' n (j : ℤ) - om' n ((j : ℤ) - 1)) = om' n (k : ℤ) := by
    intro k
    induction k with
    | zero => rw [sum_range_one, om'_out (j := ((0 : ℕ) : ℤ) - 1) (by omega), sub_zero]
    | succ k ih => rw [sum_range_succ, ih, show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring]; abel
  rw [this, om'_out (by omega)]

/-- the letters span -/
theorem span_lz (v : V) : ∃ x : ZMod (n + 1) → ℝ, v = ∑ p, x p • lz cs χ hn p := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [hx, hy, ← sum_add_distrib]; simp only [Pi.add_apply, add_smul]⟩
  | single i c =>
    refine ⟨Pi.single (taue cs χ hn i.castSucc) c - Pi.single (taue cs χ hn i.succ) c, ?_⟩
    have h : (Finsupp.single i c : V) = c • simpleRoot i := by simp [simpleRoot]
    rw [h, root_lz cs χ hn i, smul_sub]
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, Pi.single_apply, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true]

theorem lz_inj : Function.Injective (lz cs χ hn) := by
  intro p q h
  by_contra hpq
  have := ker_lz cs χ hn (Pi.single p 1 - Pi.single q 1) (by
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, Pi.single_apply, ite_smul, zero_smul, one_smul, sum_ite_eq', mem_univ, if_true, h, sub_self]) p q
  simp [Pi.single_apply, hpq, Ne.symm hpq] at this
  norm_num at this

/-- the pairing of a difference of letters with a letter -/
theorem form_diff (p q r : ZMod (n + 1)) (hpq : p ≠ q) : bil (lz cs χ hn p - lz cs χ hn q) (lz cs χ hn r) = (if r = p then 1 / 2 else 0) - (if r = q then 1 / 2 else 0) := by
  let i : Fin n := ⟨0, hn⟩
  have hne : taue cs χ hn i.castSucc ≠ taue cs χ hn i.succ := fun h => Fin.castSucc_lt_succ.ne ((taue cs χ hn).injective h)
  -- a permutation that moves the first two letters to `p`, `q`
  obtain ⟨σ, h1, h2⟩ : ∃ σ : Equiv.Perm (ZMod (n + 1)), σ (taue cs χ hn i.castSucc) = p ∧ σ (taue cs χ hn i.succ) = q := by
    let s := Equiv.swap (taue cs χ hn i.castSucc) p
    refine ⟨Equiv.swap (s (taue cs χ hn i.succ)) q * s, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      refine Equiv.swap_apply_of_ne_of_ne (fun h => hne ?_) hpq
      exact s.injective (by rw [← h]; exact Equiv.swap_apply_left _ _)
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  obtain ⟨w, hw⟩ := of_perm cs χ hn σ
  have e : lz cs χ hn r = ρ w (lz cs χ hn (σ.symm r)) := by rw [hw, Equiv.apply_symm_apply]
  rw [← h1, ← h2, ← hw, ← hw, ← map_sub, ← root_lz cs χ hn i, e]
  have hinv : bil (ρ w (simpleRoot i)) (ρ w (lz cs χ hn (σ.symm r))) = bil (simpleRoot i) (lz cs χ hn (σ.symm r)) := F16.Glue.geometricForm_geometricRepresentation cs w _ _
  rw [hinv]
  have h3 := form_lz cs χ hn i ((taue cs χ hn).symm (σ.symm r))
  rw [Equiv.apply_symm_apply] at h3
  rw [h3]
  congr 1
  · exact if_congr ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩ rfl rfl
  · exact if_congr ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩ rfl rfl

end Letters

end FUSSFIX

/-! # Arcs of residues and the pair rule -/

namespace FUSSFIX

open Finset

section Arcs

variable {n : ℕ}

local notation "N" => ((n : ℤ) + 1)
local notation "ZN" => ZMod (n + 1)

/-- the residues of `a, ..., b - 1` -/
def arc (n : ℕ) (a b : ℤ) : Finset (ZMod (n + 1)) := (Ico a b).image (Int.cast : ℤ → ZMod (n + 1))

theorem cast_eq (x y : ℤ) : (x : ZN) = (y : ZN) ↔ ∃ k : ℤ, y = x + k * N := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by push_cast at hk; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by push_cast; linarith⟩

theorem mem_arc (a b c : ℤ) : (c : ZN) ∈ arc n a b ↔ ∃ k : ℤ, a ≤ c + k * N ∧ c + k * N < b := by
  unfold arc
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨k, hk⟩ := (cast_eq (n := n) c x).1 h.symm
    rw [mem_Ico] at hx
    exact ⟨k, by omega, by omega⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨c + k * N, mem_Ico.2 ⟨h1, h2⟩, ((cast_eq (n := n) c _).2 ⟨k, rfl⟩).symm⟩

theorem arc_injOn {a b : ℤ} (h : b - a ≤ N) : Set.InjOn (Int.cast : ℤ → ZN) (Ico a b : Finset ℤ) := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := (cast_eq (n := n) x y).1 hxy
  have hx := mem_Ico.1 (mem_coe.1 hx)
  have hy := mem_Ico.1 (mem_coe.1 hy)
  have hk0 : k = 0 := by
    have h1 : k * N < 1 * N := by linarith
    have h2 : (-1) * N < k * N := by linarith
    have h1' := lt_of_mul_lt_mul_right h1 (by omega)
    have h2' := lt_of_mul_lt_mul_right h2 (by omega)
    omega
  rw [hk, hk0]; ring

theorem card_arc {a b : ℤ} (h0 : a ≤ b) (h : b - a ≤ N) : ((arc n a b).card : ℤ) = b - a := by
  unfold arc
  rw [card_image_of_injOn (arc_injOn h), Int.card_Ico]; omega

theorem exists_int (x : ZN) : ∃ c : ℤ, (c : ZN) = x := ⟨(x.val : ℤ), by simp⟩

theorem mul_lt_cancel {x y : ℤ} (h : x * N < y * N) : x < y := lt_of_mul_lt_mul_right h (by omega)

/-- the four relative positions of two arcs that do not cross -/
def Po (n : ℕ) (a₁ b₁ a₂ b₂ s : ℤ) : Fin 4 → Prop
  | 0 => a₂ ≤ a₁ + s * (n + 1) ∧ b₁ + s * (n + 1) < b₂
  | 1 => a₁ + s * (n + 1) < a₂ ∧ b₂ ≤ b₁ + s * (n + 1)
  | 2 => b₁ + s * (n + 1) < a₂ ∧ b₂ ≤ a₁ + (s + 1) * (n + 1)
  | 3 => a₂ ≤ b₁ + s * (n + 1) ∧ a₁ + (s + 1) * (n + 1) < b₂

variable {a₁ b₁ a₂ b₂ : ℤ} (h1 : 1 ≤ b₁ - a₁) (h1' : b₁ - a₁ ≤ n) (h2 : 1 ≤ b₂ - a₂) (h2' : b₂ - a₂ ≤ n)

include h1 h1' h2 h2' in
/-- if both or none of the end points of the first arc are in the second, the arcs do not cross -/
theorem pos_of (h : (a₁ : ZN) ∈ arc n a₂ b₂ ↔ (b₁ : ZN) ∈ arc n a₂ b₂) : ∃ (s : ℤ) (i : Fin 4), Po n a₁ b₁ a₂ b₂ s i := by
  by_cases ha : (a₁ : ZN) ∈ arc n a₂ b₂
  · obtain ⟨s, h3, h4⟩ := (mem_arc _ _ _).1 ha
    obtain ⟨s', h5, h6⟩ := (mem_arc _ _ _).1 (h.1 ha)
    have h7 : s' < s + 1 := mul_lt_cancel (n := n) (by linarith)
    have h8 : s - 2 < s' := mul_lt_cancel (n := n) (by linarith)
    rcases (show s' = s ∨ s' = s - 1 by omega) with rfl | rfl
    · exact ⟨s', 0, h3, h6⟩
    · exact ⟨s - 1, 3, h5, by simpa using h4⟩
  · have hb := fun hb => ha (h.2 hb)
    -- the last copy of `a₁` before `a₂`
    obtain ⟨s, h3, h4⟩ : ∃ s : ℤ, a₁ + s * N < a₂ ∧ a₂ ≤ a₁ + (s + 1) * N := by
      refine ⟨(a₂ - a₁ - 1) / N, ?_, ?_⟩
      · have := Int.ediv_mul_le (a₂ - a₁ - 1) (show (N : ℤ) ≠ 0 by omega); linarith
      · have := Int.lt_ediv_add_one_mul_self (a₂ - a₁ - 1) (show (0 : ℤ) < N by omega); linarith
    have h5 : b₂ ≤ a₁ + (s + 1) * N := by
      by_contra hc
      exact ha ((mem_arc _ _ _).2 ⟨s + 1, h4, not_le.1 hc⟩)
    by_cases h6 : b₁ + s * N < a₂
    · exact ⟨s, 2, h6, h5⟩
    · refine ⟨s, 1, h3, ?_⟩
      by_contra hc
      exact hb ((mem_arc _ _ _).2 ⟨s, not_lt.1 h6, not_le.1 hc⟩)

include h1 h1' h2 h2' in
/-- what a position says about the sets -/
theorem pos_sets {s : ℤ} {i : Fin 4} (h : Po n a₁ b₁ a₂ b₂ s i) :
    ((a₁ : ZN) ∈ arc n a₂ b₂ ↔ (b₁ : ZN) ∈ arc n a₂ b₂) ∧
      match i with
      | 0 => arc n a₁ b₁ ⊆ arc n a₂ b₂
      | 1 => arc n a₂ b₂ ⊆ arc n a₁ b₁
      | 2 => Disjoint (arc n a₁ b₁) (arc n a₂ b₂)
      | 3 => arc n a₁ b₁ ∪ arc n a₂ b₂ = univ := by
  fin_cases i
  · obtain ⟨h3, h4⟩ := h
    refine ⟨iff_of_true ((mem_arc _ _ _).2 ⟨s, h3, by linarith⟩) ((mem_arc _ _ _).2 ⟨s, by linarith, h4⟩), fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := exists_int x
    obtain ⟨k, h5, h6⟩ := (mem_arc _ _ _).1 hx
    exact (mem_arc _ _ _).2 ⟨k + s, by linarith, by linarith⟩
  · obtain ⟨h3, h4⟩ := h
    refine ⟨iff_of_false (fun hx => ?_) (fun hx => ?_), fun x hx => ?_⟩
    · obtain ⟨k, h5, h6⟩ := (mem_arc _ _ _).1 hx
      have := mul_lt_cancel (n := n) (show s * N < k * N by linarith)
      have := mul_lt_cancel (n := n) (show k * N < (s + 1) * N by linarith)
      omega
    · obtain ⟨k, h5, h6⟩ := (mem_arc _ _ _).1 hx
      have := mul_lt_cancel (n := n) (show k * N < s * N by linarith)
      have := mul_lt_cancel (n := n) (show (s - 1) * N < k * N by linarith)
      omega
    · obtain ⟨c, rfl⟩ := exists_int x
      obtain ⟨k, h5, h6⟩ := (mem_arc _ _ _).1 hx
      exact (mem_arc _ _ _).2 ⟨k - s, by linarith, by linarith⟩
  · obtain ⟨h3, h4⟩ := h
    refine ⟨iff_of_false (fun hx => ?_) (fun hx => ?_), disjoint_left.2 fun x hx hx' => ?_⟩
    · obtain ⟨k, h5, h6⟩ := (mem_arc _ _ _).1 hx
      have := mul_lt_cancel (n := n) (show s * N < k * N by linarith)
      have := mul_lt_cancel (n := n) (show k * N < (s + 1) * N by linarith)
      omega
    · obtain ⟨k, h5, h6⟩ := (mem_arc _ _ _).1 hx
      have := mul_lt_cancel (n := n) (show s * N < k * N by linarith)
      have := mul_lt_cancel (n := n) (show k * N < (s + 1) * N by linarith)
      omega
    · obtain ⟨c, rfl⟩ := exists_int x
      obtain ⟨k, h5, h6⟩ := (mem_arc _ _ _).1 hx
      obtain ⟨l, h7, h8⟩ := (mem_arc _ _ _).1 hx'
      have := mul_lt_cancel (n := n) (show (k + s) * N < l * N by linarith)
      have := mul_lt_cancel (n := n) (show l * N < (k + s + 1) * N by linarith)
      omega
  · obtain ⟨h3, h4⟩ := h
    refine ⟨iff_of_true ((mem_arc _ _ _).2 ⟨s + 1, by linarith, h4⟩) ((mem_arc _ _ _).2 ⟨s, h3, by linarith⟩), eq_univ_iff_forall.2 fun x => ?_⟩
    obtain ⟨c, rfl⟩ := exists_int x
    -- the copy of `c` in `[a₁, a₁ + N)`
    obtain ⟨k, h5, h6⟩ : ∃ k : ℤ, a₁ ≤ c + k * N ∧ c + k * N < a₁ + N := by
      refine ⟨-((c - a₁) / N), ?_, ?_⟩
      · have := Int.ediv_mul_le (c - a₁) (show (N : ℤ) ≠ 0 by omega); linarith
      · have := Int.lt_ediv_add_one_mul_self (c - a₁) (show (0 : ℤ) < N by omega); linarith
    rw [mem_union]
    by_cases h7 : c + k * N < b₁
    · exact Or.inl ((mem_arc _ _ _).2 ⟨k, h5, h7⟩)
    · exact Or.inr ((mem_arc _ _ _).2 ⟨k + s, by linarith, by linarith⟩)

/-- `S`, or its complement for odd `j` -/
def cpl (j : ℤ) (S : Finset ZN) : Finset ZN := if Even j then S else Sᶜ

/-- **the pair rule**: up to complements and half turns the two sets are strictly nested, and the times are close -/
def Rule (n m : ℕ) (S₁ S₂ : Finset (ZMod (n + 1))) (t₁ t₂ : ℤ) : Prop :=
  ∃ j : ℤ, (S₁ ⊂ cpl j S₂ ∧ |(m : ℤ) * (t₂ - t₁) - j * ((m : ℤ) * (n + 1) + 2)| ≤ m * (((cpl j S₂).card : ℤ) - S₁.card)) ∨
    (cpl j S₂ ⊂ S₁ ∧ |(m : ℤ) * (t₂ - t₁) - j * ((m : ℤ) * (n + 1) + 2)| ≤ m * ((S₁.card : ℤ) - (cpl j S₂).card))

theorem cpl_even {j : ℤ} (h : Even j) (S : Finset ZN) : cpl j S = S := if_pos h
theorem cpl_odd {j : ℤ} (h : ¬ Even j) (S : Finset ZN) : cpl j S = Sᶜ := if_neg h

theorem card_compl' (S : Finset ZN) : ((Sᶜ).card : ℤ) = N - S.card := by
  have h := card_compl_add_card S
  rw [ZMod.card] at h
  omega

theorem cpl_cpl (i j : ℤ) (S : Finset ZN) : cpl i (cpl j S) = cpl (i + j) S := by
  unfold cpl
  by_cases hi : Even i <;> by_cases hj : Even j <;> simp [hi, hj, Int.even_add]

theorem Rule_symm {m : ℕ} {S₁ S₂ : Finset ZN} {t₁ t₂ : ℤ} (h : Rule n m S₁ S₂ t₁ t₂) : Rule n m S₂ S₁ t₂ t₁ := by
  obtain ⟨j, h⟩ := h
  refine ⟨-j, ?_⟩
  have e : |(m : ℤ) * (t₁ - t₂) - -j * ((m : ℤ) * N + 2)| = |(m : ℤ) * (t₂ - t₁) - j * ((m : ℤ) * N + 2)| := by rw [← abs_neg]; congr 1; ring
  rw [e]
  by_cases hj : Even j
  · rw [cpl_even hj] at h; rw [cpl_even hj.neg]; exact h.symm
  · rw [cpl_odd hj] at h; rw [cpl_odd (by simpa using hj)]
    rw [card_compl'] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, h2.trans (le_of_eq (by ring))⟩
      have := compl_ssubset_compl.2 h1; rwa [compl_compl] at this
    · refine Or.inr ⟨?_, h2.trans (le_of_eq (by ring))⟩
      have := compl_ssubset_compl.2 h1; rwa [compl_compl] at this

theorem Rule_shift {m : ℕ} {S₁ S₂ : Finset ZN} {t₁ t₂ : ℤ} (k : ℤ) :
    Rule n m S₁ (cpl ((m : ℤ) * k) S₂) t₁ (t₂ + k * ((m : ℤ) * (n + 1) + 2)) ↔ Rule n m S₁ S₂ t₁ t₂ := by
  have e : ∀ j : ℤ, (m : ℤ) * (t₂ + k * ((m : ℤ) * N + 2) - t₁) - (j + (m : ℤ) * k) * ((m : ℤ) * N + 2) = (m : ℤ) * (t₂ - t₁) - j * ((m : ℤ) * N + 2) := fun j => by ring
  have c : ∀ j : ℤ, cpl (j + (m : ℤ) * k) (cpl ((m : ℤ) * k) S₂) = cpl j S₂ := by
    intro j
    rw [cpl_cpl]
    unfold cpl
    refine if_congr ?_ rfl rfl
    rw [show j + (m : ℤ) * k + (m : ℤ) * k = j + 2 * ((m : ℤ) * k) by ring, Int.even_add]
    simp
  constructor
  · rintro ⟨j, h⟩
    refine ⟨j - (m : ℤ) * k, ?_⟩
    have e1 := e (j - (m : ℤ) * k)
    have c1 := c (j - (m : ℤ) * k)
    rw [sub_add_cancel] at e1 c1
    rwa [e1, c1] at h
  · rintro ⟨j, h⟩
    refine ⟨j + (m : ℤ) * k, ?_⟩
    rwa [e, c]

end Arcs

end FUSSFIX

/-! # Compatibility of two places is the pair rule -/

namespace FUSSFIX

open Finset

variable {n : ℕ}

local notation "N" => ((n : ℤ) + 1)
local notation "ZN" => ZMod (n + 1)

theorem bnd_to {m j A B d : ℤ} (hm : 1 ≤ m) (hA : 1 ≤ A) (hB : 0 ≤ B) (hq : A + B ≤ n - 1) (hd : d = j * N + A - B) (h0 : 0 ≤ d) (h1 : d ≤ m * N + 1) :
    |m * d - j * (m * N + 2)| ≤ m * (A + B) := by
  have hj0 : -1 < j := mul_lt_cancel (n := n) (by linarith)
  have hj1 : j < m + 1 := mul_lt_cancel (n := n) (by linarith)
  have e : m * d - j * (m * N + 2) = m * (A - B) - 2 * j := by rw [hd]; ring
  rw [e, abs_le]
  constructor <;> nlinarith

theorem bnd_of {m j q d : ℤ} (hm : 1 ≤ m) (hq0 : 1 ≤ q) (hq : q ≤ n - 1) (h : |m * d - j * (m * N + 2)| ≤ m * q) (h0 : 0 ≤ d) (h1 : d ≤ m * N + 1)
    (hp : (d - j * N + q) % 2 = 0) : ∃ A B : ℤ, 1 ≤ A ∧ 0 ≤ B ∧ A + B = q ∧ d = j * N + A - B := by
  obtain ⟨A, hA⟩ : ∃ A, d - j * N + q = 2 * A := ⟨(d - j * N + q) / 2, by omega⟩
  obtain ⟨h2, h3⟩ := abs_le.1 h
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hmn : 0 ≤ m * n := by positivity
  have hmq : m * q ≤ m * (n - 1) := mul_le_mul_of_nonneg_left hq (by omega)
  have hmd : 0 ≤ m * d := by positivity
  have hmd' : m * d ≤ m * (m * N + 1) := mul_le_mul_of_nonneg_left h1 (by omega)
  have hL : 0 < m * N + 2 := by nlinarith
  have hj0 : -1 < j := by
    by_contra hc
    have : j * (m * N + 2) ≤ (-1) * (m * N + 2) := mul_le_mul_of_nonneg_right (by omega) hL.le
    nlinarith
  have hj1 : j < m + 1 := by
    by_contra hc
    have : (m + 1) * (m * N + 2) ≤ j * (m * N + 2) := mul_le_mul_of_nonneg_right (by omega) hL.le
    nlinarith
  have ed : d = j * N + A - (q - A) := by linarith
  have e : m * d - j * (m * N + 2) = m * (2 * A - q) - 2 * j := by rw [ed]; ring
  rw [e] at h2 h3
  have hjA : j ≤ m * A := by nlinarith
  have hjB : -j ≤ m * (q - A) := by nlinarith
  refine ⟨A, q - A, ?_, ?_, by ring, ed⟩
  · by_contra hc
    have hA0 : m * A ≤ 0 := by nlinarith
    have hj : j = 0 := by omega
    subst hj
    omega
  · by_contra hc
    have hB0 : m * (q - A) ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hj : j = m := by omega
    subst hj
    have : q - A = -1 := by
      have : -j * 1 ≤ j * (q - A) := by linarith
      have : -1 ≤ q - A := by nlinarith
      omega
    omega

variable {a₁ b₁ a₂ b₂ : ℤ} (h1 : 1 ≤ b₁ - a₁) (h1' : b₁ - a₁ ≤ n) (h2 : 1 ≤ b₂ - a₂) (h2' : b₂ - a₂ ≤ n) {m : ℕ} (hm : 1 ≤ m)

theorem ssub_of_card {S T : Finset ZN} (h : S ⊆ T) (hc : (S.card : ℤ) < T.card) : S ⊂ T :=
  h.ssubset_of_ne fun e => by rw [e] at hc; exact lt_irrefl _ hc

include h1 h1' h2 h2' hm in
theorem rule_of (h0 : 0 ≤ a₂ + b₂ - (a₁ + b₁)) (h0' : a₂ + b₂ - (a₁ + b₁) ≤ m * N + 1) (h : (a₁ : ZN) ∈ arc n a₂ b₂ ↔ (b₁ : ZN) ∈ arc n a₂ b₂) (c : ℤ) :
    Rule n m (arc n a₁ b₁) (arc n a₂ b₂) (a₁ + b₁ + c) (a₂ + b₂ + c) := by
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨s, i, hp⟩ := pos_of h1 h1' h2 h2' h
  have hs := (pos_sets h1 h1' h2 h2' hp).2
  have c1 := card_arc (n := n) (a := a₁) (b := b₁) (by omega) (by omega)
  have c2 := card_arc (n := n) (a := a₂) (b := b₂) (by omega) (by omega)
  have c3 := card_compl' (arc n a₂ b₂)
  have et : a₂ + b₂ + c - (a₁ + b₁ + c) = a₂ + b₂ - (a₁ + b₁) := by ring
  fin_cases i
  · obtain ⟨h3, h4⟩ := hp
    refine ⟨2 * s, Or.inl ?_⟩
    rw [cpl_even (by simp), et]
    refine ⟨ssub_of_card hs (by linarith), ?_⟩
    have := bnd_to (n := n) (m := m) (j := 2 * s) (A := b₂ - b₁ - s * N) (B := a₁ + s * N - a₂) hm' (by linarith) (by linarith) (by linarith) (by ring) h0 h0'
    refine this.trans (le_of_eq ?_); rw [c1, c2]; ring
  · obtain ⟨h3, h4⟩ := hp
    refine ⟨2 * s, Or.inr ?_⟩
    rw [cpl_even (by simp), et]
    refine ⟨ssub_of_card hs (by linarith), ?_⟩
    have := bnd_to (n := n) (m := m) (j := 2 * s) (A := a₂ - a₁ - s * N) (B := b₁ + s * N - b₂) hm' (by linarith) (by linarith) (by linarith) (by ring) h0 h0'
    refine this.trans (le_of_eq ?_); rw [c1, c2]; ring
  · obtain ⟨h3, h4⟩ := hp
    refine ⟨2 * s + 1, Or.inl ?_⟩
    rw [cpl_odd (by simp), et]
    refine ⟨ssub_of_card (fun x hx => mem_compl.2 (disjoint_left.1 hs hx)) (by linarith), ?_⟩
    have := bnd_to (n := n) (m := m) (j := 2 * s + 1) (A := a₂ - b₁ - s * N) (B := a₁ + (s + 1) * N - b₂) hm' (by linarith) (by linarith) (by linarith) (by ring) h0 h0'
    refine this.trans (le_of_eq ?_); rw [c3, c1, c2]; ring
  · obtain ⟨h3, h4⟩ := hp
    refine ⟨2 * s + 1, Or.inr ?_⟩
    rw [cpl_odd (by simp), et]
    refine ⟨ssub_of_card (fun x hx => ?_) (by linarith), ?_⟩
    · have hu : x ∈ arc n a₁ b₁ ∪ arc n a₂ b₂ := by rw [hs]; exact mem_univ _
      exact (mem_union.1 hu).resolve_right (mem_compl.1 hx)
    have := bnd_to (n := n) (m := m) (j := 2 * s + 1) (A := b₂ - a₁ - (s + 1) * N) (B := b₁ + s * N - a₂) hm' (by linarith) (by linarith) (by linarith) (by ring) h0 h0'
    refine this.trans (le_of_eq ?_); rw [c3, c1, c2]; ring

include h1 h1' h2 h2' hm in
theorem of_rule (h0 : 0 ≤ a₂ + b₂ - (a₁ + b₁)) (h0' : a₂ + b₂ - (a₁ + b₁) ≤ m * N + 1) {S₁ S₂ : Finset ZN} (hS₁ : (S₁.card : ℤ) = b₁ - a₁) (hS₂ : (S₂.card : ℤ) = b₂ - a₂) {c : ℤ}
    (h : Rule n m S₁ S₂ (a₁ + b₁ + c) (a₂ + b₂ + c)) :
    ((a₁ : ZN) ∈ arc n a₂ b₂ ↔ (b₁ : ZN) ∈ arc n a₂ b₂) ∧ NC univ (arc n a₁ b₁) (arc n a₂ b₂) ∧ (arc n a₁ b₁ ∩ arc n a₂ b₂).card = (S₁ ∩ S₂).card := by
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have c1 := card_arc (n := n) (a := a₁) (b := b₁) (by omega) (by omega)
  have c2 := card_arc (n := n) (a := a₂) (b := b₂) (by omega) (by omega)
  have c3 := card_compl' S₂
  have et : a₂ + b₂ + c - (a₁ + b₁ + c) = a₂ + b₂ - (a₁ + b₁) := by ring
  obtain ⟨j, h⟩ := h
  rw [et] at h
  rcases Int.even_or_odd' j with ⟨s, hj | hj⟩
  · have hje : Even j := ⟨s, by omega⟩
    rw [cpl_even hje] at h
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hlt : (S₁.card : ℤ) < S₂.card := by exact_mod_cast card_lt_card h3
      obtain ⟨A, B, hA, hB, hAB, hd⟩ := bnd_of (n := n) hm' (by omega) (by omega) h4 h0 h0' (by rw [hj, hS₁, hS₂, show a₂ + b₂ - (a₁ + b₁) - 2 * s * N + (b₂ - a₂ - (b₁ - a₁)) = 2 * (b₂ - b₁ - s * N) by ring]; omega)
      rw [hj] at hd
      have hp : Po n a₁ b₁ a₂ b₂ s 0 := ⟨by linarith, by linarith⟩
      have hs := pos_sets h1 h1' h2 h2' hp
      refine ⟨hs.1, Or.inl hs.2, ?_⟩
      rw [inter_eq_left.2 hs.2, inter_eq_left.2 h3.subset]
      exact_mod_cast c1.trans hS₁.symm
    · have hlt : (S₂.card : ℤ) < S₁.card := by exact_mod_cast card_lt_card h3
      obtain ⟨A, B, hA, hB, hAB, hd⟩ := bnd_of (n := n) hm' (by omega) (by omega) h4 h0 h0' (by rw [hj, hS₁, hS₂, show a₂ + b₂ - (a₁ + b₁) - 2 * s * N + (b₁ - a₁ - (b₂ - a₂)) = 2 * (a₂ - a₁ - s * N) by ring]; omega)
      rw [hj] at hd
      have hp : Po n a₁ b₁ a₂ b₂ s 1 := ⟨by linarith, by linarith⟩
      have hs := pos_sets h1 h1' h2 h2' hp
      refine ⟨hs.1, Or.inr (Or.inl hs.2), ?_⟩
      rw [inter_eq_right.2 hs.2, inter_eq_right.2 h3.subset]
      exact_mod_cast c2.trans hS₂.symm
  · have hje : ¬ Even j := by rw [Int.not_even_iff_odd]; exact ⟨s, hj⟩
    rw [cpl_odd hje] at h
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hlt : (S₁.card : ℤ) < S₂ᶜ.card := by exact_mod_cast card_lt_card h3
      obtain ⟨A, B, hA, hB, hAB, hd⟩ := bnd_of (n := n) hm' (by omega) (by omega) h4 h0 h0' (by rw [hj, c3, hS₁, hS₂, show a₂ + b₂ - (a₁ + b₁) - (2 * s + 1) * N + (N - (b₂ - a₂) - (b₁ - a₁)) = 2 * (a₂ - b₁ - s * N) by ring]; omega)
      rw [hj] at hd
      have hp : Po n a₁ b₁ a₂ b₂ s 2 := ⟨by linarith, by linarith⟩
      have hs := pos_sets h1 h1' h2 h2' hp
      refine ⟨hs.1, Or.inr (Or.inr (Or.inl hs.2)), ?_⟩
      rw [disjoint_iff_inter_eq_empty.1 hs.2, disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun x hx => mem_compl.1 (h3.subset hx))]
    · have hlt : (S₂ᶜ.card : ℤ) < S₁.card := by exact_mod_cast card_lt_card h3
      obtain ⟨A, B, hA, hB, hAB, hd⟩ := bnd_of (n := n) hm' (by omega) (by omega) h4 h0 h0' (by rw [hj, c3, hS₁, hS₂, show a₂ + b₂ - (a₁ + b₁) - (2 * s + 1) * N + (b₁ - a₁ - (N - (b₂ - a₂))) = 2 * (b₂ - a₁ - (s + 1) * N) by ring]; omega)
      rw [hj] at hd
      have hp : Po n a₁ b₁ a₂ b₂ s 3 := ⟨by linarith, by linarith⟩
      have hs := pos_sets h1 h1' h2 h2' hp
      refine ⟨hs.1, Or.inr (Or.inr (Or.inr hs.2.ge)), ?_⟩
      have e1 := card_union_add_card_inter (arc n a₁ b₁) (arc n a₂ b₂)
      have e2 := card_union_add_card_inter S₁ S₂
      have e3 : S₁ ∪ S₂ = univ := eq_univ_iff_forall.2 fun x => by
        by_cases hx : x ∈ S₂
        · exact mem_union_right _ hx
        · exact mem_union_left _ (h3.subset (mem_compl.2 hx))
      rw [hs.2] at e1
      rw [e3] at e2
      have : (arc n a₁ b₁).card = S₁.card := by exact_mod_cast c1.trans hS₁.symm
      have : (arc n a₂ b₂).card = S₂.card := by exact_mod_cast c2.trans hS₂.symm
      omega

end FUSSFIX

/-! # At `m = 1` the Fuss complex and its rays are the cluster parking complex and the rays of the doubled cluster fan -/

namespace FUSSFIX

open F1 F16 FUSS P1OF F74 ROTCM FUSSRAY

attribute [local instance] FUSS.FussVtx.linearOrder F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- forget the colour -/
def kap (v : FussVtx B) : CPFVtx B := ⟨v.root, v.pt⟩

theorem slice_lev (hM : IsIrreducible M) {s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ χ.order) (a : B →₀ ℝ) : P1OF.InSlice χ s a ↔ a ∈ lev χ s := by
  have hg : ∀ s : ℕ, HXT84.gLev χ (s + 1) = altProd (χ.prod true) (χ.prod false) s := by
    intro s
    induction s using Nat.twoStepInduction with
    | zero => simp [HXT84.gLev, altProd, F44.Bridge.prod_mul_self]
    | one => simp [HXT84.gLev, altProd, F44.Bridge.prod_mul_self]
    | more s ih _ =>
      change HXT84.gLev χ (s + 1) * _ * _ = _
      rw [ih]
      have : altProd (χ.prod true) (χ.prod false) (s + 2) = χ.prod true * (χ.prod false * altProd (χ.prod true) (χ.prod false) s) := by simp [altProd]
      rw [this]
      clear this ih
      have key : ∀ s : ℕ, altProd (χ.prod true) (χ.prod false) s * χ.prod (decide ((s + 1) % 2 = 1)) * χ.prod (decide ((s + 1 + 1) % 2 = 1)) =
          χ.prod true * (χ.prod false * altProd (χ.prod true) (χ.prod false) s) := by
        intro s
        induction s using Nat.twoStepInduction with
        | zero => simp [altProd]
        | one => simp [altProd, mul_assoc]
        | more s ih _ =>
          rw [show (s + 2 + 1) % 2 = (s + 1) % 2 by omega, show (s + 2 + 1 + 1) % 2 = (s + 1 + 1) % 2 by omega,
            show altProd (χ.prod true) (χ.prod false) (s + 2) = χ.prod true * (χ.prod false * altProd (χ.prod true) (χ.prod false) s) by simp [altProd]]
          rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (altProd _ _ s), ih]
      exact key s
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rw [HXT84.lev_iff_posRoot cs hM χ (by omega)]
  unfold P1OF.InSlice HXT84.posRoot
  rw [hg, Nat.add_sub_cancel]
  constructor
  · rintro ⟨_, _, i, h2, h3⟩; exact ⟨i, h2, h3.symm⟩
  · rintro ⟨i, h2, h3⟩; exact ⟨h1, by omega, i, h2, h3.symm⟩

theorem pos_lev (hM : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : P1OF.pos χ 1 (a, 1) = HXT41.levIdx χ a := by
  classical
  have hL := F72.Rot.levelsL1_of cs hM χ
  unfold P1OF.pos
  dsimp only
  by_cases h0 : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  · rw [if_pos h0, HXT41.levIdx_eq cs hM χ (Nat.zero_le _) ((F44.Bridge.mem_lev_zero χ _).2 h0)]
  rw [if_neg h0]
  by_cases h1 : ∃ j, χ.colour j = true ∧ a = -simpleRoot j
  · rw [if_pos h1, one_mul, HXT41.levIdx_eq cs hM χ le_rfl (by rw [(F44.top_levels cs χ hL).2]; exact h1)]
  rw [if_neg h1, Nat.sub_self, zero_mul, add_zero]
  obtain ⟨h2, h3⟩ := HXT41.levIdx_spec cs hM χ ha
  have h4 : 1 ≤ HXT41.levIdx χ a := by
    by_contra h
    rw [show HXT41.levIdx χ a = 0 by omega] at h3
    exact h0 ((F44.Bridge.mem_lev_zero χ _).1 h3)
  have h5 : HXT41.levIdx χ a ≤ χ.order := by
    by_contra h
    rw [show HXT41.levIdx χ a = χ.order + 1 by omega, (F44.top_levels cs χ hL).2] at h3
    exact h1 h3
  have hs : {s | P1OF.InSlice χ s a} = {HXT41.levIdx χ a} := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      exact (HXT41.levIdx_eq cs hM χ (by have := h.2.1; omega) ((slice_lev cs χ hM h.1 h.2.1 a).1 h)).symm
    · rintro rfl
      exact (slice_lev cs χ hM h4 h5 a).2 h3
  unfold P1OF.sliceOf
  rw [hs, csInf_singleton]

theorem gammaC_swap (f : Finset (B →₀ ℝ)) : f ∈ gammaC (P1MKB.swapC χ) ↔ f ∈ gammaC χ := by
  rw [CpfApi.mem_gammaC_iff, CpfApi.mem_gammaC_iff]
  refine and_congr_right fun hf => ?_
  constructor
  · intro h a ha b hb hab
    exact (F49.compat_swap cs χ (P1MKB.swapC χ) (fun i => rfl) a (hf ha) b (hf hb)).1 (h a ha b hb hab)
  · intro h a ha b hb hab
    exact (F49.compat_swap cs χ (P1MKB.swapC χ) (fun i => rfl) a (hf ha) b (hf hb)).2 (h a ha b hb hab)

open Classical in
theorem mem_gammaP_one (f : Finset ((B →₀ ℝ) × ℕ)) : f ∈ gammaP χ 1 ↔ ∃ g ∈ gammaC χ, f = g.image fun a => (a, 1) := by
  rw [P1MKB.gammaP_eq_gammaM_swap, P1MK.gamma_one, Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, (gammaC_swap cs χ g).1 hg, by ext; simp⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, (gammaC_swap cs χ g).2 hg, by ext; simp⟩

theorem cpfL_one (hM : IsIrreducible M) (s : Finset (FussVtx B)) :
    s ∈ cpfL cs χ 1 ↔ ∃ f ∈ gammaC χ, ∃ w : W, s = f.image fun a => (⟨a, 1, F16.CoxeterSystem.geometricRepresentation cs w (F16.xv χ a)⟩ : FussVtx B) := by
  classical
  have h0 : s ∈ cpfL cs χ 1 ↔ ∃ f ∈ gammaP χ 1, ∃ w : W, s = pf χ f w := by
    unfold cpfL
    constructor
    · intro hS
      obtain ⟨⟨f, w⟩, hf, rfl⟩ := Finset.mem_image.1 hS
      exact ⟨f, (Finset.mem_product.1 hf).1, w, rfl⟩
    · rintro ⟨f, hf, w, rfl⟩
      exact Finset.mem_image.2 ⟨(f, w), Finset.mem_product.2 ⟨hf, @Finset.mem_univ W (Fintype.ofFinite W) w⟩, rfl⟩
  rw [h0]
  have key : ∀ (f : Finset (B →₀ ℝ)) (w : W), pf χ (f.image fun a => (a, 1)) w =
      f.image fun a => (⟨a, 1, F16.CoxeterSystem.geometricRepresentation cs (w * χ.prod false) (F16.xv χ a)⟩ : FussVtx B) := by
    intro f w
    unfold pf lamL
    rw [Finset.image_image]
    refine Finset.image_congr fun a _ => ?_
    simp only [Function.comp, LD1Aux.lam_eq_cw_xv, F16.Glue.geometricRepresentation_mul_apply]
  constructor
  · rintro ⟨f, hf, w, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (mem_gammaP_one cs χ f).1 hf
    exact ⟨g, hg, w * χ.prod false, key g w⟩
  · rintro ⟨g, hg, w, rfl⟩
    refine ⟨_, (mem_gammaP_one cs χ _).2 ⟨g, hg, rfl⟩, w * χ.prod false, ?_⟩
    rw [key, mul_assoc, F44.Bridge.prod_mul_self, mul_one]

theorem mem_cpf (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ w : W, s = f.image fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation cs w (F16.xv χ a)⟩ : CPFVtx B) := by
  classical
  unfold cpf
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨f, w, ⟨h1, -⟩, rfl⟩; exact ⟨f, h1, w, rfl⟩
  · rintro ⟨f, h1, w, rfl⟩; exact ⟨f, w, ⟨h1, @Finset.mem_univ W (Fintype.ofFinite W) w⟩, rfl⟩

/-- **the two complexes agree** -/
theorem one_faces (hM : IsIrreducible M) :
    (∀ s, s ∈ cpfL cs χ 1 → s.image kap ∈ cpf cs χ ∧ ∀ v ∈ s, v.colour = 1 ∧ v.root ∈ aPos cs) ∧
      (∀ s : Finset (FussVtx B), (∀ v ∈ s, v.colour = 1) → s.image kap ∈ cpf cs χ → s ∈ cpfL cs χ 1) := by
  classical
  constructor
  · intro s hs
    obtain ⟨f, hf, w, rfl⟩ := (cpfL_one cs χ hM s).1 hs
    refine ⟨(mem_cpf cs χ _).2 ⟨f, hf, w, by rw [Finset.image_image]; rfl⟩, fun v hv => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨rfl, ((CpfApi.mem_gammaC_iff χ f).1 hf).1 ha⟩
  · intro s h1 h2
    obtain ⟨f, hf, w, h3⟩ := (mem_cpf cs χ _).1 h2
    refine (cpfL_one cs χ hM s).2 ⟨f, hf, w, ?_⟩
    have h4 : (s.image kap).image (fun v : CPFVtx B => (⟨v.root, 1, v.pt⟩ : FussVtx B)) = s := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := s)]
      refine Finset.image_congr fun v hv => ?_
      obtain ⟨r, c, p⟩ := v
      have : c = 1 := h1 _ hv
      subst this; rfl
    rw [← h4, h3, Finset.image_image]; rfl

/-- **the rays agree** -/
theorem one_ray (hM : IsIrreducible M) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (b : Bool) {v : FussVtx B}
    (h1 : v.colour = 1) (h2 : v.root ∈ aPos cs) : ray χ 1 b v = xiRay χ k ⟨b, kap v⟩ := by
  obtain ⟨a, c, y⟩ := v
  dsimp only at h1 h2
  subst h1
  have h3 : (k a).val = HXT41.levIdx χ a := by
    have hn := (HXT41.levIdx_spec cs hM χ h2).1
    rw [HXT41.eq_kDec_of_isDecoration cs hM χ hk a h2]
    unfold HXT41.kDec
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h4 : phase χ 1 (⟨a, 1, y⟩ : FussVtx B) = HXT41.levIdx χ a := by
    have ht : turns χ 1 (⟨a, 1, y⟩ : FussVtx B) = 0 := by unfold turns; split_ifs <;> rfl
    unfold phase
    rw [ht, pos_lev cs χ hM h2]; simp
  unfold ray xiRay xiAngle kap
  rw [h4, rotL_apply, h3]
  simp

end FUSSFIX

/-! # The Fuss complex of type A in letters: sets of letters with a time, joined by the pair rule -/

namespace FUSSFIX

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL Finset

attribute [local instance] FUSS.FussVtx.linearOrder

section Model

variable {n : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (hn : 0 < n)

local notation "N" => ((n : ℤ) + 1)
local notation "ZN" => ZMod (n + 1)
local notation "V" => (Fin n →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bil" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n)

/-- the weight of a set of letters -/
noncomputable def wS (S : Finset ZN) : V := ∑ p ∈ S, lz cs χ hn p

theorem neg_wS (S : Finset ZN) : -wS cs χ hn S = wS cs χ hn Sᶜ := by
  have h := Finset.sum_add_sum_compl S (lz cs χ hn)
  rw [sum_lz] at h
  exact neg_eq_of_add_eq_zero_right h

theorem wS_inj {S T : Finset ZN} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) (h : wS cs χ hn S = wS cs χ hn T) : S = T := by
  classical
  have h1 := ker_lz cs χ hn (fun p => (if p ∈ S then 1 else 0) - (if p ∈ T then 1 else 0)) (by
    simp only [sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul, sum_ite_mem, univ_inter]
    exact sub_eq_zero.2 h)
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by by_contra hc; push Not at hc; exact hS' (eq_univ_iff_forall.2 hc)
  have e1 := h1 a b
  have h2 : a ∈ T := by
    by_contra h3
    simp only [ha, hb, h3, if_true, if_false] at e1
    split_ifs at e1 <;> norm_num at e1
  ext p
  have e4 := h1 a p
  simp only [ha, h2, if_true] at e4
  by_cases h5 : p ∈ S <;> by_cases h6 : p ∈ T <;> simp only [h5, h6, if_true, if_false] at e4 ⊢ <;> norm_num at e4

theorem act_wS {w : W} {σ : Equiv.Perm ZN} (h : ∀ p, ρ w (lz cs χ hn p) = lz cs χ hn (σ p)) (S : Finset ZN) : ρ w (wS cs χ hn S) = wS cs χ hn (S.image σ) := by
  unfold wS
  rw [map_sum, sum_image fun x _ y _ hxy => σ.injective hxy]
  exact sum_congr rfl fun p _ => h p

/-- the ends of the arc of a place -/
def av (x : ℤ × Fin n) : ℤ := (x.1 - c0 cs χ hn - ((x.2 : ℕ) : ℤ)) / 2
def bv (x : ℤ × Fin n) : ℤ := av cs χ hn x + ((x.2 : ℕ) : ℤ) + 1

theorem isPl_iff (x : ℤ × Fin n) : IsPl χ x ↔ (x.1 - c0 cs χ hn - ((x.2 : ℕ) : ℤ)) % 2 = 0 := by
  unfold IsPl
  rw [col_eq cs χ hn, decide_eq_decide]
  omega

variable {x : ℤ × Fin n} (hx : IsPl χ x)

include hx in
theorem ab_sum : av cs χ hn x + bv cs χ hn x + (c0 cs χ hn - 1) = x.1 := by
  have := (isPl_iff cs χ hn x).1 hx
  unfold bv av; omega

theorem ab_len (x : ℤ × Fin n) : bv cs χ hn x - av cs χ hn x = ((x.2 : ℕ) : ℤ) + 1 := by unfold bv; ring

/-- the arc of a place -/
def Ar (x : ℤ × Fin n) : Finset ZN := arc n (av cs χ hn x) (bv cs χ hn x)

theorem card_Ar (x : ℤ × Fin n) : (Ar cs χ hn x).card = (x.2 : ℕ) + 1 := by
  have h := ab_len cs χ hn x
  have := card_arc (n := n) (a := av cs χ hn x) (b := bv cs χ hn x) (by omega) (by have := x.2.2; omega)
  unfold Ar; omega

theorem sum_arc {a b : ℤ} (h : b - a ≤ N) : ∑ p ∈ Ico a b, ez cs χ hn p = wS cs χ hn (arc n a b) := by
  unfold wS arc
  rw [sum_image (arc_injOn h)]
  exact sum_congr rfl fun p _ => (lz_cast cs χ hn p).symm

include hx in
theorem lv_arc : lv χ x = wS cs χ hn (Ar cs χ hn x) := by
  have h := ab_len cs χ hn x
  have h2 := x.2.2
  unfold Ar
  rw [← sum_arc cs χ hn (by omega), ← Lt_sum cs χ hn (x.2 : ℕ) h2.le _ _ h]
  have e : av cs χ hn x + bv cs χ hn x - 1 + c0 cs χ hn = x.1 := by rw [← ab_sum cs χ hn hx]; ring
  rw [e]; unfold Lt lv; rw [om'_nat]

include hx in
theorem dv_lz : dv χ x = lz cs χ hn (av cs χ hn x : ZN) - lz cs χ hn (bv cs χ hn x : ZN) := by
  have h := ab_len cs χ hn x
  have h2 := x.2.2
  have hp := (isPl_iff cs χ hn x).1 hx
  have e := ab_sum cs χ hn hx
  have h3 := (mesh cs χ hn x.1 x.2 hp).2
  have e1 := Lt_sum cs χ hn (x.2 : ℕ) h2.le (av cs χ hn x) (bv cs χ hn x) h
  have e2 := Lt_sum cs χ hn (x.2 : ℕ) h2.le (av cs χ hn x + 1) (bv cs χ hn x + 1) (by omega)
  rw [show av cs χ hn x + bv cs χ hn x - 1 + c0 cs χ hn = x.1 by rw [← e]; ring] at e1
  rw [show av cs χ hn x + 1 + (bv cs χ hn x + 1) - 1 + c0 cs χ hn = x.1 + 2 by rw [← e]; ring] at e2
  unfold dv
  rw [h3, e1, e2, lz_cast, lz_cast, sum_Ico_split _ (by omega), sum_Ico_split' (a := av cs χ hn x + 1) (b := bv cs χ hn x + 1) _ (by omega), add_sub_cancel_right]
  abel

include hx in
/-- two places are compatible iff the arcs do not cross -/
theorem form_dl {y : ℤ × Fin n} (hy : IsPl χ y) :
    bil (dv χ x) (lv χ y) = 0 ↔ ((av cs χ hn x : ZN) ∈ Ar cs χ hn y ↔ (bv cs χ hn x : ZN) ∈ Ar cs χ hn y) := by
  classical
  have hne : (av cs χ hn x : ZN) ≠ (bv cs χ hn x : ZN) := by
    intro h
    obtain ⟨k, hk⟩ := (cast_eq (n := n) _ _).1 h
    have h1 := ab_len cs χ hn x
    have h2 := x.2.2
    have := mul_lt_cancel (n := n) (show (0 : ℤ) * N < k * N by omega)
    have := mul_lt_cancel (n := n) (show k * N < 1 * N by omega)
    omega
  rw [dv_lz cs χ hn hx, lv_arc cs χ hn hy]
  unfold wS
  rw [map_sum]
  simp only [form_diff cs χ hn _ _ _ hne, sum_sub_distrib, sum_ite_eq']
  by_cases h1 : (av cs χ hn x : ZN) ∈ Ar cs χ hn y <;> by_cases h2 : (bv cs χ hn x : ZN) ∈ Ar cs χ hn y <;> simp [h1, h2]

theorem gam_ez (k a : ℤ) : ρ ((χ.prod false * χ.prod true) ^ k) (ez cs χ hn a) = ez cs χ hn (a + k) := by
  unfold ez Lt
  rw [← F16.Glue.geometricRepresentation_mul_apply]
  congr 2
  unfold Fw
  rw [show 2 * (a + k) + c0 cs χ hn = 2 * a + c0 cs χ hn + 2 * k by ring, show (2 * a + c0 cs χ hn + 2 * k) / 2 = k + (2 * a + c0 cs χ hn) / 2 by omega,
    show (2 * a + c0 cs χ hn + 2 * k) % 2 = (2 * a + c0 cs χ hn) % 2 by omega, zpow_add, mul_assoc]

include hn in
/-- the Coxeter number of `A_n` -/
theorem order_A : χ.order = n + 1 := by
  have h1 : χ.order = orderOf (χ.prod false * χ.prod true) := by
    unfold F16.Bicolouring.order
    rw [← orderOf_inv, mul_inv_rev]
    have : ∀ b, (χ.prod b)⁻¹ = χ.prod b := fun b => inv_eq_of_mul_eq_one_left (F53.WtApi.prod_mul_self cs χ b)
    rw [this, this]
  rw [h1]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
  · apply F16.Glue.geometricRepresentation_injective cs
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := span_lz cs χ hn v
    rw [map_sum, map_sum]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨a, rfl⟩ := exists_int p
    rw [map_smul, map_smul, F16.Glue.geometricRepresentation_one_apply, lz_cast, ← zpow_natCast, gam_ez]
    congr 1
    rw [show ((n + 1 : ℕ) : ℤ) = n + 1 by push_cast; ring, ← add_assoc, ez_period]
  · have h := gam_ez cs χ hn (orderOf (χ.prod false * χ.prod true) : ℤ) 0
    rw [zpow_natCast, pow_orderOf_eq_one, F16.Glue.geometricRepresentation_one_apply, ← lz_cast, ← lz_cast] at h
    have h2 := lz_inj cs χ hn h
    obtain ⟨k, hk⟩ := (cast_eq (n := n) _ _).1 h2
    have : ((n + 1 : ℕ) : ℤ) ∣ (orderOf (χ.prod false * χ.prod true) : ℤ) := ⟨k, by push_cast; linarith⟩
    exact_mod_cast this

/-- admissible pairs: a proper nonempty set of letters and a time of the right parity -/
def Adm (S : Finset ZN) (t : ℤ) : Prop := S.Nonempty ∧ S ≠ univ ∧ (t - c0 cs χ hn - ((S.card : ℤ) - 1)) % 2 = 0

/-- the node of a set -/
def nd (S : Finset ZN) : Fin n := ⟨(S.card - 1) % n, Nat.mod_lt _ hn⟩

theorem nd_val {S : Finset ZN} (h : S.Nonempty) (h' : S ≠ univ) : ((nd hn S : Fin n) : ℕ) = S.card - 1 ∧ 1 ≤ S.card := by
  have h1 := card_pos.2 h
  have h2 := card_lt_card (ssubset_univ_iff.2 h')
  rw [card_univ, ZMod.card] at h2
  exact ⟨Nat.mod_eq_of_lt (by omega), h1⟩

theorem adm_pl {S : Finset ZN} {t : ℤ} (h : Adm cs χ hn S t) : IsPl χ (t, nd hn S) := by
  obtain ⟨h1, h2⟩ := nd_val hn h.1 h.2.1
  rw [isPl_iff cs χ hn]
  have := h.2.2
  dsimp only
  rw [h1]; omega

theorem Ar_prop (x : ℤ × Fin n) (σ : Equiv.Perm ZN) : ((Ar cs χ hn x).image σ).Nonempty ∧ (Ar cs χ hn x).image σ ≠ univ ∧ ((Ar cs χ hn x).image σ).card = (x.2 : ℕ) + 1 := by
  have h : ((Ar cs χ hn x).image σ).card = (x.2 : ℕ) + 1 := by rw [card_image_of_injective _ σ.injective, card_Ar]
  refine ⟨card_pos.1 (by omega), fun e => ?_, h⟩
  rw [e, card_univ, ZMod.card] at h
  have := x.2.2; omega

theorem nd_Ar (x : ℤ × Fin n) (σ : Equiv.Perm ZN) : nd hn ((Ar cs χ hn x).image σ) = x.2 := by
  obtain ⟨h1, h2, h3⟩ := Ar_prop cs χ hn x σ
  exact Fin.ext (by rw [(nd_val hn h1 h2).1, h3]; rfl)

include hx in
theorem adm_Ar (σ : Equiv.Perm ZN) : Adm cs χ hn ((Ar cs χ hn x).image σ) x.1 := by
  obtain ⟨h1, h2, h3⟩ := Ar_prop cs χ hn x σ
  refine ⟨h1, h2, ?_⟩
  rw [h3]
  have := (isPl_iff cs χ hn x).1 hx
  push_cast; omega

/-- each admissible weight is in the orbit of its place -/
theorem adm_orbit {S : Finset ZN} {t : ℤ} (h : Adm cs χ hn S t) : ∃ g : W, wS cs χ hn S = ρ g (lv χ (t, nd hn S)) := by
  classical
  have hp := adm_pl cs χ hn h
  obtain ⟨h1, h2⟩ := nd_val hn h.1 h.2.1
  have hc : (Ar cs χ hn (t, nd hn S)).card = S.card := by rw [card_Ar]; dsimp only; omega
  obtain ⟨e⟩ : Nonempty ({p // p ∈ Ar cs χ hn (t, nd hn S)} ≃ {p // p ∈ S}) := ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc])⟩
  let σ : Equiv.Perm ZN := e.extendSubtype
  obtain ⟨g, hg⟩ := of_perm cs χ hn σ
  refine ⟨g, ?_⟩
  rw [lv_arc cs χ hn hp, act_wS cs χ hn hg]
  congr 1
  symm
  refine eq_of_subset_of_card_le (fun p hp => ?_) (by rw [card_image_of_injective _ σ.injective, hc])
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
  exact e.extendSubtype_mem q hq

theorem Rule_perm {m : ℕ} (σ : Equiv.Perm ZN) (S T : Finset ZN) (t t' : ℤ) : Rule n m (S.image σ) (T.image σ) t t' ↔ Rule n m S T t t' := by
  have h1 : ∀ j, cpl j (T.image σ) = (cpl j T).image σ := by
    intro j; unfold cpl; split_ifs
    · rfl
    · ext p; simp only [mem_compl, mem_image, not_exists, not_and]
      constructor
      · intro h; exact ⟨σ.symm p, fun hp => h _ hp (σ.apply_symm_apply p), σ.apply_symm_apply p⟩
      · rintro ⟨q, hq, rfl⟩ r hr e; exact hq (σ.injective e ▸ hr)
  unfold Rule
  simp only [h1, card_image_of_injective _ σ.injective, image_ssubset_image σ.injective]

end Model

end FUSSFIX

/-! # The faces of the Fuss complex of type A are the sets of vertices that the pair rule joins two by two -/

namespace FUSSFIX

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL Finset

attribute [local instance] FUSS.FussVtx.linearOrder

variable {n : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (hn : 0 < n)

local notation "N" => ((n : ℤ) + 1)
local notation "ZN" => ZMod (n + 1)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem NC_symm {α : Type} [DecidableEq α] {Ω A B : Finset α} (h : NC Ω A B) : NC Ω B A := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (by rwa [union_comm])))

/-- **the letter model of `CPF^(m)(A_n)`** -/
theorem letter_model {m : ℕ} (hm : 1 ≤ m) : ∃ U : Finset ZN → ℤ → FussVtx (Fin n),
    (∀ S t, Adm cs χ hn S t → U S t ∈ verts (cpfL cs χ m) ∧
      ∀ b, ray χ m b (U S t) = rotL (Fin n) (Real.pi * ((m : ℝ) * (t : ℝ) + if b then 1 else 0) / ((m : ℝ) * ((n : ℝ) + 1) + 2)) (wS cs χ hn S, 0)) ∧
    (∀ v ∈ verts (cpfL cs χ m), ∃ S t, Adm cs χ hn S t ∧ v = U S t) ∧
    (∀ f : Finset (FussVtx (Fin n)), f ∈ cpfL cs χ m ↔ (∀ v ∈ f, v ∈ verts (cpfL cs χ m)) ∧
      ∀ S t S' t', Adm cs χ hn S t → Adm cs χ hn S' t' → U S t ∈ f → U S' t' ∈ f → U S t ≠ U S' t' → Rule n m S S' t t') ∧
    (∀ {S t S₁ t₁ S' t' S₁' t₁'}, Adm cs χ hn S t → Adm cs χ hn S₁ t₁ → Adm cs χ hn S' t' → Adm cs χ hn S₁' t₁' → U S t = U S₁ t₁ → U S' t' = U S₁' t₁' →
      Rule n m S S' t t' → Rule n m S₁ S₁' t₁ t₁') := by
  classical
  obtain ⟨st, V, -, -, -, ⟨h3a, h3b, h3c⟩, -, -, h6, -⟩ := FUSSPL.unitProof_FUSSPL (Fin n) W (CoxeterMatrix.A n) cs (irr_typeA hn) χ m hm
  have ho : χ.order = n + 1 := order_A cs χ hn
  have hoz : (χ.order : ℤ) = N := by rw [ho]; push_cast; ring
  have hor : (χ.order : ℝ) = (n : ℝ) + 1 := by rw [ho]; push_cast; ring
  let U : Finset ZN → ℤ → FussVtx (Fin n) := fun S t => V (t, nd hn S) (wS cs χ hn S)
  have hU : ∀ {x : ℤ × Fin n} (hx : IsPl χ x) {g : W} {σ : Equiv.Perm ZN}, (∀ p, ρ g (lz cs χ hn p) = lz cs χ hn (σ p)) →
      V x (ρ g (lv χ x)) = U ((Ar cs χ hn x).image σ) x.1 := by
    intro x hx g σ h
    change _ = V (x.1, nd hn _) _
    rw [nd_Ar, lv_arc cs χ hn hx, act_wS cs χ hn h]
  have hverts : ∀ {f : Finset (FussVtx (Fin n))}, f ∈ cpfL cs χ m → ∀ v ∈ f, v ∈ verts (cpfL cs χ m) := by
    intro f hf v hv
    obtain ⟨C, g, hC, rfl⟩ := (h6 0 f).1 hf
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact (h3a x (hC.1 x hx).1 g).1
  -- equal vertices have pairs that a shift relates
  have hsh : ∀ {S t S' t'}, Adm cs χ hn S t → Adm cs χ hn S' t' → U S t = U S' t' → ∃ k : ℤ, S' = cpl ((m : ℤ) * k) S ∧ t' = t + k * ((m : ℤ) * N + 2) := by
    intro S t S' t' h h' e
    obtain ⟨g, hg⟩ := adm_orbit cs χ hn h
    obtain ⟨g', hg'⟩ := adm_orbit cs χ hn h'
    change V (t, nd hn S) (wS cs χ hn S) = V (t', nd hn S') (wS cs χ hn S') at e
    rw [hg, hg'] at e
    obtain ⟨k, h1, h2⟩ := (h3c _ _ (adm_pl cs χ hn h) (adm_pl cs χ hn h') g g').1 e
    refine ⟨k, ?_, ?_⟩
    · rw [← hg, ← hg'] at h2
      by_cases hk : Even ((m : ℤ) * k)
      · rw [cpl_even hk]
        unfold sgv at h2; rw [if_pos hk] at h2
        exact wS_inj cs χ hn h'.1 h'.2.1 h.1 h.2.1 h2
      · rw [cpl_odd hk]
        unfold sgv at h2; rw [if_neg hk, neg_wS] at h2
        refine wS_inj cs χ hn h'.1 h'.2.1 ?_ ?_ h2
        · rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact h.2.1
        · rw [Ne, compl_eq_univ_iff]; exact h.1.ne_empty
    · have := congrArg Prod.fst h1
      unfold shk at this
      dsimp only at this
      rw [this, hoz]
  -- the pair rule does not depend on the pair that represents a vertex
  have hR : ∀ {S t S₁ t₁ S' t' S₁' t₁'}, Adm cs χ hn S t → Adm cs χ hn S₁ t₁ → Adm cs χ hn S' t' → Adm cs χ hn S₁' t₁' → U S t = U S₁ t₁ → U S' t' = U S₁' t₁' →
      Rule n m S S' t t' → Rule n m S₁ S₁' t₁ t₁' := by
    intro S t S₁ t₁ S' t' S₁' t₁' h h1 h' h1' e e' hr
    obtain ⟨k, rfl, rfl⟩ := hsh h h1 e
    obtain ⟨k', rfl, rfl⟩ := hsh h' h1' e'
    exact (Rule_shift k').2 (Rule_symm ((Rule_shift k).2 (Rule_symm hr)))
  refine ⟨U, fun S t h => ?_, fun v hv => ?_, fun f => ⟨fun hf => ⟨hverts hf, ?_⟩, ?_⟩, hR⟩
  · obtain ⟨g, hg⟩ := adm_orbit cs χ hn h
    have h1 := h3a _ (adm_pl cs χ hn h) g
    rw [← hg] at h1
    refine ⟨h1.1, fun b => ?_⟩
    rw [← hor]; exact h1.2 b
  · obtain ⟨x, g, hx, -, -, rfl⟩ := h3b v hv
    obtain ⟨σ, hσ⟩ := perm_of cs χ hn g
    exact ⟨_, _, adm_Ar cs χ hn hx σ, hU hx hσ⟩
  · obtain ⟨C, g, hC, rfl⟩ := (h6 0 f).1 hf
    obtain ⟨σ, hσ⟩ := perm_of cs χ hn g
    intro S t S' t' h h' hmem hmem' hne
    obtain ⟨x, hx, ex⟩ := mem_image.1 hmem
    obtain ⟨y, hy, ey⟩ := mem_image.1 hmem'
    have px := (hC.1 x hx).1
    have py := (hC.1 y hy).1
    rw [hU px hσ] at ex
    rw [hU py hσ] at ey
    refine hR (adm_Ar cs χ hn px σ) h (adm_Ar cs χ hn py σ) h' ex ey ?_
    rw [Rule_perm]
    have hxy : x ≠ y := by rintro rfl; exact hne (ex.symm.trans ey)
    have main : ∀ {x y : ℤ × Fin n}, x ∈ C → y ∈ C → x ≠ y → x.1 ≤ y.1 → Rule n m (Ar cs χ hn x) (Ar cs χ hn y) x.1 y.1 := by
      intro x y hx hy hxy hle
      have px := hC.1 x hx
      have py := hC.1 y hy
      have h1 := (form_dl cs χ hn px.1 py.1).1 (hC.2 x hx y hy hxy hle)
      have l1 := ab_len cs χ hn x
      have l2 := ab_len cs χ hn y
      have s1 := ab_sum cs χ hn px.1
      have s2 := ab_sum cs χ hn py.1
      have b1 := x.2.2
      have b2 := y.2.2
      have h2 := rule_of (n := n) (by omega) (by omega) (by omega) (by omega) hm (by omega)
        (by have := px.2.1; have := py.2.2; rw [hoz] at this; linarith) h1 (c0 cs χ hn - 1)
      rw [s1, s2] at h2
      exact h2
    rcases le_total x.1 y.1 with hle | hle
    · exact main hx hy hxy hle
    · exact Rule_symm (main hy hx hxy.symm hle)
  · rintro ⟨h1, h2⟩
    -- places in the window `[0, m h + 1]`
    have h4 : ∀ v : FussVtx (Fin n), ∃ (x : ℤ × Fin n) (S : Finset ZN), v ∈ f → IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ (m : ℤ) * N + 1 ∧ S.card = (x.2 : ℕ) + 1 ∧
        Adm cs χ hn S x.1 ∧ v = U S x.1 ∧ v = V x (wS cs χ hn S) := by
      intro v
      by_cases hv : v ∈ f
      · obtain ⟨x, g, hx, h5, h7, e⟩ := h3b v (h1 v hv)
        obtain ⟨σ, hσ⟩ := perm_of cs χ hn g
        refine ⟨x, (Ar cs χ hn x).image σ, fun _ => ⟨hx, h5, by rw [← hoz]; exact h7, (Ar_prop cs χ hn x σ).2.2, adm_Ar cs χ hn hx σ, ?_, ?_⟩⟩
        · rw [e]; exact hU hx hσ
        · rw [e, lv_arc cs χ hn hx, act_wS cs χ hn hσ]
      · exact ⟨(0, ⟨0, hn⟩), ∅, fun h => absurd h hv⟩
    choose X S hX using h4
    have main : ∀ v ∈ f, ∀ w ∈ f, v ≠ w → (X v).1 ≤ (X w).1 →
        ((av cs χ hn (X v) : ZN) ∈ Ar cs χ hn (X w) ↔ (bv cs χ hn (X v) : ZN) ∈ Ar cs χ hn (X w)) ∧ NC univ (Ar cs χ hn (X v)) (Ar cs χ hn (X w)) ∧
          (Ar cs χ hn (X v) ∩ Ar cs χ hn (X w)).card = (S v ∩ S w).card := by
      intro v hv w hw hne hle
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hX v hv
      obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hX w hw
      have hr := h2 _ _ _ _ p5 q5 (p6 ▸ hv) (q6 ▸ hw) (by rw [← p6, ← q6]; exact hne)
      have l1 := ab_len cs χ hn (X v)
      have l2 := ab_len cs χ hn (X w)
      have s1 := ab_sum cs χ hn p1
      have s2 := ab_sum cs χ hn q1
      have b1 := (X v).2.2
      have b2 := (X w).2.2
      rw [← s1, ← s2] at hr
      exact of_rule (n := n) (by omega) (by omega) (by omega) (by omega) hm (by omega) (by linarith) (by rw [p4, l1]; push_cast; ring) (by rw [q4, l2]; push_cast; ring) hr
    obtain ⟨F, hF1, hF2, hF3⟩ := tree f (univ : Finset ZN) (univ : Finset ZN) (fun v => Ar cs χ hn (X v)) S rfl (fun _ _ => subset_univ _) (fun _ _ => subset_univ _)
      (by
        intro v hv w hw
        by_cases hne : v = w
        · subst hne; exact Or.inl Subset.rfl
        · rcases le_total (X v).1 (X w).1 with hle | hle
          · exact (main v hv w hw hne hle).2.1
          · exact NC_symm (main w hw v hv (Ne.symm hne) hle).2.1)
      (by
        intro v hv w hw
        by_cases hne : v = w
        · subst hne; rw [inter_self, inter_self, card_Ar, (hX v hv).2.2.2.1]
        · rcases le_total (X v).1 (X w).1 with hle | hle
          · exact (main v hv w hw hne hle).2.2
          · rw [inter_comm, inter_comm (S v)]; exact (main w hw v hv (Ne.symm hne) hle).2.2)
    let σ : Equiv.Perm ZN := Equiv.ofBijective F (Finite.injective_iff_bijective.1 fun a b h => hF1 (by simp) (by simp) h)
    obtain ⟨g, hg⟩ := of_perm cs χ hn σ
    have hpt : ∀ v ∈ f, v = V (X v) (ρ g (lv χ (X v))) := by
      intro v hv
      obtain ⟨p1, -, -, -, -, -, p7⟩ := hX v hv
      rw [lv_arc cs χ hn p1, act_wS cs χ hn hg]
      have e : (Ar cs χ hn (X v)).image σ = S v := hF3 v hv
      rw [e]; exact p7
    refine (h6 0 f).2 ⟨f.image X, g, ⟨fun x hx => ?_, fun x hx y hy hxy hle => ?_⟩, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨p1, p2, p3, -⟩ := hX v hv
      exact ⟨p1, p2, by rw [hoz, zero_add]; exact p3⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      exact (form_dl cs χ hn (hX v hv).1 (hX w hw).1).2 (main v hv w hw (fun e => hxy (by rw [e])) hle).1
    · rw [image_image]
      conv_lhs => rw [← image_id (s := f)]
      exact image_congr fun v hv => hpt v hv

end FUSSFIX

/-! # Blocks of `m` letters: the space of `A_n` inside the space of `A_(m(n+1)-1)` -/

namespace FUSSFIX

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL Finset

section Blocks

variable {n n' m : ℕ} (hN : n' + 1 = m * (n + 1))

/-- the block of a letter -/
def bet (n n' m : ℕ) (r : ZMod (n' + 1)) : ZMod (n + 1) := ((r.val / m : ℕ) : ZMod (n + 1))

include hN in
theorem m_pos : 0 < m := by rcases Nat.eq_zero_or_pos m with h | h; · subst h; omega
                            · exact h

include hN in
theorem bet_cast (c : ℤ) : bet n n' m (c : ZMod (n' + 1)) = ((c / m : ℤ) : ZMod (n + 1)) := by
  have hm := m_pos hN
  unfold bet
  have h : (((c : ZMod (n' + 1)).val : ℤ)) = c % ((n' + 1 : ℕ) : ℤ) := ZMod.val_intCast c
  have h2 : (((c : ZMod (n' + 1)).val / m : ℕ) : ZMod (n + 1)) = (((((c : ZMod (n' + 1)).val : ℤ) / (m : ℤ) : ℤ)) : ZMod (n + 1)) := by norm_cast
  rw [h2, h, cast_eq (n := n)]
  refine ⟨c / ((n' + 1 : ℕ) : ℤ), ?_⟩
  have h3 := Int.emod_add_mul_ediv c ((n' + 1 : ℕ) : ℤ)
  have h4 : c = c % ((n' + 1 : ℕ) : ℤ) + (c / ((n' + 1 : ℕ) : ℤ) * (n + 1)) * m := by
    conv_lhs => rw [← h3]
    rw [hN]; push_cast; ring
  conv_lhs => rw [h4]
  rw [Int.add_mul_ediv_right _ _ (by omega)]

/-- the letters of the blocks of `S` -/
def Bk (n' m : ℕ) (S : Finset (ZMod (n + 1))) : Finset (ZMod (n' + 1)) := univ.filter fun r => bet n n' m r ∈ S

theorem mem_Bk {S : Finset (ZMod (n + 1))} {r : ZMod (n' + 1)} : r ∈ Bk n' m S ↔ bet n n' m r ∈ S := by unfold Bk; simp

include hN in
theorem bet_sur (p : ZMod (n + 1)) : ∃ r : ZMod (n' + 1), bet n n' m r = p := by
  obtain ⟨a, rfl⟩ := exists_int p
  refine ⟨((m * a : ℤ) : ZMod (n' + 1)), ?_⟩
  rw [bet_cast hN, Int.mul_ediv_cancel_left _ (by have := m_pos hN; omega)]

include hN in
theorem card_fib (p : ZMod (n + 1)) : (univ.filter fun r : ZMod (n' + 1) => bet n n' m r = p).card = m := by
  have hm := m_pos hN
  have hNz : (n' : ℤ) + 1 = m * (n + 1) := by exact_mod_cast hN
  obtain ⟨a, rfl⟩ := exists_int p
  have e : (univ.filter fun r : ZMod (n' + 1) => bet n n' m r = (a : ZMod (n + 1))) = arc n' (m * a) (m * a + m) := by
    ext r
    obtain ⟨c, rfl⟩ := exists_int r
    rw [mem_filter, bet_cast hN, cast_eq (n := n), mem_arc]
    simp only [mem_univ, true_and]
    refine exists_congr fun k => ?_
    have h1 : (c + k * ((n' : ℤ) + 1)) / m = c / m + k * (n + 1) := by
      rw [hNz, show c + k * ((m : ℤ) * (n + 1)) = c + (k * (n + 1)) * m by ring, Int.add_mul_ediv_right _ _ (by omega)]
    rw [← h1]
    constructor
    · intro h
      have h2 := Int.mul_ediv_self_le (x := c + k * ((n' : ℤ) + 1)) (k := (m : ℤ)) (by omega)
      have h3 := Int.lt_mul_ediv_self_add (x := c + k * ((n' : ℤ) + 1)) (k := (m : ℤ)) (by omega)
      rw [← h] at h2 h3
      exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      exact le_antisymm (by rw [Int.le_ediv_iff_mul_le (by omega)]; linarith) (by
        have : (c + k * ((n' : ℤ) + 1)) / m < a + 1 := by rw [Int.ediv_lt_iff_lt_mul (by omega)]; linarith
        omega)
  rw [e]
  have := card_arc (n := n') (a := m * a) (b := m * a + m) (by omega) (by rw [hNz]; nlinarith)
  omega

include hN in
theorem card_Bk (S : Finset (ZMod (n + 1))) : (Bk n' m S).card = m * S.card := by
  rw [card_eq_sum_card_fiberwise (f := bet n n' m) (t := S) (fun r hr => mem_coe.2 (mem_Bk.1 (mem_coe.1 hr)))]
  rw [sum_const_nat (m := m), mul_comm]
  intro p hp
  refine Eq.trans ?_ (card_fib hN p)
  congr 1
  ext r
  simp only [mem_filter, mem_univ, true_and, mem_Bk]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hp, h⟩⟩

theorem Bk_compl (S : Finset (ZMod (n + 1))) : Bk n' m Sᶜ = (Bk n' m S)ᶜ := by ext r; simp [mem_Bk]

theorem Bk_cpl (j : ℤ) (S : Finset (ZMod (n + 1))) : Bk n' m (cpl j S) = cpl j (Bk n' m S) := by
  by_cases h : Even j
  · rw [cpl_even h, cpl_even h]
  · rw [cpl_odd h, cpl_odd h, Bk_compl]

include hN in
theorem Bk_sub {S T : Finset (ZMod (n + 1))} : Bk n' m S ⊆ Bk n' m T ↔ S ⊆ T := by
  constructor
  · intro h p hp
    obtain ⟨r, rfl⟩ := bet_sur (n' := n') hN p
    exact mem_Bk.1 (h (mem_Bk.2 hp))
  · intro h r hr
    exact mem_Bk.2 (h (mem_Bk.1 hr))

include hN in
theorem Bk_ssub {S T : Finset (ZMod (n + 1))} : Bk n' m S ⊂ Bk n' m T ↔ S ⊂ T := by
  rw [ssubset_iff_subset_not_subset, ssubset_iff_subset_not_subset, Bk_sub hN, Bk_sub hN]

include hN in
/-- **the pair rule of `(A_n, m)` is the pair rule of `(A_n', 1)` on the blocks** -/
theorem Rule_Bk (S T : Finset (ZMod (n + 1))) (t t' : ℤ) : Rule n' 1 (Bk n' m S) (Bk n' m T) (m * t) (m * t') ↔ Rule n m S T t t' := by
  have hNz : (n' : ℤ) + 1 = m * (n + 1) := by exact_mod_cast hN
  unfold Rule
  refine exists_congr fun j => ?_
  rw [← Bk_cpl, Bk_ssub hN, Bk_ssub hN, card_Bk hN, card_Bk hN]
  have e1 : ((1 : ℕ) : ℤ) * (m * t' - m * t) - j * (((1 : ℕ) : ℤ) * ((n' : ℤ) + 1) + 2) = m * (t' - t) - j * (m * (n + 1) + 2) := by rw [hNz]; push_cast; ring
  have e2 : ((1 : ℕ) : ℤ) * (((m * (cpl j T).card : ℕ) : ℤ) - ((m * S.card : ℕ) : ℤ)) = m * (((cpl j T).card : ℤ) - S.card) := by push_cast; ring
  have e3 : ((1 : ℕ) : ℤ) * (((m * S.card : ℕ) : ℤ) - ((m * (cpl j T).card : ℕ) : ℤ)) = m * ((S.card : ℤ) - (cpl j T).card) := by push_cast; ring
  rw [e1, e2, e3]

include hN in
theorem Bk_ne {S : Finset (ZMod (n + 1))} (h : S.Nonempty) (h' : S ≠ univ) : (Bk n' m S).Nonempty ∧ Bk n' m S ≠ univ := by
  constructor
  · obtain ⟨p, hp⟩ := h
    obtain ⟨r, rfl⟩ := bet_sur (n' := n') hN p
    exact ⟨r, mem_Bk.2 hp⟩
  · intro e
    refine h' (eq_univ_iff_forall.2 fun p => ?_)
    obtain ⟨r, rfl⟩ := bet_sur (n' := n') hN p
    exact mem_Bk.1 (e ▸ mem_univ r)

/-- the choice of the shift that makes the time a multiple of `m` with the right parity -/
theorem shift_arith (hm : 0 < m) (t' c c' s M : ℤ) (h1 : (t' - c' - (m * s - 1)) % 2 = 0) (h2 : (m * (c - 1) - (c' - 1)) % 2 = 0) :
    ∃ k t₀ : ℤ, t' + k * (m * M + 2) = m * t₀ ∧ (t₀ - c - ((if Even k then s else M - s) - 1)) % 2 = 0 := by
  rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
  · have hr0 : 0 < r := by omega
    have e : (m : ℤ) = 2 * r := by exact_mod_cast hr
    have h3 : t' % 2 = 0 := by
      have a1 : (m : ℤ) * s = 2 * (r * s) := by rw [e]; ring
      have a2 : (m : ℤ) * (c - 1) = 2 * (r * (c - 1)) := by rw [e]; ring
      rw [a1] at h1; rw [a2] at h2
      omega
    obtain ⟨s', hs'⟩ : ∃ s', t' = 2 * s' := ⟨t' / 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℤ, j = (c + s + 1) % 2 := ⟨_, rfl⟩
    refine ⟨-s' + r * j, (-s' + r * j) * M + j, by rw [hs', e]; ring, ?_⟩
    split_ifs with hk
    · obtain ⟨u, hu⟩ := hk
      rw [hu, show (u + u) * M = 2 * (u * M) by ring]; omega
    · obtain ⟨u, hu⟩ := Int.not_even_iff_odd.1 hk
      rw [hu, show (2 * u + 1) * M = 2 * (u * M) + M by ring]; omega
  · have e : (m : ℤ) = 2 * r + 1 := by exact_mod_cast hr
    have a1 : (m : ℤ) * s = 2 * (r * s) + s := by rw [e]; ring
    have a2 : (m : ℤ) * (c - 1) = 2 * (r * (c - 1)) + (c - 1) := by rw [e]; ring
    rw [a1] at h1; rw [a2] at h2
    refine ⟨-t' * (r + 1), -t' * (r + 1) * M - t', by rw [e]; ring, ?_⟩
    split_ifs with hk
    · obtain ⟨u, hu⟩ := hk
      rw [hu, show (u + u) * M = 2 * (u * M) by ring]; omega
    · obtain ⟨u, hu⟩ := Int.not_even_iff_odd.1 hk
      rw [hu, show (2 * u + 1) * M = 2 * (u * M) + M by ring]; omega

variable {W W' : Type} [Group W] [Finite W] [Group W'] [Finite W'] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (hn : 0 < n)
  (cs' : CoxeterSystem (CoxeterMatrix.A n') W') (χ' : Bicolouring cs') (hn' : 0 < n')

/-- the block vector of a letter -/
noncomputable def blk (p : ZMod (n + 1)) : Fin n' →₀ ℝ := wS cs' χ' hn' (Bk n' m {p})

theorem blk_sum (x : ZMod (n + 1) → ℝ) : ∑ p, x p • blk (m := m) cs' χ' hn' p = ∑ r, x (bet n n' m r) • lz cs' χ' hn' r := by
  rw [← Finset.sum_fiberwise univ (bet n n' m) fun r => x (bet n n' m r) • lz cs' χ' hn' r]
  refine sum_congr rfl fun p _ => ?_
  unfold blk wS Bk
  rw [smul_sum]
  simp only [mem_singleton]
  refine sum_congr rfl fun r hr => ?_
  rw [(mem_filter.1 hr).2]

/-- the map of `V(A_n)` into `V(A_n')` that sends a letter to its block -/
noncomputable def phi : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin n' →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i : Fin n => blk (m := m) cs' χ' hn' (taue cs χ hn i.castSucc) - blk (m := m) cs' χ' hn' (taue cs χ hn i.succ)

theorem phi_lz (p : ZMod (n + 1)) : phi (m := m) cs χ hn cs' χ' hn' (lz cs χ hn p) = blk (m := m) cs' χ' hn' p := by
  have h1 : ∀ i : Fin n, phi (m := m) cs χ hn cs' χ' hn' (simpleRoot i) = blk (m := m) cs' χ' hn' (taue cs χ hn i.castSucc) - blk (m := m) cs' χ' hn' (taue cs χ hn i.succ) := by
    intro i; unfold phi simpleRoot; rw [Finsupp.linearCombination_single, one_smul]
  let g : ZMod (n + 1) → (Fin n' →₀ ℝ) := fun p => phi (m := m) cs χ hn cs' χ' hn' (lz cs χ hn p) - blk (m := m) cs' χ' hn' p
  have h2 : ∀ i : Fin n, g (taue cs χ hn i.castSucc) = g (taue cs χ hn i.succ) := by
    intro i
    have h := h1 i
    rw [root_lz cs χ hn i, map_sub] at h
    change _ - _ = _ - _
    rw [sub_eq_sub_iff_sub_eq_sub, h]
  have h3 : ∀ j : Fin (n + 1), g (taue cs χ hn j) = g (taue cs χ hn 0) := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← h2, ih]
  have h4 : ∑ p, g p = 0 := by
    change ∑ p, (_ - _) = _
    rw [sum_sub_distrib, ← map_sum, sum_lz, map_zero, zero_sub, neg_eq_zero]
    have := blk_sum (m := m) (n := n) cs' χ' hn' fun _ => 1
    simp only [one_smul] at this
    rw [this, sum_lz]
  have h5 : ∀ p, g p = g (taue cs χ hn 0) := fun p => by have := h3 ((taue cs χ hn).symm p); rwa [Equiv.apply_symm_apply] at this
  rw [sum_congr rfl fun p _ => h5 p, sum_const, card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at h4
  have h6 : g p = 0 := by rw [h5 p]; exact h4.resolve_left (by positivity)
  exact sub_eq_zero.1 h6

theorem phi_sum (x : ZMod (n + 1) → ℝ) : phi (m := m) cs χ hn cs' χ' hn' (∑ p, x p • lz cs χ hn p) = ∑ r, x (bet n n' m r) • lz cs' χ' hn' r := by
  rw [map_sum, ← blk_sum]
  exact sum_congr rfl fun p _ => by rw [map_smul, phi_lz]

theorem phi_wS (S : Finset (ZMod (n + 1))) : phi (m := m) cs χ hn cs' χ' hn' (wS cs χ hn S) = wS cs' χ' hn' (Bk n' m S) := by
  classical
  have h := phi_sum (m := m) cs χ hn cs' χ' hn' fun p => if p ∈ S then 1 else 0
  simp only [ite_smul, one_smul, zero_smul, sum_ite_mem, univ_inter] at h
  unfold wS
  rw [h]
  unfold Bk
  rw [sum_filter]

include hN in
theorem phi_inj : Function.Injective (phi (m := m) cs χ hn cs' χ' hn') := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨x, rfl⟩ := span_lz cs χ hn v
  rw [phi_sum] at hv
  have h := ker_lz cs' χ' hn' _ hv
  have h2 : ∀ p, x p = x 0 := by
    intro p
    obtain ⟨r, rfl⟩ := bet_sur (n' := n') hN p
    obtain ⟨r₀, h0⟩ := bet_sur (n' := n') hN (0 : ZMod (n + 1))
    rw [h r r₀, h0]
  rw [sum_congr rfl fun p _ => by rw [h2 p], ← smul_sum, sum_lz, smul_zero]

/-- the elements that fix each block vector -/
def DD (n m : ℕ) : Set W' := {w | ∀ p : ZMod (n + 1), F16.CoxeterSystem.geometricRepresentation cs' w (blk (m := m) cs' χ' hn' p) = blk (m := m) cs' χ' hn' p}

theorem swap_DD {r r' : ZMod (n' + 1)} (h : bet n n' m r = bet n n' m r') {w : W'}
    (hw : ∀ p, F16.CoxeterSystem.geometricRepresentation cs' w (lz cs' χ' hn' p) = lz cs' χ' hn' (Equiv.swap r r' p)) : w ∈ DD cs' χ' hn' n m := by
  intro p
  unfold blk
  rw [act_wS cs' χ' hn' hw]
  congr 1
  have key : ∀ q, bet n n' m (Equiv.swap r r' q) = bet n n' m q := by
    intro q
    by_cases h1 : q = r
    · subst h1; rw [Equiv.swap_apply_left, h]
    · by_cases h2 : q = r'
      · subst h2; rw [Equiv.swap_apply_right, h]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  ext q
  rw [mem_image]
  constructor
  · rintro ⟨q', hq', rfl⟩
    rw [mem_Bk, key]; exact mem_Bk.1 hq'
  · intro hq
    exact ⟨Equiv.swap r r' q, by rw [mem_Bk, key]; exact mem_Bk.1 hq, Equiv.swap_apply_self _ _ _⟩

include hN in
/-- **the fixed space is the image of `V(A_n)`** -/
theorem fix_phi (y : Fin n' →₀ ℝ) : (∀ g ∈ DD cs' χ' hn' n m, F16.CoxeterSystem.geometricRepresentation cs' g y = y) ↔ ∃ v, phi (m := m) cs χ hn cs' χ' hn' v = y := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := span_lz cs' χ' hn' y
    have h1 : ∀ r r', bet n n' m r = bet n n' m r' → x r = x r' := by
      intro r r' hr
      obtain ⟨w, hw⟩ := of_perm cs' χ' hn' (Equiv.swap r r')
      have h2 := h w (swap_DD cs' χ' hn' hr hw)
      rw [map_sum] at h2
      simp only [map_smul, hw] at h2
      have h4 : ∑ q, x q • lz cs' χ' hn' (Equiv.swap r r' q) = ∑ q, x (Equiv.swap r r' q) • lz cs' χ' hn' q := by
        refine Eq.trans ?_ (Equiv.sum_comp (Equiv.swap r r') fun q => x (Equiv.swap r r' q) • lz cs' χ' hn' q)
        exact sum_congr rfl fun q _ => by rw [Equiv.swap_apply_self]
      have h5 : ∑ q, (x (Equiv.swap r r' q) - x q) • lz cs' χ' hn' q = 0 := by
        have h6 := h4.symm.trans h2
        rw [← sub_eq_zero, ← sum_sub_distrib] at h6
        rw [← h6]
        exact sum_congr rfl fun q _ => sub_smul _ _ _
      have h3 := ker_lz cs' χ' hn' _ h5 r r'
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h3
      linarith
    choose r₀ hr₀ using bet_sur (n' := n') hN
    refine ⟨∑ p, x (r₀ p) • lz cs χ hn p, ?_⟩
    rw [phi_sum (m := m) cs χ hn cs' χ' hn' fun p => x (r₀ p)]
    exact sum_congr rfl fun r _ => by rw [h1 (r₀ (bet n n' m r)) r (hr₀ _)]
  · rintro ⟨v, rfl⟩ g hg
    obtain ⟨x, rfl⟩ := span_lz cs χ hn v
    rw [phi_sum, ← blk_sum, map_sum]
    exact sum_congr rfl fun p _ => by rw [map_smul, hg p]

/-- a set whose weight is fixed is a union of blocks -/
theorem fix_Bk {S' : Finset (ZMod (n' + 1))} (h1 : S'.Nonempty) (h2 : S' ≠ univ)
    (h : ∀ g ∈ DD cs' χ' hn' n m, F16.CoxeterSystem.geometricRepresentation cs' g (wS cs' χ' hn' S') = wS cs' χ' hn' S') : S' = Bk n' m (S'.image (bet n n' m)) := by
  ext r
  rw [mem_Bk, mem_image]
  constructor
  · exact fun hr => ⟨r, hr, rfl⟩
  · rintro ⟨r', hr', e⟩
    obtain ⟨w, hw⟩ := of_perm cs' χ' hn' (Equiv.swap r r')
    have h3 := h w (swap_DD cs' χ' hn' e.symm hw)
    rw [act_wS cs' χ' hn' hw] at h3
    have h4 := wS_inj cs' χ' hn' (h1.image _) (fun e2 => h2 (by
      refine eq_univ_of_card _ ?_
      rw [← card_image_of_injective S' (Equiv.swap r r').injective, e2, card_univ])) h1 h2 h3
    rw [← h4]
    exact mem_image.2 ⟨r', hr', Equiv.swap_apply_right _ _⟩

include hN in
/-- each element of `W` comes from an element of `W'` that permutes the blocks -/
theorem lift_w (w : W) : ∃ w' : W', ∀ v, F16.CoxeterSystem.geometricRepresentation cs' w' (phi (m := m) cs χ hn cs' χ' hn' v) =
    phi (m := m) cs χ hn cs' χ' hn' (F16.CoxeterSystem.geometricRepresentation cs w v) := by
  classical
  obtain ⟨σ, hσ⟩ := perm_of cs χ hn w
  have hd : ∀ p q : ZMod (n + 1), p ≠ q → Disjoint (Bk n' m {p}) (Bk n' m {q}) := fun p q hpq => disjoint_left.2 fun r h1 h2 =>
    hpq ((mem_singleton.1 (mem_Bk.1 h1)).symm.trans (mem_singleton.1 (mem_Bk.1 h2)))
  obtain ⟨F, hF1, -, hF3⟩ := tree (univ : Finset (ZMod (n + 1))) (univ : Finset (ZMod (n' + 1))) (univ : Finset (ZMod (n' + 1))) (fun p => Bk n' m {p}) (fun p => Bk n' m {σ p}) rfl
    (fun _ _ => subset_univ _) (fun _ _ => subset_univ _)
    (fun p _ q _ => by
      by_cases h : p = q
      · subst h; exact Or.inl Subset.rfl
      · exact Or.inr (Or.inr (Or.inl (hd p q h))))
    (fun p _ q _ => by
      by_cases h : p = q
      · subst h; simp only [inter_self]; rw [card_Bk hN, card_Bk hN]; simp
      · rw [disjoint_iff_inter_eq_empty.1 (hd p q h), disjoint_iff_inter_eq_empty.1 (hd _ _ fun e => h (σ.injective e))])
  let τ : Equiv.Perm (ZMod (n' + 1)) := Equiv.ofBijective F (Finite.injective_iff_bijective.1 fun a b h => hF1 (by simp) (by simp) h)
  obtain ⟨w', hw'⟩ := of_perm cs' χ' hn' τ
  have h1 : ∀ p, F16.CoxeterSystem.geometricRepresentation cs' w' (blk (m := m) cs' χ' hn' p) = blk (m := m) cs' χ' hn' (σ p) := by
    intro p
    unfold blk
    rw [act_wS cs' χ' hn' hw']
    congr 1
    exact hF3 p (mem_univ _)
  refine ⟨w', fun v => ?_⟩
  obtain ⟨x, rfl⟩ := span_lz cs χ hn v
  rw [map_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul, phi_lz, h1, hσ, phi_lz]

end Blocks

end FUSSFIX

/-! # The half step: multiplication by `ζ = exp(πi/(h + 2))` is a symmetry of the doubled cluster fan -/

namespace FUSSFIX

open F1 F16 F74 F18 ROTCM
open HXT41 (levIdx)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Half
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- if `v` and `w` are adjacent across the two copies, so are
`R w` and `v` -/
theorem mixedAdj_half (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ))
    (hadj : mixedAdj cs χ ω k v w) : mixedAdj cs χ ω k (Rx χ w) v := by
  have hDEC := HXT41.eq_kDec_of_isDecoration cs hM χ hk
  have hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) := HXT41.levIdx_spec cs hM χ
  have hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs hM χ
  have hABS : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs → absDk χ k v w = ((levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ)).natAbs :=
    HXT43.absDk_eq cs χ k hDEC hSPEC
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have hsq : ∀ e : Bool, χ.prod e * χ.prod e = 1 := F44.Bridge.prod_mul_self cs χ
  have hINV : ∀ (e : Bool) (L : ℕ), (altProd (χ.prod e) (χ.prod (!e)) L)⁻¹ =
      if L % 2 = 0 then altProd (χ.prod (!e)) (χ.prod e) L else altProd (χ.prod e) (χ.prod (!e)) L := fun e L => altInv (hsq e) (hsq _) L
  have hFIX : ∀ (e : Bool) {j : B}, χ.colour j ≠ e → CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω j) = ω j := HXT71.prod_omega cs χ hω
  have hRED : ∀ (e : Bool) (L : ℕ) {j : B}, (Even L ↔ χ.colour j ≠ e) →
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) (L + 1)) (ω j) =
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) L) (ω j) := HXT71.altProd_succ_omega cs χ hω
  have hAW : χ.AWWord := (F16.Glue.awWord_iff_F9 χ).mpr (F9.lemmaAW_word cs ((F16.Glue.isIrreducible_iff_F9 M).mp hM) (F16.Glue.toF9 χ))
  have hW0 := HXT71.longest_mul_longest cs
  have hROOT : ∀ {v : CPFVtx B}, v ∈ verts (cpf cs χ) → v.root ∈ aPos cs := fun h => ((F44.Vert.mem_verts_cpf cs χ _).1 h).1
  have htop := F44.top_levels cs χ hL
  have hRXV : ∀ {w : CPFVtx B}, w ∈ verts (cpf cs χ) → Rx χ w ∈ verts (cpf cs χ) := F47.OptApi.rx_mem_verts cs χ
  have hRX : ∀ {w : CPFVtx B}, w ∈ verts (cpf cs χ) → Rx χ w = ⟨Rphi χ w.root, if χ.order ≤ levIdx χ w.root then -w.pt else w.pt⟩ := by
    intro w hw
    rw [(F44.rx_eq cs χ hL w hw).1]
    have hr := hROOT hw
    have hiff : ((∃ i, χ.colour i = false ∧ w.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ w.root = -simpleRoot i) ↔ χ.order ≤ levIdx χ w.root := by
      constructor
      · rintro (h | h)
        · have : w.root ∈ lev χ χ.order := by rw [htop.1]; exact h
          rw [hLEV (by omega) this]
        · have : w.root ∈ lev χ (χ.order + 1) := by rw [htop.2]; exact h
          rw [hLEV (by omega) this]; omega
      · intro h
        obtain ⟨h1, h2⟩ := hSPEC hr
        rcases (show levIdx χ w.root = χ.order ∨ levIdx χ w.root = χ.order + 1 by omega) with e | e
        · rw [e, htop.1] at h2; exact Or.inl h2
        · rw [e, htop.2] at h2; exact Or.inr h2
    by_cases h : χ.order ≤ levIdx χ w.root
    · rw [if_pos h, if_pos (hiff.2 h)]
    · rw [if_neg h, if_neg fun h' => h (hiff.1 h')]
  have hLEVR : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ (Rphi χ a) = if levIdx χ a < χ.order then levIdx χ a + 2 else levIdx χ a - χ.order := by
    intro a ha
    obtain ⟨h1, h2⟩ := hSPEC ha
    have h3 : Rphi χ a ∈ lev χ ((levIdx χ a + 2) % (χ.order + 2)) := by
      rw [← hL.2.2 _ h1]; exact ⟨a, h2, rfl⟩
    have h4 := hLEV (by have := Nat.mod_lt (levIdx χ a + 2) (show 0 < χ.order + 2 by omega); omega) h3
    rw [h4]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show levIdx χ a + 2 = (levIdx χ a - χ.order) + (χ.order + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hZ : ∀ {v w : CPFVtx B}, v ∈ verts (cpf cs χ) → w ∈ verts (cpf cs χ) → mixedAdj cs χ ω k v w → mixedAdj cs χ ω k (Rx χ w) v := by
    intro v w hv hw h
    exact mixedAdj_zeta cs hM χ hω k (rev_omega cs χ hINV hFIX hRED) (wrap_omega cs χ hINV hFIX hRED hW0 (HXT71.altProd_mul_longest cs hM χ) hAW)
      hROOT (fun ha => (hSPEC ha).1) hABS hRX hRXV hLEVR
      (HXT70.colour_label cs χ hω hSPEC (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω)) hW0 (HXT71.longest_omega cs hω) hv hw h
  exact hZ hv hw hadj

end Half

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the vertex map of the half step: `(a, y)` in the first copy goes to `(a, y)` in the second, and `(a, y)` in the second goes to `R(a, y)` in the first -/
noncomputable def tz (Q : CoxFactor) (v : XiVtx Q.B) : XiVtx Q.B := ⟨!v.half, if v.half then Rx Q.chi v.vtx else v.vtx⟩

/-- **the half step maps faces of the doubled fan to faces** -/
theorem Xi_half (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2)))
    (hk : IsDecoration Q.cs Q.chi k) {c : Finset (XiVtx Q.B)} (hc : c ∈ Xi Q.cs Q.chi ω k) : c.image (tz Q) ∈ Xi Q.cs Q.chi ω k := by
  classical
  unfold Xi at hc ⊢
  obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
  unfold xiFacets at hf
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨hq', hadj⟩ := Finset.mem_filter.1 hq
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq'
  have hV : ∀ {s : Finset (CPFVtx Q.B)}, s ∈ F1.facets (cpf Q.cs Q.chi) → ∀ v ∈ s, v ∈ verts (cpf Q.cs Q.chi) := fun hs v hv =>
    cpf_face_subset_verts Q.cs Q.chi _ (Finset.mem_filter.1 hs).1 hv
  refine Finset.mem_biUnion.2 ⟨(q.2.image (Rx Q.chi)).image (XiVtx.mk false) ∪ q.1.image (XiVtx.mk true), ?_, ?_⟩
  · unfold xiFacets
    refine Finset.mem_image.2 ⟨(q.2.image (Rx Q.chi), q.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨facet_R Q h2, h1⟩, ?_⟩, rfl⟩
    intro v hv v' hv'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    exact mixedAdj_half Q.cs Q.irr Q.chi hω k hk (hV h1 v' hv') (hV h2 y hy) (hadj v' hv' y hy)
  · rw [Finset.mem_powerset]
    refine (Finset.image_subset_image (Finset.mem_powerset.1 hcf)).trans ?_
    rw [Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image]
    refine Finset.union_subset ?_ ?_
    · refine Finset.Subset.trans (Finset.image_subset_image Finset.Subset.rfl) (Finset.Subset.trans ?_ Finset.subset_union_right)
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image.2 ⟨v, hv, rfl⟩
    · refine Finset.Subset.trans ?_ Finset.subset_union_left
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image.2 ⟨v, hv, rfl⟩

set_option maxHeartbeats 1000000 in
/-- the half step acts on the rays as multiplication by `exp(πi/(h + 2))` -/
theorem ray_half (Q : CoxFactor) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) (hk : IsDecoration Q.cs Q.chi k) {a : XiVtx Q.B} (ha : a.vtx ∈ verts (cpf Q.cs Q.chi)) :
    xiRay Q.chi k (tz Q a) = rotL Q.B (Real.pi / ((Q.chi.order : ℝ) + 2)) (xiRay Q.chi k a) := by
  have hstep : ∀ v : CPFVtx Q.B, xiRay Q.chi k ⟨true, v⟩ = rotL Q.B (Real.pi / ((Q.chi.order : ℝ) + 2)) (xiRay Q.chi k ⟨false, v⟩) := by
    intro v
    have e : xiAngle Q.chi k ⟨true, v⟩ = Real.pi / ((Q.chi.order : ℝ) + 2) + xiAngle Q.chi k ⟨false, v⟩ := by
      unfold xiAngle; simp only [if_true]; rw [if_neg (by decide)]; ring
    unfold xiRay
    rw [e, rotL_apply]
    simp only [Real.cos_add, Real.sin_add, smul_smul, ← sub_smul, ← add_smul]
  obtain ⟨b, v⟩ := a
  cases b
  · exact hstep v
  · change xiRay Q.chi k ⟨false, Rx Q.chi v⟩ = _
    rw [ray_R Q.cs Q.chi k hk false ha, hstep v, ← rotL_add]
    have e2 : 2 * Real.pi / ((Q.chi.order : ℝ) + 2) = Real.pi / ((Q.chi.order : ℝ) + 2) + Real.pi / ((Q.chi.order : ℝ) + 2) := by ring
    rw [e2]

end FUSSFIX

/-! # The restriction principle: a Fuss complex that is a part of a cluster parking complex over a fixed space has an invariant fan -/

namespace FUSSFIX

open F1 F16 F74 F18 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem fan_ray_inj {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    {a b : ι} (ha : {a} ∈ Φ) (hb : {b} ∈ Φ) (h : ρ a = ρ b) : a = b := by
  by_contra hab
  have h1 : ρ a ∈ coneOf ρ {a} := ⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩
  have h2 : ρ a ∈ coneOf ρ {b} := ⟨fun _ => 1, fun _ _ => zero_le_one, by simp [h]⟩
  have h3 : ρ a ∈ coneOf ρ ({a} ∩ {b}) := by rw [← hF.2.2.2.1 _ ha _ hb]; exact ⟨h1, h2⟩
  have h4 : ({a} : Finset ι) ∩ {b} = ∅ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, h5⟩; exact hab h5
  rw [h4] at h3
  obtain ⟨l, -, h5⟩ := h3
  have h6 := (hF.2.2.1 _ ha).ne_zero ⟨a, Finset.mem_singleton_self a⟩
  exact h6 (by simpa using h5)

theorem rotL_inj {B : Type} (θ : ℝ) : Function.Injective (rotL B θ) := by
  intro x y h
  have h1 := congrArg (rotL B (-θ)) h
  rw [← rotL_add, ← rotL_add, neg_add_cancel] at h1
  simpa [rotL_apply] using h1

theorem rotL_mem {B : Type} (Y : Submodule ℝ (B →₀ ℝ)) (θ : ℝ) {z : (B →₀ ℝ) × (B →₀ ℝ)} (h : z ∈ Y.prod Y) : rotL B θ z ∈ Y.prod Y := by
  rw [Submodule.mem_prod] at h ⊢
  rw [rotL_apply]
  exact ⟨Y.sub_mem (Y.smul_mem _ h.1) (Y.smul_mem _ h.2), Y.add_mem (Y.smul_mem _ h.1) (Y.smul_mem _ h.2)⟩

theorem pt_mem {B : Type} (Y : Submodule ℝ (B →₀ ℝ)) (θ : ℝ) {p : B →₀ ℝ} (h : (Real.cos θ • p, Real.sin θ • p) ∈ Y.prod Y) : p ∈ Y := by
  rw [Submodule.mem_prod] at h
  have h1 := Y.add_mem (Y.smul_mem (Real.cos θ) h.1) (Y.smul_mem (Real.sin θ) h.2)
  simp only [smul_smul, ← add_smul] at h1
  rw [show Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 by nlinarith [Real.sin_sq_add_cos_sq θ], one_smul] at h1
  exact h1

/-- multiplication by `exp(πi/(mh + 2))` acts on the rays of the vertices as the vertex map `zt`, for every `W` and every `m` -/
theorem zt_ray {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ}
    (hm : 1 ≤ m) (a : Cop Bool (FussVtx B)) (ha : a.vx ∈ verts (cpfL cs χ m)) : (FUSSA1.zt χ m a).vx ∈ verts (cpfL cs χ m) ∧
      ray χ m (FUSSA1.zt χ m a).cp (FUSSA1.zt χ m a).vx = rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m a.cp a.vx) := by
  obtain ⟨h1, -, -, h4, -⟩ := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  obtain ⟨b, v⟩ := a
  cases b
  · exact ⟨ha, (h1 v ha).2.2.2.1.symm⟩
  · have hit : ∀ j : ℕ, (fuR χ m)^[j] v ∈ verts (cpfL cs χ m) := by
      intro j
      induction j with
      | zero => exact ha
      | succ j ih => rw [Function.iterate_succ_apply']; exact (h1 _ ih).2.1
    refine ⟨hit _, ?_⟩
    have h5 := (h1 _ (hit (m * χ.order + 1))).2.2.2.2.1
    rw [← Function.iterate_succ_apply' (fuR χ m), (h4 v ha).1] at h5
    exact h5.symm

/-- V → V'` an
injective linear map with image `Y` such that each `w ∈ W` comes from an element of `W'`. Let `m h = h'`, and let `μ` be a map from the vertices of `CPF^(m)(W)` onto the vertices of
`CPF(W')` over `Y` that agrees with `φ` on the rays, such that a set of vertices is a face of `CPF^(m)(W)` iff its image is a face of `CPF(W')`. -/
def RESTRICTZ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ), IsFundamentalWeights Q.M ω → ∀ k, IsDecoration Q.cs Q.chi k → ∀ (D : Set Q.G) (φ : (B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)),
      Function.Injective φ → LinearMap.range φ = fixSet Q.cs D →
      (∀ w : W, ∃ u : Q.G, ∀ v, F16.CoxeterSystem.geometricRepresentation Q.cs u (φ v) = φ (F16.CoxeterSystem.geometricRepresentation cs w v)) →
      m * χ.order = Q.chi.order →
      ∀ μ : FussVtx B → CPFVtx Q.B,
        (∀ v ∈ verts (cpfL cs χ m), ∀ b, xiRay Q.chi k ⟨b, μ v⟩ = φ.prodMap φ (ray χ m b v)) →
        (∀ s : Finset (FussVtx B), s ⊆ verts (cpfL cs χ m) → (s.image μ ∈ cpfOn Q.cs Q.chi (fixSet Q.cs D) ↔ s ∈ cpfL cs χ m)) →
        (∀ v', {v'} ∈ cpfOn Q.cs Q.chi (fixSet Q.cs D) → ∃ v ∈ verts (cpfL cs χ m), μ v = v') →
        ∃ Φ, IsFussFan cs χ m Φ ∧ ConjInv χ m Φ ∧ ∀ c ∈ Φ, c.image (FUSSA1.zt χ m) ∈ Φ

set_option maxHeartbeats 3000000 in
theorem restrictZ : RESTRICTZ := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm Q ω hω k hk D φ hφ hrange hlift hord μ h1 h2 h3
  obtain ⟨hF, hC, hI⟩ := partFan Q ω hω k hk D
  obtain ⟨hR1, hR2, -⟩ := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  set K := verts (cpfL cs χ m) with hK
  set Y := fixSet Q.cs D with hY
  set Ψ := xiOn Q ω k D with hΨ
  let Λ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) := φ.prodMap φ
  have hΛ : Function.Injective Λ := fun x y h => Prod.ext (hφ (congrArg Prod.fst h)) (hφ (congrArg Prod.snd h))
  have hE : LinearMap.range Λ = Y.prod Y := by
    ext z
    rw [Submodule.mem_prod, ← hrange]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨(a, b), Prod.ext ha hb⟩
  let V₀ : Finset (Cop Bool (FussVtx B)) := (Finset.univ ×ˢ K).image fun p => ⟨p.1, p.2⟩
  have hV₀ : ∀ a : Cop Bool (FussVtx B), a ∈ V₀ ↔ a.vx ∈ K := by
    intro a
    constructor
    · intro h; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h; exact (Finset.mem_product.1 hp).2
    · intro h; exact Finset.mem_image.2 ⟨(a.cp, a.vx), Finset.mem_product.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
  let ν : Cop Bool (FussVtx B) → XiVtx Q.B := fun a => ⟨a.cp, μ a.vx⟩
  have hinj : ∀ a ∈ V₀, ∀ a' ∈ V₀, ray χ m a.cp a.vx = ray χ m a'.cp a'.vx → a = a' := by
    rintro ⟨b, v⟩ ha ⟨b', v'⟩ ha' h
    obtain ⟨rfl, rfl⟩ := (hR2 v ((hV₀ _).1 ha) b).2 v' ((hV₀ _).1 ha') b' 1 one_pos (by rw [one_smul]; exact h)
    rfl
  have hνr : ∀ a ∈ V₀, xiRay Q.chi k (ν a) = Λ (ray χ m a.cp a.vx) := fun a ha => h1 a.vx ((hV₀ a).1 ha) a.cp
  have hν : Set.InjOn ν V₀ := fun a ha a' ha' h => hinj a ha a' ha' (hΛ (by rw [← hνr a ha, ← hνr a' ha', h]))
  have hface : ∀ (b : Bool) (s : Finset (FussVtx B)), s ⊆ K → ((s.image (Cop.mk b)).image ν ∈ Ψ ↔ s ∈ cpfL cs χ m) := by
    intro b s hs
    have e : (s.image (Cop.mk b)).image ν = (s.image μ).image (XiVtx.mk b) := by rw [Finset.image_image, Finset.image_image]; rfl
    rw [e, hC b, h2 s hs]
  have hsub : ∀ {s : Finset (FussVtx B)}, s ∈ cpfL cs χ m → s ⊆ K := fun hs v hv =>
    face_vert (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm hs hv
  have hsing : ∀ {v : FussVtx B}, v ∈ K → {v} ∈ cpfL cs χ m := fun {v} hv => (F16.RkTable.tbl_mem_verts (cpfL cs χ m) v).1 hv
  have hνs : ∀ a ∈ V₀, {ν a} ∈ Ψ := by
    rintro ⟨b, v⟩ ha
    have h4 := (hface b {v} (Finset.singleton_subset_iff.2 ((hV₀ _).1 ha))).2 (hsing ((hV₀ _).1 ha))
    simpa using h4
  have hsur : ∀ c ∈ Ψ, ∀ a' ∈ c, ∃ a ∈ V₀, ν a = a' := by
    rintro c hc ⟨b, v'⟩ ha
    have h4 : ({v'} : Finset (CPFVtx Q.B)).image (XiVtx.mk b) ∈ Ψ := hF.1.2 c hc _ (by rw [Finset.image_singleton]; exact Finset.singleton_subset_iff.2 ha)
    obtain ⟨v, hv, rfl⟩ := h3 v' ((hC b _).1 h4)
    exact ⟨⟨b, v⟩, (hV₀ _).2 hv, rfl⟩
  have hT := transfer hF Λ hΛ hE (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) V₀ ν hν hνr hsur
  set Φ := V₀.powerset.filter fun c => c.image ν ∈ Ψ with hΦ
  have hmem : ∀ {c}, c ∈ Φ ↔ c ⊆ V₀ ∧ c.image ν ∈ Ψ := by intro c; rw [hΦ, Finset.mem_filter, Finset.mem_powerset]
  -- transfer of a symmetry
  have sym : ∀ (T : Cop Bool (FussVtx B) → Cop Bool (FussVtx B)) (T' : XiVtx Q.B → XiVtx Q.B), (∀ a ∈ V₀, T a ∈ V₀) → (∀ c ∈ Ψ, c.image T' ∈ Ψ) →
      (∀ a ∈ V₀, xiRay Q.chi k (T' (ν a)) = Λ (ray χ m (T a).cp (T a).vx)) → ∀ c ∈ Φ, c.image T ∈ Φ := by
    intro T T' hT1 hT2 hT3 c hc
    obtain ⟨h4, h5⟩ := hmem.1 hc
    refine hmem.2 ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact hT1 a (h4 ha)
    · have e : (c.image T).image ν = (c.image ν).image T' := by
        rw [Finset.image_image, Finset.image_image]
        refine Finset.image_congr fun a ha => ?_
        have ha' : a ∈ V₀ := h4 ha
        refine fan_ray_inj hF (hνs _ (hT1 a ha')) ?_ ((hνr _ (hT1 a ha')).trans (hT3 a ha').symm)
        have := hT2 _ (hνs a ha')
        rwa [Finset.image_singleton] at this
      rw [e]; exact hT2 _ h5
  have hvtx : ∀ a ∈ V₀, (ν a).vtx ∈ verts (cpf Q.cs Q.chi) := fun a ha =>
    F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k (mem_xiOn.1 (hνs a ha)).1 (Finset.mem_singleton_self _)
  -- a symmetry of `Ξ(W')` whose linear map keeps `Y ⊗ ℂ`
  have keepY : ∀ (T' : XiVtx Q.B → XiVtx Q.B), (∀ c ∈ Xi Q.cs Q.chi ω k, c.image T' ∈ Xi Q.cs Q.chi ω k) →
      (∀ c ∈ Ψ, ∀ a ∈ c, xiRay Q.chi k (T' a) ∈ Y.prod Y) → ∀ c ∈ Ψ, c.image T' ∈ Ψ := by
    intro T' h4 h5 c hc
    refine mem_xiOn.2 ⟨h4 c (mem_xiOn.1 hc).1, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact pt_mem Y _ (h5 c hc a ha)
  have hordR : ((Q.chi.order : ℕ) : ℝ) = (m : ℝ) * (χ.order : ℝ) := by rw [← hord]; push_cast; ring
  have hL : (0 : ℝ) < (m : ℝ) * (χ.order : ℝ) + 2 := by positivity
  refine ⟨Φ, ⟨hT, fun b s => ?_, fun w => ?_, ?_⟩, ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨h4, h5⟩ := hmem.1 h
      have hs : s ⊆ K := fun v hv => (hV₀ ⟨b, v⟩).1 (h4 (Finset.mem_image_of_mem _ hv))
      exact (hface b s hs).1 h5
    · intro h
      refine hmem.2 ⟨fun x hx => ?_, (hface b s (hsub h)).2 h⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact (hV₀ _).2 (hsub h hv)
  · obtain ⟨u, hu⟩ := hlift w
    refine sym _ (liftXi (act Q.cs u)) (fun a ha => (hV₀ _).2 ((hR1 a.vx ((hV₀ a).1 ha)).1 w).1) (hI u fun y hy => ?_) fun a ha => ?_
    · rw [← hrange] at hy ⊢
      obtain ⟨v, rfl⟩ := hy
      exact ⟨_, (hu v).symm⟩
    · have e1 : xiRay Q.chi k (liftXi (act Q.cs u) (ν a)) = LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation Q.cs u) (F16.CoxeterSystem.geometricRepresentation Q.cs u)
          (xiRay Q.chi k (ν a)) := by
        simp only [xiRay, xiAngle, act, liftXi, LinearMap.prodMap_apply, map_smul]
        rfl
      have e2 := ((hR1 a.vx ((hV₀ a).1 ha)).1 w).2 a.cp
      change _ = Λ (ray χ m a.cp (fuAct cs w a.vx))
      rw [e1, hνr a ha, e2]
      exact Prod.ext (hu _) (hu _)
  · have hrow : ∀ (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)), rowL Q.chi (Q.chi.order + 1, 1) z = rotL Q.B (2 * Real.pi * ((Q.chi.order + 1 : ℕ) : ℝ) / ((Q.chi.order : ℝ) + 2)) z := by
      intro z
      change rotL Q.B _ (_, _) = _
      congr 1
      exact Prod.ext (F16.Glue.geometricRepresentation_one_apply Q.cs _) (F16.Glue.geometricRepresentation_one_apply Q.cs _)
    have hray : ∀ c ∈ Ψ, ∀ a ∈ c, xiRay Q.chi k (liftXi (rowT Q.chi (Q.chi.order + 1, 1)) a) = rowL Q.chi (Q.chi.order + 1, 1) (xiRay Q.chi k a) := by
      rintro c hc ⟨b, v⟩ ha
      exact (ray_row Q.cs Q.chi k hk b (Q.chi.order + 1, 1) (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k (mem_xiOn.1 hc).1 ha)).1
    refine sym _ (liftXi (rowT Q.chi (Q.chi.order + 1, 1))) (fun a ha => (hV₀ _).2 (hR1 a.vx ((hV₀ a).1 ha)).2.1) (keepY _ (fun c hc => Xi_row Q hω k hk _ hc) fun c hc a ha => ?_)
      fun a ha => ?_
    · rw [hray c hc a ha, hrow]
      exact rotL_mem Y _ (hF.2.1 c hc a ha)
    · rw [hray _ (hνs a ha) _ (Finset.mem_singleton_self _), hrow, hνr a ha]
      -- both sides agree after a turn by `2π / L`
      apply rotL_inj (2 * Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))
      rw [← rotL_add]
      have e1 : 2 * Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) + 2 * Real.pi * ((Q.chi.order + 1 : ℕ) : ℝ) / ((Q.chi.order : ℝ) + 2) = 2 * Real.pi := by
        push_cast; rw [hordR]; field_simp; ring
      have e2 : ∀ z, rotL Q.B (2 * Real.pi) z = z := fun z => by simp [rotL_apply]
      rw [e1, e2]
      have hΛr : ∀ θ z, Λ (rotL B θ z) = rotL Q.B θ (Λ z) := by
        intro θ z
        change (φ (Real.cos θ • z.1 - Real.sin θ • z.2), φ (Real.sin θ • z.1 + Real.cos θ • z.2)) =
          (Real.cos θ • φ z.1 - Real.sin θ • φ z.2, Real.sin θ • φ z.1 + Real.cos θ • φ z.2)
        rw [map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
      rw [← hΛr]
      congr 1
      obtain ⟨-, r1, -, r2, r3, -⟩ := hR1 a.vx ((hV₀ a).1 ha)
      have r4 := (hR1 _ r1).2.2.2.1
      have e3 : 2 * Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) = Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) + Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) := by ring
      obtain ⟨b, v⟩ := a
      cases b
      · change ray χ m false v = rotL B _ (ray χ m false (fuR χ m v))
        rw [e3, rotL_add, r4]; exact r3.symm
      · change ray χ m true v = rotL B _ (ray χ m true (fuR χ m v))
        rw [e3, rotL_add, r3]; exact r2.symm
  · have hS : ∀ c ∈ Xi Q.cs Q.chi ω k, c.image (xiT Q.chi 1) ∈ Xi Q.cs Q.chi ω k := by
      intro c hc
      have h4 : F74.XiSymAt Q.cs Q.chi ω k 1 := F78.xiSym_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk 1
      unfold F74.XiSymAt at h4
      have h5 : c.image (xiT Q.chi 1) ∈ (Xi Q.cs Q.chi ω k).image (fun c => c.image (xiT Q.chi 1)) := Finset.mem_image_of_mem (fun c => c.image (xiT Q.chi 1)) hc
      rw [h4] at h5
      exact h5
    have hsig : ∀ z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ), sigmaW Q.cs 1 z = (z.1, -z.2) := by
      intro z
      change (_, -_) = _
      exact Prod.ext (F16.Glue.geometricRepresentation_one_apply Q.cs _) (congrArg Neg.neg (F16.Glue.geometricRepresentation_one_apply Q.cs _))
    have hray : ∀ c ∈ Ψ, ∀ a ∈ c, xiRay Q.chi k (xiT Q.chi 1 a) = ((xiRay Q.chi k a).1, -(xiRay Q.chi k a).2) := fun c hc a ha => by
      rw [F74.xiRay_xiT Q.cs Q.chi ω k hk 1 c (mem_xiOn.1 hc).1 a ha, hsig]
    have hit : ∀ (j : ℕ) {v : FussVtx B}, v ∈ K → (fuR χ m)^[j] v ∈ K := by
      intro j v hv
      induction j with
      | zero => exact hv
      | succ j ih => rw [Function.iterate_succ_apply']; exact (hR1 _ ih).2.1
    refine sym _ (xiT Q.chi 1) (fun a ha => (hV₀ _).2 ?_) (keepY _ hS fun c hc a ha => ?_) fun a ha => ?_
    · obtain ⟨b, v⟩ := a
      have hv : v ∈ K := (hV₀ _).1 ha
      cases b
      · exact hit _ (hR1 v hv).2.2.1
      · exact hit _ (hR1 v hv).2.2.1
    · rw [hray c hc a ha]
      have h4 := hF.2.1 c hc a ha
      rw [Submodule.mem_prod] at h4 ⊢
      exact ⟨h4.1, Y.neg_mem h4.2⟩
    · rw [hray _ (hνs a ha) _ (Finset.mem_singleton_self _), hνr a ha]
      obtain ⟨b, v⟩ := a
      obtain ⟨-, -, -, -, -, r1, r2⟩ := hR1 v ((hV₀ _).1 ha)
      have e : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), ((Λ z).1, -(Λ z).2) = Λ (cj z) := by
        intro z
        change (φ z.1, -φ z.2) = (φ z.1, φ (-z.2))
        rw [map_neg]
      rw [e]
      cases b
      · exact congrArg Λ r1
      · exact congrArg Λ r2
  · have hray : ∀ c ∈ Ψ, ∀ a ∈ c, xiRay Q.chi k (tz Q a) = rotL Q.B (Real.pi / ((Q.chi.order : ℝ) + 2)) (xiRay Q.chi k a) := fun c hc a ha =>
      ray_half Q k hk (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k (mem_xiOn.1 hc).1 ha)
    refine sym _ (tz Q) (fun a ha => (hV₀ _).2 (zt_ray cs hM χ hm a ((hV₀ a).1 ha)).1) (keepY _ (fun c hc => Xi_half Q hω k hk hc) fun c hc a ha => ?_) fun a ha => ?_
    · rw [hray c hc a ha]
      exact rotL_mem Y _ (hF.2.1 c hc a ha)
    · rw [hray _ (hνs a ha) _ (Finset.mem_singleton_self _), hνr a ha, (zt_ray cs hM χ hm a ((hV₀ a).1 ha)).2, hordR]
      change (Real.cos _ • φ _ - Real.sin _ • φ _, Real.sin _ • φ _ + Real.cos _ • φ _) = (φ (Real.cos _ • _ - Real.sin _ • _), φ (Real.sin _ • _ + Real.cos _ • _))
      rw [map_sub, map_add, map_smul, map_smul, map_smul, map_smul]

end FUSSFIX

/-! # Type A: the Coxeter group is finite, and it has a two-colouring with each colour of the first node -/

namespace FUSSFIX

open F1 F16 Finset

/-- the coordinates `α_i ↦ e_i - e_(i+1)` -/
noncomputable def psi (n : ℕ) : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  Finsupp.linearCombination ℝ fun i : Fin n => Pi.single i.castSucc (1 : ℝ) - Pi.single i.succ (1 : ℝ)

theorem psi_single {n : ℕ} (k : Fin n) (c : ℝ) : psi n (Finsupp.single k c) = c • (Pi.single k.castSucc (1 : ℝ) - Pi.single k.succ (1 : ℝ)) := by
  unfold psi; rw [Finsupp.linearCombination_single]

theorem psi_form {n : ℕ} (i : Fin n) (v : Fin n →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n) (simpleRoot i) v = psi n v i.castSucc - psi n v i.succ := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Pi.add_apply, Pi.add_apply, mul_add, ha, hb]; ring
  | single k c =>
    have h : (Finsupp.single k c : Fin n →₀ ℝ) = c • simpleRoot k := by simp [simpleRoot]
    rw [psi_single, h, map_smul, formA]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    have e : ∀ (p q : ℕ), (if p = q then (1 : ℝ) else 0) = if p = q then 1 else 0 := fun _ _ => rfl
    by_cases h1 : (i : ℕ) = k
    · rw [if_pos h1, if_pos h1, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ring
    · by_cases h2 : (i : ℕ) + 1 = k
      · rw [if_neg h1, if_pos (Or.inl h2), if_neg h1, if_neg (by omega), if_pos h2, if_neg (by omega)]; ring
      · by_cases h3 : (k : ℕ) + 1 = i
        · rw [if_neg h1, if_pos (Or.inr h3), if_neg h1, if_pos h3.symm, if_neg h2, if_neg (by omega)]; ring
        · rw [if_neg h1, if_neg (by tauto), if_neg h1, if_neg (by omega), if_neg h2, if_neg (by omega)]; ring

theorem psi_sum {n : ℕ} (i : Fin n) (v : Fin n →₀ ℝ) : ∑ j ∈ univ.filter (fun j : Fin (n + 1) => (j : ℕ) ≤ i), psi n v j = v i := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Pi.add_apply, sum_add_distrib, ha, hb, Finsupp.add_apply]
  | single k c =>
    rw [psi_single]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_filter, mem_univ, true_and, Fin.val_castSucc, Fin.val_succ,
      Finsupp.single_apply]
    by_cases h1 : k = i
    · subst h1; rw [if_pos le_rfl, if_neg (by omega), if_pos rfl]; ring
    · have h1' : (k : ℕ) ≠ i := fun h => h1 (Fin.ext h)
      rw [if_neg h1]
      by_cases h2 : (k : ℕ) ≤ i
      · rw [if_pos h2, if_pos (by omega)]; ring
      · rw [if_neg h2, if_neg (by omega)]; ring

theorem psi_inj (n : ℕ) : Function.Injective (psi n) := by
  intro v w h
  ext i
  rw [← psi_sum, ← psi_sum, h]

theorem psi_act {n : ℕ} {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (w : W) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ v, psi n (F16.CoxeterSystem.geometricRepresentation cs w v) = psi n v ∘ σ := by
  induction w using cs.simple_induction with
  | simple i =>
    refine ⟨Equiv.swap i.castSucc i.succ, fun v => ?_⟩
    have hs : psi n (simpleRoot i) = Pi.single i.castSucc (1 : ℝ) - Pi.single i.succ (1 : ℝ) := by
      have := psi_single i 1; rwa [one_smul] at this
    rw [F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, psi_form, hs]
    have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Pi.single_apply]
    by_cases h1 : j = i.castSucc
    · subst h1; rw [Equiv.swap_apply_left, if_pos rfl, if_neg hne]; ring
    · by_cases h2 : j = i.succ
      · subst h2; rw [Equiv.swap_apply_right, if_neg hne.symm, if_pos rfl]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h1, if_neg h2]; ring
  | one => exact ⟨1, fun v => by rw [F16.Glue.geometricRepresentation_one_apply]; rfl⟩
  | mul w w' h h' =>
    obtain ⟨σ, hσ⟩ := h
    obtain ⟨σ', hσ'⟩ := h'
    exact ⟨σ' * σ, fun v => by rw [F16.Glue.geometricRepresentation_mul_apply, hσ, hσ']; rfl⟩

/-- the Coxeter group of type `A_n` is finite -/
theorem finite_A {n : ℕ} {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) : Finite W := by
  choose σ hσ using psi_act cs
  refine Finite.of_injective σ fun w w' h => F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => psi_inj n ?_)
  rw [hσ, hσ, h]

/-- a two-colouring with a prescribed colour of the first node -/
theorem colouring_A {n : ℕ} (hn : 0 < n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (c : ℤ) :
    ∃ χ : Bicolouring cs, (c0 cs χ hn - c) % 2 = 0 := by
  have h : ∀ i j : Fin n, decide ((c + ((i : ℕ) : ℤ)) % 2 = 1) = decide ((c + ((j : ℕ) : ℤ)) % 2 = 1) → Commute (cs.simple i) (cs.simple j) := by
    intro i j hij
    rw [decide_eq_decide] at hij
    by_cases h1 : i = j
    · subst h1; exact Commute.refl _
    · have h2 : (CoxeterMatrix.A n) i j = 2 := by
        simp only [CoxeterMatrix.A, Matrix.of_apply]
        rw [if_neg h1, if_neg (by omega)]
      have h3 := cs.simple_mul_simple_pow i j
      rw [h2, pow_two] at h3
      have h4 : cs.simple i * cs.simple j = (cs.simple i * cs.simple j)⁻¹ := eq_inv_of_mul_eq_one_left h3
      rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h4
      exact h4
  refine ⟨⟨fun i => decide ((c + ((i : ℕ) : ℤ)) % 2 = 1), h⟩, ?_⟩
  unfold c0
  simp only [Nat.cast_zero, add_zero, decide_eq_true_eq]
  split_ifs with h5 <;> omega

end FUSSFIX

namespace FUSSFIX

open F1 F16 F74 F18 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED Finset

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Angles
variable {n : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (hn : 0 < n)

/-- `k` half turns and `k` complements cancel -/
theorem rot_cpl (θ : ℝ) (k : ℤ) (S : Finset (ZMod (n + 1))) : rotL (Fin n) (θ + k * Real.pi) (wS cs χ hn (cpl k S), 0) = rotL (Fin n) θ (wS cs χ hn S, 0) := by
  rw [rotL_apply, rotL_apply]
  simp only [smul_zero, sub_zero, add_zero]
  rw [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  by_cases hk : Even k
  · rw [cpl_even hk, hk.neg_one_zpow, one_mul, one_mul]
  · rw [cpl_odd hk, (Int.not_even_iff_odd.1 hk).neg_one_zpow, ← neg_wS]
    simp

theorem ray_ptY (Y : Submodule ℝ (Fin n →₀ ℝ)) (θ : ℝ) {p : Fin n →₀ ℝ} (h : rotL (Fin n) θ (p, 0) ∈ Y.prod Y) : p ∈ Y := by
  refine pt_mem Y θ ?_
  rw [rotL_apply] at h
  simpa using h

end Angles

set_option maxHeartbeats 3000000 in
/-- the instance of the restriction principle: `(A_n, m)` in `A_(m(n+1)-1)` -/
theorem fan_A_aux {n n' m : ℕ} (hN : n' + 1 = m * (n + 1)) (hm : 1 ≤ m) {W W' : Type} [Group W] [Finite W] [Group W'] [Finite W'] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
    (χ : Bicolouring cs) (hn : 0 < n) (cs' : CoxeterSystem (CoxeterMatrix.A n') W') (χ' : Bicolouring cs') (hn' : 0 < n')
    (hc : ((m : ℤ) * (c0 cs χ hn - 1) - (c0 cs' χ' hn' - 1)) % 2 = 0) : ∃ Φ, IsFussFan cs χ m Φ ∧ ConjInv χ m Φ ∧ ∀ c ∈ Φ, c.image (FUSSA1.zt χ m) ∈ Φ := by
  classical
  have hNz : (n' : ℤ) + 1 = m * (n + 1) := by exact_mod_cast hN
  have hNr : (n' : ℝ) + 1 = m * ((n : ℝ) + 1) := by exact_mod_cast hN
  have irr' := irr_typeA hn'
  obtain ⟨U, hU1, hU2, hU3, -⟩ := letter_model cs χ hn hm
  obtain ⟨U', hU1', hU2', hU3', hU4'⟩ := letter_model cs' χ' hn' (le_refl 1)
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs'
  obtain ⟨k, hk⟩ := F78.decorationExists_glue (Fin n') W' (CoxeterMatrix.A n') cs' irr' χ'
  obtain ⟨-, hR, -⟩ := FUSSRAY.unitProof_FUSSRAY (Fin n) W (CoxeterMatrix.A n) cs (irr_typeA hn) χ m hm
  obtain ⟨-, hR', -⟩ := FUSSRAY.unitProof_FUSSRAY (Fin n') W' (CoxeterMatrix.A n') cs' irr' χ' 1 le_rfl
  obtain ⟨hO1, hO2⟩ := one_faces cs' χ' irr'
  let Q : CoxFactor := ⟨Fin n', CoxeterMatrix.A n', W', cs', χ', irr'⟩
  let D := DD cs' χ' hn' n m
  let φ := phi (m := m) cs χ hn cs' χ' hn'
  have hφ : Function.Injective φ := phi_inj hN cs χ hn cs' χ' hn'
  have hY : ∀ y, y ∈ fixSet cs' D ↔ ∃ v, φ v = y := fun y => (mem_fixSet Q D y).trans (fix_phi hN cs χ hn cs' χ' hn' y)
  have hrange : LinearMap.range φ = fixSet cs' D := by ext y; rw [hY]; rfl
  have hadm : ∀ {S t}, Adm cs χ hn S t → Adm cs' χ' hn' (Bk n' m S) (m * t) := by
    rintro S t ⟨h1, h2, h3⟩
    refine ⟨(Bk_ne hN h1 h2).1, (Bk_ne hN h1 h2).2, ?_⟩
    rw [card_Bk hN]
    obtain ⟨u, hu⟩ : ∃ u, t - c0 cs χ hn - ((S.card : ℤ) - 1) = 2 * u := ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h3)).symm⟩
    have : (m : ℤ) * t - c0 cs' χ' hn' - (((m * S.card : ℕ) : ℤ) - 1) = 2 * (m * u) + ((m : ℤ) * (c0 cs χ hn - 1) - (c0 cs' χ' hn' - 1)) := by
      rw [show t = 2 * u + c0 cs χ hn + ((S.card : ℤ) - 1) by linarith]; push_cast; ring
    rw [this]; omega
  -- the rays agree
  have hr : ∀ {S t}, Adm cs χ hn S t → ∀ b, ray χ' 1 b (U' (Bk n' m S) (m * t)) = φ.prodMap φ (ray χ m b (U S t)) := by
    intro S t h b
    rw [(hU1' _ _ (hadm h)).2 b, (hU1 _ _ h).2 b, ← phi_wS cs χ hn cs' χ' hn' S]
    have e : Real.pi * (((1 : ℕ) : ℝ) * (((m : ℤ) * t : ℤ) : ℝ) + if b then 1 else 0) / (((1 : ℕ) : ℝ) * ((n' : ℝ) + 1) + 2) =
        Real.pi * ((m : ℝ) * (t : ℝ) + if b then 1 else 0) / ((m : ℝ) * ((n : ℝ) + 1) + 2) := by rw [hNr]; push_cast; ring
    rw [e]
    generalize Real.pi * ((m : ℝ) * (t : ℝ) + if b then 1 else 0) / ((m : ℝ) * ((n : ℝ) + 1) + 2) = θ
    change _ = (φ (Real.cos θ • wS cs χ hn S - Real.sin θ • 0), φ (Real.sin θ • wS cs χ hn S + Real.cos θ • 0))
    rw [rotL_apply, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, map_zero]
  have hadmv : ∀ v : FussVtx (Fin n), ∃ (S : Finset (ZMod (n + 1))) (t : ℤ), v ∈ verts (cpfL cs χ m) → Adm cs χ hn S t ∧ v = U S t := by
    intro v
    by_cases hv : v ∈ verts (cpfL cs χ m)
    · obtain ⟨S, t, h1, h2⟩ := hU2 v hv; exact ⟨S, t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hv⟩
  choose Sf tf hf using hadmv
  let μ₀ : FussVtx (Fin n) → FussVtx (Fin n') := fun v => U' (Bk n' m (Sf v)) (m * tf v)
  have hμ₀ : ∀ v ∈ verts (cpfL cs χ m), μ₀ v ∈ verts (cpfL cs' χ' 1) := fun v hv => (hU1' _ _ (hadm (hf v hv).1)).1
  have hμr : ∀ v ∈ verts (cpfL cs χ m), ∀ b, ray χ' 1 b (μ₀ v) = φ.prodMap φ (ray χ m b v) := by
    intro v hv b
    have := hr (hf v hv).1 b
    rw [← (hf v hv).2] at this
    exact this
  have inj' : ∀ v ∈ verts (cpfL cs' χ' 1), ∀ w ∈ verts (cpfL cs' χ' 1), ray χ' 1 false v = ray χ' 1 false w → v = w := fun v hv w hw h =>
    ((hR' v hv false).2 w hw false 1 one_pos (by rw [one_smul]; exact h)).2
  have inj : ∀ v ∈ verts (cpfL cs χ m), ∀ w ∈ verts (cpfL cs χ m), ray χ m false v = ray χ m false w → v = w := fun v hv w hw h =>
    ((hR v hv false).2 w hw false 1 one_pos (by rw [one_smul]; exact h)).2
  have hΛ : Function.Injective (φ.prodMap φ) := fun x y h => Prod.ext (hφ (congrArg Prod.fst h)) (hφ (congrArg Prod.snd h))
  have hμU : ∀ {S t}, Adm cs χ hn S t → μ₀ (U S t) = U' (Bk n' m S) (m * t) := by
    intro S t h
    have hv := (hU1 _ _ h).1
    exact inj' _ (hμ₀ _ hv) _ (hU1' _ _ (hadm h)).1 ((hμr _ hv false).trans (hr h false).symm)
  have hμi : ∀ v ∈ verts (cpfL cs χ m), ∀ w ∈ verts (cpfL cs χ m), μ₀ v = μ₀ w → v = w := fun v hv w hw h =>
    inj v hv w hw (hΛ (by rw [← hμr v hv false, ← hμr w hw false, h]))
  -- faces
  have hface : ∀ s : Finset (FussVtx (Fin n)), s ⊆ verts (cpfL cs χ m) → (s.image μ₀ ∈ cpfL cs' χ' 1 ↔ s ∈ cpfL cs χ m) := by
    intro s hs
    constructor
    · intro h
      refine (hU3 s).2 ⟨fun v hv => hs hv, fun S t S' t' hA hA' h1 h1' hne => ?_⟩
      refine (Rule_Bk hN S S' t t').1 (((hU3' _).1 h).2 _ _ _ _ (hadm hA) (hadm hA') ?_ ?_ ?_)
      · rw [← hμU hA]; exact mem_image_of_mem _ h1
      · rw [← hμU hA']; exact mem_image_of_mem _ h1'
      · rw [← hμU hA, ← hμU hA']; exact fun e => hne (hμi _ (hs h1) _ (hs h1') e)
    · intro h
      refine (hU3' _).2 ⟨fun x hx => ?_, fun S t S' t' hA hA' h1 h1' hne => ?_⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx; exact hμ₀ v (hs hv)
      · obtain ⟨v, hv, ev⟩ := mem_image.1 h1
        obtain ⟨w, hw, ew⟩ := mem_image.1 h1'
        obtain ⟨av, bv⟩ := hf v (hs hv)
        obtain ⟨aw, bw⟩ := hf w (hs hw)
        have hvw : v ≠ w := by rintro rfl; exact hne (ev.symm.trans ew)
        have h2 := ((hU3 s).1 h).2 _ _ _ _ av aw (by rw [← bv]; exact hv) (by rw [← bw]; exact hw) (by rw [← bv, ← bw]; exact hvw)
        exact hU4' (hadm av) hA (hadm aw) hA' ev ew ((Rule_Bk hN _ _ _ _).2 h2)
  have hcol : ∀ v' ∈ verts (cpfL cs' χ' 1), v'.colour = 1 ∧ v'.root ∈ aPos cs' := fun v' hv' =>
    (hO1 {v'} ((F16.RkTable.tbl_mem_verts (cpfL cs' χ' 1) v').1 hv')).2 v' (mem_singleton_self _)
  have hxr : ∀ v ∈ verts (cpfL cs χ m), ∀ b, xiRay χ' k ⟨b, kap (μ₀ v)⟩ = φ.prodMap φ (ray χ m b v) := by
    intro v hv b
    obtain ⟨h1, h2⟩ := hcol _ (hμ₀ v hv)
    rw [← one_ray cs' χ' irr' k hk b h1 h2, hμr v hv b]
  have hinY : ∀ z, φ.prodMap φ z ∈ (fixSet cs' D).prod (fixSet cs' D) := fun z => Submodule.mem_prod.2 ⟨(hY _).2 ⟨z.1, rfl⟩, (hY _).2 ⟨z.2, rfl⟩⟩
  refine restrictZ (Fin n) W (CoxeterMatrix.A n) cs (irr_typeA hn) χ m hm Q ω hω k hk D φ hφ hrange (lift_w hN cs χ hn cs' χ' hn') ?_ (fun v => kap (μ₀ v)) hxr ?_ ?_
  · change m * χ.order = χ'.order
    rw [order_A cs χ hn, order_A cs' χ' hn', hN]
  · intro s hs
    have e : s.image (fun v => kap (μ₀ v)) = (s.image μ₀).image kap := by rw [image_image]; rfl
    have hpts : ∀ v ∈ s, (kap (μ₀ v)).pt ∈ fixSet cs' D := by
      intro v hv
      have h1 := hinY (ray χ m false v)
      rw [← hxr v (hs hv) false] at h1
      exact pt_mem _ _ h1
    rw [← hface s hs, e]
    unfold cpfOn
    rw [mem_filter]
    constructor
    · rintro ⟨h1, -⟩
      exact hO2 _ (fun v' hv' => by obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'; exact (hcol _ (hμ₀ v (hs hv))).1) h1
    · intro h1
      refine ⟨(hO1 _ h1).1, fun x hx => ?_⟩
      rw [← e] at hx
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      exact hpts v hv
  · -- each vertex over `Y` comes from a vertex of `CPF^(m)`
    rintro ⟨r, y⟩ hv'
    unfold cpfOn at hv'
    obtain ⟨h1, h2⟩ := mem_filter.1 hv'
    have hy : y ∈ fixSet cs' D := h2 _ (mem_singleton_self _)
    let v'' : FussVtx (Fin n') := ⟨r, 1, y⟩
    have h3 : v'' ∈ verts (cpfL cs' χ' 1) := by
      rw [F16.RkTable.tbl_mem_verts]
      refine hO2 _ (fun v hv => by rw [mem_singleton.1 hv]) ?_
      rw [image_singleton]; exact h1
    obtain ⟨S', t', hA, eU⟩ := hU2' v'' h3
    have h4 : wS cs' χ' hn' S' ∈ fixSet cs' D := by
      have h5 : ray χ' 1 false v'' ∈ (fixSet cs' D).prod (fixSet cs' D) := by
        unfold ray
        exact rotL_mem _ _ (Submodule.mem_prod.2 ⟨hy, Submodule.zero_mem _⟩)
      rw [eU, (hU1' _ _ hA).2 false] at h5
      exact ray_ptY _ _ h5
    have h6 := fix_Bk (n := n) (m := m) cs' χ' hn' hA.1 hA.2.1 ((mem_fixSet Q D _).1 h4)
    set S := S'.image (bet n n' m) with hS
    have hSn : S.Nonempty := hA.1.image _
    have hSu : S ≠ univ := by
      intro e
      apply hA.2.1
      rw [h6, e]
      ext x; simp [mem_Bk]
    have hcard : (S'.card : ℤ) = m * S.card := by
      have h7 := card_Bk (n' := n') hN S
      rw [← h6] at h7
      rw [h7]; push_cast; ring
    have h7 := hA.2.2
    rw [hcard] at h7
    obtain ⟨j, t₀, h8, h9⟩ := shift_arith hm t' (c0 cs χ hn) (c0 cs' χ' hn') S.card ((n : ℤ) + 1) h7 hc
    have hA0 : Adm cs χ hn (cpl j S) t₀ := by
      by_cases hj : Even j
      · rw [if_pos hj] at h9; rw [cpl_even hj]; exact ⟨hSn, hSu, h9⟩
      · rw [if_neg hj] at h9; rw [cpl_odd hj]
        refine ⟨?_, ?_, by rw [card_compl']; exact h9⟩
        · rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact hSu
        · rw [Ne, compl_eq_univ_iff]; exact hSn.ne_empty
    refine ⟨U (cpl j S) t₀, (hU1 _ _ hA0).1, ?_⟩
    have h10 : μ₀ (U (cpl j S) t₀) = v'' := by
      rw [hμU hA0]
      refine inj' _ (hU1' _ _ (hadm hA0)).1 _ h3 ?_
      rw [eU, (hU1' _ _ (hadm hA0)).2 false, (hU1' _ _ hA).2 false, Bk_cpl, ← h6]
      rw [← rot_cpl cs' χ' hn' _ j S']
      congr 1
      have h11 : (m : ℝ) * (t₀ : ℝ) = (t' : ℝ) + (j : ℝ) * ((m : ℝ) * ((n : ℝ) + 1) + 2) := by exact_mod_cast h8.symm
      have h12 : (0 : ℝ) < (m : ℝ) * ((n : ℝ) + 1) + 2 := by positivity
      push_cast
      rw [h11, hNr]
      field_simp
      ring_nf
    change kap (μ₀ _) = _
    rw [h10]
    rfl

/-- a complete simplicial fan in `V ⊗ ℂ` on the rays of the two copies of the vertices of `CPF^(m)(A_n)`, with the faces of `CPF^(m)(A_n)` in each copy, invariant under `W`,
under the rotation `R` and under conjugation. No hypothesis. -/
def FUSSFANAZ : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∀ a : Cop Bool (FussVtx (Fin n)), a.vx ∈ verts (cpfL cs χ m) →
      ray χ m (FUSSA1.zt χ m a).cp (FUSSA1.zt χ m a).vx = rotL (Fin n) (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m a.cp a.vx)) ∧
    ∃ Φ, IsFussFan cs χ m Φ ∧ ConjInv χ m Φ ∧ ∀ c ∈ Φ, c.image (FUSSA1.zt χ m) ∈ Φ

theorem fussFanAZ : FUSSFANAZ := by
  intro n hn W _ _ cs χ m hm
  obtain ⟨n', hN⟩ : ∃ n', n' + 1 = m * (n + 1) := ⟨m * (n + 1) - 1, Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))⟩
  have hn' : 0 < n' := by nlinarith
  let cs' : CoxeterSystem (CoxeterMatrix.A n') (CoxeterMatrix.A n').Group := (CoxeterMatrix.A n').toCoxeterSystem
  have : Finite (CoxeterMatrix.A n').Group := finite_A cs'
  obtain ⟨χ', hχ'⟩ := colouring_A hn' cs' ((m : ℤ) * (c0 cs χ hn - 1) + 1)
  exact ⟨fun a ha => (zt_ray cs (irr_typeA hn) χ hm a ha).2, fan_A_aux hN hm cs χ hn cs' χ' hn' (by omega)⟩

end FUSSFIX

/-! # The orbit complexes of the Fuss complexes of type A -/

namespace FUSSFIX

open F1 F16 F74 F18 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/--
(1) For every `D ⊆ W`, with `Y` its fixed space, and every set `H` of pairs `(j, w)`, the orbit complex of the maps `R^j w` on the part of `CPF^(m)(A_n)` over `Y` is pure and
Cohen-Macaulay over `ℤ`, of dimension `s - 1`, `2s` the real dimension of the space of the `z ∈ Y ⊗ ℂ` with `w z = exp(2πi j/L) z` for all `(j, w) ∈ H`.
(2) For every `D` and `w` the orbit complexes of `S₁ w` and `S₂ w` over `Y` are dual: `H̃_i(K₁) ≅ H̃^(d-2-i)(K₂)`. -/
def FUSSORBA : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∀ (D : Set W) (H : Set (ℕ × W)),
      IsPure (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) ∧ IsCM (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) ∧
        2 * (dim (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) + 1) = (Module.finrank ℝ (eigS χ m (fixSet cs D) H) : ℤ)) ∧
    (∀ (D : Set W) (w : W),
      let Y := fixSet cs D
      let g := F16.CoxeterSystem.geometricRepresentation cs w
      let d := Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g - 1)) + Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g + 1))
      ∀ i : ℤ, Nonempty (homology (orbitS (cpfmOn cs χ m Y) {fun v => S12 χ m false (fuAct cs w v)}) i ≃ₗ[ℤ]
        cohomology (orbitS (cpfmOn cs χ m Y) {fun v => S12 χ m true (fuAct cs w v)}) ((d : ℤ) - 2 - i)))

theorem fussOrbA : FUSSORBA := by
  intro n hn W _ _ cs χ m hm
  obtain ⟨-, Φ, h1, h2, -⟩ := fussFanAZ n hn W cs χ m hm
  exact ⟨fun D H => FUSSRED.unitProof_FUSSRED.1 (Fin n) W (CoxeterMatrix.A n) cs (irr_typeA hn) χ m hm Φ h1 D H,
    fun D w => (FUSSRED.unitProof_FUSSRED.2.1 (Fin n) W (CoxeterMatrix.A n) cs (irr_typeA hn) χ m hm Φ h1 h2 D w).1⟩

end FUSSFIX

/-! # Folding `A_(2r+1)` onto `B_(r+1)`: the space of `B_(r+1)` inside the space of `A_(2r+1)` -/

namespace FUSSFIX

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FOLDB

section Fold

variable {r : ℕ}

local notation "VA" => (Fin (2*r+1) →₀ ℝ)
local notation "VB" => (Fin (r+1) →₀ ℝ)
local notation "fA" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*r+1))
local notation "fB" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (r+1))

theorem tw_tw (i : Fin (2*r+1)) : tw r (tw r i) = i := by ext; simp only [tw]; omega
theorem fn_tw (i : Fin (2*r+1)) : fn r (tw r i) = fn r i := by ext; simp only [tw, fn]; omega
theorem sc_tw (i : Fin (2*r+1)) : sc r (tw r i) = sc r i := by
  unfold sc
  have q : (tw r i).val = 2 * r - i.val := rfl
  have hi := i.isLt
  by_cases h : i.val = r
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
theorem fn_two {i j : Fin (2*r+1)} (h : fn r i = fn r j) : i = j ∨ i = tw r j := by
  have h1 := congrArg Fin.val h
  simp only [fn] at h1
  by_cases h2 : i.val = j.val
  · exact Or.inl (Fin.ext h2)
  · right; ext; simp only [tw]; omega

/-- the embedding of the space of `B_(r+1)` (adjoint of the folding map) -/
noncomputable def io (r : ℕ) : (Fin (r+1) →₀ ℝ) →ₗ[ℝ] (Fin (2*r+1) →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun k => ∑ i ∈ Finset.univ.filter (fun i => fn r i = k), sc r i • simpleRoot i

theorem io_simple (k : Fin (r+1)) : io r (simpleRoot k) = ∑ i ∈ Finset.univ.filter (fun i => fn r i = k), sc r i • simpleRoot i := by
  simp [io, simpleRoot]

theorem io_apply (u : VB) (i : Fin (2*r+1)) : io r u i = sc r i * u (fn r i) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]; ring
  | single k a =>
    have e : (Finsupp.single k a : VB) = a • simpleRoot k := by simp [simpleRoot]
    rw [e, map_smul, io_simple, Finsupp.smul_apply, Finset.sum_apply', Finset.sum_filter, Finset.sum_eq_single i]
    · simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, if_true]
      by_cases h : fn r i = k
      · rw [if_pos h, if_pos h.symm]; ring
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    · intro j _ hj
      simp [simpleRoot, Finsupp.single_apply, hj]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem io_inj : Function.Injective (io r) := by
  intro u v h
  ext k
  have h1 := DFunLike.congr_fun h (lo r k)
  rw [io_apply, io_apply, fn_lo] at h1
  exact mul_left_cancel₀ (sc_pos _).ne' h1

/-- the diagram symmetry on the space -/
noncomputable def ta (r : ℕ) : (Fin (2*r+1) →₀ ℝ) →ₗ[ℝ] (Fin (2*r+1) →₀ ℝ) := Finsupp.linearCombination ℝ fun i => simpleRoot (tw r i)

theorem ta_simple (i : Fin (2*r+1)) : ta r (simpleRoot i) = simpleRoot (tw r i) := by simp [ta, simpleRoot]

theorem ta_apply (v : VA) (i : Fin (2*r+1)) : ta r v i = v (tw r i) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]
  | single k a =>
    have e : (Finsupp.single k a : VA) = a • simpleRoot k := by simp [simpleRoot]
    rw [e, map_smul, ta_simple, Finsupp.smul_apply, Finsupp.smul_apply]
    simp only [simpleRoot, Finsupp.single_apply]
    refine congrArg _ (if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl)
    · rw [← h, tw_tw]
    · rw [h, tw_tw]

theorem ta_ta (v : VA) : ta r (ta r v) = v := by ext i; rw [ta_apply, ta_apply, tw_tw]

theorem ta_io (u : VB) : ta r (io r u) = io r u := by ext i; rw [ta_apply, io_apply, io_apply, fn_tw, sc_tw]

theorem io_range {v : VA} (h : ta r v = v) : ∃ u, io r u = v := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun k => v (lo r k) / sc r (lo r k), ?_⟩
  ext i
  rw [io_apply]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  rcases fn_eq (m := r) (i := i) rfl with e | e
  · rw [← e]; field_simp [(sc_pos i).ne']
  · have e1 : tw r i = lo r (fn r i) := by
      have := congrArg Fin.val e
      ext; simp only [hi, tw, lo, fn] at this ⊢; omega
    rw [← e1, sc_tw, ← ta_apply, h]; field_simp [(sc_pos i).ne']

theorem fA_ta (v v' : VA) : fA (ta r v) (ta r v') = fA v v' := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]
  | single i a =>
    have e : (Finsupp.single i a : VA) = a • simpleRoot i := by simp [simpleRoot]
    rw [e, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1
    induction v' using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | single j b =>
      have e : (Finsupp.single j b : VA) = b • simpleRoot j := by simp [simpleRoot]
      rw [e, map_smul, map_smul, map_smul, ta_simple, ta_simple, FOLDB.formA, FOLDB.formA]
      have hi := i.isLt
      have hj := j.isLt
      congr 1
      have q : (tw r i).val = 2 * r - i.val := rfl
      have q' : (tw r j).val = 2 * r - j.val := rfl
      by_cases h1 : i.val = j.val
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
        by_cases h2 : i.val + 1 = j.val ∨ j.val + 1 = i.val
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]

/-- the embedding is adjoint to the folding map -/
theorem fA_io (i : Fin (2*r+1)) (u : VB) : fA (simpleRoot i) (io r u) = sc r i * fB (simpleRoot (fn r i)) u := by
  have key : ∀ v : VA, fA (io r u) v = fB u (pr r v) := by
    intro v
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]
    | single k a =>
      have e : (Finsupp.single k a : VB) = a • simpleRoot k := by simp [simpleRoot]
      rw [e, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, form_pr, io_simple, map_sum, LinearMap.sum_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [F16.Glue.geometricForm_comm, key, pr_simple, map_smul, smul_eq_mul, F16.Glue.geometricForm_comm]

theorem io_sum (f : Fin (r+1) → ℝ) : io r (∑ k, f k • simpleRoot k) = ∑ i, (f (fn r i) * sc r i) • simpleRoot i := by
  rw [map_sum]
  simp only [map_smul, io_simple, Finset.smul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_ite, smul_zero, smul_smul]
  rw [Finset.sum_ite_eq]; simp

section Systems

variable {W V : Type} [Group W] [Group V] (cB : CoxeterSystem (CoxeterMatrix.B (r+1)) W) (cA : CoxeterSystem (CoxeterMatrix.A (2*r+1)) V)

local notation "ρA" => F16.CoxeterSystem.geometricRepresentation cA
local notation "ρB" => F16.CoxeterSystem.geometricRepresentation cB

/-- `w'` in `A_(2r+1)` lies over `w` in `B_(r+1)` -/
def Ov (w : W) (w' : V) : Prop := (∀ u, io r (ρB w u) = ρA w' (io r u)) ∧ ∀ v, ta r (ρA w' v) = ρA w' (ta r v)

variable {cB cA}

theorem Ov.mul {w₁ w₂ : W} {v₁ v₂ : V} (h₁ : Ov cB cA w₁ v₁) (h₂ : Ov cB cA w₂ v₂) : Ov cB cA (w₁ * w₂) (v₁ * v₂) :=
  ⟨fun u => by rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h₁.1, h₂.1],
    fun v => by rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h₁.2, h₂.2]⟩

theorem Ov.one : Ov cB cA 1 1 :=
  ⟨fun u => by rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply],
    fun v => by rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]⟩

theorem Ov.inv {w : W} {v : V} (h : Ov cB cA w v) : Ov cB cA w⁻¹ v⁻¹ := by
  have a1 : ∀ x, ρA v (ρA v⁻¹ x) = x := fun x => by rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  have a2 : ∀ x, ρA v⁻¹ (ρA v x) = x := fun x => by rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
  have b1 : ∀ x, ρB w (ρB w⁻¹ x) = x := fun x => by rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  refine ⟨fun u => ?_, fun x => ?_⟩
  · rw [← a2 (io r (ρB w⁻¹ u)), ← h.1, b1]
  · rw [← a2 (ta r (ρA v⁻¹ x)), ← h.2, a1]

/-- the colour products -/
theorem Ov.prod (χ : Bicolouring cB) (b : Bool) : Ov cB cA (χ.prod b) ((up cA χ).prod b) := by
  refine ⟨fun u => ?_, fun v => ?_⟩
  · rw [F44.Bridge.prod_apply, F44.Bridge.prod_apply, map_sub]
    congr 1
    have h := io_sum (r := r) fun k => if χ.colour k = b then 2 * fB (simpleRoot k) u else 0
    simp only [ite_smul, zero_smul, ← Finset.sum_filter] at h
    rw [h, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = if χ.colour (fn r i) = b then _ else _
    by_cases hc : χ.colour (fn r i) = b
    · rw [if_pos hc, if_pos hc, fA_io]; congr 1; ring
    · rw [if_neg hc, if_neg hc]; simp
  · rw [F44.Bridge.prod_apply, F44.Bridge.prod_apply, map_sub]
    congr 1
    rw [map_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_bij' (fun i _ => tw r i) (fun i _ => tw r i) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun i _ => tw_tw i) (fun i _ => tw_tw i) fun i _ => ?_
    change (if χ.colour (fn r i) = b then _ else _) = if χ.colour (fn r (tw r i)) = b then _ else _
    rw [fn_tw]
    split_ifs
    · rw [map_smul, ta_simple, ← ta_simple i, fA_ta]
    · rfl

/-- the element of `A_(2r+1)` over the generator `s_k` -/
def ge (cA : CoxeterSystem (CoxeterMatrix.A (2*r+1)) V) (k : Fin (r+1)) : V := if k.val = r then cA.simple (lo r k) else cA.simple (lo r k) * cA.simple (hi r k)

theorem orth {i j : Fin (2*r+1)} (h : fn r i = fn r j) (hne : i ≠ j) : fA (simpleRoot i) (simpleRoot j) = 0 := by
  have h1 := congrArg Fin.val h
  have h2 : i.val ≠ j.val := fun e => hne (Fin.ext e)
  simp only [fn] at h1
  rw [FOLDB.formA, if_neg h2, if_neg (by omega)]

theorem ge_apply (k : Fin (r+1)) (v : VA) : ρA (ge cA k) v = v - ∑ i ∈ Finset.univ.filter (fun i => fn r i = k), (2 * fA (simpleRoot i) v) • simpleRoot i := by
  rw [sum_smul_fib]
  unfold ge
  split_ifs with h
  · rw [F16.Glue.geometricRepresentation_simple_apply]
  · have hne : lo r k ≠ hi r k := by
      intro e; have := congrArg Fin.val e; simp only [lo, hi] at this; omega
    have h0 : fA (simpleRoot (lo r k)) (simpleRoot (hi r k)) = 0 := orth (by rw [fn_lo, fn_hi]) hne
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, h0]
    simp only [smul_zero, sub_zero, smul_eq_mul, mul_zero]
    abel
where
  sum_smul_fib (g : Fin (2*r+1) → VA) (k : Fin (r+1)) :
      ∑ i ∈ Finset.univ.filter (fun i => fn r i = k), g i = if k.val = r then g (lo r k) else g (lo r k) + g (hi r k) := by
    split_ifs with h
    · have : Finset.univ.filter (fun i => fn r i = k) = {lo r k} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun g => ?_, ?_⟩
        · rcases fn_eq g with e | e
          · exact e
          · rw [e]; ext; simp only [lo, hi]; omega
        · rintro rfl; exact fn_lo k
      rw [this, Finset.sum_singleton]
    · have hne : lo r k ≠ hi r k := by
        intro e; have := congrArg Fin.val e; simp only [lo, hi] at this; omega
      have : Finset.univ.filter (fun i => fn r i = k) = {lo r k, hi r k} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fn_eq, ?_⟩
        rintro (rfl | rfl)
        · exact fn_lo k
        · exact fn_hi k
      rw [this, Finset.sum_pair hne]

theorem Ov.simple (k : Fin (r+1)) : Ov cB cA (cB.simple k) (ge cA k) := by
  refine ⟨fun u => ?_, fun v => ?_⟩
  · rw [F16.Glue.geometricRepresentation_simple_apply, ge_apply, map_sub, map_smul, io_simple, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [fA_io, (Finset.mem_filter.1 hi).2, smul_smul]; congr 1; ring
  · rw [ge_apply, ge_apply, map_sub, map_sum]
    congr 1
    refine Finset.sum_bij' (fun i _ => tw r i) (fun i _ => tw r i) (fun i hi => ?_) (fun i hi => ?_) (fun i _ => tw_tw i) (fun i _ => tw_tw i) fun i _ => ?_
    · simpa [fn_tw] using hi
    · simpa [fn_tw] using hi
    · rw [map_smul, ta_simple, ← ta_simple i, fA_ta]

/-- **each `w` lifts** -/
theorem lift_ov (cA : CoxeterSystem (CoxeterMatrix.A (2*r+1)) V) (w : W) : ∃ w' : V, Ov cB cA w w' := by
  induction w using cB.simple_induction with
  | simple i => exact ⟨_, Ov.simple i⟩
  | one => exact ⟨1, Ov.one⟩
  | mul w w' h h' => obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'; exact ⟨a * b, ha.mul hb⟩

/-- **an element of `A_(2r+1)` that commutes with the diagram symmetry comes from `B_(r+1)`** -/
theorem unlift (cB : CoxeterSystem (CoxeterMatrix.B (r+1)) W) : ∀ (N : ℕ) (g : V), cA.length g ≤ N → (∀ v, ta r (ρA g v) = ρA g (ta r v)) → ∃ w : W, Ov cB cA w g := by
  intro N
  induction N with
  | zero =>
    intro g hg _
    rw [cA.length_eq_zero_iff.1 (Nat.le_zero.1 hg)]; exact ⟨1, Ov.one⟩
  | succ N ih =>
    intro g hg hc
    by_cases h1 : g = 1
    · rw [h1]; exact ⟨1, Ov.one⟩
    obtain ⟨i, hdi⟩ := cA.exists_rightDescent_of_ne_one h1
    have hneg : ∀ (g : V) (i : Fin (2*r+1)), ¬ 0 ≤ ρA g (simpleRoot i) → cA.length (g * cA.simple i) < cA.length g := by
      intro g i h
      by_contra h2
      refine h (F16.Glue.nonneg_of_length_lt cA g i ?_)
      rcases cA.length_mul_simple g i with h3 | h3 <;> omega
    have hne : ∀ (g : V) (i : Fin (2*r+1)), ρA g (simpleRoot i) ≠ 0 := by
      intro g i h
      have h2 := F16.Glue.geometricForm_geometricRepresentation cA g (simpleRoot i) (simpleRoot i)
      rw [h, F16.Glue.geometricForm_simpleRoot_self, map_zero] at h2
      norm_num at h2
    have hpos : ∀ (g : V) (i : Fin (2*r+1)), cA.length (g * cA.simple i) < cA.length g → ¬ 0 ≤ ρA g (simpleRoot i) := by
      intro g i h h2
      have h3 := F16.Glue.nonneg_of_length_lt cA (g * cA.simple i) i (by rw [mul_assoc, cA.simple_mul_simple_self, mul_one]; exact h)
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg] at h3
      exact hne g i (le_antisymm (neg_nonneg.1 h3) h2)
    have hd := hpos g i hdi
    set k := fn r i with hk
    have hle : ∀ v : VA, 0 ≤ v → 0 ≤ ta r v := fun v hv j => by rw [ta_apply]; exact hv (tw r j)
    have hd' : ¬ 0 ≤ ρA g (simpleRoot (tw r i)) := by
      intro h
      rw [← ta_simple, ← hc] at h
      have := hle _ h
      rw [ta_ta] at this
      exact hd this
    have hall : ∀ j, fn r j = k → ¬ 0 ≤ ρA g (simpleRoot j) := by
      intro j hj
      rcases fn_two (hj.trans hk) with e | e
      · rw [e]; exact hd
      · rw [e]; exact hd'
    have hlen : cA.length (g * ge cA k) < cA.length g := by
      unfold ge
      split_ifs with h
      · exact hneg _ _ (hall _ (fn_lo k))
      · have hne' : lo r k ≠ hi r k := by
          intro e; have := congrArg Fin.val e; simp only [lo, hi] at this; omega
        have h0 : fA (simpleRoot (lo r k)) (simpleRoot (hi r k)) = 0 := orth (by rw [fn_lo, fn_hi]) hne'
        have h2 := hneg _ _ (hall _ (fn_lo k))
        rw [← mul_assoc]
        refine lt_trans (hneg _ _ ?_) h2
        rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, h0, mul_zero, zero_smul, sub_zero]
        exact hall _ (fn_hi k)
    have hge := Ov.simple (cB := cB) (cA := cA) k
    obtain ⟨w, hw⟩ := ih (g * ge cA k) (by omega) fun v => by
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, hc, hge.2]
    refine ⟨w * (cB.simple k)⁻¹, ?_⟩
    have := hw.mul hge.inv
    rwa [mul_assoc, mul_inv_cancel, mul_one] at this

end Systems

end Fold

end FUSSFIX

/-! # Places of `B_(r+1)` and places of `A_(2r+1)` -/

namespace FUSSFIX

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FOLDB

/-- **an equivariant correction**: a permutation that carries a family of sets to another family, where both families are closed under `S ↦ (θ S)ᶜ` in the same way, can be changed to
one that commutes with the involution `θ` -/
theorem equivariant {α I : Type*} [Fintype α] [DecidableEq α] (θ : α → α) (hθ : ∀ p, θ (θ p) = p) (hne : ∀ p, θ p ≠ p) (A S : I → α → Prop) (st : I → I)
    (hA : ∀ i p, A (st i) p ↔ ¬ A i (θ p)) (hS : ∀ i p, S (st i) p ↔ ¬ S i (θ p)) (π : Equiv.Perm α) (hπ : ∀ i p, A i p ↔ S i (π p)) :
    ∃ π' : Equiv.Perm α, (∀ i p, A i p ↔ S i (π' p)) ∧ ∀ p, π' (θ p) = θ (π' p) := by
  classical
  let good : Equiv.Perm α → Finset α := fun π => Finset.univ.filter fun p => π (θ p) = θ (π p)
  let P : Finset (Equiv.Perm α) := Finset.univ.filter fun π => ∀ i p, A i p ↔ S i (π p)
  obtain ⟨π', hP, hmax⟩ := P.exists_max_image (fun π => (good π).card) ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, hπ⟩⟩
  have hP' := (Finset.mem_filter.1 hP).2
  refine ⟨π', hP', ?_⟩
  by_contra hcon
  obtain ⟨p, hp⟩ := not_forall.1 hcon
  have hgood : ∀ q, q ∈ good π' ↔ π' (θ q) = θ (π' q) := fun q => by simp [good]
  let u := π' (θ p)
  let v := θ (π' p)
  have huv : ∀ i, S i u ↔ S i v := by
    intro i
    have h1 : S i u ↔ A i (θ p) := (hP' i (θ p)).symm
    have h2 := hA i p
    have h3 := hS i (π' p)
    have h4 := hP' (st i) p
    change _ ↔ S i (θ (π' p))
    tauto
  let π'' : Equiv.Perm α := π'.trans (Equiv.swap u v)
  have e'' : ∀ q, π'' q = Equiv.swap u v (π' q) := fun _ => rfl
  have h1 : π'' ∈ P := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i q => ?_⟩
    rw [hP' i q, e'']
    by_cases h2 : π' q = u
    · rw [h2, Equiv.swap_apply_left]; exact huv i
    · by_cases h3 : π' q = v
      · rw [h3, Equiv.swap_apply_right]; exact (huv i).symm
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]
  have h2 := hmax _ h1
  refine absurd h2 (not_le.2 (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨p, ?_, ?_⟩)))
  · intro q hq
    have hq' := (hgood q).1 hq
    have g1 : π' q ≠ u := by
      intro h
      have : q = θ p := π'.injective h
      rw [this, hθ] at hq'
      exact hp (by rw [hq', hθ])
    have g2 : π' q ≠ v := by
      intro h
      have : π' (θ q) = π' p := by rw [hq', h, hθ]
      have h3 : θ q = p := π'.injective this
      rw [← h3, hθ] at hp
      exact hp (by rw [hq', hθ])
    have g3 : π' (θ q) ≠ u := by
      intro h
      have : q = p := by have := π'.injective h; rw [← hθ q, this, hθ]
      exact hp (this ▸ hq')
    have g4 : π' (θ q) ≠ v := by
      intro h
      rw [hq'] at h
      have : π' q = π' p := by rw [← hθ (π' q), h, hθ]
      exact hp (π'.injective this ▸ hq')
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e'', e'', Equiv.swap_apply_of_ne_of_ne g3 g4, Equiv.swap_apply_of_ne_of_ne g1 g2, hq']
  · simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    have g1 : π' p ≠ u := by
      intro h
      have h3 : p = θ p := π'.injective h
      exact hne p h3.symm
    have g2 : π' p ≠ v := fun h => hne _ h.symm
    rw [e'', e'', Equiv.swap_apply_of_ne_of_ne g1 g2, show π' (θ p) = u from rfl, Equiv.swap_apply_left]
  · rw [hgood]; exact hp

/-- the fundamental weights in the form -/
theorem fund_form {n : ℕ} {M : CoxeterMatrix (Fin n)} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (i j : Fin n) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWM.fundW M j) = if i = j then 1 / 2 else 0 := by
  let Q : F18.CoxFactor := ⟨Fin n, M, W, cs, P1MKB.swapC χ, hM⟩
  have h := FUSSPL.fund_eq Q (χ := χ) rfl (m := 1) le_rfl j
  have h2 := FUSSRAY.bf_om Q i j
  rw [← h] at h2
  exact h2

theorem hAr {r : ℕ} : 0 < 2 * r + 1 := by omega

section Places

variable {r : ℕ} {W V : Type} [Group W] [Finite W] [Group V] [Finite V] {cB : CoxeterSystem (CoxeterMatrix.B (r+1)) W} (cA : CoxeterSystem (CoxeterMatrix.A (2*r+1)) V)
  (χ : Bicolouring cB)

local notation "VA" => (Fin (2*r+1) →₀ ℝ)
local notation "VB" => (Fin (r+1) →₀ ℝ)
local notation "fA" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2*r+1))
local notation "fB" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (r+1))
local notation "ρA" => F16.CoxeterSystem.geometricRepresentation cA
local notation "ρB" => F16.CoxeterSystem.geometricRepresentation cB
local notation "χ'" => FOLDB.up cA χ
local notation "hA" => hAr (r := r)

theorem Ov.zpow {w : W} {v : V} (h : Ov cB cA w v) (k : ℤ) : Ov cB cA (w ^ k) (v ^ k) := by
  have hn : ∀ k : ℕ, Ov cB cA (w ^ k) (v ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact Ov.one
    | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h
  cases k with
  | ofNat k => simpa using hn k
  | negSucc k => rw [zpow_negSucc, zpow_negSucc]; exact (hn _).inv

theorem Ov.fw (t : ℤ) : Ov cB cA (Fw χ t) (Fw χ' t) := by
  unfold Fw
  refine Ov.mul (((Ov.prod χ false).mul (Ov.prod χ true)).zpow cA _) ?_
  split_ifs
  · exact Ov.one
  · exact Ov.prod χ false

include cA χ in
theorem ta_fund (i : Fin (2*r+1)) : ta r (TWM.fundW (CoxeterMatrix.A (2*r+1)) i) = TWM.fundW (CoxeterMatrix.A (2*r+1)) (tw r i) := by
  apply LD1Aux.gram_ext cA
  have h : ∀ k, fA (simpleRoot (tw r k)) (ta r (TWM.fundW (CoxeterMatrix.A (2*r+1)) i)) = fA (simpleRoot (tw r k)) (TWM.fundW (CoxeterMatrix.A (2*r+1)) (tw r i)) := by
    intro k
    rw [fund_form cA (irr_typeA hA) χ', ← ta_simple, fA_ta, fund_form cA (irr_typeA hA) χ']
    exact if_congr ⟨fun h => by rw [h], fun h => by rw [← tw_tw k, h, tw_tw]⟩ rfl rfl
  intro k
  have := h (tw r k)
  rwa [tw_tw] at this

theorem ta_lv (x : ℤ × Fin (2*r+1)) : ta r (lv χ' x) = lv χ' (x.1, tw r x.2) := by
  unfold lv
  rw [(Ov.fw cA χ x.1).2, ta_fund cA χ]

include cA cB χ in
theorem io_fund (k : Fin (r+1)) : io r (TWM.fundW (CoxeterMatrix.B (r+1)) k) =
    sc r (lo r k) • ∑ i ∈ Finset.univ.filter (fun i => fn r i = k), TWM.fundW (CoxeterMatrix.A (2*r+1)) i := by
  apply LD1Aux.gram_ext cA
  intro j
  rw [fA_io, fund_form cB (FOLDB.irrB r) χ, map_smul, map_sum]
  simp only [fund_form cA (irr_typeA hA) χ', Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, smul_eq_mul]
  split_ifs with h
  · rcases fn_eq h with e | e
    · rw [e]
    · rw [e, ← sc_tw]; congr 2; ext; simp only [tw, FOLDB.hi, lo]; omega
  · simp

/-- **the weight of a place of `B` is the sum of the weights of the places over it, up to a positive factor** -/
theorem io_lv (t : ℤ) (k : Fin (r+1)) : io r (lv χ (t, k)) = sc r (lo r k) • ∑ i ∈ Finset.univ.filter (fun i => fn r i = k), lv χ' (t, i) := by
  unfold lv
  rw [(Ov.fw cA χ t).1, io_fund cA χ, map_smul, map_sum]

theorem dv_io (t : ℤ) (i : Fin (2*r+1)) (u : VB) : fA (dv χ' (t, i)) (io r u) = sc r i * fB (dv χ (t, fn r i)) u := by
  unfold dv
  have h := (Ov.fw cA χ t).inv.1 u
  have e : io r u = ρA (Fw χ' t) (ρA (Fw χ' t)⁻¹ (io r u)) := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  have e' : u = ρB (Fw χ t) (ρB (Fw χ t)⁻¹ u) := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  rw [e, ← h, F16.Glue.geometricForm_geometricRepresentation, fA_io]
  congr 1
  conv_rhs => rw [e']
  rw [F16.Glue.geometricForm_geometricRepresentation]

theorem same_time (t : ℤ) {i j : Fin (2*r+1)} (h : i ≠ j) : fA (dv χ' (t, i)) (lv χ' (t, j)) = 0 := by
  unfold dv lv
  rw [F16.Glue.geometricForm_geometricRepresentation, fund_form cA (irr_typeA hA) χ', if_neg h]

/-- two arcs with the same centre are nested -/
theorem nest {y : ℤ × Fin (2*r+1)} (hy : IsPl χ' y) (h : (y.2 : ℕ) ≤ (tw r y.2 : ℕ)) : Ar cA χ' hA y ⊆ Ar cA χ' hA (y.1, tw r y.2) := by
  have hy' : IsPl χ' (y.1, tw r y.2) := by unfold IsPl; change χ.colour (fn r (tw r y.2)) = _; rw [fn_tw]; exact hy
  have s1 := ab_sum cA χ' hA hy
  have s2 := ab_sum cA χ' hA hy'
  have l1 := ab_len cA χ' hA y
  have l2 := ab_len cA χ' hA (y.1, tw r y.2)
  unfold Ar arc
  refine Finset.image_subset_image (Finset.Ico_subset_Ico ?_ ?_)
  · dsimp only at s2 l2; omega
  · dsimp only at s2 l2; omega

theorem form_val {x y : ℤ × Fin (2*r+1)} (hx : IsPl χ' x) (hy : IsPl χ' y) : fA (dv χ' x) (lv χ' y) =
    (if (av cA χ' hA x : ZMod (2*r+1+1)) ∈ Ar cA χ' hA y then 1 / 2 else 0) - (if (bv cA χ' hA x : ZMod (2*r+1+1)) ∈ Ar cA χ' hA y then 1 / 2 else 0) := by
  classical
  have hne : (av cA χ' hA x : ZMod (2*r+1+1)) ≠ (bv cA χ' hA x : ZMod (2*r+1+1)) := by
    intro h
    obtain ⟨k, hk⟩ := (cast_eq (n := 2*r+1) _ _).1 h
    have h1 := ab_len cA χ' hA x
    have h2 := x.2.2
    have := mul_lt_cancel (n := 2*r+1) (show (0 : ℤ) * (((2*r+1 : ℕ) : ℤ) + 1) < k * (((2*r+1 : ℕ) : ℤ) + 1) by omega)
    have := mul_lt_cancel (n := 2*r+1) (show k * (((2*r+1 : ℕ) : ℤ) + 1) < 1 * (((2*r+1 : ℕ) : ℤ) + 1) by omega)
    omega
  rw [dv_lz cA χ' hA hx, lv_arc cA χ' hA hy]
  unfold wS
  rw [map_sum]
  simp only [form_diff cA χ' hA _ _ _ hne, Finset.sum_sub_distrib, Finset.sum_ite_eq']

/-- **compatibility of places folds** -/
theorem fold_zero {x y : ℤ × Fin (2*r+1)} (hx : IsPl χ' x) (hy : IsPl χ' y) :
    fB (dv χ (x.1, fn r x.2)) (lv χ (y.1, fn r y.2)) = 0 ↔ fA (dv χ' x) (lv χ' y) = 0 ∧ fA (dv χ' x) (lv χ' (y.1, tw r y.2)) = 0 := by
  have hy' : IsPl χ' (y.1, tw r y.2) := by unfold IsPl; change χ.colour (fn r (tw r y.2)) = _; rw [fn_tw]; exact hy
  have h1 := dv_io cA χ x.1 x.2 (lv χ (y.1, fn r y.2))
  have hs := (sc_pos (m := r) x.2).ne'
  have hs' := (sc_pos (m := r) (lo r (fn r y.2))).ne'
  have h2 : fB (dv χ (x.1, fn r x.2)) (lv χ (y.1, fn r y.2)) = 0 ↔ ∑ i ∈ Finset.univ.filter (fun i => fn r i = fn r y.2), fA (dv χ' x) (lv χ' (y.1, i)) = 0 := by
    rw [io_lv cA χ, map_smul, map_sum, smul_eq_mul] at h1
    constructor
    · intro h; rw [h, mul_zero] at h1; exact (mul_eq_zero.1 h1).resolve_left hs'
    · intro h; change _ * (∑ i ∈ _, fA (dv χ' x) (lv χ' (y.1, i))) = _ at h1; rw [h, mul_zero] at h1; exact (mul_eq_zero.1 h1.symm).resolve_left hs
  rw [h2]
  by_cases hm : y.2 = tw r y.2
  · have : Finset.univ.filter (fun i => fn r i = fn r y.2) = {y.2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => (fn_two h).elim id fun h => h.trans hm.symm, fun h => by rw [h]⟩
    rw [this, Finset.sum_singleton, ← hm]; tauto
  · have : Finset.univ.filter (fun i => fn r i = fn r y.2) = {y.2, tw r y.2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fn_two, fun h => by rcases h with h | h <;> rw [h]; exact fn_tw _⟩
    rw [this, Finset.sum_pair hm]
    constructor
    · intro h
      have h3 := form_val cA χ hx hy
      have h4 := form_val cA χ hx hy'
      change fA (dv χ' x) (lv χ' y) + _ = 0 at h
      rw [h3, h4] at h
      rw [h3, h4]
      rcases le_total (y.2 : ℕ) (tw r y.2 : ℕ) with hle | hle
      · have hn := nest cA χ hy hle
        split_ifs at h ⊢ with a1 a2 a3 a4 <;> first | (norm_num; done) | (exfalso; norm_num at h; done) | exact absurd (hn (by assumption)) (by assumption)
      · have hn := nest cA χ hy' (by rw [tw_tw]; exact hle)
        rw [tw_tw] at hn
        split_ifs at h ⊢ with a1 a2 a3 a4 <;> first | (norm_num; done) | (exfalso; norm_num at h; done) | exact absurd (hn (by assumption)) (by assumption)
    · rintro ⟨h3, h4⟩; change fA (dv χ' x) (lv χ' y) + _ = 0; rw [h3, h4, add_zero]

/-- the places over a set of places -/
theorem cmp_fold {m : ℕ} {s : ℤ} {C : Finset (ℤ × Fin (r+1))} {C' : Finset (ℤ × Fin (2*r+1))} (hC : ∀ x, x ∈ C' ↔ (x.1, fn r x.2) ∈ C) : Cmp χ m s C ↔ Cmp χ' m s C' := by
  have ho : χ.order = (χ').order := by rw [FOLDB.order_B cA χ, order_A cA χ' hA]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx y hy hxy hle => ?_⟩
    · have := h1 _ ((hC x).1 hx); rw [← ho]; exact this
    · have px : IsPl χ' x := (h1 _ ((hC x).1 hx)).1
      have py : IsPl χ' y := (h1 _ ((hC y).1 hy)).1
      by_cases he : (x.1, fn r x.2) = (y.1, fn r y.2)
      · have e1 : x.1 = y.1 := (Prod.mk.inj he).1
        obtain ⟨t, i⟩ := x
        obtain ⟨t', j⟩ := y
        dsimp only at e1; subst e1
        exact same_time cA χ t fun e => hxy (by rw [e])
      · exact ((fold_zero cA χ px py).1 (h2 _ ((hC x).1 hx) _ ((hC y).1 hy) he hle)).1
  · rintro ⟨h1, h2⟩
    have hl : ∀ x ∈ C, (x.1, lo r x.2) ∈ C' := fun x hx => (hC _).2 (by dsimp only; rw [fn_lo]; exact hx)
    have hl' : ∀ x ∈ C, (x.1, tw r (lo r x.2)) ∈ C' := fun x hx => (hC _).2 (by dsimp only; rw [fn_tw, fn_lo]; exact hx)
    refine ⟨fun x hx => ?_, fun x hx y hy hxy hle => ?_⟩
    · have := h1 _ (hl x hx)
      rw [← ho] at this
      refine ⟨?_, this.2⟩
      have h3 := this.1
      unfold IsPl at h3 ⊢
      change χ.colour (fn r (lo r x.2)) = _ at h3
      rwa [fn_lo] at h3
    · have h3 := fold_zero cA χ (h1 _ (hl x hx)).1 (h1 _ (hl y hy)).1
      simp only [fn_lo] at h3
      refine h3.2 ⟨h2 _ (hl x hx) _ (hl y hy) ?_ hle, h2 _ (hl x hx) _ (hl' y hy) ?_ hle⟩
      · intro e
        have e1 := congrArg Prod.fst e
        have e2 := congrArg (fun z : ℤ × Fin (2*r+1) => fn r z.2) e
        simp only [fn_lo] at e1 e2
        exact hxy (Prod.ext e1 e2)
      · intro e
        have e1 := congrArg Prod.fst e
        have e2 := congrArg (fun z : ℤ × Fin (2*r+1) => fn r z.2) e
        simp only [fn_lo, fn_tw] at e1 e2
        exact hxy (Prod.ext e1 e2)

end Places

end FUSSFIX

/-! # The faces of the Fuss complex of `A_(2r+1)` that the diagram symmetry keeps are the faces of the Fuss complex of `B_(r+1)` -/

namespace FUSSFIX

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FOLDB

section Letters

variable {r : ℕ} {W V : Type} [Group W] [Finite W] [Group V] [Finite V] {cB : CoxeterSystem (CoxeterMatrix.B (r+1)) W} (cA : CoxeterSystem (CoxeterMatrix.A (2*r+1)) V)
  (χ : Bicolouring cB)

local notation "VA" => (Fin (2*r+1) →₀ ℝ)
local notation "ρA" => F16.CoxeterSystem.geometricRepresentation cA
local notation "ρB" => F16.CoxeterSystem.geometricRepresentation cB
local notation "χ'" => FOLDB.up cA χ
local notation "hA" => FUSSFIX.hAr (r := r)
local notation "ZN" => ZMod (2*r+1+1)
local notation "lt" => lz cA χ' hA

include χ in
/-- the symmetry permutes the letters up to the sign -/
theorem ta_lz (p : ZN) : ∃ q : ZN, q ≠ p ∧ ta r (lt p) = -lt q := by
  obtain ⟨j, rfl⟩ := (taue cA χ' hA).surjective p
  have hj := j.isLt
  let j' : Fin (2*r+1+1) := ⟨2*r+1 - j.val, by omega⟩
  have hom : ∀ i : ℤ, ta r (om' (2*r+1) i) = om' (2*r+1) (2*r - i) := by
    intro i
    by_cases h : 0 ≤ i ∧ i < ((2*r+1 : ℕ) : ℤ)
    · obtain ⟨k, rfl⟩ : ∃ k : Fin (2*r+1), ((k : ℕ) : ℤ) = i := ⟨⟨i.toNat, by omega⟩, by simp [h.1]⟩
      have e : (2 * (r : ℤ) - ((k : ℕ) : ℤ)) = ((tw r k : ℕ) : ℤ) := by
        have := k.isLt
        have q : (tw r k).val = 2 * r - k.val := rfl
        omega
      rw [om'_nat, e, om'_nat, ta_fund cA χ]
    · rw [om'_out h, om'_out (by omega), map_zero]
  refine ⟨taue cA χ' hA j', ?_, ?_⟩
  · intro h
    have := congrArg Fin.val ((taue cA χ' hA).injective h)
    simp only [j'] at this; omega
  · rw [lz_tau, lz_tau, map_sub, hom, hom, neg_sub]
    have q : ((j' : ℕ) : ℤ) = 2 * r + 1 - (j : ℕ) := by simp only [j']; omega
    rw [q]
    congr 2 <;> ring

include χ in
theorem exists_theta : ∃ θ : ZN → ZN, (∀ p, θ p ≠ p) ∧ (∀ p, θ (θ p) = p) ∧ ∀ p, ta r (lt p) = -lt (θ p) := by
  choose θ h1 h2 using ta_lz cA χ
  refine ⟨θ, h1, fun p => ?_, h2⟩
  apply lz_inj cA χ' hA
  have := h2 (θ p)
  rw [← neg_neg (lt (θ p)), ← h2 p, map_neg, ta_ta] at this
  exact (neg_injective this).symm

/-- **the equivariant representative**: if the symmetry keeps a family of points `g₀ l_x`, then an element that commutes with the symmetry carries the same points -/
theorem equi_rep (C : Finset (ℤ × Fin (2*r+1))) (hpl : ∀ x ∈ C, IsPl χ' x) (hst : ∀ x ∈ C, (x.1, tw r x.2) ∈ C) (g₀ : V)
    (h : ∀ x ∈ C, ρA g₀ (lv χ' (x.1, tw r x.2)) = ta r (ρA g₀ (lv χ' x))) :
    ∃ g₁ : V, (∀ v, ta r (ρA g₁ v) = ρA g₁ (ta r v)) ∧ ∀ x ∈ C, ρA g₁ (lv χ' x) = ρA g₀ (lv χ' x) := by
  classical
  obtain ⟨θ, h1, h2, h3⟩ := exists_theta cA χ
  obtain ⟨π, hπ⟩ := perm_of cA χ' hA g₀
  have hθi : Function.Injective θ := fun a b e => by rw [← h2 a, e, h2]
  have htS : ∀ S : Finset ZN, ta r (wS cA χ' hA S) = wS cA χ' hA (S.image θ)ᶜ := by
    intro S
    rw [← neg_wS]
    unfold wS
    rw [map_sum, Finset.sum_image fun a _ b _ e => hθi e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => h3 p
  have hcne : ∀ {S : Finset ZN}, S.Nonempty → S ≠ Finset.univ → ((S.image θ)ᶜ).Nonempty ∧ (S.image θ)ᶜ ≠ Finset.univ := by
    intro S hS hS'
    constructor
    · rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
      intro e
      apply hS'
      have := congrArg Finset.card e
      rw [Finset.card_image_of_injective _ hθi] at this
      exact Finset.card_eq_iff_eq_univ _ |>.1 (by rw [this, Finset.card_univ])
    · rw [Ne, Finset.compl_eq_univ_iff, Finset.image_eq_empty]; exact hS.ne_empty
  have hmem : ∀ (S : Finset ZN) (p : ZN), p ∈ (S.image θ)ᶜ ↔ ¬ θ p ∈ S := by
    intro S p
    rw [Finset.mem_compl, Finset.mem_image]
    refine not_congr ⟨?_, fun h => ⟨θ p, h, h2 p⟩⟩
    rintro ⟨q, hq, rfl⟩; rwa [h2]
  have hAr' : ∀ x ∈ C, Ar cA χ' hA (x.1, tw r x.2) = ((Ar cA χ' hA x).image θ)ᶜ := by
    intro x hx
    have e := ta_lv cA χ x
    rw [lv_arc cA χ' hA (hpl x hx), lv_arc cA χ' hA (hpl _ (hst x hx)), htS] at e
    have p1 := Ar_prop cA χ' hA x 1
    have p2 := Ar_prop cA χ' hA (x.1, tw r x.2) 1
    simp only [Equiv.Perm.coe_one, Finset.image_id] at p1 p2
    have p3 := hcne p1.1 p1.2.1
    exact (wS_inj cA χ' hA p3.1 p3.2 p2.1 p2.2.1 e).symm
  have hSr : ∀ x ∈ C, (Ar cA χ' hA (x.1, tw r x.2)).image π = (((Ar cA χ' hA x).image π).image θ)ᶜ := by
    intro x hx
    have e := h x hx
    rw [lv_arc cA χ' hA (hpl x hx), lv_arc cA χ' hA (hpl _ (hst x hx)), act_wS cA χ' hA hπ, act_wS cA χ' hA hπ, htS] at e
    have p1 := Ar_prop cA χ' hA x π
    have p2 := Ar_prop cA χ' hA (x.1, tw r x.2) π
    have p3 := hcne p1.1 p1.2.1
    exact wS_inj cA χ' hA p2.1 p2.2.1 p3.1 p3.2 e
  obtain ⟨π', g1, g2⟩ := equivariant (I := {x // x ∈ C}) θ h2 h1 (fun x p => p ∈ Ar cA χ' hA x.1) (fun x p => p ∈ (Ar cA χ' hA x.1).image π)
    (fun x => ⟨(x.1.1, tw r x.1.2), hst x.1 x.2⟩) (fun x p => by (try dsimp only); rw [hAr' x.1 x.2, hmem]) (fun x p => by (try dsimp only); rw [hSr x.1 x.2, hmem]) π
    (fun x p => by (try dsimp only); rw [Finset.mem_image]; exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨q, hq, e⟩ => π.injective e ▸ hq⟩)
  obtain ⟨g₁, hg⟩ := of_perm cA χ' hA π'
  refine ⟨g₁, fun v => ?_, fun x hx => ?_⟩
  · obtain ⟨c, rfl⟩ := span_lz cA χ' hA v
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hg, h3, h3, map_neg, hg, g2]
  · rw [lv_arc cA χ' hA (hpl x hx), act_wS cA χ' hA hg, act_wS cA χ' hA hπ]
    congr 1
    ext q
    have := g1 ⟨x, hx⟩ (π'.symm q)
    try dsimp only at this
    rw [Equiv.apply_symm_apply] at this
    rw [← this, Finset.mem_image]
    exact ⟨fun ⟨p, hp, e⟩ => by rw [← e, Equiv.symm_apply_apply]; exact hp, fun h => ⟨_, h, Equiv.apply_symm_apply _ _⟩⟩

end Letters

end FUSSFIX

/-! # Invariant faces: from `A_(2r+1)` to `B_(r+1)` -/

namespace FUSSFIX

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSRED FOLDB

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-- what we use of the place model -/
structure PM {n : ℕ} {M : CoxeterMatrix (Fin n)} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (U : ℤ × Fin n → (Fin n →₀ ℝ) → FussVtx (Fin n)) :
    Prop where
  vert : ∀ x, IsPl χ x → ∀ g : W, U x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)) ∈ verts (cpfL cs χ m) ∧
    ∀ b, ray χ m b (U x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))) =
      rotL (Fin n) (Real.pi * ((m : ℝ) * (x.1 : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x), 0)
  onto : ∀ v ∈ verts (cpfL cs χ m), ∃ (x : ℤ × Fin n) (g : W), IsPl χ x ∧ v = U x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))
  uniq : ∀ x x', IsPl χ x → IsPl χ x' → ∀ g g' : W, 0 ≤ x.1 → x.1 ≤ (m : ℤ) * χ.order + 1 → 0 ≤ x'.1 → x'.1 ≤ (m : ℤ) * χ.order + 1 →
    U x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)) = U x' (F16.CoxeterSystem.geometricRepresentation cs g' (lv χ x')) →
      x' = x ∧ F16.CoxeterSystem.geometricRepresentation cs g' (lv χ x') = F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)
  face : ∀ (s : ℤ) f, f ∈ cpfL cs χ m ↔ ∃ (C : Finset (ℤ × Fin n)) (g : W), Cmp χ m s C ∧ f = C.image fun x => U x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))

theorem exists_PM {n : ℕ} {M : CoxeterMatrix (Fin n)} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
    ∃ U, PM cs χ m U := by
  classical
  obtain ⟨st, V, -, -, -, ⟨h3a, h3b, h3c⟩, -, -, h6, -⟩ := FUSSPL.unitProof_FUSSPL (Fin n) W M cs hM χ m hm
  refine ⟨V, h3a, fun v hv => ?_, fun x x' hx hx' g g' h1 h2 h3 h4 e => ?_, fun s f => ?_⟩
  · obtain ⟨x, g, hx, -, -, e⟩ := h3b v hv; exact ⟨x, g, hx, e⟩
  · obtain ⟨k, e1, e2⟩ := (h3c x x' hx hx' g g').1 e
    have hk : k = 0 := by
      have e3 := congrArg Prod.fst e1
      unfold shk at e3
      dsimp only at e3
      have hp : (0 : ℤ) ≤ (m : ℤ) * χ.order := by positivity
      by_contra hk
      rcases lt_or_gt_of_ne hk with h | h
      · have : k * ((m : ℤ) * χ.order + 2) ≤ -1 * ((m : ℤ) * χ.order + 2) := mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · have : 1 * ((m : ℤ) * χ.order + 2) ≤ k * ((m : ℤ) * χ.order + 2) := mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    subst hk
    refine ⟨?_, ?_⟩
    · rw [e1]; unfold shk; simp
    · rw [e2]; unfold sgv; simp
  · constructor
    · intro h; obtain ⟨C, g, hC, rfl⟩ := (h6 s f).1 h
      exact ⟨C, g, hC, Finset.image_congr fun _ _ => rfl⟩
    · rintro ⟨C, g, hC, rfl⟩
      exact (h6 s _).2 ⟨C, g, hC, Finset.image_congr fun _ _ => rfl⟩

/-- two cones of a complete fan with a common point in the relative interiors are equal -/
theorem cone_eq {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) {l l' : ι → ℝ} (hl : ∀ a ∈ c, 0 < l a) (hl' : ∀ a ∈ c', 0 < l' a) (h : ∑ a ∈ c, l a • ρ a = ∑ a ∈ c', l' a • ρ a) : c = c' := by
  have key : ∀ {c c' : Finset ι}, c ∈ Φ → c' ∈ Φ → ∀ {l l' : ι → ℝ}, (∀ a ∈ c, 0 < l a) → (∀ a ∈ c', 0 < l' a) → ∑ a ∈ c, l a • ρ a = ∑ a ∈ c', l' a • ρ a → c ⊆ c' := by
    intro c c' hc hc' l l' hl hl' h a ha
    by_contra hn
    have h3 : ∑ a ∈ c, l a • ρ a ∈ coneOf ρ (c ∩ c') := by
      rw [← hF.2.2.2.1 _ hc _ hc']
      exact ⟨⟨l, fun a ha => (hl a ha).le, rfl⟩, ⟨l', fun a ha => (hl' a ha).le, h⟩⟩
    obtain ⟨m, _, hm⟩ := h3
    have e : ∑ b ∈ c, l b • ρ b = ∑ b ∈ c, (if b ∈ c ∩ c' then m b else 0) • ρ b := by
      rw [hm]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, ← Finset.inter_assoc, Finset.inter_self]
    have h4 := eq_of (hF.2.2.1 c hc) e ha
    rw [if_neg fun h => hn (Finset.mem_inter.1 h).2] at h4
    exact (hl a ha).ne' h4
  exact Finset.Subset.antisymm (key hc hc' hl hl' h) (key hc' hc hl' hl h.symm)

/-- a complete fan stays complete when the rays are scaled by positive numbers -/
theorem scale_fan {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    (κ : ι → ℝ) (hκ : ∀ a, 0 < κ a) : IsCompleteFan E (fun a => κ a • ρ a) Φ := by
  have hcone : ∀ c : Finset ι, coneOf (fun a => κ a • ρ a) c = coneOf ρ c := by
    intro c
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨fun a => l a * κ a, fun a ha => mul_nonneg (hl a ha) (hκ a).le, Finset.sum_congr rfl fun a _ => by rw [smul_smul]⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨fun a => l a / κ a, fun a ha => div_nonneg (hl a ha) (hκ a).le, Finset.sum_congr rfl fun a _ => by rw [smul_smul, div_mul_cancel₀ _ (hκ a).ne']⟩
  refine ⟨hF.1, fun c hc a ha => E.smul_mem _ (hF.2.1 c hc a ha), fun c hc => ?_, fun c hc c' hc' => ?_, fun x hx => ?_⟩
  · exact (hF.2.2.1 c hc).units_smul fun a => Units.mk0 (κ a) (hκ a).ne'
  · rw [hcone, hcone, hcone]; exact hF.2.2.2.1 c hc c' hc'
  · obtain ⟨c, hc, h⟩ := hF.2.2.2.2 x hx; exact ⟨c, hc, by rw [hcone]; exact h⟩

section Key

variable {r : ℕ} {W V : Type} [Group W] [Finite W] [Group V] [Finite V] {cB : CoxeterSystem (CoxeterMatrix.B (r+1)) W} (cA : CoxeterSystem (CoxeterMatrix.A (2*r+1)) V)
  (χ : Bicolouring cB)

local notation "VA" => (Fin (2*r+1) →₀ ℝ)
local notation "ρA" => F16.CoxeterSystem.geometricRepresentation cA
local notation "ρB" => F16.CoxeterSystem.geometricRepresentation cB
local notation "χ'" => FOLDB.up cA χ
local notation "hA" => FUSSFIX.hAr (r := r)

include χ in
/-- minus the symmetry is an element of the group -/
theorem exists_gt : ∃ gt : V, ∀ v, ρA gt v = -ta r v := by
  obtain ⟨θ, h1, h2, h3⟩ := exists_theta cA χ
  obtain ⟨gt, hg⟩ := of_perm cA χ' hA (Function.Involutive.toPerm θ h2)
  refine ⟨gt, fun v => ?_⟩
  obtain ⟨c, rfl⟩ := span_lz cA χ' hA v
  simp only [map_sum, map_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hg, h3, smul_neg, neg_neg]; rfl

/-- the places over a set of places -/
noncomputable def Li (C : Finset (ℤ × Fin (r+1))) : Finset (ℤ × Fin (2*r+1)) := C.biUnion fun x => (Finset.univ.filter fun i => fn r i = x.2).image fun i => (x.1, i)

theorem mem_Li {C : Finset (ℤ × Fin (r+1))} {x : ℤ × Fin (2*r+1)} : x ∈ Li C ↔ (x.1, fn r x.2) ∈ C := by
  unfold Li
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, i, hi, rfl⟩; dsimp only; rw [hi]; exact hy
  · intro h; exact ⟨_, h, x.2, rfl, rfl⟩

theorem pl_tw {x : ℤ × Fin (2*r+1)} (hx : IsPl χ' x) : IsPl χ' (x.1, tw r x.2) := by
  unfold IsPl; change χ.colour (fn r (tw r x.2)) = _; rw [fn_tw]; exact hx

/-- the points of the symmetric place -/
theorem ta_pt (x : ℤ × Fin (2*r+1)) (g : V) : ∃ g' : V, ta r (ρA g (lv χ' x)) = ρA g' (lv χ' (x.1, tw r x.2)) := by
  obtain ⟨gt, hg⟩ := exists_gt cA χ
  refine ⟨gt * g * gt, ?_⟩
  rw [← ta_lv, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, hg, hg, ta_ta, map_neg, map_neg, neg_neg]

/-- **the faces that the symmetry keeps come from `B_(r+1)`** -/
theorem key {m : ℕ} {UA : ℤ × Fin (2*r+1) → VA → FussVtx (Fin (2*r+1))} (hU : PM cA χ' m UA) {f : Finset (FussVtx (Fin (2*r+1)))} (hf : f ∈ cpfL cA χ' m)
    (hT : ∀ x, IsPl χ' x → ∀ g : V, UA x (ρA g (lv χ' x)) ∈ f → UA (x.1, tw r x.2) (ta r (ρA g (lv χ' x))) ∈ f) :
    ∃ (C : Finset (ℤ × Fin (r+1))) (w : W) (w' : V), Ov cB cA w w' ∧ Cmp χ m 0 C ∧ f = (Li C).image fun x => UA x (ρA w' (lv χ' x)) := by
  classical
  obtain ⟨C₀, g₀, hC, rfl⟩ := (hU.face 0 f).1 hf
  have hw : ∀ x ∈ C₀, IsPl χ' x ∧ 0 ≤ x.1 ∧ x.1 ≤ (m : ℤ) * (χ').order + 1 := fun x hx => ⟨(hC.1 x hx).1, (hC.1 x hx).2.1, by have := (hC.1 x hx).2.2; linarith⟩
  have h1 : ∀ x ∈ C₀, (x.1, tw r x.2) ∈ C₀ ∧ ρA g₀ (lv χ' (x.1, tw r x.2)) = ta r (ρA g₀ (lv χ' x)) := by
    intro x hx
    have h2 := hT x (hw x hx).1 g₀ (Finset.mem_image_of_mem _ hx)
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h2
    obtain ⟨g', hg'⟩ := ta_pt cA χ x g₀
    rw [hg'] at e
    have := hU.uniq y (x.1, tw r x.2) (hw y hy).1 (pl_tw cA χ (hw x hx).1) g₀ g' (hw y hy).2.1 (hw y hy).2.2 (hw x hx).2.1 (hw x hx).2.2 e
    rw [this.1]
    exact ⟨hy, by rw [← this.2, hg', this.1]⟩
  obtain ⟨g₁, h2, h3⟩ := equi_rep cA χ C₀ (fun x hx => (hw x hx).1) (fun x hx => (h1 x hx).1) g₀ (fun x hx => (h1 x hx).2)
  obtain ⟨w, hov⟩ := unlift (cA := cA) cB _ g₁ le_rfl h2
  let C := C₀.image fun x => (x.1, fn r x.2)
  have hCm : ∀ x : ℤ × Fin (2*r+1), x ∈ C₀ ↔ (x.1, fn r x.2) ∈ C := by
    intro x
    constructor
    · intro hx; exact Finset.mem_image_of_mem (fun x : ℤ × Fin (2*r+1) => (x.1, fn r x.2)) hx
    · intro hx
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hx
      have e1 := (Prod.mk.inj e).1
      have e2 := (Prod.mk.inj e).2
      rcases fn_two e2.symm with e3 | e3
      · have : x = y := Prod.ext e1.symm e3
        rw [this]; exact hy
      · have : x = (y.1, tw r y.2) := Prod.ext e1.symm e3
        rw [this]; exact (h1 y hy).1
  have hLi : Li C = C₀ := by ext x; rw [mem_Li, hCm]
  refine ⟨C, w, g₁, hov, (cmp_fold cA χ hCm).2 hC, ?_⟩
  rw [hLi]
  exact Finset.image_congr fun x hx => by (try dsimp only); rw [h3 x hx]

/-- the sum of the two weights over a place -/
theorem two_lv (x : ℤ × Fin (2*r+1)) : ∃ c : ℝ, 0 < c ∧ lv χ' x + lv χ' (x.1, tw r x.2) = c • io r (lv χ (x.1, fn r x.2)) := by
  have hs := sc_pos (m := r) (lo r (fn r x.2))
  have h := io_lv cA χ x.1 (fn r x.2)
  by_cases hm : x.2 = tw r x.2
  · have : Finset.univ.filter (fun i => fn r i = fn r x.2) = {x.2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => (fn_two h).elim id fun h => h.trans hm.symm, fun h => by rw [h]⟩
    rw [this, Finset.sum_singleton] at h
    refine ⟨2 / sc r (lo r (fn r x.2)), by positivity, ?_⟩
    rw [h, smul_smul, div_mul_cancel₀ _ hs.ne', ← hm, two_smul]
  · have : Finset.univ.filter (fun i => fn r i = fn r x.2) = {x.2, tw r x.2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fn_two, fun h => by rcases h with h | h <;> rw [h]; exact fn_tw _⟩
    rw [this, Finset.sum_pair hm] at h
    refine ⟨1 / sc r (lo r (fn r x.2)), by positivity, ?_⟩
    rw [h, smul_smul, div_mul_cancel₀ _ hs.ne', one_smul]

end Key

end FUSSFIX

/-! # The folded fan -/

namespace FUSSFIX

open F1 F16 F74 F18 ROTCM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder

section FoldFan

variable {U U' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U'] {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι']

/-- a complete fan `Ψ` upstairs with an involution `T` (linear map `τ`), an embedding `Λ` onto the fixed space, and a set `V₀` of rays downstairs that are the sums over the orbits
`{a, T a}` that are faces, up to positive factors -/
structure FoldData (ρ' : ι' → U') (Ψ : Finset (Finset ι')) (T : ι' → ι') (τ : U' →ₗ[ℝ] U') (Λ : U →ₗ[ℝ] U') (ρ : ι → U) (V₀ : Finset ι) : Prop where
  fan : IsCompleteFan ⊤ ρ' Ψ
  ray : ∀ a, {a} ∈ Ψ → ρ' (T a) = τ (ρ' a)
  face : ∀ c ∈ Ψ, c.image T ∈ Ψ
  invol : ∀ a, {a} ∈ Ψ → T (T a) = a
  tt : ∀ x, τ (τ x) = x
  inj : Function.Injective Λ
  range : ∀ x, τ x = x → ∃ y, Λ y = x
  fixd : ∀ y, τ (Λ y) = Λ y
  sep : ∀ a ∈ V₀, ∀ a₁ ∈ V₀, ∀ c : ℝ, 0 < c → ρ a = c • ρ a₁ → a = a₁
  ex : ∀ a ∈ V₀, ∃ a₀, {a₀, T a₀} ∈ Ψ ∧ ∃ c : ℝ, 0 < c ∧ ρ' a₀ + τ (ρ' a₀) = c • Λ (ρ a)
  sur : ∀ a₀, {a₀, T a₀} ∈ Ψ → ∃ a ∈ V₀, ∃ c : ℝ, 0 < c ∧ ρ' a₀ + τ (ρ' a₀) = c • Λ (ρ a)

open Classical in
/-- the orbit over a vertex downstairs -/
noncomputable def At (ρ' : ι' → U') (Ψ : Finset (Finset ι')) (T : ι' → ι') (τ : U' →ₗ[ℝ] U') (Λ : U →ₗ[ℝ] U') (ρ : ι → U) (a : ι) : Finset ι' :=
  (Ψ.biUnion id).filter fun a' => {a', T a'} ∈ Ψ ∧ ∃ c : ℝ, 0 < c ∧ ρ' a' + τ (ρ' a') = c • Λ (ρ a)

open Classical in
/-- the folded fan -/
noncomputable def FB (ρ' : ι' → U') (Ψ : Finset (Finset ι')) (T : ι' → ι') (τ : U' →ₗ[ℝ] U') (Λ : U →ₗ[ℝ] U') (ρ : ι → U) (V₀ : Finset ι) : Finset (Finset ι) :=
  V₀.powerset.filter fun c => c.biUnion (At ρ' Ψ T τ Λ ρ) ∈ Ψ

variable {ρ' : ι' → U'} {Ψ : Finset (Finset ι')} {T : ι' → ι'} {τ : U' →ₗ[ℝ] U'} {Λ : U →ₗ[ℝ] U'} {ρ : ι → U} {V₀ : Finset ι}

theorem mem_FB {c : Finset ι} : c ∈ FB ρ' Ψ T τ Λ ρ V₀ ↔ c ⊆ V₀ ∧ c.biUnion (At ρ' Ψ T τ Λ ρ) ∈ Ψ := by
  classical
  unfold FB; rw [Finset.mem_filter, Finset.mem_powerset]

theorem mem_At {a : ι} {a' : ι'} : a' ∈ At ρ' Ψ T τ Λ ρ a ↔ (∃ c ∈ Ψ, a' ∈ c) ∧ {a', T a'} ∈ Ψ ∧ ∃ c : ℝ, 0 < c ∧ ρ' a' + τ (ρ' a') = c • Λ (ρ a) := by
  classical
  unfold At; rw [Finset.mem_filter, Finset.mem_biUnion]; rfl

variable (D : FoldData ρ' Ψ T τ Λ ρ V₀)
include D

theorem FoldData.sing {c : Finset ι'} (hc : c ∈ Ψ) {a : ι'} (ha : a ∈ c) : {a} ∈ Ψ := D.fan.1.2 c hc _ (Finset.singleton_subset_iff.2 ha)

theorem FoldData.pair_sum {a : ι'} (h : {a, T a} ∈ Ψ) : ∃ l : ℝ, 0 < l ∧ ∑ x ∈ {a, T a}, l • ρ' x = ρ' a + τ (ρ' a) := by
  have h1 := D.ray a (D.sing h (by simp))
  by_cases e : a = T a
  · refine ⟨2, two_pos, ?_⟩
    rw [← h1, ← e, Finset.pair_eq_singleton, Finset.sum_singleton, two_smul]
  · exact ⟨1, one_pos, by rw [Finset.sum_pair e, one_smul, one_smul, h1]⟩

theorem FoldData.pair_uniq {a a' : ι'} (h : {a, T a} ∈ Ψ) (h' : {a', T a'} ∈ Ψ) {z : U'} {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (e : ρ' a + τ (ρ' a) = c • z)
    (e' : ρ' a' + τ (ρ' a') = c' • z) : ({a, T a} : Finset ι') = {a', T a'} := by
  obtain ⟨l, hl, h1⟩ := D.pair_sum h
  obtain ⟨l', hl', h1'⟩ := D.pair_sum h'
  refine cone_eq D.fan h h' (l := fun _ => c⁻¹ * l) (l' := fun _ => c'⁻¹ * l') (fun _ _ => by positivity) (fun _ _ => by positivity) ?_
  simp only [mul_smul, ← Finset.smul_sum]
  rw [← Finset.smul_sum] at h1 h1'
  rw [h1, h1', e, e', smul_smul, smul_smul, inv_mul_cancel₀ hc.ne', inv_mul_cancel₀ hc'.ne']

theorem FoldData.pair_swap {a : ι'} (h : {a, T a} ∈ Ψ) : ({T a, T (T a)} : Finset ι') = {a, T a} := by
  rw [D.invol a (D.sing h (by simp)), Finset.pair_comm]

theorem FoldData.At_eq {a : ι} {a₀ : ι'} (h1 : {a₀, T a₀} ∈ Ψ) (h2 : ∃ c : ℝ, 0 < c ∧ ρ' a₀ + τ (ρ' a₀) = c • Λ (ρ a)) : At ρ' Ψ T τ Λ ρ a = {a₀, T a₀} := by
  obtain ⟨c, hc, e⟩ := h2
  ext x
  rw [mem_At]
  constructor
  · rintro ⟨-, h3, c', hc', e'⟩
    rw [← D.pair_uniq h3 h1 hc' hc e' e]; simp
  · intro hx
    refine ⟨⟨_, h1, hx⟩, ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨h1, c, hc, e⟩
    · rw [Finset.mem_singleton.1 hx, D.pair_swap h1]
      refine ⟨h1, c, hc, ?_⟩
      rw [D.ray _ (D.sing h1 (by simp)), D.tt, add_comm]; exact e

theorem FoldData.At_sum {a : ι} (ha : a ∈ V₀) : ∃ c : ℝ, 0 < c ∧ ∑ x ∈ At ρ' Ψ T τ Λ ρ a, ρ' x = c • Λ (ρ a) := by
  obtain ⟨a₀, h1, c, hc, e⟩ := D.ex a ha
  obtain ⟨l, hl, h2⟩ := D.pair_sum h1
  refine ⟨l⁻¹ * c, by positivity, ?_⟩
  rw [D.At_eq h1 ⟨c, hc, e⟩, mul_smul, ← e, ← h2, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]

theorem FoldData.sep' {a a₁ : ι} (ha : a ∈ V₀) (ha₁ : a₁ ∈ V₀) {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) (h : c • Λ (ρ a) = c₁ • Λ (ρ a₁)) : a = a₁ := by
  refine D.sep a ha a₁ ha₁ (c⁻¹ * c₁) (by positivity) (D.inj ?_)
  rw [map_smul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem FoldData.At_atom {a : ι} (ha : a ∈ V₀) : At ρ' Ψ T τ Λ ρ a ∈ atomsS Ψ {T} := by
  obtain ⟨a₀, h1, h2⟩ := D.ex a ha
  rw [D.At_eq h1 h2]
  have h3 := D.invol a₀ (D.sing h1 (by simp))
  refine mem_atomsS.2 ⟨h1, ⟨a₀, by simp⟩, inv_singleton.2 (by rw [Finset.image_insert, Finset.image_singleton, h3, Finset.pair_comm]), fun t _ hts ⟨x, hx⟩ hT => ?_⟩
  have h4 : T x ∈ t := by have := inv_singleton.1 hT; rw [← this]; exact Finset.mem_image_of_mem _ hx
  refine Finset.Subset.antisymm hts ?_
  rcases Finset.mem_insert.1 (hts hx) with e | e
  · subst e; exact Finset.insert_subset hx (Finset.singleton_subset_iff.2 h4)
  · have e' := Finset.mem_singleton.1 e
    rw [e', h3] at h4; rw [e'] at hx
    exact Finset.insert_subset h4 (Finset.singleton_subset_iff.2 hx)

/-- **the folded fan is complete** -/
theorem FoldData.complete : IsCompleteFan ⊤ ρ (FB ρ' Ψ T τ Λ ρ V₀) := by
  classical
  have hT := traceS D.fan ({(T, τ)} : Set ((ι' → ι') × (U' →ₗ[ℝ] U'))) (by rintro p rfl c hc a ha; exact D.ray a (D.sing hc ha)) (by rintro p rfl c hc; exact D.face c hc)
  rw [Set.image_singleton, Set.image_singleton] at hT
  change IsCompleteFan (⊤ ⊓ ⨅ σ ∈ ({τ} : Set (U' →ₗ[ℝ] U')), LinearMap.ker (σ - 1)) (orbitSum ρ') (orbitS Ψ {T}) at hT
  let ν : ι → AtomOf ι' := fun a => ⟨At ρ' Ψ T τ Λ ρ a⟩
  have hsum : ∀ a ∈ V₀, ∃ c : ℝ, 0 < c ∧ orbitSum ρ' (ν a) = c • Λ (ρ a) := fun a ha => D.At_sum ha
  have hν : Set.InjOn ν V₀ := by
    intro a ha a₁ ha₁ e
    obtain ⟨c, hc, h⟩ := hsum a ha
    obtain ⟨c₁, hc₁, h₁⟩ := hsum a₁ ha₁
    exact D.sep' ha ha₁ hc hc₁ (by rw [← h, ← h₁, e])
  let κ : AtomOf ι' → ℝ := fun A => if h : ∃ p : ι × ℝ, p.1 ∈ V₀ ∧ 0 < p.2 ∧ ν p.1 = A ∧ orbitSum ρ' A = p.2 • Λ (ρ p.1) then (h.choose.2)⁻¹ else 1
  have hκ : ∀ A, 0 < κ A := by
    intro A
    simp only [κ]
    split_ifs with h
    · exact inv_pos.2 h.choose_spec.2.1
    · exact one_pos
  have hr : ∀ a ∈ V₀, κ (ν a) • orbitSum ρ' (ν a) = Λ (ρ a) := by
    intro a ha
    obtain ⟨c, hc, h⟩ := hsum a ha
    have h' : ∃ p : ι × ℝ, p.1 ∈ V₀ ∧ 0 < p.2 ∧ ν p.1 = ν a ∧ orbitSum ρ' (ν a) = p.2 • Λ (ρ p.1) := ⟨(a, c), ha, hc, rfl, h⟩
    have e : κ (ν a) = (h'.choose.2)⁻¹ := dif_pos h'
    obtain ⟨g1, g2, g3, g4⟩ := h'.choose_spec
    rw [e]
    refine (congrArg (fun y => (h'.choose.2)⁻¹ • y) g4).trans ?_
    rw [smul_smul, inv_mul_cancel₀ g2.ne', one_smul, hν g1 ha g3]
  have hE : LinearMap.range Λ = ⊤ ⊓ ⨅ σ ∈ ({τ} : Set (U' →ₗ[ℝ] U')), LinearMap.ker (σ - 1) := by
    ext x
    simp only [Set.mem_singleton_iff, iInf_iInf_eq_left, top_inf_eq, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, LinearMap.mem_range]
    exact ⟨by rintro ⟨y, rfl⟩; exact D.fixd y, D.range x⟩
  have hfin := transfer (scale_fan hT κ hκ) Λ D.inj hE ρ V₀ ν hν hr (by
    intro c hc A hA
    obtain ⟨h1, ⟨a', ha'⟩, h3, h4⟩ := mem_atomsS.1 (atom_val ((mem_orbitS.1 hc).1 hA))
    have h5 : T a' ∈ A.val := by have := inv_singleton.1 h3; rw [← this]; exact Finset.mem_image_of_mem _ ha'
    have h6 : ({a', T a'} : Finset ι') ⊆ A.val := Finset.insert_subset ha' (Finset.singleton_subset_iff.2 h5)
    have h7 := D.fan.1.2 _ h1 _ h6
    have h8 : ({a', T a'} : Finset ι') = A.val := h4 _ h7 h6 ⟨a', by simp⟩ (inv_singleton.2 (by
      rw [Finset.image_insert, Finset.image_singleton, D.invol a' (D.sing h7 (by simp)), Finset.pair_comm]))
    obtain ⟨a, ha, h9⟩ := D.sur a' h7
    exact ⟨a, ha, by change (⟨At ρ' Ψ T τ Λ ρ a⟩ : AtomOf ι') = A; rw [D.At_eq h7 h9, h8]⟩)
  have e : FB ρ' Ψ T τ Λ ρ V₀ = V₀.powerset.filter fun c => c.image ν ∈ orbitS Ψ {T} := by
    ext c
    rw [mem_FB, Finset.mem_filter, Finset.mem_powerset]
    refine and_congr_right fun hc => ?_
    rw [mem_orbitS]
    have h1 : (c.image ν).biUnion AtomOf.val = c.biUnion (At ρ' Ψ T τ Λ ρ) := by rw [Finset.image_biUnion]
    rw [h1]
    refine ⟨fun h => ⟨fun A hA => ?_, h⟩, fun h => h.2⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA
    exact Finset.mem_map.2 ⟨_, D.At_atom (hc ha), rfl⟩
  rw [e]; exact hfin

/-- **symmetries fold** -/
theorem FoldData.sym (S : ι → ι) (S' : ι' → ι') (σ : U' →ₗ[ℝ] U') (h1 : ∀ a ∈ V₀, S a ∈ V₀) (h2 : ∀ c ∈ Ψ, c.image S' ∈ Ψ) (h3 : ∀ a, {a} ∈ Ψ → ρ' (S' a) = σ (ρ' a))
    (h4 : ∀ x, σ (τ x) = τ (σ x)) (h5 : ∀ a ∈ V₀, σ (Λ (ρ a)) = Λ (ρ (S a))) : ∀ c ∈ FB ρ' Ψ T τ Λ ρ V₀, c.image S ∈ FB ρ' Ψ T τ Λ ρ V₀ := by
  classical
  have key : ∀ a ∈ V₀, At ρ' Ψ T τ Λ ρ (S a) = (At ρ' Ψ T τ Λ ρ a).image S' := by
    intro a ha
    obtain ⟨a₀, g1, c, hc, e⟩ := D.ex a ha
    have g0 := D.sing g1 (a := a₀) (by simp)
    have g0' := D.sing g1 (a := T a₀) (by simp)
    have g2 := h2 _ g1
    have s1 : {S' a₀} ∈ Ψ := by have := h2 _ g0; rwa [Finset.image_singleton] at this
    have s2 : {S' (T a₀)} ∈ Ψ := by have := h2 _ g0'; rwa [Finset.image_singleton] at this
    have s3 : {T (S' a₀)} ∈ Ψ := by have := D.face _ s1; rwa [Finset.image_singleton] at this
    have s4 : S' (T a₀) = T (S' a₀) := fan_ray_inj D.fan s2 s3 (by rw [h3 _ g0', D.ray _ g0, D.ray _ s1, h3 _ g0, h4])
    rw [Finset.image_insert, Finset.image_singleton, s4] at g2
    rw [D.At_eq g1 ⟨c, hc, e⟩, Finset.image_insert, Finset.image_singleton, s4]
    exact D.At_eq g2 ⟨c, hc, by rw [h3 _ g0, ← h4, ← map_add, e, map_smul, h5 a ha]⟩
  intro c hc
  obtain ⟨g1, g2⟩ := mem_FB.1 hc
  refine mem_FB.2 ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact h1 a (g1 ha)
  · have e : (c.image S).biUnion (At ρ' Ψ T τ Λ ρ) = (c.biUnion (At ρ' Ψ T τ Λ ρ)).image S' := by
      rw [Finset.image_biUnion, Finset.biUnion_image]
      exact Finset.biUnion_congr rfl fun a ha => key a (g1 ha)
    rw [e]; exact h2 _ g2

end FoldFan

end FUSSFIX

namespace FUSSFIX

open F1 F16 F74 F18 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSRED FOLDB

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-- `R^j` acts on the rays as the turn by `-2πj/L` -/
theorem ray_iter {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ}
    (hm : 1 ≤ m) {v : FussVtx B} (hv : v ∈ verts (cpfL cs χ m)) (j : ℕ) : (fuR χ m)^[j] v ∈ verts (cpfL cs χ m) ∧
      ∀ b, ray χ m b ((fuR χ m)^[j] v) = rotL B (-(2 * (j : ℝ) * (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)))) (ray χ m b v) := by
  obtain ⟨h1, -⟩ := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  have one : ∀ v ∈ verts (cpfL cs χ m), ∀ b, ray χ m b (fuR χ m v) = rotL B (-(2 * (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)))) (ray χ m b v) := by
    intro v hv b
    obtain ⟨-, r1, -, r2, r3, -⟩ := h1 v hv
    have r4 := (h1 _ r1).2.2.2.1
    have r0 : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), rotL B 0 z = z := fun z => by simp [rotL_apply]
    cases b
    · rw [← r3, ← r4, ← rotL_add, ← rotL_add, show -(2 * (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) + Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) + Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) = 0 by ring, r0]
    · rw [← r2, ← r3, ← rotL_add, ← rotL_add, show -(2 * (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) + Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) + Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) = 0 by ring, r0]
  induction j with
  | zero => exact ⟨hv, fun b => by simp [rotL_apply]⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(h1 _ ih.1).2.1, fun b => ?_⟩
    rw [one _ ih.1, ih.2, ← rotL_add]
    congr 2; push_cast; ring

section Main

variable {r : ℕ} {W V : Type} [Group W] [Finite W] [Group V] [Finite V] {cB : CoxeterSystem (CoxeterMatrix.B (r+1)) W} (cA : CoxeterSystem (CoxeterMatrix.A (2*r+1)) V)
  (χ : Bicolouring cB)

local notation "VA" => (Fin (2*r+1) →₀ ℝ)
local notation "ρA" => F16.CoxeterSystem.geometricRepresentation cA
local notation "ρB" => F16.CoxeterSystem.geometricRepresentation cB
local notation "χ'" => FOLDB.up cA χ
local notation "hA" => FUSSFIX.hAr (r := r)

theorem prod_rot {n n' : ℕ} (φ : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin n' →₀ ℝ)) (θ : ℝ) (z) : φ.prodMap φ (rotL (Fin n) θ z) = rotL (Fin n') θ (φ.prodMap φ z) := by
  change (φ (Real.cos θ • z.1 - Real.sin θ • z.2), φ (Real.sin θ • z.1 + Real.cos θ • z.2)) = (Real.cos θ • φ z.1 - Real.sin θ • φ z.2, Real.sin θ • φ z.1 + Real.cos θ • φ z.2)
  rw [map_sub, map_add, map_smul, map_smul, map_smul, map_smul]

include cA in
set_option maxHeartbeats 3000000 in
theorem fan_B_aux {m : ℕ} (hm : 1 ≤ m) : ∃ Φ, IsFussFan cB χ m Φ ∧ ConjInv χ m Φ ∧ ∀ c ∈ Φ, c.image (FUSSA1.zt χ m) ∈ Φ := by
  classical
  have iA := irr_typeA hA
  have iB := FOLDB.irrB r
  obtain ⟨UA, hUA⟩ := exists_PM cA iA χ' hm
  obtain ⟨UB, hUB⟩ := exists_PM cB iB χ hm
  obtain ⟨-, Ψ, ⟨hF, hcopy, hW, hR⟩, hC, hZ⟩ := fussFanAZ (2*r+1) (by omega) V cA χ' m hm
  obtain ⟨hA1, hA2, -⟩ := FUSSRAY.unitProof_FUSSRAY _ V _ cA iA χ' m hm
  obtain ⟨hB1, hB2, -⟩ := FUSSRAY.unitProof_FUSSRAY _ W _ cB iB χ m hm
  have hoB : χ.order = 2 * r + 2 := FOLDB.order_B cA χ
  have hoA : (χ').order = 2 * r + 2 := by rw [order_A cA χ' hA]
  have ho : (χ').order = χ.order := by rw [hoA, hoB]
  obtain ⟨gt, hgt⟩ := exists_gt cA χ
  let T₀ : FussVtx (Fin (2*r+1)) → FussVtx (Fin (2*r+1)) := fun v => (fuR χ' m)^[m * (r + 1) + 1] (fuAct cA gt v)
  let T : Cop Bool (FussVtx (Fin (2*r+1))) → Cop Bool (FussVtx (Fin (2*r+1))) := lft fun _ => T₀
  let τ : (VA × VA) →ₗ[ℝ] (VA × VA) := (ta r).prodMap (ta r)
  let Λ := (io r).prodMap (io r)
  let rA : Cop Bool (FussVtx (Fin (2*r+1))) → VA × VA := fun a => ray χ' m a.cp a.vx
  let rB : Cop Bool (FussVtx (Fin (r+1))) → (Fin (r+1) →₀ ℝ) × (Fin (r+1) →₀ ℝ) := fun a => ray χ m a.cp a.vx
  let V₀ : Finset (Cop Bool (FussVtx (Fin (r+1)))) := (Finset.univ ×ˢ verts (cpfL cB χ m)).image fun p => ⟨p.1, p.2⟩
  have hV₀ : ∀ a : Cop Bool (FussVtx (Fin (r+1))), a ∈ V₀ ↔ a.vx ∈ verts (cpfL cB χ m) := by
    intro a
    constructor
    · intro h; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h; exact (Finset.mem_product.1 hp).2
    · intro h; exact Finset.mem_image.2 ⟨(a.cp, a.vx), Finset.mem_product.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hsv : ∀ {a : Cop Bool (FussVtx (Fin (2*r+1)))}, {a} ∈ Ψ ↔ a.vx ∈ verts (cpfL cA χ' m) := by
    intro a
    rw [F16.RkTable.tbl_mem_verts (cpfL cA χ' m) a.vx, ← hcopy a.cp, Finset.image_singleton]
  have hτrot : ∀ θ z, τ (rotL _ θ z) = rotL _ θ (τ z) := fun θ z => prod_rot (ta r) θ z
  have hΛrot : ∀ θ z, Λ (rotL _ θ z) = rotL _ θ (Λ z) := fun θ z => prod_rot (io r) θ z
  have hττ : ∀ x, τ (τ x) = x := fun x => Prod.ext (ta_ta _) (ta_ta _)
  -- the symmetry on the vertices
  have hT₀ : ∀ v ∈ verts (cpfL cA χ' m), T₀ v ∈ verts (cpfL cA χ' m) ∧ ∀ b, ray χ' m b (T₀ v) = τ (ray χ' m b v) := by
    intro v hv
    obtain ⟨h1, h2⟩ := (hA1 v hv).1 gt
    obtain ⟨h3, h4⟩ := ray_iter cA iA χ' hm h1 (m * (r + 1) + 1)
    refine ⟨h3, fun b => ?_⟩
    change ray χ' m b ((fuR χ' m)^[m * (r + 1) + 1] (fuAct cA gt v)) = _
    rw [h4 b, h2 b]
    have e : -(2 * ((m * (r + 1) + 1 : ℕ) : ℝ) * (Real.pi / ((m : ℝ) * ((χ').order : ℝ) + 2))) = -Real.pi := by
      rw [hoA]; push_cast; field_simp; try ring
    rw [e, rotL_apply]
    change (Real.cos (-Real.pi) • ρA gt _ - Real.sin (-Real.pi) • ρA gt _, Real.sin (-Real.pi) • ρA gt _ + Real.cos (-Real.pi) • ρA gt _) = (ta r _, ta r _)
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi, hgt, hgt]
    simp
  have hAinj : ∀ v ∈ verts (cpfL cA χ' m), ∀ v' ∈ verts (cpfL cA χ' m), ∀ b, ray χ' m b v = ray χ' m b v' → v = v' := fun v hv v' hv' b h =>
    ((hA2 v hv b).2 v' hv' b 1 one_pos (by rw [one_smul]; exact h)).2
  have hinv : ∀ v ∈ verts (cpfL cA χ' m), T₀ (T₀ v) = v := fun v hv =>
    hAinj _ (hT₀ _ (hT₀ v hv).1).1 _ hv false (by rw [(hT₀ _ (hT₀ v hv).1).2, (hT₀ v hv).2, hττ])
  have hTU : ∀ x, IsPl χ' x → ∀ g : V, T₀ (UA x (ρA g (lv χ' x))) = UA (x.1, tw r x.2) (ta r (ρA g (lv χ' x))) := by
    intro x hx g
    obtain ⟨g', hg'⟩ := ta_pt cA χ x g
    have h1 := hUA.vert x hx g
    have h2 := hUA.vert _ (pl_tw cA χ hx) g'
    rw [hg']
    refine hAinj _ (hT₀ _ h1.1).1 _ h2.1 false ?_
    rw [(hT₀ _ h1.1).2, h1.2, h2.2, hτrot, ← hg']
    congr 1
    try exact Prod.ext rfl (map_zero _)
  have hTc : ∀ c ∈ Ψ, c.image T ∈ Ψ := by
    have hit : ∀ j : ℕ, ∀ c ∈ Ψ, c.image (lft fun _ : Bool => (fuR χ' m)^[j]) ∈ Ψ := by
      intro j
      induction j with
      | zero => intro c hc; have : c.image (lft fun _ : Bool => (fuR χ' m)^[0]) = c := by { conv_rhs => rw [← Finset.image_id (s := c)]
                                                                                            exact Finset.image_congr fun a _ => rfl }
                rw [this]; exact hc
      | succ j ih =>
        intro c hc
        have := hR _ (ih c hc)
        rw [Finset.image_image] at this
        refine (congrArg (· ∈ Ψ) (Finset.image_congr fun a _ => ?_)).mp this
        change (⟨a.cp, fuR χ' m ((fuR χ' m)^[j] a.vx)⟩ : Cop Bool _) = ⟨a.cp, (fuR χ' m)^[j + 1] a.vx⟩
        rw [Function.iterate_succ_apply']
    intro c hc
    have := hit (m * (r + 1) + 1) _ (hW gt c hc)
    rw [Finset.image_image] at this
    exact this
  have hpair : ∀ b v, ({⟨b, v⟩, T ⟨b, v⟩} : Finset (Cop Bool (FussVtx (Fin (2*r+1))))) = ({v, T₀ v} : Finset _).image (Cop.mk b) := by
    intro b v; rw [Finset.image_insert, Finset.image_singleton]; rfl
  have hpl : ∀ {x : ℤ × Fin (2*r+1)}, IsPl χ' x ↔ IsPl χ (x.1, fn r x.2) := Iff.rfl
  -- a face downstairs and the face over it
  have hup : ∀ {s : ℤ} {C : Finset (ℤ × Fin (r+1))}, Cmp χ m s C → ∀ w' : V, (Li C).image (fun x => UA x (ρA w' (lv χ' x))) ∈ cpfL cA χ' m := fun {s C} hC w' =>
    (hUA.face s _).2 ⟨Li C, w', (cmp_fold cA χ fun x => mem_Li).1 hC, rfl⟩
  have hTx : ∀ x, IsPl χ' x → ∀ {w : W} {w' : V}, Ov cB cA w w' → T₀ (UA x (ρA w' (lv χ' x))) = UA (x.1, tw r x.2) (ρA w' (lv χ' (x.1, tw r x.2))) := by
    intro x hx w w' h
    rw [hTU x hx, h.2, ta_lv]
  have hM1 : ∀ x, IsPl χ' x → ∀ {w : W} {w' : V}, Ov cB cA w w' → ∀ b : Bool,
      ({⟨b, UA x (ρA w' (lv χ' x))⟩, T ⟨b, UA x (ρA w' (lv χ' x))⟩} : Finset _) ∈ Ψ ∧
      (⟨b, UB (x.1, fn r x.2) (ρB w (lv χ (x.1, fn r x.2)))⟩ : Cop Bool _) ∈ V₀ ∧
      ∃ c : ℝ, 0 < c ∧ rA ⟨b, UA x (ρA w' (lv χ' x))⟩ + τ (rA ⟨b, UA x (ρA w' (lv χ' x))⟩) = c • Λ (rB ⟨b, UB (x.1, fn r x.2) (ρB w (lv χ (x.1, fn r x.2)))⟩) := by
    intro x hx w w' h b
    have h1 := hUA.vert x hx w'
    have h2 := hUB.vert (x.1, fn r x.2) (hpl.1 hx) w
    refine ⟨?_, (hV₀ _).2 h2.1, ?_⟩
    · rw [hpair, hcopy]
      have hC : Cmp χ m x.1 {(x.1, fn r x.2)} := by
        refine ⟨fun y hy => ?_, fun y hy z hz hyz => ?_⟩
        · rw [Finset.mem_singleton.1 hy]
          refine ⟨hpl.1 hx, le_refl _, ?_⟩
          have : (0 : ℤ) ≤ (m : ℤ) * χ.order := by positivity
          dsimp only; linarith
        · exact absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hz).symm) hyz
      have h3 := hup hC w'
      have e : Li {(x.1, fn r x.2)} = {x, (x.1, tw r x.2)} := by
        ext y
        rw [mem_Li, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          have e1 := (Prod.mk.inj h).1
          rcases fn_two (Prod.mk.inj h).2 with e2 | e2
          · exact Or.inl (Prod.ext e1 e2)
          · exact Or.inr (Prod.ext e1 e2)
        · rintro (rfl | rfl)
          · rfl
          · simp only [fn_tw]
      rw [e, Finset.image_insert, Finset.image_singleton] at h3
      rw [hTx x hx h]; exact h3
    · obtain ⟨c, hc, e⟩ := two_lv cA χ x
      refine ⟨c, hc, ?_⟩
      change ray χ' m b _ + τ (ray χ' m b _) = c • Λ (ray χ m b _)
      rw [h1.2, h2.2, hτrot, hΛrot, ← map_add, ← map_smul, ho]
      congr 1
      refine Prod.ext ?_ ?_
      · change ρA w' (lv χ' x) + ta r (ρA w' (lv χ' x)) = c • io r (ρB w (lv χ (x.1, fn r x.2)))
        rw [h.1, h.2, ta_lv, ← map_add, e, map_smul]
      · change (0 : VA) + ta r 0 = c • io r 0
        simp
  -- a symmetric face upstairs
  have hkey : ∀ {f : Finset (FussVtx (Fin (2*r+1)))}, f ∈ cpfL cA χ' m → (∀ v ∈ f, T₀ v ∈ f) →
      ∃ (C : Finset (ℤ × Fin (r+1))) (w : W) (w' : V), Ov cB cA w w' ∧ Cmp χ m 0 C ∧ f = (Li C).image fun x => UA x (ρA w' (lv χ' x)) := by
    intro f hf h
    exact key cA χ hUA hf fun x hx g hg => by rw [← hTU x hx]; exact h _ hg
  have hBonto : ∀ v ∈ verts (cpfL cB χ m), ∃ (x : ℤ × Fin (2*r+1)) (w : W) (w' : V), IsPl χ' x ∧ Ov cB cA w w' ∧ v = UB (x.1, fn r x.2) (ρB w (lv χ (x.1, fn r x.2))) := by
    intro v hv
    obtain ⟨y, w, hy, e⟩ := hUB.onto v hv
    obtain ⟨w', hw'⟩ := lift_ov (cB := cB) cA w
    refine ⟨(y.1, lo r y.2), w, w', ?_, hw', ?_⟩
    · rw [hpl]; dsimp only; rw [fn_lo]; exact hy
    · dsimp only; rw [fn_lo]; exact e
  have D : FoldData rA Ψ T τ Λ rB V₀ := by
    refine ⟨hF, fun a ha => (hT₀ _ (hsv.1 ha)).2 a.cp, hTc, fun a ha => ?_, hττ, ?_, ?_, fun y => Prod.ext (ta_io _) (ta_io _), ?_, ?_, ?_⟩
    · change (⟨a.cp, T₀ (T₀ a.vx)⟩ : Cop Bool _) = a
      rw [hinv _ (hsv.1 ha)]
    · exact fun x y h => Prod.ext (io_inj (congrArg Prod.fst h)) (io_inj (congrArg Prod.snd h))
    · intro x h
      obtain ⟨u, hu⟩ := io_range (r := r) (congrArg Prod.fst h)
      obtain ⟨u', hu'⟩ := io_range (r := r) (congrArg Prod.snd h)
      exact ⟨(u, u'), Prod.ext hu hu'⟩
    · rintro ⟨b, v⟩ ha ⟨b', v'⟩ ha' c hc h
      obtain ⟨e1, e2⟩ := (hB2 v ((hV₀ _).1 ha) b).2 v' ((hV₀ _).1 ha') b' c hc h
      rw [e1, e2]
    · rintro ⟨b, v⟩ ha
      obtain ⟨x, w, w', hx, how, e⟩ := hBonto v ((hV₀ _).1 ha)
      obtain ⟨g1, -, g3⟩ := hM1 x hx how b
      exact ⟨_, g1, by rw [e]; exact g3⟩
    · rintro ⟨b, v⟩ h
      have hv : v ∈ verts (cpfL cA χ' m) := hsv.1 (hF.1.2 _ h {⟨b, v⟩} (by simp))
      rw [hpair, hcopy] at h
      obtain ⟨C, w, w', how, hC, e⟩ := hkey h (by
        intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · simp
        · rw [Finset.mem_singleton.1 hu, hinv v hv]; simp)
      have h1 : v ∈ (Li C).image fun x => UA x (ρA w' (lv χ' x)) := by rw [← e]; simp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨-, g2, g3⟩ := hM1 x (hpl.2 (hC.1 _ (mem_Li.1 hx)).1) how b
      exact ⟨_, g2, g3⟩
  have hoL : (m : ℝ) * ((χ').order : ℝ) + 2 = (m : ℝ) * (χ.order : ℝ) + 2 := by rw [ho]
  refine ⟨FB rA Ψ T τ Λ rB V₀, ⟨D.complete, fun b s => ?_, fun w => ?_, ?_⟩, ?_, ?_⟩
  · -- the copies
    have hAt : ∀ x, IsPl χ' x → ∀ {w : W} {w' : V}, Ov cB cA w w' → At rA Ψ T τ Λ rB ⟨b, UB (x.1, fn r x.2) (ρB w (lv χ (x.1, fn r x.2)))⟩ =
        ({UA x (ρA w' (lv χ' x)), UA (x.1, tw r x.2) (ρA w' (lv χ' (x.1, tw r x.2)))} : Finset _).image (Cop.mk b) := by
      intro x hx w w' how
      obtain ⟨g1, -, g3⟩ := hM1 x hx how b
      rw [D.At_eq g1 g3, hpair, hTx x hx how]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := mem_FB.1 h
      have hs : ∀ v ∈ s, v ∈ verts (cpfL cB χ m) := fun v hv => (hV₀ ⟨b, v⟩).1 (h1 (Finset.mem_image_of_mem _ hv))
      -- the face over `s`, in one copy
      let f := s.biUnion fun v => (At rA Ψ T τ Λ rB ⟨b, v⟩).image Cop.vx
      have hcp : ∀ v ∈ s, ∀ a ∈ At rA Ψ T τ Λ rB ⟨b, v⟩, a.cp = b := by
        intro v hv a ha
        obtain ⟨x, w, w', hx, how, e⟩ := hBonto v (hs v hv)
        rw [e, hAt x hx how] at ha
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
        rfl
      have hf : f.image (Cop.mk b) = (s.image (Cop.mk b)).biUnion (At rA Ψ T τ Λ rB) := by
        ext a
        simp only [f, Finset.mem_image, Finset.mem_biUnion]
        constructor
        · rintro ⟨u, ⟨v, hv, a', ha', rfl⟩, rfl⟩
          refine ⟨⟨b, v⟩, ⟨v, hv, rfl⟩, ?_⟩
          have : (⟨b, a'.vx⟩ : Cop Bool _) = a' := by rw [← hcp v hv a' ha']
          rw [this]; exact ha'
        · rintro ⟨_, ⟨v, hv, rfl⟩, ha⟩
          exact ⟨a.vx, ⟨v, hv, a, ha, rfl⟩, by rw [← hcp v hv a ha]⟩
      rw [← hf, hcopy] at h2
      have hfT : ∀ u ∈ f, T₀ u ∈ f := by
        intro u hu
        obtain ⟨v, hv, hu'⟩ := Finset.mem_biUnion.1 hu
        refine Finset.mem_biUnion.2 ⟨v, hv, ?_⟩
        obtain ⟨x, w, w', hx, how, e⟩ := hBonto v (hs v hv)
        have hvx := (hUA.vert x hx w').1
        rw [e, hAt x hx how, Finset.image_image] at hu' ⊢
        rw [← hTx x hx how] at hu' ⊢
        obtain ⟨u', hu'', rfl⟩ := Finset.mem_image.1 hu'
        refine Finset.mem_image.2 ⟨T₀ u', ?_, rfl⟩
        rcases Finset.mem_insert.1 hu'' with rfl | h
        · simp
        · rw [Finset.mem_singleton.1 h, hinv _ hvx]; simp
      obtain ⟨C, w, w', how, hC, e⟩ := hkey h2 hfT
      -- a point of the face and the vertex under it
      have hdown : ∀ v ∈ s, ∀ x ∈ Li C, (⟨b, UA x (ρA w' (lv χ' x))⟩ : Cop Bool _) ∈ At rA Ψ T τ Λ rB ⟨b, v⟩ → v = UB (x.1, fn r x.2) (ρB w (lv χ (x.1, fn r x.2))) := by
        intro v hv x hx h
        obtain ⟨-, -, c, hc, e1⟩ := mem_At.1 h
        obtain ⟨-, g2, c', hc', e2⟩ := hM1 x (hpl.2 (hC.1 _ (mem_Li.1 hx)).1) how b
        have := D.sep' (h1 (Finset.mem_image_of_mem _ hv)) g2 hc hc' (e1.symm.trans e2)
        exact congrArg Cop.vx this
      refine (hUB.face 0 s).2 ⟨C, w, hC, ?_⟩
      ext v
      constructor
      · intro hv
        obtain ⟨a₀, g1, g2⟩ := D.ex ⟨b, v⟩ (h1 (Finset.mem_image_of_mem _ hv))
        have g3 : a₀ ∈ At rA Ψ T τ Λ rB ⟨b, v⟩ := by rw [D.At_eq g1 g2]; simp
        have g4 : a₀.vx ∈ f := Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_image_of_mem _ g3⟩
        rw [e] at g4
        obtain ⟨x, hx, ex⟩ := Finset.mem_image.1 g4
        have g5 : (⟨b, UA x (ρA w' (lv χ' x))⟩ : Cop Bool _) = a₀ := by (try dsimp only at ex); rw [ex, ← hcp v hv a₀ g3]
        exact Finset.mem_image.2 ⟨(x.1, fn r x.2), mem_Li.1 hx, (hdown v hv x hx (by rw [g5]; exact g3)).symm⟩
      · intro hv
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
        have hx : (y.1, lo r y.2) ∈ Li C := by rw [mem_Li]; dsimp only; rw [fn_lo]; exact hy
        have g4 : UA (y.1, lo r y.2) (ρA w' (lv χ' (y.1, lo r y.2))) ∈ f := by rw [e]; exact Finset.mem_image_of_mem (fun x => UA x (ρA w' (lv χ' x))) hx
        obtain ⟨v, hv, h3⟩ := Finset.mem_biUnion.1 g4
        obtain ⟨a, ha, h4⟩ := Finset.mem_image.1 h3
        have g5 : (⟨b, UA (y.1, lo r y.2) (ρA w' (lv χ' (y.1, lo r y.2)))⟩ : Cop Bool _) = a := by rw [← h4, ← hcp v hv a ha]
        have := hdown v hv _ hx (by rw [g5]; exact ha)
        dsimp only at this
        rw [fn_lo] at this
        rw [← this]; exact hv
    · intro h
      obtain ⟨C, w, hC, rfl⟩ := (hUB.face 0 s).1 h
      obtain ⟨w', how⟩ := lift_ov (cB := cB) cA w
      have hpx : ∀ y ∈ C, IsPl χ' (y.1, lo r y.2) := fun y hy => by rw [hpl]; dsimp only; rw [fn_lo]; exact (hC.1 y hy).1
      refine mem_FB.2 ⟨fun a ha => ?_, ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
        exact (hV₀ _).2 (hUB.vert y (hC.1 y hy).1 w).1
      · have e : ((C.image fun x => UB x (ρB w (lv χ x))).image (Cop.mk b)).biUnion (At rA Ψ T τ Λ rB) = ((Li C).image fun x => UA x (ρA w' (lv χ' x))).image (Cop.mk b) := by
          rw [Finset.image_biUnion, Finset.image_biUnion]
          ext a
          rw [Finset.mem_biUnion]
          constructor
          · rintro ⟨y, hy, ha⟩
            have h3 := hAt (y.1, lo r y.2) (hpx y hy) how
            simp only [fn_lo] at h3
            rw [h3] at ha
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
            refine Finset.mem_image_of_mem _ ?_
            rcases Finset.mem_insert.1 hu with rfl | hu
            · exact Finset.mem_image_of_mem (fun x => UA x (ρA w' (lv χ' x))) (by rw [mem_Li]; dsimp only; rw [fn_lo]; exact hy)
            · rw [Finset.mem_singleton.1 hu]
              exact Finset.mem_image_of_mem (fun x => UA x (ρA w' (lv χ' x))) (by rw [mem_Li]; dsimp only; rw [fn_tw, fn_lo]; exact hy)
          · intro ha
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
            have hx' := mem_Li.1 hx
            refine ⟨_, hx', ?_⟩
            rw [hAt x (hpl.2 (hC.1 _ hx').1) how]
            exact Finset.mem_image_of_mem _ (by simp)
        rw [e, hcopy]
        exact hup hC w'
  · obtain ⟨w', how⟩ := lift_ov (cB := cB) cA w
    refine D.sym _ (lft fun _ => fuAct cA w') (wL cA w') (fun a ha => (hV₀ _).2 ((hB1 _ ((hV₀ a).1 ha)).1 w).1) (hW w') (fun a ha => ((hA1 _ (hsv.1 ha)).1 w').2 a.cp)
      (fun x => Prod.ext (how.2 _).symm (how.2 _).symm) fun a ha => ?_
    change _ = Λ (ray χ m a.cp (fuAct cB w a.vx))
    rw [((hB1 _ ((hV₀ a).1 ha)).1 w).2 a.cp]
    exact Prod.ext (how.1 _).symm (how.1 _).symm
  · refine D.sym _ (lft fun _ => fuR χ' m) (rotL _ (-(2 * ((1 : ℕ) : ℝ) * (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))))) (fun a ha => (hV₀ _).2 (hB1 _ ((hV₀ a).1 ha)).2.1) hR
      (fun a ha => ?_) (fun x => (hτrot _ x).symm) fun a ha => ?_
    · rw [← hoL]; exact (ray_iter cA iA χ' hm (hsv.1 ha) 1).2 a.cp
    · rw [← hΛrot]; exact congrArg Λ ((ray_iter cB iB χ hm ((hV₀ a).1 ha) 1).2 a.cp).symm
  · have hcc : ∀ x : VA × VA, ((LinearMap.id).prodMap (-LinearMap.id) : (VA × VA) →ₗ[ℝ] (VA × VA)) (τ x) = τ (((LinearMap.id).prodMap (-LinearMap.id) : (VA × VA) →ₗ[ℝ] (VA × VA)) x) := by
      intro x
      change (ta r x.1, -ta r x.2) = (ta r x.1, ta r (-x.2))
      rw [map_neg]
    refine D.sym _ (lft (S12 χ' m)) ((LinearMap.id).prodMap (-LinearMap.id)) (fun a ha => (hV₀ _).2 ?_) hC (fun a ha => ?_) hcc fun a ha => ?_
    · obtain ⟨b, v⟩ := a
      have hv := (hV₀ _).1 ha
      cases b
      · exact (ray_iter cB iB χ hm (hB1 v hv).2.2.1 _).1
      · exact (ray_iter cB iB χ hm (hB1 v hv).2.2.1 _).1
    · obtain ⟨b, v⟩ := a
      obtain ⟨-, -, -, -, -, r1, r2⟩ := hA1 v (hsv.1 ha)
      cases b
      · exact r1.symm
      · exact r2.symm
    · obtain ⟨b, v⟩ := a
      obtain ⟨-, -, -, -, -, r1, r2⟩ := hB1 v ((hV₀ _).1 ha)
      have e : ∀ z : (Fin (r+1) →₀ ℝ) × (Fin (r+1) →₀ ℝ), ((LinearMap.id).prodMap (-LinearMap.id) : (VA × VA) →ₗ[ℝ] (VA × VA)) (Λ z) = Λ (cj z) := by
        intro z
        change (io r z.1, -io r z.2) = (io r z.1, io r (-z.2))
        rw [map_neg]
      rw [e]
      cases b
      · exact congrArg Λ r1
      · exact congrArg Λ r2
  · refine D.sym _ (FUSSA1.zt χ' m) (rotL _ (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) (fun a ha => (hV₀ _).2 (zt_ray cB iB χ hm a ((hV₀ a).1 ha)).1) hZ (fun a ha => ?_)
      (fun x => (hτrot _ x).symm) fun a ha => ?_
    · rw [← hoL]; exact (zt_ray cA iA χ' hm a (hsv.1 ha)).2
    · rw [← hΛrot]; exact congrArg Λ (zt_ray cB iB χ hm a ((hV₀ a).1 ha)).2.symm

end Main

/-- No hypothesis. -/
def FUSSFANB : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∀ a : Cop Bool (FussVtx (Fin n)), a.vx ∈ verts (cpfL cs χ m) →
      ray χ m (FUSSA1.zt χ m a).cp (FUSSA1.zt χ m a).vx = rotL (Fin n) (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m a.cp a.vx)) ∧
    ∃ Φ, IsFussFan cs χ m Φ ∧ ConjInv χ m Φ ∧ ∀ c ∈ Φ, c.image (FUSSA1.zt χ m) ∈ Φ

theorem fussFanB : FUSSFANB := by
  intro n hn W _ _ cs χ m hm
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  let cA : CoxeterSystem (CoxeterMatrix.A (2*r+1)) (CoxeterMatrix.A (2*r+1)).Group := (CoxeterMatrix.A (2*r+1)).toCoxeterSystem
  have : Finite (CoxeterMatrix.A (2*r+1)).Group := finite_A cA
  exact ⟨fun a ha => (zt_ray cs (FOLDB.irrB r) χ hm a ha).2, fan_B_aux cA χ hm⟩

end FUSSFIX

/-! # The orbit complexes of the Fuss complexes of type B -/

namespace FUSSFIX

open F1 F16 F74 F18 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/--
(1) For every `D ⊆ W`, with `Y` its fixed space, and every set `H` of pairs `(j, w)`, the orbit complex of the maps `R^j w` on the part of `CPF^(m)(B_n)` over `Y` is pure and
Cohen-Macaulay over `ℤ`, of dimension `s - 1`, `2s` the real dimension of the space of the `z ∈ Y ⊗ ℂ` with `w z = exp(2πi j/L) z` for all `(j, w) ∈ H`.
(2) For every `D` and `w` the orbit complexes of `S₁ w` and `S₂ w` over `Y` are dual: `H̃_i(K₁) ≅ H̃^(d-2-i)(K₂)`. -/
def FUSSORBB : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∀ (D : Set W) (H : Set (ℕ × W)),
      IsPure (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) ∧ IsCM (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) ∧
        2 * (dim (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) + 1) = (Module.finrank ℝ (eigS χ m (fixSet cs D) H) : ℤ)) ∧
    (∀ (D : Set W) (w : W),
      let Y := fixSet cs D
      let g := F16.CoxeterSystem.geometricRepresentation cs w
      let d := Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g - 1)) + Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g + 1))
      ∀ i : ℤ, Nonempty (homology (orbitS (cpfmOn cs χ m Y) {fun v => S12 χ m false (fuAct cs w v)}) i ≃ₗ[ℤ]
        cohomology (orbitS (cpfmOn cs χ m Y) {fun v => S12 χ m true (fuAct cs w v)}) ((d : ℤ) - 2 - i)))

theorem fussOrbB : FUSSORBB := by
  intro n hn W _ _ cs χ m hm
  obtain ⟨-, Φ, h1, h2, -⟩ := fussFanB n hn W cs χ m hm
  have irr : IsIrreducible (CoxeterMatrix.B n) := by obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩; exact FOLDB.irrB r
  exact ⟨fun D H => FUSSRED.unitProof_FUSSRED.1 (Fin n) W (CoxeterMatrix.B n) cs irr χ m hm Φ h1 D H,
    fun D w => (FUSSRED.unitProof_FUSSRED.2.1 (Fin n) W (CoxeterMatrix.B n) cs irr χ m hm Φ h1 h2 D w).1⟩

end FUSSFIX
