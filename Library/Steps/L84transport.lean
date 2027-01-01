/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shfin
public import Library.Steps.Brg
public import Library.Steps.P6kconj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L84T

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

structure TransportDatum [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (Y : Finset (Finset (CPFVtx B))) where
  /-- The vertex map from `Y` to `cpf cs χ`. -/
  A : CPFVtx B → CPFVtx B
  /-- The vertex map from `cpf cs χ` to `Y`. -/
  A' : CPFVtx B → CPFVtx B
  /-- `Y` is a simplicial complex (it contains the empty face and is closed under subsets). -/
  isComplex : IsComplex Y
  /-- `A' (A v) = v` for each vertex `v` of a face of `Y`. -/
  left : ∀ s ∈ Y, ∀ v ∈ s, A' (A v) = v
  /-- `A (A' v) = v` for each vertex `v` of a face of `cpf cs χ`. -/
  right : ∀ t ∈ cpf cs χ, ∀ v ∈ t, A (A' v) = v
  /-- The faces of `cpf cs χ` are exactly the images `A(s)` of the faces `s` of `Y`. -/
  onto : cpf cs χ = Y.image (Finset.image A)
  /-- `W` maps faces of `Y` to faces of `Y`. -/
  stable : ∀ (u : W), ∀ s ∈ Y, s.image (act cs u) ∈ Y
  /-- `A (u . v) = u . A v` for each vertex `v` of a face of `Y`. -/
  equiv : ∀ (u : W), ∀ s ∈ Y, ∀ v ∈ s, A (act cs u v) = act cs u (A v)

/-- `Fx χ F` maps vertices of `cpf cs χ` to vertices of `cpf cs χ`, for `F = S` and `F = SR`. -/
def FxPreserves [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ F : Refl, ∀ v : CPFVtx B, ({v} : Finset (CPFVtx B)) ∈ cpf cs χ →
    ({Fx χ F v} : Finset (CPFVtx B)) ∈ cpf cs χ

theorem fxPreserves [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    FxPreserves cs χ := by
  have hS : ∀ v : CPFVtx B, ({v} : Finset (CPFVtx B)) ∈ cpf cs χ →
      ({Sx χ v} : Finset (CPFVtx B)) ∈ cpf cs χ := by
    intro v hv
    have ha := ((F16.singleton_mem_cpf cs χ v).1 hv).1
    exact (F16.singleton_mem_cpf cs χ _).2 ⟨F44.Bridge.sphi_mem_aPos cs χ ha, _, rfl⟩
  have hR : ∀ v : CPFVtx B, ({v} : Finset (CPFVtx B)) ∈ cpf cs χ →
      ({Rx χ v} : Finset (CPFVtx B)) ∈ cpf cs χ := by
    intro v hv
    have ha := ((F16.singleton_mem_cpf cs χ v).1 hv).1
    exact (F16.singleton_mem_cpf cs χ _).2 ⟨(F49.BaseApi.tau_aPos16 cs χ).2.1 ha, _, rfl⟩
  intro F v hv
  cases F with
  | S => exact hS v hv
  | SR => exact hS _ (hR v hv)

variable [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {Y : Finset (Finset (CPFVtx B))}

/-- The transported reflection `F_c = A' ∘ F ∘ A`. -/
noncomputable def Fc (D : TransportDatum cs χ Y) (F : Refl) : CPFVtx B → CPFVtx B :=
  fun v => D.A' (Fx χ F (D.A v))

/-- `T_c = F_c after w`.  Its orbit complex `orbitC Y (Tc D F w)` is `K_c(F_c, w)`. -/
noncomputable def Tc (D : TransportDatum cs χ Y) (F : Refl) (w : W) : CPFVtx B → CPFVtx B :=
  fun v => Fc D F (act cs w v)

namespace TransportDatum

theorem sing (D : TransportDatum cs χ Y) {s : Finset (CPFVtx B)} (hs : s ∈ Y) {v : CPFVtx B} (hv : v ∈ s) :
    ({v} : Finset (CPFVtx B)) ∈ Y :=
  D.isComplex.2 s hs _ (Finset.singleton_subset_iff.2 hv)

theorem image_mem (D : TransportDatum cs χ Y) {s : Finset (CPFVtx B)} (hs : s ∈ Y) :
    s.image D.A ∈ cpf cs χ := by
  rw [D.onto]
  exact Finset.mem_image_of_mem _ hs

theorem back (D : TransportDatum cs χ Y) {t : Finset (CPFVtx B)} (ht : t ∈ cpf cs χ) :
    t.image D.A' ∈ Y := by
  rw [D.onto] at ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
  have e : (s.image D.A).image D.A' = s := by
    rw [Finset.image_image]
    calc s.image (D.A' ∘ D.A) = s.image id := Finset.image_congr (fun v hv => D.left s hs v hv)
      _ = s := Finset.image_id
  rw [e]
  exact hs

/-- `F (A (w . v))` is a vertex of `cpf`, for `v` a vertex of `Y`. -/
theorem Fx_vertex (D : TransportDatum cs χ Y) (F : Refl) (w : W) {s : Finset (CPFVtx B)} (hs : s ∈ Y)
    {v : CPFVtx B} (hv : v ∈ s) : ({Fx χ F (D.A (act cs w v))} : Finset (CPFVtx B)) ∈ cpf cs χ :=
  fxPreserves cs χ F _ ((F16.cpf_isComplex cs χ).2 _ (D.image_mem (D.stable w s hs)) _
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv))))

/-- `T_c` maps vertices of `Y` to vertices of `Y`. -/
theorem Tc_vertex (D : TransportDatum cs χ Y) (F : Refl) (w : W) {s : Finset (CPFVtx B)} (hs : s ∈ Y)
    {v : CPFVtx B} (hv : v ∈ s) : ({Tc D F w v} : Finset (CPFVtx B)) ∈ Y := by
  have h := D.back (D.Fx_vertex F w hs hv)
  rwa [Finset.image_singleton] at h

theorem injOn (D : TransportDatum cs χ Y) :
    Set.InjOn D.A {v : CPFVtx B | ({v} : Finset (CPFVtx B)) ∈ Y} := by
  intro v hv v' hv' h
  rw [← D.left _ hv v (Finset.mem_singleton_self v), h, D.left _ hv' v' (Finset.mem_singleton_self v')]

end TransportDatum

/-- `F (w . A v) = A (T_c v)`. -/
theorem square (D : TransportDatum cs χ Y) (F : Refl) (w : W) :
    ∀ s ∈ Y, ∀ v ∈ s, Tmap χ F w (D.A v) = D.A (Tc D F w v) := by
  intro s hs v hv
  change Fx χ F (act cs w (D.A v)) = D.A (D.A' (Fx χ F (D.A (act cs w v))))
  rw [D.right _ (D.Fx_vertex F w hs hv) _ (Finset.mem_singleton_self _), D.equiv w s hs v hv]

theorem orbitC_transport (D : TransportDatum cs χ Y) (F : Refl) (w : W) :
    Kfw cs χ F w = (orbitC Y (Tc D F w)).image (Finset.image (HXBRGAux.atomMap D.A)) := by
  unfold Kfw
  rw [D.onto]
  exact HXBRGAux.orbitC_image Y (Tc D F w) (Tmap χ F w) D.A {v | ({v} : Finset (CPFVtx B)) ∈ Y}
    (fun s hs v hv => D.sing hs hv) (fun s hs v hv => D.Tc_vertex F w hs hv) D.injOn (square D F w)

theorem atom_mem {V : Type*} [LinearOrder V] {Z : Finset (Finset V)} {T : V → V} {C : Finset (AtomOf V)}
    (hC : C ∈ orbitC Z T) {a : AtomOf V} (ha : a ∈ C) : a.val ∈ Z := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1 ha)
  exact (Finset.mem_filter.1 hs).1

theorem atomMap_left (D : TransportDatum cs χ Y) (T : CPFVtx B → CPFVtx B) :
    ∀ C ∈ orbitC Y T, ∀ a ∈ C, HXBRGAux.atomMap D.A' (HXBRGAux.atomMap D.A a) = a := by
  intro C hC a ha
  have e : (a.val.image D.A).image D.A' = a.val := by
    rw [Finset.image_image]
    calc a.val.image (D.A' ∘ D.A) = a.val.image id :=
          Finset.image_congr (fun v hv => D.left _ (atom_mem hC ha) v hv)
      _ = a.val := Finset.image_id
  exact congrArg AtomOf.mk e

theorem atomMap_right (D : TransportDatum cs χ Y) (F : Refl) (w : W) :
    ∀ C ∈ Kfw cs χ F w, ∀ a ∈ C, HXBRGAux.atomMap D.A (HXBRGAux.atomMap D.A' a) = a := by
  intro C hC a ha
  have e : (a.val.image D.A').image D.A = a.val := by
    rw [Finset.image_image]
    calc a.val.image (D.A ∘ D.A') = a.val.image id :=
          Finset.image_congr (fun v hv => D.right _ (atom_mem hC ha) v hv)
      _ = a.val := Finset.image_id
  exact congrArg AtomOf.mk e

/-- The image of `K(F, w)` under `U ↦ A'(U)` is `K_c(F_c, w)`. -/
theorem orbitC_back (D : TransportDatum cs χ Y) (F : Refl) (w : W) :
    (Kfw cs χ F w).image (Finset.image (HXBRGAux.atomMap D.A')) = orbitC Y (Tc D F w) := by
  rw [orbitC_transport D F w, Finset.image_image]
  calc (orbitC Y (Tc D F w)).image
        (Finset.image (HXBRGAux.atomMap D.A') ∘ Finset.image (HXBRGAux.atomMap D.A))
      = (orbitC Y (Tc D F w)).image id := by
        refine Finset.image_congr (fun C hC => ?_)
        change (C.image (HXBRGAux.atomMap D.A)).image (HXBRGAux.atomMap D.A') = C
        rw [Finset.image_image]
        calc C.image (HXBRGAux.atomMap D.A' ∘ HXBRGAux.atomMap D.A) = C.image id :=
              Finset.image_congr (fun a ha => atomMap_left D _ C hC a ha)
          _ = C := Finset.image_id
    _ = orbitC Y (Tc D F w) := Finset.image_id

theorem simpIso_transport (D : TransportDatum cs χ Y) (F : Refl) (w : W) :
    F16.SimpIso (orbitC Y (Tc D F w)) (Kfw cs χ F w) := by
  have hK := F16.orbitC_isComplex Y (Tc D F w) D.isComplex
  have hL := F16.Kfw_isComplex cs χ F w
  have hf : ∀ C ∈ orbitC Y (Tc D F w), C.image (HXBRGAux.atomMap D.A) ∈ Kfw cs χ F w := by
    intro C hC
    rw [orbitC_transport D F w]
    exact Finset.mem_image_of_mem _ hC
  have hg : ∀ C ∈ Kfw cs χ F w, C.image (HXBRGAux.atomMap D.A') ∈ orbitC Y (Tc D F w) := by
    intro C hC
    rw [← orbitC_back D F w]
    exact Finset.mem_image_of_mem _ hC
  have hl : ∀ a ∈ F16.verts (orbitC Y (Tc D F w)), HXBRGAux.atomMap D.A' (HXBRGAux.atomMap D.A a) = a :=
    fun a ha => atomMap_left D _ _ (Finset.mem_filter.1 ha).2 a (Finset.mem_singleton_self a)
  have hr : ∀ a ∈ F16.verts (Kfw cs χ F w), HXBRGAux.atomMap D.A (HXBRGAux.atomMap D.A' a) = a :=
    fun a ha => atomMap_right D F w _ (Finset.mem_filter.1 ha).2 a (Finset.mem_singleton_self a)
  refine F43.Shared.simpIso_of_vmap _ _ hK hL (HXBRGAux.atomMap D.A) (Set.InvOn.bijOn ⟨hl, hr⟩ ?_ ?_) ?_
  · intro a ha
    have h := hf _ (Finset.mem_filter.1 ha).2
    rw [Finset.image_singleton] at h
    exact (F18.JoinApi.mem_verts_iff _ _).2 h
  · intro a ha
    have h := hg _ (Finset.mem_filter.1 ha).2
    rw [Finset.image_singleton] at h
    exact (F18.JoinApi.mem_verts_iff _ _).2 h
  · intro C hC
    refine ⟨hf C, fun h => ?_⟩
    have e : (C.image (HXBRGAux.atomMap D.A)).image (HXBRGAux.atomMap D.A') = C := by
      rw [Finset.image_image]
      calc C.image (HXBRGAux.atomMap D.A' ∘ HXBRGAux.atomMap D.A) = C.image id :=
            Finset.image_congr (fun a ha => hl a (hC ha))
        _ = C := Finset.image_id
    rw [← e]
    exact hg _ h

theorem isCM_transport [DecidableEq B] (hirr : F16.IsIrreducible M) (D : TransportDatum cs χ Y) (F : Refl) (w : W) :
    IsCM (orbitC Y (Tc D F w)) ∧ SHL.Shellable (orbitC Y (Tc D F w)) := by
  obtain ⟨hSh, hCM⟩ := SHFIN.unitProof_SHFIN
  refine ⟨(F16.Glue.simpIso_isCM _ _ (simpIso_transport D F w)).2 (hCM B W M cs hirr χ F w), ?_⟩
  rw [← orbitC_back D F w]
  refine (HXREDJAux.shellable_image (HXBRGAux.atomMap D.A') _ ?_ (hSh B W M cs hirr χ F w)).1
  intro a ha b hb he
  obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨C', hC', hbC'⟩ := Finset.mem_biUnion.1 hb
  rw [← atomMap_right D F w C hC a haC, he, atomMap_right D F w C' hC' b hbC']

/--  Then the orbit complex of the first datum is the image of the orbit
complex of the second under `U ↦ ρ(U)`. -/
theorem orbitC_change (D₁ D₂ : TransportDatum cs χ Y) (ρ ρ' : CPFVtx B → CPFVtx B)
    (hρ : ∀ v, ρ (ρ' v) = v) (hρ' : ∀ v, ρ' (ρ v) = v)
    (hY : ∀ s : Finset (CPFVtx B), s.image ρ ∈ Y ↔ s ∈ Y)
    (hA : ∀ s ∈ Y, ∀ v ∈ s, D₂.A v = D₁.A (ρ v)) (F : Refl) (w : W) :
    orbitC Y (Tc D₁ F w) =
      (orbitC Y (Tc D₂ F w)).image (Finset.image (HXBRGAux.atomMap ρ)) := by
  refine HXP6KCONJAux.orbitC_conj Y (Tc D₂ F w) (Tc D₁ F w) ρ ρ' hρ hρ' hY ?_
  intro s hs v hv
  have hρs : s.image ρ ∈ Y := (hY s).2 hs
  have hρv : ρ v ∈ s.image ρ := Finset.mem_image_of_mem _ hv
  -- the vertices `T_c^(1) (ρ v)` and `ρ (T_c^(2) v)` of `Y` have the same image under `D₁.A`
  have h1 := D₁.Tc_vertex F w hρs hρv
  have h2 := D₂.Tc_vertex F w hs hv
  have h3 : ({ρ (Tc D₂ F w v)} : Finset (CPFVtx B)) ∈ Y := by
    have := (hY _).2 h2
    rwa [Finset.image_singleton] at this
  refine D₁.injOn h1 h3 ?_
  rw [← square D₁ F w _ hρs _ hρv, ← hA _ h2 _ (Finset.mem_singleton_self _), ← square D₂ F w s hs v hv,
    hA s hs v hv]

/-- The identity datum: `Y = cpf cs χ` with `A = A' = id`.  The structure `TransportDatum` is not empty. -/
def TransportDatum.refl (cs : CoxeterSystem M W) (χ : Bicolouring cs) : TransportDatum cs χ (cpf cs χ) where
  A := id
  A' := id
  isComplex := F16.cpf_isComplex cs χ
  left := fun _ _ _ _ => rfl
  right := fun _ _ _ _ => rfl
  onto := by
    have e : (Finset.image (id : CPFVtx B → CPFVtx B)) = id := funext fun s => Finset.image_id
    rw [e, Finset.image_id]
  stable := fun u s hs => F16.act_mem_cpf cs χ s hs u
  equiv := fun _ _ _ _ _ => rfl

/-- For the identity datum `T_c` is `F after w`, so its orbit complex is `K(F, w)` itself. -/
theorem Tc_refl (F : Refl) (w : W) :
    orbitC (cpf cs χ) (Tc (TransportDatum.refl cs χ) F w) = Kfw cs χ F w := rfl

end L84T
