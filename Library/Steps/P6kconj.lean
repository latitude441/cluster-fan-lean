/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6KCONJ

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `g` on an atom of `K(F, w)`: the image of its vertex set under `v ↦ g.v`. -/
noncomputable def atomAct (cs : CoxeterSystem M W) (g : W) (A : AtomOf (CPFVtx B)) : AtomOf (CPFVtx B) :=
  ⟨A.val.image (act cs g)⟩

/-- `K(F, g u g⁻¹) = g K(F, u)` for `F ∈ {S, SR}` and `g, u ∈ W`. -/
def UNIT_P6KCONJ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (F : Refl) (g u : W),
      Kfw cs χ F (g * u * g⁻¹) = (Kfw cs χ F u).image (fun s => s.image (atomAct cs g))

end P6KCONJ

namespace HXP6KCONJAux

open F1 F16 P6KCONJ Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Gen

variable {V : Type*} [LinearOrder V]

theorem image_eq_of_iff {α : Type*} [DecidableEq α] (X Y : Finset α) (f g : α → α)
    (hfg : ∀ x, f (g x) = x) (h : ∀ x, f x ∈ Y ↔ x ∈ X) : Y = X.image f := by
  ext y
  constructor
  · intro hy
    exact Finset.mem_image.2 ⟨g y, (h (g y)).1 (by rw [hfg]; exact hy), hfg y⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact (h x).2 hx

/-- Atoms of a conjugated vertex map are the images of the atoms. -/
theorem atoms_conj (Y : Finset (Finset V)) (T T' e e' : V → V)
    (he : ∀ v, e (e' v) = v) (he' : ∀ v, e' (e v) = v)
    (hY : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ s ∈ Y, ∀ v ∈ s, T' (e v) = e (T v)) :
    ∀ s : Finset V, s.image e ∈ atoms Y T' ↔ s ∈ atoms Y T := by
  have hinj : Function.Injective e := Function.LeftInverse.injective he'
  have himg : ∀ r t : Finset V, r.image e = t.image e ↔ r = t :=
    fun r t => (Finset.image_injective hinj).eq_iff
  have hsub : ∀ r t : Finset V, r.image e ⊆ t.image e ↔ r ⊆ t :=
    fun r t => Finset.image_subset_image_iff hinj
  have hne : ∀ r : Finset V, (r.image e).Nonempty ↔ r.Nonempty := fun r => Finset.image_nonempty
  have hTf : ∀ s ∈ Y, (s.image e).image T' = (s.image T).image e := by
    intro s hs
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr (fun v hv => hT s hs v hv)
  have hinv : ∀ r ∈ Y, ((r.image e).image T' = r.image e ↔ r.image T = r) := by
    intro r hr
    rw [hTf r hr]
    exact himg _ _
  have hsurj : ∀ t : Finset V, (t.image e').image e = t := by
    intro t
    rw [Finset.image_image]
    have hc : e ∘ e' = id := funext he
    rw [hc, Finset.image_id]
  intro s
  simp only [atoms, Finset.mem_filter]
  constructor
  · rintro ⟨hsY, hsne, hsT, hmin⟩
    have hY' : s ∈ Y := (hY s).1 hsY
    refine ⟨hY', (hne s).1 hsne, (hinv s hY').1 hsT, ?_⟩
    intro t ht hts htne htT
    exact (himg t s).1
      (hmin (t.image e) ((hY t).2 ht) ((hsub t s).2 hts) ((hne t).2 htne) ((hinv t ht).2 htT))
  · rintro ⟨hsY, hsne, hsT, hmin⟩
    refine ⟨(hY s).2 hsY, (hne s).2 hsne, (hinv s hsY).2 hsT, ?_⟩
    intro t ht hts htne htT
    obtain ⟨r, rfl⟩ : ∃ r : Finset V, r.image e = t := ⟨t.image e', hsurj t⟩
    have hrY : r ∈ Y := (hY r).1 ht
    exact (himg r s).2 (hmin r hrY ((hsub r s).1 hts) ((hne r).1 htne) ((hinv r hrY).1 htT))

/-- The orbit complex of a conjugated vertex map is the image of the orbit complex, atom by atom. -/
theorem orbitC_conj (Y : Finset (Finset V)) (T T' e e' : V → V)
    (he : ∀ v, e (e' v) = v) (he' : ∀ v, e' (e v) = v)
    (hY : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ s ∈ Y, ∀ v ∈ s, T' (e v) = e (T v)) :
    orbitC Y T' = (orbitC Y T).image
      (fun 𝒜 => 𝒜.image (fun A : AtomOf V => (⟨A.val.image e⟩ : AtomOf V))) := by
  have hat := atoms_conj Y T T' e e' he he' hY hT
  have hsurj : ∀ t : Finset V, (t.image e').image e = t := by
    intro t
    rw [Finset.image_image]
    have hc : e ∘ e' = id := funext he
    rw [hc, Finset.image_id]
  have hmemmap : ∀ (Z : Finset (Finset V)) (A : AtomOf V), A ∈ Z.map (AtomOf.emb V) ↔ A.val ∈ Z := by
    intro Z A
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro h
      exact ⟨A.val, h, rfl⟩
  apply image_eq_of_iff (orbitC Y T) (orbitC Y T')
    (fun 𝒜 => 𝒜.image (fun A : AtomOf V => (⟨A.val.image e⟩ : AtomOf V)))
    (fun 𝒜 => 𝒜.image (fun A : AtomOf V => (⟨A.val.image e'⟩ : AtomOf V)))
  · intro 𝒜
    rw [Finset.image_image]
    have hc : ((fun A : AtomOf V => (⟨A.val.image e⟩ : AtomOf V)) ∘
        (fun A : AtomOf V => (⟨A.val.image e'⟩ : AtomOf V))) = id := by
      funext A
      show (⟨(A.val.image e').image e⟩ : AtomOf V) = A
      rw [hsurj]
    rw [hc, Finset.image_id]
  · intro 𝒜
    unfold orbitC
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    have h1 : (𝒜.image (fun A : AtomOf V => (⟨A.val.image e⟩ : AtomOf V)) ⊆ (atoms Y T').map (AtomOf.emb V)) ↔
        𝒜 ⊆ (atoms Y T).map (AtomOf.emb V) := by
      rw [Finset.image_subset_iff, Finset.subset_iff]
      constructor
      · intro h A hA
        exact (hmemmap _ A).2 ((hat A.val).1 ((hmemmap _ _).1 (h A hA)))
      · intro h A hA
        exact (hmemmap _ _).2 ((hat A.val).2 ((hmemmap _ A).1 (h hA)))
    have h2 : (𝒜.image (fun A : AtomOf V => (⟨A.val.image e⟩ : AtomOf V))).biUnion AtomOf.val =
        (𝒜.biUnion AtomOf.val).image e := by
      rw [Finset.image_biUnion, Finset.biUnion_image]
    rw [h1, h2, hY]

end Gen

section CPF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem act_mul (cs : CoxeterSystem M W) (a b : W) (v : CPFVtx B) :
    act cs a (act cs b v) = act cs (a * b) v := by
  unfold act
  rw [map_mul]
  rfl

theorem act_one' (cs : CoxeterSystem M W) (v : CPFVtx B) : act cs 1 v = v := by
  unfold act
  rw [map_one]
  rfl

variable [Fintype B] [Finite W]

theorem act_verts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) {w : CPFVtx B}
    (hw : w ∈ verts (cpf cs χ)) : act cs g w ∈ verts (cpf cs χ) := by
  have h1 : ({w} : Finset (CPFVtx B)) ∈ cpf cs χ := (Finset.mem_filter.1 hw).2
  have h2 := act_mem_cpf cs χ {w} h1 g
  rw [Finset.image_singleton] at h2
  exact cpf_face_subset_verts cs χ _ h2 (Finset.mem_singleton_self _)

theorem Fx_act (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (g : W)
    {w : CPFVtx B} (hw : w ∈ verts (cpf cs χ)) :
    Fx χ F (act cs g w) = act cs g (Fx χ F w) := by
  have hgw := act_verts cs χ g hw
  cases F
  · show Sx χ (act cs g w) = act cs g (Sx χ w)
    rw [F44.sx_eq cs χ _ hgw, F44.sx_eq cs χ _ hw]
    by_cases h : ∃ i, χ.colour i = false ∧ w.root = -simpleRoot i
    · simp [act, h]
    · simp [act, h]
  · show SRx χ (act cs g w) = act cs g (SRx χ w)
    have hL := F44.OptApi.levelsL1_at cs hirr χ
    rw [(F44.rx_eq cs χ hL _ hgw).2, (F44.rx_eq cs χ hL _ hw).2]
    by_cases h : ∃ i, χ.colour i = true ∧ w.root = -simpleRoot i
    · simp [act, h]
    · simp [act, h]

end CPF

theorem _root_.P6KCONJ.unitProof_P6KCONJ : P6KCONJ.UNIT_P6KCONJ := by
  intro B W _ _ M _ _ cs hirr χ F g u
  unfold F16.Kfw
  exact orbitC_conj (cpf cs χ) (Tmap χ F u) (Tmap χ F (g * u * g⁻¹)) (act cs g) (act cs g⁻¹)
    (fun v => by rw [act_mul, mul_inv_cancel, act_one'])
    (fun v => by rw [act_mul, inv_mul_cancel, act_one'])
    (fun s => by
      constructor
      · intro h
        have h2 := act_mem_cpf cs χ _ h g⁻¹
        rwa [Finset.image_image,
          show (act cs g⁻¹ ∘ act cs g) = id from funext fun v => by
            show act cs g⁻¹ (act cs g v) = v
            rw [act_mul, inv_mul_cancel, act_one'],
          Finset.image_id] at h2
      · intro h
        exact act_mem_cpf cs χ s h g)
    (fun s hs v hv => by
      have hw := act_verts cs χ u (cpf_face_subset_verts cs χ s hs hv)
      show Fx χ F (act cs (g * u * g⁻¹) (act cs g v)) = act cs g (Fx χ F (act cs u v))
      rw [act_mul, inv_mul_cancel_right, ← act_mul, Fx_act cs hirr χ F g hw])

end HXP6KCONJAux
