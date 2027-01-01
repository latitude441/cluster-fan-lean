/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1b
public import Library.Steps.P1c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1LAST

/-- Proposition 2.13, last sentence: the simplices of [1]'s complex fixed by `S R ∘ w`, or by `S ∘ w`, form the face
poset of `K(F, w)` for the matching colouring. -/
def UNIT_P1LAST : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : F16.Bicolouring cs) (w : W),
    (∃ Θ : Finset (B →₀ ℝ) × Set W → Finset (F16.AtomOf (F16.CPFVtx B)),
      Set.BijOn Θ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ (x.1, PRINTBR.coset w x.2) = x} ↑(F16.Kfw cs χ F16.Refl.SR w) ∧
      ∀ x ∈ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ (x.1, PRINTBR.coset w x.2) = x},
      ∀ y ∈ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ (x.1, PRINTBR.coset w x.2) = x},
        (P1B.LeJV x y ↔ Θ x ⊆ Θ y)) ∧
    (∃ Θ : Finset (B →₀ ℝ) × Set W → Finset (F16.AtomOf (F16.CPFVtx B)),
      Set.BijOn Θ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.sJV χ (x.1, PRINTBR.coset w x.2) = x}
        ↑(F16.Kfw cs (P1C.swapC χ) F16.Refl.SR w) ∧
      ∀ x ∈ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.sJV χ (x.1, PRINTBR.coset w x.2) = x},
      ∀ y ∈ {x | x ∈ P1B.cpfJV cs χ ∧ P1C.sJV χ (x.1, PRINTBR.coset w x.2) = x},
        (P1B.LeJV x y ↔ Θ x ⊆ Θ y))

end P1LAST

namespace HXP1LASTAux

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- `↑(s.image f) = f '' ↑s` for any decidable-equality instance (taken by unification). -/
theorem coe_image' {α β : Type*} {inst : DecidableEq β} (f : α → β) (s : Finset α) :
    (↑(@Finset.image α β inst f s) : Set β) = f '' ↑s := by
  letI := inst
  exact Finset.coe_image

/-- A vertex of a face of a complex is a vertex of the complex. -/
theorem mem_verts' {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : F1.IsComplex X) {s : Finset V}
    (hs : s ∈ X) {v : V} (hv : v ∈ s) : v ∈ F16.verts X := by
  unfold F16.verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨s, hs, hv⟩, hX.2 s hs {v} (Finset.singleton_subset_iff.2 hv)⟩

/-- In an orbit complex, inclusion of the unions of two faces gives inclusion of the faces (two atoms are equal or
disjoint). -/
theorem sub_of_union {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (hY : F1.IsComplex Y) (T : V → V)
    {A A' : Finset (F16.AtomOf V)} (hA : A ∈ F16.orbitC Y T) (hA' : A' ∈ F16.orbitC Y T)
    (h : A.biUnion F16.AtomOf.val ⊆ A'.biUnion F16.AtomOf.val) : A ⊆ A' := by
  intro a ha
  obtain ⟨α, hα, rfl⟩ := Finset.mem_map.1 ((F16.OrbitApi.mem_orbitC_iff.1 hA).1 ha)
  obtain ⟨x, hx⟩ := (F16.OrbitApi.mem_atoms_iff.1 hα).2.1
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 (h (Finset.mem_biUnion.2 ⟨_, ha, hx⟩))
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_map.1 ((F16.OrbitApi.mem_orbitC_iff.1 hA').1 hb)
  by_cases he : α = β
  · subst he
    exact hb
  · exact absurd hxb (Finset.disjoint_left.1 (F39.atoms_disjoint Y hY T α β hα hβ he) hx)

/-- Transfer: a face-order isomorphism `Ψ` of `D` onto a complex `Y` that turns `σ` into the vertex map `T` sends the
points of `D` fixed by `σ` onto the faces of `Y` fixed by `T`, i.e. -/
theorem transferK {X V : Type*} [LinearOrder V] (D : Set X) (σ : X → X) (Ψ : X → Finset V) (Y : Finset (Finset V))
    (hY : F1.IsComplex Y) (T : V → V) (le : X → X → Prop) (hbij : Set.BijOn Ψ D ↑Y)
    (hle : ∀ x ∈ D, ∀ y ∈ D, (le x y ↔ (↑(Ψ x) : Set V) ⊆ ↑(Ψ y)))
    (hkey : ∀ x ∈ D, σ x ∈ D ∧ (↑(Ψ (σ x)) : Set V) = T '' ↑(Ψ x)) :
    ∃ Θ : X → Finset (F16.AtomOf V), Set.BijOn Θ {x | x ∈ D ∧ σ x = x} ↑(F16.orbitC Y T) ∧
      ∀ x ∈ {x | x ∈ D ∧ σ x = x}, ∀ y ∈ {x | x ∈ D ∧ σ x = x}, (le x y ↔ Θ x ⊆ Θ y) := by
  have hOC := F16.orbitC_faces Y T hY
  have hK : ∀ s : Finset V, (∃ A ∈ F16.orbitC Y T, A.biUnion F16.AtomOf.val = s) ↔ (s ∈ Y ∧ T '' (↑s : Set V) = ↑s) := by
    intro s
    have h := Finset.ext_iff.mp hOC.1 s
    rw [Finset.mem_image, Finset.mem_filter, ← Finset.coe_inj, Finset.coe_image] at h
    exact h
  have hfix : ∀ x ∈ D, (σ x = x ↔ T '' (↑(Ψ x) : Set V) = ↑(Ψ x)) := by
    intro x hx
    constructor
    · intro h
      rw [← (hkey x hx).2, h]
    · intro h
      exact hbij.injOn (hkey x hx).1 hx (Finset.coe_injective ((hkey x hx).2.trans h))
  have hex : ∀ x ∈ {x | x ∈ D ∧ σ x = x}, ∃ A, A ∈ F16.orbitC Y T ∧ A.biUnion F16.AtomOf.val = Ψ x := by
    intro x hx
    obtain ⟨A, hA, h⟩ := (hK (Ψ x)).2 ⟨hbij.mapsTo hx.1, (hfix x hx.1).1 hx.2⟩
    exact ⟨A, hA, h⟩
  let Θ : X → Finset (F16.AtomOf V) := fun x =>
    Classical.epsilon (fun A => A ∈ F16.orbitC Y T ∧ A.biUnion F16.AtomOf.val = Ψ x)
  have hΘ : ∀ x ∈ {x | x ∈ D ∧ σ x = x}, Θ x ∈ F16.orbitC Y T ∧ (Θ x).biUnion F16.AtomOf.val = Ψ x :=
    fun x hx => Classical.epsilon_spec (hex x hx)
  refine ⟨Θ, ⟨fun x hx => (hΘ x hx).1, fun x hx y hy hxy => ?_, fun A hA => ?_⟩, fun x hx y hy => ?_⟩
  · apply hbij.injOn hx.1 hy.1
    rw [← (hΘ x hx).2, ← (hΘ y hy).2, hxy]
  · obtain ⟨hYs, hf⟩ := (hK _).1 ⟨A, hA, rfl⟩
    obtain ⟨x, hxD, hx⟩ := hbij.surjOn hYs
    have hxfix : σ x = x := (hfix x hxD).2 (by rw [hx]; exact hf)
    refine ⟨x, ⟨hxD, hxfix⟩, ?_⟩
    apply hOC.2 (hΘ x ⟨hxD, hxfix⟩).1 hA
    show (Θ x).biUnion F16.AtomOf.val = A.biUnion F16.AtomOf.val
    rw [(hΘ x ⟨hxD, hxfix⟩).2, hx]
  · rw [hle x hx.1 y hy.1, Finset.coe_subset, ← (hΘ x hx).2, ← (hΘ y hy).2]
    constructor
    · intro h
      exact sub_of_union Y hY T (hΘ x hx).1 (hΘ y hy).1 h
    · intro h
      exact Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem negV_inj {B : Type} : Function.Injective (P1C.negV : F16.CPFVtx B → F16.CPFVtx B) := by
  intro a b h
  obtain ⟨r1, p1⟩ := a
  obtain ⟨r2, p2⟩ := b
  simp only [P1C.negV, F16.CPFVtx.mk.injEq, neg_inj] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- `transferK`. -/
theorem unitProof : P1LAST.UNIT_P1LAST := by
  intro B W _ _ M _ _ cs hirr χ w
  obtain ⟨Φ, hval, hsr, hN, hs⟩ := P1C.unitProof_P1C.1 B W M cs hirr χ
  obtain ⟨Φ', hval', hbij', hle', heq'⟩ := P1B.unitProof_P1B B W M cs hirr χ
  have hflib := P1C.unitProof_P1C.2 B W M cs hirr χ
  have hflib' := P1C.unitProof_P1C.2 B W M cs hirr (P1C.swapC χ)
  have hag : ∀ x ∈ P1B.cpfJV cs χ, Φ x = Φ' x := by
    rintro x ⟨f, hf, v, rfl⟩
    rw [hval f hf v, hval' f hf v]
  have hbij : Set.BijOn Φ (P1B.cpfJV cs χ) ↑(F16.cpf cs χ) := hbij'.congr (fun x hx => (hag x hx).symm)
  have hle : ∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, (P1B.LeJV x y ↔ Φ x ⊆ Φ y) := by
    intro x hx y hy
    rw [hag x hx, hag y hy]
    exact (hle' x hx y hy).symm
  have hw : ∀ x ∈ P1B.cpfJV cs χ, (x.1, PRINTBR.coset w x.2) ∈ P1B.cpfJV cs χ ∧
      (↑(Φ (x.1, PRINTBR.coset w x.2)) : Set (F16.CPFVtx B)) = F16.act cs w '' ↑(Φ x) := by
    intro x hx
    obtain ⟨hwD, hwΦ⟩ := heq' w x hx
    refine ⟨hwD, ?_⟩
    rw [hag _ hwD, hag x hx, hwΦ, coe_image']
    rfl
  refine ⟨transferK (P1B.cpfJV cs χ) (fun x => P1C.srJV χ (x.1, PRINTBR.coset w x.2)) Φ (F16.cpf cs χ)
      (F16.cpf_isComplex cs χ) (F16.Tmap χ F16.Refl.SR w) P1B.LeJV hbij
      (fun x hx y hy => by rw [Finset.coe_subset]; exact hle x hx y hy) ?_,
    transferK (P1B.cpfJV cs χ) (fun x => P1C.sJV χ (x.1, PRINTBR.coset w x.2)) _ (F16.cpf cs (P1C.swapC χ))
      (F16.cpf_isComplex cs (P1C.swapC χ)) (F16.Tmap (P1C.swapC χ) F16.Refl.SR w) P1B.LeJV (hN.comp hbij) ?_ ?_⟩
  · intro x hx
    obtain ⟨hwD, hwΦ⟩ := hw x hx
    obtain ⟨hσD, hσΦ⟩ := hsr _ hwD
    refine ⟨hσD, ?_⟩
    beta_reduce
    rw [hσΦ, coe_image', hwΦ, Set.image_image]
    apply Set.image_congr
    intro z hz
    have hm : F16.act cs w z ∈ Φ (x.1, PRINTBR.coset w x.2) := by
      rw [← Finset.mem_coe, hwΦ]
      exact Set.mem_image_of_mem _ hz
    rw [hflib.1 _ (mem_verts' _ (F16.cpf_isComplex cs χ) (hbij.mapsTo hwD) hm)]
    rfl
  · intro x hx y hy
    simp only [Function.comp_apply, coe_image']
    rw [Set.image_subset_image_iff negV_inj, Finset.coe_subset]
    exact hle x hx y hy
  · intro x hx
    obtain ⟨hwD, hwΦ⟩ := hw x hx
    obtain ⟨hσD, hσΦ⟩ := hs _ hwD
    refine ⟨hσD, ?_⟩
    simp only [Function.comp_apply]
    rw [hσΦ]
    simp only [coe_image']
    rw [hwΦ]
    simp only [Set.image_image]
    apply Set.image_congr
    intro z hz
    have e : P1C.negV (F16.act cs w z) = F16.act cs w (P1C.negV z) := by
      obtain ⟨r, p⟩ := z
      simp only [P1C.negV, F16.act, map_neg]
    rw [e]
    have hm : F16.act cs w (P1C.negV z) ∈ (Φ (x.1, PRINTBR.coset w x.2)).image P1C.negV := by
      rw [← Finset.mem_coe, coe_image', hwΦ, Set.image_image]
      exact ⟨z, hz, e⟩
    rw [hflib'.1 _ (mem_verts' _ (F16.cpf_isComplex cs (P1C.swapC χ)) (hN.mapsTo (hbij.mapsTo hwD)) hm)]
    rfl

end HXP1LASTAux

theorem P1LAST.unitProof_P1LAST : P1LAST.UNIT_P1LAST := HXP1LASTAux.unitProof
