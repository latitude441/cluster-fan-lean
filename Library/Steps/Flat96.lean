/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Flatid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CXA96

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FussVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `X` is a flat of the reflection arrangement: the common fixed space of a finite set of reflections. -/
def IsFlat (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Prop :=
  ∃ A : Finset W, (∀ t ∈ A, cs.IsReflection t) ∧
    X = ⨅ t ∈ A, LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs t - LinearMap.id)

open Classical in
/-- `Delta_X`: the faces of `CPF^(m)(W)` all of whose points lie in `X`. -/
noncomputable def Delta [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (X : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (FussVtx B)) :=
  (cpfM cs χ m).filter fun s => ∀ v ∈ s, v.pt ∈ X

end CXA96

namespace HXFLAT

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Flats

variable (Q : CoxFactor) (m : ℕ)

/-- The fixed space of a set of group elements is a moved standard flat. -/
theorem set_flat (A : Finset Q.G) : ∃ (v : Q.G) (P : Finset Q.B), ∀ z : Q.B →₀ ℝ,
    (∀ t ∈ A, grp Q t z = z) ↔ ∀ i ∈ P, bf Q (simpleRoot i) (grp Q v⁻¹ z) = 0 := by
  classical
  obtain ⟨y, hy⟩ := HXU06.U06oAux.joint_fixer Q {x | ∀ t ∈ A, grp Q t x = x}
  obtain ⟨v, x, P, hvx, hfix, -⟩ := HXU06.U06oAux.dominant_fixer Q y
  have hsi (i : Q.B) (u : Q.B →₀ ℝ) : grp Q (Q.cs.simple i) u = u ↔ bf Q (simpleRoot i) u = 0 := by
    have h := F16.Glue.geometricRepresentation_simple_apply Q.cs i u
    change grp Q (Q.cs.simple i) u = u - (2 * bf Q (simpleRoot i) u) • simpleRoot i at h
    rw [h]
    constructor
    · intro he
      have h0 : (2 * bf Q (simpleRoot i) u) • (simpleRoot i : Q.B →₀ ℝ) = 0 := by
        have := congrArg (fun t => u - t) he
        simpa using this
      rcases smul_eq_zero.1 h0 with h0 | h0
      · linarith
      · exact absurd h0 (root_ne_zero Q.cs (simple_pos Q i).1)
    · intro h0
      rw [h0]
      simp
  have hone (u : Q.B →₀ ℝ) : grp Q 1 u = u := geometricRepresentation_one_apply Q.cs u
  refine ⟨v, P, fun z => ⟨fun hz i hi => ?_, fun hz w hw => ?_⟩⟩
  · have hs : grp Q (Q.cs.simple i) x = x := (hfix _).2 (Subgroup.subset_closure ⟨i, hi, rfl⟩)
    have hy' : grp Q (v * Q.cs.simple i * v⁻¹) y = y := by
      rw [← hvx, grp_mul, grp_mul, grp_cancel_inv, hs]
    have h1 := (hy _).1 hy' z hz
    have h2 : grp Q (Q.cs.simple i) (grp Q v⁻¹ z) = grp Q v⁻¹ z := by
      have := congrArg (grp Q v⁻¹) h1
      rwa [grp_mul, grp_mul, grp_cancel_inv] at this
    exact (hsi i _).1 h2
  · have hwy : grp Q w y = y := (hy w).2 fun x hx => hx w hw
    have hc : grp Q (v⁻¹ * w * v) x = x := by
      rw [grp_mul, grp_mul, hvx, hwy, ← hvx, grp_cancel_inv]
    have hmem := (hfix _).1 hc
    have hpar : ∀ t ∈ F16.parabolic Q.cs ↑P, grp Q t (grp Q v⁻¹ z) = grp Q v⁻¹ z := by
      intro t ht
      induction ht using Subgroup.closure_induction with
      | mem t ht =>
        obtain ⟨i, hi, rfl⟩ := ht
        exact (hsi i _).2 (hz i hi)
      | one => exact hone _
      | mul a b _ _ ha hb => rw [grp_mul, hb, ha]
      | inv a _ ha =>
        conv_lhs => rw [← ha]
        exact grp_cancel_inv a _
    have h3 := hpar _ hmem
    rw [grp_mul, grp_mul, grp_inv_cancel] at h3
    have := congrArg (grp Q v) h3
    rwa [grp_inv_cancel, grp_inv_cancel] at this

/-- The dimension of a moved standard flat. -/
theorem moved_rank (X : Submodule ℝ (Q.B →₀ ℝ)) (v : Q.G) (P : Finset Q.B)
    (hvP : ∀ z : Q.B →₀ ℝ, z ∈ X ↔ ∀ i ∈ P, bf Q (simpleRoot i) (grp Q v⁻¹ z) = 0) :
    (Module.finrank ℝ X : ℤ) = Fintype.card Q.B - P.card := by
  classical
  let ρ : (Q.B →₀ ℝ) →ₗ[ℝ] (P → ℝ) := LinearMap.pi fun i => F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1)
  let e : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ) := LinearEquiv.ofLinear (grp Q v) (grp Q v⁻¹) (LinearMap.ext fun x => grp_inv_cancel v x)
    (LinearMap.ext fun x => grp_cancel_inv v x)
  have hk : X = (LinearMap.ker ρ).map (e : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) := by
    ext z
    rw [Submodule.mem_map, hvP]
    constructor
    · intro h
      refine ⟨grp Q v⁻¹ z, ?_, grp_inv_cancel v z⟩
      rw [LinearMap.mem_ker]
      funext i
      exact h i.1 i.2
    · rintro ⟨u, hu, rfl⟩ i hi
      have := congrFun ((LinearMap.mem_ker).1 hu) ⟨i, hi⟩
      change bf Q (simpleRoot i) (grp Q v⁻¹ (grp Q v u)) = 0
      rw [grp_cancel_inv]
      exact this
  rw [hk, LinearEquiv.finrank_map_eq]
  have := rank_flat Q P
  have hle : P.card ≤ Fintype.card Q.B := Finset.card_le_univ P
  change Module.finrank ℝ (LinearMap.ker ρ) + P.card = _ at this
  omega

theorem flats (hm : 1 ≤ m) (X : Submodule ℝ (Q.B →₀ ℝ)) (hX : CXA96.IsFlat Q.cs X) :
    Shellable (CXA96.Delta Q.cs Q.chi m X) ∧ dim (CXA96.Delta Q.cs Q.chi m X) + 1 = (Module.finrank ℝ X : ℤ) := by
  classical
  obtain ⟨A, -, hA⟩ := hX
  obtain ⟨v, P, hvP⟩ := set_flat Q A
  have hmem : ∀ z : Q.B →₀ ℝ, z ∈ X ↔ ∀ i ∈ P, bf Q (simpleRoot i) (grp Q v⁻¹ z) = 0 := by
    intro z
    rw [← hvP z, hA]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    rfl
  have hrow : CXA96.Delta Q.cs Q.chi m X = (FLAT.flatPart Q.cs Q.chi m P).image (Finset.image (vmap Q v)) := by
    ext s
    simp only [CXA96.Delta, Finset.mem_filter]
    rw [mem_cpf_sheet Q m, Finset.mem_image]
    constructor
    · rintro ⟨⟨f, hf, z, rfl⟩, hfix⟩
      refine ⟨sheetFace Q (fun a => lam Q a.1) (v⁻¹ * z) f, ?_, by rw [image_sheet, mul_inv_cancel_left]⟩
      unfold FLAT.flatPart
      refine Finset.mem_filter.2 ⟨(mem_cpf_sheet Q m _).2 ⟨f, hf, _, rfl⟩, fun p hp i hi => ?_⟩
      obtain ⟨hp1, hp2⟩ := (mem_sheet Q).1 hp
      rw [hp2]
      have h := hfix ⟨p.root, p.colour, grp Q z (lam Q p.root)⟩ ((mem_sheet Q).2 ⟨hp1, rfl⟩)
      have := (hmem _).1 h i hi
      change bf Q (simpleRoot i) (grp Q (v⁻¹ * z) (lam Q p.root)) = 0
      rw [grp_mul]
      exact this
    · rintro ⟨t, ht, rfl⟩
      unfold FLAT.flatPart at ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
      obtain ⟨f, hf, z, rfl⟩ := (mem_cpf_sheet Q m _).1 ht1
      rw [image_sheet]
      refine ⟨⟨f, hf, v * z, rfl⟩, fun p hp => ?_⟩
      obtain ⟨hp1, hp2⟩ := (mem_sheet Q).1 hp
      rw [hp2]
      refine (hmem _).2 fun i hi => ?_
      have h := ht2 ⟨p.root, p.colour, grp Q z (lam Q p.root)⟩ ((mem_sheet Q).2 ⟨hp1, rfl⟩) i hi
      change bf Q (simpleRoot i) (grp Q v⁻¹ (grp Q (v * z) (lam Q p.root))) = 0
      rw [grp_mul, grp_cancel_inv]
      exact h
  obtain ⟨hc, hiv⟩ := flat_iv Q m hm P
  obtain ⟨hc', hiv'⟩ := ivshell_map (vmap Q v) (vmap_inj Q v) hc hiv
  obtain ⟨h1, h2⟩ := HXSHCMAux.interval_shellable _ _ _ hc' hiv'
  rw [hrow, moved_rank Q X v P hmem]
  refine ⟨h1, ?_⟩
  rw [← h2]
  exact Nat.cast_sub (Finset.card_le_univ P)

end Flats

end HXFLAT

namespace CXA96

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FussVtx.linearOrder

/-- **Shelling on every flat** (Theorem 9.6 at `m = 1`; here for every `m ≥ 1`). -/
theorem shelling_on_flats (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (X : Submodule ℝ (B →₀ ℝ)) (hX : IsFlat cs X) :
    SHL.Shellable (Delta cs χ m X) ∧ dim (Delta cs χ m X) + 1 = (Module.finrank ℝ X : ℤ) :=
  HXFLAT.flats ⟨B, M, W, cs, χ, hM⟩ m hm X hX

end CXA96
