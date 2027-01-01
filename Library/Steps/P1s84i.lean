/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1lev
public import Library.Steps.P1par
public import Library.Steps.P5c72p

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1S8

open F1 F16 FUSS P1OF Classical

/-- The renaming action of `w` on the vertices of the parking complexes: `(a, y) ↦ (a, w y)` (the label is fixed). -/
noncomputable def act {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (w : W) (x : FUSS.FussVtx B) : FUSS.FussVtx B :=
  ⟨x.root, x.colour, CoxeterSystem.geometricRepresentation cs w x.pt⟩

/-- The forms of the first paper's proposition on invariant parameters: `c i v` is the image in `R` of `λ_i` of the label of `v`
(the coefficient of `x_v` in `θ_i`), for a commutative `Z_W`-algebra `R` given by `φ`. -/
def ParForms {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {R : Type} [CommRing R] (φ : P1PAR.ZW M →+* R) (c : B → FUSS.FussVtx B → R) : Prop :=
  ∀ (i : B) (v : FUSS.FussVtx B) (h : P1DET.lam (fun j => !χ.colour j) v.root i ∈ P1PAR.ZW M), c i v = φ ⟨_, h⟩

/-- The label `(root, colour)` of a vertex. -/
def lab {B : Type} (v : FUSS.FussVtx B) : (B →₀ ℝ) × ℕ := (v.root, v.colour)

/-- The position of `v` in `F` in the order of the label ranks `ρ`: the number of vertices of `F` with smaller rank. -/
noncomputable def rk {B : Type} (ρ : (B →₀ ℝ) × ℕ → ℕ) (F : Finset (FUSS.FussVtx B)) (v : FUSS.FussVtx B) : ℕ :=
  (F.filter (fun u => ρ (lab u) < ρ (lab v))).card

/-- `δ_F = det (c(v_1), ..., c(v_d))`, the vertices `v_1, ..., v_d` of `F` in the order of the label ranks. -/
noncomputable def delta {B : Type} {d : ℕ} {k : Type} [Field k] (ρ : (B →₀ ℝ) × ℕ → ℕ) (c : Fin d → FUSS.FussVtx B → k)
    (F : Finset (FUSS.FussVtx B)) : k :=
  Matrix.det (Matrix.of fun (i j : Fin d) => if h : ∃ v ∈ F, rk ρ F v = j.val then c i h.choose else 0)

/-- The simplicial coboundary of the cochain `ψ` (values on the finsets): `(δψ)(F) = Σ_{v ∈ F} (-1)^(position of v) ψ(F - v)`. -/
noncomputable def cob {B : Type} {k : Type} [Field k] (ρ : (B →₀ ℝ) × ℕ → ℕ) (ψ : Finset (FUSS.FussVtx B) → k)
    (F : Finset (FUSS.FussVtx B)) : k :=
  ∑ v ∈ F, (-1 : k) ^ (rk ρ F v) * ψ (F.erase v)

/-- The top cochain map `φ ↦ Σ_F φ(F) δ_F x^F`, the sum over the facets `F` (the faces with `d` vertices) of `Δ`. -/
noncomputable def topMap {B : Type} {d : ℕ} {k : Type} [Field k] (ρ : (B →₀ ℝ) × ℕ → ℕ) (Δ : Finset (Finset (FUSS.FussVtx B)))
    (c : Fin d → FUSS.FussVtx B → k) (φ : Finset (FUSS.FussVtx B) → k) : P1LEV.ArtRed k Δ c :=
  ∑ F ∈ Δ.filter (fun G => G.card = d), φ F • (delta ρ c F • P1LEV.red k Δ c (∏ v ∈ F, (MvPolynomial.X v : MvPolynomial (FUSS.FussVtx B) k)))

/-- The isomorphism clause of Proposition 8.4. -/
def UNIT_P1S84I : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, Set.InjOn ρ ↑(labelsM cs m) →
    ∀ (k : Type) [Field k] (c : Fin (Fintype.card B) → FUSS.FussVtx B → k),
    ∀ Δ : Finset (Finset (FUSS.FussVtx B)), (Δ = cpfL cs χ m ∨ Δ = P1T51B.cpfPos cs χ m) →
      (∀ F ∈ Δ, F.card = Fintype.card B → LinearIndependent k (fun v : F => fun l => c l v)) →
      (∀ (l : Fin (Fintype.card B)) (w : W) (v : FUSS.FussVtx B), c l (act cs w v) = c l v) →
        (∀ F ∈ Δ, F.card = Fintype.card B → delta ρ c F ≠ 0) ∧
        (∀ ψ : Finset (FUSS.FussVtx B) → k, topMap ρ Δ c (cob ρ ψ) = 0) ∧
        (∀ a ∈ P1LEV.degPart k Δ c (Fintype.card B), ∃ φ : Finset (FUSS.FussVtx B) → k, topMap ρ Δ c φ = a) ∧
        (∀ φ : Finset (FUSS.FussVtx B) → k, topMap ρ Δ c φ = 0 →
          ∃ ψ : Finset (FUSS.FussVtx B) → k, ∀ F ∈ Δ, F.card = Fintype.card B → φ F = cob ρ ψ F) ∧
        (∀ (w : W) (f : P1LEV.ArtRed k Δ c →ₐ[k] P1LEV.ArtRed k Δ c),
          (∀ v, f (P1LEV.red k Δ c (MvPolynomial.X v)) = P1LEV.red k Δ c (MvPolynomial.X (act cs w v))) →
          ∀ φ : Finset (FUSS.FussVtx B) → k, f (topMap ρ Δ c φ) = topMap ρ Δ c (fun F => φ (F.image (act cs w⁻¹))))

end P1S8

namespace HXP1S84IAux

open F1 F16 FUSS P1OF P1S8 Classical
open scoped BigOperators

section Order

variable {B k : Type} {d : ℕ} [Field k]
variable (ρ : ((B →₀ ℝ) × ℕ) → ℕ)

private theorem rk_lt_card {F : Finset (FussVtx B)} {v : (FussVtx B)} (hv : v ∈ F) :
    rk ρ F v < F.card := by
  classical
  unfold rk
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
    ⟨v, hv, by simp⟩

private theorem rk_lt_iff {F : Finset (FussVtx B)} {u v : (FussVtx B)} (hu : u ∈ F) (hv : v ∈ F) :
    rk ρ F u < rk ρ F v ↔ ρ (lab u) < ρ (lab v) := by
  classical
  unfold rk
  constructor
  · intro h
    by_contra! hle
    have hsub : F.filter (fun x => ρ (lab x) < ρ (lab v)) ⊆
        F.filter (fun x => ρ (lab x) < ρ (lab u)) := by
      intro x hx
      obtain ⟨hxF, hxlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxF, hxlt.trans_le hle⟩
    exact (not_lt_of_ge (Finset.card_le_card hsub)) h
  · intro h
    have hsub : F.filter (fun x => ρ (lab x) < ρ (lab u)) ⊆
        F.filter (fun x => ρ (lab x) < ρ (lab v)) := by
      intro x hx
      obtain ⟨hxF, hxlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxF, hxlt.trans h⟩
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
      ⟨u, by simp [hu, h], by simp⟩)

private theorem rk_inj {F : Finset (FussVtx B)} (hF : Set.InjOn (ρ ∘ lab) ↑F) :
    Set.InjOn (rk ρ F) ↑F := by
  intro u hu v hv he
  apply hF hu hv
  change ρ (lab u) = ρ (lab v)
  apply le_antisymm
  · exact le_of_not_gt fun h => (ne_of_lt ((rk_lt_iff ρ hv hu).2 h)) he.symm
  · exact le_of_not_gt fun h => (ne_of_lt ((rk_lt_iff ρ hu hv).2 h)) he

private noncomputable def ordered (F : Finset (FussVtx B)) (hd : F.card = d)
    (hF : Set.InjOn (ρ ∘ lab) ↑F) : Fin d ≃ F := by
  let f : F → Fin d := fun v => ⟨rk ρ F v, hd ▸ rk_lt_card ρ v.2⟩
  refine (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨?_, ?_⟩)).symm
  · intro u v h
    exact Subtype.ext (rk_inj ρ hF u.2 v.2 (congrArg Fin.val h))
  · simp [hd]

private theorem rk_ordered (F : Finset (FussVtx B)) (hd : F.card = d)
    (hF : Set.InjOn (ρ ∘ lab) ↑F) (j : Fin d) :
    rk ρ F (ordered ρ F hd hF j) = j.val :=
  congrArg Fin.val ((ordered ρ F hd hF).symm_apply_apply j)

private theorem ordered_unique (F : Finset (FussVtx B)) (hd : F.card = d)
    (hF : Set.InjOn (ρ ∘ lab) ↑F) (j : Fin d) {v : (FussVtx B)} (hv : v ∈ F)
    (hj : rk ρ F v = j.val) : (ordered ρ F hd hF j : (FussVtx B)) = v :=
  rk_inj ρ hF (ordered ρ F hd hF j).2 hv ((rk_ordered ρ F hd hF j).trans hj.symm)

private theorem delta_ordered (c : Fin d → (FussVtx B) → k) (F : Finset (FussVtx B)) (hd : F.card = d)
    (hF : Set.InjOn (ρ ∘ lab) ↑F) :
    delta ρ c F = (Matrix.of fun i j => c i (ordered ρ F hd hF j)).det := by
  classical
  unfold delta
  congr 1
  ext i j
  have h : ∃ v ∈ F, rk ρ F v = j.val :=
    ⟨_, (ordered ρ F hd hF j).2, rk_ordered ρ F hd hF j⟩
  change (if h : ∃ v ∈ F, rk ρ F v = j.val then c i h.choose else 0) =
    c i (ordered ρ F hd hF j)
  rw [dif_pos h, ordered_unique ρ F hd hF j h.choose_spec.1 h.choose_spec.2]

theorem delta_ne_zero_of_independent (c : Fin d → (FussVtx B) → k)
    (F : Finset (FussVtx B)) (hd : F.card = d) (hF : Set.InjOn (ρ ∘ lab) ↑F)
    (hi : LinearIndependent k (fun v : F => fun l => c l v)) : delta ρ c F ≠ 0 := by
  rw [delta_ordered ρ c F hd hF]
  let A : Matrix (Fin d) (Fin d) k := Matrix.of fun i j => c i (ordered ρ F hd hF j)
  have hA : LinearIndependent k A.col := hi.comp _ (ordered ρ F hd hF).injective
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_col_iff_isUnit.mp hA)).ne_zero

private theorem rk_erase (F : Finset (FussVtx B)) (v u : (FussVtx B)) (hv : v ∈ F) :
    rk ρ (F.erase v) u + (if ρ (lab v) < ρ (lab u) then 1 else 0) = rk ρ F u := by
  classical
  unfold rk
  have he : (F.erase v).filter (fun x => ρ (lab x) < ρ (lab u)) =
      (F.filter (fun x => ρ (lab x) < ρ (lab u))).erase v := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_filter]
    tauto
  rw [he]
  split_ifs with h
  · have hmem : v ∈ F.filter (fun x => ρ (lab x) < ρ (lab u)) :=
      Finset.mem_filter.mpr ⟨hv, h⟩
    exact Finset.card_erase_add_one hmem
  · rw [Finset.erase_eq_of_notMem (by simp [h]), Nat.add_zero]

private theorem ordered_erase {F : Finset (FussVtx B)} {v : (FussVtx B)} (hv : v ∈ F) (hd : F.card = d + 1)
    (hF : Set.InjOn (ρ ∘ lab) ↑F) (he : (F.erase v).card = d)
    (hE : Set.InjOn (ρ ∘ lab) ↑(F.erase v)) (p : Fin (d + 1)) (hp : p.val = rk ρ F v)
    (j : Fin d) :
    (ordered ρ (F.erase v) he hE j : (FussVtx B)) = ordered ρ F hd hF (p.succAbove j) := by
  let u : F := ordered ρ F hd hF (p.succAbove j)
  have hne : (u : (FussVtx B)) ≠ v := by
    intro eq
    have hr := rk_ordered ρ F hd hF (p.succAbove j)
    change rk ρ F (u : (FussVtx B)) = _ at hr
    rw [eq, ← hp] at hr
    exact Fin.succAbove_ne p j (Fin.ext hr.symm)
  apply ordered_unique ρ (F.erase v) he hE j (Finset.mem_erase.mpr ⟨hne, u.2⟩)
  have hh := rk_erase ρ F v u hv
  rw [rk_ordered ρ F hd hF] at hh
  have hiff : ρ (lab v) < ρ (lab (u : (FussVtx B))) ↔ p < p.succAbove j := by
    rw [← rk_lt_iff ρ hv u.2, rk_ordered ρ F hd hF, ← hp]
    rfl
  rcases lt_or_ge j.castSucc p with h | h
  · have hn : ¬ ρ (lab v) < ρ (lab (u : FussVtx B)) := by
      rw [hiff, Fin.succAbove_of_castSucc_lt _ _ h]
      exact not_lt_of_ge h.le
    simpa only [if_neg hn, Nat.add_zero, Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc] using hh
  · have hp' : ρ (lab v) < ρ (lab (u : FussVtx B)) :=
      hiff.mpr ((Fin.lt_succAbove_iff_le_castSucc p j).mpr h)
    rw [if_pos hp', Fin.succAbove_of_le_castSucc _ _ h] at hh
    exact Nat.add_right_cancel hh

private noncomputable def minorCoeff (c : Fin (d + 1) → (FussVtx B) → k) (S : Finset (FussVtx B))
    (hd : S.card = d) (hS : Set.InjOn (ρ ∘ lab) ↑S) (i : Fin (d + 1)) : k :=
  (-1 : k) ^ i.val *
    (Matrix.of fun (a b : Fin d) => c (i.succAbove a) (ordered ρ S hd hS b)).det

private theorem signed_delta (c : Fin (d + 1) → (FussVtx B) → k)
    (F : Finset (FussVtx B)) (hd : F.card = d + 1) (hF : Set.InjOn (ρ ∘ lab) ↑F)
    (v : (FussVtx B)) (hv : v ∈ F) (he : (F.erase v).card = d)
    (hE : Set.InjOn (ρ ∘ lab) ↑(F.erase v)) :
    (-1 : k) ^ rk ρ F v * delta ρ c F =
      ∑ i : Fin (d + 1), minorCoeff ρ c (F.erase v) he hE i * c i v := by
  let p : Fin (d + 1) := ⟨rk ρ F v, hd ▸ rk_lt_card ρ hv⟩
  have hp : p.val = rk ρ F v := rfl
  rw [delta_ordered ρ c F hd hF, Matrix.det_succ_column _ p, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hm : (Matrix.of fun a b => c a (ordered ρ F hd hF b)).submatrix
      i.succAbove p.succAbove =
      Matrix.of (fun (a b : Fin d) => c (i.succAbove a) (ordered ρ (F.erase v) he hE b)) := by
    ext a b
    exact congrArg (c (i.succAbove a)) (ordered_erase ρ hv hd hF he hE p hp b).symm
  rw [hm]
  change (-1 : k) ^ p.val * ((-1) ^ (i.val + p.val) *
      c i (ordered ρ F hd hF p) * _) = _
  rw [ordered_unique ρ F hd hF p hv hp.symm, pow_add, minorCoeff]
  have hsign : ((-1 : k) ^ p.val) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  calc
    _ = (((-1 : k) ^ p.val) ^ 2) * ((-1 : k) ^ i.val *
        (Matrix.of fun (a b : Fin d) => c (i.succAbove a) (ordered ρ (F.erase v) he hE b)).det *
        c i v) := by ring
    _ = _ := by rw [hsign, one_mul]

end Order

section Action

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem act_inv (w : W) (v : (FussVtx B)) : P1S8.act cs w⁻¹ (P1S8.act cs w v) = v := by
  cases v
  simp only [P1S8.act, F16.Glue.geometricRepresentation_inv_apply_apply]

private theorem act_injective (w : W) : Function.Injective (P1S8.act cs w) :=
  Function.LeftInverse.injective (act_inv cs w)

private theorem image_act_inv (w : W) (F : Finset (FussVtx B)) :
    (F.image (P1S8.act cs w)).image (P1S8.act cs w⁻¹) = F := by
  classical
  rw [Finset.image_image]
  simp [Function.comp_def, act_inv cs]

private theorem parking_face_data (χ : Bicolouring cs) (m : ℕ)
    (Δ : Finset (Finset (FussVtx B))) (hΔ : Δ = cpfL cs χ m ∨ Δ = P1T51B.cpfPos cs χ m)
    {F : Finset (FussVtx B)} (hF : F ∈ Δ) :
    ∃ L z, L ⊆ labelsM cs m ∧ pf χ L z = F ∧ ∀ g : W, pf χ L g ∈ Δ := by
  classical
  rcases hΔ with rfl | rfl
  · letI : Fintype W := Fintype.ofFinite W
    unfold cpfL at hF
    obtain ⟨⟨L, z⟩, hz, he⟩ := P1FCP.mem_image_any.mp hF
    have hL := (Finset.mem_product.mp hz).1
    refine ⟨L, z, ((HXP1T51BAux.face_iff χ).mp hL).1, he, fun g => ?_⟩
    unfold cpfL
    exact P1FCP.mem_image_any.mpr ⟨(L, g), Finset.mem_product.mpr ⟨hL, Finset.mem_univ _⟩, rfl⟩
  · obtain ⟨L, z, hL, hpos, he⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).mp hF
    exact ⟨L, z, ((HXP1T51BAux.face_iff χ).mp hL).1, he, fun g =>
      (HXP1T51BAux.mem_cpfPos_iff χ).mpr ⟨L, g, hL, hpos, rfl⟩⟩

theorem parking_rank (χ : Bicolouring cs) (m : ℕ)
    (Δ : Finset (Finset (FussVtx B))) (hΔ : Δ = cpfL cs χ m ∨ Δ = P1T51B.cpfPos cs χ m)
    (ρ : ((B →₀ ℝ) × ℕ) → ℕ) (hρ : Set.InjOn ρ ↑(labelsM cs m)) (F : Finset (FussVtx B)) (hF : F ∈ Δ) :
    Set.InjOn (ρ ∘ lab) ↑F := by
  classical
  obtain ⟨L, z, hL, rfl, _⟩ := parking_face_data cs χ m Δ hΔ hF
  intro u hu v hv huv
  change u ∈ pf χ L z at hu
  change v ∈ pf χ L z at hv
  unfold pf at hu hv
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hu
  obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp hv
  have : a = b := hρ (hL ha) (hL hb) huv
  subst b
  rfl

private theorem parking_act (χ : Bicolouring cs) (m : ℕ)
    (Δ : Finset (Finset (FussVtx B))) (hΔ : Δ = cpfL cs χ m ∨ Δ = P1T51B.cpfPos cs χ m)
    (w : W) (F : Finset (FussVtx B)) (hF : F ∈ Δ) : F.image (P1S8.act cs w) ∈ Δ := by
  classical
  obtain ⟨L, z, _, rfl, hz⟩ := parking_face_data cs χ m Δ hΔ hF
  convert hz (w * z) using 1
  ext x
  simp only [pf, P1FCP.mem_image_any]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by simp only [P1S8.act, F16.Glue.geometricRepresentation_mul_apply]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by simp only [P1S8.act, F16.Glue.geometricRepresentation_mul_apply]⟩

private theorem rk_image_act (ρ : ((B →₀ ℝ) × ℕ) → ℕ) (w : W) (F : Finset (FussVtx B)) (v : (FussVtx B)) :
    rk ρ (F.image (P1S8.act cs w)) (P1S8.act cs w v) = rk ρ F v := by
  classical
  unfold rk
  have he : (F.image (P1S8.act cs w)).filter (fun u => ρ (lab u) < ρ (lab (P1S8.act cs w v))) =
      (F.filter (fun u => ρ (lab u) < ρ (lab v))).image (P1S8.act cs w) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hxlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hxlt⟩, rfl⟩
    · intro hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hlt⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu, hlt⟩
  rw [he, Finset.card_image_of_injective _ (act_injective cs w)]

private theorem delta_image_act {d : ℕ} {k : Type} [Field k] (ρ : ((B →₀ ℝ) × ℕ) → ℕ)
    (c : Fin d → (FussVtx B) → k) (w : W) (hc : ∀ i v, c i (P1S8.act cs w v) = c i v)
    (F : Finset (FussVtx B)) (hd : F.card = d) (hF : Set.InjOn (ρ ∘ lab) ↑F)
    (hI : Set.InjOn (ρ ∘ lab) ↑(F.image (P1S8.act cs w))) :
    delta ρ c (F.image (P1S8.act cs w)) = delta ρ c F := by
  classical
  have hId : (F.image (P1S8.act cs w)).card = d :=
    (Finset.card_image_of_injective _ (act_injective cs w)).trans hd
  rw [delta_ordered ρ c _ hId hI, delta_ordered ρ c F hd hF]
  congr 1
  ext i j
  have hj := ordered_unique ρ _ hId hI j
    (Finset.mem_image_of_mem (P1S8.act cs w) (ordered ρ F hd hF j).2)
    ((rk_image_act cs ρ w F _).trans (rk_ordered ρ F hd hF j))
  change c i (ordered ρ _ hId hI j) = c i (ordered ρ F hd hF j)
  rw [hj, hc]

end Action

section Reduction

open MvPolynomial
variable {V k : Type} [Field k] {d : ℕ}

private noncomputable def faceQuotient (Δ : Finset (Finset V)) (c : Fin d → V → k) :
    P5P71S.FaceRing k Δ →ₐ[k] P1LEV.ArtRed k Δ c :=
  Ideal.Quotient.mkₐ k (Ideal.span (Set.range (P5P71S.theta Δ c)))

private noncomputable def redAlg (Δ : Finset (Finset V)) (c : Fin d → V → k) :
    MvPolynomial V k →ₐ[k] P1LEV.ArtRed k Δ c :=
  (faceQuotient Δ c).comp (Ideal.Quotient.mkₐ k _)

private theorem theta_relation (Δ : Finset (Finset V)) (c : Fin d → V → k) (i : Fin d) :
    redAlg Δ c (∑ v ∈ Δ.biUnion id, C (c i v) * X v) = 0 := by
  change Ideal.Quotient.mk (Ideal.span (Set.range (P5P71S.theta Δ c))) (P5P71S.theta Δ c i) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span ⟨i, rfl⟩

private theorem parameter_combination (Δ : Finset (Finset V)) (c : Fin d → V → k)
    (a : Fin d → k) (q : MvPolynomial V k) :
    ∑ v ∈ Δ.biUnion id, (∑ i, a i * c i v) • redAlg Δ c (X v * q) = 0 := by
  let Θ (i : Fin d) := ∑ v ∈ Δ.biUnion id, C (c i v) * X v
  calc
    _ = redAlg Δ c (∑ v ∈ Δ.biUnion id, C (∑ i, a i * c i v) * (X v * q)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      let b : k := ∑ i, a i * c i v
      let p : MvPolynomial V k := X v * q
      calc
        b • redAlg Δ c p = redAlg Δ c (b • p) := (map_smul (redAlg Δ c) b p).symm
        _ = redAlg Δ c (C b * p) := congrArg (redAlg Δ c)
          (by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq])
    _ = redAlg Δ c (∑ i, (C (a i) * q) * Θ i) := by
      congr 1
      simp only [Θ, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
    _ = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : redAlg Δ c (Θ i) = redAlg Δ c 0 := by rw [theta_relation, map_zero]
      rw [map_mul, hi, ← map_mul, mul_zero, map_zero]

private theorem red_monomial_nonface (Δ : Finset (Finset V)) (c : Fin d → V → k)
    {s : V →₀ ℕ} (hs : s.support ∉ Δ) :
    redAlg Δ c (monomial s 1) = 0 := by
  have hz : (Ideal.Quotient.mkₐ k _ (monomial s 1) : P5P71S.FaceRing k Δ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨s, hs, rfl⟩)
  exact (congrArg (faceQuotient Δ c) hz).trans (map_zero _)

private theorem support_squarefree (S : Finset V) :
    (∑ v ∈ S, Finsupp.single v 1 : V →₀ ℕ).support = S := by
  classical
  ext v
  by_cases hv : v ∈ S <;> simp [Finsupp.mem_support_iff, P5P71S.tsum_apply, hv]

private theorem red_product_nonface (Δ : Finset (Finset V)) (c : Fin d → V → k)
    {S : Finset V} (hS : S ∉ Δ) : redAlg Δ c (∏ v ∈ S, X v) = 0 := by
  classical
  rw [P5P71S.prodX_eq]
  exact red_monomial_nonface Δ c (by rwa [support_squarefree])

private theorem red_insert (Δ : Finset (Finset V)) (c : Fin d → V → k)
    {S : Finset V} {v : V} (hv : v ∉ S) :
    redAlg Δ c (∏ u ∈ insert v S, X u) = redAlg Δ c (X v * ∏ u ∈ S, X u) := by
  rw [Finset.prod_insert hv]

end Reduction

theorem topMap_equivariant {B W k : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    [Field k] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {d m : ℕ}
    (χ : Bicolouring cs) (Δ : Finset (Finset (FussVtx B)))
    (hΔ : Δ = cpfL cs χ m ∨ Δ = P1T51B.cpfPos cs χ m)
    (ρ : ((B →₀ ℝ) × ℕ) → ℕ) (hρ : Set.InjOn ρ ↑(labelsM cs m))
    (c : Fin d → FussVtx B → k) (w : W) (hc : ∀ i v, c i (P1S8.act cs w v) = c i v)
    (f : P1LEV.ArtRed k Δ c →ₐ[k] P1LEV.ArtRed k Δ c)
    (hf : ∀ v, f (P1LEV.red k Δ c (MvPolynomial.X v)) =
      P1LEV.red k Δ c (MvPolynomial.X (P1S8.act cs w v)))
    (φ : Finset (FussVtx B) → k) :
    f (topMap ρ Δ c φ) = topMap ρ Δ c (fun F => φ (F.image (P1S8.act cs w⁻¹))) := by
  classical
  have hinj (g : W) := act_injective cs g
  have hfacet (g : W) {F : Finset (FussVtx B)} (hF : F ∈ Δ.filter (fun F => F.card = d)) :
      F.image (P1S8.act cs g) ∈ Δ.filter (fun F => F.card = d) := by
    obtain ⟨hF, hd⟩ := Finset.mem_filter.mp hF
    exact Finset.mem_filter.mpr ⟨parking_act cs χ m Δ hΔ g F hF,
      (Finset.card_image_of_injective _ (hinj g)).trans hd⟩
  unfold topMap
  rw [map_sum]
  refine Finset.sum_bij' (fun F _ => F.image (P1S8.act cs w))
    (fun F _ => F.image (P1S8.act cs w⁻¹)) (fun _ hF => hfacet w hF)
    (fun _ hF => hfacet w⁻¹ hF) (fun F _ => image_act_inv cs w F)
    (fun F _ => by simpa only [inv_inv] using image_act_inv cs w⁻¹ F) ?_
  intro F hF
  obtain ⟨hF, hd⟩ := Finset.mem_filter.mp hF
  have hI := parking_act cs χ m Δ hΔ w F hF
  dsimp only
  rw [image_act_inv cs w F, delta_image_act cs ρ c w hc F hd
    (parking_rank cs χ m Δ hΔ ρ hρ F hF) (parking_rank cs χ m Δ hΔ ρ hρ _ hI)]
  simp only [map_smul]
  change φ F • (delta ρ c F • f (redAlg Δ c (∏ v ∈ F, MvPolynomial.X v))) =
    φ F • (delta ρ c F • redAlg Δ c (∏ v ∈ F.image (P1S8.act cs w), MvPolynomial.X v))
  simp only [map_prod]
  rw [Finset.prod_image (hinj w).injOn]
  exact congrArg (fun x => φ F • (delta ρ c F • x))
    (Finset.prod_congr rfl fun v _ => hf v)

section Coboundary

open MvPolynomial
variable {B k : Type} [Field k] {d : ℕ}
variable (ρ : ((B →₀ ℝ) × ℕ) → ℕ) (c : Fin (d + 1) → FussVtx B → k)

private noncomputable def ridgeCoeff (S : Finset (FussVtx B)) (i : Fin (d + 1)) : k :=
  if h : S.card = d ∧ Set.InjOn (ρ ∘ lab) ↑S then minorCoeff ρ c S h.1 h.2 i else 0

private theorem ridgeCoeff_zero_on_ridge (S : Finset (FussVtx B)) (hd : S.card = d)
    (hS : Set.InjOn (ρ ∘ lab) ↑S) (v : FussVtx B) (hv : v ∈ S) :
    ∑ i, ridgeCoeff ρ c S i * c i v = 0 := by
  let e := ordered ρ S hd hS
  let j := e.symm ⟨v, hv⟩
  have hj : (e j : FussVtx B) = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) k :=
    Matrix.of fun i => Fin.cases (c i v) (fun a => c i (e a))
  have hdet : A.det = 0 := by
    apply Matrix.det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm
    intro i
    change c i v = c i (e j)
    rw [hj]
  rw [Matrix.det_succ_column_zero] at hdet
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hdet
  have hm : A.submatrix i.succAbove Fin.succ =
      Matrix.of fun (a b : Fin d) => c (i.succAbove a) (e b) := by
    ext a b
    rfl
  rw [hm, ridgeCoeff, dif_pos ⟨hd, hS⟩, minorCoeff]
  change ((-1 : k) ^ i.val * (Matrix.of fun (a b : Fin d) =>
      c (i.succAbove a) (e b)).det) * c i v =
    (-1 : k) ^ i.val * c i v * (Matrix.of fun (a b : Fin d) => c (i.succAbove a) (e b)).det
  ring

private theorem sum_ridge_extensions (Δ : Finset (Finset (FussVtx B))) (S : Finset (FussVtx B))
    (hd : S.card = d) (hS : Set.InjOn (ρ ∘ lab) ↑S) :
    ∑ v ∈ (Δ.biUnion id).filter (fun v => v ∉ S ∧ insert v S ∈ Δ),
      (∑ i, ridgeCoeff ρ c S i * c i v) • redAlg Δ c (∏ u ∈ insert v S, X u) = 0 := by
  let L (v : FussVtx B) := ∑ i, ridgeCoeff ρ c S i * c i v
  let q : MvPolynomial (FussVtx B) k := ∏ u ∈ S, X u
  let U := Δ.biUnion id
  calc
    _ = ∑ v ∈ U.filter (fun v => v ∉ S ∧ insert v S ∈ Δ),
        L v • redAlg Δ c (X v * q) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [red_insert Δ c (Finset.mem_filter.mp hv).2.1]
    _ = ∑ v ∈ U, L v • redAlg Δ c (X v * q) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hn => ?_
      by_cases hvs : v ∈ S
      · have hzero : L v = 0 := ridgeCoeff_zero_on_ridge ρ c S hd hS v hvs
        simp [hzero]
      · have hnf : insert v S ∉ Δ := fun he => hn (Finset.mem_filter.mpr ⟨hv, hvs, he⟩)
        rw [← red_insert Δ c hvs, red_product_nonface Δ c hnf, smul_zero]
    _ = 0 := parameter_combination Δ c (ridgeCoeff ρ c S) q

private theorem topMap_cob_succ (Δ : Finset (Finset (FussVtx B)))
    (hcl : ∀ F ∈ Δ, ∀ S ⊆ F, S ∈ Δ)
    (hr : ∀ F ∈ Δ, Set.InjOn (ρ ∘ lab) ↑F) (ψ : Finset (FussVtx B) → k) :
    topMap ρ Δ c (cob ρ ψ) = 0 := by
  classical
  let Γ := Δ.filter (fun F => F.card = d + 1)
  let R := Δ.filter (fun S => S.card = d)
  let E (S : Finset (FussVtx B)) := (Δ.biUnion id).filter (fun v => v ∉ S ∧ insert v S ∈ Δ)
  let a (F : Finset (FussVtx B)) (v : FussVtx B) :=
    ψ (F.erase v) • (((-1 : k) ^ rk ρ F v * delta ρ c F) • redAlg Δ c (∏ u ∈ F, X u))
  let b (S : Finset (FussVtx B)) (v : FussVtx B) :=
    ψ S • ((∑ i, ridgeCoeff ρ c S i * c i v) • redAlg Δ c (∏ u ∈ insert v S, X u))
  calc
    topMap ρ Δ c (cob ρ ψ) = ∑ F ∈ Γ, ∑ v ∈ F, a F v := by
      unfold topMap
      refine Finset.sum_congr rfl fun F _ => ?_
      unfold cob
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun v _ => ?_
      change _ • (delta ρ c F • redAlg Δ c _) = a F v
      dsimp only [a]
      simp only [smul_smul]
      congr 1
      ring
    _ = ∑ S ∈ R, ∑ v ∈ E S, b S v := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩)
        (fun x _ => ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hF, hv⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hF, hd⟩ := Finset.mem_filter.mp hF
        have he : (x.1.erase x.2).card = d := by simp [Finset.card_erase_of_mem hv, hd]
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hcl _ hF _ (Finset.erase_subset _ _), he⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hF, hv⟩, by simp,
            by rwa [Finset.insert_erase hv]⟩⟩
      · intro x hx
        obtain ⟨hS, hv⟩ := Finset.mem_sigma.mp hx
        obtain ⟨_, hd⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, hn, hF⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hF, by simp [Finset.card_insert_of_notMem hn, hd]⟩,
          Finset.mem_insert_self _ _⟩
      · rintro ⟨F, v⟩ h
        have hv := (Finset.mem_sigma.mp h).2
        change (⟨insert v (F.erase v), v⟩ : Σ _ : Finset (FussVtx B), FussVtx B) = ⟨F, v⟩
        rw [Finset.insert_erase hv]
      · rintro ⟨S, v⟩ h
        have hn := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2.1
        change (⟨(insert v S).erase v, v⟩ : Σ _ : Finset (FussVtx B), FussVtx B) = ⟨S, v⟩
        rw [Finset.erase_insert hn]
      · intro x hx
        obtain ⟨hF, hv⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hF, hd⟩ := Finset.mem_filter.mp hF
        have he : (x.1.erase x.2).card = d := by simp [Finset.card_erase_of_mem hv, hd]
        have hR := hr (x.1.erase x.2) (hcl x.1 hF _ (Finset.erase_subset _ _))
        dsimp only [a, b]
        rw [Finset.insert_erase hv, signed_delta ρ c x.1 hd (hr _ hF) x.2 hv he hR]
        have hgood : (x.1.erase x.2).card = d ∧ Set.InjOn (ρ ∘ lab) ↑(x.1.erase x.2) := ⟨he, hR⟩
        simp only [ridgeCoeff, dif_pos hgood]
    _ = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      obtain ⟨hS, hd⟩ := Finset.mem_filter.mp hS
      dsimp only [b]
      rw [← Finset.smul_sum, sum_ridge_extensions ρ c Δ S hd (hr _ hS), smul_zero]

theorem topMap_cob_zero {n : ℕ} (Δ : Finset (Finset (FussVtx B)))
    (c : Fin n → FussVtx B → k) (hcl : ∀ F ∈ Δ, ∀ S ⊆ F, S ∈ Δ)
    (hr : ∀ F ∈ Δ, Set.InjOn (ρ ∘ lab) ↑F) (ψ : Finset (FussVtx B) → k) :
    topMap ρ Δ c (cob ρ ψ) = 0 := by
  classical
  cases n with
  | zero =>
      unfold topMap
      refine Finset.sum_eq_zero fun F hF => ?_
      rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hF).2]
      simp [cob]
  | succ n => exact topMap_cob_succ ρ c Δ hcl hr ψ

end Coboundary

section Shelling

open MvPolynomial
variable {B k : Type} [Field k] {d N : ℕ}
variable {Δ : Finset (Finset (FussVtx B))} {F R : ℕ → Finset (FussVtx B)}

private theorem shell_first (h : P5P71S.IvShellData Δ d N F R) {i : ℕ} (hi : i < N) :
    F i ∈ Δ ∧ ∀ j < i, ¬ F i ⊆ F j :=
  ((h.1 i hi).2.2 (F i) (Finset.Subset.refl _)).2 (h.1 i hi).2.1

private theorem shell_facet_bijective (h : P5P71S.IvShellData Δ d N F R) :
    Function.Injective (fun i : Fin N => F i) ∧
    ∀ G ∈ Δ, G.card = d → ∃ i : Fin N, F i = G := by
  constructor
  · intro i j he
    change F i = F j at he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ((shell_first h j.2).2 i hij (by rw [he])).elim
    · rfl
    · exact ((shell_first h i.2).2 j hji (by rw [he])).elim
  · intro G hG hd
    obtain ⟨i, hi, hsub⟩ := h.2 G hG
    exact ⟨⟨i, hi⟩, (Finset.eq_of_subset_of_card_le hsub (by rw [(h.1 i hi).1, hd])).symm⟩

private theorem independent_unimod (c : Fin d → FussVtx B → k) (G : Finset (FussVtx B))
    (hd : G.card = d) (hc : LinearIndependent k (fun v : G => fun i => c i v)) :
    P5P71S.Unimod c G := by
  let e : G ≃ Fin d := Fintype.equivOfCardEq (by simp [hd])
  let h := hc.comp e.symm e.symm.injective
  refine ⟨basisOfPiSpaceOfLinearIndependent h, e, e.injective, fun v => ?_⟩
  rw [coe_basisOfPiSpaceOfLinearIndependent]
  change (fun i => c i (e.symm (e v))) = _
  rw [e.symm_apply_apply]

private theorem reduced_restriction_independent (c : Fin d → FussVtx B → k)
    (h : P5P71S.IvShellData Δ d N F R) (hcl : ∀ S ∈ Δ, ∀ T ⊆ S, T ∈ Δ)
    (hc : ∀ G ∈ Δ, G.card = d → LinearIndependent k (fun v : G => fun i => c i v))
    (γ : Fin N → k)
    (hz : ∑ i : Fin N, γ i • redAlg Δ c (∏ v ∈ R i, X v) = 0) :
    ∀ i, γ i = 0 := by
  let E (p : Fin N → MvPolynomial (Fin d) k) : P5P71S.FaceRing k Δ :=
    ∑ i : Fin N, aeval (P5P71S.theta Δ c) (p i) * P5P71S.xmon k Δ (R i)
  have hE : Function.Bijective E :=
    P5P71S.unitProof_P5P71S k (FussVtx B) Δ d N F R c hcl h
      (fun i hi => independent_unimod c (F i) (h.1 i hi).1 (hc _ (shell_first h hi).1 (h.1 i hi).1))
  have hred : faceQuotient Δ c (E (fun i => C (γ i))) = 0 := by
    unfold E
    rw [map_sum, ← hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_C, ← Algebra.smul_def, map_smul]
    rfl
  have hm : E (fun i => C (γ i)) ∈ Ideal.span (Set.range (P5P71S.theta Δ c)) := by
    have hm' : Ideal.Quotient.mk (Ideal.span (Set.range (P5P71S.theta Δ c)))
        (E (fun i => C (γ i))) = 0 := hred
    exact Ideal.Quotient.eq_zero_iff_mem.mp hm'
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  choose q hq using fun l => hE.2 (b l)
  have he : E (fun i => ∑ l : Fin d, q l i * X l) = E (fun i => C (γ i)) := by
    calc
      _ = ∑ i : Fin N, ∑ l : Fin d,
          (aeval (P5P71S.theta Δ c) (q l i) * P5P71S.xmon k Δ (R i)) *
            P5P71S.theta Δ c l := by
        simp only [E, map_sum, map_mul, aeval_X, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : Fin d, E (q l) * P5P71S.theta Δ c l := by
        rw [Finset.sum_comm]
        simp only [E, Finset.sum_mul]
      _ = _ := by simpa only [hq] using hb
  intro j
  have hj := congrArg (fun p : Fin N → MvPolynomial (Fin d) k => constantCoeff (p j)) (hE.1 he)
  simpa using hj.symm

private noncomputable def topLinear (ρ : ((B →₀ ℝ) × ℕ) → ℕ)
    (Δ : Finset (Finset (FussVtx B))) (c : Fin d → FussVtx B → k) :
    (Finset (FussVtx B) → k) →ₗ[k] P1LEV.ArtRed k Δ c where
  toFun := topMap ρ Δ c
  map_add' φ ψ := by
    simp only [topMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a φ := by
    simp only [topMap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      smul_smul, mul_assoc]

private theorem cob_add (ρ : ((B →₀ ℝ) × ℕ) → ℕ) (ψ η : Finset (FussVtx B) → k)
    (S : Finset (FussVtx B)) : cob ρ (ψ + η) S = cob ρ ψ S + cob ρ η S := by
  simp only [cob, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem shell_eliminate (ρ : ((B →₀ ℝ) × ℕ) → ℕ)
    (h : P5P71S.IvShellData Δ d N F R) (φ : Finset (FussVtx B) → k) :
    ∃ ψ : Finset (FussVtx B) → k, ∀ i < N, R i ≠ F i → φ (F i) - cob ρ ψ (F i) = 0 := by
  classical
  have step (n : ℕ) (hn : n ≤ N) :
      ∃ ψ : Finset (FussVtx B) → k, ∀ i < n, R i ≠ F i → φ (F i) - cob ρ ψ (F i) = 0 := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
        obtain ⟨ψ, hψ⟩ := ih (by omega)
        have hnN : n < N := by omega
        by_cases hr : R n = F n
        · exact ⟨ψ, fun i hi hne => hψ i (by
            have : i ≠ n := by rintro rfl; exact hne hr
            omega) hne⟩
        have hsub := (h.1 n hnN).2.1
        have hnsub : ¬ F n ⊆ R n := fun hs => hr (Finset.Subset.antisymm hsub hs)
        obtain ⟨v, hv, hvR⟩ := Finset.not_subset.mp hnsub
        let S := (F n).erase v
        have hS : R n ⊆ S := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun he => hvR (he ▸ hx), hsub hx⟩
        have hfirst := ((h.1 n hnN).2.2 S (Finset.erase_subset v (F n))).2 hS
        let s : k := (-1) ^ rk ρ (F n) v
        let m := s⁻¹ * (φ (F n) - cob ρ ψ (F n))
        let η (T : Finset (FussVtx B)) : k := if T = S then m else 0
        have hprev (i : ℕ) (hi : i < n) : cob ρ η (F i) = 0 := by
          unfold cob
          refine Finset.sum_eq_zero fun u _ => ?_
          have hne : (F i).erase u ≠ S := fun e => hfirst.2 i hi (e ▸ Finset.erase_subset _ _)
          simp [η, hne]
        have hstep : cob ρ η (F n) = φ (F n) - cob ρ ψ (F n) := by
          unfold cob
          rw [Finset.sum_eq_single v]
          · have hs : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
            change s * η S = _
            rw [show η S = m by simp [η]]
            dsimp only [m]
            rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
            rfl
          · intro u _ hne
            have hs : (F n).erase u ≠ S := by
              intro he
              have hmem : v ∈ (F n).erase u := Finset.mem_erase.mpr ⟨Ne.symm hne, hv⟩
              exact (Finset.mem_erase.mp (he ▸ hmem)).1 rfl
            simp [η, hs]
          · exact fun hn => (hn hv).elim
        refine ⟨ψ + η, fun i hi hne => ?_⟩
        rw [cob_add]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · rw [hprev i hi, add_zero]
          exact hψ i hi hne
        · rw [hstep]
          ring
  exact step N le_rfl

theorem topMap_kernel (ρ : ((B →₀ ℝ) × ℕ) → ℕ) (c : Fin d → FussVtx B → k)
    (h : P5P71S.IvShellData Δ d N F R) (hcl : ∀ S ∈ Δ, ∀ T ⊆ S, T ∈ Δ)
    (hc : ∀ G ∈ Δ, G.card = d → LinearIndependent k (fun v : G => fun i => c i v))
    (hr : ∀ S ∈ Δ, Set.InjOn (ρ ∘ lab) ↑S) (φ : Finset (FussVtx B) → k)
    (hφ : topMap ρ Δ c φ = 0) :
    ∃ ψ : Finset (FussVtx B) → k, ∀ G ∈ Δ, G.card = d → φ G = cob ρ ψ G := by
  classical
  obtain ⟨ψ, hψ⟩ := shell_eliminate ρ h φ
  let ξ : Finset (FussVtx B) → k := φ - cob ρ ψ
  have hz : topMap ρ Δ c ξ = 0 := by
    change topLinear ρ Δ c (φ - cob ρ ψ) = 0
    rw [map_sub]
    change topMap ρ Δ c φ - topMap ρ Δ c (cob ρ ψ) = 0
    rw [hφ, topMap_cob_zero ρ Δ c hcl hr, sub_zero]
  obtain ⟨hfinj, hfsurj⟩ := shell_facet_bijective h
  have hsum : (∑ i : Fin N, ξ (F i) •
      (delta ρ c (F i) • redAlg Δ c (∏ v ∈ F i, X v))) = 0 := by
    rw [← hz]
    unfold topMap
    exact Finset.sum_bij (fun i _ => F i)
      (fun i _ => Finset.mem_filter.mpr ⟨(shell_first h i.2).1, (h.1 i i.2).1⟩)
      (fun _ _ _ _ he => hfinj he)
      (fun G hG => by
        obtain ⟨hG, hd⟩ := Finset.mem_filter.mp hG
        obtain ⟨i, hi⟩ := hfsurj G hG hd
        exact ⟨i, Finset.mem_univ _, hi⟩)
      (fun _ _ => rfl)
  have hsum' : (∑ i : Fin N, (ξ (F i) * delta ρ c (F i)) •
      redAlg Δ c (∏ v ∈ R i, X v)) = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hRi : R i = F i
    · rw [hRi, smul_smul]
    · have he : ξ (F i) = 0 := hψ i i.2 hRi
      simp [he]
  have hγ := reduced_restriction_independent c h hcl hc _ hsum'
  refine ⟨ψ, fun G hG hd => ?_⟩
  obtain ⟨i, rfl⟩ := hfsurj G hG hd
  have hδ := delta_ne_zero_of_independent ρ c (F i) hd (hr _ hG) (hc _ hG hd)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hγ i)).resolve_right hδ)

private theorem facet_coordinates (c : Fin d → FussVtx B → k) (G : Finset (FussVtx B))
    (hd : G.card = d) (hc : LinearIndependent k (fun v : G => fun i => c i v))
    (v : FussVtx B) (hv : v ∈ G) :
    ∃ a : Fin d → k, ∀ u ∈ G, ∑ i, a i * c i u = if u = v then 1 else 0 := by
  obtain ⟨b, e, he, hb⟩ := independent_unimod c G hd hc
  refine ⟨fun i => b.repr (Pi.single i 1) (e ⟨v, hv⟩), fun u hu => ?_⟩
  have hx := congrArg (fun z => b.repr z (e ⟨v, hv⟩)) (pi_eq_sum_univ' (b (e ⟨u, hu⟩)))
  simp only [Module.Basis.repr_self, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul] at hx
  calc
    _ = ∑ i, b (e ⟨u, hu⟩) i * b.repr (Pi.single i 1) (e ⟨v, hv⟩) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb, mul_comm]
    _ = Finsupp.single (e ⟨u, hu⟩) (1 : k) (e ⟨v, hv⟩) := hx.symm
    _ = _ := by
      have h : e ⟨u, hu⟩ = e ⟨v, hv⟩ ↔ u = v :=
        ⟨fun heq => congrArg Subtype.val (he heq), fun heq => congrArg e (Subtype.ext heq)⟩
      simp only [Finsupp.single_apply, h]

private theorem facet_in_top_image (ρ : ((B →₀ ℝ) × ℕ) → ℕ)
    (c : Fin d → FussVtx B → k) (G : Finset (FussVtx B)) (hG : G ∈ Δ) (hd : G.card = d)
    (hδ : delta ρ c G ≠ 0) :
    redAlg Δ c (∏ v ∈ G, X v) ∈ (topLinear ρ Δ c).range := by
  classical
  refine ⟨fun S => if S = G then (delta ρ c G)⁻¹ else 0, ?_⟩
  change topMap ρ Δ c (fun S => if S = G then (delta ρ c G)⁻¹ else 0) = _
  unfold topMap
  rw [Finset.sum_eq_single G]
  · simp only [ite_true, smul_smul, inv_mul_cancel₀ hδ, one_smul]
    rfl
  · intro S _ hne
    simp [hne]
  · exact fun h => (h (Finset.mem_filter.mpr ⟨hG, hd⟩)).elim

theorem topMap_onto (ρ : ((B →₀ ℝ) × ℕ) → ℕ) (c : Fin d → FussVtx B → k)
    (h : P5P71S.IvShellData Δ d N F R)
    (hc : ∀ G ∈ Δ, G.card = d → LinearIndependent k (fun v : G => fun i => c i v))
    (hr : ∀ S ∈ Δ, Set.InjOn (ρ ∘ lab) ↑S) :
    ∀ z ∈ P1LEV.degPart k Δ c d, ∃ φ, topMap ρ Δ c φ = z := by
  classical
  let T := (topLinear ρ Δ c).range
  have hm (n : ℕ) : ∀ s : FussVtx B →₀ ℕ, d - s.support.card = n →
      s.sum (fun _ x => x) = d → redAlg Δ c (monomial s 1) ∈ T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro s hn hdeg
        by_cases hface : s.support ∈ Δ
        · obtain ⟨i, hi, hsub⟩ := h.2 s.support hface
          have hF := (shell_first h hi).1
          have hFd := (h.1 i hi).1
          have hle : s.support.card ≤ d := (Finset.card_le_card hsub).trans_eq hFd
          have hdeg' : ∑ u ∈ s.support, s u = d := hdeg
          have hpos (u : FussVtx B) (hu : u ∈ s.support) : 1 ≤ s u :=
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
          by_cases hd : s.support.card = d
          · have hone (u : FussVtx B) (hu : u ∈ s.support) : s u = 1 := by
              by_contra hne
              have hlt : (∑ v ∈ s.support, (1 : ℕ)) < ∑ v ∈ s.support, s v :=
                Finset.sum_lt_sum hpos ⟨u, hu, lt_of_le_of_ne (hpos u hu) (fun he => hne he.symm)⟩
              simp [hdeg', hd] at hlt
            have hs : s = ∑ u ∈ s.support, Finsupp.single u 1 := by
              ext u
              rw [P5P71S.tsum_apply]
              split_ifs with hu
              · exact hone u hu
              · exact Finsupp.notMem_support_iff.mp hu
            have hp : (monomial s 1 : MvPolynomial (FussVtx B) k) = ∏ u ∈ s.support, X u := by
              rw [P5P71S.prodX_eq]
              exact congrArg (fun t => monomial t (1 : k)) hs
            rw [hp]
            exact facet_in_top_image ρ c _ hface hd
              (delta_ne_zero_of_independent ρ c _ hd (hr _ hface) (hc _ hface hd))
          · obtain ⟨v, hv, hv₂⟩ : ∃ v ∈ s.support, 1 < s v := by
              by_contra! hnone
              have he : (∑ u ∈ s.support, s u) = ∑ u ∈ s.support, (1 : ℕ) :=
                Finset.sum_congr rfl fun u hu => le_antisymm (hnone u hu) (hpos u hu)
              exact hd (by simpa [hdeg'] using he.symm)
            obtain ⟨a, ha⟩ := facet_coordinates c (F i) hFd (hc _ hF hFd) v (hsub hv)
            let t := s - Finsupp.single v 1
            have ht : t + Finsupp.single v 1 = s := by
              apply tsub_add_cancel_of_le
              rw [Finsupp.le_def]
              intro u
              by_cases hu : u = v
              · subst u
                simpa using hv₂.le
              · simp [Finsupp.single_apply, Ne.symm hu]
            have htS : t.support = s.support := by
              ext u
              simp only [t, Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hu : v = u
              · subst u
                simp only [ite_true]
                omega
              · simp [hu]
            have hdeg_add (u : FussVtx B) :
                (t + Finsupp.single u 1).sum (fun _ x => x) = t.sum (fun _ x => x) + 1 := by
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index (by rfl)]
            have htdeg : t.sum (fun _ x => x) + 1 = d := by rw [← hdeg_add v, ht, hdeg]
            let U := Δ.biUnion id
            let L (u : FussVtx B) := ∑ j, a j * c j u
            let Xn (u : FussVtx B) := redAlg Δ c (monomial (t + Finsupp.single u 1) 1)
            have hX (u : FussVtx B) : Xn u = redAlg Δ c (X u * monomial t 1) := by
              unfold Xn
              rw [MvPolynomial.monomial_add_single, pow_one, mul_comm]
            have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨_, hface, hv⟩
            have hmem : ∑ u ∈ U.erase v, L u • Xn u ∈ T := by
              refine Submodule.sum_mem T fun u hu => ?_
              by_cases huS : u ∈ s.support
              · have hzero : L u = 0 := (ha u (hsub huS)).trans (if_neg (Finset.mem_erase.mp hu).1)
                rw [hzero, zero_smul]
                exact T.zero_mem
              · apply Submodule.smul_mem T
                have hsu : (t + Finsupp.single u 1).support = insert u s.support := by
                  rw [Finsupp.support_add_eq_union, htS, Finsupp.support_single_ne_zero _ one_ne_zero,
                    Finset.union_comm, Finset.singleton_union]
                have hlt : d - (t + Finsupp.single u 1).support.card < n := by
                  rw [hsu, Finset.card_insert_of_notMem huS]
                  omega
                exact ih _ hlt _ rfl ((hdeg_add u).trans htdeg)
            have hrel : ∑ u ∈ U, L u • Xn u = 0 := by
              simp only [hX, U, L]
              exact parameter_combination Δ c a (monomial t 1)
            have hsplit := (Finset.sum_erase_add U (fun u => L u • Xn u) hvU).trans hrel
            have hLv : L v = 1 := (ha v (hsub hv)).trans (if_pos rfl)
            have hXv : Xn v = redAlg Δ c (monomial s 1) := congrArg (fun z => redAlg Δ c (monomial z 1)) ht
            change (∑ u ∈ U.erase v, L u • Xn u) + L v • Xn v = 0 at hsplit
            rw [hLv, one_smul, hXv] at hsplit
            rw [eq_neg_of_add_eq_zero_right hsplit]
            exact T.neg_mem hmem
        · rw [red_monomial_nonface Δ c hface]
          exact T.zero_mem
  have hle : P1LEV.degPart k Δ c d ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    exact hm _ s rfl hs
  exact fun z hz => hle hz

end Shelling

private theorem parking_shelling {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (Δ : Finset (Finset (FussVtx B)))
    (hΔ : Δ = cpfL cs χ m ∨ Δ = P1T51B.cpfPos cs χ m) :
    F1.IsComplex Δ ∧ ∃ N F R, P5P71S.IvShellData Δ (Fintype.card B) N F R := by
  rcases hΔ with rfl | rfl
  · obtain ⟨ρ, hr, _⟩ := HXP1T62PAux.positiveOrdering cs (P1T51B.swapC χ) m hm
    have hρ : IsLabOrd cs χ m ρ := by simpa only [HXP1T51BAux.Half.swap_swap] using hr
    obtain ⟨N, Cs, zs, hL⟩ := P1LISTX.unitProof_P1LISTX B W M cs hirr χ m hm ρ hρ
    exact ⟨P1FCP.cpfL_isComplex cs χ m, N, _, _, P1FCP.ivData_paper P1MIN6.thm52_proved
      P1MIN4.lem43b_proved M cs hirr χ m hm ρ hρ N Cs zs hL⟩
  · have hcl := HXP1T62PAux.positiveComplex cs χ m
    obtain ⟨N, F, R, h, _⟩ := HXP1T62PAux.allPrescribed cs χ m hm ∅ hcl.1
    exact ⟨hcl, N, F, R, h⟩

end HXP1S84IAux

theorem P1S8.unitProof_P1S84I : P1S8.UNIT_P1S84I := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ k _ c Δ hΔ hc hInv
  obtain ⟨hcl, N, F, R, h⟩ := HXP1S84IAux.parking_shelling cs hirr χ m hm Δ hΔ
  have hr := HXP1S84IAux.parking_rank cs χ m Δ hΔ ρ hρ
  refine ⟨fun G hG hd => HXP1S84IAux.delta_ne_zero_of_independent ρ c G hd (hr G hG) (hc G hG hd),
    HXP1S84IAux.topMap_cob_zero ρ Δ c hcl.2 hr, HXP1S84IAux.topMap_onto ρ c h hc hr,
    HXP1S84IAux.topMap_kernel ρ c h hcl.2 hc hr, ?_⟩
  intro w f hf φ
  exact HXP1S84IAux.topMap_equivariant cs χ Δ hΔ ρ hρ c w (fun i v => hInv i w v) f hf φ
