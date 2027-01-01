/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5P45

open F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `P_T`: the elements of `W` fixing `x_a` for every `a ∈ T`. -/
def PT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) : Set W :=
  {g | ∀ a ∈ T, CoxeterSystem.geometricRepresentation cs g (xv χ a) = xv χ a}

/-- `u_T`: the product of the simple reflections `s_j` with `j ∈ J` (colour `false`) and `-α_j ∉ T` (they commute). -/
noncomputable def uT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) : W :=
  (((Finset.univ : Finset B).filter fun j => χ.colour j = false ∧ -simpleRoot j ∉ T).toList.map cs.simple).prod

/-- The set `u_T P_T`. -/
def uPT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) : Set W :=
  {x | ∃ p ∈ PT χ T, x = uT χ T * p}

/-- `N_T(w)`: the number of cosets `g P_T` with `g⁻¹ w g ∈ u_T P_T`. -/
noncomputable def NT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) (w : W) : ℕ :=
  Set.ncard ((fun g : W => {x : W | ∃ p ∈ PT χ T, x = g * p}) '' {g : W | g⁻¹ * w * g ∈ uPT χ T})

/-- The induced class function: `(Ind_L ψ)(w) = (1/|L|) ∑_{g ∈ W} ψ°(g⁻¹ w g)`, `ψ°` = `ψ` on `L` and `0` outside. -/
noncomputable def indCF [Finite W] (L : Set W) (ψ : W → ℚ) (w : W) : ℚ :=
  letI : Fintype W := Fintype.ofFinite W
  (1 / (Set.ncard L : ℚ)) * ∑ g : W, if g⁻¹ * w * g ∈ L then ψ (g⁻¹ * w * g) else 0

/-- Proposition 4.5 (night). -/
def P45 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), ∀ T ∈ gammaC χ, T.image (Sphi χ) = T →
      (uT χ T ∈ PT χ T → ∀ w : W, (NT χ T w : ℚ) = indCF (PT χ T) (fun _ => 1) w) ∧
      (uT χ T ∉ PT χ T → ∀ w : W, (NT χ T w : ℚ) =
          indCF (PT χ T ∪ uPT χ T) (fun _ => 1) w -
            indCF (PT χ T ∪ uPT χ T) (fun x => if x ∈ PT χ T then 1 else -1) w) ∧
      ∀ w x : W, NT χ T (x * w * x⁻¹) = NT χ T w

def UNIT_P5P45 : Prop := P45

end P5P45

open F16 P5P45 Classical
open scoped Pointwise

namespace HXP5P45Aux

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  [Fintype B] [Finite W]

/-- On a face, the twist takes each label point to the signed point of its reflected label. -/
theorem twist_on_point (χ : Bicolouring cs) {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ)
    {a : B →₀ ℝ} (ha : a ∈ T) :
    ρ cs (uT χ T) (xv χ a) = F44.JvS.signS χ a • xv χ (Sphi χ a) := by
  classical
  by_cases hw : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  · rw [F44.JvS.signS, ite_eq_left hw, one_smul]
    obtain ⟨i, hi, rfl⟩ := hw
    rw [F44.Vert.sphi_white χ hi]
    unfold uT
    apply F44.JvS.list_prod_fix
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hjw, hjT⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    have hji : j ≠ i := by
      rintro rfl
      exact hjT ha
    exact F44.Orth.simple_fix_white cs χ _ hjw (F44.JvS.neg_simpleRoot_apply_ne hji)
  · have hS : Sphi χ a = ρ cs (χ.prod true) a :=
      F47.Shared.sphi_of_not_mem_lev_zero χ (fun h => hw ((F44.Bridge.mem_lev_zero χ a).mp h))
    rw [F44.JvS.signS, ite_eq_right hw, neg_one_smul, hS, (F44.Bridge.x_comm cs χ a).1, neg_neg]
    let K := Finset.univ.filter (fun j => χ.colour j = false ∧ -simpleRoot j ∉ T)
    have hK : ∀ j ∈ K, χ.colour j = false := fun _ hj => (Finset.mem_filter.mp hj).2.1
    change ρ cs (K.toList.map cs.simple).prod _ = _
    rw [F58.BaseApi.zJ0_apply cs χ K false hK, F44.Bridge.prod_apply]
    congr 1
    apply Finset.sum_subset
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK j hj⟩
    · intro j hj hjK
      have hjw := (Finset.mem_filter.mp hj).2
      have hjT : -simpleRoot j ∈ T := by
        by_contra hout
        exact hjK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjw, hout⟩)
      have hface := (CpfApi.mem_gammaC_iff χ T).mp hT
      have hne : -simpleRoot j ≠ a := fun e => hw ⟨j, hjw, e.symm⟩
      have hz := (F49.C1Api.compat_neg_simple cs χ j a (hface.1 ha)).mp
        (hface.2 _ hjT a ha hne)
      simp [(F44.Orth.orth cs χ a).1 j hjw, hz]

/-- Stability of the face makes conjugation by its twist preserve the pointwise stabilizer. -/
theorem stabilizer_of_stable_face [DecidableEq B] (χ : Bicolouring cs) {T : Finset (B →₀ ℝ)}
    (hT : T ∈ gammaC χ) (hST : T.image (Sphi χ) = T) :
    ∃ H : Subgroup W, (H : Set W) = PT χ T ∧
      ∀ p ∈ H, (uT χ T)⁻¹ * p * uT χ T ∈ H := by
  classical
  let H : Subgroup W :=
    { carrier := PT χ T
      one_mem' := fun a _ => Glue.geometricRepresentation_one_apply cs (xv χ a)
      mul_mem' := by
        intro p q hp hq a ha
        rw [Glue.geometricRepresentation_mul_apply, hq a ha, hp a ha]
      inv_mem' := by
        intro p hp a ha
        calc
          ρ cs p⁻¹ (xv χ a) = ρ cs p⁻¹ (ρ cs p (xv χ a)) := congrArg _ (hp a ha).symm
          _ = xv χ a := Glue.geometricRepresentation_inv_apply_apply cs p _ }
  refine ⟨H, rfl, ?_⟩
  intro p hp a ha
  have hSa : Sphi χ a ∈ T := hST ▸ Finset.mem_image_of_mem (Sphi χ) ha
  simp only [Glue.geometricRepresentation_mul_apply]
  have hfix : ρ cs p (ρ cs (uT χ T) (xv χ a)) = ρ cs (uT χ T) (xv χ a) := by
    rw [twist_on_point χ hT ha, map_smul, hp (Sphi χ a) hSa]
  rw [hfix, Glue.geometricRepresentation_inv_apply_apply]

/-- Each coset that passes the conjugacy test contributes one representative per element of `H`. -/
theorem count_representatives {G : Type} [Group G] [Fintype G] (H : Subgroup G) (u : G)
    (hn : ∀ p ∈ H, u⁻¹ * p * u ∈ H) (w : G) :
    ((fun g : G => g • (H : Set G)) '' {g : G | g⁻¹ * w * g ∈ u • (H : Set G)}).ncard *
        (H : Set G).ncard =
      (Finset.univ.filter fun g : G => g⁻¹ * w * g ∈ u • (H : Set G)).card := by
  classical
  let c (g : G) := g • (H : Set G)
  let good := Finset.univ.filter fun g : G => g⁻¹ * w * g ∈ c u
  have mem_good (g : G) : g ∈ good ↔ g⁻¹ * w * g ∈ c u := by simp [good]
  have stable (g : G) (hg : g ∈ good) (p : G) (hp : p ∈ H) : g * p ∈ good := by
    have hq := (mem_leftCoset_iff u).mp ((mem_good g).mp hg)
    apply (mem_good _).mpr
    apply (mem_leftCoset_iff u).mpr
    rw [show u⁻¹ * ((g * p)⁻¹ * w * (g * p)) =
      (u⁻¹ * p⁻¹ * u) * (u⁻¹ * (g⁻¹ * w * g)) * p by group]
    exact H.mul_mem (H.mul_mem (hn p⁻¹ (H.inv_mem hp)) hq) hp
  have fiber (s) (hs : s ∈ good.image c) :
      (good.filter fun g => c g = s).card = (H : Set G).ncard := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
    have he : (good.filter fun k => c k = c g) = (H : Set G).toFinset.image (g * ·) := by
      ext k
      constructor
      · intro hk
        have hp := (leftCoset_eq_iff H).mp (Finset.mem_filter.mp hk).2.symm
        exact Finset.mem_image.mpr ⟨g⁻¹ * k, Set.mem_toFinset.mpr hp, by simp⟩
      · intro hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        have hp' := Set.mem_toFinset.mp hp
        refine Finset.mem_filter.mpr ⟨stable g hg p hp', ?_⟩
        exact ((leftCoset_eq_iff H).mpr (show g⁻¹ * (g * p) ∈ H by simpa using hp')).symm
    rw [he, Finset.card_image_of_injective _ (mul_right_injective g)]
    exact (Set.ncard_eq_toFinset_card' _).symm
  have hgood : (good : Set G) = {g : G | g⁻¹ * w * g ∈ c u} := Set.ext mem_good
  change (c '' {g : G | g⁻¹ * w * g ∈ c u}).ncard * (H : Set G).ncard = good.card
  rw [← hgood, ← Finset.coe_image, Set.ncard_coe_finset]
  exact (Finset.sum_const_nat fiber).symm.trans (Finset.card_eq_sum_card_image c good).symm

end HXP5P45Aux

theorem P5P45.unitProof_P5P45 : P5P45.UNIT_P5P45 := by
  classical
  intro B W _ _ M _ _ cs _ χ T hT hST
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨H, hH, hn⟩ := HXP5P45Aux.stabilizer_of_stable_face χ hT hST
  let u := uT χ T
  have coset (g : W) : {x : W | ∃ p ∈ PT χ T, x = g * p} = g • (H : Set W) := by
    rw [← hH]
    ext x
    exact ⟨fun ⟨p, hp, he⟩ => ⟨p, hp, he.symm⟩, fun ⟨p, hp, he⟩ => ⟨p, hp, he.symm⟩⟩
  have hU : uPT χ T = u • (H : Set W) := coset u
  have hpos : (0 : ℕ) < (PT χ T).ncard := by
    rw [← hH]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, H.one_mem⟩
  have hden : ((PT χ T).ncard : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have sum_count (w : W) :
      (∑ g : W, if g⁻¹ * w * g ∈ uPT χ T then (1 : ℚ) else 0) =
        (NT χ T w : ℚ) * ((PT χ T).ncard : ℚ) := by
    rw [Finset.sum_boole]
    unfold NT
    simp_rw [coset]
    rw [hU, ← hH]
    exact_mod_cast (HXP5P45Aux.count_representatives H u hn w).symm
  refine ⟨?_, ?_, ?_⟩
  · intro hu w
    have huH : u ∈ (H : Set W) := by rwa [hH]
    have heq : uPT χ T = PT χ T := hU.trans ((leftCoset_mem_leftCoset H huH).trans hH)
    have hc := sum_count w
    rw [heq] at hc
    unfold indCF
    rw [hc]
    field_simp [hden]
  · intro hu w
    have hd : Disjoint (PT χ T) (uPT χ T) := by
      rw [← hH, hU]
      apply Set.disjoint_left.mpr
      rintro _ hy ⟨p, hp, rfl⟩
      apply hu
      rw [← hH]
      simpa using H.mul_mem hy (H.inv_mem hp)
    have hsize : (PT χ T ∪ uPT χ T).ncard = 2 * (PT χ T).ncard := by
      have himage : uPT χ T = (fun p : W => u * p) '' (H : Set W) := hU
      rw [Set.ncard_union_eq hd, himage, Set.ncard_image_of_injective _ (mul_right_injective u),
        hH, two_mul]
    have weight (y : W) :
        (if y ∈ PT χ T ∪ uPT χ T then (1 : ℚ) else 0) -
            (if y ∈ PT χ T ∪ uPT χ T then (if y ∈ PT χ T then 1 else -1) else 0) =
          2 * (if y ∈ uPT χ T then 1 else 0) := by
      by_cases hp : y ∈ PT χ T
      · have hout := Set.disjoint_left.mp hd hp
        simp [Set.mem_union, hp, hout]
      · by_cases hc : y ∈ uPT χ T <;> norm_num [Set.mem_union, hp, hc]
    unfold indCF
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [weight]
    rw [← Finset.mul_sum, sum_count, hsize]
    push_cast
    field_simp [hden]
  · intro w x
    let f (g : W) : ℚ := if g⁻¹ * w * g ∈ uPT χ T then 1 else 0
    have he :
        (∑ g : W, if g⁻¹ * (x * w * x⁻¹) * g ∈ uPT χ T then (1 : ℚ) else 0) =
          ∑ g : W, f g := by
      calc
        _ = ∑ g : W, f (x⁻¹ * g) := by
          apply Finset.sum_congr rfl
          intro g _
          simp only [f, show (x⁻¹ * g)⁻¹ * w * (x⁻¹ * g) = g⁻¹ * (x * w * x⁻¹) * g by group]
        _ = _ := Equiv.sum_comp (Equiv.mulLeft x⁻¹) f
    dsimp only [f] at he
    rw [sum_count, sum_count] at he
    exact_mod_cast (mul_right_cancel₀ hden he)
