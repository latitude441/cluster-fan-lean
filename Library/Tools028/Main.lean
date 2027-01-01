/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Main
public import Library.Base016.Main
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT28

open F1 F2 F16

section Defs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations. `coneOf ρ ∅ = {0}`. -/
def coneOf (ρ : ι → U) (c : Finset ι) : Set U :=
  {x | ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}

/--
every ray of a cone lies in `E`; the rays of a cone are linearly independent; two cones meet in the cone over their
common generators; every point of `E` lies in a cone. -/
def IsCompleteFan (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  IsComplex Φ ∧
    (∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) ∧
    (∀ c ∈ Φ, LinearIndependent ℝ (fun a : c => ρ (a : ι))) ∧
    (∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c')) ∧
    ∀ x ∈ E, ∃ c ∈ Φ, x ∈ coneOf ρ c

end Defs

section Rays

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

/-- The ray of the Coxeter vertex `(t, z W_{B \ {t}})`: `σ(z) ω_t` for the chosen representative `z`. -/
noncomputable def coxRay (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (v : CoxVertex cs) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs v.2.out (ω v.1)

end Rays

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- An element of the maximal parabolic subgroup omitting one node fixes that node's fundamental weight. -/
lemma maxParabolic_fixes_omega (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (t : B) {p : W} (hp : p ∈ maxParabolic cs t) :
    CoxeterSystem.geometricRepresentation cs p (ω t) = ω t := by
  have hp' : p ∈ F9.parabolic cs ({t} : Set B)ᶜ := by
    simpa [F2.maxParabolic, F2.parabolic, F9.parabolic] using hp
  exact ((F9.Glue.fixer_fundamentalWeights cs hω ({t} : Set B) p).mpr hp') t rfl

/-- Each fundamental weight lies in the closed fundamental chamber. -/
lemma omega_mem_closedChamber (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) :
    ω t ∈ F9.closedChamber M := by
  intro i
  change 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) (ω t)
  rw [hω t i]
  split_ifs <;> norm_num

/-- The fundamental weights are linearly independent. -/
lemma omega_linearIndependent (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    LinearIndependent ℝ ω := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have happly := congrArg (CoxeterMatrix.geometricForm M (simpleRoot i)) hg
  rw [map_zero, map_sum] at happly
  have hterm : ∀ a ∈ s, (CoxeterMatrix.geometricForm M (simpleRoot i)) (g a • ω a) =
      if i = a then g a else 0 := by
    intro a _
    rw [map_smul, hω a i, smul_eq_mul]
    split_ifs <;> simp
  have hrewrite : ∑ a ∈ s, (CoxeterMatrix.geometricForm M (simpleRoot i)) (g a • ω a) =
      ∑ a ∈ s, (if i = a then g a else 0) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    exact hterm a ha
  have happly' : ∑ a ∈ s, (if i = a then g a else 0) = 0 := by
    rw [← hrewrite]
    exact happly
  have hsum : ∑ a ∈ s, (if i = a then g a else 0) = g i := by
    rw [Finset.sum_eq_single_of_mem i hi (fun b _ hbi => by rw [ite_eq_right hbi.symm])]
    simp
  rw [hsum] at happly'
  exact happly'

/-- A vertex of the chamber of `z` is `(t, z W_{B \ {t}})`. -/
lemma chamber_eq_mk (cs : CoxeterSystem M W) (z : W) {v : CoxVertex cs} (hv : v ∈ chamber cs z) :
    v = ⟨v.1, (QuotientGroup.mk z : W ⧸ maxParabolic cs v.1)⟩ := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.mp hv
  have ht1 : t = v.1 := congrArg Sigma.fst ht
  cases ht1
  exact ht.symm

/-- The ray does not depend on the representative. -/
theorem coxRay_mk (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) (z : W) :
    coxRay cs ω ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      CoxeterSystem.geometricRepresentation cs z (ω t) := by
  unfold coxRay
  obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul (maxParabolic cs t) z
  rw [hp, Glue.geometricRepresentation_mul_apply]
  rw [maxParabolic_fixes_omega cs ω hω t p.property]

/-- Distinct Coxeter vertices have distinct rays. -/
theorem coxRay_injective (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    Function.Injective (coxRay cs ω) := by
  intro v v' hv
  rcases v with ⟨t, c⟩
  rcases v' with ⟨t', c'⟩
  have hray : CoxeterSystem.geometricRepresentation cs c.out (ω t) =
      CoxeterSystem.geometricRepresentation cs c'.out (ω t') := by
    simpa [coxRay] using hv
  have hmove : CoxeterSystem.geometricRepresentation cs (c'.out⁻¹ * c.out) (ω t) = ω t' := by
    rw [Glue.geometricRepresentation_mul_apply, hray, Glue.geometricRepresentation_inv_apply_apply]
  have hclosed : CoxeterSystem.geometricRepresentation cs (c'.out⁻¹ * c.out) (ω t) ∈
      F9.closedChamber M := by
    rw [hmove]
    exact omega_mem_closedChamber ω hω t'
  have hmemF9 : F9.CoxeterSystem.geometricRepresentation cs (c'.out⁻¹ * c.out) (ω t) ∈
      F9.closedChamber M := by
    simpa [Glue.geometricRepresentation_eq_F9] using hclosed
  have heqF9 := F9.Glue.eq_of_mem_closedChamber cs (omega_mem_closedChamber ω hω t) hmemF9
  have heqσ : CoxeterSystem.geometricRepresentation cs (c'.out⁻¹ * c.out) (ω t) = ω t := by
    simpa [← Glue.geometricRepresentation_eq_F9] using heqF9
  rw [hmove] at heqσ
  have ht : t = t' := by
    have hval : (if t = t' then (1 : ℝ) else 0) = 1 := by
      rw [← hω t' t, heqσ, hω t t]
      simp
    by_contra hne
    exact zero_ne_one ((by simp [hne] : (if t = t' then (1 : ℝ) else 0) = 0).symm.trans hval)
  subst ht
  have hpar : c'.out⁻¹ * c.out ∈ F9.parabolic cs ({t} : Set B)ᶜ :=
    (F9.Glue.fixer_fundamentalWeights cs hω ({t} : Set B) (c'.out⁻¹ * c.out)).mp
      (by
        intro s hs
        have hsl : s = t := by simpa using hs
        subst hsl
        exact hmove)
  have hmemW : c'.out⁻¹ * c.out ∈ maxParabolic cs t := by
    simpa [F2.maxParabolic, F2.parabolic, F9.parabolic] using hpar
  have hc : c = c' := by
    have hmk : (QuotientGroup.mk c'.out : W ⧸ maxParabolic cs t) = QuotientGroup.mk c.out := by
      rw [QuotientGroup.eq]
      exact hmemW
    calc
      c = QuotientGroup.mk c.out := (QuotientGroup.out_eq' c).symm
      _ = QuotientGroup.mk c'.out := hmk.symm
      _ = c' := QuotientGroup.out_eq' c'
  obtain rfl := hc
  rfl

/-- The rays of a chamber are linearly independent. -/
theorem chamber_linearIndependent (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (z : W) :
    LinearIndependent ℝ (fun v : (chamber cs z : Finset (CoxVertex cs)) => coxRay cs ω (v : CoxVertex cs)) := by
  have hωli : LinearIndependent ℝ (fun t : B => CoxeterSystem.geometricRepresentation cs z (ω t)) :=
    (omega_linearIndependent ω hω).map' (CoxeterSystem.geometricRepresentation cs z)
      (LinearMap.ker_eq_bot.mpr (Glue.geometricRepresentation_apply_injective cs z))
  have hinj : Function.Injective
      (fun u : (chamber cs z : Finset (CoxVertex cs)) => (u : CoxVertex cs).1) := by
    intro u₁ u₂ hcol
    apply Subtype.ext
    have h1 := chamber_eq_mk cs z u₁.property
    have h2 := chamber_eq_mk cs z u₂.property
    dsimp at hcol
    rw [h1, h2, hcol]
  have hli := hωli.comp (fun u : (chamber cs z : Finset (CoxVertex cs)) => (u : CoxVertex cs).1) hinj
  have hfun : (fun u : (chamber cs z : Finset (CoxVertex cs)) =>
      CoxeterSystem.geometricRepresentation cs z (ω (u : CoxVertex cs).1)) =
      (fun u : (chamber cs z : Finset (CoxVertex cs)) => coxRay cs ω (u : CoxVertex cs)) := by
    funext u
    rw [chamber_eq_mk cs z u.property]
    exact (coxRay_mk cs ω hω (u : CoxVertex cs).1 z).symm
  rw [← hfun]
  exact hli

/-- A smaller set of rays gives a smaller cone. -/
lemma coneOf_mono {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} (ρ : ι → U)
    {c d : Finset ι} (hcd : c ⊆ d) : coneOf ρ c ⊆ coneOf ρ d := by
  classical
  intro x hx
  obtain ⟨l, hl, rfl⟩ := hx
  refine ⟨fun a => if a ∈ c then l a else 0, ?_, ?_⟩
  · intro a _
    by_cases hac : a ∈ c
    · simpa [hac] using hl a hac
    · simp [hac]
  · have hleft : ∑ a ∈ c, (if a ∈ c then l a else 0) • ρ a = ∑ a ∈ c, l a • ρ a := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [ite_eq_left ha]
    rw [← hleft]
    exact Finset.sum_subset hcd (fun a _ hac => by rw [ite_eq_right hac, zero_smul])

/-- Every face of the Coxeter complex sits in the chamber of a common element. -/
lemma face_subset_chamber (cs : CoxeterSystem M W) {c : Finset (CoxVertex cs)}
    (hc : c ∈ coxeterComplex cs) : ∃ z : W, c ⊆ chamber cs z := by
  classical
  have hface : IsCosetFace (maxParabolic cs) c := by
    unfold coxeterComplex cosetComplex at hc
    rw [Finset.mem_filter] at hc
    exact hc.2
  obtain ⟨_, z, hz⟩ := hface
  refine ⟨z, ?_⟩
  intro v hv
  rcases v with ⟨t, q⟩
  have hq : q = (QuotientGroup.mk z : W ⧸ maxParabolic cs t) := (hz ⟨t, q⟩ hv).symm
  cases hq
  exact Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩

/-- The fundamental weights span the whole root space. -/
lemma omega_span_top (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    Submodule.span ℝ (Set.range ω) = ⊤ := by
  have : FiniteDimensional ℝ (B →₀ ℝ) :=
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).finiteDimensional_of_finite
  have hli := omega_linearIndependent ω hω
  have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range ω)) = Fintype.card B :=
    finrank_span_eq_card hli
  have hdim : Module.finrank ℝ (B →₀ ℝ) = Fintype.card B :=
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ))
  exact Submodule.eq_top_of_finrank_eq (hspan.trans hdim.symm)

/-- Pairing with the simple roots reads the coordinates on the fundamental weights. -/
lemma coord_form (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (x : B →₀ ℝ) :
    x = ∑ t, CoxeterMatrix.geometricForm M (simpleRoot t) x • ω t := by
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ω) := le_of_eq (omega_span_top ω hω).symm
  have hcard : Fintype.card B = Module.finrank ℝ (B →₀ ℝ) :=
    (Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ))).symm
  let b := basisOfTopLeSpanOfCardEqFinrank ω hspan hcard
  have hb : ⇑b = ω := coe_basisOfTopLeSpanOfCardEqFinrank ω hspan hcard
  have hsum : ∑ t, b.repr x t • ω t = x := by simpa [hb] using b.sum_repr x
  have hrepr : ∀ t, b.repr x t = CoxeterMatrix.geometricForm M (simpleRoot t) x := by
    intro t
    have h := congrArg (CoxeterMatrix.geometricForm M (simpleRoot t)) hsum
    rw [map_sum] at h
    have hterm : ∀ i, (CoxeterMatrix.geometricForm M (simpleRoot t)) (b.repr x i • ω i) =
        if t = i then b.repr x i else 0 := by
      intro i
      rw [map_smul, hω i t, smul_eq_mul]
      by_cases hti : t = i
      · simp [hti]
      · simp [hti]
    simp_rw [hterm] at h
    rw [Fintype.sum_eq_single t (fun i hi => by rw [ite_eq_right hi.symm])] at h
    simpa using h
  calc
    x = ∑ t, b.repr x t • ω t := hsum.symm
    _ = ∑ t, CoxeterMatrix.geometricForm M (simpleRoot t) x • ω t := by
      refine Finset.sum_congr rfl ?_
      intro t _
      rw [hrepr t]

/-- `i` lies on the wall of `y` exactly when it pairs to zero with `y`. -/
lemma mem_wall_iff (y : B →₀ ℝ) (i : B) :
    i ∈ F9.wallIndices M y ↔ CoxeterMatrix.geometricForm M (simpleRoot i) y = 0 := by
  simp only [F9.wallIndices, Set.mem_ofPred_eq]
  change CoxeterMatrix.geometricForm M (simpleRoot i) y = 0 ↔ _
  rfl

/-- A larger set of nodes gives a larger parabolic subgroup. -/
lemma parabolic_mono (cs : CoxeterSystem M W) {J K : Set B} (hJK : J ⊆ K) :
    F9.parabolic cs J ≤ F9.parabolic cs K := by
  simp only [F9.parabolic]
  exact Subgroup.closure_mono (Set.image_mono hJK)

/-- Nonnegative coefficients of a vector in the cone of a face, on the chamber that contains it. -/
lemma exists_face_coeff (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    {c : Finset (CoxVertex cs)} {z : W} (hsub : c ⊆ chamber cs z) {x : B →₀ ℝ}
    (hx : x ∈ coneOf (coxRay cs ω) c) :
    ∃ l : B → ℝ, (∀ t, 0 ≤ l t) ∧
      (∀ t, l t ≠ 0 → ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ ∈ c) ∧
      x = ∑ t, l t • CoxeterSystem.geometricRepresentation cs z (ω t) ∧
      ∀ t, l t = CoxeterMatrix.geometricForm M (simpleRoot t)
        (CoxeterSystem.geometricRepresentation cs z⁻¹ x) := by
  classical
  obtain ⟨g, hg, hxeq⟩ := hx
  let vert : B → CoxVertex cs := fun t => ⟨t, QuotientGroup.mk z⟩
  let l : B → ℝ := fun t => if vert t ∈ c then g (vert t) else 0
  have hnn : ∀ t, 0 ≤ l t := by
    intro t
    by_cases ht : vert t ∈ c
    · simpa [l, ht] using hg (vert t) ht
    · simp [l, ht]
  have hsupp : ∀ t, l t ≠ 0 → vert t ∈ c := by
    intro t ht0
    by_contra hnin
    exact ht0 (by simp [l, hnin])
  let e : B ↪ CoxVertex cs := ⟨vert, fun _ _ h => congrArg Sigma.fst h⟩
  have hchamber : chamber cs z = Finset.univ.map e := rfl
  have hxch : x = ∑ v ∈ chamber cs z, (if v ∈ c then g v else 0) • coxRay cs ω v := by
    have hf : ∑ v ∈ c, (if v ∈ c then g v else 0) • coxRay cs ω v =
        ∑ v ∈ chamber cs z, (if v ∈ c then g v else 0) • coxRay cs ω v :=
      Finset.sum_subset hsub (fun v _ hvc => by rw [ite_eq_right hvc, zero_smul])
    have hleft : ∑ v ∈ c, (if v ∈ c then g v else 0) • coxRay cs ω v =
        ∑ v ∈ c, g v • coxRay cs ω v := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      rw [ite_eq_left hv]
    rw [hxeq, ← hleft]
    exact hf
  have hxB : x = ∑ t, l t • coxRay cs ω (vert t) := by
    rw [hchamber, Finset.sum_map] at hxch
    refine hxch.trans (Finset.sum_congr rfl ?_)
    intro t _
    have hev : e t = vert t := rfl
    rw [hev]
  have hxσ : x = ∑ t, l t • CoxeterSystem.geometricRepresentation cs z (ω t) := by
    refine hxB.trans (Finset.sum_congr rfl ?_)
    intro t _
    rw [coxRay_mk cs ω hω t z]
  have hcoord : ∀ t, l t = CoxeterMatrix.geometricForm M (simpleRoot t)
      (CoxeterSystem.geometricRepresentation cs z⁻¹ x) := by
    intro t
    let y := CoxeterSystem.geometricRepresentation cs z⁻¹ x
    have hy : y = ∑ i, l i • ω i := by
      calc
        y = CoxeterSystem.geometricRepresentation cs z⁻¹ x := rfl
        _ = CoxeterSystem.geometricRepresentation cs z⁻¹
            (∑ i, l i • CoxeterSystem.geometricRepresentation cs z (ω i)) :=
          congrArg (CoxeterSystem.geometricRepresentation cs z⁻¹) hxσ
        _ = ∑ i, l i • CoxeterSystem.geometricRepresentation cs z⁻¹
            (CoxeterSystem.geometricRepresentation cs z (ω i)) := by
          rw [map_sum]
          simp only [map_smul]
        _ = ∑ i, l i • ω i := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Glue.geometricRepresentation_inv_apply_apply]
    have hy2 := coord_form ω hω y
    have hcomb : ∑ i, l i • ω i =
        ∑ i, CoxeterMatrix.geometricForm M (simpleRoot i) y • ω i :=
      hy.symm.trans hy2
    simpa [y] using (omega_linearIndependent ω hω).eq_coords_of_eq hcomb t
  exact ⟨l, hnn, hsupp, hxσ, hcoord⟩

/-- the Coxeter complex with the rays `σ(z) ω_t` is a complete simplicial fan in `V`. -/
theorem coxeterFan_isCompleteFan (cs : CoxeterSystem M W) [LinearOrder (CoxVertex cs)] (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) :
    IsCompleteFan (⊤ : Submodule ℝ (B →₀ ℝ)) (coxRay cs ω) (coxeterComplex cs) := by
  refine ⟨coxeterComplex_isComplex cs, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _
    simp
  · intro c hc
    obtain ⟨z, hsub⟩ := face_subset_chamber cs hc
    let incl : {v // v ∈ c} → {v // v ∈ chamber cs z} := fun a => ⟨a.1, hsub a.2⟩
    have hinj : Function.Injective incl := by
      intro a b h
      have hval : (incl a : CoxVertex cs) = incl b := congrArg Subtype.val h
      apply Subtype.ext
      exact hval
    exact (chamber_linearIndependent cs ω hω z).comp incl hinj
  · intro c hc c' hc'
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := face_subset_chamber cs hc
      obtain ⟨z', hz'⟩ := face_subset_chamber cs hc'
      obtain ⟨l, lnn, lsupp, lsum, lform⟩ := exists_face_coeff cs ω hω hz hx.1
      obtain ⟨l', lnn', lsupp', -, lform'⟩ := exists_face_coeff cs ω hω hz' hx.2
      let y := CoxeterSystem.geometricRepresentation cs z⁻¹ x
      let y' := CoxeterSystem.geometricRepresentation cs z'⁻¹ x
      have hyC : y ∈ F9.closedChamber M := by
        intro i
        change 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) y
        rw [← lform i]
        exact lnn i
      have hy'C : y' ∈ F9.closedChamber M := by
        intro i
        change 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) y'
        rw [← lform' i]
        exact lnn' i
      have hmove : CoxeterSystem.geometricRepresentation cs (z⁻¹ * z') y' = y := by
        rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_apply_inv_apply]
      have hyeq : y = y' := by
        have hmem : F9.CoxeterSystem.geometricRepresentation cs (z⁻¹ * z') y' ∈ F9.closedChamber M := by
          change CoxeterSystem.geometricRepresentation cs (z⁻¹ * z') y' ∈ F9.closedChamber M
          rw [hmove]
          exact hyC
        have heqF9 := F9.Glue.eq_of_mem_closedChamber cs hy'C hmem
        have heqσ : CoxeterSystem.geometricRepresentation cs (z⁻¹ * z') y' = y' := by
          simpa [← Glue.geometricRepresentation_eq_F9] using heqF9
        rwa [hmove] at heqσ
      have hl : ∀ t, l t = l' t := by
        intro t
        rw [lform t, lform' t]
        change CoxeterMatrix.geometricForm M (simpleRoot t) y =
          CoxeterMatrix.geometricForm M (simpleRoot t) y'
        rw [hyeq]
      have hfix : CoxeterSystem.geometricRepresentation cs (z⁻¹ * z') y = y := by
        calc
          CoxeterSystem.geometricRepresentation cs (z⁻¹ * z') y
            = CoxeterSystem.geometricRepresentation cs (z⁻¹ * z') y' := by rw [hyeq]
          _ = y := hmove
      have hwpar : z⁻¹ * z' ∈ F9.parabolic cs (F9.wallIndices M y) := by
        have hfixF9 : F9.CoxeterSystem.geometricRepresentation cs (z⁻¹ * z') y = y := by
          simpa [Glue.geometricRepresentation_eq_F9] using hfix
        exact (F9.Glue.fix_iff_mem_parabolic cs hyC (z⁻¹ * z')).mp hfixF9
      let vert : B → CoxVertex cs := fun t => ⟨t, QuotientGroup.mk z⟩
      let e : B ↪ CoxVertex cs := ⟨vert, fun _ _ h => congrArg Sigma.fst h⟩
      have hxch : x = ∑ v ∈ chamber cs z, l (v : CoxVertex cs).1 • coxRay cs ω v := by
        have hch : chamber cs z = Finset.univ.map e := rfl
        have hmap : ∑ t, l t • coxRay cs ω (vert t) =
            ∑ v ∈ chamber cs z, l (v : CoxVertex cs).1 • coxRay cs ω v := by
          rw [hch, Finset.sum_map]
          refine Finset.sum_congr rfl ?_
          intro t _
          have hev : e t = vert t := rfl
          rw [hev]
        calc
          x = ∑ t, l t • CoxeterSystem.geometricRepresentation cs z (ω t) := lsum
          _ = ∑ t, l t • coxRay cs ω (vert t) := by
            refine Finset.sum_congr rfl ?_
            intro t _
            rw [← coxRay_mk cs ω hω t z]
          _ = ∑ v ∈ chamber cs z, l (v : CoxVertex cs).1 • coxRay cs ω v := hmap
      refine ⟨fun v => l (v : CoxVertex cs).1, fun v _ => lnn _, ?_⟩
      have hinter : c ∩ c' ⊆ chamber cs z := fun v hv => hz (Finset.mem_inter.mp hv).1
      have hzero : ∀ v ∈ chamber cs z, v ∉ c ∩ c' →
          l (v : CoxVertex cs).1 • coxRay cs ω v = 0 := by
        intro v hv hnot
        suffices hl0 : l (v : CoxVertex cs).1 = 0 by simp [hl0, zero_smul]
        by_contra hne
        have hvz : v = ⟨(v : CoxVertex cs).1,
            (QuotientGroup.mk z : W ⧸ maxParabolic cs (v : CoxVertex cs).1)⟩ :=
          chamber_eq_mk cs z hv
        have hvC : v ∈ c := by
          have := lsupp _ hne
          rwa [← hvz] at this
        have ht : (v : CoxVertex cs).1 ∉ F9.wallIndices M y := by
          rw [mem_wall_iff, ← lform]
          exact hne
        have hJK : F9.wallIndices M y ⊆ ({(v : CoxVertex cs).1} : Set B)ᶜ := by
          intro i hi
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro hit
          apply ht
          simpa [hit] using hi
        have hwmax : z⁻¹ * z' ∈ maxParabolic cs (v : CoxVertex cs).1 := by
          simpa [F2.maxParabolic, F2.parabolic, F9.parabolic] using (parabolic_mono cs hJK) hwpar
        have hmk : (QuotientGroup.mk z : W ⧸ maxParabolic cs (v : CoxVertex cs).1) =
            QuotientGroup.mk z' := by
          rw [QuotientGroup.eq]
          exact hwmax
        have hvC' : v ∈ c' := by
          have hne' : l' (v : CoxVertex cs).1 ≠ 0 := by rwa [← hl]
          have := lsupp' _ hne'
          rwa [← hmk, ← hvz] at this
        exact hnot (Finset.mem_inter.mpr ⟨hvC, hvC'⟩)
      rw [hxch]
      exact (Finset.sum_subset hinter hzero).symm
    · intro hx
      exact ⟨coneOf_mono (coxRay cs ω) (fun v hv => (Finset.mem_inter.mp hv).1) hx,
        coneOf_mono (coxRay cs ω) (fun v hv => (Finset.mem_inter.mp hv).2) hx⟩
  · intro x _
    obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs x
    let y := CoxeterSystem.geometricRepresentation cs w x
    have hy : y ∈ F9.closedChamber M := by
      exact hw
    have hnn : ∀ t, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot t) y := by
      intro t
      have ht := hy t
      change 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot t) y at ht
      exact ht
    have hxeq : x = ∑ t, (CoxeterMatrix.geometricForm M (simpleRoot t) y) •
        coxRay cs ω ⟨t, (QuotientGroup.mk w⁻¹ : W ⧸ maxParabolic cs t)⟩ := by
      have hback : CoxeterSystem.geometricRepresentation cs w⁻¹ y = x := by
        change CoxeterSystem.geometricRepresentation cs w⁻¹
          (CoxeterSystem.geometricRepresentation cs w x) = x
        exact Glue.geometricRepresentation_inv_apply_apply cs w x
      calc
        x = CoxeterSystem.geometricRepresentation cs w⁻¹ y := hback.symm
        _ = CoxeterSystem.geometricRepresentation cs w⁻¹
            (∑ t, CoxeterMatrix.geometricForm M (simpleRoot t) y • ω t) := by
          congr 1
          exact coord_form ω hω y
        _ = ∑ t, CoxeterMatrix.geometricForm M (simpleRoot t) y •
            CoxeterSystem.geometricRepresentation cs w⁻¹ (ω t) := by
          rw [map_sum]
          simp only [map_smul]
        _ = ∑ t, CoxeterMatrix.geometricForm M (simpleRoot t) y •
            coxRay cs ω ⟨t, (QuotientGroup.mk w⁻¹ : W ⧸ maxParabolic cs t)⟩ := by
          refine Finset.sum_congr rfl ?_
          intro t _
          rw [← coxRay_mk cs ω hω t w⁻¹]
    refine ⟨chamber cs w⁻¹, ?_, ?_⟩
    · exact (Finset.mem_filter.mp ((coxeterComplex_facets cs).1 w⁻¹)).1
    · refine ⟨fun v => CoxeterMatrix.geometricForm M (simpleRoot (v : CoxVertex cs).1) y, ?_, ?_⟩
      · intro v _
        exact hnn (v : CoxVertex cs).1
      · rw [hxeq]
        simp only [chamber]
        rw [Finset.sum_map]
        rfl

end Core

end HXT28
