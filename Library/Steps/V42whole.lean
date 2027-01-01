/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base044.Bridge
public import Library.Base060.Rot
public import Library.Base061.RankApi
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.Tactic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section

open F16
open scoped BigOperators NNReal

namespace FoldedClusterFan

attribute [local instance high] Classical.decEq

abbrev V (I : Type) := I →₀ ℝ

section Cones

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

def coneOn (v : ι → E) (S : Finset ι) : PointedCone ℝ E :=
  PointedCone.hull ℝ (v '' (S : Set ι))

def coneDim (C : PointedCone ℝ E) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (C : Set E))

def support (D : Set (PointedCone ℝ E)) : Set E :=
  {x | ∃ C ∈ D, x ∈ C}

def IsSimplicialFan (D : Set (PointedCone ℝ E)) : Prop :=
  (∀ C ∈ D, C.IsSimplicial) ∧
    (∀ C ∈ D, ∀ A, A.IsFaceOf C → A ∈ D) ∧
    (∀ C ∈ D, ∀ A ∈ D, (C ⊓ A).IsFaceOf C ∧ (C ⊓ A).IsFaceOf A)

def ray (x : E) : PointedCone ℝ E := PointedCone.hull ℝ {x}

def rays (D : Set (PointedCone ℝ E)) : Set (PointedCone ℝ E) :=
  {C ∈ D | coneDim C = 1}

def orbit (f : E → E) (b : E) : Finset E := {b, f b}

def orbits (f : E → E) (T : Finset E) : Finset (Finset E) := T.image (orbit f)

def orbitSum (O : Finset E) : E := ∑ b ∈ O, b

def orbitCone (f : E → E) (T : Finset E) : PointedCone ℝ E :=
  coneOn orbitSum (orbits f T)

end Cones

section Coxeter

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I}
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

abbrev J := {j : I // χ.colour j = false}

def projection : V I →ₗ[ℝ] (J χ → ℝ) where
  toFun x j := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cartan (i j : I) : ℝ :=
  2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)

def tau (x : V I) : V I :=
  Finsupp.equivFunOnFinite.symm fun i =>
    if χ.colour i = false then x i
    else -x i - ∑ j : J χ, cartan (M := M) i j * max (x j) 0

def fixed : Set (V I) := {x | tau χ x = x}

abbrev StableFace := {T : Finset (V I) // T ∈ gammaC χ ∧ T.image (Sphi χ) = T}

def rootCone (T : Finset (V I)) : PointedCone ℝ (V I) := coneOn id T

def fixedCones : Set (PointedCone ℝ (V I)) :=
  Set.range fun T : StableFace χ => orbitCone (Sphi χ) T.1

def projectedCone (T : StableFace χ) : PointedCone ℝ (J χ → ℝ) :=
  (orbitCone (Sphi χ) T.1).map (projection χ)

def sigmaJ : Set (PointedCone ℝ (J χ → ℝ)) := Set.range (projectedCone χ)

def compatibleOrbits : Set (Finset (V I)) :=
  {O | O ∈ orbits (Sphi χ) (aPos cs) ∧ O ∈ gammaC χ}

end Coxeter

/-- Either colouring is represented
by taking its distinguished class to be the nodes assigned `false`. -/
def Theorem42 : Prop :=
  ∀ (I W : Type) [Fintype I] [Group W] [Finite W] (M : CoxeterMatrix I)
    (cs : CoxeterSystem M W) (_ : IsIrreducible M) (χ : Bicolouring cs),
    (∀ T : StableFace χ,
      ((orbitCone (Sphi χ) T.1 : PointedCone ℝ (V I)) : Set (V I)) =
        (rootCone T.1 : Set (V I)) ∩ fixed χ ∧
      (orbitCone (Sphi χ) T.1).IsSimplicial ∧
      coneDim (orbitCone (Sphi χ) T.1) = (orbits (Sphi χ) T.1).card) ∧
    (IsSimplicialFan (fixedCones χ) ∧ support (fixedCones χ) = fixed χ ∧
      ∀ T U : StableFace χ,
        orbitCone (Sphi χ) T.1 ⊓ orbitCone (Sphi χ) U.1 =
          orbitCone (Sphi χ) (T.1 ∩ U.1)) ∧
    (IsSimplicialFan (sigmaJ χ) ∧ support (sigmaJ χ) = Set.univ ∧
      (∃ e : StableFace χ ≃o (sigmaJ χ), ∀ T, (e T).1 = projectedCone χ T) ∧
      (∀ C : PointedCone ℝ (J χ → ℝ), C ∈ rays (sigmaJ χ) ↔
        (∃ j : J χ, C = ray (-Pi.single j (1 : ℝ))) ∨
        (∃ b ∈ positiveRoots cs, (Sphi χ b = b ∨ Compat χ b (Sphi χ b)) ∧
          C = ray (projection χ b))) ∧
      Set.BijOn (fun O => ray (projection χ (orbitSum O)))
        (compatibleOrbits χ) (rays (sigmaJ χ)))

section Cones

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E'] [Module ℝ E'] {ι : Type*}

private theorem mem_coneOn {v : ι → E} {S : Finset ι} {x : E} :
    x ∈ coneOn v S ↔ ∃ c : ι → ℝ, (∀ i ∈ S, 0 ≤ c i) ∧ ∑ i ∈ S, c i • v i = x := by
  change x ∈ Submodule.span ℝ≥0 (v '' (S : Set ι)) ↔ _
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i => c i, fun i _ => (c i).2, hc⟩
  · rintro ⟨c, hc, hx⟩
    refine ⟨fun i => ⟨max (c i) 0, le_max_right _ _⟩, ?_⟩
    rw [← hx]
    exact Finset.sum_congr rfl fun i hi => by
      change max (c i) 0 • v i = c i • v i
      rw [max_eq_left (hc i hi)]

private theorem generator_mem {v : ι → E} {S : Finset ι} {i : ι} (hi : i ∈ S) :
    v i ∈ coneOn v S := PointedCone.subset_hull ⟨i, hi, rfl⟩

private theorem coneOn_mono {v : ι → E} {S U : Finset ι} (h : S ⊆ U) :
    coneOn v S ≤ coneOn v U := Submodule.span_mono (Set.image_mono h)

private theorem map_coneOn (p : E →ₗ[ℝ] E') (v : ι → E) (S : Finset ι) :
    (coneOn v S).map p = coneOn (p ∘ v) S := by
  ext y
  rw [PointedCone.mem_map, mem_coneOn]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem_coneOn.mp hx
    exact ⟨c, hc, by simp [map_sum, map_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, mem_coneOn.mpr ⟨c, hc, rfl⟩, by simp [map_sum, map_smul]⟩

private theorem span_coneOn (v : ι → E) (S : Finset ι) :
    Submodule.span ℝ (coneOn v S : Set E) = Submodule.span ℝ (Set.range fun i : S => v i) := by
  have hset : v '' (S : Set ι) = Set.range (fun i : S => v i) := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
  change Submodule.span ℝ (PointedCone.hull ℝ (v '' (S : Set ι)) : Set E) = _
  rw [← hset]
  exact le_antisymm (Submodule.span_le.mpr (PointedCone.hull_le_span ℝ _))
    (Submodule.span_mono PointedCone.subset_hull)

private theorem simplicial_coneOn {v : ι → E} {S : Finset ι}
    (h : LinearIndependent ℝ (fun i : S => v i)) : (coneOn v S).IsSimplicial := by
  have hset : v '' (S : Set ι) = Set.range (fun i : S => v i) := Set.image_eq_range v S
  refine PointedCone.IsSimplicial.hull (S.finite_toSet.image v) ?_
  rw [hset, linearIndepOn_range_iff h.injective]
  exact h

private theorem dim_coneOn {v : ι → E} {S : Finset ι}
    (h : LinearIndependent ℝ (fun i : S => v i)) : coneDim (coneOn v S) = S.card := by
  rw [coneDim, span_coneOn, finrank_span_eq_card h, Fintype.card_coe]

private theorem coefficients_unique {v : ι → E} {S : Finset ι}
    (h : LinearIndependent ℝ (fun i : S => v i)) {c d : ι → ℝ}
    (he : ∑ i ∈ S, c i • v i = ∑ i ∈ S, d i • v i) {i : ι} (hi : i ∈ S) : c i = d i := by
  have ha : (fun j : S => c j) = fun j : S => d j :=
    h.fintypeLinearCombination_injective (by
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
        Finset.sum_coe_sort S (fun j => c j • v j), Finset.sum_coe_sort S (fun j => d j • v j)]
      exact he)
  exact congrFun ha ⟨i, hi⟩

private theorem coneOn_subset_face {v : ι → E} {S U : Finset ι}
    (h : LinearIndependent ℝ (fun i : S => v i)) (hUS : U ⊆ S) :
    (coneOn v U).IsFaceOf (coneOn v S) := by
  apply PointedCone.IsFaceOf.of_mem_of_add_mem_left (coneOn_mono hUS)
  intro x y hx hy hxy
  obtain ⟨c, hc, rfl⟩ := mem_coneOn.mp hx
  obtain ⟨d, hd, rfl⟩ := mem_coneOn.mp hy
  obtain ⟨a, _, ha⟩ := mem_coneOn.mp hxy
  let a' : ι → ℝ := fun i => if i ∈ U then a i else 0
  have hsum : ∑ i ∈ S, a' i • v i = ∑ i ∈ U, a i • v i := by
    calc
      ∑ i ∈ S, a' i • v i = ∑ i ∈ U, a' i • v i :=
        (Finset.sum_subset hUS (fun i _ hi => by simp [a', hi])).symm
      _ = _ := Finset.sum_congr rfl fun i hi => by simp [a', hi]
  have he : ∑ i ∈ S, (c i + d i) • v i = ∑ i ∈ S, a' i • v i := by
    simp only [add_smul, Finset.sum_add_distrib, hsum, ha]
  refine mem_coneOn.mpr ⟨c, fun i hi => hc i (hUS hi), Finset.sum_subset hUS ?_⟩
  intro i hi hni
  have hi' := coefficients_unique h he hi
  simp only [a', ite_eq_right hni] at hi'
  have hc0 : c i = 0 := by linarith [hc i hi, hd i hi]
  rw [hc0, zero_smul]

private theorem face_eq_coneOn_subset {v : ι → E} {S : Finset ι} {A : PointedCone ℝ E}
    (hA : A.IsFaceOf (coneOn v S)) : ∃ U ⊆ S, A = coneOn v U := by
  classical
  let U := S.filter fun i => v i ∈ A
  refine ⟨U, Finset.filter_subset _ _, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_coneOn.mp (hA.le hx)
    refine mem_coneOn.mpr ⟨c, fun i hi => hc i (Finset.mem_filter.mp hi).1, ?_⟩
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn => ?_
    by_cases hci : c i = 0
    · rw [hci, zero_smul]
    · exfalso
      apply hn
      refine Finset.mem_filter.mpr ⟨hi, ?_⟩
      exact hA.mem_of_sum_smul_mem (fun j : S => generator_mem j.2) (fun j => hc j j.2)
        (by rw [Finset.sum_coe_sort S (fun j => c j • v j)]; exact hx)
        ⟨i, hi⟩ (lt_of_le_of_ne (hc i hi) (Ne.symm hci))
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_coneOn.mp hx
    exact Submodule.sum_mem _ fun i hi => A.smul_mem (hc i hi) (Finset.mem_filter.mp hi).2

omit [AddCommGroup E] [Module ℝ E] in
private theorem orbit_eq_of_mem {f : E → E} {x y : E} (hf : f (f x) = x)
    (hy : y ∈ orbit f x) : orbit f y = orbit f x := by
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · rfl
  · simp [orbit, hf, Finset.pair_comm]

omit [AddCommGroup E] [Module ℝ E] in
private theorem orbit_self {f : E → E} (x : E) : x ∈ orbit f x := Finset.mem_insert_self _ _

omit [AddCommGroup E] [Module ℝ E] in
private theorem orbit_fiber {f : E → E} {T : Finset E}
    (hf : ∀ b ∈ T, f (f b) = b) (hT : ∀ b ∈ T, f b ∈ T) {O : Finset E} (hO : O ∈ orbits f T) :
    T.filter (fun b => orbit f b = O) = O := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hO
  ext b
  rw [Finset.mem_filter]
  refine ⟨fun hb => hb.2 ▸ orbit_self b, fun hb => ⟨?_, orbit_eq_of_mem (hf a ha) hb⟩⟩
  rcases (show b = a ∨ b = f a from by simpa [orbit] using hb) with rfl | rfl
  · exact ha
  · exact hT a ha

private theorem sum_orbits {f : E → E} {T : Finset E}
    (hf : ∀ b ∈ T, f (f b) = b) (hT : ∀ b ∈ T, f b ∈ T) (c : Finset E → ℝ) :
    ∑ O ∈ orbits f T, c O • orbitSum O = ∑ b ∈ T, c (orbit f b) • b := by
  have hm : Set.MapsTo (orbit f) (T : Set E) (orbits f T : Set (Finset E)) :=
    by intro b hb; exact Finset.mem_image_of_mem _ hb
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun b => c (orbit f b) • b)]
  refine Finset.sum_congr rfl fun O hO => ?_
  calc
    c O • orbitSum O = ∑ b ∈ T.filter (fun b => orbit f b = O), c O • b := by
      rw [orbit_fiber hf hT hO, orbitSum, Finset.smul_sum]
    _ = _ := Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]

private theorem orbitSum_independent {f : E → E} {T : Finset E}
    (hf : ∀ b ∈ T, f (f b) = b) (hT : ∀ b ∈ T, f b ∈ T)
    (hli : LinearIndependent ℝ (fun b : T => (b : E))) :
    LinearIndependent ℝ (fun O : orbits f T => orbitSum O.1) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro c d he
  let extend (u : (orbits f T) → ℝ) (O : Finset E) : ℝ := if h : O ∈ orbits f T then u ⟨O, h⟩ else 0
  have hlin (u : (orbits f T) → ℝ) : Fintype.linearCombination ℝ (fun O : orbits f T => orbitSum O.1) u =
      ∑ O ∈ orbits f T, extend u O • orbitSum O := by
    rw [Fintype.linearCombination_apply, ← Finset.sum_coe_sort (s := orbits f T)]
    exact Finset.sum_congr rfl fun O _ => by simp [extend, O.2]
  rw [hlin c, hlin d, sum_orbits hf hT, sum_orbits hf hT] at he
  funext O
  obtain ⟨b, hb, hbO⟩ := Finset.mem_image.mp O.2
  have heq := coefficients_unique hli he hb
  rw [hbO] at heq
  simpa [extend, O.2] using heq

end Cones

private theorem finset_decEq_irrel {α : Type*} {β : Type*} (f : DecidableEq α → Finset β)
    (d e : DecidableEq α) : f d = f e := congrArg f (Subsingleton.elim d e)

section CoxeterProof

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I}
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

open F61.RankApi.IndepAux

omit [Finite W] in
private theorem tau_keep (x : V I) (j : J χ) : tau χ x j = x j := by
  simp [tau, j.2]

omit [Finite W] in
private theorem tau_change (x : V I) {i : I} (hi : χ.colour i = true) :
    tau χ x i = -x i - ∑ j : J χ, cartan (M := M) i j * max (x j) 0 := by
  simp [tau, hi]

omit [Finite W] in
private theorem projection_injOn : Set.InjOn (projection χ) (fixed χ) := by
  intro x hx y hy hxy
  have hJ : ∀ j : J χ, x j = y j := fun j => congrFun hxy j
  ext i
  cases h : χ.colour i
  · exact hJ ⟨i, h⟩
  · have hx' : tau χ x i = x i := DFunLike.congr_fun hx i
    have hy' : tau χ y i = y i := DFunLike.congr_fun hy i
    rw [tau_change χ x h] at hx'
    rw [tau_change χ y h] at hy'
    simp only [hJ] at hx'
    linarith

omit [Finite W] in
private theorem projection_surjOn : Set.SurjOn (projection χ) (fixed χ) Set.univ := by
  intro z _
  let x : V I := Finsupp.equivFunOnFinite.symm fun i =>
    if h : χ.colour i = false then z ⟨i, h⟩
    else -(∑ j : J χ, cartan (M := M) i j * max (z j) 0) / 2
  have hx (j : J χ) : x j = z j := by simp [x, j.2]
  refine ⟨x, ?_, funext hx⟩
  change tau χ x = x
  ext i
  cases hi : χ.colour i
  · exact tau_keep χ x ⟨i, hi⟩
  · rw [tau_change χ x hi]
    have hxi : x i = -(∑ j : J χ, cartan (M := M) i j * max (z j) 0) / 2 := by
      simp [x, hi]
    simp only [hx, hxi]
    ring

omit [Finite W] in
private theorem tau_eq_plMap (x : V I) : tau χ x = plMap cs χ true x := by
  ext i
  cases hi : χ.colour i
  · rw [tau_keep χ x ⟨i, hi⟩]
    exact (plMap_coord_other cs χ true x (by simp [hi])).symm
  · let v := ppart χ true x
    let G := F16.CoxeterMatrix.geometricForm M
    have hvi : v i = x i := by simp [v, ppart_apply, hi]
    have hg : G (simpleRoot i) v = ∑ j : I, v j * G (simpleRoot i) (simpleRoot j) := by
      change F16.CoxeterMatrix.geometricForm M (simpleRoot i) v = _
      rw [F16.Glue.geometricForm_comm, formX_eq_sum]
      simp_rw [F16.Glue.geometricForm_comm (M := M) (simpleRoot _) (simpleRoot i)]
      exact Finsupp.sum_fintype v (fun j a => a * G (simpleRoot i) (simpleRoot j)) (fun j => zero_mul _)
    have hterm : ∀ j : I, v j * G (simpleRoot i) (simpleRoot j) =
        (if j = i then x i else 0) + (if χ.colour j = false then max (x j) 0 * G (simpleRoot i) (simpleRoot j) else 0) := by
      intro j
      by_cases hj : j = i
      · subst j
        simp [G, hi, hvi, F16.Glue.geometricForm_simpleRoot_self]
      · cases hcolor : χ.colour j
        · simp [hj, hcolor, v, ppart_apply]
        · have horth := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hj) (hi.trans hcolor.symm)
          simp [G, horth, hj]
    have hsum : ∑ j : I, v j * G (simpleRoot i) (simpleRoot j) =
        x i + ∑ j : J χ, max (x j) 0 * G (simpleRoot i) (simpleRoot j) := by
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter]
      have hsub (j : I) : j ∈ Finset.univ.filter (fun j => χ.colour j = false) ↔ χ.colour j = false := by simp
      rw [Finset.sum_subtype _ hsub]
    have hscale : 2 * (∑ j : J χ, max (x j) 0 * G (simpleRoot i) (simpleRoot j)) =
        ∑ j : J χ, cartan (M := M) i j * max (x j) 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by unfold cartan G; ring
    rw [tau_change χ x hi]
    change _ = (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v + (x - v)) i
    rw [Finsupp.add_apply, Finsupp.sub_apply, prodX_coord, ite_eq_left hi, hg, hsum, hvi, mul_add, hscale]
    ring

private theorem tau_label {b : V I} (hb : b ∈ aPos cs) : tau χ b = Sphi χ b := by
  rw [tau_eq_plMap χ]
  rcases (F16.mem_aPos cs b).mp hb with hp | ⟨i, rfl⟩
  · have hneg : ¬ ∃ i, χ.colour i = false ∧ b = -simpleRoot i := by
      rintro ⟨i, _, rfl⟩
      have h := hp.2 i
      norm_num [simpleRoot] at h
    rw [plMap_of_nonneg cs χ true _ (fun i _ => hp.2 i), Sphi, ite_eq_right hneg]
    split_ifs with h
    · obtain ⟨i, hi, h | h⟩ := h
      · rw [h, prodX_simple_self cs χ true hi]
      · exfalso
        have hn := hp.2 i
        rw [h] at hn
        norm_num [simpleRoot] at hn
    · rfl
  · cases hi : χ.colour i
    · rw [plMap_neg_simple_other cs χ true (l := i) (by simp [hi]), Sphi,
        ite_eq_left (show ∃ j, χ.colour j = false ∧ -simpleRoot i = -simpleRoot j from ⟨i, hi, rfl⟩)]
    · have hneg : ¬ ∃ j, χ.colour j = false ∧ -simpleRoot i = -simpleRoot j := by
        rintro ⟨j, hj, he⟩
        have e := simpleRoot_injective (neg_injective he)
        subst j
        simp [hi] at hj
      rw [Sphi, ite_eq_right hneg, ite_eq_left ⟨i, hi, Or.inr rfl⟩]
      rw [plMap_of_nonneg cs χ true _ (fun j hj => by
        have hji : i ≠ j := fun h => hj (h ▸ hi)
        simp [simpleRoot, hji]), map_neg, prodX_simple_self cs χ true hi]

private abbrev rotation : V I → V I := fun x => plMap cs χ true (plMap cs χ false x)

omit [Fintype I] in
private theorem mem_rootCone {T : Finset (V I)} {x : V I} :
    x ∈ rootCone T ↔ ∃ c : V I → ℝ, (∀ b ∈ T, 0 ≤ c b) ∧ ∑ b ∈ T, c b • b = x :=
  mem_coneOn

private theorem rotate_sum (T : Finset (V I)) (hT : T ∈ gammaC χ)
    (c : V I → ℝ) (hc : ∀ b ∈ T, 0 ≤ c b) (k : ℕ) :
    (rotation χ)^[k] (∑ b ∈ T, c b • b) = ∑ b ∈ T, c b • (Rphi χ)^[k] b :=
  rpl_family_iter cs χ (F61.RankApi.compat_c10 cs χ) T c hc k id (by simpa using hT)

private theorem cone_cover_of_rotate (x : V I)
    (h : ∃ T ∈ gammaC χ, rotation χ x ∈ rootCone T) : ∃ T ∈ gammaC χ, x ∈ rootCone T := by
  obtain ⟨T, hT, hx⟩ := h
  obtain ⟨c, hc, hsum⟩ := mem_rootCone.mp hx
  obtain ⟨p, hp, hperiod⟩ := Rphi_period cs χ
  let g := (Rphi χ)^[p - 1]
  have hLibrary := gammaC_image_iter cs χ (p - 1) hT
  have hT' : T.image g ∈ gammaC χ := by
    refine Eq.mp ?_ hLibrary
    exact congrArg (fun s : Finset (V I) => s ∈ gammaC χ)
      (finset_decEq_irrel (fun d => @Finset.image _ _ d g T) _ _)
  have hg {b : V I} (hb : b ∈ T) : Rphi χ (g b) = b := by
    calc
      Rphi χ (g b) = (Rphi χ)^[p - 1 + 1] b := (Function.iterate_succ_apply' _ _ _).symm
      _ = b := by rw [Nat.sub_add_cancel hp, hperiod _ ((F16.CpfApi.mem_gammaC_iff χ T).1 hT |>.1 hb)]
  have hEq : rotation χ (∑ b ∈ T, c b • g b) = rotation χ x := by
    have hr := rpl_family_iter cs χ (F61.RankApi.compat_c10 cs χ) T c hc 1 g hLibrary
    simp only [Function.iterate_one] at hr
    change rotation χ (∑ b ∈ T, c b • g b) = _ at hr
    rw [hr, ← hsum]
    exact Finset.sum_congr rfl (fun b hb => by rw [hg hb])
  have hinj : Function.Injective (rotation χ) :=
    (plMap_injective cs χ true).comp (plMap_injective cs χ false)
  refine ⟨T.image g, hT', ?_⟩
  rw [← hinj hEq]
  exact Submodule.sum_mem _ fun b hb => (rootCone (T.image g)).smul_mem (hc b hb)
    (generator_mem (v := id) (Finset.mem_image_of_mem _ hb))

private theorem iterate_has_negative (x : V I) (hx : x ≠ 0) :
    ∃ (k : ℕ) (i : I), ((rotation χ)^[k] x) i < 0 := by
  by_contra! h
  let c := χ.prod true * χ.prod false
  let y : ℕ → V I := fun k => (rotation χ)^[k] x
  have hs (k : ℕ) : rotation χ (y k) = y (k + 1) := by
    rw [show y (k + 1) = (rotation χ)^[k + 1] x from rfl, Function.iterate_succ_apply']
  have hlin (k : ℕ) : F16.CoxeterSystem.geometricRepresentation cs c (y k) = y (k + 1) := by
    have hw (i : I) (hi : χ.colour i ≠ true) : 0 ≤ plMap cs χ false (y k) i := by
      have he : y (k + 1) i = plMap cs χ false (y k) i := by
        rw [← hs k]
        exact plMap_coord_other cs χ true _ hi
      rw [← he]
      exact h _ _
    rw [← hs k]
    change F16.CoxeterSystem.geometricRepresentation cs c (y k) =
      plMap cs χ true (plMap cs χ false (y k))
    rw [plMap_of_nonneg cs χ true _ hw, plMap_of_nonneg cs χ false _ (fun i _ => h k i)]
    exact F16.Glue.geometricRepresentation_mul_apply cs _ _ _
  have hp (k : ℕ) : y k = F16.CoxeterSystem.geometricRepresentation cs (c ^ k) x := by
    induction k with
    | zero => simp [y]
    | succ k ih =>
      rw [← hlin k, ih, pow_succ', F16.Glue.geometricRepresentation_mul_apply cs c (c ^ k)]
  have hlast : y (orderOf c) = y 0 := by rw [hp, hp, pow_orderOf_eq_one, pow_zero]
  have hv := F49.C1Api.sum_fixed (F16.CoxeterSystem.geometricRepresentation cs c) y _ hlin hlast
  have hz := F16.Glue.lemma0_fix cs χ _ hv
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hx
  have hxpos : 0 < y 0 i := lt_of_le_of_ne (h 0 i) (by simpa [y] using hi.symm)
  have hsumpos : 0 < (∑ k ∈ Finset.range (orderOf c), y k) i := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_pos' (fun k _ => h k i) ⟨0, Finset.mem_range.mpr (orderOf_pos c), hxpos⟩
  simp [hz] at hsumpos

private theorem rootCone_cover (x : V I) : ∃ T ∈ gammaC χ, x ∈ rootCone T := by
  suffices aux : ∀ n : ℕ, ∀ (B G : Type) [Fintype B] [Group G] [Finite G]
      {N : CoxeterMatrix B} (sys : CoxeterSystem N G) (color : Bicolouring sys),
      Fintype.card B = n → ∀ y : V B, ∃ T ∈ gammaC color, y ∈ rootCone T by
    exact aux _ I W cs χ rfl x
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B G _ _ _ N sys color hrank y
    by_cases hy : y = 0
    · subst y
      exact ⟨∅, (F16.gammaC_isComplex sys color).1, Submodule.zero_mem _⟩
    obtain ⟨k, i, hi⟩ := iterate_has_negative color y hy
    have back : ∀ k : ℕ, (∃ T ∈ gammaC color, (rotation color)^[k] y ∈ rootCone T) →
        ∃ T ∈ gammaC color, y ∈ rootCone T := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih' =>
        intro h
        apply ih'
        apply cone_cover_of_rotate color
        simpa only [Function.iterate_succ_apply'] using h
    apply back k
    let z := (rotation color)^[k] y
    change ∃ T ∈ gammaC color, z ∈ rootCone T
    apply F60.Rot.exists_link sys color i
    intro B' G' _ _ _ N' sys' color' e ι einj he hr hc hι hsimple hcard
    let p := Finsupp.lmapDomain ℝ ℝ e
    let z' : V B' := Finsupp.equivFunOnFinite.symm fun j => z (e j)
    have hdecomp : z = (-z i) • (-simpleRoot i) + p z' := by
      ext j
      by_cases hj : j = i
      · subst j
        have hnot : i ∉ Set.range e := fun ⟨a, ha⟩ => ((he i).2 ⟨a, ha⟩) rfl
        have hz : p z' i = 0 := Finsupp.mapDomain_of_notMem_range z' i hnot
        simp [simpleRoot, hz]
      · obtain ⟨j', rfl⟩ := (he j).1 hj
        have hz : p z' (e j') = z (e j') := by
          change Finsupp.mapDomain e z' (e j') = _
          rw [Finsupp.mapDomain_apply_of_injective einj]
          simp [z']
        simp [simpleRoot, Ne.symm hj, hz]
    have hlt : Fintype.card B' < n := by
      rw [← hrank, ← hcard]
      exact Nat.lt_succ_self _
    obtain ⟨S, hS, hz'⟩ := ih (Fintype.card B') hlt B' G' sys' color' rfl z'
    let T := insert (-simpleRoot i) (S.image p)
    have hT : T ∈ gammaC color := by
      refine ((F49.link_neg sys color i sys' color' e einj he hr hc T).2 ⟨S, hS, ?_⟩).1
      exact finset_decEq_irrel (fun (d : DecidableEq (V B)) =>
        letI : DecidableEq (V B) := d
        insert (-simpleRoot i) (@Finset.image _ _ d (Finsupp.mapDomain e) S)) _ _
    refine ⟨T, hT, ?_⟩
    obtain ⟨a, ha, hsum⟩ := mem_rootCone.mp hz'
    rw [hdecomp, ← hsum, map_sum]
    apply Submodule.add_mem _
    · exact (rootCone T).smul_mem (neg_nonneg.mpr hi.le)
        (generator_mem (v := id) (Finset.mem_insert_self _ _))
    · refine Submodule.sum_mem _ fun b hb => ?_
      rw [map_smul]
      exact (rootCone T).smul_mem (ha b hb)
        (generator_mem (v := id) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)))

private theorem coord_nonneg {b : V I} (hb : b ∈ aPos cs) {i : I} (hne : b ≠ -simpleRoot i) :
    0 ≤ b i := by
  rcases (F16.mem_aPos cs b).mp hb with hp | ⟨j, rfl⟩
  · exact hp.2 i
  · have hj : j ≠ i := fun h => hne (by rw [h])
    simp [simpleRoot, hj]

private theorem coeff_zero_off {T U : Finset (V I)} (hT : T ∈ gammaC χ) (hU : U ∈ gammaC χ)
    {c d : V I → ℝ} (hc : ∀ b ∈ T, 0 ≤ c b) (hd : ∀ b ∈ U, 0 ≤ d b)
    (hEq : ∑ b ∈ T, c b • b = ∑ b ∈ U, d b • b) {b : V I} (hb : b ∈ T) (hbU : b ∉ U) :
    c b = 0 := by
  obtain ⟨hTa, hTc⟩ := (F16.CpfApi.mem_gammaC_iff χ T).mp hT
  have hUa := ((F16.CpfApi.mem_gammaC_iff χ U).mp hU).1
  obtain ⟨k, i, hbi⟩ := F49.C1Api.exists_iterate_neg cs χ (hTa hb)
  have hzero (b' : V I) (hb' : b' ∈ T) (hneq : b' ≠ b) : ((Rphi χ)^[k] b') i = 0 :=
    ((F49.compat_c1 cs χ).2 b (hTa hb) b' (hTa hb') k i hbi).1 (hTc b hb b' hb' hneq.symm)
  have hnn (b' : V I) (hb' : b' ∈ U) : 0 ≤ ((Rphi χ)^[k] b') i := by
    refine coord_nonneg (Rphi_iter_mem_aPos cs χ k (hUa hb')) ?_
    intro h
    exact hbU ((Rphi_iter_injOn cs χ k (hUa hb') (hTa hb) (h.trans hbi.symm)) ▸ hb')
  have hr := (rotate_sum χ T hT c hc k).symm.trans
    ((congrArg ((rotation χ)^[k]) hEq).trans (rotate_sum χ U hU d hd k))
  have hcoord := congrArg (fun v : V I => v i) hr
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hcoord
  rw [Finset.sum_eq_single b (fun b' hb' hneq => by rw [hzero b' hb' hneq, mul_zero])
    (fun h => False.elim (h hb)), hbi] at hcoord
  have hnonneg := Finset.sum_nonneg (fun b' hb' => mul_nonneg (hd b' hb') (hnn b' hb'))
  simp [simpleRoot] at hcoord
  linarith [hc b hb]

private theorem rootCone_inter {T U : Finset (V I)} (hT : T ∈ gammaC χ) (hU : U ∈ gammaC χ) :
    rootCone T ⊓ rootCone U = rootCone (T ∩ U) := by
  refine le_antisymm ?_ (le_inf (coneOn_mono Finset.inter_subset_left) (coneOn_mono Finset.inter_subset_right))
  intro x hx
  obtain ⟨c, hc, hcx⟩ := mem_rootCone.mp hx.1
  obtain ⟨d, hd, hdx⟩ := mem_rootCone.mp hx.2
  refine mem_rootCone.mpr ⟨c, fun b hb => hc b (Finset.mem_inter.mp hb).1, ?_⟩
  rw [← hcx]
  refine Finset.sum_subset Finset.inter_subset_left fun b hb hnot => ?_
  rw [coeff_zero_off χ hT hU hc hd (hcx.trans hdx.symm) hb (fun h => hnot (Finset.mem_inter.mpr ⟨hb, h⟩)),
    zero_smul]

private theorem tau_sum {T : Finset (V I)} (hT : T ∈ gammaC χ) (c : V I → ℝ)
    (hc : ∀ b ∈ T, 0 ≤ c b) : tau χ (∑ b ∈ T, c b • b) = ∑ b ∈ T, c b • Sphi χ b := by
  have h := plMap_sum cs χ true T (fun b => b) c hc
    (fun i _ => face_signCoh cs χ (F61.RankApi.compat_c10 cs χ) hT i)
  rw [tau_eq_plMap χ, h]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← tau_eq_plMap χ, tau_label χ ((F16.CpfApi.mem_gammaC_iff χ T).1 hT |>.1 hb)]

private theorem face_image (hirr : IsIrreducible M) {T : Finset (V I)} (hT : T ∈ gammaC χ) :
    T.image (Sphi χ) ∈ gammaC χ := by
  obtain ⟨hs, hc⟩ := (F16.CpfApi.mem_gammaC_iff χ T).mp hT
  apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
  constructor
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact F44.Bridge.sphi_mem_aPos cs χ (hs hb)
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have huv : u ≠ v := fun h => hab (congrArg (Sphi χ) h)
    exact (F44.Bridge.compat_sphi cs hirr χ (hs hu) (hs hv) huv).2 (hc u hu v hv huv)

private theorem stable_closed (T : StableFace χ) {b : V I} (hb : b ∈ T.1) : Sphi χ b ∈ T.1 := by
  rw [← T.2.2]
  exact Finset.mem_image_of_mem _ hb

private theorem stable_invol (T : StableFace χ) {b : V I} (hb : b ∈ T.1) : Sphi χ (Sphi χ b) = b :=
  F44.Bridge.sphi_sphi cs χ ((F16.CpfApi.mem_gammaC_iff χ T.1).1 T.2.1 |>.1 hb)

private theorem stable_of_closed {T : Finset (V I)} (hT : T ∈ gammaC χ)
    (hclosed : ∀ b ∈ T, Sphi χ b ∈ T) : T.image (Sphi χ) = T := by
  apply Finset.Subset.antisymm
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hclosed a ha
  · intro b hb
    exact Finset.mem_image.mpr ⟨Sphi χ b, hclosed b hb,
      F44.Bridge.sphi_sphi cs χ ((F16.CpfApi.mem_gammaC_iff χ T).1 hT |>.1 hb)⟩

private def stableInter (T U : StableFace χ) : StableFace χ := by
  have hface := (F16.gammaC_isComplex cs χ).2 T.1 T.2.1 _ (Finset.inter_subset_left : T.1 ∩ U.1 ⊆ T.1)
  refine ⟨T.1 ∩ U.1, hface, stable_of_closed χ hface ?_⟩
  intro b hb
  exact Finset.mem_inter.mpr ⟨stable_closed χ T (Finset.mem_inter.mp hb).1,
    stable_closed χ U (Finset.mem_inter.mp hb).2⟩

private theorem stable_reindex (T : StableFace χ) (c : V I → ℝ) :
    ∑ b ∈ T.1, c b • Sphi χ b = ∑ b ∈ T.1, c (Sphi χ b) • b := by
  have he : ∑ b ∈ T.1.image (Sphi χ), c (Sphi χ b) • b = ∑ b ∈ T.1, c b • Sphi χ b := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun b hb => by rw [stable_invol χ T hb]
    · intro b hb a ha h
      simpa only [stable_invol χ T hb, stable_invol χ T ha] using congrArg (Sphi χ) h
  rw [T.2.2] at he
  exact he.symm

private theorem fold_independent (T : StableFace χ) :
    LinearIndependent ℝ (fun O : orbits (Sphi χ) T.1 => orbitSum O.1) :=
  orbitSum_independent (fun _ => stable_invol χ T) (fun _ => stable_closed χ T)
    (F61.RankApi.face_roots_indep cs χ T.1 T.2.1)

private theorem mem_orbitCone (T : StableFace χ) {x : V I} :
    x ∈ orbitCone (Sphi χ) T.1 ↔ x ∈ rootCone T.1 ∧ x ∈ fixed χ := by
  have hI (b : V I) (hb : b ∈ T.1) := stable_invol χ T hb
  have hC (b : V I) (hb : b ∈ T.1) := stable_closed χ T hb
  have horb (b : V I) (hb : b ∈ T.1) : orbit (Sphi χ) b ∈ orbits (Sphi χ) T.1 :=
    Finset.mem_image_of_mem _ hb
  constructor
  · intro h
    obtain ⟨d, hd, hx⟩ := mem_coneOn.mp h
    rw [sum_orbits hI hC] at hx
    have hd' (b : V I) (hb : b ∈ T.1) := hd _ (horb b hb)
    refine ⟨mem_rootCone.mpr ⟨fun b => d (orbit (Sphi χ) b), hd', hx⟩, ?_⟩
    change tau χ x = x
    rw [← hx, tau_sum χ T.2.1 _ hd', stable_reindex χ T]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [orbit_eq_of_mem (hI b hb) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
  · rintro ⟨hx, hfix⟩
    obtain ⟨c, hc, hsum⟩ := mem_rootCone.mp hx
    have hsumF : ∑ b ∈ T.1, c b • Sphi χ b = x := by
      change tau χ x = x at hfix
      rwa [← tau_sum χ T.2.1 c hc, hsum]
    have hsumBoth : ∑ b ∈ T.1, c b • (b + Sphi χ b) = x + x := by
      simp only [smul_add, Finset.sum_add_distrib, hsum, hsumF]
    let C := orbitCone (Sphi χ) T.1
    have hterm (b : V I) (hb : b ∈ T.1) : b + Sphi χ b ∈ C := by
      have hgen : orbitSum (orbit (Sphi χ) b) ∈ C := generator_mem (horb b hb)
      by_cases he : Sphi χ b = b
      · have hgen' : b ∈ C := by simpa [orbitSum, orbit, he] using hgen
        rw [he]
        exact Submodule.add_mem _ hgen' hgen'
      · simpa [orbitSum, orbit, Finset.sum_pair (Ne.symm he)] using hgen
    have hdouble : x + x ∈ C := by
      rw [← hsumBoth]
      exact Submodule.sum_mem _ fun b hb => C.smul_mem (hc b hb) (hterm b hb)
    have hm := C.smul_mem (r := (2 : ℝ)⁻¹) (by norm_num) hdouble
    rwa [← two_smul ℝ x, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hm

private theorem folded_meet (T U : StableFace χ) :
    orbitCone (Sphi χ) T.1 ⊓ orbitCone (Sphi χ) U.1 = orbitCone (Sphi χ) (stableInter χ T U).1 := by
  apply SetLike.ext
  intro x
  change (x ∈ orbitCone (Sphi χ) T.1 ∧ x ∈ orbitCone (Sphi χ) U.1) ↔
    x ∈ orbitCone (Sphi χ) (stableInter χ T U).1
  rw [mem_orbitCone χ T, mem_orbitCone χ U, mem_orbitCone χ (stableInter χ T U)]
  have h : x ∈ rootCone (stableInter χ T U).1 ↔ x ∈ rootCone T.1 ∧ x ∈ rootCone U.1 := by
    change x ∈ rootCone (T.1 ∩ U.1) ↔ _
    rw [← rootCone_inter χ T.2.1 U.2.1]
    rfl
  rw [h]
  exact ⟨fun ⟨⟨a, ha⟩, ⟨b, _⟩⟩ => ⟨⟨a, b⟩, ha⟩, fun ⟨⟨a, b⟩, h⟩ => ⟨⟨a, h⟩, ⟨b, h⟩⟩⟩

private theorem fixed_support (hirr : IsIrreducible M) : support (fixedCones χ) = fixed χ := by
  ext x
  constructor
  · rintro ⟨_, ⟨T, rfl⟩, hx⟩
    exact ((mem_orbitCone χ T).mp hx).2
  · intro hfix
    obtain ⟨T, hT, hx⟩ := rootCone_cover χ x
    let U := T.image (Sphi χ)
    have hU : U ∈ gammaC χ := face_image χ hirr hT
    obtain ⟨c, hc, he⟩ := mem_rootCone.mp hx
    have hxU : x ∈ rootCone U := by
      change tau χ x = x at hfix
      rw [← hfix, ← he, tau_sum χ hT c hc]
      exact Submodule.sum_mem _ fun b hb => (rootCone U).smul_mem (hc b hb)
        (generator_mem (v := id) (Finset.mem_image_of_mem _ hb))
    have hTU := (F16.gammaC_isComplex cs χ).2 T hT _ (Finset.inter_subset_left : T ∩ U ⊆ T)
    let S : StableFace χ := ⟨T ∩ U, hTU, stable_of_closed χ hTU (fun b hb => by
      obtain ⟨hbT, hbU⟩ := Finset.mem_inter.mp hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbU
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem _ hbT⟩
      rwa [F44.Bridge.sphi_sphi cs χ ((F16.CpfApi.mem_gammaC_iff χ T).1 hT |>.1 ha)] )⟩
    refine ⟨_, ⟨S, rfl⟩, (mem_orbitCone χ S).mpr ⟨?_, hfix⟩⟩
    change x ∈ rootCone (T ∩ U)
    rw [← rootCone_inter χ hT hU]
    exact ⟨hx, hxU⟩

private theorem stable_from_orbits (T : StableFace χ) {A : Finset (Finset (V I))}
    (hA : A ⊆ orbits (Sphi χ) T.1) : ∃ U : StableFace χ, orbits (Sphi χ) U.1 = A := by
  classical
  let U := A.biUnion id
  have hsub : U ⊆ T.1 := by
    intro b hb
    obtain ⟨O, hO, hbO⟩ := Finset.mem_biUnion.mp hb
    have he := orbit_fiber (fun _ => stable_invol χ T) (fun _ => stable_closed χ T) (hA hO)
    have hb' : b ∈ T.1.filter (fun a => orbit (Sphi χ) a = O) := by rw [he]; exact hbO
    exact (Finset.mem_filter.mp hb').1
  have hU := (F16.gammaC_isComplex cs χ).2 T.1 T.2.1 U hsub
  have hOrb {b : V I} (hb : b ∈ U) : orbit (Sphi χ) b ∈ A := by
    obtain ⟨O, hO, hbO⟩ := Finset.mem_biUnion.mp hb
    have he := orbit_fiber (fun _ => stable_invol χ T) (fun _ => stable_closed χ T) (hA hO)
    have hp : b ∈ T.1.filter (fun a => orbit (Sphi χ) a = O) := by rw [he]; exact hbO
    rw [(Finset.mem_filter.mp hp).2]
    exact hO
  refine ⟨⟨U, hU, stable_of_closed χ hU (fun b hb => Finset.mem_biUnion.mpr
    ⟨orbit (Sphi χ) b, hOrb hb, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)⟩, ?_⟩
  apply Finset.Subset.antisymm
  · intro O hO
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hO
    exact hOrb hb
  · intro O hO
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hA hO)
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨_, hO, orbit_self b⟩)

private theorem fan_of_stable {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Finset (V I) → E)
    (hLI : ∀ T : StableFace χ, LinearIndependent ℝ (fun O : orbits (Sphi χ) T.1 => v O.1))
    (hMeet : ∀ T U : StableFace χ,
      coneOn v (orbits (Sphi χ) T.1) ⊓ coneOn v (orbits (Sphi χ) U.1) =
        coneOn v (orbits (Sphi χ) (stableInter χ T U).1)) :
    IsSimplicialFan (Set.range fun T : StableFace χ => coneOn v (orbits (Sphi χ) T.1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨T, rfl⟩
    exact simplicial_coneOn (hLI T)
  · rintro _ ⟨T, rfl⟩ A hA
    obtain ⟨S, hS, rfl⟩ := face_eq_coneOn_subset hA
    obtain ⟨U, he⟩ := stable_from_orbits χ T hS
    exact ⟨U, by change coneOn v (orbits (Sphi χ) U.1) = coneOn v S; rw [he]⟩
  · rintro _ ⟨T, rfl⟩ _ ⟨U, rfl⟩
    rw [hMeet T U]
    exact ⟨coneOn_subset_face (hLI T) (Finset.image_mono _ Finset.inter_subset_left),
      coneOn_subset_face (hLI U) (Finset.image_mono _ Finset.inter_subset_right)⟩

private theorem projected_eq (T : StableFace χ) :
    projectedCone χ T = coneOn (projection χ ∘ orbitSum) (orbits (Sphi χ) T.1) :=
  map_coneOn (projection χ) orbitSum _

private theorem projected_independent (T : StableFace χ) :
    LinearIndependent ℝ (fun O : orbits (Sphi χ) T.1 => projection χ (orbitSum O.1)) := by
  apply (fold_independent χ T).map_injOn (projection χ)
  rw [← span_coneOn orbitSum (orbits (Sphi χ) T.1)]
  intro x hx y hy he
  let C := orbitCone (Sphi χ) T.1
  have hz : x - y ∈ Submodule.span ℝ (C : Set (V I)) := Submodule.sub_mem _ hx hy
  obtain ⟨a, ha, b, hb, hz'⟩ := PointedCone.mem_span.mp hz
  have hp : projection χ a = projection χ b := by
    have h := congrArg (projection χ) hz'
    rw [map_sub, map_sub, he, sub_self] at h
    exact sub_eq_zero.mp h.symm
  have hab := projection_injOn χ ((mem_orbitCone χ T).mp ha).2 ((mem_orbitCone χ T).mp hb).2 hp
  rwa [hab, sub_self, sub_eq_zero] at hz'

private theorem projected_meet (T U : StableFace χ) :
    projectedCone χ T ⊓ projectedCone χ U = projectedCone χ (stableInter χ T U) := by
  apply SetLike.ext
  intro y
  change (y ∈ projectedCone χ T ∧ y ∈ projectedCone χ U) ↔ y ∈ projectedCone χ (stableInter χ T U)
  simp only [projectedCone, PointedCone.mem_map]
  constructor
  · rintro ⟨⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩
    have hab := projection_injOn χ ((mem_orbitCone χ T).mp ha).2 ((mem_orbitCone χ U).mp hb).2 (hea.trans heb.symm)
    refine ⟨a, ?_, hea⟩
    rw [← folded_meet χ T U]
    exact ⟨ha, hab.symm ▸ hb⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← folded_meet χ T U] at hx
    exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩

private theorem projected_support (hirr : IsIrreducible M) : support (sigmaJ χ) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨x, hx, he⟩ := projection_surjOn χ (Set.mem_univ y)
  rw [← fixed_support χ hirr] at hx
  obtain ⟨_, ⟨T, rfl⟩, hx⟩ := hx
  exact ⟨projectedCone χ T, ⟨T, rfl⟩, PointedCone.mem_map.mpr ⟨x, hx, he⟩⟩

private theorem projected_le (T U : StableFace χ) : projectedCone χ T ≤ projectedCone χ U ↔ T ≤ U := by
  constructor
  · intro h
    let x := ∑ b ∈ T.1, b
    have hsum : ∑ b ∈ T.1, (1 : ℝ) • b = x := by simp [x]
    have hx : x ∈ orbitCone (Sphi χ) T.1 := by
      refine (mem_orbitCone χ T).mpr ⟨mem_rootCone.mpr ⟨fun _ => 1, fun _ _ => zero_le_one, hsum⟩, ?_⟩
      change tau χ x = x
      rw [← hsum, tau_sum χ T.2.1 (fun _ => 1) (fun _ _ => zero_le_one), stable_reindex χ T]
    have hpx : projection χ x ∈ projectedCone χ T := PointedCone.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hey⟩ := PointedCone.mem_map.mp (h hpx)
    have he := projection_injOn χ ((mem_orbitCone χ U).mp hy).2 ((mem_orbitCone χ T).mp hx).2 hey
    obtain ⟨d, hd, hdSum⟩ := mem_rootCone.mp ((mem_orbitCone χ U).mp hy).1
    intro b hb
    by_contra hbu
    have hz := coeff_zero_off χ T.2.1 U.2.1 (c := fun _ => 1) (fun _ _ => zero_le_one) hd
      (hsum.trans (he.symm.trans hdSum.symm)) hb hbu
    norm_num at hz
  · intro h
    rw [projected_eq χ T, projected_eq χ U]
    exact coneOn_mono (Finset.image_mono _ (show T.1 ⊆ U.1 from h))

private theorem projected_orderIso : ∃ e : StableFace χ ≃o (sigmaJ χ), ∀ T, (e T).1 = projectedCone χ T := by
  let f : StableFace χ → (sigmaJ χ) := fun T => ⟨projectedCone χ T, ⟨T, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro T U he
      have hp : projectedCone χ T = projectedCone χ U := congrArg Subtype.val he
      exact le_antisymm ((projected_le χ T U).mp hp.le) ((projected_le χ U T).mp hp.ge)
    · rintro ⟨_, ⟨T, rfl⟩⟩
      exact ⟨T, rfl⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f hf, map_rel_iff' := fun {T U} => projected_le χ T U }, fun _ => rfl⟩

set_option maxHeartbeats 1000000 in
private theorem compatible_orbit_repr {O : Finset (V I)} (hO : O ∈ compatibleOrbits χ) :
    ∃ T : StableFace χ, T.1 = O ∧ projectedCone χ T = ray (projection χ (orbitSum O)) ∧
      projectedCone χ T ∈ rays (sigmaJ χ) := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hO.1
  have hi := F44.Bridge.sphi_sphi cs χ hb
  let T : StableFace χ := ⟨orbit (Sphi χ) b, hO.2, stable_of_closed χ hO.2 (fun a ha => by
    rw [← orbit_eq_of_mem hi ha]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hs : orbits (Sphi χ) T.1 = {orbit (Sphi χ) b} := by
    ext O
    rw [Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact orbit_eq_of_mem hi ha
    · rintro rfl
      exact Finset.mem_image_of_mem _ (orbit_self b)
  have hr : projectedCone χ T = ray (projection χ (orbitSum (orbit (Sphi χ) b))) := by
    rw [projected_eq χ T, hs, coneOn, Finset.coe_singleton, Set.image_singleton]
    rfl
  have hdim := dim_coneOn (v := projection χ ∘ orbitSum) (S := orbits (Sphi χ) T.1)
    (projected_independent χ T)
  rw [← projected_eq χ T, hs, Finset.card_singleton] at hdim
  exact ⟨T, rfl, hr, ⟨⟨T, rfl⟩, hdim⟩⟩

private theorem compatible_orbits_bijOn : Set.BijOn (fun O => ray (projection χ (orbitSum O)))
    (compatibleOrbits χ) (rays (sigmaJ χ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro O hO
    obtain ⟨T, _, he, hr⟩ := compatible_orbit_repr χ hO
    change ray (projection χ (orbitSum O)) ∈ rays (sigmaJ χ)
    rwa [← he]
  · intro O hO P hP he
    obtain ⟨T, hT, ht, _⟩ := compatible_orbit_repr χ hO
    obtain ⟨U, hU, hu, _⟩ := compatible_orbit_repr χ hP
    have hp : projectedCone χ T = projectedCone χ U := ht.trans (he.trans hu.symm)
    have h : T = U := le_antisymm ((projected_le χ T U).mp hp.le) ((projected_le χ U T).mp hp.ge)
    exact hT.symm.trans (congrArg Subtype.val h |>.trans hU)
  · rintro C ⟨⟨T, rfl⟩, hdim⟩
    rw [projected_eq χ T, dim_coneOn (projected_independent χ T)] at hdim
    obtain ⟨O, hO⟩ := Finset.card_eq_one.mp hdim
    have hm : O ∈ orbits (Sphi χ) T.1 := by simp [hO]
    have hc : O ∈ compatibleOrbits χ := by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
      have hsub : orbit (Sphi χ) b ⊆ T.1 := by
        intro a ha
        rcases (show a = b ∨ a = Sphi χ b from by simpa [orbit] using ha) with rfl | rfl
        · exact hb
        · exact stable_closed χ T hb
      exact ⟨Finset.mem_image_of_mem _ ((F16.CpfApi.mem_gammaC_iff χ T.1).mp T.2.1 |>.1 hb),
        (F16.gammaC_isComplex cs χ).2 T.1 T.2.1 _ hsub⟩
    refine ⟨O, hc, ?_⟩
    rw [projected_eq χ T, hO, coneOn, Finset.coe_singleton, Set.image_singleton]
    rfl

private theorem ray_smul_pos {E : Type*} [AddCommGroup E] [Module ℝ E] {a : ℝ} (ha : 0 < a) (x : E) :
    ray (a • x) = ray x := by
  apply SetLike.ext
  intro y
  simp only [ray, PointedCone.mem_hull_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c * a, mul_nonneg hc ha.le, mul_smul _ _ _⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c / a, div_nonneg hc ha.le, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ ha.ne']

private theorem projected_orbit_ray {b : V I} (hb : b ∈ aPos cs) :
    ray (projection χ (orbitSum (orbit (Sphi χ) b))) = ray (projection χ b) := by
  have hp : projection χ (Sphi χ b) = projection χ b := by
    rw [← tau_label χ hb]
    exact funext (tau_keep χ b)
  by_cases he : Sphi χ b = b
  · simp [orbitSum, orbit, he]
  · rw [orbitSum, orbit, Finset.sum_pair (Ne.symm he), map_add, hp, ← two_smul ℝ]
    exact ray_smul_pos (by norm_num) _

omit [Finite W] in
private theorem sphi_negative (i : I) :
    Sphi χ (-simpleRoot i) = if χ.colour i = false then -simpleRoot i else simpleRoot i := by
  by_cases hi : χ.colour i = false
  · rw [ite_eq_left hi, Sphi,
      ite_eq_left (show ∃ j, χ.colour j = false ∧ -simpleRoot i = -simpleRoot j from ⟨i, hi, rfl⟩)]
  · have ht : χ.colour i = true := Bool.eq_true_of_ne_false hi
    have hneg : ¬ ∃ j, χ.colour j = false ∧ -simpleRoot i = -simpleRoot j := by
      rintro ⟨j, hj, he⟩
      have e := simpleRoot_injective (neg_injective he)
      subst j
      exact hi hj
    rw [ite_eq_right hi, Sphi, ite_eq_right hneg,
      ite_eq_left (show ∃ j, χ.colour j = true ∧ (-simpleRoot i = simpleRoot j ∨ -simpleRoot i = -simpleRoot j) from
        ⟨i, ht, Or.inr rfl⟩), neg_neg]

omit [Fintype I] [Finite W] in
private theorem projection_neg_simple (j : J χ) : projection χ (-simpleRoot j.1) = -Pi.single j (1 : ℝ) := by
  funext k
  change -(Finsupp.single j.1 (1 : ℝ)) k.1 = -((Pi.single j (1 : ℝ) : J χ → ℝ) k)
  rw [Finsupp.single_apply, Pi.single_apply]
  by_cases he : j = k
  · subst k
    simp
  · have he' : j.1 ≠ k.1 := fun h => he (Subtype.ext h)
    simp [he', Ne.symm he]

private theorem orbit_is_compatible {b : V I} (hb : b ∈ aPos cs)
    (h : Sphi χ b = b ∨ Compat χ b (Sphi χ b)) : orbit (Sphi χ) b ∈ compatibleOrbits χ := by
  refine ⟨Finset.mem_image_of_mem _ hb, (F16.CpfApi.mem_gammaC_iff χ _).mpr ?_⟩
  have hFb := F44.Bridge.sphi_mem_aPos cs χ hb
  constructor
  · intro a ha
    rcases (show a = b ∨ a = Sphi χ b from by simpa [orbit] using ha) with rfl | rfl
    · exact hb
    · exact hFb
  · intro a ha a' ha' hne
    simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at ha ha'
    rcases ha with ha | ha <;> rcases ha' with ha' | ha'
    · exact (hne (ha.trans ha'.symm)).elim
    · rw [ha, ha']
      exact h.resolve_left (fun he => hne (ha.trans (he.symm.trans ha'.symm)))
    · rw [ha, ha']
      exact ((F49.compat_c1 cs χ).1 b hb _ hFb).mp
        (h.resolve_left (fun he => hne (ha.trans (he.trans ha'.symm))))
    · exact (hne (ha.trans ha'.symm)).elim

private theorem ray_description (C : PointedCone ℝ (J χ → ℝ)) : C ∈ rays (sigmaJ χ) ↔
    (∃ j : J χ, C = ray (-Pi.single j (1 : ℝ))) ∨
    (∃ b ∈ positiveRoots cs, (Sphi χ b = b ∨ Compat χ b (Sphi χ b)) ∧ C = ray (projection χ b)) := by
  have hbij := compatible_orbits_bijOn χ
  constructor
  · intro hC
    obtain ⟨O, hO, rfl⟩ := hbij.surjOn hC
    obtain ⟨b, hb, hrep⟩ := Finset.mem_image.mp hO.1
    subst O
    simp only [projected_orbit_ray χ hb]
    rcases (F16.mem_aPos cs b).mp hb with hp | ⟨i, rfl⟩
    · right
      refine ⟨b, hp, ?_, rfl⟩
      by_cases he : Sphi χ b = b
      · exact Or.inl he
      · exact Or.inr (((F16.CpfApi.mem_gammaC_iff χ _).mp hO.2).2 b (orbit_self b) _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Ne.symm he))
    · cases hi : χ.colour i
      · exact Or.inl ⟨⟨i, hi⟩, congrArg ray (projection_neg_simple χ ⟨i, hi⟩)⟩
      · exfalso
        have hf : Sphi χ (-simpleRoot i) = simpleRoot i := by simp [sphi_negative χ, hi]
        have ha : simpleRoot i ∈ aPos cs := (F16.mem_aPos cs _).mpr (Or.inl (simpleRoot_mem_positiveRoots cs i))
        have hne : -simpleRoot i ≠ simpleRoot i := neg_simpleRoot_ne_simpleRoot i i
        have hs : simpleRoot i ∈ orbit (Sphi χ) (-simpleRoot i) := by
          unfold orbit
          rw [hf]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hc := ((F16.CpfApi.mem_gammaC_iff χ _).mp hO.2).2 _ (orbit_self _) _ hs hne
        have hn := ((F49.compat_c1 cs χ).2 _ hb _ ha 0 i rfl).mp hc
        norm_num [simpleRoot] at hn
  · rintro (⟨j, rfl⟩ | ⟨b, hb, hc, rfl⟩)
    · have hb : -simpleRoot j.1 ∈ aPos cs := (F16.mem_aPos cs _).mpr (Or.inr ⟨j.1, rfl⟩)
      have ho := orbit_is_compatible χ hb (Or.inl (by simp [sphi_negative χ, j.2]))
      have hm := hbij.mapsTo ho
      change ray (projection χ (orbitSum (orbit (Sphi χ) (-simpleRoot j.1)))) ∈ rays (sigmaJ χ) at hm
      rwa [projected_orbit_ray χ hb, projection_neg_simple χ j] at hm
    · have h := (F16.mem_aPos cs b).mpr (Or.inl hb)
      have hm := hbij.mapsTo (orbit_is_compatible χ h hc)
      change ray (projection χ (orbitSum (orbit (Sphi χ) b))) ∈ rays (sigmaJ χ) at hm
      rwa [projected_orbit_ray χ h] at hm

end CoxeterProof

/-- Theorem 4.2. -/
theorem theorem42 : Theorem42 := by
  intro I W _ _ _ M cs hirr χ
  refine ⟨?_, ?_, ?_⟩
  · intro T
    exact ⟨Set.ext (fun _ => mem_orbitCone χ T), simplicial_coneOn (fold_independent χ T),
      dim_coneOn (fold_independent χ T)⟩
  · exact ⟨fan_of_stable χ orbitSum (fold_independent χ) (folded_meet χ), fixed_support χ hirr,
      fun T U => folded_meet χ T U⟩
  · have hMeet (T U : StableFace χ) :
        coneOn (projection χ ∘ orbitSum) (orbits (Sphi χ) T.1) ⊓
            coneOn (projection χ ∘ orbitSum) (orbits (Sphi χ) U.1) =
          coneOn (projection χ ∘ orbitSum) (orbits (Sphi χ) (stableInter χ T U).1) := by
      rw [← projected_eq χ T, ← projected_eq χ U, ← projected_eq χ (stableInter χ T U)]
      exact projected_meet χ T U
    have hfan : IsSimplicialFan (sigmaJ χ) := by
      unfold sigmaJ
      rw [show projectedCone χ = fun T => coneOn (projection χ ∘ orbitSum) (orbits (Sphi χ) T.1) from
        funext (projected_eq χ)]
      exact fan_of_stable χ (projection χ ∘ orbitSum) (projected_independent χ) hMeet
    exact ⟨hfan, projected_support χ hirr, projected_orderIso χ, ray_description χ, compatible_orbits_bijOn χ⟩

end FoldedClusterFan
