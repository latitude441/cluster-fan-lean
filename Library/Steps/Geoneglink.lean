/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanlinkd

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of the two present papers. -/

namespace FANGAP

open F1 F16 F74 F18 FANPLACE FANJOIN FANLINKD

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Defs
variable {B W : Type} [Group W]

/-- The inclusion of the vertices of a component into the pairs (root, vector) of `V`, along the inclusion `e` of the nodes. -/
noncomputable def inc {B' : Type} (e : B' → B) (v : CPFVtx B') : CPFVtx B := ⟨Finsupp.mapDomain e v.root, Finsupp.mapDomain e v.pt⟩

open Classical in
/-- `CPF(W_J)`: the join of the complexes `CPF(W_k)` of the components `W_k`, with the vertices written as pairs (root, vector) in `V`:
a face is the union of one face of each `CPF(W_k)`. -/
noncomputable def cpfJ {r : ℕ} (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B) : Finset (Finset (CPFVtx B)) :=
  (Fintype.piFinset fun j => cpf (Q j).cs (Q j).chi).image fun t => Finset.univ.biUnion fun j => (t j).image (inc (e j))

/-- `p` is the orthogonal projection of `V` onto `V_J`, the span of the `α_k` with `k ≠ i`. -/
def IsProjJ (M : CoxeterMatrix B) (i : B) (p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) : Prop :=
  ∀ v, p v ∈ Submodule.span ℝ (simpleRoot '' {k : B | k ≠ i}) ∧ ∀ k, k ≠ i → F16.CoxeterMatrix.geometricForm M (simpleRoot k) (v - p v) = 0

/-- `b` is an almost positive root of `W_J`: an almost positive root of a component. -/
def AlmostPosJ {r : ℕ} (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B) (b : B →₀ ℝ) : Prop :=
  ∃ j, ∃ b' ∈ aPos (Q j).cs, b = Finsupp.mapDomain (e j) b'

end Defs

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

omit [Fintype B] [DecidableEq B] in
theorem mem_VJ {i : B} {v : B →₀ ℝ} : v ∈ Submodule.span ℝ (simpleRoot '' {k : B | k ≠ i}) ↔ v i = 0 := by
  have : (simpleRoot '' {k : B | k ≠ i} : Set (B →₀ ℝ)) = (fun k => Finsupp.single k (1 : ℝ)) '' {k : B | k ≠ i} := rfl
  rw [this, ← Finsupp.supported_eq_span_single, Finsupp.mem_supported]
  constructor
  · intro h
    by_contra h0
    exact h (Finsupp.mem_support_iff.2 h0) rfl
  · intro h k hk
    rintro rfl
    exact Finsupp.mem_support_iff.1 hk h

omit [Fintype B] [DecidableEq B] in
/-- the face structure of `cpfJ` -/
theorem mem_cpfJ {r : ℕ} (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B) (s : Finset (CPFVtx B)) :
    s ∈ cpfJ Q e ↔ ∃ t : ∀ j, Finset (CPFVtx (Q j).B), (∀ j, t j ∈ cpf (Q j).cs (Q j).chi) ∧ ∀ x, x ∈ s ↔ ∃ j, ∃ v ∈ t j, inc (e j) v = x := by
  classical
  unfold cpfJ
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, Fintype.mem_piFinset.1 ht, fun x => ?_⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  · rintro ⟨t, ht, h⟩
    refine ⟨t, Fintype.mem_piFinset.2 ht, ?_⟩
    ext x
    rw [h]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

include cs in
omit [Fintype B] [DecidableEq B] in
/-- a vector of `V_J` that is orthogonal to `V_J` is `0` -/
theorem zero_of_perp {i : B} {v : B →₀ ℝ} (h : v i = 0) (h' : ∀ k, k ≠ i → bf (simpleRoot k) v = 0) : v = 0 := by
  by_contra hv
  have h1 := F16.Glue.geometricForm_pos cs v hv
  have h2 : ∀ w ∈ Submodule.span ℝ (simpleRoot '' {k : B | k ≠ i}), bf w v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨k, hk, rfl⟩ := hx; exact h' k hk
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  rw [h2 v (mem_VJ.2 h)] at h1
  exact lt_irrefl _ h1

/-- the restriction to the nodes `≠ i`: the group `W_J` acts on the components -/
structure Sys (i : B) {r : ℕ} (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B) : Prop where
  ne : ∀ j a, e j a ≠ i
  link : ∀ f : Finset (B →₀ ℝ), (f ∈ gammaC χ ∧ -simpleRoot i ∈ f) ↔
    ∃ F : ∀ j, Finset ((Q j).B →₀ ℝ), (∀ j, F j ∈ gammaC (Q j).chi) ∧ ∀ a, a ∈ f ↔ a = -simpleRoot i ∨ ∃ j, ∃ b ∈ F j, Finsupp.mapDomain (e j) b = a
  tup : ∀ u ∈ F16.parabolic cs {k | k ≠ i}, ∃ g : ∀ j, (Q j).G, ∀ j v, ρ u (Finsupp.mapDomain (e j) v) = Finsupp.mapDomain (e j) (F16.CoxeterSystem.geometricRepresentation (Q j).cs (g j) v)
  pel : ∀ g : ∀ j, (Q j).G, ∃ u ∈ F16.parabolic cs {k | k ≠ i}, ∀ j v, ρ u (Finsupp.mapDomain (e j) v) = Finsupp.mapDomain (e j) (F16.CoxeterSystem.geometricRepresentation (Q j).cs (g j) v)
  inj : ∀ j k b b', b ∈ aPos (Q j).cs → Finsupp.mapDomain (e j) b = Finsupp.mapDomain (e k) b' → j = k
  einj : ∀ j, Function.Injective (e j)

theorem sys (i : B) {r : ℕ} (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B) (hcomp : IsComps χ i Q e) : Sys cs χ i Q e := by
  classical
  obtain ⟨hmatQ, hcolQ, hinjQ, hcrossQ, hcovQ⟩ := hcomp
  obtain ⟨C, hC⟩ : ∃ C : Finset B, C = Finset.univ.erase i := ⟨_, rfl⟩
  have hmemC : ∀ k, k ∈ C ↔ k ≠ i := by
    intro k
    rw [hC, Finset.mem_erase]
    exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ k⟩⟩
  obtain ⟨G, instG, MC, csC, ι, hMC, hιs, hιinj⟩ := F53.EmbApi.restrict_embed cs C
  have : Finite G := Finite.of_injective ι hιinj
  let χC : Bicolouring csC :=
    { colour := fun k => χ.colour k
      comm := fun i j h => by
        show csC.simple i * csC.simple j = csC.simple j * csC.simple i
        apply hιinj
        rw [map_mul, map_mul, hιs, hιs]
        exact (χ.comm i j h).eq }
  have he : Function.Injective (Subtype.val : C → B) := Subtype.val_injective
  have hrange : ∀ k, k ≠ i ↔ ∃ k' : C, (k' : B) = k := fun k => by
    rw [← hmemC]; exact ⟨fun h => ⟨⟨k, h⟩, rfl⟩, by rintro ⟨k', rfl⟩; exact k'.2⟩
  let e1 : ∀ j, (Q j).B → C := fun j a => ⟨e j a, (hmemC _).2 ((hcovQ _).2 ⟨j, a, rfl⟩)⟩
  have hmat1 : ∀ j a a', (Q j).M a a' = MC (e1 j a) (e1 j a') := fun j a a' => by rw [hmatQ, hMC]
  have hinj1 : Function.Injective (fun p : Σ j, (Q j).B => e1 p.1 p.2) := fun p p' h => hinjQ (congrArg Subtype.val h)
  have hcross1 : ∀ j j' a a', j ≠ j' → MC (e1 j a) (e1 j' a') = 2 := fun j j' a a' h => by rw [hMC]; exact hcrossQ j j' a a' h
  have hcov1 : ∀ b : C, ∃ j a, e1 j a = b := fun b => by
    obtain ⟨j, a, h⟩ := (hcovQ b).1 ((hmemC _).1 b.2)
    exact ⟨j, a, Subtype.ext h⟩
  have hlift : ∀ j, ∃ φ : (Q j).G →* G, ∀ a, φ ((Q j).cs.simple a) = csC.simple (e1 j a) := fun j =>
    F49.BaseApi.exists_lift csC (Q j).cs (e1 j) (hmat1 j)
  choose φ hgen1 using hlift
  let pres1 : ParaPres C G := { r := r, Q := Q, y := 1, e := e1, iota := φ }
  have hPD : F49.ProdApiAuxBlock.PD csC χC pres1 := ⟨hgen1, hmat1, hcolQ, hinj1, hcross1, hcov1⟩
  have hv : ∀ j (v : (Q j).B →₀ ℝ), Finsupp.mapDomain (e j) v = Finsupp.mapDomain (Subtype.val : C → B) (Finsupp.mapDomain (e1 j) v) := fun j v => by
    rw [← Finsupp.mapDomain_comp]; rfl
  have hMi := Finsupp.mapDomain_injective (M := ℝ) he
  have hact : ∀ (w : G) (v : C →₀ ℝ), ρ (ι w) (Finsupp.mapDomain Subtype.val v) = Finsupp.mapDomain Subtype.val (F16.CoxeterSystem.geometricRepresentation csC w v) := fun w v =>
    F49.BaseApi.transport_apply cs csC Subtype.val (fun k k' => hMC k k') ι hιs w v
  have hpar : ∀ w : G, ι w ∈ F16.parabolic cs {k | k ≠ i} := by
    intro g
    induction g using CoxeterSystem.simple_induction_left csC with
    | one => rw [map_one]; exact one_mem _
    | mul_simple_left g k ih =>
      rw [map_mul, hιs]
      exact mul_mem (Subgroup.subset_closure ⟨k, (hmemC _).1 k.2, rfl⟩) ih
  have hrng : ∀ u ∈ F16.parabolic cs {k | k ≠ i}, ∃ w, ι w = u := by
    intro u hu
    have : F16.parabolic cs {k | k ≠ i} ≤ ι.range := by
      unfold F16.parabolic
      rw [Subgroup.closure_le]
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨csC.simple ⟨k, (hmemC k).2 hk⟩, hιs _⟩
    exact this hu
  refine ⟨fun j a => (hcovQ _).2 ⟨j, a, rfl⟩, fun f => ?_, fun u hu => ?_, fun g => ?_, fun j k b b' hb h => ?_, fun j a a' h => ?_⟩
  · refine (F49.link_neg cs χ i csC χC Subtype.val he hrange (fun k k' => hMC k k') (fun k => rfl) f).trans ?_
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hg' := (F16.CpfApi.mem_gammaC_iff _ _).1 hg
      have hfin : ∀ j, ∃ F : Finset ((Q j).B →₀ ℝ), ∀ b, b ∈ F ↔ b ∈ aPos (Q j).cs ∧ Finsupp.mapDomain (e1 j) b ∈ g := fun j =>
        ⟨(aPos (Q j).cs).filter fun b => Finsupp.mapDomain (e1 j) b ∈ g, fun b => Finset.mem_filter⟩
      choose F hF using hfin
      refine ⟨F, fun j => (F16.CpfApi.mem_gammaC_iff _ _).2 ⟨fun b hb => ((hF j b).1 hb).1, fun a ha b hb hab => ?_⟩, fun a => ?_⟩
      · refine (F49.ProdApiAuxBlock.compat_block hPD j a b).1 (hg'.2 _ ((hF j a).1 ha).2 _ ((hF j b).1 hb).2 fun h => hab ?_)
        exact Finsupp.mapDomain_injective (hPD.e_inj j) h
      · simp only [Finset.mem_insert, Finset.mem_image]
        refine or_congr Iff.rfl ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨j, b, hb, rfl⟩ := F49.ProdApiAuxBlock.aPos_cover hPD (hg'.1 hx)
          exact ⟨j, b, (hF j b).2 ⟨hb, hx⟩, hv j b⟩
        · rintro ⟨j, b, hb, rfl⟩
          exact ⟨_, ((hF j b).1 hb).2, (hv j b).symm⟩
    · rintro ⟨F, hF, hf⟩
      have hF' := fun j => (F16.CpfApi.mem_gammaC_iff _ _).1 (hF j)
      refine ⟨Finset.univ.biUnion fun j => (F j).image (Finsupp.mapDomain (e1 j)), (F16.CpfApi.mem_gammaC_iff _ _).2 ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, ?_⟩
      · obtain ⟨j, -, hx⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        exact F49.ProdApiAuxBlock.aPos_mem_block hPD j ((hF' j).1 hb)
      · obtain ⟨j, -, hx⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨k, -, hy⟩ := Finset.mem_biUnion.1 hy
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
        by_cases hjk : j = k
        · subst hjk
          exact (F49.ProdApiAuxBlock.compat_block hPD j b b').2 ((hF' j).2 b hb b' hb' fun h => hxy (by rw [h]))
        · exact F49.ProdApiAuxBlock.compat_cross hPD hjk ((hF' j).1 hb) b'
      · ext a
        rw [hf]
        simp only [Finset.mem_insert, Finset.mem_image]
        refine or_congr Iff.rfl ⟨?_, ?_⟩
        · rintro ⟨j, b, hb, rfl⟩
          exact ⟨_, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hb⟩, (hv j b).symm⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨j, -, hx⟩ := Finset.mem_biUnion.1 hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
          exact ⟨j, b, hb, hv j b⟩
  · obtain ⟨w, rfl⟩ := hrng u hu
    obtain ⟨g, hg⟩ := F49.ProdApiAuxBlock.tuple_exists hPD w
    refine ⟨g, fun j v => ?_⟩
    rw [hv, hact, hg j v, hv]
  · refine ⟨ι (pelt pres1 g), hpar _, fun j v => ?_⟩
    rw [hv, hact, F49.ProdApiAuxBlock.pelt_act hPD g j v, hv]
  · rw [hv, hv] at h
    exact F49.ProdApiAuxBlock.block_eq hPD hb (hMi h)
  · exact hPD.e_inj j (Subtype.ext h)

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem act_WJ {i : B} {u : W} (hu : u ∈ F16.parabolic cs {k | k ≠ i}) :
    (∀ v, (ρ u v - v) i = 0) ∧ ∀ v, (∀ k, k ≠ i → bf (simpleRoot k) v = 0) → ρ u v = v := by
  unfold F16.parabolic at hu
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [F16.Glue.geometricRepresentation_simple_apply]
      have : (simpleRoot k : B →₀ ℝ) i = 0 := by unfold simpleRoot; exact Finsupp.single_eq_of_ne' hk
      simp [this]
    · rw [F16.Glue.geometricRepresentation_simple_apply, hv k hk]; simp
  | one => exact ⟨fun v => by rw [F16.Glue.geometricRepresentation_one_apply, sub_self]; rfl, fun v _ => F16.Glue.geometricRepresentation_one_apply cs v⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [F16.Glue.geometricRepresentation_mul_apply, ← sub_add_sub_cancel _ (ρ y v), Finsupp.add_apply, hx.1, hy.1, add_zero]
    · rw [F16.Glue.geometricRepresentation_mul_apply, hy.2 v hv, hx.2 v hv]
  | inv x _ hx =>
    have e : ∀ v, ρ x (ρ x⁻¹ v) = v := fun v => by rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
    have e' : ∀ v, ρ x⁻¹ (ρ x v) = v := fun v => by rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · have := hx.1 (ρ x⁻¹ v)
      rw [e, Finsupp.sub_apply] at this
      rw [Finsupp.sub_apply]; linarith
    · conv_lhs => rw [← hx.2 v hv]
      exact e' v

section Proj
variable {i : B} {p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)} (hp : IsProjJ M i p)
include cs hp

omit [Fintype B] [DecidableEq B] in
theorem proj_uniq {v w : B →₀ ℝ} (h0 : w i = 0) (h1 : ∀ k, k ≠ i → bf (simpleRoot k) (v - w) = 0) : p v = w := by
  refine sub_eq_zero.1 (zero_of_perp cs (i := i) ?_ fun k hk => ?_)
  · rw [Finsupp.sub_apply, h0, mem_VJ.1 (hp v).1, sub_zero]
  · have := (hp v).2 k hk
    rw [show p v - w = (v - w) - (v - p v) by abel, map_sub, h1 k hk, this, sub_zero]

omit [Fintype B] [DecidableEq B] in
theorem proj_comm {u : W} (hu : u ∈ F16.parabolic cs {k | k ≠ i}) (v : B →₀ ℝ) : p (ρ u v) = ρ u (p v) := by
  obtain ⟨h1, h2⟩ := act_WJ cs hu
  refine proj_uniq cs hp ?_ fun k hk => ?_
  · have := h1 (p v)
    rwa [Finsupp.sub_apply, mem_VJ.1 (hp v).1, sub_zero] at this
  · rw [← map_sub, h2 _ (hp v).2]; exact (hp v).2 k hk

theorem proj_neg {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) : p (lamb χ ω (-simpleRoot i)) = 0 := by
  refine proj_uniq cs hp rfl fun k hk => ?_
  rw [sub_zero, map_neg, map_neg, lamb_simple]
  have h0 : bf (simpleRoot k) (ω i) = 0 := by rw [hω, ite_eq_right hk]
  split_ifs <;> simp [h0]

theorem proj_lam {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {r : ℕ} {Q : Fin r → CoxFactor} {e : ∀ j, (Q j).B → B} (hcomp : IsComps χ i Q e)
    {ω' : ∀ j, (Q j).B → (Q j).B →₀ ℝ} (hω' : ∀ j, IsFundamentalWeights (Q j).M (ω' j)) (j : Fin r) (b : (Q j).B →₀ ℝ) :
    p (lamb χ ω (Finsupp.mapDomain (e j) b)) = Finsupp.mapDomain (e j) (lamb (Q j).chi (ω' j) b) := by
  obtain ⟨hmat, hcol, hinj, hcross, hcov⟩ := hcomp
  have hne : ∀ j a, e j a ≠ i := fun j a => (hcov _).2 ⟨j, a, rfl⟩
  have hein : Function.Injective (e j) := fun a a' h => by
    have := @hinj ⟨j, a⟩ ⟨j, a'⟩ h
    simpa using this
  have hpw : ∀ a, p (ω (e j a)) = Finsupp.mapDomain (e j) (ω' j a) := fun a => by
    refine proj_uniq cs hp ?_ fun k hk => ?_
    · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨a', h⟩; exact hne j a' h
    · obtain ⟨j', a', rfl⟩ := (hcov k).1 hk
      rw [map_sub, hω]
      by_cases hj : j' = j
      · subst hj
        rw [F49.BaseApi.form_mapDomain (e j') (hmat j'), hω']
        by_cases h : a' = a
        · subst h; simp
        · rw [ite_eq_right h, ite_eq_right fun h' => h (hein h'), sub_zero]
      · have h0 : ∀ v : (Q j).B →₀ ℝ, bf (simpleRoot (e j' a')) (Finsupp.mapDomain (e j) v) = 0 := fun v => by
          induction v using Finsupp.induction_linear with
          | zero => simp
          | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, hf, hg, add_zero]
          | single a c =>
            rw [Finsupp.mapDomain_single]
            unfold simpleRoot
            rw [F16.Glue.geometricForm_single_single, hcross j' j a' a hj]
            simp
        have hd : e j' a' ≠ e j a := fun h => hj (by
          have := @hinj ⟨j', a'⟩ ⟨j, a⟩ h
          exact (Sigma.mk.inj_iff.1 this).1)
        rw [h0, ite_eq_right hd, sub_zero]
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg, map_add, Finsupp.mapDomain_add]
  | single a c =>
    have h1 : (Finsupp.single a c : (Q j).B →₀ ℝ) = c • simpleRoot a := by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : Finsupp.mapDomain (e j) (simpleRoot a : (Q j).B →₀ ℝ) = simpleRoot (e j a) := by unfold simpleRoot; rw [Finsupp.mapDomain_single]
    rw [h1, Finsupp.mapDomain_smul, h2, map_smul, map_smul, map_smul, Finsupp.mapDomain_smul, lamb_simple, lamb_simple, hcol]
    congr 1
    split_ifs
    · rw [map_neg, map_smul, hpw, ← Finsupp.mapDomain_smul]
      exact (F49.ProdApiAuxBlock.mapDomain_neg' _ _).symm
    · rw [map_smul, hpw, Finsupp.mapDomain_smul]
end Proj

theorem xv_black (χb : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {i : B} (hb : χb.colour i = true) : xv χb (-simpleRoot i) = -((1 / 2 : ℝ) • ω i) :=
  ((F41.xv_simpleRoot cs (⟨χb.colour, χb.comm⟩ : F41.Bicolouring cs) ω hω).1 i hb).2

/-- the stabiliser of `λ_(-α_i)` is `W_J` -/
theorem stab_WJ {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {i : B} {u : W} (h : ρ u (lamb χ ω (-simpleRoot i)) = lamb χ ω (-simpleRoot i)) :
    u ∈ F16.parabolic cs {k | k ≠ i} := by
  have h1 : ρ u ((1 / 2 : ℝ) • ω i) = (1 / 2 : ℝ) • ω i := by
    rw [map_neg, map_neg, neg_inj, lamb_simple] at h
    split_ifs at h
    · rwa [map_neg, neg_inj] at h
    · exact h
  obtain ⟨χb, hb⟩ : ∃ χb : Bicolouring cs, χb.colour i = true := by
    cases hc : χ.colour i
    · exact ⟨⟨fun k => !χ.colour k, fun a b hab => χ.comm a b (by simpa using hab)⟩, by simp [hc]⟩
    · exact ⟨χ, hc⟩
  have h2 := F49.stab_sigmaJ0 cs χb {i} true (fun k hk => by rw [Finset.mem_singleton.1 hk, hb])
  have h3 : u ∈ stabF cs (({i} : Finset B).image fun i => (⟨-simpleRoot i, xv χb (-simpleRoot i)⟩ : CPFVtx B)) := by
    show Finset.image _ (Finset.image _ {i}) = Finset.image _ {i}
    rw [Finset.image_singleton, Finset.image_singleton, xv_black cs χb hω hb]
    unfold act
    rw [map_neg, h1]
  rw [h2, ite_eq_left rfl] at h3
  obtain ⟨w, hw, rfl⟩ := h3
  have : (MulAut.conj (1 : W)).toMonoidHom w = w := by simp
  rw [this]
  have hs : ((({i} : Finset B) : Set B)ᶜ) = {k | k ≠ i} := by ext k; simp
  rw [← hs]; exact hw

/-- the faces of `CPF(W)`, with the vectors `λ_b` -/
theorem mem_cpf_lam (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ u : W, ∀ v : CPFVtx B, v ∈ s ↔ ∃ a ∈ f, (⟨a, ρ u (lamb χ ω a)⟩ : CPFVtx B) = v := by
  obtain ⟨st, hst⟩ := ex_st cs
  rw [F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨f, hf, u, h⟩
    refine ⟨f, hf, u * χ.prod false, fun v => (h v).trans (exists_congr fun a => and_congr_right fun ha => ?_)⟩
    rw [xv_lam cs χ hM hω hst (((F16.CpfApi.mem_gammaC_iff _ _).1 hf).1 ha), F16.Glue.geometricRepresentation_mul_apply]
  · rintro ⟨f, hf, u, h⟩
    refine ⟨f, hf, u * (χ.prod false)⁻¹, fun v => (h v).trans (exists_congr fun a => and_congr_right fun ha => ?_)⟩
    rw [xv_lam cs χ hM hω hst (((F16.CpfApi.mem_gammaC_iff _ _).1 hf).1 ha), ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]

section Faces
variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {i : B} {r : ℕ} {Q : Fin r → CoxFactor} {e : ∀ j, (Q j).B → B} (S : Sys cs χ i Q e)

omit [Fintype B] [DecidableEq B] in
theorem fin_of (F : ∀ j, Finset ((Q j).B →₀ ℝ)) (g : (B →₀ ℝ) → CPFVtx B) :
    ∃ s : Finset (CPFVtx B), ∀ x, x ∈ s ↔ ∃ j, ∃ b ∈ F j, g (Finsupp.mapDomain (e j) b) = x := by
  classical
  refine ⟨Finset.univ.biUnion fun j => (F j).image fun b => g (Finsupp.mapDomain (e j) b), fun x => ?_⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

omit [DecidableEq B] in
include S in
theorem ne_neg (j : Fin r) (b : (Q j).B →₀ ℝ) : Finsupp.mapDomain (e j) b ≠ -simpleRoot i := fun h => by
  have h1 := DFunLike.congr_fun h i
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, h⟩; exact S.ne j a h)] at h1
  simp [simpleRoot] at h1

include hM hω S in
/-- the faces of the link of `v_i` -/
theorem mem_link_lam (s : Finset (CPFVtx B)) : s ∈ link (cpf cs χ) {(⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩ : CPFVtx B)} ↔
    ∃ F : ∀ j, Finset ((Q j).B →₀ ℝ), (∀ j, F j ∈ gammaC (Q j).chi) ∧ ∃ u ∈ F16.parabolic cs {k | k ≠ i},
      ∀ x, x ∈ s ↔ ∃ j, ∃ b ∈ F j, (⟨Finsupp.mapDomain (e j) b, ρ u (lamb χ ω (Finsupp.mapDomain (e j) b))⟩ : CPFVtx B) = x := by
  classical
  rw [F1.Sphere.mem_link]
  constructor
  · rintro ⟨-, hd, h⟩
    obtain ⟨f, hf, u, hu⟩ := (mem_cpf_lam cs χ hM hω _).1 h
    have hmem : ∀ x, x ∈ s ↔ x ∈ s ∪ {(⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩ : CPFVtx B)} ∧ x ≠ ⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩ := fun x => by
      rw [Finset.disjoint_singleton_right] at hd
      rw [Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro hx; exact ⟨Or.inl hx, fun h => hd (h ▸ hx)⟩
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h h'
    obtain ⟨a, ha, hav⟩ := (hu _).1 (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    obtain ⟨h1, h2⟩ := CPFVtx.mk.inj hav
    subst h1
    obtain ⟨F, hF, hFf⟩ := (S.link f).1 ⟨hf, ha⟩
    refine ⟨F, hF, u, stab_WJ cs χ hω h2, fun x => ?_⟩
    rw [hmem, hu]
    constructor
    · rintro ⟨⟨a, haf, rfl⟩, hne⟩
      rcases (hFf a).1 haf with rfl | ⟨j, b, hb, rfl⟩
      · exact absurd hav hne
      · exact ⟨j, b, hb, rfl⟩
    · rintro ⟨j, b, hb, rfl⟩
      exact ⟨⟨_, (hFf _).2 (Or.inr ⟨j, b, hb, rfl⟩), rfl⟩, fun h => ne_neg cs χ S j b (CPFVtx.mk.inj h).1⟩
  · rintro ⟨F, hF, u, hu, hs⟩
    obtain ⟨f0, hf0⟩ : ∃ f0 : Finset (B →₀ ℝ), ∀ a, a ∈ f0 ↔ a = -simpleRoot i ∨ ∃ j, ∃ b ∈ F j, Finsupp.mapDomain (e j) b = a :=
      ⟨insert (-simpleRoot i) (Finset.univ.biUnion fun j => (F j).image (Finsupp.mapDomain (e j))), fun a => by
        simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]⟩
    have hf := (S.link f0).2 ⟨F, hF, hf0⟩
    have hfix : ρ u (lamb χ ω (-simpleRoot i)) = lamb χ ω (-simpleRoot i) := (act_WJ cs hu).2 _ fun k hk => by
      have h0 : bf (simpleRoot k) (ω i) = 0 := by rw [hω, ite_eq_right hk]
      rw [map_neg, map_neg, lamb_simple]
      split_ifs <;> simp [h0]
    have hcp : s ∪ {(⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩ : CPFVtx B)} ∈ cpf cs χ := by
      refine (mem_cpf_lam cs χ hM hω _).2 ⟨f0, hf.1, u, fun v => ?_⟩
      rw [Finset.mem_union, Finset.mem_singleton, hs]
      constructor
      · rintro (⟨j, b, hb, rfl⟩ | rfl)
        · exact ⟨_, (hf0 _).2 (Or.inr ⟨j, b, hb, rfl⟩), rfl⟩
        · exact ⟨_, (hf0 _).2 (Or.inl rfl), by rw [hfix]⟩
      · rintro ⟨a, ha, rfl⟩
        rcases (hf0 a).1 ha with rfl | ⟨j, b, hb, rfl⟩
        · exact Or.inr (by rw [hfix])
        · exact Or.inl ⟨j, b, hb, rfl⟩
    refine ⟨(F16.cpf_isComplex cs χ).2 _ hcp _ Finset.subset_union_left, Finset.disjoint_singleton_right.2 fun h => ?_, hcp⟩
    obtain ⟨j, b, -, h⟩ := (hs _).1 h
    exact ne_neg cs χ S j b (CPFVtx.mk.inj h).1

include hM hω S in
/-- the vertices of the link of `v_i` -/
theorem mem_verts_link (v : CPFVtx B) : v ∈ verts (link (cpf cs χ) {(⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩ : CPFVtx B)}) ↔
    ∃ j, ∃ b ∈ aPos (Q j).cs, ∃ u ∈ F16.parabolic cs {k | k ≠ i}, v = ⟨Finsupp.mapDomain (e j) b, ρ u (lamb χ ω (Finsupp.mapDomain (e j) b))⟩ := by
  classical
  rw [F18.JoinApi.mem_verts_iff, mem_link_lam cs χ hM hω S]
  constructor
  · rintro ⟨F, hF, u, hu, h⟩
    obtain ⟨j, b, hb, h⟩ := (h v).1 (Finset.mem_singleton_self v)
    exact ⟨j, b, ((F16.CpfApi.mem_gammaC_iff _ _).1 (hF j)).1 hb, u, hu, h.symm⟩
  · rintro ⟨j, b, hb, u, hu, rfl⟩
    refine ⟨Function.update (fun _ => ∅) j {b}, fun k => ?_, u, hu, fun x => ?_⟩
    · by_cases hk : k = j
      · subst hk
        rw [Function.update_self, F16.CpfApi.mem_gammaC_iff]
        refine ⟨Finset.singleton_subset_iff.2 hb, fun a ha a' ha' h => absurd ?_ h⟩
        rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 ha']
      · rw [Function.update_of_ne hk]; exact (F16.gammaC_isComplex _ _).1
    · rw [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨j, b, by rw [Function.update_self]; exact Finset.mem_singleton_self b, rfl⟩
      · rintro ⟨k, b', hb', rfl⟩
        by_cases hk : k = j
        · subst hk
          rw [Function.update_self, Finset.mem_singleton] at hb'
          rw [hb']
        · rw [Function.update_of_ne hk] at hb'; exact absurd hb' (Finset.notMem_empty _)

include hω S in
/-- the faces of `CPF(W_J)` -/
theorem mem_cpfJ_lam (hcomp : IsComps χ i Q e) {ω' : ∀ j, (Q j).B → (Q j).B →₀ ℝ} (hω' : ∀ j, IsFundamentalWeights (Q j).M (ω' j)) {p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)} (hp : IsProjJ M i p)
    (s : Finset (CPFVtx B)) : s ∈ cpfJ Q e ↔
    ∃ F : ∀ j, Finset ((Q j).B →₀ ℝ), (∀ j, F j ∈ gammaC (Q j).chi) ∧ ∃ u ∈ F16.parabolic cs {k | k ≠ i},
      ∀ x, x ∈ s ↔ ∃ j, ∃ b ∈ F j, (⟨Finsupp.mapDomain (e j) b, ρ u (p (lamb χ ω (Finsupp.mapDomain (e j) b)))⟩ : CPFVtx B) = x := by
  classical
  have key : ∀ (u : W) (g : ∀ j, (Q j).G), (∀ j v, ρ u (Finsupp.mapDomain (e j) v) = Finsupp.mapDomain (e j) (F16.CoxeterSystem.geometricRepresentation (Q j).cs (g j) v)) → ∀ j b,
      (⟨Finsupp.mapDomain (e j) b, ρ u (p (lamb χ ω (Finsupp.mapDomain (e j) b)))⟩ : CPFVtx B) =
        inc (e j) ⟨b, F16.CoxeterSystem.geometricRepresentation (Q j).cs (g j) (lamb (Q j).chi (ω' j) b)⟩ := fun u g h j b => by
    rw [proj_lam cs χ hp hω hcomp hω' j b, h]; rfl
  rw [mem_cpfJ]
  constructor
  · rintro ⟨t, ht, hs⟩
    choose F hF g hg using fun j => (mem_cpf_lam (Q j).cs (Q j).chi (Q j).irr (hω' j) (t j)).1 (ht j)
    obtain ⟨u, hu, h⟩ := S.pel g
    refine ⟨F, hF, u, hu, fun x => (hs x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨j, v, hv, rfl⟩
      obtain ⟨b, hb, rfl⟩ := (hg j v).1 hv
      exact ⟨j, b, hb, key u g h j b⟩
    · rintro ⟨j, b, hb, rfl⟩
      exact ⟨j, _, (hg j _).2 ⟨b, hb, rfl⟩, (key u g h j b).symm⟩
  · rintro ⟨F, hF, u, hu, hs⟩
    obtain ⟨g, h⟩ := S.tup u hu
    have hex : ∀ j, ∃ t : Finset (CPFVtx (Q j).B), ∀ v, v ∈ t ↔ ∃ b ∈ F j, (⟨b, F16.CoxeterSystem.geometricRepresentation (Q j).cs (g j) (lamb (Q j).chi (ω' j) b)⟩ : CPFVtx (Q j).B) = v := fun j =>
      ⟨(F j).image fun b => ⟨b, F16.CoxeterSystem.geometricRepresentation (Q j).cs (g j) (lamb (Q j).chi (ω' j) b)⟩, fun v => by simp only [Finset.mem_image]⟩
    choose t ht using hex
    refine ⟨t, fun j => (mem_cpf_lam (Q j).cs (Q j).chi (Q j).irr (hω' j) (t j)).2 ⟨F j, hF j, g j, ht j⟩, fun x => (hs x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨j, b, hb, rfl⟩
      exact ⟨j, _, (ht j _).2 ⟨b, hb, rfl⟩, (key u g h j b).symm⟩
    · rintro ⟨j, v, hv, rfl⟩
      obtain ⟨b, hb, rfl⟩ := (ht j v).1 hv
      exact ⟨j, b, hb, key u g h j b⟩

include S in
/-- part (1) -/
theorem clusters : {D : Set (B →₀ ℝ) | ∃ C, F74.IsCluster χ C ∧ -simpleRoot i ∈ C ∧ D = (C : Set (B →₀ ℝ)) \ {-simpleRoot i}} =
    {D | ∃ F : ∀ j, Finset ((Q j).B →₀ ℝ), (∀ j, F74.IsCluster (Q j).chi (F j)) ∧ D = ⋃ j, Finsupp.mapDomain (e j) '' (F j : Set ((Q j).B →₀ ℝ))} := by
  classical
  have hD : ∀ {C : Finset (B →₀ ℝ)} {F : ∀ j, Finset ((Q j).B →₀ ℝ)}, (∀ a, a ∈ C ↔ a = -simpleRoot i ∨ ∃ j, ∃ b ∈ F j, Finsupp.mapDomain (e j) b = a) →
      (C : Set (B →₀ ℝ)) \ {-simpleRoot i} = ⋃ j, Finsupp.mapDomain (e j) '' (F j : Set ((Q j).B →₀ ℝ)) := fun {C F} h => by
    ext a
    simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image, h]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · rintro ⟨j, b, hb, rfl⟩
      exact ⟨Or.inr ⟨j, b, hb, rfl⟩, ne_neg cs χ S j b⟩
  have hin : ∀ {F F' : ∀ j, Finset ((Q j).B →₀ ℝ)}, (∀ j, F j ∈ gammaC (Q j).chi) → ∀ {j b}, b ∈ F j → (∃ k, ∃ b' ∈ F' k, Finsupp.mapDomain (e k) b' = Finsupp.mapDomain (e j) b) → b ∈ F' j := by
    rintro F F' hF j b hb ⟨k, b', hb', h⟩
    obtain rfl := S.inj j k b b' (((F16.CpfApi.mem_gammaC_iff _ _).1 (hF j)).1 hb) h.symm
    rwa [← Finsupp.mapDomain_injective (S.einj j) h]
  ext D
  constructor
  · rintro ⟨C, ⟨hC, hmax⟩, hi, rfl⟩
    obtain ⟨F, hF, hFC⟩ := (S.link C).1 ⟨hC, hi⟩
    refine ⟨F, fun j => ⟨hF j, fun G hG hFG => Finset.Subset.antisymm hFG fun b hb => ?_⟩, hD hFC⟩
    obtain ⟨C', hC'⟩ : ∃ C' : Finset (B →₀ ℝ), ∀ a, a ∈ C' ↔ a = -simpleRoot i ∨ ∃ k, ∃ b ∈ Function.update F j G k, Finsupp.mapDomain (e k) b = a :=
      ⟨insert (-simpleRoot i) (Finset.univ.biUnion fun k => (Function.update F j G k).image (Finsupp.mapDomain (e k))), fun a => by
        simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]⟩
    have hG' : ∀ k, Function.update F j G k ∈ gammaC (Q k).chi := fun k => by
      by_cases hk : k = j
      · subst hk; rw [Function.update_self]; exact hG
      · rw [Function.update_of_ne hk]; exact hF k
    have h1 := (S.link C').2 ⟨_, hG', hC'⟩
    have h2 : C = C' := hmax C' h1.1 fun a ha => by
      rw [hC']
      rcases (hFC a).1 ha with h | ⟨k, c, hc, rfl⟩
      · exact Or.inl h
      · refine Or.inr ⟨k, c, ?_, rfl⟩
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]; exact hFG hc
        · rw [Function.update_of_ne hk]; exact hc
    have hb' : b ∈ Function.update F j G j := by rw [Function.update_self]; exact hb
    have h3 : Finsupp.mapDomain (e j) b ∈ C := by rw [h2]; exact (hC' _).2 (Or.inr ⟨j, b, hb', rfl⟩)
    exact hin hG' hb' (((hFC _).1 h3).resolve_left (ne_neg cs χ S j b))
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : Finset (B →₀ ℝ), ∀ a, a ∈ C ↔ a = -simpleRoot i ∨ ∃ k, ∃ b ∈ F k, Finsupp.mapDomain (e k) b = a :=
      ⟨insert (-simpleRoot i) (Finset.univ.biUnion fun k => (F k).image (Finsupp.mapDomain (e k))), fun a => by
        simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]⟩
    have h1 := (S.link C).2 ⟨F, fun j => (hF j).1, hC⟩
    refine ⟨C, ⟨h1.1, fun C' hC' hs => ?_⟩, h1.2, (hD hC).symm⟩
    obtain ⟨F', hF', hFC'⟩ := (S.link C').1 ⟨hC', hs h1.2⟩
    have h2 : ∀ j, F j = F' j := fun j => (hF j).2 _ (hF' j) fun b hb =>
      hin (fun j => (hF j).1) hb (((hFC' _).1 (hs ((hC _).2 (Or.inr ⟨j, b, hb, rfl⟩)))).resolve_left (ne_neg cs χ S j b))
    ext a
    rw [hC, hFC']
    simp only [h2]
end Faces

/--
**Lemma 2.30**, the link of the vertex `v_i = (-α_i, λ_{-α_i})` in `CPF(W)`.

Source: geometry paper, Lemma 2.30 (`lem:neglink`), parts (1), (2) and (3).

Data. `W` is a finite irreducible Coxeter group with a two-colouring `χ`; `ω` are the fundamental weights; `lamb χ ω` is the linear map `b ↦ λ_b` of the paper (`(1/2) • ω i` is the printed weight, because the form of the library has
`(α_i, α_i) = 1`). `Q j`, `e j`, `j < r`, are the irreducible components of `W_J`, `J = I ∖ {i}`, with their diagrams and colours, and the inclusions of their nodes (`IsComps`). `F16.parabolic cs {k | k ≠ i}` is `W_J`.
`p` is the orthogonal projection onto `V_J`. `cpfJ Q e` is `CPF(W_J)`: the join of the complexes `CPF(Q j)`, with the vertices written as pairs (root, vector) in `V`. All these data exist by `link_data_exist`.

What it says. (0) `v_i` is a vertex of `CPF(W)`. (1) The sets `C ∖ {-α_i}`, for the clusters `C` with `-α_i ∈ C`, are exactly the unions of one cluster of each component. (2) `p` commutes with `W_J`; `p(λ_{-α_i}) = 0`; for an almost
positive root `b` of a component, `p(λ_b)` is the vector `λ_b` of the component (the right side is the image of a vector of the space of the component, so it is in the span of the roots of the component). (3) The vertices of the
link of `v_i` are exactly the pairs `(b, g λ_b)`, `g ∈ W_J`, `b` an almost positive root of `W_J`; the map `Ψ` with `Ψ(b, g λ_b) = (b, g p(λ_b))` is well defined and is a bijection from the vertices of the link onto the vertices of
`CPF(W_J)`; a set of vertices is a face of the link if and only if its image is a face of `CPF(W_J)`; and `Ψ` commutes with `W_J`.

Proof. A vector of `V_J` that is orthogonal to `V_J` is `0`, so `p` is unique and commutes with `W_J`; `λ_{-α_i}` is a multiple of `ω_i`, which is orthogonal to `V_J`; and the products of `p(λ_{α_k})` with the simple roots of `J` are
those of the weight of the component. A face of `CPF(W)` is a set of vectors `(b, w λ_b)` with one `w` and `b` in a cluster. If `v_i` is in it with the vector `λ_{-α_i}`, then `w` fixes `ω_i`, so `w ∈ W_J`. The compatibility of
`-α_i` with `b` says that `α_i` is not in the support of `b`, and two roots in different components are always compatible. So the faces of the link are given by `W_J` and one part of a cluster for each component, and this is
the description of the faces of `CPF(W_J)`.

What it does not say. The paper identifies the vertex `[x;y]` with a pair (root, vector); here the vertices are these pairs from the start. The lemma is for irreducible `W`, which is the standing assumption of the paper.
-/
theorem link_of_negative_simple (hM : IsIrreducible M) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (r : ℕ) (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B)
    (hcomp : IsComps χ i Q e) (ω' : ∀ j, (Q j).B → (Q j).B →₀ ℝ) (hω' : ∀ j, IsFundamentalWeights (Q j).M (ω' j)) (p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hp : IsProjJ M i p) :
    (⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩ : CPFVtx B) ∈ verts (cpf cs χ) ∧
    {D : Set (B →₀ ℝ) | ∃ C, F74.IsCluster χ C ∧ -simpleRoot i ∈ C ∧ D = (C : Set (B →₀ ℝ)) \ {-simpleRoot i}} =
      {D | ∃ F : ∀ j, Finset ((Q j).B →₀ ℝ), (∀ j, F74.IsCluster (Q j).chi (F j)) ∧ D = ⋃ j, Finsupp.mapDomain (e j) '' (F j : Set ((Q j).B →₀ ℝ))} ∧
    ((∀ u ∈ F16.parabolic cs {k | k ≠ i}, ∀ v, p (ρ u v) = ρ u (p v)) ∧ p (lamb χ ω (-simpleRoot i)) = 0 ∧
      ∀ j, ∀ b ∈ aPos (Q j).cs, p (lamb χ ω (Finsupp.mapDomain (e j) b)) = Finsupp.mapDomain (e j) (lamb (Q j).chi (ω' j) b)) ∧
    (∀ v, v ∈ verts (link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩}) ↔ ∃ b, AlmostPosJ Q e b ∧ ∃ g ∈ F16.parabolic cs {k | k ≠ i}, v = ⟨b, ρ g (lamb χ ω b)⟩) ∧
    ∃ Ψ : CPFVtx B → CPFVtx B, (∀ b, AlmostPosJ Q e b → ∀ g ∈ F16.parabolic cs {k | k ≠ i}, Ψ ⟨b, ρ g (lamb χ ω b)⟩ = ⟨b, ρ g (p (lamb χ ω b))⟩) ∧
      Set.BijOn Ψ (verts (link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩})) (verts (cpfJ Q e)) ∧
      (∀ t ⊆ verts (link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩}), t ∈ link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩} ↔ t.image Ψ ∈ cpfJ Q e) ∧
      ∀ g ∈ F16.parabolic cs {k | k ≠ i}, ∀ v ∈ verts (link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩}),
        act cs g v ∈ verts (link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩}) ∧ Ψ (act cs g v) = act cs g (Ψ v) := by
  classical
  have S := sys cs χ i Q e hcomp
  have hL := mem_link_lam cs χ hM hω S
  have hV := mem_verts_link cs χ hM hω S
  have hJ := mem_cpfJ_lam cs χ hω S hcomp hω' hp
  set v0 : CPFVtx B := ⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩ with hv0
  have hemp : (∅ : Finset (CPFVtx B)) ∈ link (cpf cs χ) {v0} := (hL _).2 ⟨fun _ => ∅, fun _ => (F16.gammaC_isComplex _ _).1, 1, one_mem _, fun x => by simp⟩
  have hsub : ∀ {t}, t ∈ link (cpf cs χ) {v0} → t ⊆ verts (link (cpf cs χ) {v0}) := fun {t} ht x hx => by
    obtain ⟨F, hF, u, hu, h⟩ := (hL t).1 ht
    obtain ⟨j, b, hb, h⟩ := (h x).1 hx
    exact (hV x).2 ⟨j, b, ((F16.CpfApi.mem_gammaC_iff _ _).1 (hF j)).1 hb, u, hu, h.symm⟩
  let Ψ : CPFVtx B → CPFVtx B := fun v => ⟨v.root, p v.pt⟩
  have hΨ : ∀ {u}, u ∈ F16.parabolic cs {k | k ≠ i} → ∀ b, Ψ ⟨b, ρ u (lamb χ ω b)⟩ = ⟨b, ρ u (p (lamb χ ω b))⟩ := fun {u} hu b =>
    congrArg (CPFVtx.mk b) (proj_comm cs hp hu _)
  have himg : ∀ {t}, t ∈ link (cpf cs χ) {v0} → t.image Ψ ∈ cpfJ Q e := fun {t} ht => by
    obtain ⟨F, hF, u, hu, h⟩ := (hL t).1 ht
    refine (hJ _).2 ⟨F, hF, u, hu, fun x => ?_⟩
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, b, hb, rfl⟩ := (h y).1 hy
      exact ⟨j, b, hb, (hΨ hu _).symm⟩
    · rintro ⟨j, b, hb, rfl⟩
      exact ⟨_, (h _).2 ⟨j, b, hb, rfl⟩, hΨ hu _⟩
  have hsur : ∀ {s}, s ∈ cpfJ Q e → ∃ t ∈ link (cpf cs χ) {v0}, t.image Ψ = s := fun {s} hs => by
    obtain ⟨F, hF, u, hu, h⟩ := (hJ s).1 hs
    obtain ⟨t, ht⟩ := fin_of (e := e) F fun b => (⟨b, ρ u (lamb χ ω b)⟩ : CPFVtx B)
    refine ⟨t, (hL t).2 ⟨F, hF, u, hu, ht⟩, ?_⟩
    ext x
    rw [Finset.mem_image, h]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, b, hb, rfl⟩ := (ht y).1 hy
      exact ⟨j, b, hb, (hΨ hu _).symm⟩
    · rintro ⟨j, b, hb, rfl⟩
      exact ⟨_, (ht _).2 ⟨j, b, hb, rfl⟩, hΨ hu _⟩
  have hinj : Set.InjOn Ψ (verts (link (cpf cs χ) {v0})) := by
    intro v hv v' hv' h
    obtain ⟨j, b, hb, u, hu, rfl⟩ := (hV v).1 hv
    obtain ⟨j', b', hb', u', hu', rfl⟩ := (hV v').1 hv'
    obtain ⟨h1, h2⟩ := CPFVtx.mk.inj h
    simp only at h1 h2
    rw [← h1] at h2 ⊢
    refine congrArg (CPFVtx.mk _) (sub_eq_zero.1 ?_)
    set l := lamb χ ω (Finsupp.mapDomain (e j) b)
    have h3 : (ρ u l - ρ u' l) i = 0 := by
      have a1 := (act_WJ cs hu).1 l
      have a2 := (act_WJ cs hu').1 l
      rw [Finsupp.sub_apply] at a1 a2 ⊢
      linarith
    have h4 : p (ρ u l - ρ u' l) = ρ u l - ρ u' l := proj_uniq cs hp h3 fun k _ => by rw [sub_self, map_zero]
    rw [← h4, map_sub, h2, sub_self]
  refine ⟨?_, clusters cs χ S, ⟨fun u hu v => proj_comm cs hp hu v, proj_neg cs χ hp hω, fun j b _ => proj_lam cs χ hp hω hcomp hω' j b⟩, fun v => ?_, Ψ, ?_, ⟨?_, hinj, ?_⟩, fun t ht => ⟨himg, fun h => ?_⟩, ?_⟩
  · rw [F18.JoinApi.mem_verts_iff]
    have := ((F1.Sphere.mem_link _ _ _).1 hemp).2.2
    rwa [Finset.empty_union] at this
  · rw [hV]
    constructor
    · rintro ⟨j, b, hb, u, hu, rfl⟩; exact ⟨_, ⟨j, b, hb, rfl⟩, u, hu, rfl⟩
    · rintro ⟨_, ⟨j, b, hb, rfl⟩, u, hu, rfl⟩; exact ⟨j, b, hb, u, hu, rfl⟩
  · exact fun b _ g hg => hΨ hg b
  · intro v hv
    have h1 := himg ((F18.JoinApi.mem_verts_iff _ v).1 hv)
    rw [Finset.image_singleton] at h1
    exact (F18.JoinApi.mem_verts_iff _ _).2 h1
  · intro w hw
    obtain ⟨t, ht, h⟩ := hsur ((F18.JoinApi.mem_verts_iff _ w).1 hw)
    have : w ∈ t.image Ψ := by rw [h]; exact Finset.mem_singleton_self w
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 this
    exact ⟨v, hsub ht hv, rfl⟩
  · obtain ⟨t', ht', h'⟩ := hsur h
    have : t = t' := by
      ext x
      constructor
      · intro hx
        have : Ψ x ∈ t'.image Ψ := by rw [h']; exact Finset.mem_image_of_mem _ hx
        obtain ⟨y, hy, e⟩ := Finset.mem_image.1 this
        rwa [← hinj (hsub ht' hy) (ht hx) e]
      · intro hx
        have : Ψ x ∈ t.image Ψ := by rw [← h']; exact Finset.mem_image_of_mem _ hx
        obtain ⟨y, hy, e⟩ := Finset.mem_image.1 this
        rwa [← hinj (ht hy) (hsub ht' hx) e]
    rwa [this]
  · intro g hg v hv
    obtain ⟨j, b, hb, u, hu, rfl⟩ := (hV v).1 hv
    refine ⟨(hV _).2 ⟨j, b, hb, g * u, mul_mem hg hu, ?_⟩, ?_⟩
    · unfold act; rw [F16.Glue.geometricRepresentation_mul_apply]
    · exact congrArg (CPFVtx.mk _) (proj_comm cs hp hg _)

/-- The data of `link_of_negative_simple` exist: the components, their weights and the projection.
Proof. The library theorem `data_thm` gives the weights `ω` and the components with their weights. The coordinate of `ω_i` at `α_i` is not zero, because a vector of `V_J` that is orthogonal to `V_J` is `0` and `ω_i ≠ 0`. So
`p(v) = v - c ω_i`, with the number `c` for which the coordinate of `p(v)` at `α_i` is `0`, is in `V_J`, and `v - p(v)` is orthogonal to `V_J`.
Fidelity. The paper takes these data as given. This theorem is not a printed statement. -/
theorem link_data_exist (hM : IsIrreducible M) (i : B) :
    (∃ ω, IsFundamentalWeights M ω) ∧ (∃ p, IsProjJ M i p) ∧ ∃ (r : ℕ) (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B), IsComps χ i Q e ∧ ∃ ω' : ∀ j, (Q j).B → (Q j).B →₀ ℝ, ∀ j, IsFundamentalWeights (Q j).M (ω' j) := by
  obtain ⟨-, ⟨ω, hω⟩, -, h⟩ := data_thm B W M cs hM χ
  obtain ⟨r, Q, e, hc, ω', k', hd⟩ := h i
  refine ⟨⟨ω, hω⟩, ?_, r, Q, e, hc, ω', fun j => (hd j).1⟩
  have h0 : ω i i ≠ 0 := fun h => by
    have : ω i = 0 := zero_of_perp cs h fun k hk => by rw [hω, ite_eq_right hk]
    have h1 := hω i i
    rw [this] at h1; simp at h1
  refine ⟨LinearMap.id - ((ω i i)⁻¹ • Finsupp.lapply i).smulRight (ω i), fun v => ⟨mem_VJ.2 ?_, fun k hk => ?_⟩⟩
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, Finsupp.lapply_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [mul_right_comm, inv_mul_cancel₀ h0, one_mul, sub_self]
  · have h1 : bf (simpleRoot k) (ω i) = 0 := by rw [hω, ite_eq_right hk]
    simp [h1]

end Main
end FANGAP
