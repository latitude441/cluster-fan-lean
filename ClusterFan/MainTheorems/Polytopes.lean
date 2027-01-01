/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.MainTheorems.AllCones
public import Library.Steps.Fussclass
public import Library.Steps.Fusslevone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem A of the geometry paper

=== HAND PROOF
The proof uses `FUSSCLASS.unitProof_FUSSCLASS` (`ClusterFan.Classification`) and the file `AllCones.lean`. `fanm_eq`: `Fan_m` of the statement is the set of the cones of the labelled fan of the library, because the labelled fan is unique
(`FANONE.exactlyone`) and the fan written with places is one. In the listed cases the library gives a polytope with 0 in its interior and a polytope of linear functions such that the maximal cones are the cones over faces and the normal cones; `face_full`
and `normal_full` give the equality for all cones. In the other cases the library says that each convex function that is linear on the cones is linear, and that no set `P` has the maximal cones as the cones over its
faces or as its normal cones. If the full fan were the fan of the faces of a polytope `P`, each maximal cone would be the cone over the points of `P` with `L = 1` for some `L ≤ 1`. This set is not empty: otherwise the cone is `{0}`, then the fan has only
this cone, and it does not cover the space, which is not 0. As `P` is convex, the cone over the set is the set of the multiples of its points. So `P` would have the property that the library excludes. For the normal fan the step is direct.

=== FIDELITY
`sol_GeoA` proves the whole of `Challenge.Theorem_GeoA`, for each `m ≥ 1`, for both colourings and for all cones. `Challenge.OfType` repeats the text of the library definition, and `ofType_iff` shows that the two agree.
-/

namespace ClusterFan.MainTheorems

open F1 F16 F74 F18 FUSS FUSSRAY FUSSRED ClusterFan.Challenge

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

/-- the copy of the library definition in the statement file has the same meaning -/
theorem ofType_iff {B : Type} (M : CoxeterMatrix B) {n : ℕ} (N : CoxeterMatrix (Fin n)) : Challenge.OfType M N ↔ FUSSCLASS.OfType M N := Iff.rfl

theorem small_iff {B : Type} [Fintype B] (M : CoxeterMatrix B) (m : ℕ) : Small M m ↔ FUSSCLASS.Listed M m := Iff.rfl

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M)
include hM

/-- `Fan_m` is the set of the cones of the labelled fan of the release, for all `m ≥ 1` -/
theorem fanm_eq {m : ℕ} (hm : 1 ≤ m) {st : B → B} (hst : FUSSLEM.IsStar χ st) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (h : FANONE.IsFan cs χ m Φ) :
    VIII11M.Fanm χ st m = {K | ∃ c ∈ Φ, K = F74.coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c} := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm
  have hF := FUSSLEVONE.fan_all hM χ hm hV
  have hX : FANONE.IsFan cs χ m (FUSSFAN.Xi cs χ m vt) := ⟨hF, FUSSFAN.halves cs χ hM hV hm⟩
  have e : Φ = FUSSFAN.Xi cs χ m vt := (FANONE.exactlyone B W M cs hM χ m hm).1.unique h hX
  rw [FUSSLEVONE.Fanm_pts hM χ hst hm hV hF, e]; rfl
end

theorem sol_GeoA : Challenge.Theorem_GeoA := by
  intro B W _ _ _ _ M cs χ hM
  refine ⟨_, FUSSLEM.star_pp cs hM χ, fun m hm => ?_⟩
  obtain ⟨⟨Φ, hΦ, -⟩, hall⟩ := (FUSSCLASS.unitProof_FUSSCLASS B W M cs hM).2 χ m hm
  obtain ⟨-, -, hyes, hno⟩ := hall Φ hΦ
  rw [fanm_eq cs χ hM hm (FUSSLEM.star_pp cs hM χ) hΦ]
  have hF : F74.IsCompleteFan ⊤ (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) Φ := hΦ.1
  constructor
  · intro hs
    obtain ⟨-, ⟨P, hP, hface⟩, S, hS, hnorm⟩ := hyes ((small_iff M m).1 hs)
    exact ⟨⟨P, hP.1, hP.2, face_full hF hP.1 hface⟩, ⟨_, ⟨S, hS, rfl⟩, normal_full hF ⟨S, hS, rfl⟩ hnorm⟩⟩
  · intro hs
    have hs' : ¬ FUSSCLASS.Listed M m := fun h => hs ((small_iff M m).2 h)
    obtain ⟨h1, -, h2, h3⟩ := hno hs'
    refine ⟨fun f hf hl => h1 f (fun c hc => hl _ ⟨c, hc, rfl⟩) hf, ?_, ?_⟩
    · rintro ⟨P, hP, -, e⟩
      refine h2 ⟨P, fun c hc => ?_⟩
      have hcΦ := (Finset.mem_filter.1 hc).1
      obtain ⟨L, hL, e'⟩ : F74.coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c ∈ faceFan P := by rw [← e]; exact ⟨c, hcΦ, rfl⟩
      refine ⟨L, hL, ?_⟩
      have hcv : Convex ℝ P := by obtain ⟨S, -, rfl⟩ := hP; exact convex_convexHull ℝ S
      have hne : ∃ p, p ∈ P ∧ L p = 1 := by
        by_contra hcon
        have h0 : {p | p ∈ P ∧ L p = 1} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p hp => hcon ⟨p, hp⟩
        rw [h0] at e'
        have h0' : F74.coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c = {0} := by rw [e']; unfold hull; simp
        have hc0 : c = ∅ := by
          by_contra hne
          obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
          have h4 : ray χ m a.cp a.vx ∈ F74.coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c := VIII11J.ray_mem' (r := fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) ha
          rw [h0'] at h4
          exact (hF.2.2.1 c hcΦ).ne_zero (⟨a, ha⟩ : c) h4
        have hB : 2 < Fintype.card B := by
          by_contra h; exact hs (Or.inl (not_lt.1 h))
        obtain ⟨i⟩ : Nonempty B := Fintype.card_pos_iff.1 (by omega)
        obtain ⟨d, hd, hz⟩ := hF.2.2.2.2 (simpleRoot i, 0) Submodule.mem_top
        have hd0 : c = d := (Finset.mem_filter.1 hc).2 d hd (by rw [hc0]; exact Finset.empty_subset d)
        rw [← hd0, h0'] at hz
        have h5 : simpleRoot i = 0 := congrArg Prod.fst hz
        have h6 := DFunLike.congr_fun h5 i
        simp [simpleRoot] at h6
      show F74.coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c = _
      rw [e']
      refine Set.Subset.antisymm (fun z hz => ?_) ?_
      · refine Submodule.span_induction (p := fun z _ => ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ P, L p = 1 ∧ z = t • p) ?_ ?_ ?_ ?_ hz
        · rintro p ⟨hp, e⟩; exact ⟨1, zero_le_one, p, hp, e, (one_smul _ _).symm⟩
        · obtain ⟨p, hp, e⟩ := hne; exact ⟨0, le_rfl, p, hp, e, (zero_smul _ _).symm⟩
        · rintro _ _ _ _ ⟨t, ht, p, hp, e1, rfl⟩ ⟨u, hu, q, hq, e2, rfl⟩
          rcases (add_nonneg ht hu).eq_or_lt with h0 | h0
          · obtain rfl : t = 0 := by linarith
            obtain rfl : u = 0 := by linarith
            exact ⟨0, le_rfl, p, hp, e1, by simp⟩
          · refine ⟨t + u, h0.le, (t / (t + u)) • p + (u / (t + u)) • q, hcv hp hq (by positivity) (by positivity) (by field_simp), ?_, ?_⟩
            · rw [map_add, map_smul, map_smul, e1, e2, smul_eq_mul, smul_eq_mul]; field_simp
            · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne']
        · rintro a _ _ ⟨t, ht, p, hp, e1, rfl⟩
          exact ⟨a * t, mul_nonneg a.2 ht, p, hp, e1, by rw [mul_smul]; rfl⟩
      · rintro _ ⟨t, ht, p, hp, e1, rfl⟩
        exact mem_hull_smul (F := {p | p ∈ P ∧ L p = 1}) ⟨hp, e1⟩ ht
    · rintro ⟨P, hP, e⟩
      refine h3 ⟨P, fun c hc => ?_⟩
      have h4 : F74.coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c ∈ normalFan P := by rw [← e]; exact ⟨c, (Finset.mem_filter.1 hc).1, rfl⟩
      exact h4

end ClusterFan.MainTheorems
