/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussa1poly
public import Library.Steps.Geoconv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of the two present papers. -/

namespace FANGAP

open F1 F16 F74 FUSS P1OF ROTCM FUSSRAY FUSSRED FUSSI2P

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-- **the fan is the fan of the faces of the hull of its ray vectors**, for each level: from `PolyAtRays` and (C3) (`cond_C3`) -/
theorem face_fan_of (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) [Nonempty B] (χ : Bicolouring cs) (m : ℕ)
    (Φ : Finset (Finset (Cop Bool (FussVtx B)))) (hΦ : FANONE.IsFan cs χ m Φ) (h : PolyAtRays cs χ m Φ) :
    SYMPOLYEQ.IsPolytope (convexHull ℝ (rayset cs χ m)) ∧ SYMPOLYEQ.ZeroInside (convexHull ℝ (rayset cs χ m)) ∧
      SYMPOLYEQ.faceFan (convexHull ℝ (rayset cs χ m)) = {K | ∃ c ∈ Φ, K = coneOf (FUSSNP.rays χ m) c} := by
  classical
  obtain ⟨⟨f, hl, -, hs, h1, hP⟩, -⟩ := h
  have S : Heights (FUSSNP.rays χ m) Φ (fun _ => 1) f := by
    refine ⟨hΦ.1, fun _ _ => one_pos, hl, fun v hv => h1 _ ⟨v, ?_, rfl⟩⟩
    have e : ({v} : Finset (Cop Bool (FussVtx B))) = ({v.vx} : Finset (FussVtx B)).image (Cop.mk v.cp) := by rw [Finset.image_singleton]
    rw [e] at hv
    exact SYMPOLY.mem_vtx.2 ((hΦ.2 _ _).1 hv)
  have := (cond_C3 S hs).2
  rw [hP]
  exact ⟨this.1, this.2.1, this.2.2.2⟩

/--
**Proposition 5.1 with the printed vectors `ζ^k ω_1`.**

Source: geometry paper, Section 5.2, Proposition 5.1 (`prop:rankone`): for `W` of type `A_1` and `m ≥ 1` the `4m+4` vectors `ζ^k ω_1`, `0 ≤ k < 4m+4`, are different, and the fan of the level `m`
is the fan of the faces of the regular polygon with these vertices.

What it says. `W` has one node `i`; `ω i` is the printed fundamental weight: `⟨α_i, ω_i⟩ = 1` in the form of the paper with `⟨α_i, α_i⟩ = 2`, which is `2 · geometricForm`. `ζ = exp(iπ/L)`, `L = mh + 2`, and `h = χ.order` is
proved to be `2`; `rotL B (πj/L)` is the multiplication by `ζ^j`. Then: (1) the vectors `ζ^j ω_i`, `0 ≤ j < 4m+4`, are different; (2) they are exactly the ray vectors of the fan; (3) there is exactly one fan of the level `m`
(`FANONE.IsFan`); (4) the convex hull `P` of these vectors is a polytope with `0` inside, its extreme points are exactly these vectors, they have one length (`PolyAtRays`), and the set of the cones over the proper faces of `P` is the
set of the cones of the fan. `P` is regular: its vertices are the `2L = 4m+4` images of one vector under the powers of the rotation by the angle `2π/(4m+4) = π/L`.

Proof. For one node `h = 2` and `L = 2m+2`. The library theorem `FANONE.rankone` numbers the rays: the ray vectors of the two copies are the vectors `ζ^j ω_i` with `j` even, respectively odd, up to the shift by the colour of the node.
Together they are all `j` in `[0, 4m+4)`. The points are on a circle, so the function with the value `1` at each of them that is linear on the sectors is strictly convex (`FUSSA1P`), and (C3) gives the fan of the faces.

What it does not say. The word "regular" is not a separate predicate. The type `A_1` is given as `M` irreducible with one node.
-/
theorem rank_one_weight (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hB : Fintype.card B = 1) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ω : B → B →₀ ℝ) (hω : ∀ i j, 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (i : B) :
    χ.order = 2 ∧
    Set.InjOn (fun j : ℕ => rotL B (Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2)) (ω i, 0)) {j | j < 4 * m + 4} ∧
    rayset cs χ m = (fun j : ℕ => rotL B (Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2)) (ω i, 0)) '' {j | j < 4 * m + 4} ∧
    (∃! Φ, FANONE.IsFan cs χ m Φ) ∧
    ∀ Φ, FANONE.IsFan cs χ m Φ → PolyAtRays cs χ m Φ ∧
      SYMPOLYEQ.IsPolytope (convexHull ℝ (rayset cs χ m)) ∧ SYMPOLYEQ.ZeroInside (convexHull ℝ (rayset cs χ m)) ∧
      SYMPOLYEQ.faceFan (convexHull ℝ (rayset cs χ m)) = {K | ∃ c ∈ Φ, K = coneOf (FUSSNP.rays χ m) c} := by
  have : Nonempty B := ⟨i⟩
  have hωi : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω i) = 1 := by rw [hω]; simp
  obtain ⟨h2, -, -, ⟨hinj, hper⟩, hbij, -⟩ := FANONE.rankone B W M cs hM hB χ m hm i (ω i) hωi
    (fun j => rotL B (Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2)) (ω i, 0)) (fun _ => rfl) _ rfl
  set z : ℤ → (B →₀ ℝ) × (B →₀ ℝ) := fun j => rotL B (Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2)) (ω i, 0) with hz
  have hy : (fun j : ℕ => rotL B (Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2)) (ω i, 0)) = fun j : ℕ => z (j : ℤ) := by
    funext j
    simp only [hz, h2, Int.cast_natCast]
    rw [Nat.cast_ofNat, mul_comm (m : ℝ) 2]
  have hset : rayset cs χ m = z '' {j | 0 ≤ j ∧ j < 4 * m + 4} := by
    ext y; constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨j, h0, h1, -, h2⟩ := (hbij a.cp).mapsTo ha
      exact ⟨j, ⟨h0, h1⟩, h2.symm⟩
    · rintro ⟨j, ⟨h0, h1⟩, rfl⟩
      set e : ℤ := if χ.colour i then (m : ℤ) else 0
      have hb : ∃ b : Bool, j % 2 = (e + if b then 1 else 0) % 2 := by
        rcases Int.emod_two_eq_zero_or_one (j - e) with h | h
        · exact ⟨false, by simp; omega⟩
        · exact ⟨true, by simp; omega⟩
      obtain ⟨b, hb⟩ := hb
      obtain ⟨v, hv, h2⟩ := (hbij b).surjOn ⟨j, h0, h1, hb, rfl⟩
      exact ⟨⟨b, v⟩, hv, h2.symm⟩
  have u := FUSSA1P.unitProof_FUSSA1POLY B W M cs hM hB χ m hm
  refine ⟨h2, ?_, ?_, u.1, fun Φ hΦ => ⟨u.2.1 Φ hΦ, face_fan_of B W M cs χ m Φ hΦ (u.2.1 Φ hΦ)⟩⟩
  · rw [hy]
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq] at ha hb
    have := hinj (show (a : ℤ) ∈ {j : ℤ | 0 ≤ j ∧ j < 4 * m + 4} from ⟨by omega, by omega⟩) (show (b : ℤ) ∈ {j : ℤ | 0 ≤ j ∧ j < 4 * m + 4} from ⟨by omega, by omega⟩) hab
    exact_mod_cast this
  · rw [hy, hset]
    ext y; constructor
    · rintro ⟨j, ⟨h0, h1⟩, rfl⟩
      exact ⟨j.toNat, by simp only [Set.mem_ofPred_eq]; omega, by simp only [Int.toNat_of_nonneg h0]⟩
    · rintro ⟨j, h1, rfl⟩
      simp only [Set.mem_ofPred_eq] at h1
      exact ⟨(j : ℤ), ⟨by omega, by omega⟩, rfl⟩

end FANGAP
