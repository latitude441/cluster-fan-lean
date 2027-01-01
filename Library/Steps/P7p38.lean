/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1blk
public import Library.Steps.P1blcz
public import Library.Steps.P7pflat
public import Library.Steps.P1rel
public import Library.Steps.P1t51bt
public import Library.Steps.P1pall
public import Library.Base004.RelChain
public import Library.Steps.Latfu
public import Library.Steps.P7p37
public import Library.Steps.P1signrs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7P38

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

open Classical in
/-- `Σ_Y` of the full complex: the faces of `cpfL` all of whose vertex vectors lie in `Y`. -/
noncomputable def cpfFlatF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (FussVtx B)) :=
  (cpfL cs χ m).filter fun S => ∀ v ∈ S, v.pt ∈ Y

open Classical in
/-- `Σ_Y` of the positive complex: the faces of `cpfPos` all of whose vertex vectors lie in `Y`. -/
noncomputable def cpfFlatP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (FussVtx B)) :=
  (P1T51B.cpfPos cs χ m).filter fun S => ∀ v ∈ S, v.pt ∈ Y

/-- The orientation sign `(-1)^(number of inversions of g on s)` of a vertex map `g` on the face `s`. -/
noncomputable def invSign (g : FussVtx B → FussVtx B) (s : Finset (FussVtx B)) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card

open Classical in
/-- The action of `n ∈ W` on the oriented chains of the face set `K` (degree `k`): coefficient at `t` is the sign times the coefficient at `n⁻¹ t`. -/
noncomputable def actC (cs : CoxeterSystem M W) (n : W) (K : Finset (Finset (FussVtx B))) (k : ℤ) (c : Chains K k) : Chains K k :=
  fun t =>
    if h : t.1.image (P1BLK.actVtx cs n⁻¹) ∈ faces K k then
      invSign (P1BLK.actVtx cs n) (t.1.image (P1BLK.actVtx cs n⁻¹)) * c ⟨t.1.image (P1BLK.actVtx cs n⁻¹), h⟩
    else 0

open Classical in
/-- The action of `n ∈ W` on a block (a set of faces): `n` applied to every vertex of every face. -/
noncomputable def blockAct (cs : CoxeterSystem M W) (n : W) (Bk : Finset (Finset (FussVtx B))) : Finset (Finset (FussVtx B)) :=
  Bk.image fun S => S.image (P1BLK.actVtx cs n)

/-- `det_Y(n)`: the determinant of the geometric representation of `n`, restricted to the stable subspace `Y`. -/
noncomputable def detY (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (n : W)
    (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) : ℝ :=
  LinearMap.det (A := ℝ) (M := Y) ((CoxeterSystem.geometricRepresentation cs n).restrict hn)

open Classical in
/-- Proposition 3.8 for one complex: the face set `K` of `Σ_Y`, the set `Bl` of blocks with base flat in `Y`, the flat `Y` with `e = finrank Y`. -/
def FLATINT (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset (Finset (FussVtx B)))
    (Bl : Set (Finset (Finset (FussVtx B)))) : Prop :=
  -- (i) free and concentrated in degree dim Y - 1
  ((∀ k : ℤ, k ≠ (Module.finrank ℝ Y : ℤ) - 1 → Subsingleton (homology K k)) ∧
    Module.Free ℤ (homology K ((Module.finrank ℝ Y : ℤ) - 1)) ∧ Module.Finite ℤ (homology K ((Module.finrank ℝ Y : ℤ) - 1))) ∧
  -- (ii) H ⊗ det_Y ≅ ℤ[B_Y] as ℤ N(Y)-lattices
  ∃ Θ : homology K ((Module.finrank ℝ Y : ℤ) - 1) ≃ₗ[ℤ] ↥(Finsupp.supported ℤ ℤ Bl),
    ∀ (n : W) (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) (s : ℤ),
      (s : ℝ) = detY cs Y n hn →
      ∀ (z z' : LinearMap.ker (bd K ((Module.finrank ℝ Y : ℤ) - 1) ((Module.finrank ℝ Y : ℤ) - 1 - 1)))
        (f f' : ↥(Finsupp.supported ℤ ℤ Bl)),
        (z' : Chains K ((Module.finrank ℝ Y : ℤ) - 1)) = actC cs n K ((Module.finrank ℝ Y : ℤ) - 1) (z : Chains K ((Module.finrank ℝ Y : ℤ) - 1)) →
        Θ (Submodule.Quotient.mk z) = f →
        (f' : Finset (Finset (FussVtx B)) →₀ ℤ) = Finsupp.mapDomain (blockAct cs n) (f : Finset (Finset (FussVtx B)) →₀ ℤ) →
        Θ (Submodule.Quotient.mk z') = s • f'

end Defs

/-- **Proposition 3.8 of the earlier paper on parabolic geometry and homology** (flats, integrally), both complexes, irreducible `W`, every `m ≥ 1`. -/
def UNIT_P7P38 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y →
      (∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
        FLATINT cs Y (cpfFlatF cs χ m Y) (P1BLC.blkF cs χ m ρ (fun X => X ≤ Y))) ∧
      (∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
        FLATINT cs Y (cpfFlatP cs χ m Y) (P1BLC.blkP cs χ m ρ' (fun X => X ≤ Y)))

end P7P38

-- imported together); this line, the end-of-statement line and the library comment line below are reworded.
namespace P7P38CF

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- A fixed basis of `Y`, indexed by `Fin (finrank Y)`. -/
noncomputable def basisY {B : Type} [Fintype B] (Y : Submodule ℝ (B →₀ ℝ)) : Module.Basis (Fin (Module.finrank ℝ Y)) ℝ Y :=
  letI := Module.Free.of_divisionRing ℝ Y
  Module.finBasis ℝ Y

open Classical in
/-- The determinant orientation of a face with `finrank Y` vertices, all in `Y`: the determinant, in the fixed basis of `Y`, of its vertex points listed in the vertex order; `0` for every other face. -/
noncomputable def detOr {B : Type} [Fintype B] (Y : Submodule ℝ (B →₀ ℝ)) (F : Finset (FussVtx B)) : ℝ :=
  if h : F.card = Module.finrank ℝ Y ∧ ∀ v ∈ F, v.pt ∈ Y then
    (basisY Y).det
      (fun i => (⟨(F.orderEmbOfFin h.1 i).pt, h.2 _ (F.orderEmbOfFin_mem h.1 i)⟩ : Y))
  else 0

/-- The sign (`1`, `-1` or `0`) of the determinant orientation. -/
noncomputable def oY {B : Type} [Fintype B] (Y : Submodule ℝ (B →₀ ℝ)) (F : Finset (FussVtx B)) : ℤ :=
  if 0 < detOr Y F then 1 else if detOr Y F < 0 then -1 else 0

/--
For a flat `Y ≠ 0` (`e = finrank Y`), a block `A` of the full complex with base flat in `Y`, and a codimension-one face `G` of `Σ_Y` (a face of `e - 1` vertices) lying in `A`: the boundary at `G` of the chain that is the determinant orientation `oY Y F` on the top faces `F` (of `e` vertices) of `Σ_Y` lying in `A`, and `0` on the other top faces, vanishes. -/
def UNIT_P7P38A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y → Y ≠ ⊥ →
      ∀ A : Finset (Finset (FussVtx B)), A ∈ P1BLC.blkF cs χ m ρ (fun X => X ≤ Y) →
        ∀ G : faces (P7P37.cpfFlatM cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1 - 1), G.1 ∈ A →
          bd (P7P37.cpfFlatM cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1) ((Module.finrank ℝ Y : ℤ) - 1 - 1)
            (fun F : faces (P7P37.cpfFlatM cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1) => if F.1 ∈ A then oY Y F.1 else 0) G = 0

end P7P38CF

namespace HXP7P38CFAux

open F1 F16 F16.Glue FUSS P1OF P1C53B
open scoped BigOperators

attribute [local instance] FUSS.FussVtx.linearOrder

private noncomputable def realSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [realSign, h, not_lt_of_ge h.le]
  · simp [realSign]
  · simp [realSign, h, not_lt_of_ge h.le]

private theorem realSign_pos_mul {c : ℝ} (hc : 0 < c) (x : ℝ) :
    realSign (c * x) = realSign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hm := mul_neg_of_pos_of_neg hc h
    simp [realSign, h, hm, not_lt_of_ge h.le, not_lt_of_ge hm.le]
  · simp [realSign]
  · simp [realSign, h, mul_pos hc h]

private theorem realSign_pow_mul (i : ℕ) (x : ℝ) :
    realSign ((-1 : ℝ) ^ i * x) = (-1 : ℤ) ^ i * realSign x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, neg_one_mul, realSign_neg, ih, pow_succ', neg_one_mul, neg_mul]

/-- Moving the inserted vertex to the first determinant slot gives the incidence sign. -/
private theorem determinant_insert {V E : Type*} [LinearOrder V]
    [AddCommGroup E] [Module ℝ E] {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℝ E)
    (p : V → E) {G : Finset V} (hG : G.card = n) {x : V} (hx : x ∉ G) :
    b.det (Fin.cons (p x) (p ∘ G.orderEmbOfFin hG)) =
      (-1 : ℝ) ^ ((insert x G).filter (· < x)).card *
        b.det (p ∘ (insert x G).orderEmbOfFin (by rw [Finset.card_insert_of_notMem hx, hG])) := by
  classical
  let F := insert x G
  have hF : F.card = n + 1 := by simp [F, hx, hG]
  let e := F.orderEmbOfFin hF
  obtain ⟨i, hi⟩ : ∃ i, e i = x := by
    have hm : x ∈ F := Finset.mem_insert_self _ _
    change x ∈ Set.range e
    rw [F.range_orderEmbOfFin hF]
    exact hm
  have tail : (fun j => e (i.succAbove j)) = G.orderEmbOfFin hG := by
    apply Finset.orderEmbOfFin_unique hG
    · intro j
      have hm : e (i.succAbove j) ∈ F := F.orderEmbOfFin_mem hF _
      apply (Finset.mem_insert.mp hm).resolve_left
      rw [← hi]
      exact fun h => i.succAbove_ne j (e.injective h)
    · exact e.strictMono.comp (Fin.strictMono_succAbove i)
  have low : F.filter (· < x) = (Finset.Iio i).map e.toEmbedding := by
    ext y
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hy, hyx⟩
      obtain ⟨j, rfl⟩ : ∃ j, e j = y := by
        change y ∈ Set.range e
        rw [F.range_orderEmbOfFin hF]
        exact hy
      exact ⟨j, Finset.mem_Iio.mpr (e.lt_iff_lt.mp (hi ▸ hyx)), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨F.orderEmbOfFin_mem hF j, hi ▸ e.strictMono (Finset.mem_Iio.mp hj)⟩
  have hcard : (F.filter (· < x)).card = i.val := by rw [low, Finset.card_map, Fin.card_Iio]
  have permutes : (p ∘ e) ∘ i.cycleRange.symm =
      Fin.cons (p x) (p ∘ G.orderEmbOfFin hG) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · have hz : i.cycleRange.symm 0 = i := i.cycleRange.symm_apply_eq.mpr i.cycleRange_self.symm
      simp [Function.comp_apply, hz, hi]
    · simp only [Function.comp_apply, Fin.cons_succ, Fin.cycleRange_symm_succ]
      exact congrArg p (congrFun tail k)
  change _ = (-1 : ℝ) ^ (F.filter (· < x)).card * b.det (p ∘ e)
  rw [← permutes, b.det.map_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange, hcard]
  simp [Units.smul_def, zsmul_eq_mul]

private theorem eq_insert_of_card {V : Type*} [DecidableEq V] {F G : Finset V}
    (hsub : G ⊆ F) (hcard : F.card = G.card + 1) : ∃ x ∉ G, F = insert x G := by
  have hc : (F \ G).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, hcard]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  have hm : x ∈ F \ G := by rw [hx]; exact Finset.mem_singleton_self x
  refine ⟨x, (Finset.mem_sdiff.mp hm).2, ?_⟩
  rw [← Finset.sdiff_union_of_subset hsub, hx, Finset.singleton_union]

private theorem insert_inj_of_notMem {V : Type*} [DecidableEq V] {G : Finset V} {x y : V}
    (hx : x ∉ G) (h : insert x G = insert y G) : x = y :=
  (Finset.mem_insert.mp (h ▸ Finset.mem_insert_self x G)).resolve_right hx

private theorem incidence_insert {V : Type*} [LinearOrder V] (G : Finset V) {x : V}
    (hx : x ∉ G) :
    (∑ v ∈ insert x G, if (insert x G).erase v = G then F1.sign (insert x G) v else 0) =
      F1.sign (insert x G) x := by
  classical
  rw [Finset.sum_eq_single x]
  · simp [Finset.erase_insert hx]
  · intro v _ hv
    apply ite_eq_right
    intro e
    exact hx (e ▸ Finset.mem_erase.mpr ⟨hv.symm, Finset.mem_insert_self x G⟩)
  · simp

section Boundary

variable {B : Type} [Fintype B]

private theorem incidence_opposite (Y : Submodule ℝ (B →₀ ℝ)) {n : ℕ}
    (hn : Module.finrank ℝ Y = n + 1) {G : Finset (FussVtx B)} (hG : G.card = n)
    (hGY : ∀ v ∈ G, v.pt ∈ Y) {x y : FussVtx B} (hx : x ∉ G) (hy : y ∉ G)
    (hxY : x.pt ∈ Y) (hyY : y.pt ∈ Y) {c : ℝ} (hc : 0 < c)
    (hxy : y.pt + c • x.pt ∈ P1BLC.spanPts G) :
    F1.sign (insert y G) y * P7P38CF.oY Y (insert y G) =
      -(F1.sign (insert x G) x * P7P38CF.oY Y (insert x G)) := by
  classical
  let p : FussVtx B → Y := fun v => if h : v.pt ∈ Y then ⟨v.pt, h⟩ else 0
  have hp (v : FussVtx B) (hv : v.pt ∈ Y) : (p v : B →₀ ℝ) = v.pt := by
    simp [p, hv]
  let e : Fin (Module.finrank ℝ Y) ≃ Fin (n + 1) := Fin.castOrderIso hn
  let b := (P7P38CF.basisY Y).reindex e
  let q := p ∘ G.orderEmbOfFin hG
  let d := b.det.toMultilinearMap.toLinearMap (Fin.cons (0 : Y) q) 0
  have hd (z : Y) : d z = b.det (Fin.cons z q) := by
    change b.det (Function.update (Fin.cons (0 : Y) q) 0 z) = _
    congr 1
    funext i
    refine Fin.cases (by simp) (fun j => by simp) i
  have coeff (v : FussVtx B) (hv : v ∉ G) (hvY : v.pt ∈ Y) :
      F1.sign (insert v G) v * P7P38CF.oY Y (insert v G) = realSign (d (p v)) := by
    let F := insert v G
    have cardF : F.card = n + 1 := by simp [F, hv, hG]
    have hFY : ∀ w ∈ F, w.pt ∈ Y := fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun he => he.symm ▸ hvY) (hGY w)
    have detF : P7P38CF.detOr Y F = b.det (p ∘ F.orderEmbOfFin cardF) := by
      rw [P7P38CF.detOr, dite_eq_left ⟨cardF.trans hn.symm, hFY⟩, Module.Basis.det_reindex]
      congr 1
      funext i
      apply Subtype.ext
      change (F.orderEmbOfFin (cardF.trans hn.symm) i).pt =
        (p (F.orderEmbOfFin cardF (e i)) : B →₀ ℝ)
      rw [hp _ (hFY _ (F.orderEmbOfFin_mem cardF _))]
      exact congrArg FussVtx.pt (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl)
    rw [hd, determinant_insert b p hG hv, realSign_pow_mul]
    change _ * realSign (P7P38CF.detOr Y F) = _ * _
    rw [detF]
    rfl
  let X := Submodule.span ℝ (p '' (G : Set (FussVtx B)))
  have hX : X ≤ LinearMap.ker d := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, G.orderEmbOfFin hG j = v := by
      change v ∈ Set.range (G.orderEmbOfFin hG)
      rw [G.range_orderEmbOfFin hG]
      exact hv
    change d (p v) = 0
    rw [hd]
    exact (Module.Basis.det b).map_eq_zero_of_eq (Fin.cons (p v) q)
      (i := 0) (j := j.succ) (by simp [q, hj]) (Fin.succ_ne_zero j).symm
  have imageX : X.map Y.subtype = P1BLC.spanPts G := by
    dsimp only [X]
    rw [Submodule.map_span, P1BLC.spanPts, Finset.coe_image, Set.image_image]
    congr 1
    exact Set.image_congr (fun v hv => hp v (hGY v hv))
  have hmem : p y + c • p x ∈ X := by
    have hm : Y.subtype (p y + c • p x) ∈ X.map Y.subtype := by
      rwa [imageX, map_add, map_smul, Submodule.subtype_apply, Submodule.subtype_apply,
        hp y hyY, hp x hxY]
    obtain ⟨z, hz, ez⟩ := Submodule.mem_map.mp hm
    exact (Subtype.ext ez : z = p y + c • p x) ▸ hz
  have hneg : d (p y) = -(c * d (p x)) := by
    have hz : d (p y + c • p x) = 0 := hX hmem
    rw [map_add, map_smul, smul_eq_mul] at hz
    linarith
  rw [coeff y hy hyY, coeff x hx hxY, hneg, realSign_neg, realSign_pos_mul hc]

private theorem boundary_from_matching (Y : Submodule ℝ (B →₀ ℝ))
    (K A : Finset (Finset (FussVtx B)))
    (hpts : ∀ F ∈ K, ∀ v ∈ F, v.pt ∈ Y)
    (hflat : ∀ F ∈ A, (∀ v ∈ F, v.pt ∈ Y) → F ∈ K)
    (G : faces K ((Module.finrank ℝ Y : ℤ) - 1 - 1))
    (R : FussVtx B → FussVtx B → Prop)
    (hS : ∀ x y, R x y → R y x)
    (hU : ∀ x y y', R x y → R x y' → y = y')
    (hE : ∀ x ∉ G.val, insert x G.val ∈ A → ∃ y, R x y)
    (hC : ∀ x y, R x y → y ∉ G.val ∧ insert y G.val ∈ A ∧
      ∃ c : ℝ, 0 < c ∧ y.pt + c • x.pt ∈ P1BLC.spanPts G.val) :
    bd K ((Module.finrank ℝ Y : ℤ) - 1) ((Module.finrank ℝ Y : ℤ) - 1 - 1)
      (fun F => if F.val ∈ A then P7P38CF.oY Y F.val else 0) G = 0 := by
  classical
  let k : ℤ := (Module.finrank ℝ Y : ℤ) - 1
  let Top := ↥(faces K k)
  have hGdeg := (Finset.mem_filter.mp G.property).2
  have hn : Module.finrank ℝ Y = G.val.card + 1 := by omega
  have hGY := hpts G.val (Finset.mem_filter.mp G.property).1
  have hTop (F : Top) : F.val ∈ K := (Finset.mem_filter.mp F.property).1
  have hcard (F : Top) : F.val.card = G.val.card + 1 := by
    have h := (Finset.mem_filter.mp F.property).2
    dsimp only [k] at h
    omega
  let eligible (F : Top) : Prop := F.val ∈ A ∧ G.val ⊆ F.val
  let S := (Finset.univ : Finset Top).filter eligible
  let term (F : Top) : ℤ :=
    bdMatrix K k (k-1) G F * (if F.val ∈ A then P7P38CF.oY Y F.val else 0)
  have eligible_of (F : Top) (hF : F ∈ S) : eligible F := (Finset.mem_filter.mp hF).2
  have extension (F : Top) (hF : F ∈ S) : ∃ x ∉ G.val, F.val = insert x G.val :=
    eq_insert_of_card (eligible_of F hF).2 (hcard F)
  let added (F : Top) (hF : F ∈ S) := (extension F hF).choose
  have added_spec (F : Top) (hF : F ∈ S) :
      added F hF ∉ G.val ∧ F.val = insert (added F hF) G.val := (extension F hF).choose_spec
  have added_Y (F : Top) (hF : F ∈ S) : (added F hF).pt ∈ Y := by
    apply hpts F.val (hTop F)
    rw [(added_spec F hF).2]
    exact Finset.mem_insert_self _ _
  have paired (F : Top) (hF : F ∈ S) : ∃ y, R (added F hF) y :=
    hE _ (added_spec F hF).1 ((added_spec F hF).2 ▸ (eligible_of F hF).1)
  let next (F : Top) (hF : F ∈ S) := (paired F hF).choose
  have related (F : Top) (hF : F ∈ S) : R (added F hF) (next F hF) := (paired F hF).choose_spec
  have next_spec (F : Top) (hF : F ∈ S) :=
    hC _ _ (related F hF)
  have next_Y (F : Top) (hF : F ∈ S) : (next F hF).pt ∈ Y := by
    obtain ⟨c, _, hc⟩ := (next_spec F hF).2.2
    have hs := (HXP7P37Aux.spanPts_le_iff G.val).2 hGY hc
    have hm := Y.smul_mem c (added_Y F hF)
    simpa only [add_sub_cancel_right] using Y.sub_mem hs hm
  let swap (F : Top) (hF : F ∈ S) : Top :=
    ⟨insert (next F hF) G.val, by
      apply Finset.mem_filter.mpr
      refine ⟨hflat _ (next_spec F hF).2.1 ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact next_Y F hF
        · exact hGY v hv
      · rw [Finset.card_insert_of_notMem (next_spec F hF).1]
        dsimp only [k]
        omega⟩
  have swap_mem (F : Top) (hF : F ∈ S) : swap F hF ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (next_spec F hF).2.1, Finset.subset_insert _ _⟩
  have swap_added (F : Top) (hF : F ∈ S) :
      added (swap F hF) (swap_mem F hF) = next F hF :=
    insert_inj_of_notMem (added_spec _ (swap_mem F hF)).1 (added_spec _ (swap_mem F hF)).2.symm
  have swap_next (F : Top) (hF : F ∈ S) :
      next (swap F hF) (swap_mem F hF) = added F hF := by
    have h := related (swap F hF) (swap_mem F hF)
    rw [swap_added F hF] at h
    exact hU _ _ _ h (hS _ _ (related F hF))
  have swap_swap (F : Top) (hF : F ∈ S) : swap (swap F hF) (swap_mem F hF) = F := by
    apply Subtype.ext
    change insert (next (swap F hF) (swap_mem F hF)) G.val = F.val
    rw [swap_next F hF, ← (added_spec F hF).2]
  have term_added (F : Top) (hF : F ∈ S) :
      term F = F1.sign F.val (added F hF) * P7P38CF.oY Y F.val := by
    change (∑ v ∈ F.val, if F.val.erase v = G.val then F1.sign F.val v else 0) *
        (if F.val ∈ A then P7P38CF.oY Y F.val else 0) = _
    rw [ite_eq_left (eligible_of F hF).1, (added_spec F hF).2, incidence_insert _ (added_spec F hF).1]
  have term_opposite (F : Top) (hF : F ∈ S) : term (swap F hF) = -term F := by
    obtain ⟨c, hc, hxy⟩ := (next_spec F hF).2.2
    rw [term_added _ (swap_mem F hF), term_added F hF, swap_added F hF, (added_spec F hF).2]
    exact incidence_opposite Y hn rfl hGY (added_spec F hF).1 (next_spec F hF).1
      (added_Y F hF) (next_Y F hF) hc hxy
  rw [F4.RelChain.bd_apply_sum]
  change (∑ F : Top, term F) = 0
  calc
    (∑ F : Top, term F) = ∑ F ∈ S, term F := by
      symm
      rw [show S = Finset.univ.filter eligible from rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro F _
      by_cases h : eligible F
      · exact ite_eq_left h
      · rw [ite_eq_right h]
        by_cases hFA : F.val ∈ A
        · have hsub : ¬ G.val ⊆ F.val := fun hh => h ⟨hFA, hh⟩
          have hz : bdMatrix K k (k-1) G F = 0 := by
            unfold bdMatrix
            apply Finset.sum_eq_zero
            intro v _
            have hne : F.val.erase v ≠ G.val := fun he => hsub (he ▸ Finset.erase_subset v F.val)
            exact ite_eq_right hne
          simp [term, hz]
        · simp [term, hFA]
    _ = 0 := by
      refine Finset.sum_involution swap (fun F hF => ?_) (fun F hF hne he => ?_) swap_mem swap_swap
      · rw [term_opposite F hF, add_neg_cancel]
      · have ho := term_opposite F hF
        rw [he] at ho
        exact hne (by omega)

end Boundary

section CoxeterGeometry

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "V" => (B →₀ ℝ)
local notation "Λ" => ((B →₀ ℝ) × ℕ)
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "β" => CoxeterMatrix.geometricForm M

omit [DecidableEq B] in
private theorem fixes_labels {g : Finset Λ} {v : W} :
    v ∈ WF cs χ g ↔ ∀ a ∈ g, σ v (lamL χ a) = lamL χ a := by
  classical
  simp only [WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]

omit [DecidableEq B] in
private theorem fixes_labels_mul {g : Finset Λ} {v w : W}
    (hv : v ∈ WF cs χ g) (hw : w ∈ WF cs χ g) : v * w ∈ WF cs χ g := by
  apply fixes_labels.mpr
  intro a ha
  rw [geometricRepresentation_mul_apply, fixes_labels.mp hw a ha, fixes_labels.mp hv a ha]

/-- The pointwise stabilizer contains an involution reversing the sign of its roots. -/
private theorem pointwise_root_reversal (hir : IsIrreducible M) (g : Finset Λ) :
    ∃ k ∈ WF cs χ g, k * k = 1 ∧
      ∀ r ∈ PhiP cs χ g, -σ k r ∈ PhiP cs χ g := by
  classical
  let Q := F18.CoxFactor.mk B M W cs χ hir
  let w₀ := F9.longest cs Set.univ
  have oneFix : (1 : W) ∈ WF cs χ g :=
    fixes_labels.mpr (fun a _ => geometricRepresentation_one_apply cs (lamL χ a))
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image (WF cs χ g) (fun k => cs.length (w₀ * k))
    ⟨1, oneFix⟩
  have reverse (r : V) (hr : r ∈ PhiP cs χ g) : -σ k r ∈ PhiP cs χ g := by
    refine ⟨?_, fun a ha => ?_⟩
    · apply (F73.RootApi.pos_or_neg_mem_positiveRoots cs
        (geometricRepresentation_mem_roots cs k hr.1.1)).resolve_left
      intro hp
      have hneg : σ (w₀ * k) r ∈ F9.negativeRoots cs := by
        rw [geometricRepresentation_mul_apply, ← (F9.Glue.longest_roots_univ cs).1]
        exact ⟨σ k r, hp, rfl⟩
      have hn : ¬ σ (w₀ * k) r ∈ positiveRoots cs := by
        intro hp'
        exact root_ne_zero cs hneg.1 (Finsupp.ext fun i => le_antisymm (hneg.2 i) (hp'.2 i))
      have ht : rootRefl cs r ∈ WF cs χ g :=
        fixes_labels.mpr fun a ha => (F73.RootApi.rootRefl_fix_iff cs hr.1.1 _).2 (hr.2 a ha)
      exact (not_lt_of_ge (hkmin _ (fixes_labels_mul hk ht)))
        (by simpa only [mul_assoc] using HXFUSS.shorter Q (w₀ * k) hr.1 hn)
    · rw [map_neg, LinearMap.neg_apply]
      calc
        -β (σ k r) (lamL χ a) = -β (σ k r) (σ k (lamL χ a)) := by
          rw [fixes_labels.mp hk a ha]
        _ = 0 := by rw [geometricForm_geometricRepresentation, hr.2 a ha, neg_zero]
  have hkk := fixes_labels_mul hk hk
  refine ⟨k, hk, ?_, reverse⟩
  rcases HXFUSS.coset_min Q (lamL χ '' (g : Set Λ)) (k * k)
    (by
      intro r hr hp
      have h : r ∈ PhiP cs χ g := ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩
      have hh := (reverse _ (reverse _ h)).1
      change σ (k * k) r ∈ positiveRoots cs
      simpa only [map_neg, neg_neg, geometricRepresentation_mul_apply] using hh) 1
    (by
      rintro _ ⟨a, ha, rfl⟩
      change σ 1 (lamL χ a) = σ (k * k) (lamL χ a)
      rw [geometricRepresentation_one_apply, fixes_labels.mp hkk a ha]) with e | e
  · exact e.symm
  · simp at e

private theorem cluster_span_of_wall_zero (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {C g : Finset Λ} (hC : IsCl χ m C) {x : V}
    (hx : ∀ a ∈ C \ g, β (wallR cs (lamL χ) C a) x = 0) :
    x ∈ Submodule.span ℝ (lamL χ '' (g : Set Λ)) := by
  classical
  let f : C → V := fun a => lamL χ a.val
  have hli : LinearIndependent ℝ f :=
    (P1L44S.unitProof_P1L44S B W M cs hir χ m hm).1 C hC.1
  have hcard : Fintype.card C = Module.finrank ℝ V := by
    simpa only [Fintype.card_coe, Module.finrank_finsupp_self] using hC.2
  let b := basisOfLinearIndependentOfCardEqFinrank' f hli hcard
  have hb (a : C) : b a = lamL χ a.val := by simp [b, f]
  let r := wallR cs (lamL χ) C
  have repr (a : C) : β (r a) x = b.repr x a * β (r a) (lamL χ a) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, hb]
    apply Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    intro j _ hja
    have hw := P1MIN2.l44_proved B W M cs hir χ m hm C hC a a.property
    rw [hw.2.1 j j.property (fun e => hja (Subtype.ext e)), mul_zero]
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro a _
  rw [hb]
  by_cases ha : a.val ∈ g
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.val, ha, rfl⟩)
  · have hz := hx a.val (Finset.mem_sdiff.mpr ⟨a.property, ha⟩)
    change β (r a) x = 0 at hz
    rw [repr a] at hz
    have hr := (P1MIN2.l44_proved B W M cs hir χ m hm C hC a a.property).2.2
    rw [(mul_eq_zero.mp hz).resolve_right hr, zero_smul]
    exact Submodule.zero_mem _

omit [Fintype B] [Finite W] in
private theorem simple_root_involution {g : Finset Λ} (T : V →ₗ[ℝ] V)
    (hTT : Function.Involutive T) (hT : ∀ r ∈ PhiP cs χ g, T r ∈ PhiP cs χ g)
    {r : V} (hr : r ∈ PiF cs χ g) : T r ∈ PiF cs χ g := by
  classical
  have undo (x : V) : T (T x) = x := hTT x
  refine ⟨hT r hr.1, ?_⟩
  rintro ⟨S, c, hS, hc, he⟩
  apply hr.2
  refine ⟨S.image T, c ∘ T, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨hp, hne⟩ := hS hx
    refine ⟨hT x hp, ?_⟩
    intro hz
    exact hne (Set.mem_singleton_iff.mpr (by rw [← hTT x, Set.mem_singleton_iff.mp hz]))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa only [Function.comp_apply, undo] using hc x hx
  · rw [Finset.sum_image (fun x _ y _ hxy => hTT.injective hxy)]
    simpa only [map_sum, map_smul, Function.comp_apply, undo] using congrArg T he

private theorem wall_injOn (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {C : Finset Λ} (hC : IsCl χ m C) :
    Set.InjOn (wallR cs (lamL χ) C) (C : Set Λ) := by
  intro a ha b hb h
  by_contra hne
  have wa := P1MIN2.l44_proved B W M cs hir χ m hm C hC a ha
  have wb := P1MIN2.l44_proved B W M cs hir χ m hm C hC b hb
  apply wa.2.2
  rw [h]
  exact wb.2.1 a ha hne

private theorem cluster_opposition (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ) {C g : Finset Λ}
    (hC : IsCl χ m C) (hg : g ⊆ C) (hD : Dset χ m ρ C ⊆ g) :
    let r := wallR cs (lamL χ) C
    ∃ k ∈ WF cs χ g, k * k = 1 ∧
      (∀ a ∈ C \ g, ∃ b ∈ C \ g, -σ k (r a) = r b) ∧
      ∀ a ∈ C \ g, ∀ b ∈ C \ g, -σ k (r a) = r b →
        ∃ c : ℝ, 0 < c ∧ σ k (lamL χ b) + c • lamL χ a ∈
          Submodule.span ℝ (lamL χ '' (g : Set Λ)) := by
  classical
  dsimp only
  let r := wallR cs (lamL χ) C
  have wall (a : Λ) (ha : a ∈ C) := P1MIN2.l44_proved B W M cs hir χ m hm C hC a ha
  have inj : Set.InjOn r (C : Set Λ) := wall_injOn hir hm hC
  have pos (a : Λ) (ha : a ∈ C \ g) : 0 < β (r a) (lamL χ a) := by
    obtain ⟨haC, hag⟩ := Finset.mem_sdiff.mp ha
    have hd : a ∉ Dset χ m ρ C := fun h => hag (hD h)
    simpa only [one_smul] using
      (P1SIGN.unitProof_P1SIGN B W M cs hir χ m hm ρ hρ).2 C hC a haC hd
  have pi : ((C \ g).image r : Set V) = PiF cs χ g :=
    (P1MIN5.lem45_proved B W M cs hir χ m hm ρ hρ C g hC hg
      (P1F3R.minimal_of_D χ m ρ hρ C g hC hD)).2
  obtain ⟨k, hk, hkk, flip⟩ := pointwise_root_reversal (χ := χ) hir g
  let T : V →ₗ[ℝ] V := -σ k
  have hTT : Function.Involutive T := by
    intro x
    change -σ k (-σ k x) = x
    rw [map_neg, neg_neg, ← geometricRepresentation_mul_apply, hkk, geometricRepresentation_one_apply]
  have permutes (a : Λ) (ha : a ∈ C \ g) : ∃ b ∈ C \ g, T (r a) = r b := by
    have hp : r a ∈ PiF cs χ g := by
      rw [← pi]
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have ht := simple_root_involution T hTT flip hp
    rw [← pi] at ht
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    exact ⟨b, hb, he.symm⟩
  refine ⟨k, hk, hkk, permutes, ?_⟩
  intro a ha b hb hab
  let c := β (r b) (lamL χ b) / β (r a) (lamL χ a)
  refine ⟨c, div_pos (pos b hb) (pos a ha), ?_⟩
  apply cluster_span_of_wall_zero hir hm hC
  intro d hd
  change β (r d) (σ k (lamL χ b) + c • lamL χ a) = 0
  have move : β (r d) (σ k (lamL χ b)) = β (σ k (r d)) (lamL χ b) := by
    rw [← geometricForm_geometricRepresentation cs k (σ k (r d)) (lamL χ b),
      ← geometricRepresentation_mul_apply, hkk, geometricRepresentation_one_apply]
  rw [map_add, map_smul, smul_eq_mul, move]
  by_cases hda : d = a
  · subst d
    have hn : σ k (r a) = -r b := (neg_eq_iff_eq_neg.mp hab)
    rw [hn, map_neg, LinearMap.neg_apply, show c * β (r a) (lamL χ a) =
      β (r b) (lamL χ b) from div_mul_cancel₀ _ (ne_of_gt (pos a ha)), neg_add_cancel]
  · obtain ⟨j, hj, hje⟩ := permutes d hd
    have hne : b ≠ j := by
      intro h
      apply hda
      apply inj (Finset.mem_sdiff.mp hd).1 (Finset.mem_sdiff.mp ha).1
      apply hTT.injective
      exact hje.trans (h ▸ hab.symm)
    have hn : σ k (r d) = -r j := neg_eq_iff_eq_neg.mp hje
    rw [hn, map_neg, LinearMap.neg_apply,
      (wall j (Finset.mem_sdiff.mp hj).1).2.1 b (Finset.mem_sdiff.mp hb).1 hne,
      (wall d (Finset.mem_sdiff.mp hd).1).2.1 a (Finset.mem_sdiff.mp ha).1 (Ne.symm hda)]
    simp

private noncomputable def sheetVertex (z : W) (a : Λ) : FussVtx B :=
  ⟨a.1, a.2, σ z (lamL χ a)⟩

omit [Fintype B] [Finite W] in
private theorem pf_insert_label (f : Finset Λ) (a : Λ) (z : W) :
    pf χ (insert a f) z = insert (sheetVertex (χ := χ) z a) (pf χ f z) := by
  simp only [pf, sheetVertex, Finset.image_insert]

omit [DecidableEq B] in
private theorem block_membership {D C : Finset Λ} {u : W} {F : Finset (FussVtx B)} :
    F ∈ P1BLK.parkBlock cs χ D C u ↔
      ∃ f v, D ⊆ f ∧ f ⊆ C ∧ v ∈ WF cs χ D ∧ pf χ f (u * v) = F := by
  classical
  simp only [P1BLK.parkBlock, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_filter_any,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨f, v⟩, ⟨⟨hf, hD⟩, hv⟩, rfl⟩
    exact ⟨f, v, hD, hf, hv, rfl⟩
  · rintro ⟨f, v, hD, hf, hv, rfl⟩
    exact ⟨(f, v), ⟨⟨hf, hD⟩, hv⟩, rfl⟩

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem pf_eq_of_agree {g : Finset Λ} {z z' : W}
    (h : ∀ a ∈ g, σ z (lamL χ a) = σ z' (lamL χ a)) :
    pf χ g z = pf χ g z' := by
  apply Finset.Subset.antisymm
  · exact (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ g g z z').2 ⟨fun _ h => h, fun a ha => (h a ha).symm⟩
  · exact (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ g g z' z).2 ⟨fun _ h => h, h⟩

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem span_sheet (g : Finset Λ) (z : W) :
    (Submodule.span ℝ (lamL χ '' (g : Set Λ))).map (σ z) = P1BLC.spanPts (pf χ g z) := by
  classical
  rw [Submodule.map_span, P1BLC.spanPts]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have hv : sheetVertex (χ := χ) z a ∈ pf χ g z := by
      unfold pf
      exact P1FCP.mem_image_any.mpr ⟨a, ha, rfl⟩
    exact Finset.mem_coe.mpr (P1FCP.mem_image_any.mpr ⟨_, hv, rfl⟩)
  · intro hx
    obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.mp (Finset.mem_coe.mp hx)
    unfold pf at hv
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hv
    exact ⟨lamL χ a, ⟨a, ha, rfl⟩, rfl⟩

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem agree_on_label_span {g : Finset Λ} {p q : V →ₗ[ℝ] V}
    (h : ∀ a ∈ g, p (lamL χ a) = q (lamL χ a)) {x : V}
    (hx : x ∈ Submodule.span ℝ (lamL χ '' (g : Set Λ))) : p x = q x := by
  have hle : Submodule.span ℝ (lamL χ '' (g : Set Λ)) ≤ LinearMap.ker (p - q) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    change p (lamL χ a) - q (lamL χ a) = 0
    rw [h a ha, sub_self]
  exact sub_eq_zero.mp (hle hx : p x - q x = 0)

/-- Match the two rays by reversing the chamber in the quotient by the ridge span. -/
private theorem block_coface_matching (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ) {C : Finset Λ} (hC : IsCl χ m C)
    (u : W) {G : Finset (FussVtx B)}
    (hG : G ∈ P1BLK.parkBlock cs χ (Dset χ m ρ C) C u) :
    let A := P1BLK.parkBlock cs χ (Dset χ m ρ C) C u
    ∃ R : FussVtx B → FussVtx B → Prop,
      (∀ x y, R x y → R y x) ∧
      (∀ x y y', R x y → R x y' → y = y') ∧
      (∀ x ∉ G, insert x G ∈ A → ∃ y, R x y) ∧
      (∀ x y, R x y → y ∉ G ∧ insert y G ∈ A ∧
        ∃ c : ℝ, 0 < c ∧ y.pt + c • x.pt ∈ P1BLC.spanPts G) := by
  classical
  obtain ⟨g, v₀, hDg, hg, hv₀, hrep⟩ := block_membership.mp hG
  let D := Dset χ m ρ C
  let r := wallR cs (lamL χ) C
  let vertex := sheetVertex (χ := χ)
  obtain ⟨k, hk, hkk, opposite, shift⟩ := cluster_opposition hir hm hρ hC hg hDg
  have hkD : k ∈ WF cs χ D := fixes_labels.mpr fun a ha => fixes_labels.mp hk a (hDg ha)
  have right_sheet (v : W) :
      pf χ g (u * (v * k)) = pf χ g (u * v) := by
    apply pf_eq_of_agree
    intro a ha
    rw [← mul_assoc, geometricRepresentation_mul_apply, fixes_labels.mp hk a ha]
  let R (x y : FussVtx B) : Prop :=
    ∃ a ∈ C \ g, ∃ b ∈ C \ g, ∃ v ∈ WF cs χ D,
      pf χ g (u * v) = G ∧ -σ k (r a) = r b ∧
        x = vertex (u * v) a ∧ y = vertex ((u * v) * k) b
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨a, ha, b, hb, v, hv, hvg, hab, hx, hy⟩
    have hba := congrArg (fun x => -σ k x) hab
    simp only [map_neg, neg_neg, ← geometricRepresentation_mul_apply, hkk,
      geometricRepresentation_one_apply] at hba
    have he : u * (v * k) * k = u * v := by rw [mul_assoc u, mul_assoc v, hkk, mul_one]
    exact ⟨b, hb, a, ha, v * k, fixes_labels_mul hv hkD, (right_sheet v).trans hvg,
      hba.symm, by rw [← mul_assoc]; exact hy, by rw [he]; exact hx⟩
  · rintro x y y' ⟨a, ha, b, hb, v, hv, hvg, hab, hx, hy⟩
      ⟨a', ha', b', hb', v', hv', hvg', hab', hx', hy'⟩
    have hvertex := hx.symm.trans hx'
    have ea : a = a' := congrArg (fun w : FussVtx B => (w.root, w.colour)) hvertex
    subst a'
    have eb : b = b' := wall_injOn hir hm hC (Finset.mem_sdiff.mp hb).1
      (Finset.mem_sdiff.mp hb').1 (hab.symm.trans hab')
    subst b'
    have hpoint : σ (u * v) (lamL χ a) = σ (u * v') (lamL χ a) :=
      congrArg FussVtx.pt hvertex
    obtain ⟨c, _, hc⟩ := shift a ha b hb hab
    have hagree : ∀ a ∈ g, σ (u * v) (lamL χ a) = σ (u * v') (lamL χ a) :=
      fun a ha => ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ g g (u*v) (u*v')).1
        (hvg.trans hvg'.symm).subset).2 a ha |>.symm
    have h := agree_on_label_span hagree hc
    simp only [map_add, map_smul, hpoint, add_left_inj] at h
    rw [hy, hy']
    change FussVtx.mk _ _ (σ ((u * v) * k) (lamL χ b)) =
      FussVtx.mk _ _ (σ ((u * v') * k) (lamL χ b))
    rw [geometricRepresentation_mul_apply cs (u*v) k, geometricRepresentation_mul_apply cs (u*v') k, h]
  · intro x hx hF
    obtain ⟨f, v, hDf, hf, hv, hF⟩ := block_membership.mp hF
    have hsub : pf χ g (u*v₀) ⊆ pf χ f (u*v) := by
      rw [hrep, hF]
      exact Finset.subset_insert _ _
    obtain ⟨hgf, hagree⟩ := (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ g f (u*v₀) (u*v)).1 hsub
    have hcard : f.card = g.card + 1 := by
      rw [← P1FCP.pf_card χ f (u*v), hF, Finset.card_insert_of_notMem hx,
        ← hrep, P1FCP.pf_card]
    obtain ⟨a, ha, rfl⟩ := eq_insert_of_card hgf hcard
    have ha' : a ∈ C \ g := Finset.mem_sdiff.mpr ⟨hf (Finset.mem_insert_self _ _), ha⟩
    have hvg : pf χ g (u*v) = G := (pf_eq_of_agree hagree).trans hrep
    rw [pf_insert_label, hvg] at hF
    obtain ⟨b, hb, hab⟩ := opposite a ha'
    exact ⟨vertex ((u*v)*k) b, a, ha', b, hb, v, hv, hvg, hab,
      insert_inj_of_notMem hx hF.symm, rfl⟩
  · rintro x y ⟨a, ha, b, hb, v, hv, hvg, hab, hx, hy⟩
    have hvg' := (right_sheet v).trans hvg
    have hy' : y = vertex (u * (v * k)) b := by rw [← mul_assoc]; exact hy
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      rw [hy', ← hvg', pf] at hm
      obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hm
      have : t = b := congrArg (fun w : FussVtx B => (w.root, w.colour)) he
      exact (Finset.mem_sdiff.mp hb).2 (this ▸ ht)
    · apply block_membership.mpr
      refine ⟨insert b g, v * k, hDg.trans (Finset.subset_insert _ _),
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hb).1, hg⟩,
        fixes_labels_mul hv hkD, ?_⟩
      rw [pf_insert_label, hvg', hy']
    · obtain ⟨c, hc, he⟩ := shift a ha b hb hab
      refine ⟨c, hc, ?_⟩
      rw [← hvg, ← span_sheet]
      refine Submodule.mem_map.mpr ⟨_, he, ?_⟩
      rw [hx, hy]
      change σ (u*v) (σ k (lamL χ b) + c • lamL χ a) =
        σ ((u*v)*k) (lamL χ b) + c • σ (u*v) (lamL χ a)
      rw [map_add, map_smul, geometricRepresentation_mul_apply cs (u*v) k]

end CoxeterGeometry

end HXP7P38CFAux

theorem P7P38CF.unitProof_P7P38A : P7P38CF.UNIT_P7P38A := by
  classical
  intro B W _ _ M _ _ cs hir χ m hm ρ hρ Y _ _ A hA G hG
  obtain ⟨C, u, hC, rfl, _⟩ := hA
  obtain ⟨R, hs, hu, he, hc⟩ := HXP7P38CFAux.block_coface_matching hir hm hρ hC u hG
  refine HXP7P38CFAux.boundary_from_matching Y _ _ ?_ ?_ G R hs hu he hc
  · intro F hF
    exact (Finset.mem_filter.mp hF).2
  · intro F hF hp
    exact Finset.mem_filter.mpr
      ⟨(P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ).1 C u hC hF, hp⟩

-- imported together); this line, the end-of-statement line and the library comment line below are reworded.
namespace P7P38CP

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- A fixed basis of `Y`, indexed by `Fin (finrank Y)`. -/
noncomputable def basisY {B : Type} [Fintype B] (Y : Submodule ℝ (B →₀ ℝ)) : Module.Basis (Fin (Module.finrank ℝ Y)) ℝ Y :=
  letI := Module.Free.of_divisionRing ℝ Y
  Module.finBasis ℝ Y

open Classical in
/-- The determinant orientation of a face with `finrank Y` vertices, all in `Y`: the determinant, in the fixed basis of `Y`, of its vertex points listed in the vertex order; `0` for every other face. -/
noncomputable def detOr {B : Type} [Fintype B] (Y : Submodule ℝ (B →₀ ℝ)) (F : Finset (FussVtx B)) : ℝ :=
  if h : F.card = Module.finrank ℝ Y ∧ ∀ v ∈ F, v.pt ∈ Y then
    (basisY Y).det
      (fun i => (⟨(F.orderEmbOfFin h.1 i).pt, h.2 _ (F.orderEmbOfFin_mem h.1 i)⟩ : Y))
  else 0

/-- The sign (`1`, `-1` or `0`) of the determinant orientation. -/
noncomputable def oY {B : Type} [Fintype B] (Y : Submodule ℝ (B →₀ ℝ)) (F : Finset (FussVtx B)) : ℤ :=
  if 0 < detOr Y F then 1 else if detOr Y F < 0 then -1 else 0

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

open Classical in
/-- `Σ_Y` of the positive complex: the faces of `cpfPos` all of whose vertex vectors lie in `Y`. -/
noncomputable def cpfFlatP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (FussVtx B)) :=
  (P1T51B.cpfPos cs χ m).filter fun S => ∀ v ∈ S, v.pt ∈ Y

end Defs

/-- **The orientation cancellation of a block piece, positive complex** (the remaining input `cancelPositive`): as the full complex, for the positive complex `cpfPos`, its blocks `blkP` (label order `ρ` admissible for the exchanged colouring) and `Σ_Y = cpfFlatP`. -/
def UNIT_P7P38B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ →
    ∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y → Y ≠ ⊥ →
      ∀ A : Finset (Finset (FussVtx B)), A ∈ P1BLC.blkP cs χ m ρ (fun X => X ≤ Y) →
        ∀ G : faces (cpfFlatP cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1 - 1), G.1 ∈ A →
          bd (cpfFlatP cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1) ((Module.finrank ℝ Y : ℤ) - 1 - 1)
            (fun F : faces (cpfFlatP cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1) => if F.1 ∈ A then oY Y F.1 else 0) G = 0

end P7P38CP

namespace HXP7P38CPAux

open Classical F1 F16 FUSS P1OF P7P38CP
open F16.Glue

attribute [local instance] FUSS.FussVtx.linearOrder

private noncomputable def orientationSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private theorem orientationSign_neg (x : ℝ) : orientationSign (-x) = -orientationSign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [orientationSign, h, h.not_gt]
  · simp [orientationSign, h]
  · simp [orientationSign, h, h.not_gt]

private theorem orientationSign_mul_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    orientationSign (t * x) = orientationSign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h' := mul_neg_of_pos_of_neg ht h
    simp [orientationSign, h, h.not_gt, h', h'.not_gt]
  · simp [orientationSign, h]
  · simp [orientationSign, h, mul_pos ht h]

section Incidence

variable {B : Type} [Fintype B]
local notation "Face" => Finset (FussVtx B)
local notation "V" => B →₀ ℝ

private theorem insertion_sign {X : Type*} [LinearOrder X] {E : Type*} [AddCommGroup E]
    [Module ℝ E] {n : ℕ} (G : Finset X) (v : X) (hG : G.card = n)
    (hF : (insert v G).card = n + 1) (p : X → E)
    (d : E [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) :
    F1.sign (insert v G) v * orientationSign (d (p ∘ (insert v G).orderEmbOfFin hF)) =
      orientationSign (d (Matrix.vecCons (p v) (p ∘ G.orderEmbOfFin hG))) := by
  let F := insert v G
  let e := F.orderEmbOfFin hF
  let i := (F.orderIsoOfFin hF).symm ⟨v, Finset.mem_insert_self _ _⟩
  have hi : e i = v := congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply _)
  have hbelow : (Finset.Iio i).map e.toEmbedding = F.filter (· < v) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Iio, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨F.orderEmbOfFin_mem hF j, hi ▸ e.strictMono hj⟩
    · rintro ⟨hx, hlt⟩
      let j := (F.orderIsoOfFin hF).symm ⟨x, hx⟩
      have hj : e j = x := congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply _)
      refine ⟨j, e.lt_iff_lt.mp ?_, hj⟩
      rwa [hj, hi]
  have hs : F1.sign F v = (-1 : ℤ) ^ i.val := by
    rw [F1.sign, ← hbelow, Finset.card_map, Fin.card_Iio]
  have herase : (fun j : Fin n => e (i.succAbove j)) = G.orderEmbOfFin hG := by
    apply Finset.orderEmbOfFin_unique hG
    · intro j
      have hj := F.orderEmbOfFin_mem hF (i.succAbove j)
      rcases Finset.mem_insert.mp hj with he | he
      · exact ((Fin.succAbove_ne i j) (e.injective (he.trans hi.symm))).elim
      · exact he
    · exact e.strictMono.comp (Fin.succAboveOrderEmb i).strictMono
  have hvec : (p ∘ e) ∘ i.cycleRange.symm = Matrix.vecCons (p v) (p ∘ G.orderEmbOfFin hG) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Function.comp_def, hi]
    · simp [Function.comp_def, congrFun herase k]
  rw [← hvec, d.map_perm, show i.cycleRange.symm = i.cycleRange⁻¹ from rfl,
    Equiv.Perm.sign_inv, Fin.sign_cycleRange, hs]
  rcases neg_one_pow_eq_or ℤ i.val with hs' | hs'
  · have hu : (-1 : ℤˣ) ^ i.val = 1 := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using hs'
    simp [hs', hu, e, F]
  · have hu : (-1 : ℤˣ) ^ i.val = -1 := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using hs'
    simp [hs', hu, orientationSign_neg, e, F]

-- This proof needs the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false in
private theorem boundary_insert_opposite (Y : Submodule ℝ V) (G : Face) (v w : FussVtx B)
    (hv : v ∉ G) (hw : w ∉ G) (hn : G.card + 1 = Module.finrank ℝ Y)
    (hG : ∀ u ∈ G, u.pt ∈ Y) (hvY : v.pt ∈ Y) (hwY : w.pt ∈ Y)
    {t : ℝ} (ht : 0 < t) (hopp : w.pt + t • v.pt ∈ P1BLC.spanPts G) :
    F1.sign (insert v G) v * oY Y (insert v G) +
      F1.sign (insert w G) w * oY Y (insert w G) = 0 := by
  let p (u : FussVtx B) : Y := if h : u.pt ∈ Y then ⟨u.pt, h⟩ else 0
  let d₀ := Module.Basis.det (R := ℝ) (M := Y) (ι := Fin (Module.finrank ℝ Y)) (basisY Y)
  let d := d₀.domDomCongr (finCongr hn.symm)
  have hp (u : FussVtx B) (hu : u.pt ∈ Y) : p u = ⟨u.pt, hu⟩ := dite_eq_left hu
  have hdet (u : FussVtx B) (hu : u ∉ G) (huY : u.pt ∈ Y) :
      F1.sign (insert u G) u * oY Y (insert u G) =
        orientationSign (d (Matrix.vecCons (p u) (p ∘ G.orderEmbOfFin rfl))) := by
    let F := insert u G
    have hF : F.card = G.card + 1 := Finset.card_insert_of_notMem hu
    have hFY (x) (hx : x ∈ F) : x.pt ∈ Y := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact huY
      · exact hG x hx
    have he : detOr Y F = d (p ∘ F.orderEmbOfFin hF) := by
      unfold detOr
      rw [dite_eq_left ⟨hF.trans hn, hFY⟩]
      dsimp only [d, d₀]
      rw [AlternatingMap.domDomCongr_apply]
      congr 1
      funext i
      apply Subtype.ext
      simp only [Function.comp_apply, hp _ (hFY _ (F.orderEmbOfFin_mem hF _))]
      congr 1
    change F1.sign F u * oY Y F = _
    rw [show oY Y F = orientationSign (detOr Y F) from rfl, he]
    exact insertion_sign G u rfl hF p d
  rw [hdet v hv hvY, hdet w hw hwY]
  let a := p ∘ G.orderEmbOfFin (rfl : G.card = G.card)
  have hz : d (Matrix.vecCons (p w + t • p v) a) = 0 := by
    have he : P1BLC.spanPts G = (Submodule.span ℝ (Set.range a)).map Y.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      unfold P1BLC.spanPts
      congr 1
      ext x
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range, Function.comp_apply,
        Submodule.subtype_apply, a]
      constructor
      · rintro ⟨u, hu, rfl⟩
        let j := (G.orderIsoOfFin rfl).symm ⟨u, hu⟩
        have he : G.orderEmbOfFin rfl j = u :=
          congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply _)
        exact ⟨j, by simp [he, hp u (hG u hu)]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨_, G.orderEmbOfFin_mem rfl j, by rw [hp _ (hG _ (G.orderEmbOfFin_mem rfl j))]⟩
    rw [he] at hopp
    obtain ⟨s, hs, hs'⟩ := hopp
    have hx : s = p w + t • p v := by
      apply Subtype.ext
      simpa [hp _ hvY, hp _ hwY] using hs'
    rw [← hx]
    refine Submodule.span_induction (p := fun x _ => d (Matrix.vecCons x a) = 0) ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨j, rfl⟩
      exact d.map_eq_zero_of_eq _ (i := 0) (j := j.succ) (by simp) (Fin.succ_ne_zero j).symm
    · exact d.map_coord_zero (i := 0) (by simp)
    · intro x y _ _ hx hy
      rw [d.map_vecCons_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [d.map_vecCons_smul, hx, smul_zero]
  rw [d.map_vecCons_add, d.map_vecCons_smul, smul_eq_mul] at hz
  have hwdet : d (Matrix.vecCons (p w) a) = -(t * d (Matrix.vecCons (p v) a)) := by linarith
  change orientationSign (d (Matrix.vecCons (p v) a)) +
    orientationSign (d (Matrix.vecCons (p w) a)) = 0
  rw [hwdet, orientationSign_neg, orientationSign_mul_pos ht, add_neg_cancel]

omit [Fintype B] in
private theorem incidence_insert (K : Finset Face) (i j : ℤ) (G : faces K j) (F : faces K i)
    (v : FussVtx B) (hv : v ∉ G.1) (hF : F.1 = insert v G.1) :
    bdMatrix K i j G F = F1.sign F.1 v := by
  have hvF : v ∈ F.1 := hF ▸ Finset.mem_insert_self v G.1
  unfold bdMatrix
  rw [Finset.sum_eq_single_of_mem v hvF]
  · rw [ite_eq_left (by rw [hF, Finset.erase_insert hv])]
  · intro w hw hwv
    apply ite_eq_right
    intro h
    exact hv (h ▸ Finset.mem_erase.mpr ⟨Ne.symm hwv, hvF⟩)

omit [Fintype B] in
private theorem incidence_eq_zero (K : Finset Face) (i j : ℤ) (G : faces K j) (F : faces K i)
    (h : ¬ G.1 ⊆ F.1) : bdMatrix K i j G F = 0 := by
  unfold bdMatrix
  apply Finset.sum_eq_zero
  intro v _
  apply ite_eq_right
  intro he
  exact h (he ▸ Finset.erase_subset v F.1)

end Incidence

open private HXP1BLKAux.memWF HXP1BLKAux.wfOne HXP1BLKAux.wfMul HXP1BLKAux.pfShift
  HXP1BLKAux.fixedByReflection HXP1BLKAux.memBlock HXP1BLKAux.transportedWF
  HXP1BLKAux.dposCriterion from Library.Steps.P1blk
open private HXP1BLC2Aux.spanPF HXP1BLC2Aux.spanShift HXP1BLC2Aux.positiveSpan
  HXP1BLC2Aux.pfCoset from Library.Steps.P1blc
open private HXP1T51BAux.swapLam from Library.Steps.P1t51brs

section Coxeter

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "V" => B →₀ ℝ
local notation "Λ" => V × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "β" => CoxeterMatrix.geometricForm M
local notation "WF" => P1C53B.WF

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem negative_not_positive (r : V) (hr : r ∈ positiveRoots cs)
    (hn : -r ∈ positiveRoots cs) : False := by
  apply root_ne_zero cs hr.1
  ext i
  have hi : r i ≤ 0 := by simpa only [Finsupp.neg_apply, neg_nonneg] using hn.2 i
  exact le_antisymm hi (hr.2 i)

/-- A longest element of the point stabilizer reverses its positive roots. -/
private theorem flips_perpendicular_roots (hirr : IsIrreducible M) (g : Finset Λ) :
    ∃ w ∈ WF cs χ g, w * w = 1 ∧ ∀ r ∈ PhiP cs χ g, -σ w r ∈ PhiP cs χ g := by
  let Q := F18.CoxFactor.mk B M W cs χ hirr
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (WF cs χ g) cs.length
    ⟨1, HXP1BLKAux.wfOne χ g⟩
  have hflip (r : V) (hr : r ∈ PhiP cs χ g) : -σ w r ∈ PhiP cs χ g := by
    have hrw := geometricRepresentation_mem_roots cs w hr.1.1
    refine ⟨(F73.RootApi.pos_or_neg_mem_positiveRoots cs hrw).resolve_left ?_, ?_⟩
    · intro hp
      let s := rootRefl cs r
      have hs := HXP1BLKAux.fixedByReflection χ hr
      have hs2 : s * s = 1 := F48.RootApi.rootRefl_mul_self cs hr.1.1
      have hsr : σ s r = -r := by
        rw [show s = rootRefl cs r from rfl, F48.RootApi.rootRefl_apply cs hr.1.1,
          F48.RootApi.geometricForm_root_self cs hr.1.1]
        module
      have hh : ¬σ (w * s) r ∈ positiveRoots cs := by
        rw [geometricRepresentation_mul_apply, hsr, map_neg]
        exact negative_not_positive cs _ hp
      have lt := HXFUSS.shorter Q (w * s) hr.1 hh
      rw [mul_assoc, hs2, mul_one] at lt
      exact (not_lt_of_ge (hmax _ (HXP1BLKAux.wfMul χ hw hs))) lt
    · intro a ha
      rw [map_neg, LinearMap.neg_apply, ← (HXP1BLKAux.memWF χ).1 hw a ha,
        geometricForm_geometricRepresentation, hr.2 a ha, neg_zero]
  have hw2 := HXP1BLKAux.wfMul χ hw hw
  have hpos (r : V) (hr : r ∈ PhiP cs χ g) : σ (w * w) r ∈ positiveRoots cs := by
    have h := (hflip _ (hflip r hr)).1
    simpa only [map_neg, neg_neg, geometricRepresentation_mul_apply] using h
  have hn := HXFUSS.coset_min Q (lamL χ '' (↑g : Set Λ)) (w * w)
    (fun r hr hp => hpos r ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩) 1 (by
      rintro _ ⟨a, ha, rfl⟩
      change σ 1 (lamL χ a) = σ (w * w) (lamL χ a)
      rw [geometricRepresentation_one_apply, (HXP1BLKAux.memWF χ).1 hw2 a ha])
  refine ⟨w, hw, ?_, hflip⟩
  rcases hn with h | h
  · exact h.symm
  · change cs.length 1 > cs.length (w * w) at h
    simp at h

omit [Fintype B] [Finite W] in
private theorem permutes_simple_perpendicular_roots (g : Finset Λ) (L : V →ₗ[ℝ] V)
    (hinv : Function.Involutive L) (hP : ∀ r ∈ PhiP cs χ g, L r ∈ PhiP cs χ g)
    {r : V} (hr : r ∈ PiF cs χ g) : L r ∈ PiF cs χ g := by
  refine ⟨hP r hr.1, ?_⟩
  rintro ⟨s, c, hs, hc, he⟩
  apply hr.2
  refine ⟨s.image L, fun x => c (L x), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := hs hy
    refine ⟨hP y hy'.1, fun h => hy'.2 ?_⟩
    exact Set.mem_singleton_iff.mpr (by simpa only [hinv y] using congrArg L (Set.mem_singleton_iff.mp h))
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [hinv y] using hc y hy
  · rw [Finset.sum_image hinv.injective.injOn]
    have h := congrArg (fun x => L x) he
    simpa only [show ∀ x, L (L x) = x from hinv, map_sum, map_smul] using h

private theorem opposite_free_labels (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ) {C g : Finset Λ} (hC : IsCl χ m C)
    (hg : g ⊆ C) (hD : Dset χ m ρ C ⊆ g) :
    ∃ w ∈ WF cs χ g, w * w = 1 ∧ ∃ o : (C \ g : Finset Λ) → (C \ g : Finset Λ),
      Function.Involutive o ∧ ∀ a, ∃ t : ℝ, 0 < t ∧
        σ w (lamL χ (o a).val) + t • lamL χ a.val ∈ P1BLC.spanPts (pf χ g 1) := by
  obtain ⟨w, hw, hw2, hflip⟩ := flips_perpendicular_roots cs χ hirr g
  let L : V →ₗ[ℝ] V := -σ w
  have hL (x : V) : L x = -σ w x := rfl
  have hLL : Function.Involutive L := by
    intro x
    rw [hL, hL, map_neg, neg_neg, ← geometricRepresentation_mul_apply, hw2,
      geometricRepresentation_one_apply]
  let R := wallR cs (lamL χ) C
  have hPi : (↑((C \ g).image R) : Set V) = PiF cs χ g :=
    (P1MIN5.lem45_proved B W M cs hirr χ m hm ρ hρ C g hC hg
      (P1F3R.minimal_of_D χ m ρ hρ C g hC hD)).2
  have hwall (a : Λ) (ha : a ∈ C) := P1MIN2.l44_proved B W M cs hirr χ m hm C hC a ha
  have hRinj : Function.Injective (fun a : (C \ g : Finset Λ) => R a.val) := by
    intro a b he
    apply Subtype.ext
    by_contra hab
    have ha := (Finset.mem_sdiff.mp a.property).1
    have hb := (Finset.mem_sdiff.mp b.property).1
    apply (hwall a.val ha).2.2
    change β (R a.val) (lamL χ a.val) = 0
    change R a.val = R b.val at he
    rw [he]
    exact (hwall b.val hb).2.1 a.val ha hab
  have hex (a : (C \ g : Finset Λ)) : ∃ b : (C \ g : Finset Λ), R b.val = L (R a.val) := by
    have ha : R a.val ∈ PiF cs χ g := hPi ▸ Finset.mem_image_of_mem R a.property
    have hh := permutes_simple_perpendicular_roots cs χ g L hLL hflip ha
    rw [← hPi] at hh
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hh
    exact ⟨⟨b, hb⟩, he⟩
  choose o ho using hex
  have hoo : Function.Involutive o := by
    intro a
    apply hRinj
    change R (o (o a)).val = R a.val
    rw [ho, ho, hLL]
  refine ⟨w, hw, hw2, o, hoo, fun a => ?_⟩
  have hdiag (a : (C \ g : Finset Λ)) : 0 < β (R a.val) (lamL χ a.val) := by
    have ha := Finset.mem_sdiff.mp a.property
    simpa only [one_smul] using (P1SIGN.unitProof_P1SIGN B W M cs hirr χ m hm ρ hρ).2
      C hC a.val ha.1 (fun hd => ha.2 (hD hd))
  let t := β (R (o a).val) (lamL χ (o a).val) / β (R a.val) (lamL χ a.val)
  refine ⟨t, div_pos (hdiag (o a)) (hdiag a), ?_⟩
  let x := σ w (lamL χ (o a).val) + t • lamL χ a.val
  have hx (b : (C \ g : Finset Λ)) : β (R b.val) x = 0 := by
    have hi (y : V) : β (R b.val) (σ w y) = -β (R (o b).val) y := by
      have he := geometricForm_geometricRepresentation cs w (σ w (R b.val)) y
      rw [← geometricRepresentation_mul_apply, hw2, geometricRepresentation_one_apply] at he
      rw [he, ho, hL, map_neg, LinearMap.neg_apply, neg_neg]
    simp only [x, map_add, map_smul, smul_eq_mul, hi]
    by_cases e : b = a
    · subst b
      rw [show t * β (R a.val) (lamL χ a.val) = β (R (o a).val) (lamL χ (o a).val)
        from div_mul_cancel₀ _ (ne_of_gt (hdiag a)), neg_add_cancel]
    · have hc := (Finset.mem_sdiff.mp (o b).property).1
      have hd := (Finset.mem_sdiff.mp b.property).1
      rw [(hwall _ hc).2.1 _ (Finset.mem_sdiff.mp (o a).property).1
          (fun he => e (hoo.injective (Subtype.ext he)).symm),
        (hwall _ hd).2.1 _ (Finset.mem_sdiff.mp a.property).1
          (fun he => e (Subtype.ext he).symm)]
      simp
  have hli := (P1L44S.unitProof_P1L44S B W M cs hirr χ m hm).1 C hC.1
  have hcard : Fintype.card C = Module.finrank ℝ V := by
    rw [Fintype.card_coe, hC.2, Module.finrank_finsupp_self]
  let b := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge
  have hb (i : C) : b i = lamL χ i.val := Module.Basis.mk_apply _ _ i
  change x ∈ _
  rw [HXP1BLC2Aux.spanPF]
  simp only [geometricRepresentation_one_apply]
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i.val ∈ g
  · rw [hb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩)
  · let j : (C \ g : Finset Λ) := ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
    have hcoord : β (R i.val) = (β (R i.val) (lamL χ i.val)) • b.coord i := by
      apply b.ext
      intro k
      rw [LinearMap.smul_apply]
      by_cases he : k = i
      · subst k
        have h : b.coord i (b i) = 1 := by simp [Module.Basis.coord_apply]
        rw [h, smul_eq_mul, mul_one, hb]
      · have h : b.coord i (b k) = 0 := by simp [Module.Basis.coord_apply, Ne.symm he]
        rw [h, smul_zero, hb]
        exact (hwall i.val i.property).2.1 k.val k.property (fun e => he (Subtype.ext e))
    have hz := hx j
    change β (R i.val) x = 0 at hz
    rw [hcoord, LinearMap.smul_apply, smul_eq_mul] at hz
    rw [show b.repr x i = 0 from (mul_eq_zero.mp hz).resolve_left (hwall i.val i.property).2.2, zero_smul]
    exact Submodule.zero_mem _

open P1T51B (H swapC)
open HXP1T51BAux.Half (H_ord H_simple H_pos_one prod_mul_self)

/-- A label that changes point sign under the half step belongs to the exchanged descent set. -/
private theorem halfStep_preserves_free_point (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs (swapC χ) m ρ) {C : Finset Λ}
    (hC : IsCl (swapC χ) m C) {a : Λ} (ha : a.1 ∈ positiveRoots cs)
    (hHa : H χ m a ∈ C) (hfree : H χ m a ∉ Dset (swapC χ) m ρ C) :
    lamL (swapC χ) (H χ m a) = σ (χ.prod false) (lamL χ a) := by
  have hroot : (H χ m a).1 = σ (χ.prod true) a.1 := by
    obtain ⟨r, c⟩ := a
    by_cases h : ∃ j, χ.colour j = true ∧ r = simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := h
      by_cases hc : c = 1
      · subst c
        exact congrArg Prod.fst (H_pos_one χ m ha)
      · exfalso
        let z := wallR cs (lamL (swapC χ)) C (H χ m (simpleRoot j, c))
        have hz := (P1MIN2.l44_proved B W M cs hirr (swapC χ) m hm C hC _ hHa).1
        have hsign := (P1SIGN.unitProof_P1SIGN B W M cs hirr (swapC χ) m hm ρ hρ).2
          C hC _ hHa hfree
        simp only [one_smul] at hsign
        change 0 < β z (lamL (swapC χ) (H χ m (simpleRoot j, c))) at hsign
        rw [H_simple χ m j hj, ite_eq_right hc] at hsign
        change 0 < β z (TWU.lamV (swapC χ) (simpleRoot j)) at hsign
        have hv : β z (TWU.lamV (swapC χ) (simpleRoot j)) ≤ 0 := by
          have hform (r x : V) : β r x = ∑ i ∈ r.support, r i * β (simpleRoot i) x :=
            F8.CH.form_eq_sum r x
          rw [hform]
          apply Finset.sum_nonpos
          intro i _
          apply mul_nonpos_of_nonneg_of_nonpos (hz.2 i)
          have hp : 2 * β (simpleRoot i) (TWU.lamV (swapC χ) (simpleRoot j)) =
              (simpleRoot j : V) i * TWU.epsCol (swapC χ) i := by
            apply LD1Aux.lam_pair
          by_cases he : i = j
          · subst i
            have hε : TWU.epsCol (swapC χ) j = -1 := by simp [TWU.epsCol, swapC, hj]
            rw [simpleRoot_apply_self, hε, one_mul] at hp
            linarith only [hp]
          · have hzero : (simpleRoot j : V) i = 0 := by simp [simpleRoot, he]
            rw [hzero, zero_mul] at hp
            linarith only [hp]
        exact (not_lt_of_ge hv) hsign
    · exact congrArg Prod.fst (H_ord χ m ha h c)
  change TWU.lamV (swapC χ) (H χ m a).1 = σ (χ.prod false) (TWU.lamV χ a.1)
  have he := LD1Aux.lam_colour cs χ false a.1
  simp only [Bool.not_false] at he
  rw [hroot, HXP1T51BAux.swapLam, he, neg_neg]

set_option maxHeartbeats 1200000 in
private theorem opposite_positive_labels (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs (swapC χ) m ρ) {C g : Finset Λ} (hC : IsCl χ m C)
    (hp : ∀ a ∈ C, a.1 ∈ positiveRoots cs) (hg : g ⊆ C) (hD : P1BLK.Dpos χ m ρ C ⊆ g) :
    ∃ w ∈ WF cs χ g, w * w = 1 ∧ ∃ o : (C \ g : Finset Λ) → (C \ g : Finset Λ),
      Function.Involutive o ∧ ∀ a, ∃ t : ℝ, 0 < t ∧
        σ w (lamL χ (o a).val) + t • lamL χ a.val ∈ P1BLC.spanPts (pf χ g 1) := by
  let : Fintype W := Fintype.ofFinite W
  let C' := C.image (H χ m)
  let g' := g.image (H χ m)
  let ψ := swapC χ
  let k := χ.prod false
  have hk : k * k = 1 := prod_mul_self χ false
  have hCL := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hC' : IsCl ψ m C' := (HXP1T51BAux.halfStep_cluster_iff χ hm hCL).2 hC
  have hD' : Dset ψ m ρ C' ⊆ g' := (HXP1BLKAux.dposCriterion χ hm ρ hCL hg).mp hD
  have hH : Set.InjOn (H χ m) (↑C : Set Λ) :=
    fun _ ha _ hb eq => HXP1T51BAux.halfStep_injOn χ hm (hCL ha) (hCL hb) eq
  have hmem (a : (C \ g : Finset Λ)) : H χ m a.val ∈ C' \ g' := by
    obtain ⟨ha, hna⟩ := Finset.mem_sdiff.mp a.property
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ ha, ?_⟩
    rintro hx
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hx
    exact hna (hH (hg hb) ha he ▸ hb)
  let e : (C \ g : Finset Λ) ≃ (C' \ g' : Finset Λ) := Equiv.ofBijective
    (fun a => ⟨H χ m a.val, hmem a⟩) (by
      constructor
      · intro a b he
        exact Subtype.ext (hH (Finset.mem_sdiff.mp a.property).1
          (Finset.mem_sdiff.mp b.property).1 (congrArg Subtype.val he))
      · intro a
        obtain ⟨ha, hna⟩ := Finset.mem_sdiff.mp a.property
        obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
        exact ⟨⟨b, Finset.mem_sdiff.mpr ⟨hb, fun h => hna (he ▸ Finset.mem_image_of_mem _ h)⟩⟩,
          Subtype.ext he⟩)
  have he (a : (C \ g : Finset Λ)) : (e a).val = H χ m a.val := rfl
  obtain ⟨w, hw, hw2, o, hoo, ho⟩ := opposite_free_labels cs ψ hirr hm hρ hC'
    (Finset.image_subset_image hg) hD'
  let w' := k * w * k
  have hw' : w' ∈ WF cs χ g := by
    apply (HXP1BLKAux.transportedWF χ (m := m) (fun a ha => hp a (hg ha)) w').2
    change k * (k * w * k) * k ∈ WF cs ψ g'
    have he : k * (k * w * k) * k = w := by
      calc
        _ = (k*k) * w * (k*k) := by simp only [mul_assoc]
        _ = w := by simp only [hk, one_mul, mul_one]
    rwa [he]
  have hww : w' * w' = 1 := by
    calc
      w' * w' = k * (w * ((k * k) * w)) * k := by simp [w', mul_assoc]
      _ = 1 := by rw [hk, one_mul, hw2, mul_one, hk]
  let o' := fun a => e.symm (o (e a))
  refine ⟨w', hw', hww, o', fun a => ?_, fun a => ?_⟩
  · dsimp only [o']
    rw [e.apply_symm_apply, hoo (e a), e.symm_apply_apply]
  · have hpt (b : (C \ g : Finset Λ)) : lamL ψ (e b).val = σ k (lamL χ b.val) := by
      rw [he]
      exact halfStep_preserves_free_point cs χ hirr hm hρ hC' (hp _ (Finset.mem_sdiff.mp b.property).1)
        (Finset.mem_sdiff.mp (hmem b)).1 (fun hd => (Finset.mem_sdiff.mp (hmem b)).2 (hD' hd))
    obtain ⟨t, ht, hsum⟩ := ho (e a)
    have hsum' := Submodule.mem_map_of_mem (f := σ k) hsum
    have hopen : P1BLC.spanPts (pf χ g 1) = (P1BLC.spanPts (pf ψ g' 1)).map (σ k) := by
      rw [HXP1BLC2Aux.positiveSpan cs χ (m := m) g (fun a ha => hp a (hg ha)) 1]
      simpa only [one_mul] using HXP1BLC2Aux.spanShift cs ψ g' k
    refine ⟨t, ht, ?_⟩
    have hoe : o (e a) = e (o' a) := (e.apply_symm_apply _).symm
    rwa [← hopen, hoe, hpt, hpt, map_add, map_smul, ← geometricRepresentation_mul_apply,
      ← geometricRepresentation_mul_apply, ← geometricRepresentation_mul_apply, hk,
      geometricRepresentation_one_apply] at hsum'

local notation "Face" => Finset (FussVtx B)
local notation "pointAt" => fun (z : W) (a : Λ) =>
  FussVtx.mk (Prod.fst a) (Prod.snd a) (σ z (lamL χ a))

omit [Fintype B] [Finite W] in
private theorem free_vertex_outside (g C : Finset Λ) (z s : W) (a : (C \ g : Finset Λ)) :
    pointAt (z * s) a.val ∉ pf χ g z := by
  intro h
  obtain ⟨b, hb, he⟩ := P1FCP.mem_image_any.mp h
  have hba : b = a.val := congrArg (fun x : FussVtx B => (x.root, x.colour)) he
  exact (Finset.mem_sdiff.mp a.property).2 (hba ▸ hb)

private theorem block_coface (C D g : Finset Λ) (u v : W) (hD : D ⊆ g) (hg : g ⊆ C)
    (hv : v ∈ WF cs χ D) (x : FussVtx B) (hx : x ∉ pf χ g (u * v)) :
    insert x (pf χ g (u * v)) ∈ P1BLK.parkBlock cs χ D C u ↔
      ∃ (a : (C \ g : Finset Λ)) (s : W), s ∈ WF cs χ g ∧ x = pointAt (u * v * s) a.val := by
  constructor
  · intro h
    obtain ⟨f, w, _, hf, _, he⟩ := (HXP1BLKAux.memBlock χ).mp h
    have hsub : pf χ g (u * v) ⊆ pf χ f (u * w) := he ▸ Finset.subset_insert _ _
    have hpar := (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ g f (u*v) (u*w)).1 hsub
    have hxf : x ∈ pf χ f (u * w) := he ▸ Finset.mem_insert_self _ _
    obtain ⟨a, ha, hk⟩ := P1FCP.mem_image_any.mp hxf
    have hna : a ∉ g := by
      intro h
      apply hx
      exact P1FCP.mem_image_any.mpr ⟨a, h, by simpa only [hpar.2 a h] using hk⟩
    refine ⟨⟨a, Finset.mem_sdiff.mpr ⟨hf ha, hna⟩⟩, (u*v)⁻¹ * (u*w), ?_, ?_⟩
    · apply (HXP1BLKAux.memWF χ).mpr
      intro b hb
      rw [geometricRepresentation_mul_apply, hpar.2 b hb, geometricRepresentation_inv_apply_apply]
    · simpa only [mul_inv_cancel_left] using hk.symm
  · rintro ⟨a, s, hs, rfl⟩
    have hs' : s ∈ WF cs χ D := (HXP1BLKAux.memWF χ).mpr
      (fun b hb => (HXP1BLKAux.memWF χ).mp hs b (hD hb))
    have hf : pf χ g (u*v) = pf χ g (u*v*s) := HXP1BLKAux.pfShift χ (by rwa [inv_mul_cancel_left])
    apply (HXP1BLKAux.memBlock χ).mpr
    refine ⟨insert a.val g, v * s, hD.trans (Finset.subset_insert _ _),
      Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp a.property).1, hg⟩,
      HXP1BLKAux.wfMul χ hv hs', ?_⟩
    rw [← mul_assoc]
    unfold pf at hf ⊢
    rw [Finset.image_insert, hf]

omit [Fintype B] [DecidableEq B] in
private theorem extra_vertex (K : Finset Face) {i : ℤ} (G : faces K (i - 1)) (F : faces K i)
    (h : G.1 ⊆ F.1) : ∃ x, x ∉ G.1 ∧ F.1 = insert x G.1 := by
  have hG := (P1FCP.mem_filter_any.mp G.property).2
  have hF := (P1FCP.mem_filter_any.mp F.property).2
  have hc : (F.1 \ G.1).card = 1 := by rw [Finset.card_sdiff_of_subset h]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  have hxm : x ∈ F.1 \ G.1 := hx ▸ Finset.mem_singleton_self x
  obtain ⟨hxF, hxG⟩ := Finset.mem_sdiff.mp hxm
  refine ⟨x, hxG, (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hxF, h⟩) ?_).symm⟩
  rw [Finset.card_insert_of_notMem hxG]
  omega

set_option maxHeartbeats 2200000 in
private theorem positive_block_boundary (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs (swapC χ) m ρ) (Y : Submodule ℝ V)
    (C : Finset Λ) (u : W) (hC : IsCl χ m C) (hp : ∀ a ∈ C, a.1 ∈ positiveRoots cs) :
    let K := cpfFlatP cs χ m Y
    let i := (Module.finrank ℝ Y : ℤ) - 1
    let A := P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ C) C u
    ∀ G : faces K (i - 1), G.1 ∈ A →
      bd K i (i - 1) (fun F => if F.1 ∈ A then oY Y F.1 else 0) G = 0 := by
  let : Fintype W := Fintype.ofFinite W
  dsimp only
  intro G hG
  let K := cpfFlatP cs χ m Y
  let i := (Module.finrank ℝ Y : ℤ) - 1
  let D := P1BLK.Dpos χ m ρ C
  let A := P1BLK.parkBlock cs χ D C u
  change bd K i (i - 1) (fun F => if F.1 ∈ A then oY Y F.1 else 0) G = 0
  obtain ⟨g, v, hD, hg, hv, hGz⟩ := (HXP1BLKAux.memBlock χ).mp hG
  let z := u * v
  obtain ⟨w, hw, hw2, o, hoo, ho⟩ := opposite_positive_labels cs χ hirr hm hρ hC hp hg hD
  choose t ht hsum using ho
  let r (a : (C \ g : Finset Λ)) := σ w (lamL χ (o a).val) + t a • lamL χ a.val
  have hGspan (s : W) (hs : s ∈ WF cs χ g) :
      P1BLC.spanPts G.1 = (P1BLC.spanPts (pf χ g 1)).map (σ (z*s)) := by
    rw [← HXP1BLC2Aux.spanShift, ← (HXP1BLKAux.pfShift χ (f := g) (u := z) (z := z*s)
      (by rwa [inv_mul_cancel_left])), hGz]
  have hGpts : ∀ x ∈ G.1, x.pt ∈ Y :=
    (P1FCP.mem_filter_any.mp (P1FCP.mem_filter_any.mp G.property).1).2
  have hspan : P1BLC.spanPts G.1 ≤ Y := by
    unfold P1BLC.spanPts
    rw [Submodule.span_le]
    rintro x hx
    obtain ⟨p, hp, rfl⟩ := P1FCP.mem_image_any.mp hx
    exact hGpts p hp
  let T : Finset (faces K i) := Finset.univ.filter (fun F => F.1 ∈ A ∧ G.1 ⊆ F.1)
  have data (F : T) : ∃ (a : (C \ g : Finset Λ)) (s : W), s ∈ WF cs χ g ∧
      F.val.val = insert (pointAt (z*s) a.val) G.1 := by
    obtain ⟨hFA, hGF⟩ := (Finset.mem_filter.mp F.property).2
    obtain ⟨x, hx, hF⟩ := extra_vertex K G F.val hGF
    have hm : insert x (pf χ g z) ∈ A := by rwa [hGz, ← hF]
    obtain ⟨a, s, hs, he⟩ := (block_coface cs χ C D g u v hD hg hv x (hGz ▸ hx)).mp hm
    exact ⟨a, s, hs, he ▸ hF⟩
  choose a s hs hF using data
  have hApos : A ⊆ P1T51B.cpfPos cs χ m :=
    (P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm ρ hρ).2.2.1 C u ⟨hC, hp⟩
  have hn : G.val.card + 1 = Module.finrank ℝ Y := by
    have h := (P1FCP.mem_filter_any.mp G.property).2
    change (G.val.card : ℤ) = i - 1 + 1 at h
    dsimp [i] at h
    omega
  have hsumG (a : (C \ g : Finset Λ)) (s : W) (hs : s ∈ WF cs χ g) :
      (pointAt (z * (s * w)) (o a).val).pt + t a • (pointAt (z*s) a.val).pt ∈ P1BLC.spanPts G.1 := by
    rw [hGspan s hs]
    have h := Submodule.mem_map_of_mem (f := σ (z*s)) (hsum a)
    simpa only [map_add, map_smul, ← geometricRepresentation_mul_apply, mul_assoc] using h
  let build (a : (C \ g : Finset Λ)) (s : W) (hs : s ∈ WF cs χ g)
      (hy : (pointAt (z*s) a.val).pt ∈ Y) : T := by
    let x := pointAt (z*s) a.val
    have hx : x ∉ G.1 := hGz ▸ free_vertex_outside cs χ g C z s a
    have hxA : insert x G.1 ∈ A := hGz ▸
      (block_coface cs χ C D g u v hD hg hv x (free_vertex_outside cs χ g C z s a)).mpr ⟨a,s,hs,rfl⟩
    have hxY : ∀ p ∈ insert x G.1, p.pt ∈ Y := by
      intro p hp'
      rcases Finset.mem_insert.mp hp' with rfl | h
      · exact hy
      · exact hGpts p h
    have hxK : insert x G.1 ∈ K := P1FCP.mem_filter_any.mpr ⟨hApos hxA, hxY⟩
    refine ⟨⟨insert x G.1, P1FCP.mem_filter_any.mpr ⟨hxK, ?_⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, Finset.subset_insert _ _⟩⟩
    rw [Finset.card_insert_of_notMem hx, hn]
    dsimp [i]
    omega
  have oldY (F : T) : (pointAt (z*s F) (a F).val).pt ∈ Y := by
    have hpts := (P1FCP.mem_filter_any.mp (P1FCP.mem_filter_any.mp F.val.property).1).2
    exact hpts _ (hF F ▸ Finset.mem_insert_self _ _)
  have newY (F : T) : (pointAt (z * (s F * w)) (o (a F)).val).pt ∈ Y := by
    have h := hspan (hsumG (a F) (s F) (hs F))
    simpa only [add_sub_cancel_right] using Y.sub_mem h (Y.smul_mem (t (a F)) (oldY F))
  let q (F : T) := build (o (a F)) (s F * w) (HXP1BLKAux.wfMul χ (hs F) hw) (newY F)
  have qspec (F : T) : (q F).val.val = insert (pointAt (z*(s F*w)) (o (a F)).val) G.1 := rfl
  have unique_extra {x y : FussVtx B} (hx : x ∉ G.1) (hy : y ∉ G.1)
      (he : insert x G.1 = insert y G.1) : x = y := by
    have h : x ∈ insert y G.1 := he ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp h).resolve_right hx
  have qinvol (F : T) : q (q F) = F := by
    have he : pointAt (z*s (q F)) (a (q F)).val = pointAt (z*(s F*w)) (o (a F)).val :=
      unique_extra (hGz ▸ free_vertex_outside cs χ g C z _ _) (hGz ▸ free_vertex_outside cs χ g C z _ _)
        ((hF (q F)).symm.trans (qspec F))
    have ha : a (q F) = o (a F) := Subtype.ext
      (congrArg (fun x : FussVtx B => (x.root, x.colour)) he)
    have hpts := congrArg FussVtx.pt he
    rw [ha] at hpts
    have hfix (b : W) (hb : b ∈ WF cs χ g) : σ b (r (o (a F))) = r (o (a F)) := by
      have he := HXP1BLKAux.pfShift χ (f := g) (u := 1) (z := b) (by simpa using hb)
      have hh := (HXP1BLC2Aux.pfCoset cs χ g 1 b).1 he.symm (r (o (a F))) (hsum (o (a F)))
      simpa only [inv_one, mul_one] using hh
    have hp' (b : W) (hb : b ∈ WF cs χ g) :
        (pointAt (z * (b*w)) (a F).val).pt + t (o (a F)) • (pointAt (z*b) (o (a F)).val).pt =
          σ z (r (o (a F))) := by
      have hh := congrArg (σ z) (hfix b hb)
      simpa [r, hoo (a F), geometricRepresentation_mul_apply] using hh
    have e₁ := hp' (s (q F)) (hs (q F))
    have e₂ := hp' (s F*w) (HXP1BLKAux.wfMul χ (hs F) hw)
    rw [hpts] at e₁
    have hback := add_right_cancel (e₁.trans e₂.symm)
    have hgroup : z * ((s F * w) * w) = z * s F := by rw [mul_assoc (s F), hw2, mul_one]
    rw [hgroup] at hback
    apply Subtype.ext
    apply Subtype.ext
    rw [qspec, hF, ha, hoo]
    have hh : pointAt (z * (s (q F) * w)) (a F).val = pointAt (z * s F) (a F).val := by
      exact congrArg (fun p => (⟨(a F).val.1, (a F).val.2, p⟩ : FussVtx B)) hback
    rw [hh]
  let c (F : faces K i) := bdMatrix K i (i - 1) G F * oY Y F.val
  have hpair (F : T) : c F.val + c (q F).val = 0 := by
    have hx : pointAt (z*s F) (a F).val ∉ G.1 := hGz ▸ free_vertex_outside cs χ g C z _ _
    have hy : pointAt (z*(s F*w)) (o (a F)).val ∉ G.1 := hGz ▸ free_vertex_outside cs χ g C z _ _
    dsimp only [c]
    rw [incidence_insert K i _ G F.val _ hx (hF F),
      incidence_insert K i _ G (q F).val _ hy (qspec F), hF F, qspec F]
    exact boundary_insert_opposite Y G.1 _ _ hx hy hn hGpts (oldY F) (newY F)
      (ht (a F)) (hsumG (a F) (s F) (hs F))
  rw [F4.RelChain.bd_apply_sum]
  have hrestrict : (∑ F : faces K i, bdMatrix K i (i - 1) G F *
      (if F.val ∈ A then oY Y F.val else 0)) = ∑ F ∈ T, c F := by
    dsimp only [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro F _
    by_cases hA : F.val ∈ A
    · by_cases hsub : G.val ⊆ F.val
      · simp [hA, hsub, c]
      · rw [incidence_eq_zero K i (i - 1) G F hsub]
        simp [hsub]
    · simp [hA]
  rw [hrestrict]
  refine Finset.sum_involution (fun F h => (q ⟨F, h⟩).val) (fun F h => hpair ⟨F, h⟩) ?_
    (fun F h => (q ⟨F, h⟩).property) (fun F h => congrArg Subtype.val (qinvol ⟨F, h⟩))
  intro F h hne he
  have hh := hpair ⟨F, h⟩
  change c F + c (q ⟨F, h⟩).val = 0 at hh
  rw [he] at hh
  omega

end Coxeter

end HXP7P38CPAux

attribute [local instance] FUSS.FussVtx.linearOrder

theorem P7P38CP.unitProof_P7P38B : P7P38CP.UNIT_P7P38B := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ Y hY hbot A hA G hG
  obtain ⟨C, u, ⟨hC, hp⟩, rfl, _⟩ := hA
  exact HXP7P38CPAux.positive_block_boundary cs χ hirr hm hρ Y C u hC hp G hG

namespace HXP7P38Aux

open F1 F16 F16.Glue F18 FUSS P1OF P1BLC P7P38

attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open private HXP7PFLATAux.standard_coordinates HXP7PFLATAux.standard_rank
  HXP7PFLATAux.restrict_intervals from Library.Steps.P7pflat
open private HXP1BLC2Aux.finrankPF from Library.Steps.P1blc
open private listing_exists from Library.Steps.P1c53b
open private HXP1BLKAux.memFull HXP1BLKAux.actBlock from Library.Steps.P1blk

private theorem standardNormalIsWall (Q : CoxFactor) (χ : Bicolouring Q.cs)
    (m : ℕ) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (z : Q.G) (i : Q.B)
    (orth : ∀ a ∈ Tset Q.cs χ m ρ C z,
      CoxeterMatrix.geometricForm Q.M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation Q.cs z (lamL χ a)) = 0) :
    ∃ a ∈ C, ∀ b ∈ C, b ≠ a → CoxeterMatrix.geometricForm Q.M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation Q.cs z (lamL χ b)) = 0 := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let β := CoxeterMatrix.geometricForm Q.M
  let T := Tset Q.cs χ m ρ C z
  let U := C \ T
  let g := wallR Q.cs (lamL χ) C
  have hD : Dset χ m ρ C ⊆ T := by
    intro a ha
    exact (P1FCP.mem_Tset Q.cs χ m ρ C z a).2 (Or.inl ha)
  have hdata := HXP1T51BAux.P1MIN5.minimal_cluster_data Q.irr χ hm hρ hC
    (P1FCP.Tset_sub Q.cs χ m ρ C z) (P1F3R.minimal_of_D χ m ρ hρ C T hC hD)
  have pos (a) (ha : a ∈ U) : HXRF.IsPosRoot Q (σ z (g a)) := by
    have hp := (hdata.2.2.1 a ha).1
    have hr := F16.Glue.geometricRepresentation_mem_roots Q.cs z hp.1
    rcases HXFUSS.sign_root Q hr with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp ha).2 ((P1FCP.mem_Tset Q.cs χ m ρ C z a).2
        (Or.inr ⟨(Finset.mem_sdiff.mp ha).1, h⟩))).elim
  have expand (r : Q.B →₀ ℝ) (hr : r ∈ PhiP Q.cs χ T) :
      ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ a ∈ U, 0 ≤ c a) ∧
        σ z r = ∑ a ∈ U, c a • σ z (g a) := by
    obtain ⟨c, hc, h⟩ := hdata.2.2.2 r hr
    refine ⟨c, hc, ?_⟩
    calc
      σ z r = σ z (∑ a ∈ U, c a • g a) := congrArg (σ z) h
      _ = ∑ a ∈ U, c a • σ z (g a) := by simp only [map_sum, map_smul]
  let r := σ z⁻¹ (simpleRoot i)
  have hre : σ z r = simpleRoot i := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z _
  have horth (a) (ha : a ∈ T) : β r (lamL χ a) = 0 := by
    rw [← F16.Glue.geometricForm_geometricRepresentation Q.cs z, hre]
    exact orth a ha
  have sum_pos (c : (Q.B →₀ ℝ) × ℕ → ℝ) (hc : ∀ a ∈ U, 0 ≤ c a) (j : Q.B) :
      0 ≤ ∑ a ∈ U, (c a • σ z (g a)) j := by
    refine Finset.sum_nonneg fun a ha => ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc a ha) ((pos a ha).2 j)
  have hr := F16.Glue.geometricRepresentation_mem_roots Q.cs z⁻¹ (HXFUSS.simple_pos Q i).1
  have hrp : HXRF.IsPosRoot Q r := by
    rcases HXFUSS.sign_root Q hr with hp | hn
    · exact hp
    · obtain ⟨c, hc, h⟩ := expand (-r) ⟨hn, fun a ha => by
        change β (-r) (lamL χ a) = 0
        rw [map_neg, LinearMap.neg_apply, horth a ha, neg_zero]⟩
      rw [map_neg, hre] at h
      have eq := congrArg (fun a : Q.B →₀ ℝ => a i) h
      simp only [Finsupp.neg_apply, Finsupp.finsetSum_apply] at eq
      have h1 : (simpleRoot i : Q.B →₀ ℝ) i = 1 := by simp [simpleRoot]
      rw [h1] at eq
      linarith [sum_pos c hc i]
  obtain ⟨c, hc, h⟩ := expand r ⟨hrp, horth⟩
  rw [hre] at h
  obtain ⟨a, ha, hca⟩ : ∃ a ∈ U, c a ≠ 0 := by
    by_contra! hn
    apply F16.Glue.root_ne_zero Q.cs (HXFUSS.simple_pos Q i).1
    rw [h]
    exact Finset.sum_eq_zero fun a ha => by rw [hn a ha, zero_smul]
  have hcpos := lt_of_le_of_ne (hc a ha) (Ne.symm hca)
  have support (j : Q.B) (hj : j ≠ i) : σ z (g a) j = 0 := by
    have eq := congrArg (fun x : Q.B →₀ ℝ => x j) h
    simp only [Finsupp.finsetSum_apply] at eq
    have h0 : (simpleRoot i : Q.B →₀ ℝ) j = 0 := by simp [simpleRoot, Ne.symm hj]
    rw [h0] at eq
    have hle := Finset.single_le_sum (f := fun b => (c b • σ z (g b)) j)
      (fun b hb => by
        rw [Finsupp.smul_apply, smul_eq_mul]
        exact mul_nonneg (hc b hb) ((pos b hb).2 j)) ha
    rw [← eq, Finsupp.smul_apply, smul_eq_mul] at hle
    nlinarith [(pos a ha).2 j]
  have ray : σ z (g a) = (σ z (g a) i) • simpleRoot i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [simpleRoot]
    · simp [simpleRoot, Ne.symm hj, support j hj]
  have coord : σ z (g a) i ≠ 0 := fun hz => F16.Glue.root_ne_zero Q.cs (pos a ha).1
    (by rw [ray, hz, zero_smul])
  have haC := (Finset.mem_sdiff.mp ha).1
  refine ⟨a, haC, fun b hb hba => ?_⟩
  have hw := (P1MIN2.l44_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm C hC a haC).2.1 b hb hba
  have hh : β (σ z (g a)) (σ z (lamL χ b)) = 0 :=
    (F16.Glue.geometricForm_geometricRepresentation Q.cs z _ _).trans hw
  rw [ray, map_smul, LinearMap.smul_apply, smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left coord

open Classical in

open Classical in
private theorem filterPf {B W : Type} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : W)
    (f : Finset ((B →₀ ℝ) × ℕ)) (Z : Submodule ℝ (B →₀ ℝ)) :
    (pf χ f z).filter (fun v => v.pt ∈ Z) =
      pf χ (f.filter fun a => CoxeterSystem.geometricRepresentation cs z (lamL χ a) ∈ Z) z := by
  rw [P1FCP.pf_eq, P1FCP.pf_eq, Finset.filter_image]
  rfl

open Classical in
private theorem standardFacetCard (Q : CoxFactor) (χ : Bicolouring Q.cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (z : Q.G)
    (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B)
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0)
    (hT : pf χ (Tset Q.cs χ m ρ C z) z ⊆ (pf χ C z).filter (fun a => a.pt ∈ Z)) :
    ((pf χ C z).filter (fun a => a.pt ∈ Z)).card = Module.finrank ℝ Z := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let f := C.filter (fun a => σ z (lamL χ a) ∈ Z)
  have hf : f ⊆ C := Finset.filter_subset _ _
  have reform : (pf χ C z).filter (fun a => a.pt ∈ Z) = pf χ f z := filterPf χ z C Z
  have ctr (i) (hi : i ∈ P) : ∃ a ∈ C, ∀ b ∈ C, b ≠ a →
      CoxeterMatrix.geometricForm Q.M (simpleRoot i) (σ z (lamL χ b)) = 0 := by
    apply standardNormalIsWall Q χ m hm ρ hρ C hC z i
    intro a ha
    have hp : P1FCP.vtxL Q.cs χ z a ∈ pf χ (Tset Q.cs χ m ρ C z) z := by
      rw [P1FCP.pf_eq]
      exact P1FCP.mem_image_any.mpr ⟨a, ha, rfl⟩
    exact (hZ _).1 (Finset.mem_filter.mp (hT hp)).2 i hi
  choose a ha horth using ctr
  have omitted : C \ f ⊆ P.attach.image (fun i => a i.1 i.2) := by
    intro b hb
    obtain ⟨hbC, hbf⟩ := Finset.mem_sdiff.mp hb
    have hz' : σ z (lamL χ b) ∉ Z := fun h => hbf (Finset.mem_filter.mpr ⟨hbC, h⟩)
    rw [hZ] at hz'
    push Not at hz'
    obtain ⟨i, hi, hn⟩ := hz'
    refine Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, ?_⟩
    by_contra he
    exact hn (horth i hi b hbC (Ne.symm he))
  have hrest : (C \ f).card ≤ P.card := (Finset.card_le_card omitted).trans
    (Finset.card_image_le.trans_eq Finset.card_attach)
  have hsplit := Finset.card_sdiff_add_card_eq_card hf
  have hrank := HXP7PFLATAux.standard_rank Q P Z hZ
  have hle : spanPts (pf χ f z) ≤ Z := by
    rw [spanPts, Submodule.span_le]
    intro x hx
    obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.mp (Finset.mem_coe.mp hx)
    rw [← reform] at hv
    exact (Finset.mem_filter.mp hv).2
  have hupper := Submodule.finrank_mono hle
  rw [HXP1BLC2Aux.finrankPF Q.cs χ Q.irr hm (P1FCP.gammaP_sub χ m hC.1 hf) z] at hupper
  rw [reform, P1FCP.pf_card]
  have hCcard := hC.2
  omega

open Classical in
private theorem flatShellingFromStandard (Q : CoxFactor)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y)
    (K : Finset (Finset (FussVtx Q.B)))
    (hact : ∀ w s, s ∈ K → s.image (P1BLK.actVtx Q.cs w) ∈ K)
    (hstandard : ∀ (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B),
      (∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0) →
      SHL.Shellable (K.filter fun s => ∀ v ∈ s, v.pt ∈ Z) ∧
        dim (K.filter fun s => ∀ v ∈ s, v.pt ∈ Z) = (Module.finrank ℝ Z : ℤ) - 1) :
    SHL.Shellable (K.filter fun s => ∀ v ∈ s, v.pt ∈ Y) ∧
      dim (K.filter fun s => ∀ v ∈ s, v.pt ∈ Y) = (Module.finrank ℝ Y : ℤ) - 1 := by
  classical
  obtain ⟨w, P, hP⟩ := HXP7PFLATAux.standard_coordinates Q Y hY
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let Z := LinearMap.ker (LinearMap.pi fun i : ↥P => CoxeterMatrix.geometricForm Q.M (simpleRoot i.1))
  have hZ (x : Q.B →₀ ℝ) : x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0 := by
    change (LinearMap.pi (fun i : ↥P => CoxeterMatrix.geometricForm Q.M (simpleRoot i.1))) x = 0 ↔ _
    exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩
  have frame (x : Q.B →₀ ℝ) : x ∈ Y ↔ σ w x ∈ Z := (hP x).trans (hZ _).symm
  have hmap : Y.map (σ w) = Z := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (frame y).1 hy
    · intro hx
      have h := geometricRepresentation_apply_inv_apply Q.cs w x
      exact ⟨σ w⁻¹ x, (frame _).2 (h.symm ▸ hx), h⟩
  let E := LinearEquiv.ofBijective (σ w)
    ⟨geometricRepresentation_apply_injective Q.cs w, fun x =>
      ⟨σ w⁻¹ x, geometricRepresentation_apply_inv_apply Q.cs w x⟩⟩
  have hrank : Module.finrank ℝ Z = Module.finrank ℝ Y := hmap ▸ E.finrank_map_eq Y
  let e : FussVtx Q.B ≃ FussVtx Q.B :=
    { toFun := P1BLK.actVtx Q.cs w
      invFun := P1BLK.actVtx Q.cs w⁻¹
      left_inv := by rintro ⟨a, i, x⟩; simp [P1BLK.actVtx]
      right_inv := by rintro ⟨a, i, x⟩; simp [P1BLK.actVtx] }
  have move (s : Finset (FussVtx Q.B)) (hs : s ∈ K) : s.map e.toEmbedding ∈ K := by
    rw [Finset.map_eq_image]
    exact hact w s hs
  have back (s : Finset (FussVtx Q.B)) (hs : s ∈ K) : s.map e.symm.toEmbedding ∈ K := by
    rw [Finset.map_eq_image]
    exact hact w⁻¹ s hs
  have hpts (s : Finset (FussVtx Q.B)) :
      (∀ v ∈ s, v.pt ∈ Y) ↔ ∀ v ∈ s.map e.toEmbedding, v.pt ∈ Z := by
    constructor
    · intro h v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      exact (frame _).1 (h u hu)
    · intro h v hv
      exact (frame _).2 (h _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
  have heq : (K.filter (fun s => ∀ v ∈ s, v.pt ∈ Y)).image (Finset.map e.toEmbedding) =
      K.filter (fun s => ∀ v ∈ s, v.pt ∈ Z) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨s, ⟨hs, hsY⟩, rfl⟩
      exact ⟨move s hs, (hpts s).1 hsY⟩
    · rintro ⟨ht, htZ⟩
      let s := t.map e.symm.toEmbedding
      have hs : s.map e.toEmbedding = t := by
        ext v
        simp [s, Finset.mem_map_equiv]
      exact ⟨s, ⟨back t ht, (hpts s).2 (hs.symm ▸ htZ)⟩, hs⟩
  obtain ⟨hs, hd⟩ := hstandard Z P hZ
  rw [← heq] at hs hd
  exact ⟨(HXSHCMAux.shellable_map_iff _ _).1 hs,
    (HXSHCMAux.dim_map _ _).symm.trans (by simpa only [hrank] using hd)⟩

set_option maxHeartbeats 1000000 in
private theorem shellingFull (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y) :
    SHL.Shellable (cpfFlatF Q.cs χ m Y) ∧
      dim (cpfFlatF Q.cs χ m Y) = (Module.finrank ℝ Y : ℤ) - 1 := by
  classical
  change SHL.Shellable ((cpfL Q.cs χ m).filter _) ∧ dim ((cpfL Q.cs χ m).filter _) = _
  apply flatShellingFromStandard Q Y hY (cpfL Q.cs χ m)
  · intro w s hs
    obtain ⟨f, z, hf, rfl⟩ := (HXP1BLKAux.memFull χ).1 hs
    exact (HXP1BLKAux.memFull χ).2 ⟨f, w * z, hf, P1FCP.pf_mul Q.cs χ f w z⟩
  · intro Z P hZ
    obtain ⟨N, Cs, zs, hlist⟩ := listing_exists Q.cs χ m ρ hρ
    obtain ⟨hint, hcov⟩ := P1MIN6.thm51a_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ N Cs zs hlist
    exact HXP7PFLATAux.restrict_intervals (cpfL Q.cs χ m) (HXP1T51ASAux.cpfL_complex Q.cs χ m)
      (fun a => a.pt ∈ Z) N (fun i => pf χ (Cs i) (zs i))
      (fun i => pf χ (Tset Q.cs χ m ρ (Cs i) (zs i)) (zs i)) _ hcov
      (fun i hi => (hint i hi).2)
      (fun i hi hri => standardFacetCard Q χ m hm ρ hρ (Cs i) (hlist.1 i hi) (zs i) Z P hZ hri)

open P1T51B in
open Classical in
set_option maxHeartbeats 1500000 in
private theorem standardPositiveFacetCard (Q : CoxFactor) (χ : Bicolouring Q.cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs (swapC χ) m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C)
    (hp : ∀ a ∈ C, a.1 ∈ positiveRoots Q.cs) (w : Q.G)
    (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B)
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0)
    (hT : pf χ (P1T51BT.Tplus Q.cs χ m ρ C w) w ⊆ (pf χ C w).filter (fun a => a.pt ∈ Z)) :
    ((pf χ C w).filter (fun a => a.pt ∈ Z)).card = Module.finrank ℝ Z := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let h := H χ m
  let C' := C.image h
  let z := w * χ.prod false
  let T := Tset Q.cs (swapC χ) m ρ C' z
  let R := P1T51BT.Tplus Q.cs χ m ρ C w
  have hCL := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hc' : IsCl (swapC χ) m C' := (HXP1T51BAux.halfStep_cluster_iff χ hm hCL).2 hC
  have hTC : T ⊆ C' := P1FCP.Tset_sub Q.cs _ _ _ _ _
  have cancel (x : Q.B →₀ ℝ) : σ z (σ (χ.prod false) x) = σ w x := by
    rw [← geometricRepresentation_mul_apply]
    simp only [z, σ, mul_assoc, HXP1T51BAux.Half.prod_mul_self, mul_one]
  have points (a) (ha : a ∈ C) : σ z (lamL (swapC χ) (h a)) ∈ Z ↔ σ w (lamL χ a) ∈ Z := by
    rcases HXP1T51BAux.positive_halfStep χ (m := m) (hp a ha) with he | he
    · rw [show h a = H χ m a from rfl, he, cancel]
    · rw [show h a = H χ m a from rfl, he, map_neg, cancel]
      simp
  have rest : pf (swapC χ) T z ⊆ (pf (swapC χ) C' z).filter (fun a => a.pt ∈ Z) := by
    intro v hv
    have hs := (P1FCP.pf_sub_iff (swapC χ) T C' z).2 hTC hv
    rw [P1FCP.pf_eq] at hv
    obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp hv
    have hbC : b ∈ C.image h := hTC hb
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hbC
    have har : a ∈ R := by
      simp only [R, P1T51BT.Tplus, Finset.mem_filter]
      exact ⟨ha, by convert hb⟩
    have hav : P1FCP.vtxL Q.cs χ w a ∈ pf χ R w := by
      rw [P1FCP.pf_eq]
      exact P1FCP.mem_image_any.mpr ⟨a, har, rfl⟩
    exact Finset.mem_filter.mpr ⟨hs, (points a ha).2 (Finset.mem_filter.mp (hT hav)).2⟩
  have filt : (C'.filter fun b => σ z (lamL (swapC χ) b) ∈ Z) =
      (C.filter fun a => σ w (lamL χ a) ∈ Z).image h := by
    ext b
    constructor
    · intro hb
      obtain ⟨hbC, hbZ⟩ := Finset.mem_filter.mp hb
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hbC
      exact P1FCP.mem_image_any.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, (points a ha).1 hbZ⟩, rfl⟩
    · intro hb
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hb
      obtain ⟨haC, haZ⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem h haC, (points a haC).2 haZ⟩
  have eqcard : ((pf (swapC χ) C' z).filter (fun a => a.pt ∈ Z)).card =
      ((pf χ C w).filter (fun a => a.pt ∈ Z)).card := by
    rw [filterPf, filterPf, P1FCP.pf_card, P1FCP.pf_card, filt]
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    exact HXP1T51BAux.halfStep_injOn χ hm (hCL (Finset.mem_filter.mp ha).1)
      (hCL (Finset.mem_filter.mp hb).1) he
  rw [← eqcard]
  exact standardFacetCard Q (swapC χ) m hm ρ hρ C' hc' z Z P hZ rest

open P1T51B in
set_option maxHeartbeats 1000000 in
private theorem shellingPositive (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs (swapC χ) m ρ)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y) :
    SHL.Shellable (cpfFlatP Q.cs χ m Y) ∧
      dim (cpfFlatP Q.cs χ m Y) = (Module.finrank ℝ Y : ℤ) - 1 := by
  classical
  change SHL.Shellable ((cpfPos Q.cs χ m).filter _) ∧ dim ((cpfPos Q.cs χ m).filter _) = _
  apply flatShellingFromStandard Q Y hY (cpfPos Q.cs χ m)
  · intro w s hs
    obtain ⟨f, z, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hs
    exact (HXP1T51BAux.mem_cpfPos_iff χ).2 ⟨f, w * z, hf, hp, P1FCP.pf_mul Q.cs χ f w z⟩
  · intro Z P hZ
    obtain ⟨N, Cs, ws, hlist⟩ := HXP1PALLAux.posListExists Q.cs χ m hm ρ hρ
    obtain ⟨hint, hcov⟩ :=
      P1T51BT.unitProof_P1T51BT Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ N Cs ws hlist
    have hcomplex : IsComplex (cpfPos Q.cs χ m) := by
      refine ⟨HXP1PALLAux.empty_mem_cpfPos Q.cs χ m, ?_⟩
      intro s hs t ht
      obtain ⟨f, z, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hs
      obtain ⟨g, hg, rfl⟩ := P1FCP.sub_pf χ f z t ht
      exact (HXP1T51BAux.mem_cpfPos_iff χ).2
        ⟨g, z, P1FCP.gammaP_sub χ m hf hg, fun a ha => hp a (hg ha), rfl⟩
    apply HXP7PFLATAux.restrict_intervals (cpfPos Q.cs χ m) hcomplex (fun a => a.pt ∈ Z) N
      (fun i => pf χ (Cs i) (ws i)) (fun i => pf χ (P1T51BT.Tplus Q.cs χ m ρ (Cs i) (ws i)) (ws i))
      _ hcov
    · intro i hi
      refine ⟨(P1FCP.pf_sub_iff χ _ _ _).2 ?_, (hint i hi).2⟩
      intro a ha
      unfold P1T51BT.Tplus at ha
      exact (P1FCP.mem_filter_any.mp ha).1
    · intro i hi hri
      exact standardPositiveFacetCard Q χ m hm ρ hρ (Cs i) (hlist.1 i hi).1
        (hlist.1 i hi).2 (ws i) Z P hZ hri

private theorem homologyOfShelling {B : Type} (K : Finset (Finset (FussVtx B)))
    (d : ℤ) (hs : SHL.Shellable K) (hd : dim K = d) :
    (∀ i : ℤ, i ≠ d → Subsingleton (homology K i)) ∧
      Module.Free ℤ (homology K d) ∧ Module.Finite ℤ (homology K d) := by
  subst d
  exact HXSPHHAux.homology_of_isCM K (SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hs)

section Stabiliser

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

omit [Finite W] in
private theorem inversePreserves (Y : Submodule ℝ (B →₀ ℝ)) (n : W)
    (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) :
    ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n⁻¹ x ∈ Y := by
  let σ := CoxeterSystem.geometricRepresentation cs
  let e := LinearEquiv.ofBijective (σ n)
    ⟨geometricRepresentation_apply_injective cs n, fun x =>
      ⟨σ n⁻¹ x, geometricRepresentation_apply_inv_apply cs n x⟩⟩
  have hl : Y.map (σ n) ≤ Y := Submodule.map_le_iff_le_comap.2 hn
  have he : Y.map (σ n) = Y := Submodule.eq_of_le_of_finrank_eq hl (e.finrank_map_eq Y)
  intro x hx
  rw [← he, Submodule.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rwa [geometricRepresentation_inv_apply_apply]

private def stabiliser (Y : Submodule ℝ (B →₀ ℝ)) : Subgroup W where
  carrier := {n | ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y}
  one_mem' := by
    intro x hx
    rwa [geometricRepresentation_one_apply]
  mul_mem' {a b} ha hb := by
    intro x hx
    rw [geometricRepresentation_mul_apply]
    exact ha _ (hb _ hx)
  inv_mem' {a} ha := inversePreserves cs Y a ha

private noncomputable def restrictedRepresentation (Y : Submodule ℝ (B →₀ ℝ)) :
    stabiliser cs Y →* (Y →ₗ[ℝ] Y) where
  toFun n := (CoxeterSystem.geometricRepresentation cs n.1).restrict n.2
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact geometricRepresentation_one_apply cs x
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact geometricRepresentation_mul_apply cs a.1 b.1 x

theorem detY_eq_one_or_neg_one (Y : Submodule ℝ (B →₀ ℝ)) (n : W)
    (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) :
    detY cs Y n hn = 1 ∨ detY cs Y n hn = -1 := by
  let nY : stabiliser cs Y := ⟨n, hn⟩
  let d := (LinearMap.det (A := ℝ) (M := Y)).comp (restrictedRepresentation cs Y)
  have hpow : d nY ^ orderOf nY = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have habs : |d nY| = 1 := by
    rw [← abs_pow_eq_one (d nY) (orderOf_pos nY).ne', hpow, abs_one]
  exact eq_or_eq_neg_of_abs_eq habs

private noncomputable def vertexEquiv (n : W) : FussVtx B ≃ FussVtx B where
  toFun := P1BLK.actVtx cs n
  invFun := P1BLK.actVtx cs n⁻¹
  left_inv := by rintro ⟨a, i, x⟩; simp [P1BLK.actVtx]
  right_inv := by rintro ⟨a, i, x⟩; simp [P1BLK.actVtx]

open Classical in
omit [Finite W] in
private theorem flatRelabel (Y : Submodule ℝ (B →₀ ℝ))
    (K : Finset (Finset (FussVtx B)))
    (n : W) (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y)
    (hK : ∀ w s, s ∈ K → s.image (P1BLK.actVtx cs w) ∈ K) :
    F4.relabel (vertexEquiv cs n) (K.filter (fun s => ∀ v ∈ s, v.pt ∈ Y)) =
      K.filter (fun s => ∀ v ∈ s, v.pt ∈ Y) := by
  classical
  let e := vertexEquiv cs n
  have move (w : W) (hw : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs w x ∈ Y)
      (s : Finset (FussVtx B)) (hs : s ∈ K.filter (fun s => ∀ v ∈ s, v.pt ∈ Y)) :
      s.image (P1BLK.actVtx cs w) ∈ K.filter (fun s => ∀ v ∈ s, v.pt ∈ Y) := by
    obtain ⟨hsK, hsY⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hK w s hsK, ?_⟩
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact hw _ (hsY u hu)
  refine Finset.Subset.antisymm ?_ ?_
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.map_eq_image]
    exact move n hn s hs
  · intro t ht
    have hinv := move n⁻¹ (inversePreserves cs Y n hn) t ht
    have hm : t.map e.symm.toEmbedding ∈ K.filter (fun s => ∀ v ∈ s, v.pt ∈ Y) := by
      rw [Finset.map_eq_image]
      exact hinv
    exact Finset.mem_image.mpr ⟨_, hm, F4.RelChain.map_map_symm e t⟩

private noncomputable def relabelChains (n : W) (K K' : Finset (Finset (FussVtx B)))
    (hK : F4.relabel (vertexEquiv cs n) K = K') (k : ℤ) :
    Chains K k ≃ₗ[ℤ] Chains K' k :=
  hK ▸ F4.RelChain.chainEquiv (vertexEquiv cs n) K k

open Classical in
omit [Fintype B] [Finite W] in
private theorem relabelChains_apply (n : W) (K K' : Finset (Finset (FussVtx B)))
    (hK : F4.relabel (vertexEquiv cs n) K = K') (k : ℤ) (c : Chains K k) (t : faces K' k) :
    relabelChains cs n K K' hK k c t =
      if ht : t.1.image (P1BLK.actVtx cs n⁻¹) ∈ faces K k then
        invSign (P1BLK.actVtx cs n) (t.1.image (P1BLK.actVtx cs n⁻¹)) *
          c ⟨t.1.image (P1BLK.actVtx cs n⁻¹), ht⟩
      else 0 := by
  subst K'
  let e := vertexEquiv cs n
  have hmap : t.1.map e.symm.toEmbedding = t.1.image (P1BLK.actVtx cs n⁻¹) :=
    Finset.map_eq_image _ _
  have ht : t.1.image (P1BLK.actVtx cs n⁻¹) ∈ faces K k := by
    rw [← hmap]
    exact F4.RelChain.symm_mem_faces e t.2
  rw [dite_eq_left ht]
  have he : (F4.RelChain.faceEquiv e K k).symm t = ⟨t.1.image (P1BLK.actVtx cs n⁻¹), ht⟩ :=
    Subtype.ext hmap
  change F4.RelChain.relSign e ((F4.RelChain.faceEquiv e K k).symm t).1 *
      c ((F4.RelChain.faceEquiv e K k).symm t) = _
  rw [he]
  rfl

omit [Fintype B] [Finite W] in
private theorem relabelChains_bd (n : W) (K K' : Finset (Finset (FussVtx B)))
    (hK : F4.relabel (vertexEquiv cs n) K = K') (i j : ℤ) (c : Chains K i) :
    bd K' i j (relabelChains cs n K K' hK i c) =
      relabelChains cs n K K' hK j (bd K i j c) := by
  subst K'
  exact F4.RelChain.bd_chainEquiv (vertexEquiv cs n) K i j c

omit [Fintype B] [Finite W] in
theorem bd_actC (n : W) (K : Finset (Finset (FussVtx B)))
    (hK : F4.relabel (vertexEquiv cs n) K = K) (i j : ℤ) (c : Chains K i) :
    bd K i j (actC cs n K i c) = actC cs n K j (bd K i j c) := by
  have he (k : ℤ) (d : Chains K k) : relabelChains cs n K K hK k d = actC cs n K k d :=
    funext fun t => relabelChains_apply cs n K K hK k d t
  simpa only [he] using relabelChains_bd cs n K K hK i j c

end Stabiliser

section Blocks

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

omit [Fintype B] in
private theorem spanPts_le_iff (S : Face) (Y : Submodule ℝ (B →₀ ℝ)) :
    spanPts S ≤ Y ↔ ∀ v ∈ S, v.pt ∈ Y := by
  classical
  rw [spanPts, Submodule.span_le]
  constructor
  · intro h v hv
    exact h (P1FCP.mem_image_any.mpr ⟨v, hv, rfl⟩)
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp (Finset.mem_coe.mp hx)
    exact h a ha

open Classical in
private theorem uniqueBlockAtBot
    (K : Finset Face) (P : Finset Label → Prop) (D : Finset Label → Finset Label)
    (Bl : Set Block)
    (hBl : ∀ A, A ∈ Bl ↔ ∃ C u, P C ∧ A = P1BLK.parkBlock cs χ (D C) C u ∧
      spanPts (pf χ (D C) u) ≤ (⊥ : Submodule ℝ (B →₀ ℝ)))
    (hK : (K.filter fun S => ∀ v ∈ S, v.pt ∈ (⊥ : Submodule ℝ (B →₀ ℝ))) = {∅})
    (hsub : ∀ C u, P C → P1BLK.parkBlock cs χ (D C) C u ⊆ K)
    (hcov : ∀ s ∈ K, ∃ C u, P C ∧ s ∈ P1BLK.parkBlock cs χ (D C) C u)
    (hdis : ∀ C C' u u' s, P C → P C' → s ∈ P1BLK.parkBlock cs χ (D C) C u →
      s ∈ P1BLK.parkBlock cs χ (D C') C' u' →
      C = C' ∧ P1BLK.parkBlock cs χ (D C) C u = P1BLK.parkBlock cs χ (D C') C' u')
    (hleast : ∀ C u, P C → pf χ (D C) u ∈ P1BLK.parkBlock cs χ (D C) C u ∧
      ∀ s ∈ P1BLK.parkBlock cs χ (D C) C u, pf χ (D C) u ⊆ s) :
    ∃ A, Bl = {A} ∧ ∀ n, blockAct cs n A = A := by
  classical
  have hEmpty : (∅ : Face) ∈ K := (Finset.mem_filter.mp
    (hK.symm ▸ Finset.mem_singleton_self (∅ : Face))).1
  obtain ⟨C, u, hC, hu⟩ := hcov ∅ hEmpty
  let A := P1BLK.parkBlock cs χ (D C) C u
  have mem (C' u') (hC' : P C') (hs : (∅ : Face) ∈ P1BLK.parkBlock cs χ (D C') C' u') :
      P1BLK.parkBlock cs χ (D C') C' u' ∈ Bl := by
    have hzero : pf χ (D C') u' = ∅ := Finset.subset_empty.mp ((hleast C' u' hC').2 _ hs)
    rw [hBl]
    exact ⟨C', u', hC', rfl, (spanPts_le_iff _ _).2 (by simp [hzero])⟩
  have hA : A ∈ Bl := mem C u hC hu
  have heq : Bl = {A} := by
    ext b
    constructor
    · intro hmemBl
      obtain ⟨C', u', hC', rfl, hspanBound⟩ := (hBl b).1 hmemBl
      have hmin := (hleast C' u' hC').1
      have hmem : pf χ (D C') u' ∈ K.filter (fun S => ∀ v ∈ S, v.pt ∈ (⊥ : Submodule ℝ (B →₀ ℝ))) :=
        Finset.mem_filter.mpr ⟨hsub C' u' hC' hmin, (spanPts_le_iff _ _).1 hspanBound⟩
      rw [hK, Finset.mem_singleton] at hmem
      exact (hdis C' C u' u ∅ hC' hC (hmem ▸ hmin) hu).2
    · intro hb
      have e : b = A := hb
      exact e.symm ▸ hA
  refine ⟨A, heq, fun n => ?_⟩
  have hm : blockAct cs n A = P1BLK.parkBlock cs χ (D C) C (n * u) :=
    (HXP1BLKAux.actBlock χ (D C) C u n).symm
  have h0 : (∅ : Face) ∈ blockAct cs n A := by
    exact P1FCP.mem_image_any.mpr ⟨∅, hu, Finset.image_empty _⟩
  rw [hm] at h0 ⊢
  have hb := mem C (n * u) hC h0
  rw [heq] at hb
  exact hb

omit [Fintype B] in
private theorem onlyEmptyFace {K : Finset Face} (hs : SHL.Shellable K) (hd : dim K = -1) :
    K = {∅} := by
  classical
  have hc : IsComplex K := (SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hs).1
  apply Finset.Subset.antisymm
  · intro s hsK
    have hb := Finset.le_sup (f := Finset.card) hsK
    have hbi : (s.card : ℤ) ≤ ((K.sup Finset.card : ℕ) : ℤ) := by exact_mod_cast hb
    unfold F1.dim at hd
    exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (by omega))
  · exact Finset.singleton_subset_iff.2 hc.1

private theorem flatintAtBot (K : Finset Face) (Bl : Set Block) (hs : SHL.Shellable K)
    (hd : dim K = -1) (hb : ∃ A, Bl = {A} ∧ ∀ n, blockAct cs n A = A) :
    FLATINT cs (⊥ : Submodule ℝ (B →₀ ℝ)) K Bl := by
  classical
  constructor
  · exact homologyOfShelling K _ hs (by simpa using hd)
  obtain ⟨A, rfl, hfix⟩ := hb
  have hK := onlyEmptyFace hs hd
  subst K
  let K : Finset Face := {∅}
  let d : ℤ := (Module.finrank ℝ (⊥ : Submodule ℝ (B →₀ ℝ)) : ℤ) - 1
  have he : d = -1 := by simp [d]
  have hdim : dim K = d := hd.trans he.symm
  have : IsEmpty (faces K (d - 1)) := ⟨fun t => by
    have ht := (Finset.mem_filter.mp t.2).2
    omega⟩
  let t0 : faces K d := ⟨∅, by simp [K, faces, he]⟩
  let : Unique (faces K d) := ⟨⟨t0⟩, fun t =>
    Subtype.ext (Finset.mem_singleton.mp (Finset.mem_filter.mp t.2).1)⟩
  let cycles : LinearMap.ker (bd K d (d - 1)) ≃ₗ[ℤ] Chains K d :=
    { toFun := Subtype.val
      invFun := fun c => ⟨c, LinearMap.mem_ker.mpr (Subsingleton.elim _ _)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : Subsingleton ↥({A} : Set Block) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let ε : ↥(Finsupp.supported ℤ ℤ ({A} : Set Block)) ≃ₗ[ℤ] ℤ :=
    (Finsupp.supportedEquivFinsupp (R := ℤ) {A}).trans
      (Finsupp.uniqueLinearEquiv ℤ ℤ ⟨A, rfl⟩)
  let top : homology K d ≃ₗ[ℤ] LinearMap.ker (bd K d (d - 1)) :=
    hdim ▸ HXSPHHAux.topEquiv K
  refine ⟨top.trans (cycles.trans ((LinearEquiv.piUnique ℤ fun _ : faces K d => ℤ).trans ε.symm)), ?_⟩
  intro n hn s hs z z' f f' hz hf hf'
  have hdet : detY cs (⊥ : Submodule ℝ (B →₀ ℝ)) n hn = 1 :=
    LinearMap.det_eq_one_of_subsingleton _
  have hs1 : s = 1 := by exact_mod_cast hs.trans hdet
  have hzz : z' = z := by
    apply Subtype.ext
    rw [hz]
    funext t
    have ht : t = t0 := Subsingleton.elim _ _
    rw [ht]
    simp [actC, invSign, t0, K, faces]
  have hff : f' = f := by
    apply Subtype.ext
    rw [hf']
    calc
      Finsupp.mapDomain (blockAct cs n) (f : Block →₀ ℤ) = Finsupp.mapDomain id ↑f := by
        apply Finsupp.mapDomain_congr
        intro b hb
        have hsupport : (↑((f : Block →₀ ℤ).support) : Set Block) ⊆ {A} := f.2
        have h : b = A := hsupport (Finset.mem_coe.mpr hb)
        simpa only [h, id_eq] using hfix n
      _ = ↑f := Finsupp.mapDomain_id
  rwa [hzz, hff, hs1, one_smul]

end Blocks

section Invariance

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
variable (Y : Submodule ℝ (B →₀ ℝ)) (n : W)
variable (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y)

include hn

omit [DecidableEq B] in
theorem bd_actC_full (i j : ℤ) (c : Chains (cpfFlatF cs χ m Y) i) :
    bd (cpfFlatF cs χ m Y) i j (actC cs n (cpfFlatF cs χ m Y) i c) =
      actC cs n (cpfFlatF cs χ m Y) j (bd (cpfFlatF cs χ m Y) i j c) := by
  apply bd_actC cs n (cpfFlatF cs χ m Y)
  apply flatRelabel cs Y (cpfL cs χ m) n hn
  intro w s hs
  obtain ⟨f, z, hf, rfl⟩ := (HXP1BLKAux.memFull χ).1 hs
  exact (HXP1BLKAux.memFull χ).2 ⟨f, w * z, hf, P1FCP.pf_mul cs χ f w z⟩

omit [DecidableEq B] in
theorem bd_actC_positive (i j : ℤ) (c : Chains (cpfFlatP cs χ m Y) i) :
    bd (cpfFlatP cs χ m Y) i j (actC cs n (cpfFlatP cs χ m Y) i c) =
      actC cs n (cpfFlatP cs χ m Y) j (bd (cpfFlatP cs χ m Y) i j c) := by
  apply bd_actC cs n (cpfFlatP cs χ m Y)
  apply flatRelabel cs Y (P1T51B.cpfPos cs χ m) n hn
  intro w s hs
  obtain ⟨f, z, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hs
  exact (HXP1T51BAux.mem_cpfPos_iff χ).2 ⟨f, w * z, hf, hp, P1FCP.pf_mul cs χ f w z⟩

omit [DecidableEq B] in
private theorem actSpanLe (f : Finset ((B →₀ ℝ) × ℕ)) (u : W)
    (h : spanPts (pf χ f u) ≤ Y) : spanPts (pf χ f (n * u)) ≤ Y := by
  classical
  apply (spanPts_le_iff _ _).2
  intro v hv
  rw [P1FCP.pf_mul cs χ f n u] at hv
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hv
  exact hn _ ((spanPts_le_iff _ _).1 h a ha)

omit [DecidableEq B] in
theorem blockAct_mem_full (ρ : (B →₀ ℝ) × ℕ → ℕ) (A : Finset (Finset (FussVtx B)))
    (hA : A ∈ blkF cs χ m ρ (· ≤ Y)) :
    blockAct cs n A ∈ blkF cs χ m ρ (· ≤ Y) := by
  obtain ⟨C, u, hC, rfl, hs⟩ := hA
  exact ⟨C, n * u, hC, (HXP1BLKAux.actBlock χ _ _ u n).symm, actSpanLe cs χ Y n hn _ u hs⟩

omit [DecidableEq B] in
theorem blockAct_mem_positive (ρ : (B →₀ ℝ) × ℕ → ℕ) (A : Finset (Finset (FussVtx B)))
    (hA : A ∈ blkP cs χ m ρ (· ≤ Y)) :
    blockAct cs n A ∈ blkP cs χ m ρ (· ≤ Y) := by
  obtain ⟨C, u, hC, rfl, hs⟩ := hA
  exact ⟨C, n * u, hC, (HXP1BLKAux.actBlock χ _ _ u n).symm, actSpanLe cs χ Y n hn _ u hs⟩

end Invariance

section TwistedBasis

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

/-- `actC` as a `ℤ`-linear map on the chains of one degree. -/
private noncomputable def actCL (n : W) (K : Finset Face) (k : ℤ) : Chains K k →ₗ[ℤ] Chains K k where
  toFun := actC cs n K k
  map_add' c c' := by
    funext t
    change actC cs n K k (c + c') t = actC cs n K k c t + actC cs n K k c' t
    simp only [actC]
    split_ifs with h
    · simp only [Pi.add_apply]
      ring
    · simp
  map_smul' a c := by
    funext t
    change actC cs n K k (a • c) t = a • actC cs n K k c t
    simp only [actC]
    split_ifs with h
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp

private theorem actCL_apply (n : W) (K : Finset Face) (k : ℤ) (c : Chains K k) :
    actCL cs n K k c = actC cs n K k c := rfl

private theorem coe_supportedEquiv_symm (Bl : Set Block) (b : ↥Bl →₀ ℤ) :
    (((Finsupp.supportedEquivFinsupp (R := ℤ) (M := ℤ) Bl).symm b : ↥(Finsupp.supported ℤ ℤ Bl)) :
      Block →₀ ℤ) = Finsupp.mapDomain Subtype.val b := by
  classical
  rw [Finsupp.supportedEquivFinsupp_symm_apply_coe, Finsupp.extendDomain_eq_embDomain_subtype,
    Finsupp.embDomain_eq_mapDomain]
  try rfl

private theorem facesAbove_empty (K : Finset Face) (d : ℤ) (hd : F1.dim K = d) :
    IsEmpty (faces K (d + 1)) := by
  refine ⟨fun t => ?_⟩
  have ht := Finset.mem_filter.mp t.2
  have hle := Finset.le_sup (f := Finset.card) ht.1
  have hle' : (t.1.card : ℤ) ≤ ((K.sup Finset.card : ℕ) : ℤ) := by exact_mod_cast hle
  unfold F1.dim at hd
  omega

/-- With no faces above degree `d`, the homology in degree `d` is the group of `d`-cycles. -/
private noncomputable def topCycles (K : Finset Face) (d : ℤ) (hd : F1.dim K = d) :
    homology K d ≃ₗ[ℤ] LinearMap.ker (bd K d (d - 1)) :=
  Submodule.quotEquivOfEqBot _ (by
    haveI : IsEmpty (faces K (d + 1)) := facesAbove_empty K d hd
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_range] at hx
    obtain ⟨c, hc⟩ := hx
    have hc0 : c = 0 := funext fun t => isEmptyElim t
    have hx0 : ((LinearMap.ker (bd K d (d - 1))).subtype x : Chains K d) = 0 := by
      rw [← hc, hc0, map_zero]
    rw [Submodule.mem_bot]
    exact Subtype.ext hx0)

private theorem topCycles_mk (K : Finset Face) (d : ℤ) (hd : F1.dim K = d)
    (z : LinearMap.ker (bd K d (d - 1))) :
    topCycles K d hd (Submodule.Quotient.mk z) = z := rfl

/-- A twisted block basis of the top cycles: a family `ζ` of `d`-cycles indexed by the blocks `Bl`, a basis over `ℤ`,
with `n · ζ_A = det_Y(n) ζ_{nA}` for every `n` in the stabiliser of `Y`. -/
private def TwBasis (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset Face) (Bl : Set Block) (d : ℤ)
    (hmem : ∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ A ∈ Bl, blockAct cs n A ∈ Bl) : Prop :=
  ∃ ζ : ↥Bl → Chains K d, (∀ A, bd K d (d - 1) (ζ A) = 0) ∧
    (∀ z : Chains K d, bd K d (d - 1) z = 0 → ∃ a : ↥Bl →₀ ℤ, Finsupp.linearCombination ℤ ζ a = z) ∧
    (∀ a : ↥Bl →₀ ℤ, Finsupp.linearCombination ℤ ζ a = 0 → a = 0) ∧
    ∀ (n : W) (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) (s : ℤ),
      (s : ℝ) = detY cs Y n hn → ∀ A : ↥Bl,
        actC cs n K d (ζ A) = s • ζ ⟨blockAct cs n A, hmem n hn A A.2⟩

private theorem twoOfBasis (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset Face) (Bl : Set Block) (d : ℤ)
    (hd : F1.dim K = d)
    (hmem : ∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ A ∈ Bl, blockAct cs n A ∈ Bl)
    (hB : TwBasis cs Y K Bl d hmem) :
    ∃ Θ : homology K d ≃ₗ[ℤ] ↥(Finsupp.supported ℤ ℤ Bl),
      ∀ (n : W) (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) (s : ℤ),
        (s : ℝ) = detY cs Y n hn →
        ∀ (z z' : LinearMap.ker (bd K d (d - 1))) (f f' : ↥(Finsupp.supported ℤ ℤ Bl)),
          (z' : Chains K d) = actC cs n K d (z : Chains K d) →
          Θ (Submodule.Quotient.mk z) = f →
          (f' : Block →₀ ℤ) = Finsupp.mapDomain (blockAct cs n) (f : Block →₀ ℤ) →
          Θ (Submodule.Quotient.mk z') = s • f' := by
  obtain ⟨ζ, hcyc, hspan, hind, hlaw⟩ := hB
  have hker : ∀ b : ↥Bl →₀ ℤ, Finsupp.linearCombination ℤ ζ b ∈ LinearMap.ker (bd K d (d - 1)) := by
    intro b
    refine Finsupp.induction_linear b ?_ ?_ ?_
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro p q hp hq
      rw [map_add]
      exact add_mem hp hq
    · intro A c
      rw [Finsupp.linearCombination_single]
      exact Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr (hcyc A))
  let T : (↥Bl →₀ ℤ) →ₗ[ℤ] LinearMap.ker (bd K d (d - 1)) :=
    LinearMap.codRestrict _ (Finsupp.linearCombination ℤ ζ) hker
  have hT : Function.Bijective T := by
    constructor
    · intro a b hab
      have h : Finsupp.linearCombination ℤ ζ a = Finsupp.linearCombination ℤ ζ b := congrArg Subtype.val hab
      have h0 := hind (a - b) (by rw [map_sub, h, sub_self])
      exact sub_eq_zero.mp h0
    · intro z
      obtain ⟨a, ha⟩ := hspan z (LinearMap.mem_ker.mp z.2)
      exact ⟨a, Subtype.ext ha⟩
  let E := LinearEquiv.ofBijective T hT
  let S := (Finsupp.supportedEquivFinsupp (R := ℤ) (M := ℤ) Bl).symm
  refine ⟨(topCycles K d hd).trans (E.symm.trans S), ?_⟩
  intro n hn s hs z z' f f' hz hf hf'
  let bA : ↥Bl → ↥Bl := fun A => ⟨blockAct cs n A, hmem n hn A A.2⟩
  have key : ∀ b : ↥Bl →₀ ℤ, actCL cs n K d (Finsupp.linearCombination ℤ ζ b) =
      s • Finsupp.linearCombination ℤ (ζ ∘ bA) b := by
    intro b
    refine Finsupp.induction_linear b ?_ ?_ ?_
    · simp
    · intro p q hp hq
      rw [map_add, map_add, hp, hq, map_add, smul_add]
    · intro A c
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul, actCL_apply,
        hlaw n hn s hs A]
      exact smul_comm c s _
  have hEa : (E (E.symm z) : Chains K d) = Finsupp.linearCombination ℤ ζ (E.symm z) := rfl
  have hz' : z' = E (s • Finsupp.mapDomain bA (E.symm z)) := by
    apply Subtype.ext
    rw [hz]
    have h1 : (z : Chains K d) = Finsupp.linearCombination ℤ ζ (E.symm z) := by
      rw [← hEa, LinearEquiv.apply_symm_apply]
    have h2 : ((E (s • Finsupp.mapDomain bA (E.symm z)) : LinearMap.ker (bd K d (d - 1))) : Chains K d) =
        Finsupp.linearCombination ℤ ζ (s • Finsupp.mapDomain bA (E.symm z)) := rfl
    rw [h2, map_smul, Finsupp.linearCombination_mapDomain, h1, ← actCL_apply, key]
  have hfz : f = S (E.symm z) := by
    rw [← hf]
    rfl
  rw [hz']
  have h3 : ((topCycles K d hd).trans (E.symm.trans S))
      (Submodule.Quotient.mk (E (s • Finsupp.mapDomain bA (E.symm z)))) =
      S (s • Finsupp.mapDomain bA (E.symm z)) := by
    simp only [LinearEquiv.trans_apply, topCycles_mk, LinearEquiv.symm_apply_apply]
  rw [h3, map_smul]
  congr 1
  apply Subtype.ext
  rw [hf', hfz]
  change (((Finsupp.supportedEquivFinsupp (R := ℤ) (M := ℤ) Bl).symm (Finsupp.mapDomain bA (E.symm z)) :
      ↥(Finsupp.supported ℤ ℤ Bl)) : Block →₀ ℤ) =
    Finsupp.mapDomain (blockAct cs n) (((Finsupp.supportedEquivFinsupp (R := ℤ) (M := ℤ) Bl).symm (E.symm z) :
      ↥(Finsupp.supported ℤ ℤ Bl)) : Block →₀ ℤ)
  rw [coe_supportedEquiv_symm, coe_supportedEquiv_symm, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  try rfl

end TwistedBasis

section MinTrick

variable {ι C G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup C] [Group G]

/-- A filtered twisted permutation lattice: the data of the minimum trick. `N` is a finite subgroup (given as a finset),
`ρ` its action on `C`, `act` its action on the index set `ι` (the blocks), `eps` a sign character, `cyc` the lattice,
`stg` the stage of an index, `Lt k` the elements supported on the stages `< k`, `coord A` the coordinate of the
index `A` on its own stage. -/
private structure FTP (N : Finset G) (ρ : G → C →+ C) (act : G → ι → ι) (eps : G → ℤ)
    (cyc : AddSubgroup C) (stg : ι → ℕ) (Lt : ℕ → AddSubgroup C) (coord : ι → C →+ ℤ) : Prop where
  one_mem : (1 : G) ∈ N
  mul_mem : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N
  inv_mem : ∀ a ∈ N, a⁻¹ ∈ N
  ρ_mul : ∀ a ∈ N, ∀ b ∈ N, ∀ c, ρ (a * b) c = ρ a (ρ b c)
  act_mul : ∀ a ∈ N, ∀ b ∈ N, ∀ A, act (a * b) A = act a (act b A)
  act_one : ∀ A, act 1 A = A
  eps_mul : ∀ a ∈ N, ∀ b ∈ N, eps (a * b) = eps a * eps b
  eps_sq : ∀ a ∈ N, eps a * eps a = 1
  ρ_cyc : ∀ a ∈ N, ∀ c ∈ cyc, ρ a c ∈ cyc
  stg_act : ∀ a ∈ N, ∀ A, stg (act a A) = stg A
  Lt_mono : Monotone Lt
  Lt_zero : ∀ c ∈ Lt 0, c = 0
  ρ_Lt : ∀ a ∈ N, ∀ k, ∀ c ∈ Lt k, ρ a c ∈ Lt k
  top : ∃ K0, (∀ A, stg A < K0) ∧ ∀ c ∈ cyc, c ∈ Lt K0
  coord_low : ∀ A, ∀ c ∈ Lt (stg A), coord A c = 0
  detect : ∀ k, ∀ z ∈ cyc, z ∈ Lt (k + 1) → (∀ A, stg A = k → coord A z = 0) → z ∈ Lt k
  lift : ∀ A, ∃ x ∈ cyc, x ∈ Lt (stg A + 1) ∧
    ∀ A', stg A' = stg A → coord A' x = if A' = A then 1 else 0
  equiv : ∀ a ∈ N, ∀ k, ∀ z ∈ cyc, z ∈ Lt (k + 1) → ∀ A, stg A = k →
    coord (act a A) (ρ a z) = eps a * coord A z

/-- Stage `k` of the construction: the family `ζ` is right on every index of stage `< k`. -/
private def Stage (N : Finset G) (ρ : G → C →+ C) (act : G → ι → ι) (eps : G → ℤ)
    (cyc : AddSubgroup C) (stg : ι → ℕ) (Lt : ℕ → AddSubgroup C) (coord : ι → C →+ ℤ) (k : ℕ)
    (ζ : ι → C) : Prop :=
  (∀ A, stg A < k → ζ A ∈ cyc ∧ ζ A ∈ Lt (stg A + 1) ∧
      (∀ A', stg A' = stg A → coord A' (ζ A) = if A' = A then 1 else 0) ∧
      ∀ a ∈ N, ρ a (ζ A) = eps a • ζ (act a A)) ∧
  (∀ z ∈ cyc, z ∈ Lt k → ∃ c : ι → ℤ, z = ∑ A ∈ Finset.univ.filter (fun A => stg A < k), c A • ζ A) ∧
  (∀ c : ι → ℤ, ∑ A ∈ Finset.univ.filter (fun A => stg A < k), c A • ζ A = 0 → ∀ A, stg A < k → c A = 0)

private theorem stage_zero {N : Finset G} {ρ : G → C →+ C} {act : G → ι → ι} {eps : G → ℤ}
    {cyc : AddSubgroup C} {stg : ι → ℕ} {Lt : ℕ → AddSubgroup C} {coord : ι → C →+ ℤ}
    (h : FTP N ρ act eps cyc stg Lt coord) : Stage N ρ act eps cyc stg Lt coord 0 (fun _ => 0) := by
  refine ⟨fun A hA => absurd hA (Nat.not_lt_zero _), fun z _ hz => ⟨0, ?_⟩,
    fun c _ A hA => absurd hA (Nat.not_lt_zero _)⟩
  rw [h.Lt_zero z hz]
  simp

set_option maxHeartbeats 1000000 in
private theorem stage_succ {N : Finset G} {ρ : G → C →+ C} {act : G → ι → ι} {eps : G → ℤ}
    {cyc : AddSubgroup C} {stg : ι → ℕ} {Lt : ℕ → AddSubgroup C} {coord : ι → C →+ ℤ}
    (h : FTP N ρ act eps cyc stg Lt coord) (k : ℕ) (ζ : ι → C)
    (hk : Stage N ρ act eps cyc stg Lt coord k ζ) :
    ∃ ζ' : ι → C, Stage N ρ act eps cyc stg Lt coord (k + 1) ζ' := by
  classical
  obtain ⟨hold, hspan, huniq⟩ := hk
  set S := Finset.univ.filter (fun A : ι => stg A < k) with hS
  have memS : ∀ j, j ∈ S ↔ stg j < k := fun j => by simp [hS]
  have hne : N.Nonempty := ⟨1, h.one_mem⟩
  have act_inv_act : ∀ a ∈ N, ∀ A, act a⁻¹ (act a A) = A := fun a ha A => by
    rw [← h.act_mul _ (h.inv_mem a ha) a ha, inv_mul_cancel, h.act_one]
  have act_act_inv : ∀ a ∈ N, ∀ A, act a (act a⁻¹ A) = A := fun a ha A => by
    rw [← h.act_mul a ha _ (h.inv_mem a ha), mul_inv_cancel, h.act_one]
  -- reindexing a sum over the indices of stage `< k`
  have reidx : ∀ a ∈ N, ∀ F : ι → C, ∑ j ∈ S, F (act a j) = ∑ j ∈ S, F j := by
    intro a ha F
    refine Finset.sum_nbij' (act a) (act a⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [memS] at hj ⊢
      rwa [h.stg_act a ha]
    · intro j hj
      rw [memS] at hj ⊢
      rwa [h.stg_act _ (h.inv_mem a ha)]
    · intro j _
      exact act_inv_act a ha j
    · intro j _
      exact act_act_inv a ha j
    · intro j _
      rfl
  -- uniqueness of the coefficients on the earlier family
  have uniq2 : ∀ c c' : ι → ℤ, ∑ j ∈ S, c j • ζ j = ∑ j ∈ S, c' j • ζ j →
      ∀ j, stg j < k → c j = c' j := by
    intro c c' he j hj
    have h0 := huniq (c - c') (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, he, sub_self]) j hj
    simpa only [Pi.sub_apply, sub_eq_zero] using h0
  -- the lifts of the stage-`k` coordinates
  choose x hxcyc hxLt hxcoord using h.lift
  have hxLt' : ∀ B, stg B = k → x B ∈ Lt (k + 1) := fun B hB => hB ▸ hxLt B
  -- the defect of the lifts lies in the earlier stages
  have hy : ∀ B, stg B = k → ∀ g ∈ N, eps g • ρ g (x B) - x (act g B) ∈ cyc ∧
      eps g • ρ g (x B) - x (act g B) ∈ Lt k := by
    intro B hB g hg
    have hgi := h.inv_mem g hg
    have hc : eps g • ρ g (x B) - x (act g B) ∈ cyc :=
      sub_mem (AddSubgroup.zsmul_mem _ (h.ρ_cyc g hg _ (hxcyc B)) _) (hxcyc _)
    refine ⟨hc, h.detect k _ hc ?_ ?_⟩
    · exact sub_mem (AddSubgroup.zsmul_mem _ (h.ρ_Lt g hg _ _ (hxLt' B hB)) _)
        (hxLt' _ (by rw [h.stg_act g hg, hB]))
    · intro A' hA'
      have hst : stg (act g⁻¹ A') = k := by rw [h.stg_act _ hgi, hA']
      have e2 := h.equiv g hg k (x B) (hxcyc B) (hxLt' B hB) (act g⁻¹ A') hst
      rw [act_act_inv g hg] at e2
      rw [map_sub, map_zsmul, smul_eq_mul, e2, hxcoord B (act g⁻¹ A') (by rw [hst, hB]),
        hxcoord (act g B) A' (by rw [h.stg_act g hg, hA', hB])]
      by_cases h2 : A' = act g B
      · have h3 : act g⁻¹ A' = B := by rw [h2, act_inv_act g hg]
        rw [if_pos h3, if_pos h2, ← mul_assoc, h.eps_sq g hg]
        ring
      · have h3 : act g⁻¹ A' ≠ B := fun h3 => h2 (by rw [← h3, act_act_inv g hg])
        rw [if_neg h3, if_neg h2]
        ring
  have hY : ∀ B g, ∃ c : ι → ℤ, stg B = k → g ∈ N →
      eps g • ρ g (x B) - x (act g B) = ∑ j ∈ S, c j • ζ j := by
    intro B g
    by_cases hB : stg B = k
    · by_cases hg : g ∈ N
      · obtain ⟨c, hc⟩ := hspan _ (hy B hB g hg).1 (hy B hB g hg).2
        exact ⟨c, fun _ _ => hc⟩
      · exact ⟨0, fun _ h' => absurd h' hg⟩
    · exact ⟨0, fun h' => absurd h' hB⟩
  choose Ycoef hYcoef using hY
  -- transport of a combination of the earlier family
  have transp : ∀ a ∈ N, ∀ c : ι → ℤ,
      eps a • ρ a (∑ j ∈ S, c j • ζ j) = ∑ j ∈ S, c (act a⁻¹ j) • ζ j := by
    intro a ha c
    rw [map_sum, Finset.smul_sum]
    have hre := reidx a ha (fun j => c (act a⁻¹ j) • ζ j)
    simp only [act_inv_act a ha] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_zsmul, (hold j ((memS j).mp hj)).2.2.2 a ha, smul_smul, smul_smul,
      show eps a * c j * eps a = c j by rw [mul_comm (eps a) (c j), mul_assoc, h.eps_sq a ha, mul_one]]
  -- the cocycle identity of the coefficients
  have cocyc : ∀ B, stg B = k → ∀ a ∈ N, ∀ g ∈ N, ∀ j, stg j < k →
      Ycoef B (a * g) j = Ycoef B g (act a⁻¹ j) + Ycoef (act g B) a j := by
    intro B hB a ha g hg
    have hgB : stg (act g B) = k := by rw [h.stg_act g hg, hB]
    apply uniq2
    rw [← hYcoef B (a * g) hB (h.mul_mem a ha g hg)]
    simp only [add_smul, Finset.sum_add_distrib]
    rw [← transp a ha (Ycoef B g), ← hYcoef B g hB hg, ← hYcoef (act g B) a hgB ha,
      h.ρ_mul a ha g hg, h.eps_mul a ha g hg, h.act_mul a ha g hg, map_sub, map_zsmul, smul_sub,
      smul_smul]
    abel
  -- the coordinatewise minimum
  let P : ι → ι → ℤ := fun A j => N.inf' hne (fun g => Ycoef (act g⁻¹ A) g j)
  have Pshift : ∀ A, stg A = k → ∀ a ∈ N, ∀ j, stg j < k →
      P (act a A) j = Ycoef A a j + P A (act a⁻¹ j) := by
    intro A hA a ha j hj
    have hai := h.inv_mem a ha
    have step : ∀ g' ∈ N, Ycoef (act (a * g')⁻¹ (act a A)) (a * g') j =
        Ycoef A a j + Ycoef (act g'⁻¹ A) g' (act a⁻¹ j) := by
      intro g' hg'
      have hgi := h.inv_mem g' hg'
      have e : act (a * g')⁻¹ (act a A) = act g'⁻¹ A := by
        rw [mul_inv_rev, h.act_mul _ hgi _ hai, act_inv_act a ha]
      rw [e, cocyc (act g'⁻¹ A) (by rw [h.stg_act _ hgi, hA]) a ha g' hg' j hj, act_act_inv g' hg',
        add_comm]
    apply le_antisymm
    · obtain ⟨g0, hg0, he⟩ := Finset.exists_mem_eq_inf' hne
        (fun g' => Ycoef (act g'⁻¹ A) g' (act a⁻¹ j))
      change N.inf' hne (fun g => Ycoef (act g⁻¹ (act a A)) g j) ≤
        Ycoef A a j + N.inf' hne (fun g' => Ycoef (act g'⁻¹ A) g' (act a⁻¹ j))
      rw [he, ← step g0 hg0]
      exact Finset.inf'_le _ (h.mul_mem a ha g0 hg0)
    · change Ycoef A a j + N.inf' hne (fun g' => Ycoef (act g'⁻¹ A) g' (act a⁻¹ j)) ≤
        N.inf' hne (fun g => Ycoef (act g⁻¹ (act a A)) g j)
      refine Finset.le_inf' hne _ fun g hg => ?_
      have hg' : a⁻¹ * g ∈ N := h.mul_mem _ hai g hg
      have hst := step (a⁻¹ * g) hg'
      rw [mul_inv_cancel_left] at hst
      rw [hst]
      exact add_le_add le_rfl (Finset.inf'_le (fun g' => Ycoef (act g'⁻¹ A) g' (act a⁻¹ j)) hg')
  -- the new family
  let ζ' : ι → C := fun A => if stg A < k then ζ A else x A + ∑ j ∈ S, P A j • ζ j
  have ζ'_old : ∀ A, stg A < k → ζ' A = ζ A := fun A hA => if_pos hA
  have ζ'_new : ∀ A, ¬ stg A < k → ζ' A = x A + ∑ j ∈ S, P A j • ζ j := fun A hA => if_neg hA
  have sumS_old : ∀ c : ι → ℤ, ∑ j ∈ S, c j • ζ' j = ∑ j ∈ S, c j • ζ j :=
    fun c => Finset.sum_congr rfl fun j hj => by rw [ζ'_old j ((memS j).mp hj)]
  have sumS_mem : ∀ c : ι → ℤ, ∑ j ∈ S, c j • ζ j ∈ Lt k ∧ ∑ j ∈ S, c j • ζ j ∈ cyc := by
    intro c
    constructor
    · refine AddSubgroup.sum_mem _ fun j hj => AddSubgroup.zsmul_mem _ ?_ _
      have hj' := (memS j).mp hj
      exact h.Lt_mono (show stg j + 1 ≤ k by omega) (hold j hj').2.1
    · exact AddSubgroup.sum_mem _ fun j hj => AddSubgroup.zsmul_mem _ (hold j ((memS j).mp hj)).1 _
  have hnew : ∀ A, stg A < k + 1 → ζ' A ∈ cyc ∧ ζ' A ∈ Lt (stg A + 1) ∧
      (∀ A', stg A' = stg A → coord A' (ζ' A) = if A' = A then 1 else 0) ∧
      ∀ a ∈ N, ρ a (ζ' A) = eps a • ζ' (act a A) := by
    intro A hA1
    by_cases hAk : stg A < k
    · rw [ζ'_old A hAk]
      obtain ⟨h1, h2, h3, h4⟩ := hold A hAk
      refine ⟨h1, h2, h3, fun a ha => ?_⟩
      rw [h4 a ha, ζ'_old _ (by rwa [h.stg_act a ha])]
    · have hA' : stg A = k := by omega
      obtain ⟨hm1, hm2⟩ := sumS_mem (P A)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ζ'_new A hAk]
        exact add_mem (hxcyc A) hm2
      · rw [ζ'_new A hAk]
        exact add_mem (hxLt A) (h.Lt_mono (show k ≤ stg A + 1 by omega) hm1)
      · intro A' hA''
        rw [ζ'_new A hAk, map_add, hxcoord A A' hA'',
          h.coord_low A' _ (by rw [hA'', hA']; exact hm1), add_zero]
      · intro a ha
        have haA : ¬ stg (act a A) < k := by rwa [h.stg_act a ha]
        rw [ζ'_new A hAk, ζ'_new _ haA, map_add, map_sum]
        have hyA := hYcoef A a hA' ha
        have hx : ρ a (x A) = eps a • (x (act a A) + ∑ j ∈ S, Ycoef A a j • ζ j) := by
          rw [← hyA, smul_add, smul_sub, smul_smul, h.eps_sq a ha, one_smul]
          abel
        have hsum : ∑ j ∈ S, ρ a (P A j • ζ j) = eps a • ∑ j ∈ S, P A (act a⁻¹ j) • ζ j := by
          rw [← transp a ha (P A), smul_smul, h.eps_sq a ha, one_smul, map_sum]
        rw [hx, hsum, ← smul_add, add_assoc, ← Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← add_smul, Pshift A hA' a ha j ((memS j).mp hj)]
  -- splitting the sum over the stages `< k + 1`
  have split : ∀ F : ι → C, ∑ A ∈ Finset.univ.filter (fun A => stg A < k + 1), F A =
      ∑ A ∈ S, F A + ∑ A ∈ Finset.univ.filter (fun A => stg A = k), F A := by
    intro F
    rw [← Finset.sum_union]
    · congr 1
      ext A
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    · rw [Finset.disjoint_left]
      intro A h1 h2
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  have memT : ∀ A, A ∈ Finset.univ.filter (fun A => stg A = k) ↔ stg A = k := fun A => by simp
  refine ⟨ζ', hnew, ?_, ?_⟩
  · intro z hz hzLt
    set z' := z - ∑ A ∈ Finset.univ.filter (fun A => stg A = k), coord A z • ζ' A with hz'
    have hz'cyc : z' ∈ cyc := sub_mem hz (AddSubgroup.sum_mem _ fun A hA =>
      AddSubgroup.zsmul_mem _ (hnew A (by rw [(memT A).mp hA]; omega)).1 _)
    have hz'Lt : z' ∈ Lt (k + 1) := sub_mem hzLt (AddSubgroup.sum_mem _ fun A hA =>
      AddSubgroup.zsmul_mem _ (by
        have h2 := (hnew A (by rw [(memT A).mp hA]; omega)).2.1
        rwa [(memT A).mp hA] at h2) _)
    have hz'coord : ∀ A', stg A' = k → coord A' z' = 0 := by
      intro A' hA'
      have e1 : ∑ A ∈ Finset.univ.filter (fun A => stg A = k), coord A z * coord A' (ζ' A) =
          coord A' z := by
        rw [Finset.sum_eq_single A']
        · rw [(hnew A' (by omega)).2.2.1 A' rfl, if_pos rfl, mul_one]
        · intro B hB hne'
          rw [(hnew B (by rw [(memT B).mp hB]; omega)).2.2.1 A' (by rw [hA', (memT B).mp hB]),
            if_neg (Ne.symm hne'), mul_zero]
        · intro hn
          exact absurd ((memT A').mpr hA') hn
      rw [hz', map_sub, map_sum]
      simp only [map_zsmul, smul_eq_mul]
      rw [e1, sub_self]
    obtain ⟨c, hc⟩ := hspan z' hz'cyc (h.detect k z' hz'cyc hz'Lt hz'coord)
    refine ⟨fun A => if stg A < k then c A else coord A z, ?_⟩
    rw [split]
    have e1 : ∑ A ∈ S, (if stg A < k then c A else coord A z) • ζ' A = ∑ A ∈ S, c A • ζ A := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have hA' := (memS A).mp hA
      rw [if_pos hA', ζ'_old A hA']
    have e2 : ∑ A ∈ Finset.univ.filter (fun A => stg A = k),
        (if stg A < k then c A else coord A z) • ζ' A =
        ∑ A ∈ Finset.univ.filter (fun A => stg A = k), coord A z • ζ' A := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have hA' := (memT A).mp hA
      rw [if_neg (show ¬ stg A < k by omega)]
    rw [e1, e2, ← hc, hz', sub_add_cancel]
  · intro c hc A hA
    rw [split] at hc
    have hk_zero : ∀ A', stg A' = k → c A' = 0 := by
      intro A' hA'
      have hcA := congrArg (coord A') hc
      rw [map_add, map_sum, map_sum, map_zero] at hcA
      simp only [map_zsmul, smul_eq_mul] at hcA
      have e0 : ∑ B ∈ S, c B * coord A' (ζ' B) = 0 := Finset.sum_eq_zero fun B hB => by
        have hB' := (memS B).mp hB
        rw [ζ'_old B hB', h.coord_low A' _ (h.Lt_mono (show stg B + 1 ≤ stg A' by omega)
          (hold B hB').2.1), mul_zero]
      have e1 : ∑ B ∈ Finset.univ.filter (fun A => stg A = k), c B * coord A' (ζ' B) = c A' := by
        rw [Finset.sum_eq_single A']
        · rw [(hnew A' (by omega)).2.2.1 A' rfl, if_pos rfl, mul_one]
        · intro B hB hne'
          rw [(hnew B (by rw [(memT B).mp hB]; omega)).2.2.1 A' (by rw [hA', (memT B).mp hB]),
            if_neg (Ne.symm hne'), mul_zero]
        · intro hn
          exact absurd ((memT A').mpr hA') hn
      rw [e0, e1, zero_add] at hcA
      exact hcA
    by_cases hAk : stg A < k
    · have e : ∑ B ∈ Finset.univ.filter (fun A => stg A = k), c B • ζ' B = 0 :=
        Finset.sum_eq_zero fun B hB => by rw [hk_zero B ((memT B).mp hB), zero_smul]
      rw [e, add_zero, sumS_old] at hc
      exact huniq c hc A hAk
    · exact hk_zero A (by omega)

/-- The minimum trick: a filtered twisted permutation lattice has a twisted permutation basis. -/
private theorem minTrick {N : Finset G} {ρ : G → C →+ C} {act : G → ι → ι} {eps : G → ℤ}
    {cyc : AddSubgroup C} {stg : ι → ℕ} {Lt : ℕ → AddSubgroup C} {coord : ι → C →+ ℤ}
    (h : FTP N ρ act eps cyc stg Lt coord) :
    ∃ ζ : ι → C, (∀ A, ζ A ∈ cyc) ∧ (∀ z ∈ cyc, ∃ c : ι → ℤ, z = ∑ A, c A • ζ A) ∧
      (∀ c : ι → ℤ, ∑ A, c A • ζ A = 0 → c = 0) ∧ ∀ a ∈ N, ∀ A, ρ a (ζ A) = eps a • ζ (act a A) := by
  classical
  obtain ⟨K0, hK0, hcycK0⟩ := h.top
  have hall : ∀ k, ∃ ζ, Stage N ρ act eps cyc stg Lt coord k ζ := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0, stage_zero h⟩
    | succ k ih =>
      obtain ⟨ζ, hζ⟩ := ih
      exact stage_succ h k ζ hζ
  obtain ⟨ζ, h1, h2, h3⟩ := hall K0
  have hfilt : Finset.univ.filter (fun A => stg A < K0) = Finset.univ := by
    ext A
    simp [hK0 A]
  rw [hfilt] at h2 h3
  exact ⟨ζ, fun A => (h1 A (hK0 A)).1, fun z hz => h2 z hz (hcycK0 z hz),
    fun c hc => funext fun A => h3 c hc A (hK0 A), fun a ha A => (h1 A (hK0 A)).2.2.2 a ha⟩

end MinTrick

section Glue

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

private theorem actVtx_mul (a b : W) (x : FussVtx B) :
    P1BLK.actVtx cs (a * b) x = P1BLK.actVtx cs a (P1BLK.actVtx cs b x) := by
  simp only [P1BLK.actVtx, geometricRepresentation_mul_apply]

private theorem actVtx_one (x : FussVtx B) : P1BLK.actVtx cs 1 x = x := by
  rcases x with ⟨a, i, p⟩
  simp only [P1BLK.actVtx, geometricRepresentation_one_apply]

private theorem sign_sq' (s : Face) (v : FussVtx B) : F1.sign s v * F1.sign s v = 1 := by
  unfold F1.sign
  rw [← mul_pow]
  norm_num

private theorem relSign_insert' (e : FussVtx B ≃ FussVtx B) (t : Face) (v : FussVtx B) (hv : v ∉ t) :
    F4.RelChain.relSign e (insert v t) =
      F1.sign (insert v t) v * F4.RelChain.relSign e t * F1.sign ((insert v t).map e.toEmbedding) (e v) := by
  have h := F4.RelChain.relSign_sign e (insert v t) v (Finset.mem_insert_self v t)
  rw [Finset.erase_insert hv] at h
  have hsq := sign_sq' ((insert v t).map e.toEmbedding) (e v)
  calc F4.RelChain.relSign e (insert v t)
      = F4.RelChain.relSign e (insert v t) * (F1.sign ((insert v t).map e.toEmbedding) (e v) *
          F1.sign ((insert v t).map e.toEmbedding) (e v)) := by rw [hsq, mul_one]
    _ = (F4.RelChain.relSign e (insert v t) * F1.sign ((insert v t).map e.toEmbedding) (e v)) *
          F1.sign ((insert v t).map e.toEmbedding) (e v) := by ring
    _ = _ := by rw [h]

/-- The orientation sign of a relabelling is a cocycle. -/
private theorem relSign_trans' (e e' : FussVtx B ≃ FussVtx B) (s : Face) :
    F4.RelChain.relSign (e.trans e') s =
      F4.RelChain.relSign e' (s.map e.toEmbedding) * F4.RelChain.relSign e s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F4.RelChain.relSign]
  | @insert v t hv ih =>
    have hv' : e v ∉ t.map e.toEmbedding := by
      rw [Finset.mem_map_equiv]
      simpa using hv
    have hmap : (insert v t).map e.toEmbedding = insert (e v) (t.map e.toEmbedding) := by
      rw [Finset.map_insert]
      try rfl
    have hmap2 : (insert (e v) (t.map e.toEmbedding)).map e'.toEmbedding =
        (insert v t).map (e.trans e').toEmbedding := by
      rw [← hmap, Finset.map_map]
      try rfl
    rw [relSign_insert' (e.trans e') t v hv, relSign_insert' e t v hv, hmap,
      relSign_insert' e' (t.map e.toEmbedding) (e v) hv', ih, hmap2]
    have hsq := sign_sq' (insert (e v) (t.map e.toEmbedding)) (e v)
    have he : (e.trans e') v = e' (e v) := rfl
    rw [he]
    linear_combination (-(F1.sign (insert v t) v * F4.RelChain.relSign e' (t.map e.toEmbedding) *
      F4.RelChain.relSign e t * F1.sign ((insert v t).map (e.trans e').toEmbedding) (e' (e v)))) * hsq

open Classical in
/-- `actC` is an action on the chains of a face set stable under the elements of `P`. -/
private theorem actC_mul (K : Finset Face) (k : ℤ) (P : W → Prop) (hPinv : ∀ n, P n → P n⁻¹)
    (hPmul : ∀ a b, P a → P b → P (a * b))
    (hK : ∀ n, P n → ∀ s ∈ K, s.image (P1BLK.actVtx cs n) ∈ K) (a b : W) (ha : P a) (hb : P b)
    (c : Chains K k) :
    actC cs (a * b) K k c = actC cs a K k (actC cs b K k c) := by
  funext t
  have memf : ∀ n : W, P n → ∀ s : Face, s ∈ faces K k → s.image (P1BLK.actVtx cs n) ∈ faces K k := by
    intro n hn s hs
    obtain ⟨hsK, hcard⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hK n hn s hsK, ?_⟩
    rw [Finset.card_image_of_injective _
      (show Function.Injective (P1BLK.actVtx cs n) from (vertexEquiv cs n).injective)]
    exact hcard
  have h1 := memf _ (hPinv _ (hPmul a b ha hb)) t.1 t.2
  have h2 := memf _ (hPinv a ha) t.1 t.2
  have h3 := memf _ (hPinv b hb) _ h2
  have himg : (t.1.image (P1BLK.actVtx cs a⁻¹)).image (P1BLK.actVtx cs b⁻¹) =
      t.1.image (P1BLK.actVtx cs (a * b)⁻¹) := by
    rw [Finset.image_image]
    congr 1
    funext x
    simp only [Function.comp, mul_inv_rev, actVtx_mul]
  have hS1 : (t.1.image (P1BLK.actVtx cs (a * b)⁻¹)).image (P1BLK.actVtx cs b) =
      t.1.image (P1BLK.actVtx cs a⁻¹) := by
    rw [Finset.image_image]
    congr 1
    funext x
    simp only [Function.comp]
    rw [← actVtx_mul, mul_inv_rev, mul_inv_cancel_left]
  have hE : (vertexEquiv cs b).trans (vertexEquiv cs a) = vertexEquiv cs (a * b) := by
    ext x
    exact (actVtx_mul cs a b x).symm
  have hs : invSign (P1BLK.actVtx cs (a * b)) (t.1.image (P1BLK.actVtx cs (a * b)⁻¹)) =
      invSign (P1BLK.actVtx cs a) (t.1.image (P1BLK.actVtx cs a⁻¹)) *
        invSign (P1BLK.actVtx cs b) (t.1.image (P1BLK.actVtx cs (a * b)⁻¹)) := by
    have hh := relSign_trans' (vertexEquiv cs b) (vertexEquiv cs a) (t.1.image (P1BLK.actVtx cs (a * b)⁻¹))
    rw [hE, Finset.map_eq_image] at hh
    change invSign (P1BLK.actVtx cs (a * b)) (t.1.image (P1BLK.actVtx cs (a * b)⁻¹)) =
      invSign (P1BLK.actVtx cs a) ((t.1.image (P1BLK.actVtx cs (a * b)⁻¹)).image (P1BLK.actVtx cs b)) *
        invSign (P1BLK.actVtx cs b) (t.1.image (P1BLK.actVtx cs (a * b)⁻¹)) at hh
    rw [hh, hS1]
  have hc : c ⟨(t.1.image (P1BLK.actVtx cs a⁻¹)).image (P1BLK.actVtx cs b⁻¹), h3⟩ =
      c ⟨t.1.image (P1BLK.actVtx cs (a * b)⁻¹), h1⟩ := congrArg c (Subtype.ext himg)
  simp only [actC, dif_pos h1, dif_pos h2, dif_pos h3]
  rw [hc, himg, hs]
  ring

open Classical in
private theorem blockAct_mul (a b : W) (A : Block) :
    blockAct cs (a * b) A = blockAct cs a (blockAct cs b A) := by
  simp only [blockAct, Finset.image_image]
  congr 1
  funext S
  simp only [Function.comp, Finset.image_image]
  congr 1
  funext x
  simp only [Function.comp, actVtx_mul]

open Classical in
private theorem blockAct_one (A : Block) : blockAct cs 1 A = A := by
  have h1 : P1BLK.actVtx cs 1 = id := funext (actVtx_one cs)
  have h : ∀ S : Face, S.image (P1BLK.actVtx cs 1) = S := fun S => by
    rw [h1, Finset.image_id]
  simp only [blockAct, h, Finset.image_id']

private theorem detY_mul (Y : Submodule ℝ (B →₀ ℝ)) (a b : W)
    (ha : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs a x ∈ Y)
    (hb : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs b x ∈ Y)
    (hab : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs (a * b) x ∈ Y) :
    detY cs Y (a * b) hab = detY cs Y a ha * detY cs Y b hb := by
  unfold detY
  rw [← LinearMap.det_comp]
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact geometricRepresentation_mul_apply cs a b x

open Classical in
/-- The sign `det_Y(n)` as an integer (`1` off the stabiliser). -/
private noncomputable def epsY (Y : Submodule ℝ (B →₀ ℝ)) (n : W) : ℤ :=
  if h : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y then
    (if detY cs Y n h = 1 then 1 else -1) else 1

private theorem epsY_cast (Y : Submodule ℝ (B →₀ ℝ)) (n : W)
    (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) :
    (epsY cs Y n : ℝ) = detY cs Y n hn := by
  unfold epsY
  rw [dif_pos hn]
  rcases detY_eq_one_or_neg_one cs Y n hn with h | h
  · rw [if_pos h, h]
    norm_num
  · rw [if_neg (by rw [h]; norm_num), h]
    norm_num

private theorem epsY_sq (Y : Submodule ℝ (B →₀ ℝ)) (n : W) : epsY cs Y n * epsY cs Y n = 1 := by
  unfold epsY
  split_ifs <;> norm_num

/-- The chains supported on the faces of stage `< k` (the stage of a face given by `stgF`). -/
private def LtF (K : Finset Face) (d : ℤ) (stgF : Face → ℕ) (k : ℕ) : AddSubgroup (Chains K d) where
  carrier := {c | ∀ t, c t ≠ 0 → stgF t.1 < k}
  add_mem' {a b} ha hb t ht := by
    by_cases h : a t = 0
    · exact hb t (by simpa [h] using ht)
    · exact ha t h
  zero_mem' t ht := (ht rfl).elim
  neg_mem' {a} ha t ht := ha t (by simpa using ht)

/-- a stage on faces and on
blocks (both `N(Y)`-invariant), and for every block `A` a coordinate `coord A` on the top chains, such that (low) `coord A`
vanishes on the chains supported before the stage of `A`; (detect) a top cycle supported up to stage `k` whose
stage-`k` coordinates vanish is supported before stage `k`; (lift) every block `A` has a top cycle supported up to its
stage with stage coordinates the Kronecker delta at `A`; (equiv) `coord (n A) (n z) = det_Y(n) coord A z` for every
top cycle `z` supported up to the stage of `A` and every `n ∈ N(Y)`. -/
private def GeoData (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset Face) (Bl : Set Block) (d : ℤ) : Prop :=
  ∃ (stgF : Face → ℕ) (stgB : Block → ℕ) (coord : Block → Chains K d →+ ℤ),
    (∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ F : Face, stgF (F.image (P1BLK.actVtx cs n)) = stgF F) ∧
    (∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ A ∈ Bl, stgB (blockAct cs n A) = stgB A) ∧
    (∀ A ∈ Bl, ∀ c ∈ LtF K d stgF (stgB A), coord A c = 0) ∧
    (∀ (k : ℕ) (z : Chains K d), bd K d (d - 1) z = 0 → z ∈ LtF K d stgF (k + 1) →
      (∀ A ∈ Bl, stgB A = k → coord A z = 0) → z ∈ LtF K d stgF k) ∧
    (∀ A ∈ Bl, ∃ x : Chains K d, bd K d (d - 1) x = 0 ∧ x ∈ LtF K d stgF (stgB A + 1) ∧
      ∀ A' ∈ Bl, stgB A' = stgB A → coord A' x = if A' = A then 1 else 0) ∧
    (∀ (n : W) (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) (s : ℤ),
      (s : ℝ) = detY cs Y n hn → ∀ (k : ℕ) (z : Chains K d), bd K d (d - 1) z = 0 →
        z ∈ LtF K d stgF (k + 1) → ∀ A ∈ Bl, stgB A = k →
          coord (blockAct cs n A) (actC cs n K d z) = s * coord A z)

set_option maxHeartbeats 1000000 in
open Classical in
/-- The geometric input gives the twisted block basis (by the minimum trick). -/
private theorem twBasis_of_geo (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset Face) (Bl : Set Block) (d : ℤ)
    (hBl : Bl.Finite)
    (hKs : ∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ s ∈ K, s.image (P1BLK.actVtx cs n) ∈ K)
    (hbd : ∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ (i j : ℤ) (c : Chains K i), bd K i j (actC cs n K i c) = actC cs n K j (bd K i j c))
    (hmem : ∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ A ∈ Bl, blockAct cs n A ∈ Bl)
    (hgeo : GeoData cs Y K Bl d) :
    TwBasis cs Y K Bl d hmem := by
  obtain ⟨stgF, stgB, coord, hF, hB, hlow, hdet, hlift, hequiv⟩ := hgeo
  letI : Fintype ↥Bl := hBl.fintype
  letI : Fintype W := Fintype.ofFinite W
  let InN : W → Prop := fun n => ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y
  let N : Finset W := Finset.univ.filter InN
  have memN : ∀ n, n ∈ N ↔ InN n := fun n => by simp [N]
  have hinv : ∀ n, InN n → InN n⁻¹ := fun n hn => inversePreserves cs Y n hn
  have hmul : ∀ a b, InN a → InN b → InN (a * b) := fun a b ha hb x hx => by
    rw [geometricRepresentation_mul_apply]
    exact ha _ (hb x hx)
  have hone : InN 1 := fun x hx => by
    rw [geometricRepresentation_one_apply]
    exact hx
  let ρ : W → Chains K d →+ Chains K d := fun n => (actCL cs n K d).toAddMonoidHom
  have hρ : ∀ n c, ρ n c = actC cs n K d c := fun _ _ => rfl
  let act : W → ↥Bl → ↥Bl := fun n A => if hn : InN n then ⟨blockAct cs n A, hmem n hn A A.2⟩ else A
  have hact : ∀ n (hn : InN n) (A : ↥Bl), act n A = ⟨blockAct cs n A, hmem n hn A A.2⟩ :=
    fun n hn A => dif_pos hn
  let cyc : AddSubgroup (Chains K d) := (LinearMap.ker (bd K d (d - 1))).toAddSubgroup
  have memcyc : ∀ c, c ∈ cyc ↔ bd K d (d - 1) c = 0 := fun c => LinearMap.mem_ker
  let stg : ↥Bl → ℕ := fun A => stgB A
  let co : ↥Bl → Chains K d →+ ℤ := fun A => coord A
  have hFTP : FTP N ρ act (epsY cs Y) cyc stg (LtF K d stgF) co := {
    one_mem := (memN 1).mpr hone
    mul_mem := fun a ha b hb => (memN _).mpr (hmul a b ((memN a).mp ha) ((memN b).mp hb))
    inv_mem := fun a ha => (memN _).mpr (hinv a ((memN a).mp ha))
    ρ_mul := fun a ha b hb c => by
      rw [hρ, hρ, hρ]
      exact actC_mul cs K d InN hinv hmul hKs a b ((memN a).mp ha) ((memN b).mp hb) c
    act_mul := fun a ha b hb A => by
      rw [hact _ (hmul a b ((memN a).mp ha) ((memN b).mp hb)), hact b ((memN b).mp hb),
        hact a ((memN a).mp ha)]
      exact Subtype.ext (blockAct_mul cs a b A)
    act_one := fun A => by
      rw [hact 1 hone]
      exact Subtype.ext (blockAct_one cs A)
    eps_mul := fun a ha b hb => by
      have ha' := (memN a).mp ha
      have hb' := (memN b).mp hb
      have e1 := epsY_cast cs Y (a * b) (hmul a b ha' hb')
      rw [detY_mul cs Y a b ha' hb', ← epsY_cast cs Y a ha', ← epsY_cast cs Y b hb'] at e1
      exact_mod_cast e1
    eps_sq := fun a _ => epsY_sq cs Y a
    ρ_cyc := fun a ha c hc => by
      rw [memcyc] at hc ⊢
      rw [hρ, hbd a ((memN a).mp ha), hc]
      exact map_zero (actCL cs a K (d - 1))
    stg_act := fun a ha A => by
      change stgB (act a A).1 = stgB A.1
      rw [hact a ((memN a).mp ha)]
      exact hB a ((memN a).mp ha) A A.2
    Lt_mono := by
      intro k k' hkk' c hc t ht
      exact lt_of_lt_of_le (hc t ht) hkk'
    Lt_zero := fun c hc => funext fun t => by
      by_contra h
      exact Nat.not_lt_zero _ (hc t h)
    ρ_Lt := fun a ha k c hc t ht => by
      rw [hρ] at ht
      simp only [actC] at ht
      split_ifs at ht with h
      · have hc' : c ⟨t.1.image (P1BLK.actVtx cs a⁻¹), h⟩ ≠ 0 := fun h0 => ht (by rw [h0, mul_zero])
        have hlt := hc _ hc'
        have himg : (t.1.image (P1BLK.actVtx cs a⁻¹)).image (P1BLK.actVtx cs a) = t.1 := by
          rw [Finset.image_image]
          have hid : (P1BLK.actVtx cs a ∘ P1BLK.actVtx cs a⁻¹) = id := by
            funext x
            simp only [Function.comp, ← actVtx_mul, mul_inv_cancel, actVtx_one, id]
          rw [hid, Finset.image_id]
        have hst := hF a ((memN a).mp ha) (t.1.image (P1BLK.actVtx cs a⁻¹))
        rw [himg] at hst
        rw [hst]
        exact hlt
      · exact absurd rfl ht
    top := by
      refine ⟨(Finset.univ.sup fun A : ↥Bl => stgB A) + (faces K d).sup stgF + 1, fun A => ?_, fun c _ t _ => ?_⟩
      · have h1 : stgB A ≤ Finset.univ.sup fun A : ↥Bl => stgB A :=
          Finset.le_sup (f := fun A : ↥Bl => stgB A) (Finset.mem_univ A)
        change stgB A < _
        omega
      · have h1 : stgF t.1 ≤ (faces K d).sup stgF := Finset.le_sup t.2
        omega
    coord_low := fun A c hc => hlow A A.2 c hc
    detect := fun k z hz hz1 hz2 => hdet k z ((memcyc z).mp hz) hz1
      (fun A hA hk => hz2 ⟨A, hA⟩ hk)
    lift := fun A => by
      obtain ⟨x, hx0, hxLt, hxc⟩ := hlift A A.2
      refine ⟨x, (memcyc x).mpr hx0, hxLt, fun A' hA' => ?_⟩
      change coord A' x = _
      rw [hxc A'.1 A'.2 hA']
      by_cases h : A' = A
      · rw [if_pos h, if_pos (congrArg Subtype.val h)]
      · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'))]
    equiv := fun a ha k z hz hzLt A hA => by
      have ha' := (memN a).mp ha
      change coord (act a A).1 (ρ a z) = epsY cs Y a * coord A z
      rw [hact a ha', hρ]
      exact hequiv a ha' (epsY cs Y a) (epsY_cast cs Y a ha') k z ((memcyc z).mp hz) hzLt A A.2 hA }
  obtain ⟨ζ, hζcyc, hζspan, hζind, hζlaw⟩ := minTrick hFTP
  refine ⟨ζ, fun A => (memcyc _).mp (hζcyc A), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, hc⟩ := hζspan z ((memcyc z).mpr hz)
    refine ⟨Finsupp.equivFunOnFinite.symm c, ?_⟩
    rw [hc, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ (fun i a => a • ζ i) (fun i => zero_smul _ _)]
    simp
  · intro a ha
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ (fun i a => a • ζ i) (fun i => zero_smul _ _)] at ha
    have h0 := hζind (fun A => a A) ha
    ext A
    exact congrFun h0 A
  · intro n hn s hs A
    have hnN : n ∈ N := (memN n).mpr hn
    have h1 := hζlaw n hnN A
    have heps : epsY cs Y n = s := by
      have e := (epsY_cast cs Y n hn).trans hs.symm
      exact_mod_cast e
    rw [hρ, hact n hn, heps] at h1
    exact h1

end Glue

section Orientation

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

omit [Fintype B] in
/-- A fixed basis of `Y`, indexed by `Fin (finrank Y)`. -/
private noncomputable def basisY (Y : Submodule ℝ (B →₀ ℝ)) : Module.Basis (Fin (Module.finrank ℝ Y)) ℝ Y :=
  letI := Module.Free.of_divisionRing ℝ Y
  Module.finBasis ℝ Y

open Classical in
/-- The determinant orientation of a face with `finrank Y` vertices, all in `Y`: the determinant, in a fixed basis of
`Y`, of its vertex points listed in the vertex order; `0` for every other face. -/
private noncomputable def detOr (Y : Submodule ℝ (B →₀ ℝ)) (F : Face) : ℝ :=
  if h : F.card = Module.finrank ℝ Y ∧ ∀ v ∈ F, v.pt ∈ Y then
    (basisY Y).det
      (fun i => (⟨(F.orderEmbOfFin h.1 i).pt, h.2 _ (F.orderEmbOfFin_mem h.1 i)⟩ : Y))
  else 0

/-- The sign (`1`, `-1` or `0`) of the determinant orientation. -/
private noncomputable def oY (Y : Submodule ℝ (B →₀ ℝ)) (F : Face) : ℤ :=
  if 0 < detOr Y F then 1 else if detOr Y F < 0 then -1 else 0

private theorem oY_mul_self (Y : Submodule ℝ (B →₀ ℝ)) (F : Face) (h : oY Y F ≠ 0) :
    oY Y F * oY Y F = 1 := by
  unfold oY at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- The sign of the permutation that sorts the image of a face is the inversion sign of the vertex map. -/
private theorem sign_sort (g : FussVtx B → FussVtx B) (F : Face) {k : ℕ}
    (hF : F.card = k) (hG : (F.image g).card = k) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i, (F.image g).orderEmbOfFin hG (σ i) = g (F.orderEmbOfFin hF i)) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = invSign g F := by
  have hset : (F ×ˢ F).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1) =
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun q => q.1 < q.2 ∧ σ q.2 < σ q.1)).image
        (fun q => (F.orderEmbOfFin hF q.1, F.orderEmbOfFin hF q.2)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, hgab⟩
      obtain ⟨i, rfl⟩ : ∃ i, F.orderEmbOfFin hF i = a := by
        have h1 : a ∈ Set.range (F.orderEmbOfFin hF) := by
          rw [Finset.range_orderEmbOfFin]
          exact ha
        exact h1
      obtain ⟨j, rfl⟩ : ∃ j, F.orderEmbOfFin hF j = b := by
        have h1 : b ∈ Set.range (F.orderEmbOfFin hF) := by
          rw [Finset.range_orderEmbOfFin]
          exact hb
        exact h1
      refine ⟨(i, j), ⟨(F.orderEmbOfFin hF).lt_iff_lt.mp hab, ?_⟩, rfl, rfl⟩
      rw [← hσ, ← hσ] at hgab
      exact ((F.image g).orderEmbOfFin hG).lt_iff_lt.mp hgab
    · rintro ⟨⟨i, j⟩, ⟨hij, hσij⟩, rfl, rfl⟩
      refine ⟨⟨F.orderEmbOfFin_mem hF i, F.orderEmbOfFin_mem hF j⟩,
        (F.orderEmbOfFin hF).lt_iff_lt.mpr hij, ?_⟩
      rw [← hσ, ← hσ]
      exact ((F.image g).orderEmbOfFin hG).lt_iff_lt.mpr hσij
  have hcard : ((F ×ˢ F).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card =
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun q => q.1 < q.2 ∧ σ q.2 < σ q.1)).card := by
    rw [hset, Finset.card_image_of_injective]
    intro q q' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((F.orderEmbOfFin hF).injective h.1) ((F.orderEmbOfFin hF).injective h.2)
  unfold invSign
  rw [hcard, Equiv.Perm.sign_eq_prod_prod_Ioi, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum,
    Fintype.prod_prod_type]
  simp only [Units.coe_prod, apply_ite Units.val, Units.val_one, Units.val_neg]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.Ioi i))]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hne : σ i ≠ σ j := fun h => (ne_of_lt hij) (σ.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hij, h, not_lt_of_gt h]
    · simp [hij, h, not_lt_of_gt h]
  · intro j _ hj
    have hj' : ¬ i < j := fun h => hj (Finset.mem_Ioi.mpr h)
    simp [hj']

/-- The determinant orientation transforms by the inversion sign and `det_Y`. -/
private theorem detOr_act (Y : Submodule ℝ (B →₀ ℝ)) (n : W)
    (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) (F : Face)
    (hF : F.card = Module.finrank ℝ Y) (hY : ∀ v ∈ F, v.pt ∈ Y) :
    detOr Y (F.image (P1BLK.actVtx cs n)) =
      (invSign (P1BLK.actVtx cs n) F : ℝ) * detY cs Y n hn * detOr Y F := by
  have ginj : Function.Injective (P1BLK.actVtx cs n) := (vertexEquiv cs n).injective
  have hG : (F.image (P1BLK.actVtx cs n)).card = Module.finrank ℝ Y := by
    rw [Finset.card_image_of_injective _ ginj, hF]
  have hGY : ∀ v ∈ F.image (P1BLK.actVtx cs n), v.pt ∈ Y := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact hn _ (hY u hu)
  have hmem : ∀ i, P1BLK.actVtx cs n (F.orderEmbOfFin hF i) ∈ F.image (P1BLK.actVtx cs n) := fun i =>
    Finset.mem_image_of_mem _ (F.orderEmbOfFin_mem hF i)
  let σf : Fin (Module.finrank ℝ Y) → Fin (Module.finrank ℝ Y) := fun i =>
    ((F.image (P1BLK.actVtx cs n)).orderIsoOfFin hG).symm ⟨P1BLK.actVtx cs n (F.orderEmbOfFin hF i), hmem i⟩
  have hσf : ∀ i, (F.image (P1BLK.actVtx cs n)).orderEmbOfFin hG (σf i) =
      P1BLK.actVtx cs n (F.orderEmbOfFin hF i) := by
    intro i
    show (((F.image (P1BLK.actVtx cs n)).orderIsoOfFin hG)
      (((F.image (P1BLK.actVtx cs n)).orderIsoOfFin hG).symm
        ⟨P1BLK.actVtx cs n (F.orderEmbOfFin hF i), hmem i⟩) : FussVtx B) = _
    rw [OrderIso.apply_symm_apply]
  have σinj : Function.Injective σf := by
    intro i j hij
    have h1 := congrArg ((F.image (P1BLK.actVtx cs n)).orderEmbOfFin hG) hij
    rw [hσf, hσf] at h1
    exact (F.orderEmbOfFin hF).injective (ginj h1)
  let σ : Equiv.Perm (Fin (Module.finrank ℝ Y)) :=
    Equiv.ofBijective σf (Finite.injective_iff_bijective.mp σinj)
  have hσ : ∀ i, (F.image (P1BLK.actVtx cs n)).orderEmbOfFin hG (σ i) =
      P1BLK.actVtx cs n (F.orderEmbOfFin hF i) := hσf
  have hsgn := sign_sort (P1BLK.actVtx cs n) F hF hG σ hσ
  let p : Fin (Module.finrank ℝ Y) → Y := fun i =>
    ⟨(F.orderEmbOfFin hF i).pt, hY _ (F.orderEmbOfFin_mem hF i)⟩
  let u : Fin (Module.finrank ℝ Y) → Y := fun j =>
    ⟨((F.image (P1BLK.actVtx cs n)).orderEmbOfFin hG j).pt,
      hGY _ ((F.image (P1BLK.actVtx cs n)).orderEmbOfFin_mem hG j)⟩
  have hF' : detOr Y F = (basisY Y).det p := by
    unfold detOr
    rw [dif_pos ⟨hF, hY⟩]
  have hG' : detOr Y (F.image (P1BLK.actVtx cs n)) = (basisY Y).det u := by
    unfold detOr
    rw [dif_pos ⟨hG, hGY⟩]
  have hcomp : u ∘ σ = ((CoxeterSystem.geometricRepresentation cs n).restrict hn) ∘ p := by
    funext i
    apply Subtype.ext
    show ((F.image (P1BLK.actVtx cs n)).orderEmbOfFin hG (σ i)).pt =
      CoxeterSystem.geometricRepresentation cs n (F.orderEmbOfFin hF i).pt
    rw [hσ i]
    rfl
  have h1 : (basisY Y).det (u ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (basisY Y).det u := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply]
    have hm : (basisY Y).toMatrix (u ∘ σ) = ((basisY Y).toMatrix u).submatrix id σ := by
      ext i j
      rfl
    rw [hm, Matrix.det_permute']
  rw [hcomp, Module.Basis.det_comp] at h1
  change detY cs Y n hn * (basisY Y).det p = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * (basisY Y).det u at h1
  rw [hG', hF', ← hsgn]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h] at h1 ⊢
    simp only [Units.val_one, Int.cast_one, one_mul] at h1 ⊢
    linarith
  · rw [h] at h1 ⊢
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1 ⊢
    linarith

private theorem sgnZ_neg (x : ℝ) : (if 0 < -x then (1 : ℤ) else if -x < 0 then -1 else 0) =
    -(if 0 < x then 1 else if x < 0 then -1 else 0) := by
  by_cases h1 : 0 < x
  · have h2 : ¬ 0 < -x := by linarith
    have h3 : -x < 0 := by linarith
    rw [if_neg h2, if_pos h3, if_pos h1]
  · by_cases h4 : x < 0
    · have h5 : 0 < -x := by linarith
      rw [if_pos h5, if_neg h1, if_pos h4, neg_neg]
    · have h6 : x = 0 := by linarith
      subst h6
      simp

/-- The orientation sign transforms by the inversion sign and `det_Y`. -/
private theorem oY_act (Y : Submodule ℝ (B →₀ ℝ)) (n : W)
    (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) (F : Face)
    (hF : F.card = Module.finrank ℝ Y) (hY : ∀ v ∈ F, v.pt ∈ Y) (s : ℤ) (hs : (s : ℝ) = detY cs Y n hn) :
    oY Y (F.image (P1BLK.actVtx cs n)) = invSign (P1BLK.actVtx cs n) F * s * oY Y F := by
  have hd := detOr_act cs Y n hn F hF hY
  rw [← hs] at hd
  have hi : invSign (P1BLK.actVtx cs n) F = 1 ∨ invSign (P1BLK.actVtx cs n) F = -1 := by
    unfold invSign
    exact neg_one_pow_eq_or ℤ _
  have hs' : s = 1 ∨ s = -1 := by
    rcases detY_eq_one_or_neg_one cs Y n hn with h | h
    · left
      exact_mod_cast hs.trans h
    · right
      exact_mod_cast hs.trans h
  have hε : (invSign (P1BLK.actVtx cs n) F * s = 1 ∧
        detOr Y (F.image (P1BLK.actVtx cs n)) = detOr Y F) ∨
      (invSign (P1BLK.actVtx cs n) F * s = -1 ∧
        detOr Y (F.image (P1BLK.actVtx cs n)) = -detOr Y F) := by
    rcases hi with hi | hi <;> rcases hs' with hs' | hs' <;> rw [hi, hs'] at hd <;> push_cast at hd
    · exact Or.inl ⟨by rw [hi, hs']; norm_num, by rw [hd]; ring⟩
    · exact Or.inr ⟨by rw [hi, hs']; norm_num, by rw [hd]; ring⟩
    · exact Or.inr ⟨by rw [hi, hs']; norm_num, by rw [hd]; ring⟩
    · exact Or.inl ⟨by rw [hi, hs']; norm_num, by rw [hd]; ring⟩
  unfold oY
  rcases hε with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, one_mul]
  · rw [h1, h2, sgnZ_neg]
    ring

/-- The points of a face listed in the vertex order are linearly independent when they span a space of dimension the
number of vertices. -/
private theorem li_of_span (F : Face) {k : ℕ} (hF : F.card = k)
    (hspan : Module.finrank ℝ (P1BLC.spanPts F) = F.card) :
    LinearIndependent ℝ (fun i : Fin k => (F.orderEmbOfFin hF i).pt) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  have hrange : Submodule.span ℝ (Set.range (fun i : Fin k => (F.orderEmbOfFin hF i).pt)) = P1BLC.spanPts F := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      unfold P1BLC.spanPts
      apply Submodule.subset_span
      simp only [Finset.coe_image]
      exact ⟨_, F.orderEmbOfFin_mem hF i, rfl⟩
    · unfold P1BLC.spanPts
      rw [Submodule.span_le]
      intro x hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hy' : y ∈ Set.range (F.orderEmbOfFin hF) := by
        rw [Finset.range_orderEmbOfFin]
        exact hy
      obtain ⟨i, rfl⟩ := hy'
      exact Submodule.subset_span ⟨i, rfl⟩
  show k = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : Fin k => (F.orderEmbOfFin hF i).pt)))
  rw [hrange, hspan, hF]

set_option maxHeartbeats 1000000 in
/-- The determinant orientation of a face whose points, in the vertex order, are linearly independent is non-zero. -/
private theorem oY_ne_zero_of_li (Y : Submodule ℝ (B →₀ ℝ)) (F : Face)
    (hF : F.card = Module.finrank ℝ Y) (hY : ∀ v ∈ F, v.pt ∈ Y)
    (hli : LinearIndependent ℝ (fun i : Fin (Module.finrank ℝ Y) => (F.orderEmbOfFin hF i).pt)) :
    oY Y F ≠ 0 := by
  have hdet : detOr Y F ≠ 0 := by
    intro h0
    unfold detOr at h0
    rw [dif_pos ⟨hF, hY⟩, Module.Basis.det_apply] at h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hc0
    have h1 : (basisY Y).repr (∑ j, c j • (⟨(F.orderEmbOfFin hF j).pt, hY _ (F.orderEmbOfFin_mem hF j)⟩ : Y)) = 0 := by
      ext i
      have hci := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, Pi.zero_apply] at hci
      rw [map_sum, Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply, ← hci]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have h2 : (∑ j, c j • (⟨(F.orderEmbOfFin hF j).pt, hY _ (F.orderEmbOfFin_mem hF j)⟩ : Y)) = 0 :=
      (basisY Y).repr.injective (h1.trans (map_zero _).symm)
    have h3 : ∑ j, c j • (F.orderEmbOfFin hF j).pt = 0 := by
      have h4 := congrArg Subtype.val h2
      rw [Submodule.coe_sum] at h4
      simpa only [Submodule.coe_smul, Submodule.coe_zero] using h4
    funext j
    exact Fintype.linearIndependent_iff.mp hli c h3 j
  unfold oY
  rcases lt_trichotomy (detOr Y F) 0 with hlt | heq | hgt
  · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]
    norm_num
  · exact absurd heq hdet
  · rw [if_pos hgt]
    norm_num

end Orientation

section GeoOrient

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

open Classical in
private theorem mem_blockAct_iff (n : W) (A : Block) (t : Face) :
    t ∈ blockAct cs n A ↔ ∃ S ∈ A, S.image (P1BLK.actVtx cs n) = t := by
  unfold blockAct
  exact Finset.mem_image

/-- invariant stages on faces and
blocks; one facet `Fa A` of each block, of the block's stage, with non-zero determinant orientation; every facet lies in a
block of its own stage; (rel) on every block of stage `k`, every top cycle supported on the stages `≤ k` is an integer
multiple of the determinant orientation; (lift) the determinant orientation of each block, and `0` on the other blocks of
its stage, is the stage-`k` part of a top cycle supported on the stages `≤ k`. -/
private def GeoO (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset Face) (Bl : Set Block) (d : ℤ) : Prop :=
  ∃ (stgF : Face → ℕ) (stgB : Block → ℕ) (Fa : Block → Face),
    (∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ F : Face, stgF (F.image (P1BLK.actVtx cs n)) = stgF F) ∧
    (∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ A ∈ Bl, stgB (blockAct cs n A) = stgB A) ∧
    (∀ A ∈ Bl, Fa A ∈ faces K d ∧ Fa A ∈ A ∧ stgF (Fa A) = stgB A ∧ oY Y (Fa A) ≠ 0) ∧
    (∀ t : faces K d, ∃ A ∈ Bl, t.1 ∈ A ∧ stgB A = stgF t.1) ∧
    (∀ (k : ℕ) (z : Chains K d), bd K d (d - 1) z = 0 → z ∈ LtF K d stgF (k + 1) →
      ∀ A ∈ Bl, stgB A = k → ∃ c : ℤ, ∀ t : faces K d, t.1 ∈ A → z t = c * oY Y t.1) ∧
    (∀ A ∈ Bl, ∃ x : Chains K d, bd K d (d - 1) x = 0 ∧ x ∈ LtF K d stgF (stgB A + 1) ∧
      ∀ A' ∈ Bl, stgB A' = stgB A → ∀ t : faces K d, t.1 ∈ A' →
        x t = if A' = A then oY Y t.1 else 0)

set_option maxHeartbeats 1000000 in
open Classical in
/-- The orientation form of the geometric input gives `GeoData` (coordinates: orientation times value at `Fa A`; the
`det_Y` law from the transformation of the determinant orientation). -/
private theorem geoData_of_geoO (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset Face) (Bl : Set Block) (d : ℤ)
    (hd : d = (Module.finrank ℝ Y : ℤ) - 1) (hKY : ∀ s ∈ K, ∀ v ∈ s, v.pt ∈ Y)
    (hKs : ∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ s ∈ K, s.image (P1BLK.actVtx cs n) ∈ K)
    (hmem : ∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ A ∈ Bl, blockAct cs n A ∈ Bl)
    (h : GeoO cs Y K Bl d) : GeoData cs Y K Bl d := by
  obtain ⟨stgF, stgB, Fa, hF, hB, hfa, hpart, hrel, hlift⟩ := h
  let coord : Block → Chains K d →+ ℤ := fun A =>
    if hA : A ∈ Bl then oY Y (Fa A) • Pi.evalAddMonoidHom (fun _ : faces K d => ℤ) ⟨Fa A, (hfa A hA).1⟩
    else 0
  have hco : ∀ A (hA : A ∈ Bl) (c : Chains K d), coord A c = oY Y (Fa A) * c ⟨Fa A, (hfa A hA).1⟩ := by
    intro A hA c
    simp only [coord, dif_pos hA, AddMonoidHom.smul_apply, Pi.evalAddMonoidHom_apply, smul_eq_mul]
  have hcardF : ∀ t : faces K d, t.1.card = Module.finrank ℝ Y := by
    intro t
    have h1 := (Finset.mem_filter.mp t.2).2
    have h2 : ((t.1.card : ℕ) : ℤ) = (Module.finrank ℝ Y : ℤ) := by
      rw [h1, hd]
      ring
    exact_mod_cast h2
  have hptsF : ∀ t : faces K d, ∀ v ∈ t.1, v.pt ∈ Y := fun t => hKY t.1 (Finset.mem_filter.mp t.2).1
  refine ⟨stgF, stgB, coord, hF, hB, ?_, ?_, ?_, ?_⟩
  · intro A hA c hc
    rw [hco A hA]
    have h0 : c ⟨Fa A, (hfa A hA).1⟩ = 0 := by
      by_contra hne
      have h1 := hc _ hne
      rw [(hfa A hA).2.2.1] at h1
      exact lt_irrefl _ h1
    rw [h0, mul_zero]
  · intro k z hz hzLt hzc t ht
    have h1 := hzLt t ht
    by_contra hk
    have hk' : stgF t.1 = k := by omega
    obtain ⟨A, hA, htA, hAst⟩ := hpart t
    have hAk : stgB A = k := by rw [hAst, hk']
    obtain ⟨c, hc⟩ := hrel k z hz hzLt A hA hAk
    have hc0 : c = 0 := by
      have e1 := hzc A hA hAk
      rw [hco A hA, hc ⟨Fa A, (hfa A hA).1⟩ (hfa A hA).2.1] at e1
      have e2 : oY Y (Fa A) * (c * oY Y (Fa A)) = c := by
        rw [mul_comm c, ← mul_assoc, oY_mul_self Y (Fa A) (hfa A hA).2.2.2, one_mul]
      rw [e2] at e1
      exact e1
    exact ht (by rw [hc t htA, hc0, zero_mul])
  · intro A hA
    obtain ⟨x, hx0, hxLt, hxv⟩ := hlift A hA
    refine ⟨x, hx0, hxLt, fun A' hA' hst => ?_⟩
    rw [hco A' hA', hxv A' hA' hst ⟨Fa A', (hfa A' hA').1⟩ (hfa A' hA').2.1]
    by_cases hAA : A' = A
    · rw [if_pos hAA, if_pos hAA, oY_mul_self Y (Fa A') (hfa A' hA').2.2.2]
    · rw [if_neg hAA, if_neg hAA, mul_zero]
  · intro n hn s hs k z hz hzLt A hA hAk
    have hnA := hmem n hn A hA
    have hinv := inversePreserves cs Y n hn
    obtain ⟨c, hc⟩ := hrel k z hz hzLt A hA hAk
    have htK : Fa (blockAct cs n A) ∈ faces K d := (hfa _ hnA).1
    have htA : Fa (blockAct cs n A) ∈ blockAct cs n A := (hfa _ hnA).2.1
    have hpre : (Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹) ∈ faces K d := by
      obtain ⟨htK1, htc⟩ := Finset.mem_filter.mp htK
      refine Finset.mem_filter.mpr ⟨hKs n⁻¹ hinv _ htK1, ?_⟩
      rw [Finset.card_image_of_injective _
        (show Function.Injective (P1BLK.actVtx cs n⁻¹) from (vertexEquiv cs n⁻¹).injective)]
      exact htc
    have himg : ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹)).image (P1BLK.actVtx cs n) =
        Fa (blockAct cs n A) := by
      rw [Finset.image_image]
      have hid : (P1BLK.actVtx cs n ∘ P1BLK.actVtx cs n⁻¹) = id := by
        funext x
        simp only [Function.comp, ← actVtx_mul, mul_inv_cancel, actVtx_one, id]
      rw [hid, Finset.image_id]
    have hpreA : (Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹) ∈ A := by
      obtain ⟨S, hS, hSt⟩ := (mem_blockAct_iff cs n A _).mp htA
      have hSe : (Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹) = S := by
        rw [← hSt, Finset.image_image]
        have hid : (P1BLK.actVtx cs n⁻¹ ∘ P1BLK.actVtx cs n) = id := by
          funext x
          simp only [Function.comp, ← actVtx_mul, inv_mul_cancel, actVtx_one, id]
        rw [hid, Finset.image_id]
      rw [hSe]
      exact hS
    have hval : actC cs n K d z ⟨Fa (blockAct cs n A), htK⟩ =
        invSign (P1BLK.actVtx cs n) ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹)) *
          z ⟨(Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹), hpre⟩ := by
      simp only [actC, dif_pos hpre]
    have hor := oY_act cs Y n hn ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹))
      (hcardF ⟨_, hpre⟩) (hptsF ⟨_, hpre⟩) s hs
    rw [himg] at hor
    have hs2 : s * s = 1 := by
      rcases detY_eq_one_or_neg_one cs Y n hn with h1 | h1
      · have h2 : s = 1 := by exact_mod_cast hs.trans h1
        rw [h2]
        norm_num
      · have h2 : s = -1 := by exact_mod_cast hs.trans h1
        rw [h2]
        norm_num
    have hi2 : invSign (P1BLK.actVtx cs n) ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹)) *
        invSign (P1BLK.actVtx cs n) ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹)) = 1 := by
      unfold invSign
      rw [← mul_pow]
      norm_num
    have hpreo : oY Y ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹)) =
        invSign (P1BLK.actVtx cs n) ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹)) * s *
          oY Y (Fa (blockAct cs n A)) := by
      linear_combination
        (-(invSign (P1BLK.actVtx cs n) ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹)) * s)) * hor +
        (-(oY Y ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹))) * s * s) * hi2 +
        (-(oY Y ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹)))) * hs2
    have hsq1 := oY_mul_self Y (Fa A) (hfa A hA).2.2.2
    have hsq2 := oY_mul_self Y (Fa (blockAct cs n A)) (hfa _ hnA).2.2.2
    rw [hco _ hnA, hco A hA, hval, hc ⟨_, hpre⟩ hpreA, hc ⟨Fa A, (hfa A hA).1⟩ (hfa A hA).2.1, hpreo]
    linear_combination
      (c * s * invSign (P1BLK.actVtx cs n) ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹)) *
        invSign (P1BLK.actVtx cs n) ((Fa (blockAct cs n A)).image (P1BLK.actVtx cs n⁻¹))) * hsq2 +
      (c * s) * hi2 - (c * s) * hsq1

end GeoOrient

section Pseudo

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

/-- A non-zero entry of the boundary matrix sits at a face of the column face. -/
private theorem sub_of_bdMatrix_ne_zero (K : Finset Face) (d : ℤ) (G : faces K (d - 1)) (F : faces K d)
    (h : bdMatrix K d (d - 1) G F ≠ 0) : G.1 ⊆ F.1 := by
  unfold bdMatrix at h
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases he : F.1.erase v = G.1
  · rw [← he]
    exact Finset.erase_subset v F.1
  · exact absurd (if_neg he) hne

end Pseudo

section Assembly

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

/-- The bookkeeping of the stages (no geometry): the stage of a face is invariant, constant on each block; the blocks
cover `K` and are disjoint; the stage does not drop from a face to a face of `K` containing it; a face of `K` containing a
face of a block, of stage at most that face's, lies in the block; finitely many blocks. -/
private def StageOK (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset Face) (Bl : Set Block) (stgF : Face → ℕ) : Prop :=
  (∀ n : W, (∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) →
      ∀ F : Face, stgF (F.image (P1BLK.actVtx cs n)) = stgF F) ∧
  (∀ A ∈ Bl, ∀ S ∈ A, ∀ S' ∈ A, stgF S = stgF S') ∧
  (∀ S ∈ K, ∃ A ∈ Bl, S ∈ A) ∧
  (∀ A ∈ Bl, ∀ A' ∈ Bl, ∀ S : Face, S ∈ A → S ∈ A' → A = A') ∧
  (∀ S S' : Face, S' ∈ K → S ⊆ S' → stgF S ≤ stgF S') ∧
  (∀ A ∈ Bl, ∀ S S' : Face, S ∈ A → S' ∈ K → S ⊆ S' → stgF S' ≤ stgF S → S' ∈ A) ∧
  Bl.Finite

set_option maxHeartbeats 2000000 in
open Classical in
/-- The global clause (vanish) from the block-local relative vanishing: induction on the stage `k`; inside one stage,
induction on a finite set of blocks of that stage, removing the part of a cycle on one block at a time (the boundary of
a chain on a block of stage `k` meets the faces of stage `k` only inside that block). -/
private theorem vanish_of_relvan (K : Finset Face) (hK : IsComplex K) (Bl : Set Block) (d : ℤ)
    (stgF : Face → ℕ)
    (hconst : ∀ A ∈ Bl, ∀ S ∈ A, ∀ S' ∈ A, stgF S = stgF S')
    (hcov : ∀ S ∈ K, ∃ A ∈ Bl, S ∈ A)
    (hdisj : ∀ A ∈ Bl, ∀ A' ∈ Bl, ∀ S : Face, S ∈ A → S ∈ A' → A = A')
    (hmono : ∀ S S' : Face, S' ∈ K → S ⊆ S' → stgF S ≤ stgF S')
    (hloc : ∀ A ∈ Bl, ∀ S S' : Face, S ∈ A → S' ∈ K → S ⊆ S' → stgF S' ≤ stgF S → S' ∈ A)
    (hfin : Bl.Finite)
    (hrel : ∀ A ∈ Bl, ∀ b : Chains K (d - 1), (∀ G : faces K (d - 1), b G ≠ 0 → G.1 ∈ A) →
      (∀ H : faces K (d - 1 - 1), H.1 ∈ A → bd K (d - 1) (d - 1 - 1) b H = 0) →
      ∃ y : Chains K d, (∀ F : faces K d, y F ≠ 0 → F.1 ∈ A) ∧
        ∀ G : faces K (d - 1), G.1 ∈ A → bd K d (d - 1) y G = b G) :
    ∀ (k : ℕ) (c : Chains K d), bd K d (d - 1) c ∈ LtF K (d - 1) stgF k →
      ∃ y : Chains K d, y ∈ LtF K d stgF k ∧ bd K d (d - 1) y = bd K d (d - 1) c := by
  have hbb : ∀ c : Chains K d, bd K (d - 1) (d - 1 - 1) (bd K d (d - 1) c) = 0 := fun c =>
    HXLATFUAux.Lattice.bd_squared hK (by ring) c
  have memK : ∀ {i : ℤ} (t : faces K i), t.1 ∈ K := fun t => (Finset.mem_filter.mp t.2).1
  suffices key : ∀ (k : ℕ) (b : Chains K (d - 1)), bd K (d - 1) (d - 1 - 1) b = 0 →
      b ∈ LtF K (d - 1) stgF k → ∃ y : Chains K d, y ∈ LtF K d stgF k ∧ bd K d (d - 1) y = b by
    intro k c hc
    exact key k _ (hbb c) hc
  intro k
  induction k with
  | zero =>
    intro b _ hb
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    funext G
    by_contra hne
    have hbG : b G ≠ 0 := fun h => hne (by simp [h])
    exact Nat.not_lt_zero _ (hb G hbG)
  | succ k ih =>
    intro b hbz hb
    have step : ∀ (T : Finset Block), (∀ A ∈ T, A ∈ Bl ∧ ∀ S ∈ A, stgF S = k) →
        ∀ b : Chains K (d - 1), bd K (d - 1) (d - 1 - 1) b = 0 →
          (∀ G : faces K (d - 1), b G ≠ 0 → stgF G.1 < k ∨ ∃ A ∈ T, G.1 ∈ A) →
          ∃ y : Chains K d, y ∈ LtF K d stgF (k + 1) ∧ b - bd K d (d - 1) y ∈ LtF K (d - 1) stgF k := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ b _ hsupp
        refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero, sub_zero]
        intro G hG
        rcases hsupp G hG with h | ⟨A, hA, _⟩
        · exact h
        · exact absurd hA (Finset.notMem_empty A)
      | @insert A T hAT ihT =>
        intro hT b hbz hsupp
        obtain ⟨hABl, hAk⟩ := hT A (Finset.mem_insert_self A T)
        let bA : Chains K (d - 1) := fun G => if G.1 ∈ A then b G else 0
        have hbA : ∀ G : faces K (d - 1), bA G ≠ 0 → G.1 ∈ A := by
          intro G hG
          by_contra hn
          exact hG (by simp only [bA, if_neg hn])
        have hcycA : ∀ H : faces K (d - 1 - 1), H.1 ∈ A → bd K (d - 1) (d - 1 - 1) bA H = 0 := by
          intro H hH
          have h0 := congrFun hbz H
          rw [F4.RelChain.bd_apply_sum] at h0 ⊢
          refine Eq.trans (Finset.sum_congr rfl fun G _ => ?_) h0
          by_cases hGA : G.1 ∈ A
          · simp only [bA, if_pos hGA]
          · simp only [bA, if_neg hGA, mul_zero]
            by_cases hb0 : b G = 0
            · rw [hb0, mul_zero]
            · by_cases hm0 : bdMatrix K (d - 1) (d - 1 - 1) H G = 0
              · rw [hm0, zero_mul]
              · exfalso
                have hHG : H.1 ⊆ G.1 := sub_of_bdMatrix_ne_zero K (d - 1) H G hm0
                have hHk : stgF H.1 = k := hAk H.1 hH
                have hle : stgF H.1 ≤ stgF G.1 := hmono H.1 G.1 (memK G) hHG
                have hGk : stgF G.1 = k := by
                  rcases hsupp G hb0 with h | ⟨A', hA', hGA'⟩
                  · omega
                  · exact (hT A' hA').2 G.1 hGA'
                exact hGA (hloc A hABl H.1 G.1 hH (memK G) hHG (by omega))
        obtain ⟨yA, hyA, hyAb⟩ := hrel A hABl bA hbA hcycA
        have hb' : bd K (d - 1) (d - 1 - 1) (b - bd K d (d - 1) yA) = 0 := by
          rw [map_sub, hbz, hbb yA, sub_zero]
        have hsupp' : ∀ G : faces K (d - 1), (b - bd K d (d - 1) yA) G ≠ 0 →
            stgF G.1 < k ∨ ∃ A' ∈ T, G.1 ∈ A' := by
          intro G hG
          have hGA : G.1 ∉ A := by
            intro hGA
            apply hG
            have e := hyAb G hGA
            simp only [bA, if_pos hGA] at e
            rw [Pi.sub_apply, e, sub_self]
          by_cases hyG : bd K d (d - 1) yA G = 0
          · have hbG : b G ≠ 0 := by
              rw [Pi.sub_apply, hyG, sub_zero] at hG
              exact hG
            rcases hsupp G hbG with h | ⟨A', hA', hGA'⟩
            · exact Or.inl h
            · rcases Finset.mem_insert.mp hA' with h' | hA''
              · exact absurd (h' ▸ hGA') hGA
              · exact Or.inr ⟨A', hA'', hGA'⟩
          · left
            rw [F4.RelChain.bd_apply_sum] at hyG
            obtain ⟨F, _, hF⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyG
            have hm0 : bdMatrix K d (d - 1) G F ≠ 0 := fun h => hF (by rw [h, zero_mul])
            have hyF : yA F ≠ 0 := fun h => hF (by rw [h, mul_zero])
            have hFA : F.1 ∈ A := hyA F hyF
            have hGF : G.1 ⊆ F.1 := sub_of_bdMatrix_ne_zero K d G F hm0
            have hFk : stgF F.1 = k := hAk F.1 hFA
            have hle : stgF G.1 ≤ stgF F.1 := hmono G.1 F.1 (memK F) hGF
            rcases Nat.lt_or_ge (stgF G.1) k with h | h
            · exact h
            · exfalso
              obtain ⟨A'', hA'', hGA''⟩ := hcov G.1 (memK G)
              have hFA'' : F.1 ∈ A'' := hloc A'' hA'' G.1 F.1 hGA'' (memK F) hGF (by omega)
              have e : A'' = A := hdisj A'' hA'' A hABl F.1 hFA'' hFA
              exact hGA (e ▸ hGA'')
        obtain ⟨y', hy'Lt, hy'⟩ := ihT (fun A' hA' => hT A' (Finset.mem_insert_of_mem hA')) _ hb' hsupp'
        refine ⟨yA + y', add_mem ?_ hy'Lt, ?_⟩
        · intro F hF
          rw [hAk F.1 (hyA F hF)]
          exact Nat.lt_succ_self k
        · have e : b - bd K d (d - 1) (yA + y') = (b - bd K d (d - 1) yA) - bd K d (d - 1) y' := by
            rw [map_add]
            abel
          rw [e]
          exact hy'
    let T₀ : Finset Block := hfin.toFinset.filter fun A => ∀ S ∈ A, stgF S = k
    have hT₀ : ∀ A ∈ T₀, A ∈ Bl ∧ ∀ S ∈ A, stgF S = k := by
      intro A hA
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hA
      exact ⟨hfin.mem_toFinset.mp h1, h2⟩
    have hsupp : ∀ G : faces K (d - 1), b G ≠ 0 → stgF G.1 < k ∨ ∃ A ∈ T₀, G.1 ∈ A := by
      intro G hG
      have hlt : stgF G.1 < k + 1 := hb G hG
      rcases Nat.lt_or_ge (stgF G.1) k with h | h
      · exact Or.inl h
      · right
        obtain ⟨A, hA, hGA⟩ := hcov G.1 (memK G)
        refine ⟨A, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hA, fun S hS => ?_⟩, hGA⟩
        rw [hconst A hA S hS G.1 hGA]
        omega
    obtain ⟨y, hyLt, hyk⟩ := step T₀ hT₀ b hbz hsupp
    have hz : bd K (d - 1) (d - 1 - 1) (b - bd K d (d - 1) y) = 0 := by
      rw [map_sub, hbz, hbb y, sub_zero]
    obtain ⟨y', hy'Lt, hy'⟩ := ih _ hz hyk
    refine ⟨y + y', add_mem hyLt (fun t ht => Nat.lt_succ_of_lt (hy'Lt t ht)), ?_⟩
    rw [map_add, hy']
    abel

end Assembly

section Stages

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W}

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

open private HXP1BLKAux.memBlock HXP1BLKAux.pfLe HXP1BLKAux.wfMono HXP1BLKAux.wfMul HXP1BLKAux.wfInv
  HXP1BLKAux.sameBlock HXP1BLKAux.firstOfD HXP1BLKAux.firstUnique HXP1BLKAux.dposCriterion from Library.Steps.P1blk

/-- The labels of a face (its vertices with the points forgotten). -/
private noncomputable def labF (S : Face) : Finset Label := S.image fun v => (v.root, v.colour)

private theorem labF_act (n : W) (S : Face) : labF (S.image (P1BLK.actVtx cs n)) = labF S := by
  ext a
  simp only [labF, Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩

private theorem labF_pf (χ : Bicolouring cs) (f : Finset Label) (z : W) : labF (pf χ f z) = f := by
  ext a
  simp only [labF, pf, Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨b, hb, rfl⟩, rfl⟩
    exact hb
  · intro ha
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

private theorem labF_mono {S S' : Face} (h : S ⊆ S') : labF S ⊆ labF S' :=
  Finset.image_subset_image h

/-- The first cluster (in LEX) containing a set of labels (chosen; unique when it exists). -/
private noncomputable def firstCl (κ : Bicolouring cs) (m : ℕ) (ρ : Label → ℕ) (f : Finset Label) : Finset Label :=
  Classical.epsilon fun C => IsFirst κ m ρ C f

open Classical in
/-- The LEX rank of a set of labels: the number of faces of the cluster complex before it in LEX. -/
private noncomputable def lexRank (κ : Bicolouring cs) (m : ℕ) (ρ : Label → ℕ) (C : Finset Label) : ℕ :=
  ((gammaP κ m).filter fun C' => lexLt ρ C' C).card

private theorem firstCl_eq {κ : Bicolouring cs} {m : ℕ} {ρ : Label → ℕ} {C f : Finset Label}
    (h : IsFirst κ m ρ C f) : firstCl κ m ρ f = C := by
  have hs : IsFirst κ m ρ (firstCl κ m ρ f) f :=
    Classical.epsilon_spec (p := fun C' => IsFirst κ m ρ C' f) ⟨C, h⟩
  exact HXP1BLKAux.firstUnique κ hs h

private theorem lexLt_trans' {ρ : Label → ℕ} {a b c : Finset Label} (h1 : lexLt ρ a b) (h2 : lexLt ρ b c) :
    lexLt ρ a c := by
  unfold lexLt at h1 h2 ⊢
  rw [List.lex_lt] at h1 h2 ⊢
  exact lt_trans h1 h2

open Classical in
private theorem lexRank_lt {κ : Bicolouring cs} {m : ℕ} {ρ : Label → ℕ} {C₁ C₂ : Finset Label}
    (h1 : C₁ ∈ gammaP κ m) (h : lexLt ρ C₁ C₂) : lexRank κ m ρ C₁ < lexRank κ m ρ C₂ := by
  unfold lexRank
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨C₁, Finset.mem_filter.mpr ⟨h1, h⟩, fun h' =>
    HXP1T51BAux.P1MIN3.lexLt_asymm ρ C₁ C₁ (Finset.mem_filter.mp h').2 (Finset.mem_filter.mp h').2⟩
  intro C' hC'
  obtain ⟨hg, hl⟩ := Finset.mem_filter.mp hC'
  exact Finset.mem_filter.mpr ⟨hg, lexLt_trans' hl h⟩

private theorem lexRank_inj {κ : Bicolouring cs} {m : ℕ} {ρ : Label → ℕ} (hρ : IsLabOrd cs κ m ρ)
    {C₁ C₂ : Finset Label} (h1 : IsCl κ m C₁) (h2 : IsCl κ m C₂)
    (h : lexRank κ m ρ C₁ = lexRank κ m ρ C₂) : C₁ = C₂ := by
  by_contra hne
  rcases HXP1T51BAux.P1MIN3.lexLt_total hρ (HXP1T51BAux.P1MIN3.cl_sub_labels h1)
      (HXP1T51BAux.P1MIN3.cl_sub_labels h2) hne with h' | h'
  · have := lexRank_lt h1.1 h'
    omega
  · have := lexRank_lt h2.1 h'
    omega

/-- The rank of the first cluster does not drop from a set of labels to a larger one. -/
private theorem first_mono {κ : Bicolouring cs} {m : ℕ} {ρ : Label → ℕ} {C₁ C₂ g f : Finset Label}
    (h1 : IsFirst κ m ρ C₁ g) (h2 : IsFirst κ m ρ C₂ f) (hgf : g ⊆ f) :
    lexRank κ m ρ C₁ ≤ lexRank κ m ρ C₂ := by
  by_cases e : C₂ = C₁
  · rw [e]
  · exact (lexRank_lt h1.1.1 (h1.2.2 C₂ h2.1 (hgf.trans h2.2.1) e)).le

private theorem gammaP_sub {χ : Bicolouring cs} {m : ℕ} {g f : Finset Label} (hf : f ∈ gammaP χ m)
    (hg : g ⊆ f) : g ∈ gammaP χ m := by
  obtain ⟨hl, hc⟩ := (HXP1T51BAux.face_iff χ).1 hf
  exact (HXP1T51BAux.face_iff χ).2 ⟨hg.trans hl, fun a ha b hb hab => hc a (hg ha) b (hg hb) hab⟩

/-- Two faces of blocks with the same cluster, one inside the other: the blocks are equal. -/
private theorem subBlock (χ : Bicolouring cs) {D C : Finset Label} {u u' : W} {S S' : Face}
    (hS : S ∈ P1BLK.parkBlock cs χ D C u) (hS' : S' ∈ P1BLK.parkBlock cs χ D C u') (h : S ⊆ S') :
    P1BLK.parkBlock cs χ D C u = P1BLK.parkBlock cs χ D C u' := by
  obtain ⟨f, v, hDf, _, hv, rfl⟩ := (HXP1BLKAux.memBlock χ).1 hS
  obtain ⟨f', v', _, _, hv', rfl⟩ := (HXP1BLKAux.memBlock χ).1 hS'
  have hag := HXP1BLKAux.wfMono χ hDf ((HXP1BLKAux.pfLe χ).1 h).2
  apply HXP1BLKAux.sameBlock χ
  have heq : v * ((u * v)⁻¹ * (u' * v')) * v'⁻¹ = u⁻¹ * u' := by group
  rw [← heq]
  exact HXP1BLKAux.wfMul χ (HXP1BLKAux.wfMul χ hv hag) (HXP1BLKAux.wfInv χ hv')

/-- The stage of a face of the full complex: the LEX rank of the first cluster containing its labels. -/
private noncomputable def stgFull (χ : Bicolouring cs) (m : ℕ) (ρ : Label → ℕ) (S : Face) : ℕ :=
  lexRank χ m ρ (firstCl χ m ρ (labF S))

/-- The stage of a face of the positive complex: the LEX rank, in the exchanged frame, of the first cluster containing
the half-step image of its labels. -/
private noncomputable def stgPos (χ : Bicolouring cs) (m : ℕ) (ρ : Label → ℕ) (S : Face) : ℕ :=
  lexRank (P1T51B.swapC χ) m ρ (firstCl (P1T51B.swapC χ) m ρ ((labF S).image (P1T51B.H χ m)))

private theorem firstCl_blockF (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m)
    {ρ : Label → ℕ} (hρ : IsLabOrd cs χ m ρ) {C : Finset Label} (hC : IsCl χ m C) {u : W} {S : Face}
    (hS : S ∈ P1BLK.parkBlock cs χ (Dset χ m ρ C) C u) : firstCl χ m ρ (labF S) = C := by
  obtain ⟨f, v, hDf, hfC, _, rfl⟩ := (HXP1BLKAux.memBlock χ).1 hS
  rw [labF_pf]
  exact firstCl_eq (HXP1BLKAux.firstOfD χ hirr hm hρ hC hDf hfC)

private theorem firstCl_blockP (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m)
    {ρ : Label → ℕ} (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) {C : Finset Label} (hC : IsCl χ m C) {u : W}
    {S : Face} (hS : S ∈ P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ C) C u) :
    firstCl (P1T51B.swapC χ) m ρ ((labF S).image (P1T51B.H χ m)) = C.image (P1T51B.H χ m) := by
  obtain ⟨f, v, hDf, hfC, _, rfl⟩ := (HXP1BLKAux.memBlock χ).1 hS
  rw [labF_pf]
  have hCl := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hHC : IsCl (P1T51B.swapC χ) m (C.image (P1T51B.H χ m)) :=
    (HXP1T51BAux.halfStep_cluster_iff χ hm hCl).2 hC
  have hD : Dset (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m)) ⊆ f.image (P1T51B.H χ m) :=
    (HXP1BLKAux.dposCriterion χ hm ρ hCl hfC).1 hDf
  exact firstCl_eq (HXP1BLKAux.firstOfD (P1T51B.swapC χ) hirr hm hρ hHC hD (Finset.image_subset_image hfC))

private theorem first_exists_full (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m)
    {ρ : Label → ℕ} (hρ : IsLabOrd cs χ m ρ) {S' : Face} (hS' : S' ∈ cpfL cs χ m) {S : Face} (hSS : S ⊆ S') :
    IsFirst χ m ρ (firstCl χ m ρ (labF S)) (labF S) := by
  obtain ⟨f', z, hf', rfl⟩ := (HXP1BLKAux.memFull χ).1 hS'
  have hsub : labF S ⊆ f' := by
    have h := labF_mono hSS
    rw [labF_pf] at h
    exact h
  obtain ⟨C, hC⟩ := HXP1T51BAux.first_cluster χ hirr hm hρ (gammaP_sub hf' hsub)
  rw [firstCl_eq hC]
  exact hC

private theorem first_exists_pos (hirr : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m)
    {ρ : Label → ℕ} (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) {S' : Face} (hS' : S' ∈ P1T51B.cpfPos cs χ m)
    {S : Face} (hSS : S ⊆ S') :
    IsFirst (P1T51B.swapC χ) m ρ (firstCl (P1T51B.swapC χ) m ρ ((labF S).image (P1T51B.H χ m)))
      ((labF S).image (P1T51B.H χ m)) := by
  obtain ⟨f', z, hf', _, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hS'
  have hsub : labF S ⊆ f' := by
    have h := labF_mono hSS
    rw [labF_pf] at h
    exact h
  have hg : labF S ∈ gammaP χ m := gammaP_sub hf' hsub
  have hgl : labF S ⊆ labelsM cs m := ((HXP1T51BAux.face_iff χ).1 hg).1
  have hg' : (labF S).image (P1T51B.H χ m) ∈ gammaP (P1T51B.swapC χ) m :=
    (HXP1T51BAux.halfStep_face_iff χ hm hgl).2 hg
  obtain ⟨C, hC⟩ := HXP1T51BAux.first_cluster (P1T51B.swapC χ) hirr hm hρ hg'
  rw [firstCl_eq hC]
  exact hC

set_option maxHeartbeats 1000000 in
open Classical in
/-- The bookkeeping of the stages for the full flat subcomplex and the blocks with base flat in `Y`. -/
private theorem stageOKFull (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : Label → ℕ) (hρ : IsLabOrd cs χ m ρ) (Y : Submodule ℝ (B →₀ ℝ)) :
    StageOK cs Y (cpfFlatF cs χ m Y) (blkF cs χ m ρ (· ≤ Y)) (stgFull χ m ρ) := by
  obtain ⟨hsub, hcov, hdis, _, _, hleast, _⟩ := P1BLK.unitProof_P1BLK.2.1 B W M cs hirr χ m hm ρ hρ
  have memL : ∀ {S : Face}, S ∈ cpfFlatF cs χ m Y → S ∈ cpfL cs χ m := fun hS => by
    unfold cpfFlatF at hS
    exact (Finset.mem_filter.mp hS).1
  have ptsY : ∀ {S : Face}, S ∈ cpfFlatF cs χ m Y → ∀ v ∈ S, v.pt ∈ Y := fun hS => by
    unfold cpfFlatF at hS
    exact (Finset.mem_filter.mp hS).2
  have hblk : ∀ C u, IsCl χ m C → ∀ S ∈ P1BLK.parkBlock cs χ (Dset χ m ρ C) C u,
      stgFull χ m ρ S = lexRank χ m ρ C := fun C u hC S hS => by
    unfold stgFull
    rw [firstCl_blockF hirr hm hρ hC hS]
  have hmono : ∀ S S' : Face, S' ∈ cpfFlatF cs χ m Y → S ⊆ S' → stgFull χ m ρ S ≤ stgFull χ m ρ S' := by
    intro S S' hS' hSS
    exact first_mono (first_exists_full hirr hm hρ (memL hS') hSS)
      (first_exists_full hirr hm hρ (memL hS') (Finset.Subset.refl _)) (labF_mono hSS)
  refine ⟨?_, ?_, ?_, ?_, hmono, ?_, ?_⟩
  · intro n _ F
    unfold stgFull
    rw [labF_act]
  · rintro A ⟨C, u, hC, rfl, _⟩ S hS S' hS'
    rw [hblk C u hC S hS, hblk C u hC S' hS']
  · intro S hS
    obtain ⟨C, u, hC, hSC⟩ := hcov S (memL hS)
    exact ⟨_, ⟨C, u, hC, rfl, (spanPts_le_iff _ _).2 fun v hv =>
      ptsY hS v ((hleast C u hC).2 S hSC hv)⟩, hSC⟩
  · rintro A ⟨C, u, hC, rfl, _⟩ A' ⟨C', u', hC', rfl, _⟩ S hS hS'
    exact (hdis C C' u u' S hC hC' hS hS').2
  · rintro A ⟨C, u, hC, rfl, _⟩ S S' hS hS' hSS hle
    obtain ⟨C', u', hC', hS'C⟩ := hcov S' (memL hS')
    have e1 := hblk C u hC S hS
    have e2 := hblk C' u' hC' S' hS'C
    have hge := hmono S S' hS' hSS
    have hCC : C' = C := lexRank_inj hρ hC' hC (by omega)
    subst hCC
    rw [subBlock χ hS hS'C hSS]
    exact hS'C
  · exact (cpfL cs χ m).powerset.finite_toSet.subset (by
      rintro A ⟨C, u, hC, rfl, _⟩
      exact Finset.mem_powerset.mpr (hsub C u hC))

set_option maxHeartbeats 1000000 in
open Classical in
/-- The bookkeeping of the stages for the positive flat subcomplex and the positive blocks with base flat in `Y`
(stages in the exchanged frame, through the half-step). -/
private theorem stageOKPositive (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : Label → ℕ) (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) (Y : Submodule ℝ (B →₀ ℝ)) :
    StageOK cs Y (cpfFlatP cs χ m Y) (blkP cs χ m ρ (· ≤ Y)) (stgPos χ m ρ) := by
  obtain ⟨_, _, hsub, hcov, hdis, _, _, hleast, _⟩ := P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm ρ hρ
  have memP : ∀ {S : Face}, S ∈ cpfFlatP cs χ m Y → S ∈ P1T51B.cpfPos cs χ m := fun hS => by
    unfold cpfFlatP at hS
    exact (Finset.mem_filter.mp hS).1
  have ptsY : ∀ {S : Face}, S ∈ cpfFlatP cs χ m Y → ∀ v ∈ S, v.pt ∈ Y := fun hS => by
    unfold cpfFlatP at hS
    exact (Finset.mem_filter.mp hS).2
  have hblk : ∀ C u, IsCl χ m C → ∀ S ∈ P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ C) C u,
      stgPos χ m ρ S = lexRank (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m)) := fun C u hC S hS => by
    unfold stgPos
    rw [firstCl_blockP hirr hm hρ hC hS]
  have hmono : ∀ S S' : Face, S' ∈ cpfFlatP cs χ m Y → S ⊆ S' → stgPos χ m ρ S ≤ stgPos χ m ρ S' := by
    intro S S' hS' hSS
    exact first_mono (first_exists_pos hirr hm hρ (memP hS') hSS)
      (first_exists_pos hirr hm hρ (memP hS') (Finset.Subset.refl _))
      (Finset.image_subset_image (labF_mono hSS))
  refine ⟨?_, ?_, ?_, ?_, hmono, ?_, ?_⟩
  · intro n _ F
    unfold stgPos
    rw [labF_act]
  · rintro A ⟨C, u, hC, rfl, _⟩ S hS S' hS'
    rw [hblk C u hC.1 S hS, hblk C u hC.1 S' hS']
  · intro S hS
    obtain ⟨C, u, hC, hSC⟩ := hcov S (memP hS)
    exact ⟨_, ⟨C, u, hC, rfl, (spanPts_le_iff _ _).2 fun v hv =>
      ptsY hS v ((hleast C u hC).2 S hSC hv)⟩, hSC⟩
  · rintro A ⟨C, u, hC, rfl, _⟩ A' ⟨C', u', hC', rfl, _⟩ S hS hS'
    exact (hdis C C' u u' S hC hC' hS hS').2
  · rintro A ⟨C, u, hC, rfl, _⟩ S S' hS hS' hSS hle
    obtain ⟨C', u', hC', hS'C⟩ := hcov S' (memP hS')
    have e1 := hblk C u hC.1 S hS
    have e2 := hblk C' u' hC'.1 S' hS'C
    have hge := hmono S S' hS' hSS
    have l1 := HXP1T51BAux.P1MIN3.cl_sub_labels hC'.1
    have l2 := HXP1T51BAux.P1MIN3.cl_sub_labels hC.1
    have hH : C'.image (P1T51B.H χ m) = C.image (P1T51B.H χ m) :=
      lexRank_inj hρ ((HXP1T51BAux.halfStep_cluster_iff χ hm l1).2 hC'.1)
        ((HXP1T51BAux.halfStep_cluster_iff χ hm l2).2 hC.1) (by omega)
    have hCC : C' = C := Finset.Subset.antisymm
      ((HXP1T51BAux.halfStep_image_subset χ hm l1 l2).1 fun x hx => (Finset.ext_iff.mp hH x).1 hx)
      ((HXP1T51BAux.halfStep_image_subset χ hm l2 l1).1 fun x hx => (Finset.ext_iff.mp hH x).2 hx)
    subst hCC
    rw [subBlock χ hS hS'C hSS]
    exact hS'C
  · exact (P1T51B.cpfPos cs χ m).powerset.finite_toSet.subset (by
      rintro A ⟨C, u, hC, rfl, _⟩
      exact Finset.mem_powerset.mpr (hsub C u hC))

end Stages

section Assembly2

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

open Classical in
/-- (top) the piece has a top face;
(cancel) the determinant orientation of the top faces of the piece is a relative cycle (at every codimension-one face of
the piece the orientation terms of the boundary cancel); (rank1) the relative top cycles of the piece are the integer
multiples of one of them; (relvan) the relative homology of the piece vanishes in degree `d - 1`: a chain of degree
`d - 1` supported on the piece whose boundary vanishes on the piece is, on the piece, the boundary of a chain of degree
`d` supported on the piece. -/
private def BlockGeo2 (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset Face) (A : Block) (d : ℤ) : Prop :=
  (∃ F : faces K d, F.1 ∈ A) ∧
  (∀ G : faces K (d - 1), G.1 ∈ A →
      bd K d (d - 1) (fun F : faces K d => if F.1 ∈ A then oY Y F.1 else 0) G = 0) ∧
  (∃ γ : Chains K d, ∀ z : Chains K d, (∀ F : faces K d, z F ≠ 0 → F.1 ∈ A) →
      (∀ G : faces K (d - 1), G.1 ∈ A → bd K d (d - 1) z G = 0) → ∃ c : ℤ, z = c • γ) ∧
  (∀ b : Chains K (d - 1), (∀ G : faces K (d - 1), b G ≠ 0 → G.1 ∈ A) →
      (∀ H : faces K (d - 1 - 1), H.1 ∈ A → bd K (d - 1) (d - 1 - 1) b H = 0) →
      ∃ y : Chains K d, (∀ F : faces K d, y F ≠ 0 → F.1 ∈ A) ∧
        ∀ G : faces K (d - 1), G.1 ∈ A → bd K d (d - 1) y G = b G)

set_option maxHeartbeats 2000000 in
open Classical in
/-- `GeoO` from the bookkeeping of the stages, the non-zero orientation and the block-local input: the stage clauses
(stage of a block = stage of any of its faces; `Fa A` a top face of the piece); (rel) the part on a block `A` of stage
`k` of a top cycle supported up to stage `k` is a relative cycle of the piece, so it and the orientation of the piece are
multiples of one relative cycle, and the orientation, with values `±1`, is `±` that cycle; (lift) the orientation of the
piece minus a filling, in the earlier stages, of its boundary (which lives on the earlier stages). -/
private theorem geoO_of_stage2 (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset Face) (hK : IsComplex K) (Bl : Set Block)
    (d : ℤ) (stgF : Face → ℕ) (hst : StageOK cs Y K Bl stgF)
    (hor : ∀ t : faces K d, oY Y t.1 ≠ 0)
    (hgeo : ∀ A ∈ Bl, BlockGeo2 Y K A d) : GeoO cs Y K Bl d := by
  obtain ⟨hinv, hconst, hcov, hdisj, hmono, hloc, hfin⟩ := hst
  have memK : ∀ {i : ℤ} (t : faces K i), t.1 ∈ K := fun t => (Finset.mem_filter.mp t.2).1
  let stgB : Block → ℕ := fun A => stgF (Classical.epsilon fun S => S ∈ A)
  let Fa : Block → Face := fun A => if h : ∃ F : faces K d, F.1 ∈ A then (Classical.choose h).1 else ∅
  have hne : ∀ A ∈ Bl, ∃ S, S ∈ A := fun A hA => by
    obtain ⟨F, hF⟩ := (hgeo A hA).1
    exact ⟨F.1, hF⟩
  have hstB : ∀ A ∈ Bl, ∀ S ∈ A, stgB A = stgF S := fun A hA S hS =>
    hconst A hA _ (Classical.epsilon_spec (hne A hA)) S hS
  have hFa : ∀ A ∈ Bl, Fa A ∈ faces K d ∧ Fa A ∈ A := by
    intro A hA
    have h := (hgeo A hA).1
    simp only [Fa, dif_pos h]
    exact ⟨(Classical.choose h).2, Classical.choose_spec h⟩
  have hvan := vanish_of_relvan K hK Bl d stgF hconst hcov hdisj hmono hloc hfin (fun A hA => (hgeo A hA).2.2.2)
  refine ⟨stgF, stgB, Fa, hinv, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn A hA
    obtain ⟨S₀, hS₀⟩ := hne A hA
    have hne' : ∃ S, S ∈ blockAct cs n A :=
      ⟨S₀.image (P1BLK.actVtx cs n), (mem_blockAct_iff cs n A _).2 ⟨S₀, hS₀, rfl⟩⟩
    obtain ⟨S, hS, hSe⟩ := (mem_blockAct_iff cs n A _).1 (Classical.epsilon_spec hne')
    change stgF (Classical.epsilon fun S => S ∈ blockAct cs n A) = stgB A
    rw [← hSe, hinv n hn S, hstB A hA S hS]
  · intro A hA
    obtain ⟨h1, h2⟩ := hFa A hA
    exact ⟨h1, h2, (hstB A hA _ h2).symm, hor ⟨Fa A, h1⟩⟩
  · intro t
    obtain ⟨A, hA, htA⟩ := hcov t.1 (memK t)
    exact ⟨A, hA, htA, hstB A hA t.1 htA⟩
  · -- (rel)
    intro k z hz hzLt A hA hAk
    obtain ⟨-, hcan, ⟨γ, hγ⟩, -⟩ := hgeo A hA
    let zA : Chains K d := fun t => if t.1 ∈ A then z t else 0
    let oA : Chains K d := fun t => if t.1 ∈ A then oY Y t.1 else 0
    have hzA : ∀ F : faces K d, zA F ≠ 0 → F.1 ∈ A := fun F hF => by
      by_contra hn
      exact hF (by simp only [zA, if_neg hn])
    have hoA : ∀ F : faces K d, oA F ≠ 0 → F.1 ∈ A := fun F hF => by
      by_contra hn
      exact hF (by simp only [oA, if_neg hn])
    have hzrel : ∀ G : faces K (d - 1), G.1 ∈ A → bd K d (d - 1) zA G = 0 := by
      intro G hG
      have h0 := congrFun hz G
      rw [F4.RelChain.bd_apply_sum] at h0 ⊢
      refine Eq.trans (Finset.sum_congr rfl fun F _ => ?_) h0
      by_cases hFA : F.1 ∈ A
      · simp only [zA, if_pos hFA]
      · simp only [zA, if_neg hFA, mul_zero]
        by_cases hzF : z F = 0
        · rw [hzF, mul_zero]
        · by_cases hm0 : bdMatrix K d (d - 1) G F = 0
          · rw [hm0, zero_mul]
          · exfalso
            have hGF : G.1 ⊆ F.1 := sub_of_bdMatrix_ne_zero K d G F hm0
            have hFk : stgF F.1 < k + 1 := hzLt F hzF
            have hGk : stgF G.1 = k := by rw [← hAk, hstB A hA G.1 hG]
            exact hFA (hloc A hA G.1 F.1 hG (memK F) hGF (by omega))
    obtain ⟨c, hc⟩ := hγ zA hzA hzrel
    obtain ⟨c', hc'⟩ := hγ oA hoA hcan
    obtain ⟨hFad, hFaA⟩ := hFa A hA
    have hoF : oA ⟨Fa A, hFad⟩ = oY Y (Fa A) := by simp only [oA, if_pos hFaA]
    have hsq := oY_mul_self Y (Fa A) (hor ⟨Fa A, hFad⟩)
    have hc'F : oY Y (Fa A) = c' * γ ⟨Fa A, hFad⟩ := by
      rw [← hoF, hc']
      rfl
    have hunit : c' * (γ ⟨Fa A, hFad⟩ * oY Y (Fa A)) = 1 := by
      rw [← mul_assoc, ← hc'F, hsq]
    have hc'sq : c' * c' = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hunit with h | h <;> rw [h] <;> norm_num
    refine ⟨c * c', fun t ht => ?_⟩
    have h1 : zA t = c * γ t := by
      rw [hc]
      rfl
    have h2 : oA t = c' * γ t := by
      rw [hc']
      rfl
    simp only [zA, oA, if_pos ht] at h1 h2
    rw [h1, h2]
    linear_combination (-(c * γ t)) * hc'sq
  · -- (lift)
    intro A hA
    obtain ⟨-, hcan, -, -⟩ := hgeo A hA
    have stA : ∀ (A' : Block), A' ∈ Bl → ∀ t : faces K d, t.1 ∈ A' → stgF t.1 = stgB A' := fun A' hA' t ht =>
      (hstB A' hA' t.1 ht).symm
    let oA : Chains K d := fun t => if t.1 ∈ A then oY Y t.1 else 0
    have hw : bd K d (d - 1) oA ∈ LtF K (d - 1) stgF (stgB A) := by
      intro G hG
      by_contra hlt
      apply hG
      by_cases hex : ∃ F : faces K d, F.1 ∈ A ∧ G.1 ⊆ F.1
      · obtain ⟨F, hFA, hGF⟩ := hex
        obtain ⟨A'', hA'', hGA''⟩ := hcov G.1 (memK G)
        have hFst := stA A hA F hFA
        have hle := hmono G.1 F.1 (memK F) hGF
        have hGk : stgF G.1 = stgB A := by omega
        have hFA'' : F.1 ∈ A'' := hloc A'' hA'' G.1 F.1 hGA'' (memK F) hGF (by omega)
        have hAA : A'' = A := hdisj A'' hA'' A hA F.1 hFA'' hFA
        rw [hAA] at hGA''
        exact hcan G hGA''
      · rw [F4.RelChain.bd_apply_sum]
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hsA : s.1 ∈ A
        · by_cases hb : bdMatrix K d (d - 1) G s = 0
          · rw [hb, zero_mul]
          · exact absurd ⟨s, hsA, sub_of_bdMatrix_ne_zero K d G s hb⟩ hex
        · simp only [oA, if_neg hsA, mul_zero]
    obtain ⟨y, hyLt, hyb⟩ := hvan (stgB A) oA hw
    refine ⟨oA - y, ?_, ?_, ?_⟩
    · rw [map_sub, hyb, sub_self]
    · refine sub_mem ?_ (show y ∈ LtF K d stgF (stgB A + 1) from fun t ht => Nat.lt_succ_of_lt (hyLt t ht))
      intro t ht
      have htA : t.1 ∈ A := by
        by_contra hn
        exact ht (by simp only [oA, if_neg hn])
      rw [stA A hA t htA]
      exact Nat.lt_succ_self _
    · intro A' hA' hst t ht
      have hyt : y t = 0 := by
        by_contra hne
        have h1 := hyLt t hne
        rw [stA A' hA' t ht, hst] at h1
        exact lt_irrefl _ h1
      change oA t - y t = _
      rw [hyt, sub_zero]
      by_cases hAA : A' = A
      · have htA : t.1 ∈ A := hAA ▸ ht
        simp only [oA, if_pos htA, if_pos hAA]
      · have htA : t.1 ∉ A := fun htA => hAA (hdisj A' hA' A hA t.1 ht htA)
        simp only [oA, if_neg htA, if_neg hAA]

end Assembly2

section Join

variable {B : Type}

local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

/-- The sign twist of the join with a face `P`: `θ_P(T) = ∏_{x ∈ T} sign(P, x)`. -/
private noncomputable def twP (P T : Face) : ℤ := ∏ x ∈ T, F1.sign P x

private theorem twP_sq (P T : Face) : twP P T * twP P T = 1 := by
  unfold twP
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun x _ => by
    unfold F1.sign
    rw [← mul_pow]
    norm_num

/-- The boundary coefficient of two vertex sets (the entry of `bdMatrix` at faces with these vertex sets). -/
private noncomputable def bdv (t s : Face) : ℤ := ∑ v ∈ s, if s.erase v = t then F1.sign s v else 0

private theorem bdMatrix_eq_bdv (K : Finset Face) (i j : ℤ) (t : faces K j) (s : faces K i) :
    bdMatrix K i j t s = bdv t.1 s.1 := rfl

private theorem union_cancel {X X' P : Face} (h : Disjoint X P) (h' : Disjoint X' P) (e : X ∪ P = X' ∪ P) :
    X = X' := by
  rw [← Finset.union_sdiff_cancel_right h, e, Finset.union_sdiff_cancel_right h']

/-- The boundary coefficients of the join with `P`, against those of the link, up to the sign twist. -/
private theorem bdv_join (P T T' : Face) (hT : Disjoint T P) (hT' : Disjoint T' P) :
    bdv (T' ∪ P) (T ∪ P) * twP P T = twP P T' * bdv T' T := by
  unfold bdv
  rw [Finset.sum_union hT, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  have hPzero : ∑ v ∈ P, (if (T ∪ P).erase v = T' ∪ P then F1.sign (T ∪ P) v else 0) * twP P T = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [if_neg, zero_mul]
    intro h
    have hv' : v ∈ (T ∪ P).erase v := by
      rw [h]
      exact Finset.mem_union_right _ hv
    exact Finset.notMem_erase v _ hv'
  rw [hPzero, add_zero]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvP : v ∉ P := Finset.disjoint_left.mp hT hv
  have herase : (T ∪ P).erase v = T.erase v ∪ P := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvP]
  by_cases h : T.erase v = T'
  · rw [if_pos (by rw [herase, h]), if_pos h]
    have hsign : F1.sign (T ∪ P) v = F1.sign T v * F1.sign P v := F1.Chain.sign_union T P v hT
    have hprod : twP P T = F1.sign P v * twP P T' := by
      unfold twP
      rw [← h, Finset.mul_prod_erase T (fun x => F1.sign P x) hv]
    have hs : F1.sign P v * F1.sign P v = 1 := by
      unfold F1.sign
      rw [← mul_pow]
      norm_num
    rw [hsign, hprod]
    linear_combination (F1.sign T v * twP P T') * hs
  · have hne : ¬ (T ∪ P).erase v = T' ∪ P := by
      intro h'
      apply h
      rw [herase] at h'
      exact union_cancel (Finset.disjoint_of_subset_left (Finset.erase_subset v T) hT) hT' h'
    rw [if_neg hne, if_neg h, zero_mul, mul_zero]

/-- Extension by zero of a chain to all vertex sets. -/
private noncomputable def extC {K : Finset Face} {i : ℤ} (c : Chains K i) (S : Face) : ℤ :=
  if h : S ∈ faces K i then c ⟨S, h⟩ else 0

private theorem extC_val {K : Finset Face} {i : ℤ} (c : Chains K i) (S : faces K i) : extC c S.1 = c S := by
  unfold extC
  rw [dif_pos S.2]

private theorem extC_val' {K : Finset Face} {i : ℤ} (c : Chains K i) (S : Face) (h : S ∈ faces K i) :
    extC c S = c ⟨S, h⟩ := by
  unfold extC
  rw [dif_pos h]

private theorem join_mem (K L : Finset Face) (P : Face) (hLK : ∀ T ∈ L, T ∪ P ∈ K)
    (hLP : ∀ T ∈ L, Disjoint T P) {i j : ℤ} (hij : i = j + P.card) (T : faces L j) : T.1 ∪ P ∈ faces K i := by
  obtain ⟨hTL, hTc⟩ := Finset.mem_filter.mp T.2
  refine Finset.mem_filter.mpr ⟨hLK T.1 hTL, ?_⟩
  rw [Finset.card_union_of_disjoint (hLP T.1 hTL)]
  push_cast
  omega

set_option maxHeartbeats 1000000 in
/-- The boundary of a chain supported on the faces `T ∪ P` of `K` lying in `A` (`T ∈ L`, disjoint from `P`), at a face
`T' ∪ P`, is the twisted boundary on `L` of the twisted chain. -/
private theorem bd_join (K L : Finset Face) (P : Face) (A : Block)
    (hKA : ∀ S ∈ K, S ∈ A → ∃ T ∈ L, T ∪ P = S)
    (hLK : ∀ T ∈ L, T ∪ P ∈ K) (hLP : ∀ T ∈ L, Disjoint T P)
    (i₁ i₀ j₁ j₀ : ℤ) (h1 : i₁ = j₁ + P.card) (h0 : i₀ = j₀ + P.card)
    (c : Chains K i₁) (hc : ∀ F : faces K i₁, c F ≠ 0 → F.1 ∈ A)
    (G : faces K i₀) (T' : faces L j₀) (hG : G.1 = T'.1 ∪ P) :
    bd K i₁ i₀ c G = twP P T'.1 * bd L j₁ j₀ (fun T => twP P T.1 * extC c (T.1 ∪ P)) T' := by
  rw [F4.RelChain.bd_apply_sum, F4.RelChain.bd_apply_sum, Finset.mul_sum]
  symm
  let e : faces L j₁ → faces K i₁ := fun T => ⟨T.1 ∪ P, join_mem K L P hLK hLP h1 T⟩
  have he : Function.Injective e := by
    intro T₁ T₂ h
    have h' : T₁.1 ∪ P = T₂.1 ∪ P := congrArg Subtype.val h
    exact Subtype.ext (union_cancel (hLP T₁.1 (Finset.mem_filter.mp T₁.2).1)
      (hLP T₂.1 (Finset.mem_filter.mp T₂.2).1) h')
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro F hF
    show bdMatrix K i₁ i₀ G F * c F = 0
    by_cases hcF : c F = 0
    · rw [hcF, mul_zero]
    · exfalso
      apply hF
      have hFA := hc F hcF
      obtain ⟨hFK, hFc⟩ := Finset.mem_filter.mp F.2
      obtain ⟨T, hTL, hTF⟩ := hKA F.1 hFK hFA
      have hTP := hLP T hTL
      have hTmem : T ∈ faces L j₁ := by
        refine Finset.mem_filter.mpr ⟨hTL, ?_⟩
        have hcard : (F.1.card : ℤ) = (T.card : ℤ) + (P.card : ℤ) := by
          rw [← hTF, Finset.card_union_of_disjoint hTP]
          push_cast
          ring
        omega
      exact ⟨⟨T, hTmem⟩, Subtype.ext hTF⟩
  · intro T
    have hTP := hLP T.1 (Finset.mem_filter.mp T.2).1
    have hT'P := hLP T'.1 (Finset.mem_filter.mp T'.2).1
    have hext : extC c (T.1 ∪ P) = c (e T) := extC_val c (e T)
    have hid := bdv_join P T.1 T'.1 hTP hT'P
    have hsq := twP_sq P T.1
    change twP P T'.1 * (bdMatrix L j₁ j₀ T' T * (twP P T.1 * extC c (T.1 ∪ P))) =
      bdMatrix K i₁ i₀ G (e T) * c (e T)
    rw [hext, bdMatrix_eq_bdv, bdMatrix_eq_bdv]
    change twP P T'.1 * (bdv T'.1 T.1 * (twP P T.1 * c (e T))) = bdv G.1 (T.1 ∪ P) * c (e T)
    rw [hG]
    linear_combination (-(twP P T.1 * c (e T))) * hid + (bdv (T'.1 ∪ P) (T.1 ∪ P) * c (e T)) * hsq

set_option maxHeartbeats 1000000 in
/-- Relative vanishing of a block piece from the homology of its link factor: if the faces of `K` in `A` are the sets
`T ∪ P` (`T ∈ L`, disjoint from `P`) and `L` has no homology in degree `j`, then every relative cycle of degree
`j + |P|` supported on the piece is, on the piece, the boundary of a chain supported on the piece. -/
private theorem relvan_of_link (K L : Finset Face) (P : Face) (A : Block)
    (hKA : ∀ S ∈ K, S ∈ A → ∃ T ∈ L, T ∪ P = S)
    (hLK : ∀ T ∈ L, T ∪ P ∈ K) (hLA : ∀ T ∈ L, T ∪ P ∈ A) (hLP : ∀ T ∈ L, Disjoint T P)
    (j : ℤ) (hH : Subsingleton (homology L j))
    (k₁ k₀ k₂ : ℤ) (hk₁ : k₁ = j + 1 + P.card) (hk₀ : k₀ = j + P.card) (hk₂ : k₂ = j - 1 + P.card)
    (b : Chains K k₀) (hb : ∀ G : faces K k₀, b G ≠ 0 → G.1 ∈ A)
    (hcyc : ∀ H : faces K k₂, H.1 ∈ A → bd K k₀ k₂ b H = 0) :
    ∃ y : Chains K k₁, (∀ F : faces K k₁, y F ≠ 0 → F.1 ∈ A) ∧
      ∀ G : faces K k₀, G.1 ∈ A → bd K k₁ k₀ y G = b G := by
  classical
  have memL : ∀ {k : ℤ} (T : faces L k), T.1 ∈ L := fun T => (Finset.mem_filter.mp T.2).1
  -- the twisted chain on `L`
  let β : Chains L j := fun T => twP P T.1 * extC b (T.1 ∪ P)
  have hβ : bd L j (j - 1) β = 0 := by
    funext T'
    let G : faces K k₂ := ⟨T'.1 ∪ P, join_mem K L P hLK hLP hk₂ T'⟩
    have h := bd_join K L P A hKA hLK hLP k₀ k₂ j (j - 1) hk₀ hk₂ b hb G T' rfl
    rw [hcyc G (hLA T'.1 (memL T'))] at h
    have hsq := twP_sq P T'.1
    change bd L j (j - 1) β T' = 0
    have h' : (0 : ℤ) = twP P T'.1 * bd L j (j - 1) β T' := h
    linear_combination (-(twP P T'.1)) * h' + (-(bd L j (j - 1) β T')) * hsq
  -- `β` is a boundary on `L`
  have hmem : β ∈ LinearMap.ker (bd L j (j - 1)) := LinearMap.mem_ker.mpr hβ
  have h0 := Subsingleton.elim (Submodule.Quotient.mk ⟨β, hmem⟩ : homology L j) 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  obtain ⟨η, hη⟩ := LinearMap.mem_range.mp h0
  -- the chain on the piece
  let y : Chains K k₁ := fun F => if F.1 ∈ A then twP P (F.1 \ P) * extC η (F.1 \ P) else 0
  refine ⟨y, fun F hF => ?_, fun G hGA => ?_⟩
  · by_contra hn
    exact hF (by simp only [y, if_neg hn])
  · obtain ⟨hGK, hGc⟩ := Finset.mem_filter.mp G.2
    obtain ⟨T, hTL, hTG⟩ := hKA G.1 hGK hGA
    have hTP := hLP T hTL
    have hTmem : T ∈ faces L j := by
      refine Finset.mem_filter.mpr ⟨hTL, ?_⟩
      have hcard : (G.1.card : ℤ) = (T.card : ℤ) + (P.card : ℤ) := by
        rw [← hTG, Finset.card_union_of_disjoint hTP]
        push_cast
        ring
      omega
    let T' : faces L j := ⟨T, hTmem⟩
    have hy : ∀ F : faces K k₁, y F ≠ 0 → F.1 ∈ A := fun F hF => by
      by_contra hn
      exact hF (by simp only [y, if_neg hn])
    have h := bd_join K L P A hKA hLK hLP k₁ k₀ (j + 1) j hk₁ hk₀ y hy G T' hTG.symm
    -- the twisted chain of `y` is `η`
    have hyη : (fun T₁ : faces L (j + 1) => twP P T₁.1 * extC y (T₁.1 ∪ P)) = η := by
      funext T₁
      show twP P T₁.1 * extC y (T₁.1 ∪ P) = η T₁
      have hT₁P := hLP T₁.1 (memL T₁)
      have hmemK : T₁.1 ∪ P ∈ faces K k₁ := join_mem K L P hLK hLP hk₁ T₁
      have hval : extC y (T₁.1 ∪ P) = twP P T₁.1 * η T₁ := by
        rw [extC_val' y (T₁.1 ∪ P) hmemK]
        change (if T₁.1 ∪ P ∈ A then twP P ((T₁.1 ∪ P) \ P) * extC η ((T₁.1 ∪ P) \ P) else 0) = _
        rw [if_pos (hLA T₁.1 (memL T₁)), Finset.union_sdiff_cancel_right hT₁P, extC_val η T₁]
      rw [hval, ← mul_assoc, twP_sq, one_mul]
    rw [hyη] at h
    have hηT : bd L (j + 1) j η T' = β T' := congrFun hη T'
    rw [hηT] at h
    have hbT : extC b (T ∪ P) = b G := by
      rw [hTG]
      exact extC_val b G
    rw [h]
    change twP P T * (twP P T * extC b (T ∪ P)) = b G
    rw [show extC b (T ∪ P) = b G from hbT, ← mul_assoc, twP_sq, one_mul]

/-- The top-face and relative-vanishing clauses of a block piece from the homology of its link factor `L` (a homology
sphere of dimension `e - x - 1`, `x = |P|`): the faces of `K` in `A` are the sets `T ∪ P`, `T ∈ L`. -/
private theorem topRel_of_link (K L : Finset Face) (P : Face) (A : Block)
    (hset : ∀ S, (S ∈ A ∧ S ∈ K) ↔ ∃ T ∈ L, T ∪ P = S)
    (hLP : ∀ T ∈ L, Disjoint T P)
    (e x : ℤ) (hx : x = P.card)
    (hvan : ∀ k : ℤ, k ≠ e - x - 1 → Subsingleton (homology L k))
    (hrank : Module.finrank ℤ (homology L (e - x - 1)) = 1) :
    (∃ F : faces K (e - 1), F.1 ∈ A) ∧
    (∀ b : Chains K (e - 1 - 1), (∀ G : faces K (e - 1 - 1), b G ≠ 0 → G.1 ∈ A) →
      (∀ H : faces K (e - 1 - 1 - 1), H.1 ∈ A → bd K (e - 1 - 1) (e - 1 - 1 - 1) b H = 0) →
      ∃ y : Chains K (e - 1), (∀ F : faces K (e - 1), y F ≠ 0 → F.1 ∈ A) ∧
        ∀ G : faces K (e - 1 - 1), G.1 ∈ A → bd K (e - 1) (e - 1 - 1) y G = b G) := by
  have hKA : ∀ S ∈ K, S ∈ A → ∃ T ∈ L, T ∪ P = S := fun S hSK hSA => (hset S).1 ⟨hSA, hSK⟩
  have hLK : ∀ T ∈ L, T ∪ P ∈ K := fun T hT => ((hset (T ∪ P)).2 ⟨T, hT, rfl⟩).2
  have hLA : ∀ T ∈ L, T ∪ P ∈ A := fun T hT => ((hset (T ∪ P)).2 ⟨T, hT, rfl⟩).1
  refine ⟨?_, fun b hb hcyc => relvan_of_link K L P A hKA hLK hLA hLP (e - 1 - 1 - (P.card : ℤ))
    (hvan _ (by omega)) (e - 1) (e - 1 - 1) (e - 1 - 1 - 1) (by omega) (by omega) (by omega) b hb hcyc⟩
  by_cases hex : ∃ T : faces L (e - x - 1), True
  · obtain ⟨T, -⟩ := hex
    exact ⟨⟨T.1 ∪ P, join_mem K L P hLK hLP (by omega) T⟩, hLA T.1 (Finset.mem_filter.mp T.2).1⟩
  · exfalso
    haveI hemp : IsEmpty (faces L (e - x - 1)) := ⟨fun T => hex ⟨T, trivial⟩⟩
    haveI hsub : Subsingleton (homology L (e - x - 1)) := by
      constructor
      intro a c
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      congr 1
      exact Subtype.ext (funext fun T => hemp.elim T)
    have h0 := Module.finrank_zero_of_subsingleton (R := ℤ) (M := homology L (e - x - 1))
    omega

set_option maxHeartbeats 1000000 in
/-- The relative top cycles of a block piece are the integer multiples of one of them, from the homology of its link
factor `L` (free of rank one in its top degree `e - x - 1`, and `L` has no face above that degree). -/
private theorem rank1_of_link (K L : Finset Face) (P : Face) (A : Block)
    (hset : ∀ S, (S ∈ A ∧ S ∈ K) ↔ ∃ T ∈ L, T ∪ P = S)
    (hLP : ∀ T ∈ L, Disjoint T P)
    (e x : ℤ) (hx : x = P.card) (hKdim : ∀ S ∈ K, (S.card : ℤ) ≤ e)
    (hfree : Module.Free ℤ (homology L (e - x - 1))) (hfin : Module.Finite ℤ (homology L (e - x - 1)))
    (hrank : Module.finrank ℤ (homology L (e - x - 1)) = 1) :
    ∃ γ : Chains K (e - 1), ∀ z : Chains K (e - 1), (∀ F : faces K (e - 1), z F ≠ 0 → F.1 ∈ A) →
      (∀ G : faces K (e - 1 - 1), G.1 ∈ A → bd K (e - 1) (e - 1 - 1) z G = 0) → ∃ c : ℤ, z = c • γ := by
  classical
  have hKA : ∀ S ∈ K, S ∈ A → ∃ T ∈ L, T ∪ P = S := fun S hSK hSA => (hset S).1 ⟨hSA, hSK⟩
  have hLK : ∀ T ∈ L, T ∪ P ∈ K := fun T hT => ((hset (T ∪ P)).2 ⟨T, hT, rfl⟩).2
  have hLA : ∀ T ∈ L, T ∪ P ∈ A := fun T hT => ((hset (T ∪ P)).2 ⟨T, hT, rfl⟩).1
  have memL : ∀ {k : ℤ} (T : faces L k), T.1 ∈ L := fun T => (Finset.mem_filter.mp T.2).1
  haveI := hfree
  haveI := hfin
  let bas := Module.finBasisOfFinrankEq ℤ (homology L (e - x - 1)) hrank
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (bas 0)
  have hnone : ∀ T : faces L (e - x - 1 + 1), False := by
    intro T
    have hTc := (Finset.mem_filter.mp T.2).2
    have hc := hKdim _ (hLK T.1 (memL T))
    rw [Finset.card_union_of_disjoint (hLP T.1 (memL T))] at hc
    push_cast at hc
    omega
  let γ : Chains K (e - 1) := fun F => if F.1 ∈ A then twP P (F.1 \ P) * extC g.1 (F.1 \ P) else 0
  refine ⟨γ, fun z hz hrel => ?_⟩
  let z' : Chains L (e - x - 1) := fun T => twP P T.1 * extC z (T.1 ∪ P)
  have hz' : bd L (e - x - 1) (e - x - 1 - 1) z' = 0 := by
    funext T'
    let G : faces K (e - 1 - 1) := ⟨T'.1 ∪ P, join_mem K L P hLK hLP (by omega) T'⟩
    have h := bd_join K L P A hKA hLK hLP (e - 1) (e - 1 - 1) (e - x - 1) (e - x - 1 - 1) (by omega) (by omega)
      z hz G T' rfl
    rw [hrel G (hLA T'.1 (memL T'))] at h
    have hsq := twP_sq P T'.1
    change bd L (e - x - 1) (e - x - 1 - 1) z' T' = 0
    have h' : (0 : ℤ) = twP P T'.1 * bd L (e - x - 1) (e - x - 1 - 1) z' T' := h
    linear_combination (-(twP P T'.1)) * h' + (-(bd L (e - x - 1) (e - x - 1 - 1) z' T')) * hsq
  have hmem : z' ∈ LinearMap.ker (bd L (e - x - 1) (e - x - 1 - 1)) := LinearMap.mem_ker.mpr hz'
  have hcls : (Submodule.Quotient.mk ⟨z', hmem⟩ : homology L (e - x - 1)) =
      (bas.repr (Submodule.Quotient.mk ⟨z', hmem⟩) 0) • bas 0 := by
    have h := bas.sum_repr (Submodule.Quotient.mk ⟨z', hmem⟩ : homology L (e - x - 1))
    rw [Fin.sum_univ_one] at h
    exact h.symm
  set c : ℤ := bas.repr (Submodule.Quotient.mk ⟨z', hmem⟩) 0 with hcdef
  have hz'g : z' = c • g.1 := by
    have h1 : (Submodule.Quotient.mk (⟨z', hmem⟩ - c • g) : homology L (e - x - 1)) = 0 := by
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hg, ← hcls, sub_self]
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h1
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp h1
    have hw0 : w = 0 := funext fun T => (hnone T).elim
    rw [hw0, map_zero] at hw
    have h2 : (0 : Chains L (e - x - 1)) = z' - c • g.1 := hw
    exact (sub_eq_zero.mp h2.symm)
  refine ⟨c, funext fun F => ?_⟩
  by_cases hFA : F.1 ∈ A
  · obtain ⟨hFK, hFc⟩ := Finset.mem_filter.mp F.2
    obtain ⟨T, hTL, hTF⟩ := hKA F.1 hFK hFA
    have hTP := hLP T hTL
    have hTmem : T ∈ faces L (e - x - 1) := by
      refine Finset.mem_filter.mpr ⟨hTL, ?_⟩
      have hcard : (F.1.card : ℤ) = (T.card : ℤ) + (P.card : ℤ) := by
        rw [← hTF, Finset.card_union_of_disjoint hTP]
        push_cast
        ring
      omega
    have hsd : F.1 \ P = T := by
      rw [← hTF, Finset.union_sdiff_cancel_right hTP]
    have hzT : z' ⟨T, hTmem⟩ = c * g.1 ⟨T, hTmem⟩ := congrFun hz'g ⟨T, hTmem⟩
    have hzF : extC z (T ∪ P) = z F := by
      rw [hTF]
      exact extC_val z F
    have hgT : extC g.1 T = g.1 ⟨T, hTmem⟩ := extC_val' g.1 T hTmem
    change z F = c * (if F.1 ∈ A then twP P (F.1 \ P) * extC g.1 (F.1 \ P) else 0)
    rw [if_pos hFA, hsd, hgT]
    change twP P T * extC z (T ∪ P) = c * g.1 ⟨T, hTmem⟩ at hzT
    rw [hzF] at hzT
    have hsq := twP_sq P T
    linear_combination (twP P T) * hzT + (-(z F)) * hsq
  · have hz0 : z F = 0 := by
      by_contra hne
      exact hFA (hz F hne)
    change z F = c * (if F.1 ∈ A then twP P (F.1 \ P) * extC g.1 (F.1 \ P) else 0)
    rw [if_neg hFA, hz0, mul_zero]

end Join

section FullTop

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W}

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

set_option maxHeartbeats 2000000 in
open Classical in
/-- the piece is `Δ(D) * L(X, Y)` relative to `∂Δ(D) * L(X, Y)`, and `L(X, Y)` has the
integral homology of a sphere of dimension `e - dim X - 1`. -/
private theorem topRelFull (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : Label → ℕ) (hρ : IsLabOrd cs χ m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y)
    (A : Block) (hA : A ∈ blkF cs χ m ρ (· ≤ Y)) :
    (∃ F : faces (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1), F.1 ∈ A) ∧
    (∀ b : Chains (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1 - 1),
      (∀ G : faces (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1 - 1), b G ≠ 0 → G.1 ∈ A) →
      (∀ H : faces (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1 - 1 - 1), H.1 ∈ A →
        bd (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1 - 1) ((Module.finrank ℝ Y : ℤ) - 1 - 1 - 1) b H = 0) →
      ∃ y : Chains (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1),
        (∀ F : faces (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1), y F ≠ 0 → F.1 ∈ A) ∧
        ∀ G : faces (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1 - 1), G.1 ∈ A →
          bd (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1) ((Module.finrank ℝ Y : ℤ) - 1 - 1) y G = b G) := by
  obtain ⟨C, u, hC, rfl, hspan⟩ := hA
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨hset, hvan, _, _, hrank⟩ :=
    (P7P37.unitProof_P7P37 B W M cs hirr χ m hm ρ hρ Y hY).2.1 C u hC hspan
  have hDg : Dset χ m ρ C ∈ gammaP χ m := gammaP_sub hC.1 (Finset.filter_subset _ _)
  have hx : (Module.finrank ℝ (P1BLC.spanPts (pf χ (Dset χ m ρ C) u)) : ℤ) = ((pf χ (Dset χ m ρ C) u).card : ℤ) := by
    rw [HXP1BLC2Aux.finrankPF cs χ hirr hm hDg u, P1FCP.pf_card]
  refine topRel_of_link (cpfFlatF cs χ m Y) (P7P37.blockLY cs χ (Dset χ m ρ C) C u Y) (pf χ (Dset χ m ρ C) u)
    (P1BLK.parkBlock cs χ (Dset χ m ρ C) C u) ?_ ?_ (Module.finrank ℝ Y : ℤ) _ hx hvan hrank
  · intro S
    have h := Set.ext_iff.mp hset S
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe] at h
    have hKM : S ∈ P7P37.cpfFlatM cs χ m Y ↔ S ∈ cpfFlatF cs χ m Y := by
      simp only [P7P37.cpfFlatM, cpfFlatF, Finset.mem_filter]
    rw [← hKM]
    exact h
  · intro T hT
    simp only [P7P37.blockLY, P7P37.blockL, Finset.mem_filter, Finset.mem_image] at hT
    obtain ⟨⟨S, _, rfl⟩, _⟩ := hT
    exact Finset.sdiff_disjoint

set_option maxHeartbeats 2000000 in
open Classical in

private theorem rank1Full (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : Label → ℕ) (hρ : IsLabOrd cs χ m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y)
    (A : Block) (hA : A ∈ blkF cs χ m ρ (· ≤ Y)) :
    ∃ γ : Chains (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1),
      ∀ z : Chains (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1),
        (∀ F : faces (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1), z F ≠ 0 → F.1 ∈ A) →
        (∀ G : faces (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1 - 1), G.1 ∈ A →
          bd (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1) ((Module.finrank ℝ Y : ℤ) - 1 - 1) z G = 0) →
        ∃ c : ℤ, z = c • γ := by
  have hKdim : ∀ S ∈ cpfFlatF cs χ m Y, (S.card : ℤ) ≤ (Module.finrank ℝ Y : ℤ) := by
    let Q := F18.CoxFactor.mk B M W cs χ hirr
    obtain ⟨_, hd⟩ := shellingFull Q χ m hm ρ hρ Y hY
    have hd' : F1.dim (cpfFlatF cs χ m Y) = (Module.finrank ℝ Y : ℤ) - 1 := hd
    intro S hS
    have hb := Finset.le_sup (f := Finset.card) hS
    have hbi : (S.card : ℤ) ≤ ((((cpfFlatF cs χ m Y).sup Finset.card) : ℕ) : ℤ) := by exact_mod_cast hb
    unfold F1.dim at hd'
    omega
  obtain ⟨C, u, hC, rfl, hspan⟩ := hA
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨hset, _, hfree, hfin, hrank⟩ :=
    (P7P37.unitProof_P7P37 B W M cs hirr χ m hm ρ hρ Y hY).2.1 C u hC hspan
  have hDg : Dset χ m ρ C ∈ gammaP χ m := gammaP_sub hC.1 (Finset.filter_subset _ _)
  have hx : (Module.finrank ℝ (P1BLC.spanPts (pf χ (Dset χ m ρ C) u)) : ℤ) = ((pf χ (Dset χ m ρ C) u).card : ℤ) := by
    rw [HXP1BLC2Aux.finrankPF cs χ hirr hm hDg u, P1FCP.pf_card]
  refine rank1_of_link (cpfFlatF cs χ m Y) (P7P37.blockLY cs χ (Dset χ m ρ C) C u Y) (pf χ (Dset χ m ρ C) u)
    (P1BLK.parkBlock cs χ (Dset χ m ρ C) C u) ?_ ?_ (Module.finrank ℝ Y : ℤ) _ hx hKdim hfree hfin hrank
  · intro S
    have h := Set.ext_iff.mp hset S
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe] at h
    have hKM : S ∈ P7P37.cpfFlatM cs χ m Y ↔ S ∈ cpfFlatF cs χ m Y := by
      simp only [P7P37.cpfFlatM, cpfFlatF, Finset.mem_filter]
    rw [← hKM]
    exact h
  · intro T hT
    simp only [P7P37.blockLY, P7P37.blockL, Finset.mem_filter, Finset.mem_image] at hT
    obtain ⟨⟨S, _, rfl⟩, _⟩ := hT
    exact Finset.sdiff_disjoint

end FullTop

section BlockSet

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W}

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

open Classical in
/-- every face of the block contains `P`, and the points of `P` lie in the base flat `⊆ Y`. -/
private theorem blockSet (χ : Bicolouring cs) (Kbig : Finset Face) (Y : Submodule ℝ (B →₀ ℝ))
    (D C : Finset Label) (u : W)
    (hsub : P1BLK.parkBlock cs χ D C u ⊆ Kbig)
    (hleast : ∀ S ∈ P1BLK.parkBlock cs χ D C u, pf χ D u ⊆ S)
    (hspan : P1BLC.spanPts (pf χ D u) ≤ Y) :
    ∀ S, (S ∈ P1BLK.parkBlock cs χ D C u ∧ S ∈ Kbig.filter (fun S => ∀ v ∈ S, v.pt ∈ Y)) ↔
      ∃ T ∈ P7P37.blockLY cs χ D C u Y, T ∪ pf χ D u = S := by
  have hPY : ∀ v ∈ pf χ D u, v.pt ∈ Y := (spanPts_le_iff _ _).1 hspan
  intro S
  constructor
  · rintro ⟨hSA, hSK⟩
    have hpts := (Finset.mem_filter.mp hSK).2
    refine ⟨S \ pf χ D u, ?_, Finset.sdiff_union_of_subset (hleast S hSA)⟩
    simp only [P7P37.blockLY, P7P37.blockL, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨S, hSA, rfl⟩, fun v hv => hpts v (Finset.sdiff_subset hv)⟩
  · rintro ⟨T, hT, rfl⟩
    simp only [P7P37.blockLY, P7P37.blockL, Finset.mem_filter, Finset.mem_image] at hT
    obtain ⟨⟨S', hS'A, rfl⟩, hTY⟩ := hT
    rw [Finset.sdiff_union_of_subset (hleast S' hS'A)]
    refine ⟨hS'A, Finset.mem_filter.mpr ⟨hsub hS'A, fun v hv => ?_⟩⟩
    by_cases hvP : v ∈ pf χ D u
    · exact hPY v hvP
    · exact hTY v (Finset.mem_sdiff.mpr ⟨hv, hvP⟩)

end BlockSet

section Transport

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W}

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

open private HXP1BLKAux.dposImage HXP1BLKAux.memBlock from Library.Steps.P1blk

private theorem homology_image_equiv (L : Finset Face) (φ : FussVtx B → FussVtx B) (U : Finset (FussVtx B))
    (hU : ∀ T ∈ L, T ⊆ U) (hinj : Set.InjOn φ (U : Set (FussVtx B))) (i : ℤ) :
    Nonempty (homology L i ≃ₗ[ℤ] homology (L.image (fun T => T.image φ)) i) := by
  classical
  let e0 : (U : Set (FussVtx B)) ≃ (φ '' (U : Set (FussVtx B))) := Equiv.Set.imageOfInjOn φ _ hinj
  haveI : Finite {x | x ∈ (U : Set (FussVtx B))} := Set.Finite.to_subtype U.finite_toSet
  let e : Equiv.Perm (FussVtx B) := e0.extendSubtype
  have he : ∀ x ∈ U, e x = φ x := fun x hx => Equiv.extendSubtype_apply_of_mem e0 x hx
  have hrel : F4.relabel e L = L.image (fun T => T.image φ) := by
    unfold F4.relabel
    refine Finset.image_congr (fun T hT => ?_)
    show Finset.map e.toEmbedding T = T.image φ
    rw [Finset.map_eq_image]
    exact Finset.image_congr (fun x hx => he x (hU T hT hx))
  rw [← hrel]
  exact F4.RelChain.relabel_homology' e L i

open Classical in
/-- The sign of the half-step at a label: `1` if `λ'(H a) = c_K λ(a)`, else `-1`. -/
private noncomputable def hsSign (χ : Bicolouring cs) (m : ℕ) (a : Label) : ℝ :=
  if lamL (P1T51B.swapC χ) (P1T51B.H χ m a) =
      CoxeterSystem.geometricRepresentation cs (χ.prod false) (lamL χ a) then 1 else -1

/-- The half-step vertex map of Theorem 5.1 (B): `(a, p) ↦ (H a, s(a) p)`. -/
private noncomputable def hsVtx (χ : Bicolouring cs) (m : ℕ) (x : FussVtx B) : FussVtx B :=
  ⟨(P1T51B.H χ m (x.root, x.colour)).1, (P1T51B.H χ m (x.root, x.colour)).2,
    hsSign χ m (x.root, x.colour) • x.pt⟩

private theorem hsSign_sq (χ : Bicolouring cs) (m : ℕ) (a : Label) : hsSign χ m a * hsSign χ m a = 1 := by
  unfold hsSign
  split_ifs <;> norm_num

private theorem hsSign_ne (χ : Bicolouring cs) (m : ℕ) (a : Label) : hsSign χ m a ≠ 0 := by
  unfold hsSign
  split_ifs <;> norm_num

/-- The vertex identity of the half-step: -/
private theorem hsVtx_pt (χ : Bicolouring cs) (m : ℕ) {a : Label} (ha : a.1 ∈ positiveRoots cs) (z : W) :
    hsVtx χ m ⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ =
      ⟨(P1T51B.H χ m a).1, (P1T51B.H χ m a).2,
        CoxeterSystem.geometricRepresentation cs (z * χ.prod false) (lamL (P1T51B.swapC χ) (P1T51B.H χ m a))⟩ := by
  have hκ : ∀ x, CoxeterSystem.geometricRepresentation cs (χ.prod false)
      (CoxeterSystem.geometricRepresentation cs (χ.prod false) x) = x := by
    intro x
    rw [← F16.Glue.geometricRepresentation_mul_apply, HXP1T51BAux.Half.prod_mul_self,
      F16.Glue.geometricRepresentation_one_apply]
  have hmul : ∀ x, CoxeterSystem.geometricRepresentation cs (z * χ.prod false) x =
      CoxeterSystem.geometricRepresentation cs z (CoxeterSystem.geometricRepresentation cs (χ.prod false) x) :=
    fun x => F16.Glue.geometricRepresentation_mul_apply cs z (χ.prod false) x
  show (⟨(P1T51B.H χ m (a.1, a.2)).1, (P1T51B.H χ m (a.1, a.2)).2,
      hsSign χ m (a.1, a.2) • CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B) = _
  rw [Prod.mk.eta]
  congr 1
  unfold hsSign
  by_cases h : lamL (P1T51B.swapC χ) (P1T51B.H χ m a) =
      CoxeterSystem.geometricRepresentation cs (χ.prod false) (lamL χ a)
  · rw [if_pos h, one_smul, hmul, h, hκ]
  · rw [if_neg h, hmul]
    rcases HXP1T51BAux.positive_halfStep χ (m := m) ha with h' | h'
    · exact absurd h' h
    · rw [h', map_neg, hκ, map_neg, neg_one_smul]

/-- The face identity: for a face `f` of positive labels, the half-step image of `[f, z]` is `[Hf, z c_K]'`. -/
private theorem hsVtx_pf (χ : Bicolouring cs) (m : ℕ) {f : Finset Label} (hf : ∀ a ∈ f, a.1 ∈ positiveRoots cs)
    (z : W) :
    (pf χ f z).image (hsVtx χ m) = pf (P1T51B.swapC χ) (f.image (P1T51B.H χ m)) (z * χ.prod false) := by
  ext y
  unfold pf
  rw [P1FCP.mem_image_any, P1FCP.mem_image_any]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [P1FCP.mem_image_any] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨P1T51B.H χ m a, P1FCP.mem_image_any.2 ⟨a, ha, rfl⟩, (hsVtx_pt χ m (hf a ha) z).symm⟩
  · rintro ⟨b, hb, rfl⟩
    rw [P1FCP.mem_image_any] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨_, P1FCP.mem_image_any.2 ⟨a, ha, rfl⟩, hsVtx_pt χ m (hf a ha) z⟩

/-- The half-step map is injective on vertices with labels in `labelsM`. -/
private theorem hsVtx_injOn (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (U : Finset (FussVtx B))
    (hU : ∀ x ∈ U, (x.root, x.colour) ∈ labelsM cs m) : Set.InjOn (hsVtx χ m) (U : Set (FussVtx B)) := by
  intro x hx y hy hxy
  have h1 : P1T51B.H χ m (x.root, x.colour) = P1T51B.H χ m (y.root, y.colour) :=
    Prod.ext (congrArg FussVtx.root hxy) (congrArg FussVtx.colour hxy)
  have hl := HXP1T51BAux.halfStep_injOn χ hm (hU x hx) (hU y hy) h1
  have hr : x.root = y.root := congrArg Prod.fst hl
  have hc : x.colour = y.colour := congrArg Prod.snd hl
  have e3 : hsSign χ m (x.root, x.colour) • x.pt = hsSign χ m (y.root, y.colour) • y.pt :=
    congrArg FussVtx.pt hxy
  rw [hl] at e3
  have hp : x.pt = y.pt := by
    have hs := hsSign_sq χ m (y.root, y.colour)
    have h4 := congrArg (fun v => hsSign χ m (y.root, y.colour) • v) e3
    simp only [smul_smul, hs, one_smul] at h4
    exact h4
  cases x
  cases y
  simp only at hr hc hp
  subst hr
  subst hc
  subst hp
  rfl

/-- The span of the points of a face is unchanged by the half-step map (points move by signs). -/
private theorem spanPts_hs (χ : Bicolouring cs) (m : ℕ) (S : Face) :
    P1BLC.spanPts (S.image (hsVtx χ m)) = P1BLC.spanPts S := by
  unfold P1BLC.spanPts
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [Finset.mem_coe, P1FCP.mem_image_any] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    rw [Finset.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (P1FCP.mem_image_any.2 ⟨v, hv, rfl⟩)))
  · rw [Submodule.span_le]
    intro x hx
    rw [Finset.mem_coe, P1FCP.mem_image_any] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hv' : v.pt = hsSign χ m (v.root, v.colour) • (hsVtx χ m v).pt := by
      change v.pt = hsSign χ m (v.root, v.colour) • (hsSign χ m (v.root, v.colour) • v.pt)
      rw [smul_smul, hsSign_sq, one_smul]
    rw [hv']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (P1FCP.mem_image_any.2 ⟨hsVtx χ m v, Finset.mem_image_of_mem _ hv, rfl⟩)))

private theorem image_sdiff_inj (φ : FussVtx B → FussVtx B) {S P : Face} (hPS : P ⊆ S)
    (hinj : Set.InjOn φ (S : Set (FussVtx B))) : (S \ P).image φ = S.image φ \ P.image φ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨x, ⟨hxS, hxP⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro ⟨x', hx'P, hx'⟩
    exact hxP (hinj (hPS hx'P) hxS hx' ▸ hx'P)
  · rintro ⟨⟨x, hxS, rfl⟩, hnot⟩
    exact ⟨x, ⟨hxS, fun hxP => hnot ⟨x, hxP, rfl⟩⟩, rfl⟩

set_option maxHeartbeats 2000000 in
open Classical in
/-- Theorem 5.1 (B) on the links: the half-step map carries the link of the positive block of `C`, `u` onto the link of
the block of `HC`, `u c_K` of the exchanged frame. -/
private theorem hs_link (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : Label → ℕ}
    (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) {C : Finset Label}
    (hC : IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (u : W) (Y : Submodule ℝ (B →₀ ℝ)) :
    (P7P37.blockLY cs χ (P1BLK.Dpos χ m ρ C) C u Y).image (fun T => T.image (hsVtx χ m)) =
      P7P37.blockLY cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m)))
        (C.image (P1T51B.H χ m)) (u * χ.prod false) Y := by
  obtain ⟨_, himg, _, _, _, _, _, hleast, _⟩ := P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm ρ hρ
  have hCl := HXP1T51BAux.P1MIN3.cl_sub_labels hC.1
  have hDpos : ∀ a ∈ P1BLK.Dpos χ m ρ C, a.1 ∈ positiveRoots cs :=
    fun a ha => hC.2 a (P1FCP.mem_filter_any.1 ha).1
  set A := P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ C) C u with hAdef
  set P := pf χ (P1BLK.Dpos χ m ρ C) u with hPdef
  -- the exchanged least face is the image of `P`
  have hP' : pf (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m))) (u * χ.prod false) =
      P.image (hsVtx χ m) := by
    rw [← HXP1BLKAux.dposImage χ m ρ C, hPdef, hsVtx_pf χ m hDpos u]
  -- faces of `A`: labels in `C`, and injectivity of the half-step on them
  have hlab : ∀ S ∈ A, ∀ x ∈ S, (x.root, x.colour) ∈ labelsM cs m := by
    intro S hS x hx
    obtain ⟨f, v, _, hfC, _, rfl⟩ := (HXP1BLKAux.memBlock χ).1 hS
    unfold pf at hx
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hx
    exact hCl (hfC ha)
  have hinjS : ∀ S ∈ A, Set.InjOn (hsVtx χ m) (S : Set (FussVtx B)) :=
    fun S hS => hsVtx_injOn χ hm S (hlab S hS)
  have hPS : ∀ S ∈ A, P ⊆ S := fun S hS => (hleast C u hC).2 S hS
  -- the exchanged block is the image of `A`
  have hA' : ∀ S', S' ∈ P1BLK.parkBlock cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m)))
      (C.image (P1T51B.H χ m)) (u * χ.prod false) ↔ ∃ S ∈ A, S.image (hsVtx χ m) = S' := by
    intro S'
    rw [← himg C u hC, P1FCP.mem_image_any]
    constructor
    · rintro ⟨⟨f, v⟩, hp, rfl⟩
      obtain ⟨hf, hv⟩ := Finset.mem_product.mp hp
      obtain ⟨hfC, hDf⟩ := P1FCP.mem_filter_any.1 hf
      refine ⟨pf χ f (u * v), (HXP1BLKAux.memBlock χ).2 ⟨f, v, hDf, Finset.mem_powerset.mp hfC, hv, rfl⟩, ?_⟩
      exact hsVtx_pf χ m (fun a ha => hC.2 a (Finset.mem_powerset.mp hfC ha)) (u * v)
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨f, v, hDf, hfC, hv, rfl⟩ := (HXP1BLKAux.memBlock χ).1 hS
      refine ⟨(f, v), Finset.mem_product.mpr ⟨P1FCP.mem_filter_any.2 ⟨Finset.mem_powerset.mpr hfC, hDf⟩, hv⟩, ?_⟩
      exact (hsVtx_pf χ m (fun a ha => hC.2 a (hfC ha)) (u * v)).symm
  -- points move by signs
  have hY : ∀ T : Face, (∀ v ∈ T.image (hsVtx χ m), v.pt ∈ Y) ↔ (∀ v ∈ T, v.pt ∈ Y) := by
    intro T
    constructor
    · intro h v hv
      have := h _ (Finset.mem_image_of_mem _ hv)
      exact (Submodule.smul_mem_iff Y (hsSign_ne χ m (v.root, v.colour))).mp this
    · intro h w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact (Submodule.smul_mem_iff Y (hsSign_ne χ m (v.root, v.colour))).mpr (h v hv)
  ext T'
  simp only [P7P37.blockLY, P7P37.blockL, Finset.mem_filter, Finset.mem_image]
  rw [hP']
  constructor
  · rintro ⟨T, ⟨⟨S, hS, rfl⟩, hTY⟩, rfl⟩
    refine ⟨⟨S.image (hsVtx χ m), (hA' _).2 ⟨S, hS, rfl⟩, ?_⟩, (hY _).2 hTY⟩
    exact (image_sdiff_inj (hsVtx χ m) (hPS S hS) (hinjS S hS)).symm
  · rintro ⟨⟨S', hS', rfl⟩, hTY⟩
    obtain ⟨S, hS, rfl⟩ := (hA' S').1 hS'
    have he := image_sdiff_inj (hsVtx χ m) (hPS S hS) (hinjS S hS)
    refine ⟨S \ P, ⟨⟨S, hS, rfl⟩, ?_⟩, he⟩
    rw [← he] at hTY
    exact (hY _).1 hTY

end Transport

section Remaining

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

private theorem stableFull (Y : Submodule ℝ (B →₀ ℝ)) (n : W)
    (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) :
    ∀ s ∈ cpfFlatF cs χ m Y, s.image (P1BLK.actVtx cs n) ∈ cpfFlatF cs χ m Y := by
  intro s hs
  have hrel : F4.relabel (vertexEquiv cs n) (cpfFlatF cs χ m Y) = cpfFlatF cs χ m Y :=
    flatRelabel cs Y (cpfL cs χ m) n hn (fun w s hs => by
      obtain ⟨f, z, hf, rfl⟩ := (HXP1BLKAux.memFull χ).1 hs
      exact (HXP1BLKAux.memFull χ).2 ⟨f, w * z, hf, P1FCP.pf_mul cs χ f w z⟩)
  have h1 : s.map (vertexEquiv cs n).toEmbedding ∈ F4.relabel (vertexEquiv cs n) (cpfFlatF cs χ m Y) :=
    Finset.mem_image_of_mem (Finset.map (vertexEquiv cs n).toEmbedding) hs
  rw [hrel, Finset.map_eq_image] at h1
  exact h1

private theorem stablePositive (Y : Submodule ℝ (B →₀ ℝ)) (n : W)
    (hn : ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs n x ∈ Y) :
    ∀ s ∈ cpfFlatP cs χ m Y, s.image (P1BLK.actVtx cs n) ∈ cpfFlatP cs χ m Y := by
  intro s hs
  have hrel : F4.relabel (vertexEquiv cs n) (cpfFlatP cs χ m Y) = cpfFlatP cs χ m Y :=
    flatRelabel cs Y (P1T51B.cpfPos cs χ m) n hn (fun w s hs => by
      obtain ⟨f, z, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hs
      exact (HXP1T51BAux.mem_cpfPos_iff χ).2 ⟨f, w * z, hf, hp, P1FCP.pf_mul cs χ f w z⟩)
  have h1 : s.map (vertexEquiv cs n).toEmbedding ∈ F4.relabel (vertexEquiv cs n) (cpfFlatP cs χ m Y) :=
    Finset.mem_image_of_mem (Finset.map (vertexEquiv cs n).toEmbedding) hs
  rw [hrel, Finset.map_eq_image] at h1
  exact h1

open Classical in
private theorem ptsFull (Y : Submodule ℝ (B →₀ ℝ)) (s : Finset (FussVtx B)) (hs : s ∈ cpfFlatF cs χ m Y) :
    ∀ v ∈ s, v.pt ∈ Y := by
  unfold cpfFlatF at hs
  exact (Finset.mem_filter.mp hs).2

open Classical in
private theorem ptsPositive (Y : Submodule ℝ (B →₀ ℝ)) (s : Finset (FussVtx B)) (hs : s ∈ cpfFlatP cs χ m Y) :
    ∀ v ∈ s, v.pt ∈ Y := by
  unfold cpfFlatP at hs
  exact (Finset.mem_filter.mp hs).2

open Classical in
private theorem orFull (hirr : IsIrreducible M) (hm : 1 ≤ m) (Y : Submodule ℝ (B →₀ ℝ))
    (t : faces (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1)) : oY Y t.1 ≠ 0 := by
  obtain ⟨htK, htc⟩ := Finset.mem_filter.mp t.2
  have hcard : t.1.card = Module.finrank ℝ Y := by
    have h2 : ((t.1.card : ℕ) : ℤ) = (Module.finrank ℝ Y : ℤ) := by
      rw [htc]
      ring
    exact_mod_cast h2
  have htL : t.1 ∈ cpfL cs χ m := by
    unfold cpfFlatF at htK
    exact (Finset.mem_filter.mp htK).1
  obtain ⟨f, z, hf, hfz⟩ := (HXP1BLKAux.memFull χ).1 htL
  have hspan : Module.finrank ℝ (P1BLC.spanPts t.1) = t.1.card := by
    rw [← hfz, HXP1BLC2Aux.finrankPF cs χ hirr hm hf z, P1FCP.pf_card]
  exact oY_ne_zero_of_li Y t.1 hcard (ptsFull cs χ m Y t.1 htK) (li_of_span t.1 hcard hspan)

open Classical in
private theorem orPositive (hirr : IsIrreducible M) (hm : 1 ≤ m) (Y : Submodule ℝ (B →₀ ℝ))
    (t : faces (cpfFlatP cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1)) : oY Y t.1 ≠ 0 := by
  obtain ⟨htK, htc⟩ := Finset.mem_filter.mp t.2
  have hcard : t.1.card = Module.finrank ℝ Y := by
    have h2 : ((t.1.card : ℕ) : ℤ) = (Module.finrank ℝ Y : ℤ) := by
      rw [htc]
      ring
    exact_mod_cast h2
  have htL : t.1 ∈ P1T51B.cpfPos cs χ m := by
    unfold cpfFlatP at htK
    exact (Finset.mem_filter.mp htK).1
  obtain ⟨f, z, hf, _, hfz⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 htL
  have hspan : Module.finrank ℝ (P1BLC.spanPts t.1) = t.1.card := by
    rw [← hfz, HXP1BLC2Aux.finrankPF cs χ hirr hm hf z, P1FCP.pf_card]
  exact oY_ne_zero_of_li Y t.1 hcard (ptsPositive cs χ m Y t.1 htK) (li_of_span t.1 hcard hspan)

open Classical in
/-- the determinant orientation of the top faces of each block piece of `Σ_Y` is a
relative cycle (at every codimension-one face of the piece the orientation terms of the boundary cancel), `Y ≠ 0`. -/
private theorem cancelFull (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y) (hbot : Y ≠ ⊥)
    (A : Finset (Finset (FussVtx B))) (hA : A ∈ blkF cs χ m ρ (· ≤ Y)) :
    ∀ G : faces (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1 - 1), G.1 ∈ A →
      bd (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1) ((Module.finrank ℝ Y : ℤ) - 1 - 1)
        (fun F : faces (cpfFlatF cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1) => if F.1 ∈ A then oY Y F.1 else 0) G = 0 := by
  exact P7P38CF.unitProof_P7P38A B W M cs hirr χ m hm ρ hρ Y hY hbot A hA

/-- `BlockGeo2` for the full complex: the cancellation from `cancelFull`. -/
private theorem blockGeo2Full (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y) (hbot : Y ≠ ⊥) :
    ∀ A ∈ blkF cs χ m ρ (· ≤ Y), BlockGeo2 Y (cpfFlatF cs χ m Y) A ((Module.finrank ℝ Y : ℤ) - 1) := by
  intro A hA
  obtain ⟨htop, hrel⟩ := topRelFull hirr χ m hm ρ hρ Y hY A hA
  exact ⟨htop, cancelFull cs χ m hirr hm ρ hρ Y hY hbot A hA, rank1Full hirr χ m hm ρ hρ Y hY A hA, hrel⟩

open Classical in
/-- as `cancelFull`, for each positive block piece. -/
private theorem cancelPositive (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y) (hbot : Y ≠ ⊥)
    (A : Finset (Finset (FussVtx B))) (hA : A ∈ blkP cs χ m ρ (· ≤ Y)) :
    ∀ G : faces (cpfFlatP cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1 - 1), G.1 ∈ A →
      bd (cpfFlatP cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1) ((Module.finrank ℝ Y : ℤ) - 1 - 1)
        (fun F : faces (cpfFlatP cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1) => if F.1 ∈ A then oY Y F.1 else 0) G = 0 := by
  exact P7P38CP.unitProof_P7P38B B W M cs hirr χ m hm ρ hρ Y hY hbot A hA

open private HXP1BLKAux.dposImage HXP1BLKAux.memBlock from Library.Steps.P1blk

set_option maxHeartbeats 2000000 in
/-- The sphere part for the positive complex: -/
private theorem sphereLinkPositive (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y) (hbot : Y ≠ ⊥)
    (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (hC : IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs)
    (hspan : P1BLC.spanPts (pf χ (P1BLK.Dpos χ m ρ C) u) ≤ Y) :
    (∀ k : ℤ, k ≠ (Module.finrank ℝ Y : ℤ) -
        (Module.finrank ℝ (P1BLC.spanPts (pf χ (P1BLK.Dpos χ m ρ C) u)) : ℤ) - 1 →
      Subsingleton (homology (P7P37.blockLY cs χ (P1BLK.Dpos χ m ρ C) C u Y) k)) ∧
    Module.Free ℤ (homology (P7P37.blockLY cs χ (P1BLK.Dpos χ m ρ C) C u Y)
      ((Module.finrank ℝ Y : ℤ) - (Module.finrank ℝ (P1BLC.spanPts (pf χ (P1BLK.Dpos χ m ρ C) u)) : ℤ) - 1)) ∧
    Module.Finite ℤ (homology (P7P37.blockLY cs χ (P1BLK.Dpos χ m ρ C) C u Y)
      ((Module.finrank ℝ Y : ℤ) - (Module.finrank ℝ (P1BLC.spanPts (pf χ (P1BLK.Dpos χ m ρ C) u)) : ℤ) - 1)) ∧
    Module.finrank ℤ (homology (P7P37.blockLY cs χ (P1BLK.Dpos χ m ρ C) C u Y)
      ((Module.finrank ℝ Y : ℤ) - (Module.finrank ℝ (P1BLC.spanPts (pf χ (P1BLK.Dpos χ m ρ C) u)) : ℤ) - 1)) = 1 := by
  classical
  have hCl := HXP1T51BAux.P1MIN3.cl_sub_labels hC.1
  have hHC : IsCl (P1T51B.swapC χ) m (C.image (P1T51B.H χ m)) :=
    (HXP1T51BAux.halfStep_cluster_iff χ hm hCl).2 hC.1
  have hDpos : ∀ a ∈ P1BLK.Dpos χ m ρ C, a.1 ∈ positiveRoots cs :=
    fun a ha => hC.2 a (P1FCP.mem_filter_any.1 ha).1
  have hP' : pf (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m))) (u * χ.prod false) =
      (pf χ (P1BLK.Dpos χ m ρ C) u).image (hsVtx χ m) := by
    rw [← HXP1BLKAux.dposImage χ m ρ C, hsVtx_pf χ m hDpos u]
  have hspanEq : P1BLC.spanPts (pf (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m)))
      (u * χ.prod false)) = P1BLC.spanPts (pf χ (P1BLK.Dpos χ m ρ C) u) := by
    rw [hP', spanPts_hs]
  have hspan' : P1BLC.spanPts (pf (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m)))
      (u * χ.prod false)) ≤ Y := by
    rw [hspanEq]
    exact hspan
  let U : Finset (FussVtx B) := (P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ C) C u).biUnion id
  have hU : ∀ T ∈ P7P37.blockLY cs χ (P1BLK.Dpos χ m ρ C) C u Y, T ⊆ U := by
    intro T hT
    simp only [P7P37.blockLY, P7P37.blockL, Finset.mem_filter, Finset.mem_image] at hT
    obtain ⟨⟨S, hS, rfl⟩, _⟩ := hT
    exact Finset.sdiff_subset.trans (Finset.subset_biUnion_of_mem id hS)
  have hUlab : ∀ x ∈ U, (x.root, x.colour) ∈ labelsM cs m := by
    intro x hx
    obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨f, v, _, hfC, _, rfl⟩ := (HXP1BLKAux.memBlock χ).1 hS
    unfold pf at hxS
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hxS
    exact hCl (hfC ha)
  have hinj := hsVtx_injOn χ hm U hUlab
  have hE : ∀ i, Nonempty (homology (P7P37.blockLY cs χ (P1BLK.Dpos χ m ρ C) C u Y) i ≃ₗ[ℤ]
      homology ((P7P37.blockLY cs χ (P1BLK.Dpos χ m ρ C) C u Y).image (fun T => T.image (hsVtx χ m))) i) :=
    fun i => homology_image_equiv _ (hsVtx χ m) U hU hinj i
  rw [hs_link hirr χ hm hρ hC u Y] at hE
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨_, hvan', hfree', hfin', hrank'⟩ :=
    (P7P37.unitProof_P7P37 B W M cs hirr (P1T51B.swapC χ) m hm ρ hρ Y hY).2.1 (C.image (P1T51B.H χ m))
      (u * χ.prod false) hHC hspan'
  rw [hspanEq] at hvan' hfree' hfin' hrank'
  refine ⟨fun k hk => ?_, ?_, ?_, ?_⟩
  · obtain ⟨E⟩ := hE k
    haveI := hvan' k hk
    exact E.toEquiv.subsingleton
  · obtain ⟨E⟩ := hE _
    haveI := hfree'
    exact Module.Free.of_equiv E.symm
  · obtain ⟨E⟩ := hE _
    haveI := hfin'
    exact Module.Finite.equiv E.symm
  · obtain ⟨E⟩ := hE _
    rw [E.finrank_eq]
    exact hrank'

set_option maxHeartbeats 2000000 in
open Classical in
/-- `BlockGeo2` for the positive complex: -/
private theorem blockGeo2Positive (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y)
    (hbot : Y ≠ ⊥) :
    ∀ A ∈ blkP cs χ m ρ (· ≤ Y), BlockGeo2 Y (cpfFlatP cs χ m Y) A ((Module.finrank ℝ Y : ℤ) - 1) := by
  intro A hA
  have hcan := cancelPositive cs χ m hirr hm ρ hρ Y hY hbot A hA
  have hKdim : ∀ S ∈ cpfFlatP cs χ m Y, (S.card : ℤ) ≤ (Module.finrank ℝ Y : ℤ) := by
    let Q := F18.CoxFactor.mk B M W cs χ hirr
    obtain ⟨_, hd⟩ := shellingPositive Q χ m hm ρ hρ Y hY
    have hd' : F1.dim (cpfFlatP cs χ m Y) = (Module.finrank ℝ Y : ℤ) - 1 := hd
    intro S hS
    have hb := Finset.le_sup (f := Finset.card) hS
    have hbi : (S.card : ℤ) ≤ ((((cpfFlatP cs χ m Y).sup Finset.card) : ℕ) : ℤ) := by exact_mod_cast hb
    unfold F1.dim at hd'
    omega
  obtain ⟨C, u, hC, rfl, hspan⟩ := hA
  obtain ⟨_, _, hsub, _, _, _, _, hleast, _⟩ := P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm ρ hρ
  obtain ⟨hvan, hfree, hfin, hrank⟩ := sphereLinkPositive cs χ m hirr hm ρ hρ Y hY hbot C u hC hspan
  have hset : ∀ S, (S ∈ P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ C) C u ∧ S ∈ cpfFlatP cs χ m Y) ↔
      ∃ T ∈ P7P37.blockLY cs χ (P1BLK.Dpos χ m ρ C) C u Y, T ∪ pf χ (P1BLK.Dpos χ m ρ C) u = S := by
    intro S
    have h := blockSet χ (P1T51B.cpfPos cs χ m) Y (P1BLK.Dpos χ m ρ C) C u (hsub C u hC)
      ((hleast C u hC).2) hspan S
    have hKP : S ∈ (P1T51B.cpfPos cs χ m).filter (fun S => ∀ v ∈ S, v.pt ∈ Y) ↔ S ∈ cpfFlatP cs χ m Y := by
      simp only [cpfFlatP, Finset.mem_filter]
    rw [← hKP]
    exact h
  have hLP : ∀ T ∈ P7P37.blockLY cs χ (P1BLK.Dpos χ m ρ C) C u Y, Disjoint T (pf χ (P1BLK.Dpos χ m ρ C) u) := by
    intro T hT
    simp only [P7P37.blockLY, P7P37.blockL, Finset.mem_filter, Finset.mem_image] at hT
    obtain ⟨⟨S, _, rfl⟩, _⟩ := hT
    exact Finset.sdiff_disjoint
  have hDg : P1BLK.Dpos χ m ρ C ∈ gammaP χ m := gammaP_sub hC.1.1 (fun _ ha => (P1FCP.mem_filter_any.1 ha).1)
  have hx : (Module.finrank ℝ (P1BLC.spanPts (pf χ (P1BLK.Dpos χ m ρ C) u)) : ℤ) =
      ((pf χ (P1BLK.Dpos χ m ρ C) u).card : ℤ) := by
    rw [HXP1BLC2Aux.finrankPF cs χ hirr hm hDg u, P1FCP.pf_card]
  obtain ⟨htop, hrel⟩ := topRel_of_link _ _ _ _ hset hLP (Module.finrank ℝ Y : ℤ) _ hx hvan hrank
  exact ⟨htop, hcan, rank1_of_link _ _ _ _ hset hLP (Module.finrank ℝ Y : ℤ) _ hx hKdim hfree hfin hrank, hrel⟩

/-- `GeoO` for the full flat subcomplex, `Y ≠ 0`. -/
private theorem geoOFull (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y) (hbot : Y ≠ ⊥) :
    GeoO cs Y (cpfFlatF cs χ m Y) (blkF cs χ m ρ (· ≤ Y)) ((Module.finrank ℝ Y : ℤ) - 1) := by
  let Q := F18.CoxFactor.mk B M W cs χ hirr
  obtain ⟨hs, _⟩ := shellingFull Q χ m hm ρ hρ Y hY
  have hK : IsComplex (cpfFlatF cs χ m Y) := (SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hs).1
  exact geoO_of_stage2 cs Y _ hK _ _ _ (stageOKFull hirr χ m hm ρ hρ Y) (orFull cs χ m hirr hm Y)
    (blockGeo2Full cs χ m hirr hm ρ hρ Y hY hbot)

/-- `GeoO` for the positive flat subcomplex, `Y ≠ 0`. -/
private theorem geoOPositive (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y)
    (hbot : Y ≠ ⊥) :
    GeoO cs Y (cpfFlatP cs χ m Y) (blkP cs χ m ρ (· ≤ Y)) ((Module.finrank ℝ Y : ℤ) - 1) := by
  let Q := F18.CoxFactor.mk B M W cs χ hirr
  obtain ⟨hs, _⟩ := shellingPositive Q χ m hm ρ hρ Y hY
  have hK : IsComplex (cpfFlatP cs χ m Y) := (SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hs).1
  exact geoO_of_stage2 cs Y _ hK _ _ _ (stageOKPositive hirr χ m hm ρ hρ Y) (orPositive cs χ m hirr hm Y)
    (blockGeo2Positive cs χ m hirr hm ρ hρ Y hY hbot)

private theorem geoFull (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y) (hbot : Y ≠ ⊥) :
    GeoData cs Y (cpfFlatF cs χ m Y) (blkF cs χ m ρ (· ≤ Y)) ((Module.finrank ℝ Y : ℤ) - 1) :=
  geoData_of_geoO cs Y _ _ _ rfl (fun s hs => ptsFull cs χ m Y s hs)
    (fun n hn => stableFull cs χ m Y n hn) (fun n hn A hA => blockAct_mem_full cs χ m Y n hn ρ A hA)
    (geoOFull cs χ m hirr hm ρ hρ Y hY hbot)

private theorem geoPositive (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y)
    (hbot : Y ≠ ⊥) :
    GeoData cs Y (cpfFlatP cs χ m Y) (blkP cs χ m ρ (· ≤ Y)) ((Module.finrank ℝ Y : ℤ) - 1) :=
  geoData_of_geoO cs Y _ _ _ rfl (fun s hs => ptsPositive cs χ m Y s hs)
    (fun n hn => stablePositive cs χ m Y n hn) (fun n hn A hA => blockAct_mem_positive cs χ m Y n hn ρ A hA)
    (geoOPositive cs χ m hirr hm ρ hρ Y hY hbot)

private theorem twistedBasisFull (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y) (hbot : Y ≠ ⊥) :
    TwBasis cs Y (cpfFlatF cs χ m Y) (blkF cs χ m ρ (· ≤ Y)) ((Module.finrank ℝ Y : ℤ) - 1)
      (fun n hn A hA => blockAct_mem_full cs χ m Y n hn ρ A hA) := by
  have hfin : (blkF cs χ m ρ (· ≤ Y)).Finite := (cpfL cs χ m).powerset.finite_toSet.subset (by
    rintro A ⟨C, u, hC, rfl, _⟩
    exact Finset.mem_powerset.mpr (P1BLK.unitProof_P1BLK.2.1 B W M cs hirr χ m hm ρ hρ |>.1 C u hC))
  exact twBasis_of_geo cs Y _ _ _ hfin (fun n hn => stableFull cs χ m Y n hn)
    (fun n hn i j c => bd_actC_full cs χ m Y n hn i j c) _ (geoFull cs χ m hirr hm ρ hρ Y hY hbot)

private theorem twistedBasisPositive (hirr : IsIrreducible M) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y)
    (hbot : Y ≠ ⊥) :
    TwBasis cs Y (cpfFlatP cs χ m Y) (blkP cs χ m ρ (· ≤ Y)) ((Module.finrank ℝ Y : ℤ) - 1)
      (fun n hn A hA => blockAct_mem_positive cs χ m Y n hn ρ A hA) := by
  have hfin : (blkP cs χ m ρ (· ≤ Y)).Finite := (P1T51B.cpfPos cs χ m).powerset.finite_toSet.subset (by
    rintro A ⟨C, u, hC, rfl, _⟩
    exact Finset.mem_powerset.mpr (P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm ρ hρ |>.2.2.1 C u hC))
  exact twBasis_of_geo cs Y _ _ _ hfin (fun n hn => stablePositive cs χ m Y n hn)
    (fun n hn i j c => bd_actC_positive cs χ m Y n hn i j c) _ (geoPositive cs χ m hirr hm ρ hρ Y hY hbot)

end Remaining

end HXP7P38Aux

theorem P7P38.bridge_cpfFlatP_P7P38CP {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) :
    P7P38CP.cpfFlatP cs χ m Y = P7P38.cpfFlatP cs χ m Y := rfl

set_option maxHeartbeats 1200000 in
theorem P7P38.unitProof_P7P38 : P7P38.UNIT_P7P38 := by
  intro B W _ _ M _ _ cs hirr χ m hm Y hY
  constructor
  · intro ρ hρ
    let Q := F18.CoxFactor.mk B M W cs χ hirr
    obtain ⟨hs, hd⟩ := HXP7P38Aux.shellingFull Q χ m hm ρ hρ Y hY
    constructor
    · exact HXP7P38Aux.homologyOfShelling _ _ hs hd
    · by_cases hbot : Y = ⊥
      · subst Y
        have hdim : F1.dim (P7P38.cpfFlatF cs χ m ⊥) = -1 := by simpa using hd
        have h0 := HXP7P38Aux.onlyEmptyFace hs hdim
        obtain ⟨hsub, hcov, hdis, _, _, hleast, _⟩ :=
          P1BLK.unitProof_P1BLK.2.1 B W M cs hirr χ m hm ρ hρ
        have hb := HXP7P38Aux.uniqueBlockAtBot cs χ (P1OF.cpfL cs χ m)
          (P1OF.IsCl χ m) (P1OF.Dset χ m ρ) (P1BLC.blkF cs χ m ρ (· ≤ ⊥))
          (fun _ => Iff.rfl) h0 hsub hcov hdis hleast
        exact (HXP7P38Aux.flatintAtBot cs _ _ hs hdim hb).2
      · exact HXP7P38Aux.twoOfBasis cs Y _ _ _ hd _
          (HXP7P38Aux.twistedBasisFull cs χ m hirr hm ρ hρ Y hY hbot)
  · intro ρ hρ
    let Q := F18.CoxFactor.mk B M W cs χ hirr
    obtain ⟨hs, hd⟩ := HXP7P38Aux.shellingPositive Q χ m hm ρ hρ Y hY
    constructor
    · exact HXP7P38Aux.homologyOfShelling _ _ hs hd
    · by_cases hbot : Y = ⊥
      · subst Y
        have hdim : F1.dim (P7P38.cpfFlatP cs χ m ⊥) = -1 := by simpa using hd
        have h0 := HXP7P38Aux.onlyEmptyFace hs hdim
        obtain ⟨_, _, hsub, hcov, hdis, _, _, hleast, _⟩ :=
          P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm ρ hρ
        have hb := HXP7P38Aux.uniqueBlockAtBot cs χ (P1T51B.cpfPos cs χ m)
          (fun C => P1OF.IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ F16.positiveRoots cs)
          (P1BLK.Dpos χ m ρ) (P1BLC.blkP cs χ m ρ (· ≤ ⊥))
          (fun _ => Iff.rfl) h0 hsub hcov hdis hleast
        exact (HXP7P38Aux.flatintAtBot cs _ _ hs hdim hb).2
      · exact HXP7P38Aux.twoOfBasis cs Y _ _ _ hd _
          (HXP7P38Aux.twistedBasisPositive cs χ m hirr hm ρ hρ Y hY hbot)
