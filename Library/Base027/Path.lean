/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Glue
public import Library.Base027.Defs
public import Library.Base027.PathAuxForest

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace Path

section Internal

variable {B : Type*} {M : CoxeterMatrix B}

/-- Off-diagonal entries of `D(z) = (1 + z²) I - 2 z N`: `D u v = -(2 N_uv) z`. -/
theorem chebPolyMat_of_ne [DecidableEq B] (N : Matrix B B ℝ) {u v : B} (h : u ≠ v) :
    Defs.chebPolyMat N u v = -(Polynomial.C (2 * N u v) * Polynomial.X) := by
  simp [Defs.chebPolyMat, h]

theorem chebPolyMat_adj [DecidableEq B] (u v : B) (huv : u ≠ v)
    (h : Defs.chebPolyMat (chebN M) u v ≠ 0) : (coxeterGraph M).Adj u v := by
  apply Glue.adj_of_chebN_ne_zero
  intro h0
  apply h
  rw [chebPolyMat_of_ne _ huv, h0]
  simp

/-- Along a geodesic walk `p` from `s` to `t` (length `d(s, t)`): `d(s, v_j) = j` and `d(v_j, t) = d - j`. -/
theorem dist_getVert {G : SimpleGraph B} (hconn : G.Connected) {s t : B} (p : G.Walk s t)
    (hlen : p.length = G.dist s t) {j : ℕ} (hj : j ≤ p.length) :
    G.dist s (p.getVert j) = j ∧ G.dist (p.getVert j) t = p.length - j := by
  have h1 : G.dist s (p.getVert j) ≤ j :=
    (SimpleGraph.dist_le (p.take j)).trans (by rw [SimpleGraph.Walk.take_length]; exact inf_le_left)
  have h2 : G.dist (p.getVert j) t ≤ p.length - j :=
    (SimpleGraph.dist_le (p.drop j)).trans (by rw [SimpleGraph.Walk.drop_length])
  have h3 : G.dist s t ≤ G.dist s (p.getVert j) + G.dist (p.getVert j) t := hconn.dist_triangle
  omega

/-- In the tree, the geodesic node set `pathSet M s t` is the support of a geodesic path from `s` to `t`
(the concatenation of two geodesics through `x` has length `d(s, t)`, so it is a path, hence THE path). -/
theorem mem_pathSet_iff [Fintype B] (hacyc : (coxeterGraph M).IsAcyclic)
    (hconn : (coxeterGraph M).Connected) {s t : B} (p : (coxeterGraph M).Walk s t) (hp : p.IsPath)
    (hlen : p.length = (coxeterGraph M).dist s t) (x : B) :
    x ∈ pathSet M s t ↔ x ∈ p.support := by
  simp only [pathSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    obtain ⟨q1, -, hq1l⟩ := hconn.exists_path_of_dist s x
    obtain ⟨q2, -, hq2l⟩ := hconn.exists_path_of_dist x t
    have hq : (q1.append q2).IsPath :=
      SimpleGraph.Walk.isPath_of_length_eq_dist _
        (by rw [SimpleGraph.Walk.length_append, hq1l, hq2l, hx])
    have heq : q1.append q2 = p :=
      congrArg Subtype.val ((hacyc.subsingleton_path s t).elim ⟨_, hq⟩ ⟨p, hp⟩)
    rw [← heq, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl q1.end_mem_support
  · intro hx
    obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    obtain ⟨h1, h2⟩ := dist_getVert hconn p hlen hj
    rw [h1, h2, ← hlen]
    omega

/-- `π(s, t)` as the product along a geodesic path `s = v_0, ..., v_d = t` of `2 N_{v_{j+1} v_j}`. -/
theorem pathWeight_eq [Fintype B] [DecidableEq B] (hacyc : (coxeterGraph M).IsAcyclic)
    (hconn : (coxeterGraph M).Connected) {s t : B} (p : (coxeterGraph M).Walk s t) (hp : p.IsPath)
    (hlen : p.length = (coxeterGraph M).dist s t) :
    pathWeight M s t =
      ∏ j ∈ Finset.range p.length, 2 * chebN M (p.getVert (j + 1)) (p.getVert j) := by
  classical
  have hS3 := mem_pathSet_iff hacyc hconn p hp hlen
  unfold pathWeight
  symm
  refine Finset.prod_bij (fun j _ => (p.getVert j, p.getVert (j + 1))) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨(hS3 _).mpr (p.getVert_mem_support j), (hS3 _).mpr (p.getVert_mem_support _)⟩,
      p.adj_getVert_succ hj', ?_⟩
    rw [(dist_getVert hconn p hlen hj'.le).1, (dist_getVert hconn p hlen hj').1]
  · intro a ha b hb hab
    exact PathAuxForest.getVert_inj hp (Finset.mem_range.mp ha).le (Finset.mem_range.mp hb).le
      (congrArg Prod.fst hab)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hq1, hq2⟩, -, hd⟩ := hq
    obtain ⟨a, ha, hal⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ((hS3 _).mp hq1)
    obtain ⟨b, hb, hbl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ((hS3 _).mp hq2)
    rw [← ha, (dist_getVert hconn p hlen hal).1, ← hb, (dist_getVert hconn p hlen hbl).1] at hd
    refine ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext ha (by rw [hd]; exact hb)
  · intro j hj
    have hne : p.getVert (j + 1) ≠ p.getVert j :=
      (p.adj_getVert_succ (Finset.mem_range.mp hj)).ne.symm
    dsimp only
    rw [Glue.chebN_of_ne M hne, M.symmetric (p.getVert (j + 1)) (p.getVert j)]

/-- The principal submatrix of `D(z)` on `X` (indexed by the subtype) has determinant `detPoly M X`. -/
theorem det_submatrix_eq_detPoly [DecidableEq B] (X : Finset B) :
    ((Defs.chebPolyMat (chebN M)).submatrix (fun x : ↥X => (x : B)) (fun x : ↥X => (x : B))).det =
      detPoly M X := by
  unfold detPoly
  congr 1
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Defs.chebPolyMat]
  by_cases h : x = y
  · subst h
    simp
  · have h' : (x : B) ≠ y := fun h' => h (Subtype.ext h')
    simp [h, h']

/-- `det D(z) = detPoly M univ` (reindexing by the subtype of `Finset.univ`). -/
theorem det_chebPolyMat [Fintype B] [DecidableEq B] :
    (Defs.chebPolyMat (chebN M)).det = detPoly M Finset.univ := by
  rw [← det_submatrix_eq_detPoly Finset.univ]
  exact (Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)) _).symm

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite
irreducible `W` (the Coxeter graph is a tree: the `(t, s)` entry of the adjugate of `D(z) = (1 + z²) I - 2 z N` over `ℝ[z]` is `π(s, t) z^d P_X(z²)`
with `d = d(s, t)` and `X = S - [s, t]` (`P_X = detPoly M X`). -/
theorem pathCofactor [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (s t : B) :
    (Defs.chebPolyMat (chebN M)).adjugate t s =
      Polynomial.C (pathWeight M s t) * Polynomial.X ^ (coxeterGraph M).dist s t *
        detPoly M (Finset.univ \ pathSet M s t) := by
  have hacyc := Glue.coxeterGraph_isAcyclic cs
  have hconn : (coxeterGraph M).Connected := hirr.2
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist s t
  have hS3 := mem_pathSet_iff hacyc hconn p hp hlen
  rw [PathAuxForest.adjugate_forest hacyc _ (fun u v huv h => chebPolyMat_adj u v huv h) p hp
      (pathSet M s t) hS3, PathAuxForest.pathFactor _ p hp _ hS3,
    PathAuxForest.sign_formPerm_support p hp, pathWeight_eq hacyc hconn p hp hlen, ← hlen,
    det_submatrix_eq_detPoly]
  congr 1
  rw [Finset.prod_congr rfl (fun j hj => chebPolyMat_of_ne _
      (p.adj_getVert_succ (Finset.mem_range.mp hj)).ne.symm)]
  rw [Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_prod]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- from `D G = I` and `adj(D) D = det(D) I` (`Matrix.adjugate_mul`),
`det(D) G = adj(D)` entrywise; `det D` is `detPoly M univ` after reindexing the subtype of `Finset.univ`, and the
map `ℝ[z] → ℝ⟦z⟧` is a ring hom commuting with `det` and `adjugate`. -/
theorem pathGF [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (s t : B) (hG : Defs.ChebGF (chebN M)) :
    (detPoly M Finset.univ : PowerSeries ℝ) * PowerSeries.mk (fun j => chebV (chebN M) (j + 1) t s) =
      PowerSeries.C (pathWeight M s t) * (PowerSeries.X : PowerSeries ℝ) ^ (coxeterGraph M).dist s t *
        (detPoly M (Finset.univ \ pathSet M s t) : PowerSeries ℝ) := by
  have hcof := pathCofactor cs hirr s t
  have hG' : (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* PowerSeries ℝ).mapMatrix
      (Defs.chebPolyMat (chebN M)) * Defs.chebGFMat (chebN M) = 1 := hG
  have hadj : ((Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* PowerSeries ℝ).mapMatrix
        (Defs.chebPolyMat (chebN M))).adjugate =
      ((Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* PowerSeries ℝ).mapMatrix
        (Defs.chebPolyMat (chebN M))).det • Defs.chebGFMat (chebN M) := by
    calc ((Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* PowerSeries ℝ).mapMatrix
          (Defs.chebPolyMat (chebN M))).adjugate
        = ((Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* PowerSeries ℝ).mapMatrix
            (Defs.chebPolyMat (chebN M))).adjugate *
            ((Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* PowerSeries ℝ).mapMatrix
              (Defs.chebPolyMat (chebN M)) * Defs.chebGFMat (chebN M)) := by
          rw [hG', Matrix.mul_one]
      _ = (((Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* PowerSeries ℝ).mapMatrix
            (Defs.chebPolyMat (chebN M))).adjugate *
            (Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* PowerSeries ℝ).mapMatrix
              (Defs.chebPolyMat (chebN M))) * Defs.chebGFMat (chebN M) := by
          rw [Matrix.mul_assoc]
      _ = ((Polynomial.coeToPowerSeries.ringHom : Polynomial ℝ →+* PowerSeries ℝ).mapMatrix
            (Defs.chebPolyMat (chebN M))).det • Defs.chebGFMat (chebN M) := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hentry := congrFun (congrFun hadj t) s
  rw [Matrix.smul_apply, smul_eq_mul, ← RingHom.map_adjugate, ← RingHom.map_det,
    RingHom.mapMatrix_apply, Matrix.map_apply, hcof, det_chebPolyMat] at hentry
  simp only [Defs.chebGFMat, Matrix.of_apply, Polynomial.coeToPowerSeries.ringHom_apply] at hentry
  rw [← hentry, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_C]

end Exports

end Path

end F27
