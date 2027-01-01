/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.Main
public import Library.Base009.Glue
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.Order.Units

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace NjApiAux

open F9

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ## 1. Conjugate simple reflections across a bridge -/

/-- If `σ(w) α_a = α_b` for an edge `a - b` of the Coxeter graph (a forest), then `m_ab` is odd: otherwise the cut
homomorphism `W → ℤˣ` (`s_i ↦ -1` on the side of `a` of the bridge, `1` elsewhere) separates the conjugates
`s_a`, `s_b`. -/
theorem odd_of_root_conj [Finite W] (cs : CoxeterSystem M W) {a b : B} (hadj : (coxeterGraph M).Adj a b)
    {w : W} (hw : CoxeterSystem.geometricRepresentation cs w (simpleRoot a) = simpleRoot b) :
    Odd (M a b) := by
  classical
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph B, G' = (coxeterGraph M).deleteEdges {s(a, b)} := ⟨_, rfl⟩
  have hbr : ¬ G'.Reachable a b := by
    rw [hG']
    exact SimpleGraph.isBridge_iff.1
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 (Glue.coxeterGraph_isAcyclic cs) hadj)
  obtain ⟨f, hf⟩ : ∃ f : B → ℤˣ, ∀ i, f i = if G'.Reachable a i then -1 else 1 := ⟨_, fun _ => rfl⟩
  have hlift : M.IsLiftable f := by
    intro i i'
    by_cases hii : f i = f i'
    · rw [hii, Int.units_mul_self, one_pow]
    · have hev' : Even (M i i') := by
        by_contra hodd'
        rw [Nat.not_even_iff_odd] at hodd'
        apply hii
        have hne : i ≠ i' := by
          rintro rfl
          exact hii rfl
        have hadj' : G'.Adj i i' := by
          rw [hG', SimpleGraph.deleteEdges_adj]
          refine ⟨?_, ?_⟩
          · rw [coxeterGraph, SimpleGraph.fromRel_adj]
            refine ⟨hne, Or.inl ?_⟩
            intro h2
            rw [h2] at hodd'
            exact absurd hodd' (by decide)
          · intro hmem
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (Nat.not_even_iff_odd.2 hodd') hev
            · rw [M.symmetric] at hodd'
              exact (Nat.not_even_iff_odd.2 hodd') hev
        have hiff : G'.Reachable a i ↔ G'.Reachable a i' :=
          ⟨fun h => h.trans hadj'.reachable, fun h => h.trans hadj'.symm.reachable⟩
        rw [hf, hf]
        by_cases hr : G'.Reachable a i
        · rw [if_pos hr, if_pos (hiff.1 hr)]
        · rw [if_neg hr, if_neg (fun h => hr (hiff.2 h))]
      obtain ⟨k, hk⟩ := hev'
      rw [hk, ← two_mul, pow_mul, sq, Int.units_mul_self, one_pow]
  have hconj := Glue.conj_eq_of_root_eq cs (w := w) (w' := 1) (i := a) (j := b)
    (by rw [hw, Glue.geometricRepresentation_one_apply])
  have h1 := congrArg (cs.lift ⟨f, hlift⟩) hconj
  simp only [map_mul, map_inv, map_one, one_mul, inv_one, mul_one, cs.lift_apply_simple] at h1
  have h2 : cs.lift ⟨f, hlift⟩ w * f a * (cs.lift ⟨f, hlift⟩ w)⁻¹ = f a := by
    rw [mul_comm (cs.lift ⟨f, hlift⟩ w) (f a), mul_inv_cancel_right]
  rw [h2, hf, hf, if_pos (SimpleGraph.Reachable.refl a), if_neg hbr] at h1
  exact absurd (congrArg Units.val h1) (by norm_num)

/-! ## 2. A colour-reversing automorphism of a finite tree flips an edge -/

/-- A property that is invariant along edges propagates along walks. -/
theorem walk_const {V : Type} {G : SimpleGraph V} {P : V → Prop} (hP : ∀ u v, G.Adj u v → (P u ↔ P v))
    {u v : V} (p : G.Walk u v) (hu : P u) : P v := by
  induction p with
  | nil => exact hu
  | cons h q ih => exact ih ((hP _ _ h).1 hu)

/-- A graph automorphism `D` of a finite tree that reverses a 2-colouring flips an edge: some power `D^k` maps an
endpoint `u` of an edge `u - v` to `v`. -/
theorem flip_edge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hT : G.IsTree)
    (c : V → Bool) (D : Equiv.Perm V) (hadj : ∀ u v, G.Adj (D u) (D v) ↔ G.Adj u v)
    (hrev : ∀ u, c (D u) ≠ c u) : ∃ (k : ℕ) (u v : V), G.Adj u v ∧ (D ^ k) u = v := by
  classical
  have hneg : ∀ x, c (D x) = !c x := by
    intro x
    have h := hrev x
    revert h
    cases c (D x) <;> cases c x <;> decide
  have hcolk : ∀ k x, c ((D ^ k) x) = if Even k then c x else !c x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, hneg, ih]
      by_cases hk : Even k
      · rw [if_pos hk, if_neg (Nat.not_even_iff_odd.2 hk.add_one)]
      · rw [if_neg hk, if_pos (Nat.even_add_one.2 hk)]
        simp
  have hadjk : ∀ k u v, G.Adj ((D ^ k) u) ((D ^ k) v) ↔ G.Adj u v := by
    intro k
    induction k with
    | zero => intro u v; simp
    | succ k ih => intro u v; rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hadj, ih]
  obtain ⟨a, r', hr', hr⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos D).ne'
  obtain ⟨D', hD'⟩ : ∃ D' : Equiv.Perm V, D' = D ^ r' := ⟨_, rfl⟩
  have hpow : D' ^ (2 ^ a) = 1 := by
    rw [hD', ← pow_mul, mul_comm, ← hr, pow_orderOf_eq_one]
  have hcolD' : ∀ x, c (D' x) ≠ c x := by
    intro x
    rw [hD', hcolk, if_neg (Nat.not_even_iff_odd.2 hr')]
    cases c x <;> decide
  have hadjD' : ∀ u v, G.Adj (D' u) (D' v) ↔ G.Adj u v := by
    intro u v
    rw [hD']
    exact hadjk r' u v
  obtain ⟨φ, hφ⟩ : ∃ φ : G ≃g G, ∀ x, φ x = D' x := ⟨⟨D', fun {u v} => hadjD' u v⟩, fun _ => rfl⟩
  have hσ : ∀ x : G.edgeSet, (φ.mapEdgeSet x : Sym2 V) = Sym2.map D' x := by
    intro x
    show Sym2.map φ x = Sym2.map D' x
    congr 1
    funext y
    exact hφ y
  have hσpow : ∀ n (x : G.edgeSet), ((φ.mapEdgeSet ^ n) x : Sym2 V) = Sym2.map ⇑(D' ^ n) x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih, Sym2.map_map, pow_succ', Equiv.Perm.coe_mul]
  have hσ1 : φ.mapEdgeSet ^ (2 ^ a) = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    simp [hσpow, hpow]
  -- the tree has an odd number of edges
  have hV : Fintype.card V = 2 * Fintype.card {x // c x = true} := by
    have h1 : Fintype.card {x // c x = true} = Fintype.card {x // ¬ c x = true} :=
      Fintype.card_congr (Equiv.subtypeEquiv D (fun x => by rw [hneg]; cases c x <;> decide))
    have h2 := Fintype.card_congr (Equiv.sumCompl (fun x => c x = true))
    rw [Fintype.card_sum, ← h1] at h2
    omega
  have hE := hT.card_edgeFinset
  rw [SimpleGraph.edgeFinset_card] at hE
  have hcard : ¬ 2 ∣ Fintype.card G.edgeSet := by omega
  obtain ⟨⟨x, hx⟩, hfix⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := a) hcard hσ1
  have hfix' : Sym2.map D' x = x := by
    have h := congrArg Subtype.val hfix
    rw [hσ] at h
    exact h
  clear hfix
  induction x using Sym2.ind with
  | h u v =>
    rw [Sym2.map_mk, Sym2.eq_iff] at hfix'
    rcases hfix' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd (congrArg c h1) (hcolD' u)
    · exact ⟨r', u, v, (SimpleGraph.mem_edgeSet G).1 hx, by rw [← hD']; exact h1⟩

theorem sum_of_mulVec [Fintype B] [inst0 : DecidableEq B] {z : B → ℝ} {μ : ℝ}
    (h : (cosMatrix M).mulVec z = μ • z) (inst : DecidableEq B) (i : B) :
    ∑ j ∈ @Finset.erase B inst Finset.univ i, Real.cos (Real.pi / (M i j : ℝ)) * z j = μ * z i := by
  obtain rfl : inst = inst0 := Subsingleton.elim _ _
  have h1 := congrFun h i
  rw [Plane.mulVec_apply', Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), Plane.cosMatrix_apply, if_pos rfl, zero_mul,
    add_zero] at h1
  rw [← h1]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Plane.cosMatrix_apply, if_neg (Ne.symm (Finset.ne_of_mem_erase hj))]

/-- `D` preserves the colours. -/
theorem nj9 [Fintype B] [Finite W] (cs : CoxeterSystem M W) {B' W' : Type} [Fintype B'] [DecidableEq B']
    [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs')
    (hirr' : F9.IsIrreducible M') (e : B' → B) (he : Function.Injective e)
    (hM : ∀ i i', M' i i' = M (e i) (e i'))
    (hbis : ∀ z : B' → ℝ, (∀ i, 0 < z i) → ∀ μ : ℝ, (cosMatrix M').mulVec z = μ • z →
      ∀ x y, x ≠ y → Odd (M' x y) → z x ≠ z y)
    (ν : W) (D : Equiv.Perm B')
    (hν : ∀ i, CoxeterSystem.geometricRepresentation cs ν (simpleRoot (e i)) = simpleRoot (e (D i))) :
    ∀ i, χ'.colour (D i) = χ'.colour i := by
  classical

  have hcos : ∀ i j, Real.cos (Real.pi / (M' (D i) (D j) : ℝ)) = Real.cos (Real.pi / (M' i j : ℝ)) := by
    intro i j
    have h := Glue.geometricForm_geometricRepresentation cs ν (simpleRoot (e i)) (simpleRoot (e j))
    rw [hν, hν, Glue.geometricForm_simpleRoot_simpleRoot, Glue.geometricForm_simpleRoot_simpleRoot,
      ← hM, ← hM] at h
    exact neg_inj.1 h
  have hN : ∀ i j, cosMatrix M' (D i) (D j) = cosMatrix M' i j := by
    intro i j
    simp only [Plane.cosMatrix_apply, hcos, D.apply_eq_iff_eq]
  have hadjD : ∀ u v, (coxeterGraph M').Adj (D u) (D v) ↔ (coxeterGraph M').Adj u v := by
    intro u v
    rw [← Plane.supportGraph_cosMatrix cs']
    simp only [supportGraph, SimpleGraph.fromRel_adj, hN, ne_eq, D.apply_eq_iff_eq]

  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0⟩ := hcon
  have hstep : ∀ u v, (coxeterGraph M').Adj u v →
      (χ'.colour (D u) ≠ χ'.colour u ↔ χ'.colour (D v) ≠ χ'.colour v) := by
    intro u v huv
    have h1 := Glue.colour_ne_of_adj χ' huv
    have h2 := Glue.colour_ne_of_adj χ' ((hadjD u v).2 huv)
    revert h1 h2
    cases χ'.colour u <;> cases χ'.colour v <;> cases χ'.colour (D u) <;> cases χ'.colour (D v) <;> decide
  have hrev : ∀ u, χ'.colour (D u) ≠ χ'.colour u := by
    intro u
    obtain ⟨p⟩ := hirr'.2.preconnected i0 u
    exact walk_const (P := fun u => χ'.colour (D u) ≠ χ'.colour u) hstep p hi0

  have hne : Nonempty B' := hirr'.1
  obtain ⟨μ, z, hz, hNz, -, huniq⟩ := Glue.perronFrobenius_symm (cosMatrix M') Plane.cosMatrix_isSymm
    (Plane.cosMatrix_nonneg cs') (by rw [Plane.supportGraph_cosMatrix cs']; exact hirr'.2)
  have hu : (cosMatrix M').mulVec (fun i => z (D i)) = μ • (fun i => z (D i)) := by
    funext i
    rw [Plane.mulVec_apply', Pi.smul_apply, smul_eq_mul]
    have h1 := congrFun hNz (D i)
    rw [Plane.mulVec_apply', Pi.smul_apply, smul_eq_mul] at h1
    calc ∑ j, cosMatrix M' i j * z (D j) = ∑ j, cosMatrix M' (D i) (D j) * z (D j) := by simp only [hN]
      _ = ∑ k, cosMatrix M' (D i) k * z k := Equiv.sum_comp D (fun k => cosMatrix M' (D i) k * z k)
      _ = μ * z (D i) := h1
  obtain ⟨cc, hcc⟩ := huniq _ hu
  have hsum : ∑ i, z i = cc * ∑ i, z i := by
    rw [Finset.mul_sum, ← Equiv.sum_comp D z]
    exact Finset.sum_congr rfl (fun i _ => congrFun hcc i)
  have hpos : 0 < ∑ i, z i := Finset.sum_pos (fun i _ => hz i) Finset.univ_nonempty
  have hcc1 : cc = 1 := by
    have h3 : (cc - 1) * ∑ i, z i = 0 := by linear_combination -1 * hsum
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  have hzD : ∀ i, z (D i) = z i := by
    intro i
    have := congrFun hcc i
    simpa [hcc1] using this

  have hT : (coxeterGraph M').IsTree := ⟨hirr'.2, Glue.coxeterGraph_isAcyclic cs'⟩
  obtain ⟨k, u, v, huv, hk⟩ := flip_edge (coxeterGraph M') hT χ'.colour D hadjD hrev

  have hνk : ∀ n i, CoxeterSystem.geometricRepresentation cs (ν ^ n) (simpleRoot (e i)) =
      simpleRoot (e ((D ^ n) i)) := by
    intro n
    induction n with
    | zero => intro i; rw [pow_zero, pow_zero, Glue.geometricRepresentation_one_apply, Equiv.Perm.one_apply]
    | succ n ih =>
      intro i
      rw [pow_succ', pow_succ', Glue.geometricRepresentation_mul_apply, ih, hν, Equiv.Perm.mul_apply]
  have hzk : ∀ n i, z ((D ^ n) i) = z i := by
    intro n
    induction n with
    | zero => intro i; rw [pow_zero, Equiv.Perm.one_apply]
    | succ n ih => intro i; rw [pow_succ', Equiv.Perm.mul_apply, hzD, ih]
  have hne' : u ≠ v := (coxeterGraph M').ne_of_adj huv
  have hadjbig : (coxeterGraph M).Adj (e u) (e v) := by
    rw [coxeterGraph, SimpleGraph.fromRel_adj] at huv ⊢
    refine ⟨he.ne hne', ?_⟩
    rcases huv.2 with h | h
    · left
      rw [← hM]
      exact h
    · right
      rw [← hM]
      exact h
  have hodd : Odd (M (e u) (e v)) := by
    apply odd_of_root_conj cs hadjbig (w := ν ^ k)
    rw [hνk, hk]
  rw [← hM] at hodd

  exact hbis z hz μ hNz u v hne' hodd (by rw [← hk, hzk])

end NjApiAux

end F51
