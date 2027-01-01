/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base025.Glue
public import Library.Base025.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F25

namespace Cone

section Coord

variable {B : Type*} {M : CoxeterMatrix B}

/-- (A) `B(α_t, v) = Σ_{k ∈ supp v} v_k B(α_k, α_t)`. -/
theorem formRoot_eq_sum (t : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot t) v =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot t) := by
  rw [Glue.geometricForm_comm]
  exact Glue.form_eq_sum v (simpleRoot t)

/-- (A) If `v_t = 0` and `B(α_t, v) ≠ 0`, some neighbour `k` of `t` has `v_k ≠ 0`. -/
theorem exists_adj_of_form_ne_zero {t : B} {v : B →₀ ℝ} (hvt : v t = 0)
    (h : CoxeterMatrix.geometricForm M (simpleRoot t) v ≠ 0) :
    ∃ k, (coxeterGraph M).Adj k t ∧ v k ≠ 0 := by
  rw [formRoot_eq_sum] at h
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hvk : v k ≠ 0 := Finsupp.mem_support_iff.mp hk
  have hkt : k ≠ t := fun hkt => hvk (hkt ▸ hvt)
  refine ⟨k, ?_, hvk⟩
  by_contra hadj
  apply hne
  rw [Glue.geometricForm_simpleRoot_of_not_adj hkt hadj, mul_zero]

/-- (D) The support of `α_x` lies in `ball(x, 0)`. -/
theorem rootSupp (x : B) :
    ∀ t, simpleRoot x t ≠ 0 → (coxeterGraph M).Reachable x t ∧ (coxeterGraph M).dist x t ≤ 0 := by
  intro t ht
  by_cases h : t = x
  · subst h
    exact ⟨SimpleGraph.Reachable.refl _, le_of_eq SimpleGraph.dist_self⟩
  · exact absurd (Glue.simpleRoot_apply_of_ne h) ht

/-- (D) The front of `α_x` at radius `0`: the value at `x` is the weight `1` of the empty walk. -/
theorem rootFront (x : B) :
    ∀ (t : B) (p : (coxeterGraph M).Walk x t), p.length = (coxeterGraph M).dist x t →
      (coxeterGraph M).dist x t = 0 → simpleRoot x t = pathWeight M p := by
  intro t p hp hd
  have h0 : p.length = 0 := by omega
  have hxt : x = t := SimpleGraph.Walk.eq_of_length_eq_zero h0
  subst hxt
  rw [Glue.simpleRoot_apply_self, Glue.pathWeight_of_length_eq_zero M p h0]

end Coord

section Parity

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- (E) The parity condition is unchanged when the radius grows by an even number. -/
theorem parShift {cs : CoxeterSystem M W} (χ : Bicolouring cs) {x : B} {R : ℕ}
    (hpar : ∀ t, (coxeterGraph M).Reachable x t →
      (χ.colour t = true ↔ Even ((coxeterGraph M).dist x t + R))) (j : ℕ) :
    ∀ t, (coxeterGraph M).Reachable x t →
      (χ.colour t = true ↔ Even ((coxeterGraph M).dist x t + (R + 2 * j))) := by
  intro t ht
  rw [hpar t ht, Nat.even_iff, Nat.even_iff]
  constructor <;> intro h <;> omega

/-- (D) Black start: the sphere of radius `d` around a black node is black iff `d` is even. -/
theorem parBlack {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hF : Defs.ForestFacts (coxeterGraph M))
    {b : B} (hb : χ.colour b = true) :
    ∀ t, (coxeterGraph M).Reachable b t →
      (χ.colour t = true ↔ Even ((coxeterGraph M).dist b t + 0)) := by
  obtain ⟨-, h2, -, -⟩ := hF
  intro t ht
  have h := h2 χ.colour (fun u v huv => Glue.colour_ne_of_adj χ huv) b t ht
  rw [hb] at h
  rw [add_zero]
  exact h

/-- (D) White start: the sphere of radius `d` around a white node is black iff `d + 1` is even. -/
theorem parWhite {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hF : Defs.ForestFacts (coxeterGraph M))
    {w : B} (hw : χ.colour w = false) :
    ∀ t, (coxeterGraph M).Reachable w t →
      (χ.colour t = true ↔ Even ((coxeterGraph M).dist w t + 1)) := by
  obtain ⟨-, h2, -, -⟩ := hF
  intro t ht
  have h := h2 χ.colour (fun u v huv => Glue.colour_ne_of_adj χ huv) w t ht
  rw [hw] at h
  rw [Nat.even_add_one, ← h]
  cases χ.colour t <;> simp

end Parity

section Step

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- (B) One colour-class product moves the support out by at most one step. -/
theorem suppProd [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hF : Defs.ForestFacts (coxeterGraph M)) (β : Bool) (x : B) (R : ℕ) (v : B →₀ ℝ)
    (hsupp : ∀ t, v t ≠ 0 → (coxeterGraph M).Reachable x t ∧ (coxeterGraph M).dist x t ≤ R) :
    ∀ t, CoxeterSystem.geometricRepresentation cs (χ.prod β) v t ≠ 0 →
      (coxeterGraph M).Reachable x t ∧ (coxeterGraph M).dist x t ≤ R + 1 := by
  obtain ⟨h1, -, -, -⟩ := hF
  intro t ht
  rw [Glue.prod_apply_apply] at ht
  by_cases hvt : v t = 0
  · split_ifs at ht with hc
    · rw [hvt, zero_sub, neg_ne_zero] at ht
      have hB : CoxeterMatrix.geometricForm M (simpleRoot t) v ≠ 0 := by
        intro h0
        apply ht
        rw [h0, mul_zero]
      obtain ⟨k, hadj, hvk⟩ := exists_adj_of_form_ne_zero hvt hB
      obtain ⟨hrk, hdk⟩ := hsupp k hvk
      obtain ⟨hrt, hdt⟩ := h1 x k t hadj hrk
      exact ⟨hrt, by omega⟩
    · exact absurd hvt ht
  · obtain ⟨hr, hd⟩ := hsupp t hvt
    exact ⟨hr, by omega⟩

/-- (C) The front value one step further out: for a node `t` of colour `β` at distance `R + 1` from `x`, and a
geodesic `p` from `x` to `t`, the `t`-coordinate of `σ(χ.prod β) v` is the weight of `p`, through the unique
predecessor `q` of `t` on geodesics from `x`. -/
theorem frontProd [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hF : Defs.ForestFacts (coxeterGraph M)) (β : Bool) (x : B) (R : ℕ) (v : B →₀ ℝ)
    (hsupp : ∀ t, v t ≠ 0 → (coxeterGraph M).Reachable x t ∧ (coxeterGraph M).dist x t ≤ R)
    (hfront : ∀ (t : B) (p : (coxeterGraph M).Walk x t), p.length = (coxeterGraph M).dist x t →
      (coxeterGraph M).dist x t = R → v t = pathWeight M p)
    {t : B} (p : (coxeterGraph M).Walk x t) (hp : p.length = (coxeterGraph M).dist x t)
    (hd : (coxeterGraph M).dist x t = R + 1) (hc : χ.colour t = β) :
    CoxeterSystem.geometricRepresentation cs (χ.prod β) v t = pathWeight M p := by
  obtain ⟨h1, -, h3, h4⟩ := hF
  have hrt : (coxeterGraph M).Reachable x t := ⟨p⟩
  have hvt : v t = 0 := by
    by_contra h
    have := (hsupp t h).2
    omega
  obtain ⟨q, hq, p', hpq, hp'⟩ := h4 x t p hp (by omega)
  have hlen : p.length = p'.length + 1 := by
    rw [hpq, SimpleGraph.Walk.length_concat]
  have hdq : (coxeterGraph M).dist x q = R := by omega
  have hvq : v q = pathWeight M p' := hfront q p' hp' hdq
  have hB : CoxeterMatrix.geometricForm M (simpleRoot t) v =
      v q * CoxeterMatrix.geometricForm M (simpleRoot q) (simpleRoot t) := by
    rw [formRoot_eq_sum]
    refine Finset.sum_eq_single q ?_ ?_
    · intro k hk hkq
      have hvk : v k ≠ 0 := Finsupp.mem_support_iff.mp hk
      obtain ⟨hrk, hdk⟩ := hsupp k hvk
      have hkt : k ≠ t := by
        intro hkt
        rw [hkt] at hdk
        omega
      by_cases hadj : (coxeterGraph M).Adj k t
      · exfalso
        obtain ⟨-, hle⟩ := h1 x k t hadj hrk
        exact hkq (h3 x t k q hrt hadj hq (by omega) (by omega))
      · rw [Glue.geometricForm_simpleRoot_of_not_adj hkt hadj, mul_zero]
    · intro hq'
      rw [Finsupp.notMem_support_iff.mp hq', zero_mul]
  rw [Glue.prod_apply_apply, ite_eq_left hc, hvt, hB, hvq, Glue.geometricForm_simpleRoot_simpleRoot, hpq,
    Glue.pathWeight_concat]
  ring

/-- (C) One step of `c = c_b c_w` from a black sphere of radius `R`: the support moves out by at most two steps,
and the values on the spheres `R + 1` (white) and `R + 2` (black) are path weights. -/
theorem coneStep [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hF : Defs.ForestFacts (coxeterGraph M)) (x : B) (R : ℕ) (v : B →₀ ℝ)
    (hsupp : ∀ t, v t ≠ 0 → (coxeterGraph M).Reachable x t ∧ (coxeterGraph M).dist x t ≤ R)
    (hpar : ∀ t, (coxeterGraph M).Reachable x t →
      (χ.colour t = true ↔ Even ((coxeterGraph M).dist x t + R)))
    (hfront : ∀ (t : B) (p : (coxeterGraph M).Walk x t), p.length = (coxeterGraph M).dist x t →
      (coxeterGraph M).dist x t = R → v t = pathWeight M p) :
    (∀ t, CoxeterSystem.geometricRepresentation cs (coxElt χ) v t ≠ 0 →
      (coxeterGraph M).Reachable x t ∧ (coxeterGraph M).dist x t ≤ R + 2) ∧
    (∀ (t : B) (p : (coxeterGraph M).Walk x t), p.length = (coxeterGraph M).dist x t →
      (coxeterGraph M).dist x t = R + 1 →
        CoxeterSystem.geometricRepresentation cs (coxElt χ) v t = pathWeight M p) ∧
    (∀ (t : B) (p : (coxeterGraph M).Walk x t), p.length = (coxeterGraph M).dist x t →
      (coxeterGraph M).dist x t = R + 2 →
        CoxeterSystem.geometricRepresentation cs (coxElt χ) v t = pathWeight M p) := by
  have hsu := suppProd χ hF false x R v hsupp
  have hwhite : ∀ t : B, (coxeterGraph M).Reachable x t → (coxeterGraph M).dist x t = R + 1 →
      χ.colour t = false := by
    intro t hr hd
    have h := hpar t hr
    rw [hd] at h
    have hne : ¬ Even (R + 1 + R) := by
      rw [Nat.even_iff]
      omega
    cases hct : χ.colour t
    · rfl
    · exact absurd (h.mp hct) hne
  have hblack : ∀ t : B, (coxeterGraph M).Reachable x t → (coxeterGraph M).dist x t = R + 2 →
      χ.colour t = true := by
    intro t hr hd
    have h := hpar t hr
    rw [hd] at h
    exact h.mpr (by rw [Nat.even_iff]; omega)
  have hfu : ∀ (t : B) (p : (coxeterGraph M).Walk x t), p.length = (coxeterGraph M).dist x t →
      (coxeterGraph M).dist x t = R + 1 →
        CoxeterSystem.geometricRepresentation cs (χ.prod false) v t = pathWeight M p :=
    fun t p hp hd => frontProd χ hF false x R v hsupp hfront p hp hd (hwhite t ⟨p⟩ hd)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [Glue.coxElt_apply] at ht
    have h := suppProd χ hF true x (R + 1) _ hsu t ht
    exact ⟨h.1, by omega⟩
  · intro t p hp hd
    have hne : ¬ χ.colour t = true := by
      rw [hwhite t ⟨p⟩ hd]
      exact Bool.false_ne_true
    rw [Glue.coxElt_apply, Glue.prod_apply_apply, ite_eq_right hne]
    exact hfu t p hp hd
  · intro t p hp hd
    rw [Glue.coxElt_apply]
    exact frontProd χ hF true x (R + 1) _ hsu hfu p hp (by omega) (hblack t ⟨p⟩ hd)

/-- (E) Iterating the step: the support ball and the front of `σ(c^j) v` at radius `R + 2 j`. -/
theorem coneIter [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hF : Defs.ForestFacts (coxeterGraph M)) (x : B) (R : ℕ) (v : B →₀ ℝ)
    (hsupp : ∀ t, v t ≠ 0 → (coxeterGraph M).Reachable x t ∧ (coxeterGraph M).dist x t ≤ R)
    (hpar : ∀ t, (coxeterGraph M).Reachable x t →
      (χ.colour t = true ↔ Even ((coxeterGraph M).dist x t + R)))
    (hfront : ∀ (t : B) (p : (coxeterGraph M).Walk x t), p.length = (coxeterGraph M).dist x t →
      (coxeterGraph M).dist x t = R → v t = pathWeight M p) (j : ℕ) :
    (∀ t, CoxeterSystem.geometricRepresentation cs (coxElt χ ^ j) v t ≠ 0 →
      (coxeterGraph M).Reachable x t ∧ (coxeterGraph M).dist x t ≤ R + 2 * j) ∧
    (∀ (t : B) (p : (coxeterGraph M).Walk x t), p.length = (coxeterGraph M).dist x t →
      (coxeterGraph M).dist x t = R + 2 * j →
        CoxeterSystem.geometricRepresentation cs (coxElt χ ^ j) v t = pathWeight M p) := by
  induction j with
  | zero =>
    simp only [pow_zero, Glue.geometricRepresentation_one_apply, mul_zero, add_zero]
    exact ⟨hsupp, hfront⟩
  | succ j ih =>
    obtain ⟨ihs, ihf⟩ := ih
    obtain ⟨hs, -, hf⟩ := coneStep χ hF x (R + 2 * j) _ ihs (parShift χ hpar j) ihf
    rw [pow_succ', Glue.geometricRepresentation_mul_apply]
    refine ⟨fun t ht => ?_, fun t p hp hd => ?_⟩
    · have h := hs t ht
      exact ⟨h.1, by omega⟩
    · exact hf t p hp (by omega)

/-- (E) The fronts of `σ(c^(j+1)) v` at radii `R + 2 j + 1` and `R + 2 j + 2`. -/
theorem frontSucc [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hF : Defs.ForestFacts (coxeterGraph M)) (x : B) (R : ℕ) (v : B →₀ ℝ)
    (hsupp : ∀ t, v t ≠ 0 → (coxeterGraph M).Reachable x t ∧ (coxeterGraph M).dist x t ≤ R)
    (hpar : ∀ t, (coxeterGraph M).Reachable x t →
      (χ.colour t = true ↔ Even ((coxeterGraph M).dist x t + R)))
    (hfront : ∀ (t : B) (p : (coxeterGraph M).Walk x t), p.length = (coxeterGraph M).dist x t →
      (coxeterGraph M).dist x t = R → v t = pathWeight M p) (j : ℕ) :
    ∀ (t : B) (p : (coxeterGraph M).Walk x t), p.length = (coxeterGraph M).dist x t →
      ((coxeterGraph M).dist x t = R + 2 * j + 1 ∨ (coxeterGraph M).dist x t = R + 2 * j + 2) →
        CoxeterSystem.geometricRepresentation cs (coxElt χ ^ (j + 1)) v t = pathWeight M p := by
  obtain ⟨hs, hf⟩ := coneIter χ hF x R v hsupp hpar hfront j
  obtain ⟨-, hf1, hf2⟩ := coneStep χ hF x (R + 2 * j) _ hs (parShift χ hpar j) hf
  intro t p hp hd
  rw [pow_succ', Glue.geometricRepresentation_mul_apply]
  rcases hd with hd | hd
  · exact hf1 t p hp hd
  · exact hf2 t p hp hd

end Step

section White

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- (D) `σ(c_w) α_w = -α_w` for a white node `w`. -/
theorem prodFalse_root [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {w : B}
    (hw : χ.colour w = false) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot w) = -simpleRoot w := by
  ext j
  rw [Glue.prod_apply_apply, Finsupp.neg_apply]
  by_cases hjw : j = w
  · subst hjw
    rw [ite_eq_left hw, Glue.geometricForm_simpleRoot_self, Glue.simpleRoot_apply_self]
    norm_num
  · rw [Glue.simpleRoot_apply_of_ne hjw]
    split_ifs with hj
    · rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hjw (hj.trans hw.symm)]
      ring
    · ring

/-- (D) `-σ(c^(j+1)) α_w = σ(c^j) (σ(c_b) α_w)` for a white node `w`. -/
theorem neg_pow_succ_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {w : B}
    (hw : χ.colour w = false) (j : ℕ) :
    -(CoxeterSystem.geometricRepresentation cs (coxElt χ ^ (j + 1)) (simpleRoot w)) =
      CoxeterSystem.geometricRepresentation cs (coxElt χ ^ j)
        (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot w)) := by
  rw [pow_succ, Glue.geometricRepresentation_mul_apply, Glue.coxElt_apply, prodFalse_root χ hw, map_neg,
    map_neg, neg_neg]

/-- (D) The support of `σ(c_b) α_w` lies in `ball(w, 1)`. -/
theorem baseWhite_supp [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hF : Defs.ForestFacts (coxeterGraph M)) (w : B) :
    ∀ t, CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot w) t ≠ 0 →
      (coxeterGraph M).Reachable w t ∧ (coxeterGraph M).dist w t ≤ 1 := by
  intro t ht
  have h := suppProd χ hF true w 0 (simpleRoot w) (rootSupp w) t ht
  exact ⟨h.1, by omega⟩

/-- (D) The front of `σ(c_b) α_w` at radius `1`: a black neighbour `t` of `w` gets `2 cos (π / M w t)`. -/
theorem baseWhite_front [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hF : Defs.ForestFacts (coxeterGraph M)) {w : B} (hw : χ.colour w = false) :
    ∀ (t : B) (p : (coxeterGraph M).Walk w t), p.length = (coxeterGraph M).dist w t →
      (coxeterGraph M).dist w t = 1 →
        CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot w) t = pathWeight M p := by
  intro t p hp hd
  have hc : χ.colour t = true := by
    have h := parWhite χ hF hw t ⟨p⟩
    rw [hd] at h
    exact h.mpr ⟨1, rfl⟩
  exact frontProd χ hF true w 0 (simpleRoot w) (rootSupp w) (rootFront w) p hp (by omega) hc

/-- (D) The value of `σ(c_b) α_w` at `w` is `1`, the weight of the empty walk. -/
theorem baseWhite_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {w : B}
    (hw : χ.colour w = false) :
    ∀ (t : B) (p : (coxeterGraph M).Walk w t), p.length = (coxeterGraph M).dist w t →
      (coxeterGraph M).dist w t = 0 →
        CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot w) t = pathWeight M p := by
  intro t p hp hd
  have h0 : p.length = 0 := by omega
  have hwt : w = t := SimpleGraph.Walk.eq_of_length_eq_zero h0
  subst hwt
  have hne : ¬ χ.colour w = true := by
    rw [hw]
    exact Bool.false_ne_true
  rw [Glue.prod_apply_apply, ite_eq_right hne, Glue.simpleRoot_apply_self, Glue.pathWeight_of_length_eq_zero M p h0]

end White

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem cone_up_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {b : B}
    (hb : χ.colour b = true) (k : ℕ) (t : B)
    (ht : CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot b) t ≠ 0)
    (hF : Defs.ForestFacts (coxeterGraph M)) :
    (coxeterGraph M).Reachable b t ∧ (coxeterGraph M).dist b t ≤ 2 * k := by
  have h := (coneIter χ hF b 0 (simpleRoot b) (rootSupp b) (parBlack χ hF hb) (rootFront b) k).1 t ht
  exact ⟨h.1, by omega⟩

theorem cone_up_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {w : B}
    (hw : χ.colour w = false) {k : ℕ} (hk : 1 ≤ k) (t : B)
    (ht : CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot w) t ≠ 0)
    (hF : Defs.ForestFacts (coxeterGraph M)) :
    (coxeterGraph M).Reachable w t ∧ (coxeterGraph M).dist w t + 1 ≤ 2 * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have ht' : CoxeterSystem.geometricRepresentation cs (coxElt χ ^ j)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot w)) t ≠ 0 := by
    rw [← neg_pow_succ_white χ hw j, Finsupp.neg_apply, neg_ne_zero]
    exact ht
  have h := (coneIter χ hF w 1 _ (baseWhite_supp χ hF w) (parWhite χ hF hw)
    (baseWhite_front χ hF hw) j).1 t ht'
  exact ⟨h.1, by omega⟩

theorem cone_front_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {b t : B}
    (hb : χ.colour b = true) (k : ℕ) (p : (coxeterGraph M).Walk b t)
    (hp : p.length = (coxeterGraph M).dist b t)
    (hd : (coxeterGraph M).dist b t + 1 = 2 * k ∨ (coxeterGraph M).dist b t = 2 * k)
    (hF : Defs.ForestFacts (coxeterGraph M)) :
    CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot b) t = pathWeight M p := by
  rcases k with _ | k
  · have hd0 : (coxeterGraph M).dist b t = 0 := by omega
    rw [pow_zero, Glue.geometricRepresentation_one_apply]
    exact rootFront b t p hp hd0
  · exact frontSucc χ hF b 0 (simpleRoot b) (rootSupp b) (parBlack χ hF hb) (rootFront b) k t p hp
      (by omega)

theorem cone_front_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {w t : B}
    (hw : χ.colour w = false) (k : ℕ) (p : (coxeterGraph M).Walk w t)
    (hp : p.length = (coxeterGraph M).dist w t)
    (hd : (coxeterGraph M).dist w t + 2 = 2 * k ∨ (coxeterGraph M).dist w t + 1 = 2 * k)
    (hF : Defs.ForestFacts (coxeterGraph M)) :
    (-(CoxeterSystem.geometricRepresentation cs (coxElt χ ^ k) (simpleRoot w))) t = pathWeight M p := by
  rcases k with _ | k
  · exfalso
    omega
  · rw [neg_pow_succ_white χ hw k]
    rcases k with _ | k
    · rw [pow_zero, Glue.geometricRepresentation_one_apply]
      rcases hd with hd | hd
      · exact baseWhite_zero χ hw t p hp (by omega)
      · exact baseWhite_front χ hF hw t p hp (by omega)
    · exact frontSucc χ hF w 1 _ (baseWhite_supp χ hF w) (parWhite χ hF hw) (baseWhite_front χ hF hw) k t
        p hp (by omega)

end Exports

end Cone

end F25
