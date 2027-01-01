/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanqin
public import Library.Steps.Fanb3h
public import Library.Steps.Sec9x
public import Library.Steps.Fancor
public import Library.Steps.Ftcox
public import Library.Steps.Fussarm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ## The statement -/

namespace FANEND

section Statement
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (Below)
open FANATYPEA (IsPolytope0)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- A matrix satisfies one of them if and only if it satisfies the other one, and there is exactly one such matrix. -/
def MATN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω →
      (∀ N : Matrix B B ℝ, SEC9X.IsN χ ω N ↔ IsFanMatrix cs χ ω N) ∧ ∃! N : Matrix B B ℝ, SEC9X.IsN χ ω N

/-- `V_p = cos((p + 1/2) θ) / cos(θ/2)`, `θ = π/(h + 2)` -/
noncomputable def Vp {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : ℕ) : ℝ :=
  Real.cos (((p : ℝ) + 1 / 2) * ang χ) / Real.cos (ang χ / 2)

/-- `f` is the function that is linear on each cone of the fan and has the value `H_i` at all vectors `ζ^n g ω_i`;
`L` is a linear function with `L ≤ f` at the vectors `ζ^n g ω_i`. Let `y`, `y'` be vectors of `V` and `0 ≤ δ ≤ h + 2`, and let `L` and `f` be equal at `y` and at `ζ^δ y'`. For all integers `p, q ≥ 0`:
`V_p f(y) + V_q f(y') ≤ f(y + y')` if `p + q = δ`, and `V_p f(y) + V_q f(y') ≤ f(y - y')` if `p + q = h + 2 - δ`. (In print `y` and `y'` are ray vectors; here they are any vectors of `V`.) -/
def PTINEQ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ H : B → ℝ, (∀ i, 0 < H i) → (∀ (i i' : B) (g : W), ω i' = -F16.CoxeterSystem.geometricRepresentation cs g (ω i) → H i' = H i) →
        ∀ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f → (∀ (n : ℤ) (g : W) (i : B), f (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i) →
          ∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, Below cs χ ω H L →
            ∀ (y y' : B →₀ ℝ) (δ : ℕ), δ ≤ χ.order + 2 → L (y, 0) = f (y, 0) → L (zL χ δ y') = f (zL χ δ y') → ∀ p q : ℕ,
              (p + q = δ → Vp χ p * f (y, 0) + Vp χ q * f (y', 0) ≤ f (y + y', 0)) ∧
              (p + q = χ.order + 2 - δ → Vp χ p * f (y, 0) + Vp χ q * f (y', 0) ≤ f (y - y', 0))

/-- There are `g ∈ W` and `δ ∈ {0, 1}` as in Theorem 9.6: `c = g γ g⁻¹`, and `(t, i) ↦ (t + δ, i)` maps
the places of `ξ` onto the bipartite places, with `l^ξ_(t,i) = g l_(t+δ,i)` and `d^ξ_(t,i) = g d_(t+δ,i)`. Each place of `ξ` goes to a lift of a label. For all clusters `a`, `b` of places of `ξ` whose places go to the lifts with the numbers `μ_i`, `ν_j` of the labels
`a'_i`, `b'_j`, there is exactly one matrix `G` of the pair `a`, `b`, and: `G` is the matrix of the pair `a'`, `b'`; the operators up and down of the pair `a`, `b` exist and are unique, and so do those of the pair `a'`, `b'`; and there is a linear isomorphism `e`
from the space of the pair `a`, `b` to the space of the pair `a'`, `b'` that carries up to up, down to down, and so `Mo` = up + down to `Mo`. The map `e` is given by the bijection of the places: it moves the cut
from `s` to `s + δ`, and it sends the basis vector of the lift number `m` of `a_i` to the basis vector of the lift number `m + μ_i` of `a'_i`. -/
def COXMO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ l : List B, (∀ i, i ∈ l) → l.Nodup → ∀ ξ : B → ℤ, FTACY.HeightOf M l ξ →
      ∀ (c γ : W) (w : ℤ × B → B →₀ ℝ), c = (l.map cs.simple).prod → γ = χ.prod true * χ.prod false → w = FTACY.wO cs c ξ ω →
      ∃ (g : W) (δ : ℤ), (δ = 0 ∨ δ = 1) ∧ c = g * γ * g⁻¹ ∧
        ((∀ x, FTACY.PO ξ x ↔ FTACY.PB cs χ (x.1 + δ, x.2)) ∧ ∀ x, FTACY.PO ξ x → w x = F16.CoxeterSystem.geometricRepresentation cs g (FTACY.wB cs χ ω (x.1 + δ, x.2)) ∧
          FTACY.rt cs c w x = F16.CoxeterSystem.geometricRepresentation cs g (FTACY.rt cs γ (FTACY.wB cs χ ω) (x.1 + δ, x.2))) ∧
        (∀ x, FTACY.PO ξ x → ∃ (v : B →₀ ℝ) (m : ℤ), FTCOX.Lab cs χ c w (FTACY.PO ξ) g δ x v m) ∧
        ∀ (a b : B → ℤ × B) (a' b' : B → B →₀ ℝ) (μ ν : B → ℤ), FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a → FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order b →
          (∀ i, FTCOX.Lab cs χ c w (FTACY.PO ξ) g δ (a i) (a' i) (μ i)) → (∀ j, FTCOX.Lab cs χ c w (FTACY.PO ξ) g δ (b j) (b' j) (ν j)) →
          (∃! G : Matrix B B ℝ, FTCOX.IsWin cs c w χ.order a b G) ∧ ∀ G : Matrix B B ℝ, FTCOX.IsWin cs c w χ.order a b G →
            FANCHAR.Lists χ a' ∧ FANCHAR.Lists χ b' ∧ FANCHAR.IsWindow χ a' b' G ∧
            (∃! U, FTCOX.IsUpx cs χ.order a b G U) ∧ (∃! D, FTCOX.IsDnx cs χ.order a b G D) ∧ (∃! U', FANCHAR.IsUp χ a' b' G U') ∧ (∃! D', FANCHAR.IsDn χ a' b' G D') ∧
            ∃ (r : FANCHAR.HH B ≃ₗ[ℝ] FANCHAR.HH B) (e : FTCOX.seqx cs χ.order a b G ≃ₗ[ℝ] FANCHAR.cutSeq χ a' b' G),
              (∀ (i : B) (m : ℤ), r (FANCHAR.eA (i, m)) = FANCHAR.eA (i, m + μ i)) ∧ (∀ v s, (e v).1 (s + δ) = r (v.1 s)) ∧
              ∀ (U D : Module.End ℝ (FTCOX.seqx cs χ.order a b G)) (U' D' : Module.End ℝ (FANCHAR.cutSeq χ a' b' G)),
                FTCOX.IsUpx cs χ.order a b G U → FTCOX.IsDnx cs χ.order a b G D → FANCHAR.IsUp χ a' b' G U' → FANCHAR.IsDn χ a' b' G D' →
                  ∀ v, e (U v) = U' (e v) ∧ e (D v) = D' (e v) ∧ e ((U + D) v) = (U' + D') (e v)

/-- each finite Coxeter system with the matrix `M` has exactly `n` reflections; the matrices are those of Mathlib. -/
def REFLNUM : Prop :=
  FANCOR.Refl (_root_.CoxeterMatrix.A 3) 6 ∧ FANCOR.Refl (_root_.CoxeterMatrix.A 4) 10 ∧ FANCOR.Refl (_root_.CoxeterMatrix.B 3) 9

/-- `n ≤ 2`, or `W` is of type `A_3`, `A_4` or `B_3`: a numbering of the nodes carries `M` to the Coxeter matrix `A 3`, `A 4` or `B 3` of Mathlib -/
def SmallType {B : Type} [Fintype B] (M : CoxeterMatrix B) : Prop :=
  Fintype.card B ≤ 2 ∨ (∃ e : B ≃ Fin 3, ∀ i j, M i j = _root_.CoxeterMatrix.A 3 (e i) (e j)) ∨ (∃ e : B ≃ Fin 4, ∀ i j, M i j = _root_.CoxeterMatrix.A 4 (e i) (e j)) ∨
    ∃ e : B ≃ Fin 3, ∀ i j, M i j = _root_.CoxeterMatrix.B 3 (e i) (e j)

/-- the fan `Fan(W)` is the fan of the faces of a convex polytope with `0` in its interior if and only if `n ≤ 2` or `W` is of type
`A_3`, `A_4` or `B_3`. The same holds for each of the other three statements of Theorem pt:thm: there is a strictly convex function that is linear on each cone; `Fan(W)` is the normal fan of a convex polytope; the spectral
radius of the matrix `N` is less than `2`. So the four statements are equivalent.

Source: geometry paper, Main Theorem A, and Proposition 5.3, its last sentence.

Hand proof: Let N be the nonnegative matrix that belongs to the fan. Suppose that one of the first three conditions holds: a polytope with this face
fan, a polytope with this normal fan, or a strictly convex function that is linear on the cones. A theorem of this library (the tight inequalities at
the walls) then gives that the spectral radius of N is less than 2.

Suppose that the spectral radius is less than 2. The classification of these matrices in this library gives n <= 2 or one of the types A3, A4, B3.

In each of these types there are explicit heights H of the nodes such that the function that is linear on the cones and has the value given by H at
the rays is strictly convex: H = 1 for n <= 2; the ratio 7/5 of the two heights for A3; the ratio 8/5 for A4; and the heights 35, 59, 34 sqrt(2) for
B3. For n = 1 the matrix is N = (sqrt(2)). For n = 2 and for the three types of higher rank, the inequalities at all walls are proved in two other
files of this library.

As the heights are positive, this function f is positive outside 0. So {f <= 1} is a convex polytope with 0 in its interior, and its face fan is the
given fan. The convex hull of the finite set of the linear forms of f on the maximal cones is a polytope with this normal fan. So all conditions hold.

Fidelity: Main Theorem A is the equivalence of "face fan of a polytope with 0 in its interior" with the list of types; it is stated for every
irreducible W. Added: the equivalence with the normal fan, with the strictly convex function and with the spectral radius. A type is given by a
numbering of the nodes that carries the Coxeter matrix to the matrix of that type; for n <= 2 no type is named. Of Proposition 5.3 only the last
sentence, on the spectral radius, is here; the formula for the convex function is not. -/
def ANSWER : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ N : Matrix B B ℝ, SEC9X.IsN χ ω N →
      ((∃ P, IsPolytope0 P ∧ IsFaceFanOf cs χ ω k P) ↔ SmallType M) ∧
      ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔ SmallType M) ∧
      ((∃ S : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), S.Finite ∧ IsNormalFanOf cs χ ω k (convexHull ℝ S)) ↔ SmallType M) ∧
      (spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 ↔ SmallType M)

/-- For the set `X` of Lemma 11.36 there is an involution `x ↦ x'`
of `X` with `k_(x') = h - k_x` and `b_(x') = b_x`, and `θ_(x') = π - θ_x`; and the last equation holds for each two places `x`, `x'` with `k_(x') = h - k_x`, so for each such involution. -/
def ANGLE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ (t : ℤ) (i : B), FUSSPL.IsPl χ (t - 1, i) → ∀ X b, FUSSARM.Car χ t i X b →
      (∃ σ : ℤ × B → ℤ × B, ∀ x ∈ X, σ x ∈ X ∧ σ (σ x) = x ∧ t - (σ x).1 = χ.order - (t - x.1) ∧ b (σ x) = b x ∧
        ∀ m : ℕ, 2 ≤ m → FUSSARM.tx χ.order m t (σ x) = Real.pi - FUSSARM.tx χ.order m t x) ∧
      ∀ x x' : ℤ × B, t - x'.1 = χ.order - (t - x.1) → ∀ m : ℕ, 2 ≤ m → FUSSARM.tx χ.order m t x' = Real.pi - FUSSARM.tx χ.order m t x

def UNIT_FANEND : Prop := MATN ∧ PTINEQ ∧ COXMO ∧ REFLNUM ∧ ANSWER ∧ ANGLE

end Statement
end FANEND

/-! ## The proofs -/

namespace FANEND

section Main
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below)
open FANRAD (Gm Arm Full)
open FANTHM2 (Mid ConvexHeight)
open FANTHM3 (IsA3 IsA4 IsB3)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ### The matrix `N` -/

include hω hM in
theorem matn : (∀ N : Matrix B B ℝ, SEC9X.IsN χ ω N ↔ IsFanMatrix cs χ ω N) ∧ ∃! N : Matrix B B ℝ, SEC9X.IsN χ ω N := by
  have U := (SEC9X.unitProof_SEC9X.2.1 B W M cs hM χ ω hω).1
  obtain ⟨N₀, h0, -⟩ := (unitProof_FANRHO B W M cs hM χ ω hω).2.1
  exact ⟨fun N => ⟨fun h => U.unique (SEC9X.isN_of hω hM h0) h ▸ h0, SEC9X.isN_of hω hM⟩, U⟩

/-! ### Lemma pt:ineq -/

theorem zL_zero (y : B →₀ ℝ) : zL χ 0 y = (y, 0) := by rw [FANTIGHT.zL_zpw, zpw_zero]

theorem zpw_inv {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (h : ∀ z, f (zmul χ z) = f z) (n : ℤ) : ∀ z, f (zpw χ n z) = f z := by
  induction n using Int.induction_on with
  | zero => intro z; rw [zpw_zero]
  | succ n ih => intro z; rw [add_comm, zpw_add, zpw_one, h, ih]
  | pred n ih =>
    intro z
    have h1 := h (zpw χ (-(n : ℤ) - 1) z)
    rw [← zpw_one, ← zpw_add, show (1 : ℤ) + (-(n : ℤ) - 1) = -n by ring, ih] at h1
    exact h1.symm

include hω hM in
theorem ptineq {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {H : B → ℝ} {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : FANQIN.IsFun cs χ ω k H f)
    {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) (y y' : B →₀ ℝ) {δ : ℕ} (hδ : δ ≤ χ.order + 2) (t1 : L (y, 0) = f (y, 0)) (t2 : L (zL χ δ y') = f (zL χ δ y')) (p q : ℕ) :
    (p + q = δ → Vp χ p * f (y, 0) + Vp χ q * f (y', 0) ≤ f (y + y', 0)) ∧ (p + q = χ.order + 2 - δ → Vp χ p * f (y, 0) + Vp χ q * f (y', 0) ≤ f (y - y', 0)) := by
  have le := (FANQIN.below_iff hω hM hk hf L).2 hL
  have inv : ∀ (n : ℤ) (v : B →₀ ℝ), f (zL χ n v) = f (v, 0) := fun n v => by
    rw [FANTIGHT.zL_zpw]; exact zpw_inv (fun z => (FANQIN.fun_sym hω hM hk hf z).2.1) n _
  have b : ∀ (v : B →₀ ℝ) (n : ℤ), L (zL χ n v) ≤ f (v, 0) := fun v n => (le _).trans (inv n v).le
  have t1' : L (zL χ 0 y) = f (y, 0) := by rw [zL_zero]; exact t1
  have t2' : L (zL χ (0 + (δ : ℤ)) y') = f (y', 0) := by rw [zero_add, t2, inv]
  have V : ∀ p : ℕ, FANTIGHT.vs (ang χ) p = Vp χ p := fun p => by
    have h1 := ang_mul χ
    have h2 := ang_pos χ
    exact FANTHM2.vs_cos h2 (by have : (0 : ℝ) ≤ χ.order := Nat.cast_nonneg _; nlinarith) p
  constructor
  · intro h
    have r := FANTHM3.T_dir hω hM p q h hδ zero_le_one zero_le_one t1' t2' (b y) (b y') (C := f (y + y', 0)) (fun n => by rw [one_smul, one_smul]; exact b _ n)
    rwa [one_mul, one_mul, V, V] at r
  · intro h
    have r := FANTHM3.T_rev hω hM p q (by omega : δ + p + q = χ.order + 2) zero_le_one zero_le_one t1' t2' (b y) (b y') (C := f (y - y', 0)) (fun n => by rw [one_smul, one_smul]; exact b _ n)
    rwa [one_mul, one_mul, V, V] at r

/-! ### Heights on a path with three or four nodes -/

/-- `1` at the two ends of the path, `x` at the other nodes -/
noncomputable def hp (M : CoxeterMatrix B) (x : ℝ) (i : B) : ℝ := open Classical in if ∑ j, Gm M i j = 1 then 1 else x

theorem sum_arm {e : ℕ → B} {m : ℕ} (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : ∑ j, Gm M (e k) j = if 2 ≤ k then 2 else 1 := by
  rw [Finset.sum_congr rfl fun j _ => A k h1 hk j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (e (k + 1)) fun _ => (1 : ℝ), ite_eq_left (Finset.mem_univ _)]
  by_cases h : 2 ≤ k
  · simp only [h, true_and, ite_true]
    rw [Finset.sum_ite_eq' Finset.univ (e (k - 1)) fun _ => (1 : ℝ), ite_eq_left (Finset.mem_univ _)]; norm_num
  · simp [h]

theorem hp_arm {e : ℕ → B} {m : ℕ} (A : Arm M e m) (x : ℝ) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : hp M x (e k) = if 2 ≤ k then x else 1 := by
  unfold hp; rw [sum_arm A h1 hk]
  by_cases h : 2 ≤ k <;> simp [h]

theorem hp_end {e : ℕ → B} {m : ℕ} (P : Full M e m) (hm : 1 ≤ m) (x : ℝ) : hp M x (e (m + 1)) = 1 := by
  have h := hp_arm (P.rev hm).1 x le_rfl hm
  rw [ite_eq_right (by norm_num)] at h
  rwa [show m + 2 - 1 = m + 1 by omega] at h

include hω hM in
/-- **a path with `m + 1 = 3` or `4` nodes has a height**, if two inequalities between numbers hold -/
theorem path_height {e : ℕ → B} {m : ℕ} (hm : m = 2 ∨ m = 3) (P : Full M e m) (hc : 3 ≤ Fintype.card B) {x : ℝ} (hx : 0 < x) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N)
    (r1 : 0 < 4 * Real.cos (Real.pi / (m + 4)) - x - 2)
    (r2 : 0 < 2 * (4 * Real.cos (Real.pi / (m + 4)) ^ 2 - 1) * x - 2 * Real.cos (Real.pi / (m + 4)) * (if m = 2 then 1 else x) - (8 * Real.cos (Real.pi / (m + 4)) ^ 3 - 4 * Real.cos (Real.pi / (m + 4))) - 2) :
    IsHeight cs ω N (hp M x) := by
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have F := FANRAD.mkNf hω hM hN hv he hs1 hs2 ((unitProof_FANRHO B W M cs hM χ ω hω).2.2 N hN).2.1
  have h2 := ord_two cs χ hω hM
  have G := FANRAD.mkDg cs hM hc h2 hv he
  have s0 : 0 < Real.sin (ang χ) := FANTIGHT.sin_ang (χ := χ) hω hM
  have o0 : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
  have o := P.order G h2 (by field_simp) (by omega)
  have hθ : ang χ = Real.pi / (m + 4) := by
    have := ang_mul χ
    rw [← o] at this; push_cast at this
    have hm0 : (m : ℝ) + 4 ≠ 0 := by positivity
    field_simp; linarith
  rw [← hθ] at r1 r2
  have pos : ∀ i, 0 < hp M x i := fun i => by unfold hp; split_ifs; exacts [one_pos, hx]
  have sy : ∀ i, hp M x (st i) = hp M x i := fun i => by
    have h : ∑ j, Gm M (st i) j = ∑ j, Gm M i j := by
      rw [← Equiv.sum_comp (Function.Involutive.toPerm st F.stst) fun j => Gm M (st i) j]
      exact Finset.sum_congr rfl fun j _ => F.star i j
    unfold hp; rw [h]
  have hh : FANDELTA3.Heights cs ω (hp M x) := ⟨pos, fun i i' g h => FANTHM3.inv_of_star hω hs1 hs2 sy i i' g h⟩
  refine ⟨hh.1, hh.2, ?_⟩
  -- the first two nodes of a path
  have two : ∀ e : ℕ → B, Full M e m → ∀ k, 1 ≤ k → k ≤ 2 → (N *ᵥ hp M x) (e k) < 2 * hp M x (e k) := by
    intro e P k k1 k2
    have r := FANDELTA3.row_arm hs2 F hh P.1 (a := k) k1 (by omega) (by omega)
    have q3 : FANDELTA3.sn (ang χ) 3 = Real.sin (ang χ) * (4 * Real.cos (ang χ) ^ 2 - 1) := by
      rw [FANDELTA3.sn_rec, FANTHM3.sn_two, FANDELTA3.sn_one]; ring
    have q4 : FANDELTA3.sn (ang χ) 4 = Real.sin (ang χ) * (8 * Real.cos (ang χ) ^ 3 - 4 * Real.cos (ang χ)) := by
      rw [FANDELTA3.sn_rec 2, q3, FANTHM3.sn_two]; ring
    have v1 : hp M x (e 1) = 1 := by rw [hp_arm P.1 x le_rfl (by omega)]; norm_num
    have v2 : hp M x (e 2) = x := by rw [hp_arm P.1 x (by omega) (by omega)]; norm_num
    have v3 : hp M x (e 3) = if m = 2 then 1 else x := by
      rcases hm with rfl | rfl
      · rw [ite_eq_left rfl]; exact hp_end P (by norm_num) x
      · rw [hp_arm P.1 x (by omega) (by omega)]; norm_num
    have c1 : 0 < Real.cos (ang χ) := by linarith
    unfold FANDELTA3.Rn at r
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [show 1 + 1 = 2 from rfl, show 1 - 1 = 0 from rfl, FANDELTA3.hs_zero, FANDELTA3.hs_pos e _ (a := 2) (by norm_num), FANDELTA3.hs_pos e _ (a := 1) le_rfl, FANTHM3.sn_two, FANDELTA3.sn_one, v1, v2] at r
      rw [v1]
      have w := mul_pos s0 r1
      have w' : 0 < 2 * Real.sin (ang χ) * Real.cos (ang χ) * (2 * 1 - (N *ᵥ hp M x) (e 1)) := by rw [← r]; linarith
      have := (mul_pos_iff_of_pos_left (by positivity)).1 w'
      linarith
    · rw [show 2 + 1 = 3 from rfl, show 2 + 2 = 4 from rfl, show 2 - 1 = 1 from rfl, FANDELTA3.hs_pos e _ (a := 3) (by norm_num), FANDELTA3.hs_pos e _ (a := 2) (by norm_num), FANDELTA3.hs_pos e _ (a := 1) le_rfl, FANTHM3.sn_two, q3, q4, v1, v2, v3] at r
      rw [v2]
      have w := mul_pos s0 r2
      have p3 : 0 < FANDELTA3.sn (ang χ) 3 := by
        unfold FANDELTA3.sn
        refine Real.sin_pos_of_pos_of_lt_pi (by have := ang_pos χ; positivity) ?_
        have := ang_mul χ
        have h4 : (4 : ℝ) ≤ χ.order := by exact_mod_cast (by omega : 4 ≤ χ.order)
        push_cast; nlinarith [ang_pos χ]
      have w' : 0 < FANDELTA3.sn (ang χ) 3 * (2 * x - (N *ᵥ hp M x) (e 2)) := by rw [q3, ← r]; linarith
      have := (mul_pos_iff_of_pos_left p3).1 w'
      linarith
  intro i
  obtain ⟨k, k1, k2, rfl⟩ := P.all G (by omega) i
  by_cases h : k ≤ 2
  · exact two e P k k1 h
  · have := two _ (P.rev (by omega)) (m + 2 - k) (by omega) (by omega)
    rwa [show m + 2 - (m + 2 - k) = k by omega] at this

set_option linter.unusedSimpArgs false in
omit [Finite W] in
theorem full3 {a b c : B} (S : IsA3 M a b c) : ∃ e : ℕ → B, Full M e 2 := by
  obtain ⟨n1, n2⟩ := S.nn
  have T := S.symm
  have n3 := S.ne
  refine ⟨fun n => if n = 1 then a else if n = 2 then b else c, fun k h1 hk j => ?_, fun j => ?_⟩
  · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> rcases S.all j with rfl | rfl | rfl <;>
      simp [FANTHM3.Gm_ii, S.ab, S.bc, S.ac, T.ab, T.bc, T.ac, n1, n2, n3, n1.symm, n2.symm, n3.symm]
  · rcases S.all j with rfl | rfl | rfl <;> simp [FANTHM3.Gm_ii, S.ab, S.bc, S.ac, T.ab, T.bc, T.ac, n1, n2, n3, n1.symm, n2.symm, n3.symm]

set_option linter.unusedSimpArgs false in
omit [Finite W] in
theorem full4 {a b c d : B} (S : IsA4 M a b c d) : ∃ e : ℕ → B, Full M e 3 := by
  obtain ⟨n1, n2, n3⟩ := S.nn
  have T := S.symm
  have n4 := S.nac; have n5 := S.nad; have n6 := S.nbd
  refine ⟨fun n => if n = 1 then a else if n = 2 then b else if n = 3 then c else d, fun k h1 hk j => ?_, fun j => ?_⟩
  · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> rcases S.all j with rfl | rfl | rfl | rfl <;>
      simp [FANTHM3.Gm_ii, S.ab, S.bc, S.cd, S.ac, S.ad, S.bd, T.ab, T.bc, T.cd, T.ac, T.ad, T.bd, n1, n2, n3, n4, n5, n6, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm]
  · rcases S.all j with rfl | rfl | rfl | rfl <;>
      simp [FANTHM3.Gm_ii, S.ab, S.bc, S.cd, S.ac, S.ad, S.bd, T.ab, T.bc, T.cd, T.ac, T.ad, T.bd, n1, n2, n3, n4, n5, n6, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm]

/-- the numbers for the path with three nodes: `4 cos²(π/6) = 3` -/
theorem num3 : 0 < 4 * Real.cos (Real.pi / 6) - 7 / 5 - 2 ∧
    0 < 2 * (4 * Real.cos (Real.pi / 6) ^ 2 - 1) * (7 / 5) - 2 * Real.cos (Real.pi / 6) * 1 - (8 * Real.cos (Real.pi / 6) ^ 3 - 4 * Real.cos (Real.pi / 6)) - 2 := by
  rw [Real.cos_pi_div_six]
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h1 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : 1.73 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : √3 < 1.74 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h4 : √3 ^ 2 = 3 := by rw [sq, h1]
  have h5 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h4]
  constructor
  · linarith
  · rw [div_pow, div_pow, h4, h5]; linarith

/-- the numbers for the path with four nodes: `u = 2 cos(π/7)` has `u³ - u² - 2u + 1 = 0`, and `u > 1.8` -/
theorem num4 : 0 < 4 * Real.cos (Real.pi / 7) - 8 / 5 - 2 ∧
    0 < 2 * (4 * Real.cos (Real.pi / 7) ^ 2 - 1) * (8 / 5) - 2 * Real.cos (Real.pi / 7) * (8 / 5) - (8 * Real.cos (Real.pi / 7) ^ 3 - 4 * Real.cos (Real.pi / 7)) - 2 := by
  have hπ := Real.pi_pos
  obtain ⟨u, hu⟩ : ∃ u, u = 2 * Real.cos (Real.pi / 7) := ⟨_, rfl⟩
  have s0 : 0 < Real.sin (Real.pi / 7) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have s2 : FANDELTA3.sn (Real.pi / 7) 2 = Real.sin (Real.pi / 7) * u := by rw [FANTHM3.sn_two, hu]; ring
  have s3 : FANDELTA3.sn (Real.pi / 7) 3 = Real.sin (Real.pi / 7) * (u ^ 2 - 1) := by rw [FANDELTA3.sn_rec, s2, FANDELTA3.sn_one, ← hu]; ring
  have s4 : FANDELTA3.sn (Real.pi / 7) 4 = Real.sin (Real.pi / 7) * (u ^ 3 - 2 * u) := by rw [FANDELTA3.sn_rec 2, s3, s2, ← hu]; ring
  have e : FANDELTA3.sn (Real.pi / 7) 4 = FANDELTA3.sn (Real.pi / 7) 3 := by
    unfold FANDELTA3.sn; push_cast
    rw [show 4 * (Real.pi / 7) = Real.pi - 3 * (Real.pi / 7) by ring, Real.sin_pi_sub]
  rw [s3, s4] at e
  have c : u ^ 3 - 2 * u = u ^ 2 - 1 := mul_left_cancel₀ s0.ne' e
  have h1 : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 7) := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith) (by linarith)
  rw [Real.cos_pi_div_six] at h1
  have h2 : 1.7 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : 1.7 < u := by linarith
  have h4 : u ≤ 2 := by have := Real.cos_le_one (Real.pi / 7); linarith
  have h5 : 1.8 < u := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h3.le)]
  have e1 : Real.cos (Real.pi / 7) = u / 2 := by linarith
  rw [e1]
  constructor
  · linarith
  · nlinarith

/-! ### Rank one -/

include hω hM in
theorem rank_one (h1 : Fintype.card B = 1) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) : χ.order = 2 ∧ IsHeight cs ω N (fun _ => 1) := by
  have hs : Subsingleton B := Fintype.card_le_one_iff_subsingleton.1 h1.le
  have c0 : ∀ i j, F9.cosMatrix M i j = 0 := fun i j => by rw [F9.Plane.cosMatrix_apply, ite_eq_left (Subsingleton.elim i j)]
  have o : χ.order = 2 := by
    refine RowBase.order_eq cs hM χ 2 (fun _ => 1) (fun _ => one_pos) (funext fun i => ?_)
    show ∑ j, F9.cosMatrix M i j * 1 = Real.cos (Real.pi / ((2 : ℕ) : ℝ)) * 1
    rw [Finset.sum_congr rfl fun j _ => by rw [c0 i j, zero_mul], Finset.sum_const_zero]
    push_cast; rw [Real.cos_pi_div_two, zero_mul]
  refine ⟨o, fun _ => one_pos, fun _ _ _ _ => rfl, fun i => ?_⟩
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have F := FANRAD.mkNf hω hM hN hv he hs1 hs2 ((unitProof_FANRHO B W M cs hM χ ω hω).2.2 N hN).2.1
  have r := (F.dom (by rw [o]) i fun j _ => by rw [Subsingleton.elim j i]).1
  have hθ : ang χ = Real.pi / 4 := by have := ang_mul χ; rw [o] at this; push_cast at this; linarith
  rw [Fintype.sum_subsingleton _ i, o, hθ] at r
  push_cast at r
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_pi_div_four] at r
  have r' : N i i = √2 := by
    refine mul_right_cancel₀ (hv i).ne' (r.trans ?_); ring
  show ∑ j, N i j * 1 < 2 * 1
  rw [Fintype.sum_subsingleton _ i, r']
  have : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-! ### The complete answer -/

include hω hM in
/-- the groups of rank at most two and of the types `A_3`, `A_4`, `B_3` have a strictly convex height -/
theorem small_height {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) (h : SmallType M) : ∃ H, ConvexHeight cs χ ω k H := by
  have U2 := FANTHM2.unitProof_FANTHM2 B W M cs hM χ ω hω k hk N hN
  have big : 2 ≤ Fintype.card B → ∀ H, IsHeight cs ω N H → ConvexHeight cs χ ω k H := fun hc H hH =>
    ((FANTHM3.unitProof_FANTHM3 B W M cs hM hc χ ω hω k hk N hN).2.2.2.2.2.2 H hH).2.2.2
  obtain ⟨n3, n4, n5⟩ := FANB3H.unitProof_FANB3H.2.2.1 B M
  rcases h with h | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · have := hM.1
    have h0 : 0 < Fintype.card B := Fintype.card_pos
    rcases (by omega : Fintype.card B = 1 ∨ Fintype.card B = 2) with h1 | h1
    · obtain ⟨o, hH⟩ := rank_one hω hM h1 hN
      have hs : Subsingleton B := Fintype.card_le_one_iff_subsingleton.1 h1.le
      refine ⟨_, U2.2.1 _ hH (fun i => ?_) fun L _ i j g g' n d h3 h4 => by omega⟩
      have c0 := (FANRAD.ang_range (χ := χ) hω hM).2
      show ∑ j, FANPERRON.Gam M i j * 1 < 2 * Real.cos (ang χ) * 1
      rw [Fintype.sum_subsingleton _ i, FANTIGHT.Gam_app, ite_eq_left rfl]
      linarith
    · exact ⟨_, (U2.2.2.2 h1).2⟩
  · have S := (n3 (e.symm 0) (e.symm 1) (e.symm 2)).2 ⟨e, by simp, he⟩
    have hc : Fintype.card B = 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
    obtain ⟨p, P⟩ := full3 S
    obtain ⟨r1, r2⟩ := num3
    refine ⟨_, big (by omega) _ (path_height hω hM (Or.inl rfl) P hc.ge (x := 7 / 5) (by norm_num) hN ?_ ?_)⟩
    · rw [show ((2 : ℕ) : ℝ) + 4 = 6 by norm_num]; exact r1
    · rw [show ((2 : ℕ) : ℝ) + 4 = 6 by norm_num, ite_eq_left rfl]; exact r2
  · have S := (n4 (e.symm 0) (e.symm 1) (e.symm 2) (e.symm 3)).2 ⟨e, by simp, he⟩
    have hc : Fintype.card B = 4 := by rw [Fintype.card_congr e, Fintype.card_fin]
    obtain ⟨p, P⟩ := full4 S
    obtain ⟨r1, r2⟩ := num4
    refine ⟨_, big (by omega) _ (path_height hω hM (Or.inr rfl) P (by omega) (x := 8 / 5) (by norm_num) hN ?_ ?_)⟩
    · rw [show ((3 : ℕ) : ℝ) + 4 = 7 by norm_num]; exact r1
    · rw [show ((3 : ℕ) : ℝ) + 4 = 7 by norm_num, ite_eq_right (by norm_num)]; exact r2
  · have S := (n5 (e.symm 0) (e.symm 1) (e.symm 2)).2 ⟨e, by simp, he⟩
    have hc : Fintype.card B = 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
    obtain ⟨n1, n2⟩ := S.nn
    have n3 := S.ne
    exact ⟨_, big (by omega) _ (FANB3H.height hω hM S hN (H := fun i => if i = e.symm 0 then 35 else if i = e.symm 1 then 59 else 34 * √2) (by simp) (by simp) (by simp)).2⟩

include hω hM in
/-- if the spectral radius of `N` is less than `2`, then the rank is at most two or the type is `A_3`, `A_4` or `B_3` -/
theorem small_of_rho {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) (h : spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) : SmallType M := by
  by_cases hc : Fintype.card B ≤ 2
  · exact Or.inl hc
  · obtain ⟨n3, n4, n5⟩ := FANB3H.unitProof_FANB3H.2.2.1 B M
    rcases FANB3H.unitProof_FANB3H.2.2.2.1 B W M cs hM (by omega) χ ω hω N hN h with ⟨a, b, c, S⟩ | ⟨a, b, c, d, S⟩ | ⟨a, b, c, S⟩
    · obtain ⟨e, -, he⟩ := (n3 a b c).1 S; exact Or.inr (Or.inl ⟨e, he⟩)
    · obtain ⟨e, -, he⟩ := (n4 a b c d).1 S; exact Or.inr (Or.inr (Or.inl ⟨e, he⟩))
    · obtain ⟨e, -, he⟩ := (n5 a b c).1 S; exact Or.inr (Or.inr (Or.inr ⟨e, he⟩))

end Main

theorem answer : ANSWER := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk N hN'
  have hN := ((matn hω hM).1 N).1 hN'
  have T := (FANTIGHT.unitProof_FANTIGHT B W M cs hM χ ω hω k hk).2.2.1 N hN
  have D := fun h => small_of_rho hω hM hN h
  have E := fun h => small_height hω hM hk hN h
  refine ⟨⟨fun ⟨P, _, h⟩ => D (T (Or.inr (Or.inl ⟨P, h⟩))), fun h => ?_⟩, ⟨fun h => D (T (Or.inr (Or.inr h))), fun h => ?_⟩, ⟨fun ⟨S, _, h⟩ => D (T (Or.inl ⟨_, h⟩)), fun h => ?_⟩, ⟨D, fun h => ?_⟩⟩
  all_goals obtain ⟨H, f, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := E h
  · exact ⟨_, ⟨⟨_, h6, h7⟩, h8⟩, h9⟩
  · exact ⟨f, h1, h3⟩
  · obtain ⟨S, hS, e⟩ := FANB3H.q_polytope hω hM hk h4
    exact ⟨S, hS, e ▸ h4⟩
  · exact T (Or.inr (Or.inr ⟨f, h1, h3⟩))

/-! ### The numbers of the reflections -/

theorem reflnum : REFLNUM := by
  refine ⟨FANCOR.refl_of (h := 4) (FANATYPEA.irr (by norm_num)) (by simp) fun W _ _ cs χ ω hω => FANATYPEA.order cs χ (by norm_num),
    FANCOR.refl_of (h := 5) (FANATYPEA.irr (by norm_num)) (by simp) fun W _ _ cs χ ω hω => FANATYPEA.order cs χ (by norm_num),
    FANCOR.refl_of (h := 6) ?_ (by simp) fun W _ _ cs χ ω hω => (FANB3H.unitProof_FANB3H.1 W cs χ ω hω).1⟩
  exact FANB3H.irr (((FANB3H.unitProof_FANB3H.2.2.1 (Fin 3) _).2.2 0 1 2).2 ⟨Equiv.refl _, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩)

/-! ### All Coxeter elements -/

theorem coxmo : COXMO := by
  intro B W _ _ M _ _ cs hM χ ω hω l hall hnd ξ hl c γ w hc hγ hw
  obtain ⟨g, δ, hδ, hcg, hpl, -, -, ⟨h2, -, h3⟩, h4, -, -⟩ := FTCOX.unitProof_FTCOX B W M cs hM χ ω hω l hall hnd ξ hl c γ w hc hγ hw
  refine ⟨g, δ, hδ, hcg, hpl, h2, fun a b a' b' μ ν la lb ha hb => ?_⟩
  have hA := (h3 a a' μ ha).1 la
  have hB := (h3 b b' ν hb).1 lb
  obtain ⟨-, h6, h5⟩ := h4 a b a' b' μ ν ha hb hA hB
  refine ⟨h6, fun G hG => ?_⟩
  obtain ⟨⟨hW, -, -⟩, ⟨-, hU, hD, -⟩, -⟩ := h5 G hG
  obtain ⟨-, ⟨-, f2, f3⟩, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a' b' hA hB).2 G hW
  refine ⟨hA, hB, hW, hU, hD, f2, f3, FTCOX.ren μ, FTCOX.Phi cs χ hM ha hb G, fun i m => FTCOX.ren_eA μ (i, m), fun v s => ?_, fun U D U' D' u d u' d' v => ?_⟩
  · rw [FTCOX.Phi_apply, add_sub_cancel_right]
  · have e1 := f2.unique ((FTCOX.up_iff cs χ hM ha hb G U).1 u) u'
    have e2 := f3.unique ((FTCOX.dn_iff cs χ hM ha hb G D).1 d) d'
    have k1 : FTCOX.Phi cs χ hM ha hb G (U v) = U' (FTCOX.Phi cs χ hM ha hb G v) := by rw [← e1, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    have k2 : FTCOX.Phi cs χ hM ha hb G (D v) = D' (FTCOX.Phi cs χ hM ha hb G v) := by rw [← e2, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact ⟨k1, k2, by rw [LinearMap.add_apply, LinearMap.add_apply, map_add, k1, k2]⟩

/-! ### The angles -/

theorem angle : ANGLE := by
  intro B W _ _ M _ _ cs hM χ t i hP X b hX
  have key : ∀ x x' : ℤ × B, t - x'.1 = χ.order - (t - x.1) → ∀ m : ℕ, 2 ≤ m → FUSSARM.tx χ.order m t x' = Real.pi - FUSSARM.tx χ.order m t x := fun x x' h m hm => by
    have h0 : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity
    unfold FUSSARM.tx FUSSARM.th FUSSARM.ph
    rw [h]; push_cast
    field_simp
    ring
  obtain ⟨-, h⟩ := FUSSARM.unitProof_FUSSARM.2.2.1 B W M cs hM χ t i hP
  obtain ⟨-, ⟨σ, hσ⟩, -⟩ := h X b hX
  exact ⟨⟨σ, fun x hx => ⟨(hσ x hx).1, (hσ x hx).2.1, (hσ x hx).2.2.1, (hσ x hx).2.2.2, key _ _ (hσ x hx).2.2.1⟩⟩, key⟩

theorem unitProof_FANEND : UNIT_FANEND :=
  ⟨fun _ _ _ _ _ _ _ _ hM _ _ hω => matn hω hM,
    fun _ _ _ _ _ _ _ _ hM _ _ hω _ hk _ _ _ _ f1 f2 _ hL y y' _ hδ t1 t2 p q => ptineq hω hM hk ⟨f1, fun _ i ⟨n, g, e⟩ => e ▸ f2 n g i⟩ hL y y' hδ t1 t2 p q,
    coxmo, reflnum, answer, angle⟩

end FANEND
