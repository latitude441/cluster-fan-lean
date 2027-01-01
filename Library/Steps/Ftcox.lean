/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Ftacy
public import Library.Steps.Ftcut
public import Library.Steps.Ftlaur
public import Library.Steps.Fandet
public import Library.Steps.Fancount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FTCOX

open F1 F16 F74 Module FTACY
open HXT41 (levIdx)
open LaurentPolynomial
open FANCHAR (Lists lft time num IsWindow Eab HH eA shft cutSeq IsUp IsDn)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Defs0
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

/-- the shift `σ(t, i) = (t + n + 2, i*)` of the places, with the opposition involution `i*` of the nodes -/
noncomputable def sig (n : ℕ) (x : ℤ × B) : ℤ × B := (x.1 + ((n : ℤ) + 2), F16.opp cs Set.univ x.2)

/-- the power `σ^m` of the shift: `σ^m (t, i)` has the time `t + m (n + 2)`, and its node is `i` for even `m` and `i*` for odd `m` -/
noncomputable def sg (n : ℕ) (m : ℤ) (x : ℤ × B) : ℤ × B := (x.1 + m * ((n : ℤ) + 2), if Even m then x.2 else F16.opp cs Set.univ x.2)

/-- two places have compatible labels: `(d_y, l_x') = 0` for the lifts `x' = σ^m x` with `0 ≤ t_x' - t_y ≤ n + 1` -/
def Cmp (γ : W) (w : ℤ × B → V) (n : ℕ) (x y : ℤ × B) : Prop :=
  ∀ m : ℤ, 0 ≤ (sg cs n m x).1 - y.1 → (sg cs n m x).1 - y.1 ≤ n + 1 → F16.CoxeterMatrix.geometricForm M (rt cs γ w y) (w (sg cs n m x)) = 0

/-- `a` lists a cluster by one lift of each label (any lift): as many places as nodes, with pairwise compatible labels -/
def IsLst (γ : W) (w : ℤ × B → V) (P : ℤ × B → Prop) (n : ℕ) (a : B → ℤ × B) : Prop := (∀ i, P (a i)) ∧ ∀ i j, i ≠ j → Cmp cs γ w n (a i) (a j)

/-- the lift number: `σ^m (a i)` with `m = kp` is the lift of the label of `a i` in the window `[T - n, T + 1]`, `T` the time of `b j` -/
def kp (n : ℕ) (a b : B → ℤ × B) (i j : B) : ℤ := ((b j).1 + 1 - (a i).1) / ((n : ℤ) + 2)

/-- the exponent `E_ij = T + 1 - t`, with `t` the time of the lift of the label of `a i` in the window of `b j` -/
noncomputable def Ew (n : ℕ) (a b : B → ℤ × B) (i j : B) : ℤ := (b j).1 + 1 - (sg cs n (kp n a b i j) (a i)).1

/-- `G` is the window matrix of the lists `a`, `b`: the root of `b j` is the sum of `G_ij` times the root of the lift of `a i` in its window -/
def IsWin (γ : W) (w : ℤ × B → V) (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) : Prop :=
  ∀ j, rt cs γ w (b j) = ∑ i, G i j • rt cs γ w (sg cs n (kp n a b i j) (a i))

/-- the matrix `G(z) = (G_ij z^(E_ij))` over the Laurent polynomials -/
noncomputable def Gx (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) : Matrix B B ℝ[T;T⁻¹] := Matrix.of fun i j => C (G i j) * T (Ew cs n a b i j)

/-- `r` is the transition element at the cut `s`: `r l_b = ∑ G_ab l_a + ∑ G_ab γ l_a` for each lift `b` in `[s, s + n + 1]`, with the first sum over `t_a ≥ s` and the second sum over `t_a < s` -/
def IsTr (γ : W) (w : ℤ × B → V) (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) (s : ℤ) (r : W) : Prop :=
  ∀ (j : B) (m : ℤ), s ≤ (sg cs n m (b j)).1 → (sg cs n m (b j)).1 ≤ s + n + 1 →
    ϱ r (w (sg cs n m (b j))) = ∑ i, G i j • (if s ≤ (sg cs n (m + kp n a b i j) (a i)).1 then w (sg cs n (m + kp n a b i j) (a i)) else ϱ γ (w (sg cs n (m + kp n a b i j) (a i))))

/-- the vector of the lift `σ^m (b j)` in the space `H` with the basis of the lifts of `a` -/
noncomputable def eBx (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) (p : B × ℤ) : HH B := ∑ i, G i p.1 • eA (i, p.2 + kp n a b i p.1)

/-- the span of the vectors of the lifts of `a` with a time in `S` -/
noncomputable def spAx (n : ℕ) (a : B → ℤ × B) (S : Set ℤ) : Submodule ℝ (HH B) := Submodule.span ℝ (eA '' {p | (sg cs n p.2 (a p.1)).1 ∈ S})

/-- the span of the vectors of the lifts of `b` with a time in `S` -/
noncomputable def spBx (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) (S : Set ℤ) : Submodule ℝ (HH B) := Submodule.span ℝ (eBx n a b G '' {p | (sg cs n p.2 (b p.1)).1 ∈ S})

/-- the space of the cut vectors modulo the shift: the sequences `v` with `v s` in the span of the lifts of `a` before `s` and in the span of the lifts of `b` from `s` on, and
`v (s + n + 2)` the shift of `v s` -/
noncomputable def seqx (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) : Submodule ℝ (ℤ → HH B) where
  carrier := {v | (∀ s, v s ∈ spAx cs n a (Set.Iio s) ⊓ spBx cs n a b G (Set.Ici s)) ∧ ∀ s, v (s + ((n : ℤ) + 2)) = shft B (v s)}
  add_mem' := fun {v w} hv hw => ⟨fun s => add_mem (hv.1 s) (hw.1 s), fun s => by rw [Pi.add_apply, Pi.add_apply, map_add, hv.2, hw.2]⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun s => by simp⟩
  smul_mem' := fun r w hw => ⟨fun s => Submodule.smul_mem _ r (hw.1 s), fun s => by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hw.2]⟩

/-- `U` is the operator "up" of the lists `a`, `b` -/
def IsUpx (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) (U : Module.End ℝ (seqx cs n a b G)) : Prop :=
  ∀ v s, v.1 (s - 1) - (U v).1 s ∈ spBx cs n a b G (Set.Iio s) ⊔ spAx cs n a (Set.Ici s)

/-- `D` is the operator "down" of the lists `a`, `b` -/
def IsDnx (n : ℕ) (a b : B → ℤ × B) (G : Matrix B B ℝ) (D : Module.End ℝ (seqx cs n a b G)) : Prop :=
  ∀ v s, v.1 (s + 1) - (D v).1 s ∈ spBx cs n a b G (Set.Iio s) ⊔ spAx cs n a (Set.Ici s)

/-- the image of a set of `V ⊕ iV` under the element `u` of the group and the multiplication by `ζ^m`, `ζ = exp(iπ/(n+2))` -/
noncomputable def zwm (n : ℕ) (m : ℤ) (u : W) (K : Set (V × V)) : Set (V × V) :=
  (fun z : V × V => rot (m * (Real.pi / ((n : ℝ) + 2))) (ϱ u z.1, ϱ u z.2)) '' K

variable (χ : Bicolouring cs)

/-- the place `x` of `(c, w)` is the lift number `m` of the label `v` of the bipartite theory, moved by `g` in `W` and by `δ` in the time:
the time of `x` is `t - δ`, its weight is `g l`, its root is `g d`, with the time `t`, the weight `l` and the root `d` of the lift number `m` of `v` -/
def Lab (c : W) (w : ℤ × B → V) (P : ℤ × B → Prop) (g : W) (δ : ℤ) (x : ℤ × B) (v : V) (m : ℤ) : Prop :=
  P x ∧ v ∈ aPos cs ∧ x.1 + δ = time χ v m ∧ w x = ϱ g (lft χ m (xv χ v)) ∧ rt cs c w x = ϱ g (lft χ m v)

end Defs0

/-- Let `c` be the product of the simple reflections in any order `l` of the nodes (any Coxeter element), let `ξ` be a height function of `l`, and take the places `(t, i)`, `t ≡ ξ(i) mod 2`, with the
weights `l_(t,i) = ½ c^((t-ξ(i))/2) ω_i` and the roots `d = l - c l`. There are `g` in `W` and `δ` in `{0, 1}` with `c = g γ g⁻¹`, such that `(t, i) ↦ (t + δ, i)` maps the places of `ξ` onto the
bipartite places and moves the weights and the roots by `g⁻¹`, and such that: (1) `σ(t, i) = (t + h + 2, i*)` maps places to places, and `l_(σ x) = -c l_x`; (2) the map of the places
preserves compatibility in both directions; (3) each place is a lift of a label of the bipartite theory, each label has such a lift, and a list of places is a cluster if and
only if its labels are a cluster; (4) for all clusters `a`, `b` of places, with the labels `a'`, `b'`: `kp` gives the only lift in the window; there is exactly one window matrix `G`, it is the window matrix
of `a'`, `b'`, and `G(z)` is the same matrix over the Laurent polynomials; the operators "up" and "down" exist and are unique, and their sum `M` has `det(m - M)` equal to the determinant of the
bipartite operator, with `det([E_ab]_m G_ab) = det G det(m - M)`; the sign law holds: `det G ≠ 0`, and for `0 < θ < π/(h+1)` the determinant of `(sin(θ E_ab) G_ab)` is not zero and has the
sign of `det G`; for each cut `s` there is exactly one transition element `r_s(a, b)`, and it is `g r_(s+δ)(a', b') g⁻¹`; (5) for a pair of clusters of places the determinant of
`(sin(θ E_ab) G_ab)` is zero at `θ = π/(h+1)`; (6) the cone of the sets `C`, `D` of places
with the sheets `u`, `u'` is `ζ^(-δ)` times the cone of the bipartite places `(t + δ, i)` with the sheets `u g`, `u' g`; the maximal cones built from the places of `ξ` at any cut are the images under `ζ^(-δ) g` of the maximal cones built from the bipartite places,
they are the maximal cones of the doubled cluster fan, every `ζ^m u` with `u` in `W` permutes them, they cover the space, and the doubled cluster fan is a complete simplicial fan. -/
def UNIT_FTCOX : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ l : List B, (∀ i, i ∈ l) → l.Nodup → ∀ ξ : B → ℤ, HeightOf M l ξ →
      ∀ (c γ : W) (w : ℤ × B → B →₀ ℝ), c = (l.map cs.simple).prod → γ = χ.prod true * χ.prod false → w = wO cs c ξ ω →
      ∃ (g : W) (δ : ℤ), (δ = 0 ∨ δ = 1) ∧ c = g * γ * g⁻¹ ∧
        ((∀ x, PO ξ x ↔ PB cs χ (x.1 + δ, x.2)) ∧ ∀ x, PO ξ x → w x = F16.CoxeterSystem.geometricRepresentation cs g (wB cs χ ω (x.1 + δ, x.2)) ∧
          rt cs c w x = F16.CoxeterSystem.geometricRepresentation cs g (rt cs γ (wB cs χ ω) (x.1 + δ, x.2))) ∧
        (∀ x, PO ξ x → PO ξ (sig cs χ.order x) ∧ w (sig cs χ.order x) = -F16.CoxeterSystem.geometricRepresentation cs c (w x)) ∧
        (∀ x y, PO ξ x → PO ξ y → (Cmp cs c w χ.order x y ↔ Cmp cs γ (wB cs χ ω) χ.order (x.1 + δ, x.2) (y.1 + δ, y.2))) ∧
        ((∀ x, PO ξ x → ∃ v m, Lab cs χ c w (PO ξ) g δ x v m) ∧ (∀ v ∈ aPos cs, ∃ x, Lab cs χ c w (PO ξ) g δ x v 0) ∧
          ∀ (a : B → ℤ × B) (a' : B → B →₀ ℝ) (μ : B → ℤ), (∀ i, Lab cs χ c w (PO ξ) g δ (a i) (a' i) (μ i)) → (IsLst cs c w (PO ξ) χ.order a ↔ Lists χ a')) ∧
        (∀ (a b : B → ℤ × B) (a' b' : B → B →₀ ℝ) (μ ν : B → ℤ), (∀ i, Lab cs χ c w (PO ξ) g δ (a i) (a' i) (μ i)) → (∀ j, Lab cs χ c w (PO ξ) g δ (b j) (b' j) (ν j)) →
          Lists χ a' → Lists χ b' →
          (∀ i j m, ((b j).1 - χ.order ≤ (sg cs χ.order m (a i)).1 ∧ (sg cs χ.order m (a i)).1 ≤ (b j).1 + 1) ↔ m = kp χ.order a b i j) ∧
          (∃! G : Matrix B B ℝ, IsWin cs c w χ.order a b G) ∧
          ∀ G : Matrix B B ℝ, IsWin cs c w χ.order a b G →
            (IsWindow χ a' b' G ∧ (∀ i j, Ew cs χ.order a b i j = Eab χ a' b' i j) ∧ Gx cs χ.order a b G = FTLAUR.Gz χ a' b' G) ∧
            (Module.Finite ℝ (seqx cs χ.order a b G) ∧ (∃! U, IsUpx cs χ.order a b G U) ∧ (∃! D, IsDnx cs χ.order a b G D) ∧
              ∀ U D : Module.End ℝ (seqx cs χ.order a b G), IsUpx cs χ.order a b G U → IsDnx cs χ.order a b G D →
                (∀ U' D' : Module.End ℝ (cutSeq χ a' b' G), IsUp χ a' b' G U' → IsDn χ a' b' G D' → ∀ m : ℝ,
                  LinearMap.det (m • (1 : Module.End ℝ (seqx cs χ.order a b G)) - (U + D)) = LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ a' b' G)) - (U' + D'))) ∧
                ∀ m : ℝ, (Matrix.of fun i j => (Polynomial.Chebyshev.S ℝ (Ew cs χ.order a b i j - 1)).eval m * G i j).det =
                  G.det * LinearMap.det (m • (1 : Module.End ℝ (seqx cs χ.order a b G)) - (U + D))) ∧
            (G.det ≠ 0 ∧ ∀ θ : ℝ, 0 < θ → θ < Real.pi / ((χ.order : ℝ) + 1) →
              (Matrix.of fun i j => Real.sin (θ * (Ew cs χ.order a b i j : ℝ)) * G i j).det ≠ 0 ∧
              SignType.sign (Matrix.of fun i j => Real.sin (θ * (Ew cs χ.order a b i j : ℝ)) * G i j).det = SignType.sign G.det) ∧
            ∀ s : ℤ, (∃! r : W, IsTr cs c w χ.order a b G s r) ∧
              ∀ r : W, FTCUT.IsTrans χ a' b' (s + δ) r → IsTr cs c w χ.order a b G s (g * r * g⁻¹)) ∧
        (∃ (a b : B → ℤ × B) (G : Matrix B B ℝ), IsLst cs c w (PO ξ) χ.order a ∧ IsLst cs c w (PO ξ) χ.order b ∧ IsWin cs c w χ.order a b G ∧
          (Matrix.of fun i j => Real.sin (Real.pi / ((χ.order : ℝ) + 1) * (Ew cs χ.order a b i j : ℝ)) * G i j).det = 0) ∧
        (∀ (C D : Finset (ℤ × B)) (u u' : W), (∀ x ∈ C, PO ξ x) → (∀ y ∈ D, PO ξ y) →
          coneCD cs w χ.order C u D u' = zwm cs χ.order (-δ) 1 (coneCD cs (wB cs χ ω) χ.order (C.image fun x => (x.1 + δ, x.2)) (u * g) (D.image fun x => (x.1 + δ, x.2)) (u' * g))) ∧
        ∀ k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)), IsDecoration cs χ k → ∀ s : ℤ,
          (∀ s' : ℤ, FanW cs c w (PO ξ) χ.order s = zwm cs χ.order (-δ) g '' FanW cs γ (wB cs χ ω) (PB cs χ) χ.order s') ∧
          FanW cs c w (PO ξ) χ.order s = {K | ∃ f ∈ facets (Xi cs χ ω k), K = HXT28.coneOf (xiRay χ k) f} ∧
          (∀ (m : ℤ) (u : W), zwm cs χ.order m u '' FanW cs c w (PO ξ) χ.order s = FanW cs c w (PO ξ) χ.order s) ∧
          ⋃₀ FanW cs c w (PO ξ) χ.order s = Set.univ ∧
          IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) ∧ ∀ f ∈ facets (Xi cs χ ω k), f.card = 2 * Fintype.card B

end FTCOX

namespace FTCOX
open F1 F16 F74 Module FTACY
open HXT41 (levIdx)
open HXT190 (gT)
open FANCHAR (Lists lft time num IsWindow Eab HH eA shft cutSeq IsUp IsDn)
set_option linter.unusedSectionVars false

section A
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γγ" => (χ.prod true * χ.prod false)

/-- `lft` as a linear map -/
noncomputable def Lf (m : ℤ) : V →ₗ[ℝ] V := ((-1 : ℝ) ^ m) • ϱ (γγ ^ m)
theorem Lf_apply (m : ℤ) (v : V) : Lf cs χ m v = lft χ m v := rfl
theorem lft_add (m n : ℤ) (v : V) : lft χ (m + n) v = lft χ m (lft χ n v) := by
  unfold lft
  rw [zpow_add₀ (by norm_num), zpow_add, F16.Glue.geometricRepresentation_mul_apply, map_smul, smul_smul]
theorem lft_zero (v : V) : lft χ 0 v = v := by unfold lft; simp
theorem lft_one (v : V) : lft χ 1 v = -ϱ γγ v := by unfold lft; simp
theorem lft_neg (m : ℤ) (v : V) : lft χ (-m) (lft χ m v) = v := by rw [← lft_add, neg_add_cancel, lft_zero]
theorem lft_inj (m : ℤ) : Function.Injective (lft χ m) := fun a b h => by rw [← lft_neg cs χ m a, h, lft_neg]
theorem lft_cox (m : ℤ) (v : V) : ϱ γγ (lft χ m v) = lft χ m (ϱ γγ v) := by
  have h : lft χ (1 + m) v = lft χ (m + 1) v := by rw [add_comm]
  rw [lft_add, lft_add, lft_one, lft_one, ← Lf_apply cs χ m (-_), map_neg, Lf_apply] at h
  exact neg_injective h
theorem form_lft (m : ℤ) (u v : V) : F16.CoxeterMatrix.geometricForm M (lft χ m u) (lft χ m v) = F16.CoxeterMatrix.geometricForm M u v := by
  unfold lft
  rw [map_smul, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_geometricRepresentation, smul_eq_mul, smul_eq_mul, ← mul_assoc, FTACY.sgn_sq, one_mul]
theorem lft_xv (m : ℤ) (v : V) : lft χ m (xv χ v) - ϱ γγ (lft χ m (xv χ v)) = lft χ m v := by
  rw [lft_cox, ← Lf_apply, ← Lf_apply, ← map_sub, F48.XApi.xv_spec cs χ v]; rfl
theorem time_add (v : V) (m n : ℤ) : time χ v (m + n) = time χ v n + m * ((χ.order : ℤ) + 2) := by unfold time; ring
/-- the exchange law of the pairing -/
theorem euler (u v : V) : F16.CoxeterMatrix.geometricForm M u (lft χ 1 (xv χ v)) = F16.CoxeterMatrix.geometricForm M (xv χ u) v := by
  have h1 := F48.XApi.xv_spec cs χ u
  have h2 := F48.XApi.xv_spec cs χ v
  rw [lft_one]
  conv_lhs => rw [← h1]
  conv_rhs => rw [← h2]
  simp only [map_sub, map_neg, LinearMap.sub_apply, F16.Glue.geometricForm_geometricRepresentation]
  ring

theorem Lab.lev {c : W} {w : ℤ × B → V} {P : ℤ × B → Prop} {g : W} {δ : ℤ} {x : ℤ × B} {v : V} {m : ℤ} (h : Lab cs χ c w P g δ x v m) (hM : IsIrreducible M) :
    levIdx χ v ≤ χ.order + 1 ∧ v ∈ lev χ (levIdx χ v) := HXT41.levIdx_spec cs hM χ h.2.1

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hω in
theorem w0_weight (i : B) : ϱ (F16.longest cs Set.univ) (ω (F16.opp cs Set.univ i)) = -ω i := by
  have hω' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  have hs : Function.Involutive (F16.opp cs Set.univ) := (F27.Glue.opp_univ_involutive cs).1
  rw [FANREAL.expand cs hω (ϱ (F16.longest cs Set.univ) (ω (F16.opp cs Set.univ i)))]
  have e : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ϱ (F16.longest cs Set.univ) (ω (F16.opp cs Set.univ i))) = if j = i then -1 else 0 := fun j => by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs (F16.longest cs Set.univ), ← F16.Glue.geometricRepresentation_mul_apply, show F16.longest cs Set.univ * F16.longest cs Set.univ = 1 from F27.Glue.longest_univ_mul_self cs,
      F16.Glue.geometricRepresentation_one_apply, show ϱ (F16.longest cs Set.univ) (simpleRoot j) = -simpleRoot (F16.opp cs Set.univ j) from F27.Glue.longest_simpleRoot cs j, map_neg, LinearMap.neg_apply, hω']
    by_cases h : j = i
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right fun e => h (hs.injective e), neg_zero]
  simp only [e, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_smul, one_smul]

variable (hM : IsIrreducible M)

include hM hω in
theorem Z_sig (t : ℤ) (i : B) : Z cs χ ω (t + ((χ.order : ℤ) + 2)) (F16.opp cs Set.univ i) = -ϱ γγ (Z cs χ ω t i) := by
  have hST := F84.Plugs.hST cs hM χ
  unfold Z
  rw [show t + ((χ.order : ℤ) + 2) = (t + χ.order) + 2 by ring, HXT190.gT_add_two, HXT190.gallery_order cs χ hST, F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true * χ.prod false), F16.Glue.geometricRepresentation_mul_apply cs (gT χ t),
    w0_weight cs hω, map_neg, map_neg]

theorem sg_zero (n : ℕ) (x : ℤ × B) : sg cs n 0 x = x := by unfold sg; simp
theorem sg_one (n : ℕ) (x : ℤ × B) : sg cs n 1 x = sig cs n x := by unfold sg sig; simp
theorem sg_succ (n : ℕ) (m : ℤ) (x : ℤ × B) : sg cs n (m + 1) x = sig cs n (sg cs n m x) := by
  have hs := (F27.Glue.opp_univ_involutive cs).1
  unfold sg sig
  refine Prod.ext (by dsimp only; ring) ?_
  dsimp only
  by_cases h : Even m
  · rw [ite_eq_left h, ite_eq_right (by rw [Int.even_add_one]; exact not_not.2 h)]
  · rw [ite_eq_right h, ite_eq_left (by rw [Int.even_add_one]; exact h)]; exact (hs x.2).symm

end A
end FTCOX

namespace FTCOX
open F1 F16 F74 Module FTACY
open HXT41 (levIdx)
open HXT190 (gT)
open FANCHAR (Lists lft time num IsWindow Eab HH eA shft cutSeq IsUp IsDn)
set_option linter.unusedSectionVars false

section B
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γγ" => (χ.prod true * χ.prod false)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

theorem sig_inj (n : ℕ) : Function.Injective (sig cs n : ℤ × B → ℤ × B) := fun x y h => by
  have hs : Function.Involutive (F16.opp cs Set.univ) := (F27.Glue.opp_univ_involutive cs).1
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (by simpa [sig] using h1) (hs.injective h2)

include hω hM in
theorem wB_sig (x : ℤ × B) : wB cs χ ω (sig cs χ.order x) = -ϱ γγ (wB cs χ ω x) := by
  unfold wB sig; dsimp only
  rw [Z_sig cs χ hω hM, map_smul, smul_neg]

include hω in
theorem om_inj {i j : B} (h : ω i = ω j) : i = j := by
  have hω' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  by_contra hne
  have h1 := hω' i i
  rw [h, hω', ite_eq_right hne, ite_eq_left rfl] at h1
  exact zero_ne_one h1

include hω in
theorem wB_inj {x y : ℤ × B} (h : x.1 = y.1) (e : wB cs χ ω x = wB cs χ ω y) : x = y := by
  refine Prod.ext h ?_
  unfold wB Z at e
  rw [h] at e
  exact om_inj hω (F16.Glue.geometricRepresentation_apply_injective cs _ (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) e))

include hω hM in
theorem PB_sig {x : ℤ × B} : PB cs χ (sig cs χ.order x) ↔ PB cs χ x := by
  have hp := per cs χ hM hω
  have key : ∀ {x y}, Dk cs γγ (wB cs χ ω) (PB cs χ) χ.order x y → y = sig cs χ.order x := fun {x y} h =>
    wB_inj cs χ hω h.2.2.1 (by rw [h.2.2.2, wB_sig cs χ hω hM])
  constructor
  · intro h
    obtain ⟨x0, h0⟩ := hp.down _ h
    rw [sig_inj cs _ (key h0)]; exact h0.1
  · intro h
    obtain ⟨y, h0⟩ := hp.up _ h
    rw [← key h0]; exact h0.2.1

include hω hM in
theorem PB_sg (m : ℤ) (x : ℤ × B) : (PB cs χ (sg cs χ.order m x) ↔ PB cs χ x) ∧ wB cs χ ω (sg cs χ.order m x) = lft χ m (wB cs χ ω x) := by
  induction m using Int.induction_on with
  | zero => rw [sg_zero, lft_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [sg_succ, PB_sig cs χ hω hM, wB_sig cs χ hω hM, ih.2, add_comm, lft_add, lft_one]; exact ⟨ih.1, rfl⟩
  | pred n ih =>
    have e : sg cs χ.order (-(n : ℤ)) x = sig cs χ.order (sg cs χ.order (-(n : ℤ) - 1) x) := by rw [← sg_succ, sub_add_cancel]
    rw [e, PB_sig cs χ hω hM, wB_sig cs χ hω hM] at ih
    refine ⟨ih.1, lft_inj cs χ 1 ?_⟩
    rw [lft_one, ih.2, ← lft_add]; congr 1; ring

/-- the places of `(c, w)` are the bipartite places moved by `g` and `δ` -/
structure Tr (c : W) (w : ℤ × B → V) (P : ℤ × B → Prop) (g : W) (δ : ℤ) (ω : B → V) : Prop where
  hc : c = g * γγ * g⁻¹
  pl : ∀ x, P x ↔ PB cs χ (x.1 + δ, x.2)
  wt : ∀ x, P x → w x = ϱ g (wB cs χ ω (x.1 + δ, x.2))

variable {c : W} {w : ℤ × B → B →₀ ℝ} {P : ℤ × B → Prop} {g : W} {δ : ℤ}
variable (hT : Tr cs χ c w P g δ ω)

theorem sg_sh (n : ℕ) (k δ : ℤ) (x : ℤ × B) : ((sg cs n k x).1 + δ, (sg cs n k x).2) = sg cs n k (x.1 + δ, x.2) := by
  unfold sg; exact Prod.ext (by dsimp only; ring) rfl

theorem c_g (hc : c = g * γγ * g⁻¹) (v : V) : ϱ c (ϱ g v) = ϱ g (ϱ γγ v) := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, hc, inv_mul_cancel_right]

theorem lab_mk (hc : c = g * γγ * g⁻¹) {x : ℤ × B} {v : V} {m : ℤ} (h1 : P x) (h2 : v ∈ aPos cs) (h3 : x.1 + δ = time χ v m) (h4 : w x = ϱ g (lft χ m (xv χ v))) : Lab cs χ c w P g δ x v m := by
  refine ⟨h1, h2, h3, h4, ?_⟩
  unfold rt; rw [h4, c_g cs χ hc, ← map_sub, lft_xv]

include hT hω hM in
theorem lab_sg {x : ℤ × B} {v : V} {m : ℤ} (h : Lab cs χ c w P g δ x v m) (k : ℤ) : Lab cs χ c w P g δ (sg cs χ.order k x) v (k + m) := by
  have hp : P (sg cs χ.order k x) := by rw [hT.pl, sg_sh, (PB_sg cs χ hω hM k _).1]; exact (hT.pl x).1 h.1
  refine lab_mk cs χ hT.hc hp h.2.1 ?_ ?_
  · rw [time_add, ← h.2.2.1]; unfold sg; dsimp only; ring
  · rw [hT.wt _ hp, sg_sh, (PB_sg cs χ hω hM k _).2, lft_add]
    congr 2
    exact F16.Glue.geometricRepresentation_apply_injective cs g ((hT.wt x h.1).symm.trans h.2.2.2.1)

include hT hω hM in
theorem lab_exists {x : ℤ × B} (hx : P x) : ∃ v m, Lab cs χ c w P g δ x v m := by
  set y : ℤ × B := (x.1 + δ, x.2) with hy
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  set m := y.1 / ((χ.order : ℤ) + 2) with hm
  set y0 := sg cs χ.order (-m) y with hy0
  have hPy : PB cs χ y := (hT.pl x).1 hx
  have t0 : y0.1 = y.1 % ((χ.order : ℤ) + 2) := by
    have := Int.emod_add_mul_ediv y.1 ((χ.order : ℤ) + 2)
    have e : y0.1 = y.1 + -m * ((χ.order : ℤ) + 2) := rfl
    rw [e]; linarith
  have a0 : 0 ≤ y0.1 := by rw [t0]; exact Int.emod_nonneg _ hL.ne'
  have a1 : y0.1 ≤ χ.order + 1 := by have := Int.emod_lt_of_pos y.1 hL; rw [t0]; omega
  have p0 : PB cs χ y0 := (PB_sg cs χ hω hM (-m) y).1.2 hPy
  obtain ⟨b1, b2⟩ := rb_lev cs χ hM p0 a0 a1
  have w0 := (PB_sg cs χ hω hM (-m) y).2
  refine ⟨rb cs χ y0, m, lab_mk cs χ hT.hc hx b1 ?_ ?_⟩
  · unfold time; rw [b2]
    have e : y0.1 = y.1 + -m * ((χ.order : ℤ) + 2) := rfl
    rw [e]; ring
  · rw [hT.wt x hx]; congr 1
    have e := wB_xv cs χ hω p0
    change wB cs χ ω y0 = xv χ (rb cs χ y0) at e
    rw [← e, w0, ← lft_add, add_neg_cancel, lft_zero]

include hT hω hM in
theorem lab_surj {v : V} (hv : v ∈ aPos cs) : ∃ x, Lab cs χ c w P g δ x v 0 := by
  obtain ⟨y, h1, h2, h3, h4⟩ := rb_surj cs χ hM hv
  have hp : P (y.1 - δ, y.2) := by rw [hT.pl]; dsimp only; rw [sub_add_cancel]; exact h1
  refine ⟨(y.1 - δ, y.2), lab_mk cs χ hT.hc hp hv ?_ ?_⟩
  · dsimp only; rw [sub_add_cancel]; unfold time; rw [zero_mul, add_zero, ← h4]; exact (rb_lev cs χ hM h1 h2 h3).2.symm
  · rw [hT.wt _ hp]; dsimp only; rw [sub_add_cancel, lft_zero, ← h4]; exact congrArg _ (wB_xv cs χ hω h1)

/-- the pairing of two lifts in the words of the labels -/
theorem lab_form {x y : ℤ × B} {v u : V} {m k : ℤ} (hx : Lab cs χ c w P g δ x v m) (hy : Lab cs χ c w P g δ y u k) :
    F16.CoxeterMatrix.geometricForm M (rt cs c w y) (w x) = F16.CoxeterMatrix.geometricForm M u (lft χ (m - k) (xv χ v)) := by
  rw [hy.2.2.2.2, hx.2.2.2.1, F16.Glue.geometricForm_geometricRepresentation, show m = k + (m - k) by ring, lft_add, form_lft]; congr 3; ring

include hT hω hM in
/-- compatibility of two places in the words of the labels -/
theorem cmp_iff {x y : ℤ × B} {v u : V} {m k : ℤ} (hx : Lab cs χ c w P g δ x v m) (hy : Lab cs χ c w P g δ y u k) :
    Cmp cs c w χ.order x y ↔ if levIdx χ u ≤ levIdx χ v then F16.CoxeterMatrix.geometricForm M u (xv χ v) = 0 else F16.CoxeterMatrix.geometricForm M (xv χ u) v = 0 := by
  have l1 := (hx.lev cs χ hM).1
  have l2 := (hy.lev cs χ hM).1
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have key : ∀ j : ℤ, F16.CoxeterMatrix.geometricForm M (rt cs c w y) (w (sg cs χ.order j x)) = F16.CoxeterMatrix.geometricForm M u (lft χ (j + m - k) (xv χ v)) := fun j =>
    lab_form cs χ (lab_sg cs χ hω hM hT hx j) hy
  have tm : ∀ j : ℤ, (sg cs χ.order j x).1 - y.1 = levIdx χ v - levIdx χ u + (j + m - k) * ((χ.order : ℤ) + 2) := fun j => by
    have e1 := (lab_sg cs χ hω hM hT hx j).2.2.1
    have e2 := hy.2.2.1
    unfold time at e1 e2; linarith
  unfold Cmp
  split_ifs with h
  · constructor
    · intro H
      have := H (k - m) (by rw [tm]; rw [show k - m + m - k = 0 by ring]; omega) (by rw [tm]; rw [show k - m + m - k = 0 by ring]; omega)
      rwa [key, show k - m + m - k = 0 by ring, lft_zero] at this
    · intro H j h1 h2
      rw [tm] at h1 h2
      have : j + m - k = 0 := by
        have a1 : (j + m - k) * ((χ.order : ℤ) + 2) < 1 * ((χ.order : ℤ) + 2) := by omega
        have a2 : (-1) * ((χ.order : ℤ) + 2) < (j + m - k) * ((χ.order : ℤ) + 2) := by omega
        have := lt_of_mul_lt_mul_right a1 hL.le
        have := lt_of_mul_lt_mul_right a2 hL.le
        omega
      rw [key, this, lft_zero, H]
  · constructor
    · intro H
      have := H (k - m + 1) (by rw [tm]; rw [show k - m + 1 + m - k = 1 by ring]; omega) (by rw [tm]; rw [show k - m + 1 + m - k = 1 by ring]; omega)
      rwa [key, show k - m + 1 + m - k = 1 by ring, euler] at this
    · intro H j h1 h2
      rw [tm] at h1 h2
      have : j + m - k = 1 := by
        have a1 : (j + m - k) * ((χ.order : ℤ) + 2) < 2 * ((χ.order : ℤ) + 2) := by omega
        have a2 : 0 * ((χ.order : ℤ) + 2) < (j + m - k) * ((χ.order : ℤ) + 2) := by omega
        have := lt_of_mul_lt_mul_right a1 hL.le
        have := lt_of_mul_lt_mul_right a2 hL.le
        omega
      rw [key, this, euler, H]

include hT hω hM in
/-- a list of places is a list of a cluster if and only if its labels are -/
theorem lst_iff {a : B → ℤ × B} {a' : B → V} {μ : B → ℤ} (ha : ∀ i, Lab cs χ c w P g δ (a i) (a' i) (μ i)) : IsLst cs c w P χ.order a ↔ Lists χ a' := by
  classical
  have hE : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, levIdx χ b < levIdx χ a → (Compat χ a b ↔ F16.CoxeterMatrix.geometricForm M b (xv χ a) = 0) := HXT198.eulerCompat cs hM χ
  constructor
  · intro h
    have cm := fun i j hij => (cmp_iff cs χ hω hM hT (ha i) (ha j)).1 (h.2 i j hij)
    have self : ∀ v : V, v ∈ aPos cs → F16.CoxeterMatrix.geometricForm M v (xv χ v) ≠ 0 := fun v hv => by
      obtain ⟨x, hx⟩ := lab_surj cs χ hω hM hT hv
      have h1 := lab_form cs χ hx hx
      rw [sub_self, lft_zero] at h1
      rw [← h1]
      obtain ⟨y, h1, h2, h3, h4⟩ := rb_surj cs χ hM hv
      have e : F16.CoxeterMatrix.geometricForm M (rb cs χ y) (wB cs χ ω y) = 1 / 2 := by
        unfold rb wB Z
        have hω' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
        rw [map_smul, F16.Glue.geometricForm_geometricRepresentation, hω', ite_eq_left rfl, smul_eq_mul, mul_one]
      have e2 : wB cs χ ω y = xv χ (rb cs χ y) := wB_xv cs χ hω h1
      rw [e2, h4] at e
      rw [lab_form cs χ hx hx, sub_self, lft_zero, e]; norm_num
    have hinj : Function.Injective a' := fun i j e => by
      by_contra hij
      have := cm i j hij
      rw [e, ite_eq_left le_rfl] at this
      exact self _ (ha j).2.1 this
    refine ⟨hinj, ?_⟩
    have hmem : Finset.univ.image a' ∈ gammaC χ := by
      refine (gam_iff χ _).2 ⟨fun v hv => ?_, fun v hv u hu huv => ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv; exact (ha i).2.1
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        have hij : i ≠ j := fun e => huv (by rw [e])
        have li := (ha i).lev cs χ hM
        have lj := (ha j).lev cs χ hM
        rcases lt_trichotomy (levIdx χ (a' i)) (levIdx χ (a' j)) with h1 | h1 | h1
        · have := cm j i hij.symm
          rw [ite_eq_left h1.le] at this
          exact (F44.Bridge.compat_symm cs hM χ (ha j).2.1 (ha i).2.1 (Ne.symm huv)).1 ((hE _ (ha j).2.1 _ (ha i).2.1 h1).2 this)
        · exact HXT90.compat_of_lev_adj cs hM χ li.1 h1.ge (by omega) li.2 lj.2 huv
        · have := cm i j hij
          rw [ite_eq_left h1.le] at this
          exact (hE _ (ha i).2.1 _ (ha j).2.1 h1).2 this
    refine ⟨hmem, fun D hD hsub => Finset.eq_of_subset_of_card_le hsub ?_⟩
    rw [Finset.card_image_of_injective _ hinj]
    exact (F60.gamma_pure cs χ D hD).1
  · intro h
    refine ⟨fun i => (ha i).1, fun i j hij => (cmp_iff cs χ hω hM hT (ha i) (ha j)).2 ?_⟩
    have li := (ha i).lev cs χ hM
    have lj := (ha j).lev cs χ hM
    have mi := Finset.mem_image_of_mem a' (Finset.mem_univ i)
    have mj := Finset.mem_image_of_mem a' (Finset.mem_univ j)
    have hne : a' i ≠ a' j := fun e => hij (h.1 e)
    split_ifs with h1
    · rw [F16.Glue.geometricForm_comm]
      exact F79.Base.pairwise cs hM χ _ h.2 _ _ mi mj hne _ _ li.1 h1 li.2 lj.2
    · exact F79.Base.pairwise cs hM χ _ h.2 _ _ mj mi hne.symm _ _ lj.1 (by omega) lj.2 li.2

end B
end FTCOX

namespace FTCOX
open F1 F16 F74 Module FTACY
open HXT41 (levIdx)
open LaurentPolynomial
open FANCHAR (Lists lft time num IsWindow Eab HH eA shft cutSeq IsUp IsDn)
set_option linter.unusedSectionVars false

section B
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γγ" => (χ.prod true * χ.prod false)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
variable {c : W} {w : ℤ × B → B →₀ ℝ} {P : ℤ × B → Prop} {g : W} {δ : ℤ}
variable (hT : Tr cs χ c w P g δ ω)
variable {a b : B → ℤ × B} {a' b' : B → B →₀ ℝ} {μ ν : B → ℤ}
variable (ha : ∀ i, Lab cs χ c w P g δ (a i) (a' i) (μ i)) (hb : ∀ j, Lab cs χ c w P g δ (b j) (b' j) (ν j))

include hM ha hb in
theorem kp_num (i j : B) : kp χ.order a b i j + μ i = num χ (a' i) (b' j) + ν j := by
  have l1 := ((ha i).lev cs χ hM).1
  have l2 := ((hb j).lev cs χ hM).1
  have t1 := (ha i).2.2.1
  have t2 := (hb j).2.2.1
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  unfold time at t1 t2
  have e : kp χ.order a b i j = num χ (a' i) (b' j) + ν j - μ i := by
    unfold kp num
    rw [Int.ediv_eq_iff_of_pos hL]
    split_ifs with h1 h2 <;> constructor <;> linarith
  linarith

theorem sg_time (n : ℕ) (k : ℤ) (x : ℤ × B) : (sg cs n k x).1 = x.1 + k * ((n : ℤ) + 2) := rfl

include hM ha hb in
theorem Ew_eq (i j : B) : Ew cs χ.order a b i j = Eab χ a' b' i j := by
  have t1 := (ha i).2.2.1
  have t2 := (hb j).2.2.1
  have k := kp_num cs χ hM ha hb i j
  unfold Ew Eab
  rw [sg_time]
  unfold time at *
  have : kp χ.order a b i j = num χ (a' i) (b' j) + ν j - μ i := by linarith
  rw [this]
  linarith

include hω hM hT ha hb in
theorem lab_win (i j : B) (m : ℤ) : Lab cs χ c w P g δ (sg cs χ.order (m + kp χ.order a b i j) (a i)) (a' i) ((m + ν j) + num χ (a' i) (b' j)) := by
  have h := lab_sg cs χ hω hM hT (ha i) (m + kp χ.order a b i j)
  rwa [show m + kp χ.order a b i j + μ i = (m + ν j) + num χ (a' i) (b' j) by have := kp_num cs χ hM ha hb i j; linarith] at h

theorem lft_sum (m : ℤ) (f : B → ℝ) (q : B → V) : ∑ i, f i • lft χ m (q i) = lft χ m (∑ i, f i • q i) := by
  rw [← Lf_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => (map_smul (Lf cs χ m) _ _).symm

include hω hM hT ha hb in
/-- the window matrix of the places is the window matrix of the labels -/
theorem win_iff (G : Matrix B B ℝ) : IsWin cs c w χ.order a b G ↔ IsWindow χ a' b' G := by
  unfold IsWin IsWindow
  refine forall_congr' fun j => ?_
  have e : ∀ i, G i j • rt cs c w (sg cs χ.order (kp χ.order a b i j) (a i)) = ϱ g (G i j • lft χ (ν j) (lft χ (num χ (a' i) (b' j)) (a' i))) := fun i => by
    have h := (lab_win cs χ hω hM hT ha hb i j 0).2.2.2.2
    rw [zero_add, zero_add] at h
    rw [h, map_smul, lft_add]
  rw [(hb j).2.2.2.2, Finset.sum_congr rfl fun i _ => e i, ← map_sum, lft_sum]
  exact (F16.Glue.geometricRepresentation_apply_injective cs g).eq_iff.trans (lft_inj cs χ (ν j)).eq_iff

include hM ha hb in
theorem Gx_eq (G : Matrix B B ℝ) : Gx cs χ.order a b G = FTLAUR.Gz χ a' b' G := by
  unfold Gx FTLAUR.Gz; ext1 i j; rw [Matrix.of_apply, Matrix.of_apply, Ew_eq cs χ hM ha hb]

include hω hM hT ha hb in
/-- the transition elements of the places are the conjugates of the transition elements of the labels, with the cut moved by `δ` -/
theorem tr_iff (hA : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a' b' G) (s : ℤ) (r : W) :
    IsTr cs c w χ.order a b G s r ↔ FTCUT.IsTrans χ a' b' (s + δ) (g⁻¹ * r * g) := by
  have hgi : ∀ v, ϱ g (ϱ (g⁻¹ * r * g) v) = ϱ r (ϱ g v) := fun v => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]; congr 2; group
  have hginj := F16.Glue.geometricRepresentation_apply_injective cs g
  -- the equation for one lift
  have key : ∀ (j : B) (m : ℤ), (ϱ r (w (sg cs χ.order m (b j))) = ∑ i, G i j • (if s ≤ (sg cs χ.order (m + kp χ.order a b i j) (a i)).1 then w (sg cs χ.order (m + kp χ.order a b i j) (a i))
        else ϱ c (w (sg cs χ.order (m + kp χ.order a b i j) (a i))))) ↔
      ϱ (g⁻¹ * r * g) (lft χ (m + ν j) (xv χ (b' j))) = ∑ i, G i j • (if s + δ ≤ time χ (a' i) ((m + ν j) + num χ (a' i) (b' j)) then lft χ ((m + ν j) + num χ (a' i) (b' j)) (xv χ (a' i))
        else ϱ γγ (lft χ ((m + ν j) + num χ (a' i) (b' j)) (xv χ (a' i)))) := fun j m => by
    refine Iff.trans ?_ hginj.eq_iff
    rw [hgi, map_sum, (lab_sg cs χ hω hM hT (hb j) m).2.2.2.1]
    refine Eq.congr rfl (Finset.sum_congr rfl fun i _ => ?_)
    have h := lab_win cs χ hω hM hT ha hb i j m
    rw [map_smul, ← h.2.2.1, h.2.2.2.1]
    congr 1
    by_cases hs : s ≤ (sg cs χ.order (m + kp χ.order a b i j) (a i)).1
    · rw [ite_eq_left hs, ite_eq_left (by linarith)]
    · rw [ite_eq_right hs, ite_eq_right (by intro h; exact hs (by linarith)), c_g cs χ hT.hc]
  have hexp : ∀ (j : B) (m : ℤ), lft χ m (b' j) = ∑ i, G i j • lft χ (m + num χ (a' i) (b' j)) (a' i) := fun j m => by
    conv_lhs => rw [hG j]
    rw [← lft_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [lft_add]
  have hnum : ∀ (i j : B) (m : ℤ), time χ (b' j) m - χ.order ≤ time χ (a' i) (m + num χ (a' i) (b' j)) ∧ time χ (a' i) (m + num χ (a' i) (b' j)) ≤ time χ (b' j) m + 1 := fun i j m => by
    have l1 := ((ha i).lev cs χ hM).1
    have l2 := ((hb j).lev cs χ hM).1
    rw [time_add]
    unfold time num
    split_ifs <;> constructor <;> push_cast <;> linarith
  constructor
  · intro h j m' m f h1 h2 h3 h4
    have e := (key j (m' - ν j)).1 (h j (m' - ν j) ?_ ?_)
    · rw [sub_add_cancel] at e
      have hm : m = fun i => m' + num χ (a' i) (b' j) := by
        funext i
        have x1 := h3 i
        have x2 := hnum i j m'
        unfold time at x1 x2
        have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
        have y1 : (m i - (m' + num χ (a' i) (b' j))) * ((χ.order : ℤ) + 2) < 1 * ((χ.order : ℤ) + 2) := by linarith [x1.1, x1.2, x2.1, x2.2]
        have y2 : (-1) * ((χ.order : ℤ) + 2) < (m i - (m' + num χ (a' i) (b' j))) * ((χ.order : ℤ) + 2) := by linarith [x1.1, x1.2, x2.1, x2.2]
        have := lt_of_mul_lt_mul_right y1 hL.le
        have := lt_of_mul_lt_mul_right y2 hL.le
        linarith
      subst hm
      have hlin := FTCUT.win_lin cs χ hM hA (time χ (b' j) m' - χ.order) (fun i => m' + num χ (a' i) (b' j)) fun i => ⟨(h3 i).1, by have := (h3 i).2; linarith⟩
      have hf : f = fun i => G i j := by
        have h0 : ∑ i, (f i - G i j) • lft χ (m' + num χ (a' i) (b' j)) (a' i) = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib]; rw [← hexp, ← h4, sub_self]
        funext i
        exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hlin _ h0 i)
      subst hf
      exact e
    · have := (lab_sg cs χ hω hM hT (hb j) (m' - ν j)).2.2.1; rw [sub_add_cancel] at this; linarith
    · have := (lab_sg cs χ hω hM hT (hb j) (m' - ν j)).2.2.1; rw [sub_add_cancel] at this; linarith
  · intro h j m h1 h2
    have t := (lab_sg cs χ hω hM hT (hb j) m).2.2.1
    exact (key j m).2 (h j (m + ν j) (fun i => (m + ν j) + num χ (a' i) (b' j)) (fun i => G i j) (by linarith) (by linarith) (fun i => hnum i j _) (hexp j _))

end B
end FTCOX

namespace FTCOX
open F1 F16 F74 Module FTACY
open HXT41 (levIdx)
open LaurentPolynomial
open FANCHAR (Lists lft time num IsWindow Eab HH eA eB shft cutSeq cut spA spB IsUp IsDn)
set_option linter.unusedSectionVars false

section B
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γγ" => (χ.prod true * χ.prod false)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
variable {c : W} {w : ℤ × B → B →₀ ℝ} {P : ℤ × B → Prop} {g : W} {δ : ℤ}
variable (hT : Tr cs χ c w P g δ ω)
variable {a b : B → ℤ × B} {a' b' : B → B →₀ ℝ} {μ ν : B → ℤ}
variable (ha : ∀ i, Lab cs χ c w P g δ (a i) (a' i) (μ i)) (hb : ∀ j, Lab cs χ c w P g δ (b j) (b' j) (ν j))

/-- the change of the numbers of the lifts -/
def rn (μ : B → ℤ) : B × ℤ ≃ B × ℤ where
  toFun p := (p.1, p.2 + μ p.1)
  invFun p := (p.1, p.2 - μ p.1)
  left_inv p := by simp
  right_inv p := by simp

noncomputable def ren (μ : B → ℤ) : HH B ≃ₗ[ℝ] HH B := (Finsupp.domLCongr (rn μ) : ((B × ℤ) →₀ ℝ) ≃ₗ[ℝ] ((B × ℤ) →₀ ℝ))

theorem ren_eA (μ : B → ℤ) (p : B × ℤ) : ren μ (eA p) = eA (p.1, p.2 + μ p.1) := Finsupp.domLCongr_single (rn μ) p 1

theorem ren_shft (μ : B → ℤ) (x : HH B) : ren μ (shft B x) = shft B (ren μ x) := by
  have h : (ren μ).toLinearMap ∘ₗ shft B = shft B ∘ₗ (ren μ).toLinearMap := by
    refine (Finsupp.basisSingleOne : Basis (B × ℤ) ℝ ((B × ℤ) →₀ ℝ)).ext fun p => ?_
    have e : (Finsupp.basisSingleOne : Basis (B × ℤ) ℝ ((B × ℤ) →₀ ℝ)) p = eA p := congrFun (Finsupp.coe_basisSingleOne (R := ℝ) (ι := B × ℤ)) p
    rw [e]
    change ren μ (shft B (eA p)) = shft B (ren μ (eA p))
    rw [FANCHAR.shft_eA, ren_eA, ren_eA, FANCHAR.shft_eA]
    dsimp only; congr 2; ring
  exact congrArg (fun f : HH B →ₗ[ℝ] HH B => f x) h

include hM ha hb in
theorem ren_eB (G : Matrix B B ℝ) (p : B × ℤ) : ren μ (eBx χ.order a b G p) = eB χ a' b' G (p.1, p.2 + ν p.1) := by
  unfold eBx eB
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ren_eA]
  have := kp_num cs χ hM ha hb i p.1
  dsimp only
  rw [show p.2 + kp χ.order a b i p.1 + μ i = p.2 + ν p.1 + num χ (a' i) (b' p.1) by linarith]

theorem lab_time {a : B → ℤ × B} {a' : B → V} {μ : B → ℤ} (ha : ∀ i, Lab cs χ c w P g δ (a i) (a' i) (μ i)) (p : B × ℤ) :
    (sg cs χ.order p.2 (a p.1)).1 = time χ (a' p.1) (p.2 + μ p.1) - δ := by
  rw [time_add, ← (ha p.1).2.2.1, sg_time]; ring

theorem img_eq {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] (e : X ≃ₗ[ℝ] Y) (σ : B × ℤ ≃ B × ℤ) (f : B × ℤ → X) (f' : B × ℤ → Y) (h : ∀ p, e (f p) = f' (σ p))
    (S S' : Set (B × ℤ)) (hS : ∀ p, p ∈ S ↔ σ p ∈ S') (x : X) : x ∈ Submodule.span ℝ (f '' S) ↔ e x ∈ Submodule.span ℝ (f' '' S') := by
  have e1 : Submodule.map e.toLinearMap (Submodule.span ℝ (f '' S)) = Submodule.span ℝ (f' '' S') := by
    rw [Submodule.map_span]; congr 1
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨σ p, (hS p).1 hp, (h p).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨σ.symm q, (hS _).2 (by rwa [σ.apply_symm_apply]), rfl⟩, by
        change e (f (σ.symm q)) = _; rw [h, σ.apply_symm_apply]⟩
  rw [← e1]
  constructor
  · intro hx; exact Submodule.mem_map_of_mem hx
  · rintro ⟨y, hy, e2⟩; rwa [← e.injective e2]

include ha in
theorem mA (S : Set ℤ) (x : HH B) : x ∈ spAx cs χ.order a S ↔ ren μ x ∈ spA χ a' {t | t - δ ∈ S} :=
  img_eq (ren μ) (rn μ) _ _ (fun p => ren_eA μ p) _ _ (fun p => by
    change (sg cs χ.order p.2 (a p.1)).1 ∈ S ↔ time χ (a' p.1) (p.2 + μ p.1) - δ ∈ S
    rw [lab_time cs χ ha]) x

include hM ha hb in
theorem mB (G : Matrix B B ℝ) (S : Set ℤ) (x : HH B) : x ∈ spBx cs χ.order a b G S ↔ ren μ x ∈ spB χ a' b' G {t | t - δ ∈ S} :=
  img_eq (ren μ) (rn ν) _ _ (fun p => ren_eB cs χ hM ha hb G p) _ _ (fun p => by
    change (sg cs χ.order p.2 (b p.1)).1 ∈ S ↔ time χ (b' p.1) (p.2 + ν p.1) - δ ∈ S
    rw [lab_time cs χ hb]) x

theorem sI (s δ : ℤ) : {t : ℤ | t - δ ∈ Set.Iio (s - δ)} = Set.Iio s := by ext t; simp
theorem sC (s δ : ℤ) : {t : ℤ | t - δ ∈ Set.Ici (s - δ)} = Set.Ici s := by ext t; simp

include hM ha hb in
theorem mcut (G : Matrix B B ℝ) (s : ℤ) (x : HH B) : x ∈ spAx cs χ.order a (Set.Iio (s - δ)) ⊓ spBx cs χ.order a b G (Set.Ici (s - δ)) ↔ ren μ x ∈ cut χ a' b' G s := by
  unfold cut
  rw [Submodule.mem_inf, Submodule.mem_inf, mA cs χ ha, mB cs χ hM ha hb, sI, sC]

include hM ha hb in
theorem msup (G : Matrix B B ℝ) (s : ℤ) (x : HH B) : x ∈ spBx cs χ.order a b G (Set.Iio (s - δ)) ⊔ spAx cs χ.order a (Set.Ici (s - δ)) ↔ ren μ x ∈ spB χ a' b' G (Set.Iio s) ⊔ spA χ a' (Set.Ici s) := by
  rw [Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    rw [mB cs χ hM ha hb, sI] at hy; rw [mA cs χ ha, sC] at hz
    exact ⟨_, hy, _, hz, (map_add _ _ _).symm⟩
  · rintro ⟨y, hy, z, hz, e⟩
    refine ⟨(ren μ).symm y, ?_, (ren μ).symm z, ?_, ?_⟩
    · rw [mB cs χ hM ha hb, sI, LinearEquiv.apply_symm_apply]; exact hy
    · rw [mA cs χ ha, sC, LinearEquiv.apply_symm_apply]; exact hz
    · rw [← map_add, e, LinearEquiv.symm_apply_apply]

/-- the isomorphism of the spaces of the cut vectors -/
noncomputable def Phi (hM : IsIrreducible M) (ha : ∀ i, Lab cs χ c w P g δ (a i) (a' i) (μ i)) (hb : ∀ j, Lab cs χ c w P g δ (b j) (b' j) (ν j)) (G : Matrix B B ℝ) :
    seqx cs χ.order a b G ≃ₗ[ℝ] cutSeq χ a' b' G where
  toFun v := ⟨fun s => ren μ (v.1 (s - δ)), fun s => (mcut cs χ hM ha hb G s _).1 (v.2.1 (s - δ)), fun s => by
    rw [← ren_shft, ← v.2.2]; congr 2; ring⟩
  invFun v := ⟨fun s => (ren μ).symm (v.1 (s + δ)), fun s => by
    have h := (mcut cs χ hM ha hb G (s + δ) ((ren μ).symm (v.1 (s + δ)))).2 (by rw [LinearEquiv.apply_symm_apply]; exact v.2.1 _)
    rwa [add_sub_cancel_right] at h, fun s => by
    apply (ren μ).injective
    rw [ren_shft, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← v.2.2]; congr 1; ring⟩
  map_add' v v' := Subtype.ext (funext fun s => map_add (ren μ) _ _)
  map_smul' r v := Subtype.ext (funext fun s => map_smul (ren μ) _ _)
  left_inv v := Subtype.ext (funext fun s => by simp)
  right_inv v := Subtype.ext (funext fun s => by simp)

theorem Phi_apply (G : Matrix B B ℝ) (v : seqx cs χ.order a b G) (s : ℤ) : (Phi cs χ hM ha hb G v).1 s = ren μ (v.1 (s - δ)) := rfl

theorem up_iff (G : Matrix B B ℝ) (U : Module.End ℝ (seqx cs χ.order a b G)) : IsUpx cs χ.order a b G U ↔ IsUp χ a' b' G ((Phi cs χ hM ha hb G).conj U) := by
  have key : ∀ v s, (v.1 (s - δ - 1) - (U v).1 (s - δ) ∈ spBx cs χ.order a b G (Set.Iio (s - δ)) ⊔ spAx cs χ.order a (Set.Ici (s - δ))) ↔
      ((Phi cs χ hM ha hb G v).1 (s - 1) - ((Phi cs χ hM ha hb G).conj U (Phi cs χ hM ha hb G v)).1 s ∈ spB χ a' b' G (Set.Iio s) ⊔ spA χ a' (Set.Ici s)) := fun v s => by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Phi_apply, Phi_apply, ← map_sub, msup cs χ hM ha hb, show s - 1 - δ = s - δ - 1 by ring]
  constructor
  · intro h v s
    have := (key ((Phi cs χ hM ha hb G).symm v) s).1 (h _ _)
    rwa [LinearEquiv.apply_symm_apply] at this
  · intro h v s
    have := (key v (s + δ)).2 (h _ _)
    rwa [add_sub_cancel_right] at this

theorem dn_iff (G : Matrix B B ℝ) (U : Module.End ℝ (seqx cs χ.order a b G)) : IsDnx cs χ.order a b G U ↔ IsDn χ a' b' G ((Phi cs χ hM ha hb G).conj U) := by
  have key : ∀ v s, (v.1 (s - δ + 1) - (U v).1 (s - δ) ∈ spBx cs χ.order a b G (Set.Iio (s - δ)) ⊔ spAx cs χ.order a (Set.Ici (s - δ))) ↔
      ((Phi cs χ hM ha hb G v).1 (s + 1) - ((Phi cs χ hM ha hb G).conj U (Phi cs χ hM ha hb G v)).1 s ∈ spB χ a' b' G (Set.Iio s) ⊔ spA χ a' (Set.Ici s)) := fun v s => by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Phi_apply, Phi_apply, ← map_sub, msup cs χ hM ha hb, show s + 1 - δ = s - δ + 1 by ring]
  constructor
  · intro h v s
    have := (key ((Phi cs χ hM ha hb G).symm v) s).1 (h _ _)
    rwa [LinearEquiv.apply_symm_apply] at this
  · intro h v s
    have := (key v (s + δ)).2 (h _ _)
    rwa [add_sub_cancel_right] at this

theorem eu_conj {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] (e : X ≃ₗ[ℝ] Y) {p : Module.End ℝ X → Prop} {q : Module.End ℝ Y → Prop} (h : ∀ U, p U ↔ q (e.conj U))
    (hq : ∃! U, q U) : ∃! U, p U := by
  obtain ⟨U, h1, h2⟩ := hq
  refine ⟨e.conj.symm U, (h _).2 (by rw [LinearEquiv.apply_symm_apply]; exact h1), fun U' h' => ?_⟩
  rw [← h2 _ ((h U').1 h'), LinearEquiv.symm_apply_apply]

include hM ha hb in
/-- the operator of the places: it exists, it is unique, and it has the spectrum of the bipartite operator -/
theorem ops (hA : Lists χ a') (hB : Lists χ b') {G : Matrix B B ℝ} (hG : IsWindow χ a' b' G) :
    Module.Finite ℝ (seqx cs χ.order a b G) ∧ (∃! U, IsUpx cs χ.order a b G U) ∧ (∃! D, IsDnx cs χ.order a b G D) ∧
    ∀ U D : Module.End ℝ (seqx cs χ.order a b G), IsUpx cs χ.order a b G U → IsDnx cs χ.order a b G D →
      (∀ U' D' : Module.End ℝ (cutSeq χ a' b' G), IsUp χ a' b' G U' → IsDn χ a' b' G D' → ∀ m : ℝ,
        LinearMap.det (m • (1 : Module.End ℝ (seqx cs χ.order a b G)) - (U + D)) = LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ a' b' G)) - (U' + D'))) ∧
      ∀ m : ℝ, (Matrix.of fun i j => (Polynomial.Chebyshev.S ℝ (Ew cs χ.order a b i j - 1)).eval m * G i j).det =
        G.det * LinearMap.det (m • (1 : Module.End ℝ (seqx cs χ.order a b G)) - (U + D)) := by
  obtain ⟨-, ⟨f1, f2, f3⟩, f4⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a' b' hA hB).2 G hG
  have hc : ∀ (U D : Module.End ℝ (seqx cs χ.order a b G)) (m : ℝ), LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ a' b' G)) - ((Phi cs χ hM ha hb G).conj U + (Phi cs χ hM ha hb G).conj D)) =
      LinearMap.det (m • (1 : Module.End ℝ (seqx cs χ.order a b G)) - (U + D)) := fun U D m => by
    have e : m • (1 : Module.End ℝ (cutSeq χ a' b' G)) - ((Phi cs χ hM ha hb G).conj U + (Phi cs χ hM ha hb G).conj D) = (Phi cs χ hM ha hb G).conj (m • 1 - (U + D)) := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨v, rfl⟩ := (Phi cs χ hM ha hb G).surjective v
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_add, map_smul, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    rw [e, LinearEquiv.conj_apply, LinearMap.comp_assoc]; exact LinearMap.det_conj _ _
  refine ⟨Module.Finite.equiv (Phi cs χ hM ha hb G).symm, eu_conj _ (up_iff cs χ hM ha hb G) f2, eu_conj _ (dn_iff cs χ hM ha hb G) f3, fun U D hU hD => ?_⟩
  have hU' := (up_iff cs χ hM ha hb G U).1 hU
  have hD' := (dn_iff cs χ hM ha hb G D).1 hD
  refine ⟨fun U' D' h1 h2 m => ?_, fun m => ?_⟩
  · rw [← f2.unique hU' h1, ← f3.unique hD' h2, hc]
  · have h := (f4 _ _ hU' hD').1 m
    rw [hc] at h
    rw [← h]; unfold FANCHAR.brM
    congr 1; ext i j; rw [Matrix.of_apply, Matrix.of_apply, Ew_eq cs χ hM ha hb]

end B
end FTCOX

namespace FTCOX
open F1 F16 F74 Module FTACY
open HXT41 (levIdx)
open LaurentPolynomial
open FANCHAR (Lists lft time num IsWindow Eab HH eA eB shft cutSeq cut spA spB IsUp IsDn)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false

section B
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "γγ" => (χ.prod true * χ.prod false)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ### the sign law -/

include hM in

theorem sinM_eq {a' b' : B → V} (hA : Lists χ a') (hB : Lists χ b') {G : Matrix B B ℝ} (hG : FANDET.IsWindow χ a' b' G) (θ : ℝ) :
    (Matrix.of fun i j => Real.sin (θ * (Eab χ a' b' i j : ℝ)) * G i j) = FANDET.sinM χ a' b' G θ := by
  unfold FANDET.sinM
  ext i j; rw [Matrix.of_apply, Matrix.of_apply]
  by_cases h : G i j = 0
  · rw [h, mul_zero, mul_zero]
  · rw [FANDET.elapsed_eq cs χ hM hA hB hG h]; rfl

include hM in
theorem win_fandet {a' b' : B → V} (hA : Lists χ a') (hB : Lists χ b') {G : Matrix B B ℝ} (hG : FANDET.IsWindow χ a' b' G) : IsWindow χ a' b' G := by
  exact fun j => (FANDET.pair cs χ hM hA hB hG).exp' j

include hM in
theorem win_fandet' {a' b' : B → V} (hA : Lists χ a') (hB : Lists χ b') {G : Matrix B B ℝ} (hG : IsWindow χ a' b' G) : FANDET.IsWindow χ a' b' G := by
  obtain ⟨G1, hG1, -⟩ := (FANDET.unitProof_FANDET B W M cs hM χ).2.1 a' b' hA hB
  have h := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a' b' hA hB).1.unique (win_fandet cs χ hM hA hB hG1) hG
  exact h ▸ hG1

/-! ### the fan -/

/-- the diagonal action on `V ⊕ iV` -/
noncomputable def du (u : W) : V × V →ₗ[ℝ] V × V := (ϱ u).prodMap (ϱ u)

theorem zwm_eq (n : ℕ) (m : ℤ) (u : W) (K : Set (V × V)) : zwm cs n m u K = rot (m * (Real.pi / ((n : ℝ) + 2))) '' (du cs u '' K) := by
  unfold zwm; rw [Set.image_image]; rfl

theorem du_pt (u : W) (θ : ℝ) (t : ℤ) (v : V) : du cs u (pt θ t v) = pt θ t (ϱ u v) := by
  unfold pt du; exact Prod.ext (map_smul (ϱ u) _ _) (map_smul (ϱ u) _ _)

theorem du_mul (u v : W) (z : V × V) : du cs u (du cs v z) = du cs (u * v) z := by
  unfold du; exact Prod.ext (F16.Glue.geometricRepresentation_mul_apply cs u v _).symm (F16.Glue.geometricRepresentation_mul_apply cs u v _).symm

theorem du_sub (c : W) (w : ℤ × B → V) (P : ℤ × B → Prop) (n : ℕ) (s : ℤ) (u : W) {K : Set (V × V)} (hK : K ∈ FanW cs c w P n s) : du cs u '' K ∈ FanW cs c w P n s := by
  obtain ⟨C, D, p, q, hC, hD, hl, rfl⟩ := hK
  refine ⟨C, D, u * p, u * q, hC, hD, fun x hx y hy => ?_, ?_⟩
  · rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]; exact link_mul cs u (hl x hx y hy)
  · have e : ∀ a b : ℤ × B → ℝ, du cs u (∑ x ∈ C, a x • pt (Real.pi / ((n : ℝ) + 2)) x.1 (ϱ p (w x)) + ∑ y ∈ D, b y • pt (Real.pi / ((n : ℝ) + 2)) (y.1 + 1) (ϱ q (w y))) =
        ∑ x ∈ C, a x • pt (Real.pi / ((n : ℝ) + 2)) x.1 (ϱ (u * p) (w x)) + ∑ y ∈ D, b y • pt (Real.pi / ((n : ℝ) + 2)) (y.1 + 1) (ϱ (u * q) (w y)) := fun a b => by
      rw [map_add, map_sum, map_sum]
      simp only [map_smul, du_pt, F16.Glue.geometricRepresentation_mul_apply]
    unfold coneCD
    ext z; constructor
    · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩; exact ⟨a, b, ha, hb, e a b⟩
    · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨_, ⟨a, b, ha, hb, rfl⟩, e a b⟩

theorem du_fan (c : W) (w : ℤ × B → V) (P : ℤ × B → Prop) (n : ℕ) (s : ℤ) (u : W) : (fun K => du cs u '' K) '' FanW cs c w P n s = FanW cs c w P n s := by
  refine Set.Subset.antisymm ?_ fun K hK => ⟨du cs u⁻¹ '' K, du_sub cs c w P n s u⁻¹ hK, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩; exact du_sub cs c w P n s u hK
  · dsimp only
    rw [Set.image_image]
    simp only [du_mul, mul_inv_cancel]
    have : ∀ z : V × V, du cs (1 : W) z = z := fun z => Prod.ext (F16.Glue.geometricRepresentation_one_apply cs _) (F16.Glue.geometricRepresentation_one_apply cs _)
    simp only [this, Set.image_id']

theorem rot_add (a b : ℝ) (z : V × V) : rot (a + b) z = rot a (rot b z) := by
  unfold rot
  refine Prod.ext ?_ ?_
  · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.cos_add, Real.sin_add]; module
  · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.cos_add, Real.sin_add]; module

theorem rot_zero (z : V × V) : rot 0 z = z := by unfold rot; refine Prod.ext ?_ ?_ <;> simp

include hω hM in
theorem rot_max {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) (m : ℤ) :
    (fun K : Set (V × V) => rot (m * (Real.pi / ((χ.order : ℝ) + 2))) '' K) '' Max cs χ ω k = Max cs χ ω k := by
  obtain ⟨r1, r2⟩ := max_rot cs χ hM hω hk
  have step : ∀ m : ℤ, (fun K : Set (V × V) => rot (((m + 1 : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2))) '' K) '' Max cs χ ω k =
      (fun K : Set (V × V) => rot (Real.pi / ((χ.order : ℝ) + 2)) '' K) '' ((fun K : Set (V × V) => rot (m * (Real.pi / ((χ.order : ℝ) + 2))) '' K) '' Max cs χ ω k) := fun m => by
    rw [Set.image_image]
    congr 1; funext K; rw [Set.image_image]
    congr 1; funext z
    rw [← rot_add]; congr 2; push_cast; ring
  induction m using Int.induction_on with
  | zero => simp only [Int.cast_zero, zero_mul, rot_zero, Set.image_id']
  | succ n ih => rw [step, ih, r2]
  | pred n ih =>
    have h := step (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    exact (Set.image_injective.2 r1 (r2.trans h)).symm

theorem mem_xi_facet {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : ∃ f ∈ facets (Xi cs χ ω k), c ⊆ f := by
  have hfx : facets (Xi cs χ ω k) = xiFacets cs χ ω k := F76.XiBase.facets_xi cs χ ω k
  unfold Xi at hc
  obtain ⟨f, hf, h⟩ := Finset.mem_biUnion.1 hc
  exact ⟨f, by rw [hfx]; exact hf, Finset.mem_powerset.1 h⟩

theorem cone_mono {U ι : Type} [DecidableEq ι] [AddCommGroup U] [Module ℝ U] (ρ : ι → U) {c f : Finset ι} (h : c ⊆ f) : HXT28.coneOf ρ c ⊆ HXT28.coneOf ρ f := by
  rintro z ⟨a, ha, rfl⟩
  refine ⟨fun x => if x ∈ c then a x else 0, fun x _ => ?_, ?_⟩
  · dsimp only; split_ifs with hx
    · exact ha x hx
    · exact le_rfl
  · rw [← Finset.sum_subset h fun x _ hx => by dsimp only; rw [ite_eq_right hx, zero_smul]]
    exact Finset.sum_congr rfl fun x hx => by dsimp only; rw [ite_eq_left hx]

/-- the cone of two sets of places is the turned cone of the bipartite places -/
theorem cone_shift {c : W} {w : ℤ × B → V} {P : ℤ × B → Prop} {g : W} {δ : ℤ} (hT : Tr cs χ c w P g δ ω) (n : ℕ) (C D : Finset (ℤ × B)) (u u' : W) (hC : ∀ x ∈ C, P x) (hD : ∀ y ∈ D, P y) :
    coneCD cs w n C u D u' = zwm cs n (-δ) 1 (coneCD cs (wB cs χ ω) n (C.image fun x => (x.1 + δ, x.2)) (u * g) (D.image fun x => (x.1 + δ, x.2)) (u' * g)) := by
  classical
  have hone : ∀ z : V × V, (ϱ (1 : W) z.1, ϱ (1 : W) z.2) = z := fun z => Prod.ext (F16.Glue.geometricRepresentation_one_apply cs _) (F16.Glue.geometricRepresentation_one_apply cs _)
  have he : Function.Injective fun x : ℤ × B => (x.1 + δ, x.2) := fun x y h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (by simpa using h1) h2
  have hp : ∀ (e : ℤ) (x : ℤ × B) (p : W), P x → rot (((-δ : ℤ) : ℝ) * (Real.pi / ((n : ℝ) + 2))) (pt (Real.pi / ((n : ℝ) + 2)) (x.1 + δ + e) (ϱ (p * g) (wB cs χ ω (x.1 + δ, x.2)))) =
      pt (Real.pi / ((n : ℝ) + 2)) (x.1 + e) (ϱ p (w x)) := fun e x p hx => by
    rw [← pt_shift, hT.wt x hx, F16.Glue.geometricRepresentation_mul_apply]; congr 1; ring
  have key : ∀ a b : ℤ × B → ℝ, rot (((-δ : ℤ) : ℝ) * (Real.pi / ((n : ℝ) + 2)))
      (∑ x ∈ C.image (fun x => (x.1 + δ, x.2)), a x • pt (Real.pi / ((n : ℝ) + 2)) x.1 (ϱ (u * g) (wB cs χ ω x)) +
        ∑ y ∈ D.image (fun x => (x.1 + δ, x.2)), b y • pt (Real.pi / ((n : ℝ) + 2)) (y.1 + 1) (ϱ (u' * g) (wB cs χ ω y))) =
      ∑ x ∈ C, a (x.1 + δ, x.2) • pt (Real.pi / ((n : ℝ) + 2)) x.1 (ϱ u (w x)) + ∑ y ∈ D, b (y.1 + δ, y.2) • pt (Real.pi / ((n : ℝ) + 2)) (y.1 + 1) (ϱ u' (w y)) := fun a b => by
    rw [Finset.sum_image he.injOn, Finset.sum_image he.injOn, map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have := hp 0 x u (hC x hx)
      rw [add_zero, add_zero] at this
      rw [map_smul, this]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, hp 1 x u' (hD x hx)]
  unfold zwm
  simp only [hone]
  unfold coneCD
  ext z; constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨_, ⟨fun x => a (x.1 - δ, x.2), fun x => b (x.1 - δ, x.2), fun x hx => ?_, fun x hx => ?_, rfl⟩, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; simpa using ha y hy
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; simpa using hb y hy
    · refine (key _ _).trans ?_
      simp only [add_sub_cancel_right]
  · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    exact ⟨fun x => a (x.1 + δ, x.2), fun x => b (x.1 + δ, x.2), fun x hx => ha _ (Finset.mem_image_of_mem (fun x : ℤ × B => (x.1 + δ, x.2)) hx),
      fun x hx => hb _ (Finset.mem_image_of_mem (fun x : ℤ × B => (x.1 + δ, x.2)) hx), key a b⟩

end B

/-- Source: Theorem 12.2 of the paper on the doubled fan (any Coxeter element); clause (5) is also what
the statement says on Question 13.5 there.

Hand proof: The theorem on height functions gives g in W and delta in {0,1} with c = g gamma g^(-1),
such that (t,i) -> (t+delta,i) maps the places of xi to bipartite places, l^xi_x = g l_(x+delta). It
is onto because the parity of the times of a node decides which of the two kinds of places it has.
As d = l - c l, also d^xi_x = g d_(x+delta). For the bipartite places, l at sigma(t,i) = (t+h+2,i*)
is -gamma l at (t,i), and the equation is carried over by g. Compatibility is defined by inner
products and by differences of times; g is an isometry and the shift by delta keeps the differences.
So it is kept, the lifts of the labels correspond, and so do the clusters. The window equation for G
is linear in the roots, so a matrix is a window matrix for (a,b) if and only if it is one for the
labels (a',b'). Hence it exists, is unique, and has the same numbers E_ab, the same Laurent matrix
and the same operators; the sign law for 0 < theta < pi/(h+1) is the one of the bipartite case. A
transition element for the cut s is r = g r' g^(-1), with r' the one of the bipartite case for the
cut s + delta. For (5) one takes the pair of clusters for which the bipartite determinant is zero at
pi/(h+1) and lifts it. For (6) the vectors satisfy zeta^t y = zeta^(-delta) zeta^(t+delta) y, so the
cones for xi are the images of the bipartite cones under zeta^(-delta) g. The bipartite set of
maximal cones does not depend on the cut and is invariant under W and under the multiplication by
zeta, so both sets of cones are equal. Completeness is that of the doubled fan.

Fidelity: The statement contains the printed one for m = 1 and gives more: the Laurent matrix, the
operators, the transition elements and the zero at pi/(h+1). The elements g and delta come from a
separate theorem, whose proof (raising the lowest nodes) is not in this file. For Question 13.5 only
the interval for theta is treated. -/
theorem unitProof_FTCOX : UNIT_FTCOX := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω l hall hnd ξ hl c γ w hc hγ hw
  haveI := hM.1
  subst hγ
  obtain ⟨ω0, k0, hω0, hk0⟩ := (FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).1
  obtain ⟨g, δ, hδ, hcg, hpl⟩ := ((FTACY.unitProof_FTACY B W M cs hM χ ω hω k0 hk0 l hall hnd).2 ξ hl).2
  rw [← hc] at hcg
  have hT : Tr cs χ c w (PO ξ) g δ ω := by
    refine ⟨hcg, fun x => ⟨fun h => (hpl x h).1, fun h => ?_⟩, fun x h => by rw [hw, hc]; exact (hpl x h).2⟩
    by_contra hx
    have h1 : PO ξ (x.1 + 1, x.2) := by unfold PO at hx ⊢; dsimp only; omega
    have h2 := (hpl _ h1).1
    unfold PB at h h2
    dsimp only at h h2
    rw [h, decide_eq_decide] at h2
    omega
  have hrt : ∀ x, PO ξ x → rt cs c w x = F16.CoxeterSystem.geometricRepresentation cs g (rt cs (χ.prod true * χ.prod false) (wB cs χ ω) (x.1 + δ, x.2)) := fun x hx => by
    unfold rt; rw [hT.wt x hx, c_g cs χ hcg, ← map_sub]
  have hFan := FANCOUNT.unitProof_FANCOUNT B W M cs hM χ
  refine ⟨g, δ, hδ, hcg, ⟨hT.pl, fun x hx => ⟨hT.wt x hx, hrt x hx⟩⟩, fun x hx => ?_, fun x y hx hy => ?_, ⟨fun x hx => lab_exists cs χ hω hM hT hx, fun v hv => lab_surj cs χ hω hM hT hv,
    fun a a' μ ha => lst_iff cs χ hω hM hT ha⟩, fun a b a' b' μ ν ha hb hA hB => ?_, ?_, fun C D u u' hC hD => cone_shift cs χ hT χ.order C D u u' hC hD, fun k hk s => ?_⟩
  · have e : ((sig cs χ.order x).1 + δ, (sig cs χ.order x).2) = sig cs χ.order (x.1 + δ, x.2) := by rw [← sg_one, sg_sh, sg_one]
    have hp : PO ξ (sig cs χ.order x) := by rw [hT.pl, e, PB_sig cs χ hω hM]; exact (hT.pl x).1 hx
    exact ⟨hp, by rw [hT.wt _ hp, e, wB_sig cs χ hω hM, hT.wt x hx, c_g cs χ hcg, map_neg]⟩
  · unfold Cmp
    refine forall_congr' fun m => ?_
    have hp : PO ξ (sg cs χ.order m x) := by rw [hT.pl, sg_sh, (PB_sg cs χ hω hM m _).1]; exact (hT.pl x).1 hx
    rw [hrt y hy, hT.wt _ hp, sg_sh, F16.Glue.geometricForm_geometricRepresentation]
    simp only [sg_time, show x.1 + δ + m * ((χ.order : ℤ) + 2) - (y.1 + δ) = x.1 + m * ((χ.order : ℤ) + 2) - y.1 by ring]
  · have huniq := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a' b' hA hB).1
    have hwi := win_iff cs χ hω hM hT ha hb
    refine ⟨fun i j m => ?_, ?_, fun G hG => ?_⟩
    · have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
      unfold kp
      rw [eq_comm, Int.ediv_eq_iff_of_pos hL, sg_time]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · obtain ⟨G, h1, h2⟩ := huniq
      exact ⟨G, (hwi G).2 h1, fun G' h' => h2 G' ((hwi G').1 h')⟩
    · have hG' := (hwi G).1 hG
      have hD := (FANDET.unitProof_FANDET B W M cs hM χ).2.2.1 a' b' hA hB G (win_fandet' cs χ hM hA hB hG')
      have hE := Ew_eq cs χ hM ha hb
      refine ⟨⟨hG', hE, Gx_eq cs χ hM ha hb G⟩, ops cs χ hM ha hb hA hB hG', ⟨hD.1, fun θ h0 h1 => ?_⟩, fun s => ?_⟩
      · simp only [hE]
        rw [sinM_eq cs χ hM hA hB (win_fandet' cs χ hM hA hB hG')]
        exact hD.2.2.1 θ h0 h1
      · have ht := tr_iff cs χ hω hM hT ha hb hA hG' s
        have hback : ∀ r : W, FTCUT.IsTrans χ a' b' (s + δ) r → IsTr cs c w χ.order a b G s (g * r * g⁻¹) := fun r hr =>
          (ht _).2 (by rwa [show g⁻¹ * (g * r * g⁻¹) * g = r by group])
        obtain ⟨r, h1, h2⟩ := ((FTCUT.unitProof_FTCUT B W M cs hM χ a' b' hA hB G hG').1 (s + δ)).1
        refine ⟨⟨g * r * g⁻¹, hback r h1, fun r' h' => ?_⟩, hback⟩
        rw [← h2 _ ((ht r').1 h')]; group
  · obtain ⟨a', b', G, hA, hB, hG, -, h0⟩ := (FANDET.unitProof_FANDET B W M cs hM χ).2.2.2
    choose a ha using fun i => lab_surj cs χ hω hM hT (FANCHAR.mem_ap cs χ hA i)
    choose b hb using fun i => lab_surj cs χ hω hM hT (FANCHAR.mem_ap cs χ hB i)
    refine ⟨a, b, G, (lst_iff cs χ hω hM hT ha).2 hA, (lst_iff cs χ hω hM hT hb).2 hB, (win_iff cs χ hω hM hT ha hb G).2 (win_fandet cs χ hM hA hB hG), ?_⟩
    simp only [Ew_eq cs χ hM ha hb]
    rw [sinM_eq cs χ hM hA hB hG]; exact h0
  · have hF : FanW cs c w (PO ξ) χ.order s = Max cs χ ω k := by
      have := ((FTACY.unitProof_FTACY B W M cs hM χ ω hω k hk l hall hnd).2 ξ hl).1 s
      rw [hw, hc]; exact this
    have hBip : ∀ s', FanW cs (χ.prod true * χ.prod false) (wB cs χ ω) (PB cs χ) χ.order s' = Max cs χ ω k := fun s' => by
      rw [← bip_fan cs χ hM hω hk, cut_inv cs (per cs χ hM hω) 0 s']
    have hz : ∀ (m : ℤ) (u : W), zwm cs χ.order m u '' Max cs χ ω k = Max cs χ ω k := fun m u => by
      have e : zwm cs χ.order m u = fun K => rot (m * (Real.pi / ((χ.order : ℝ) + 2))) '' (du cs u '' K) := funext fun K => zwm_eq cs χ.order m u K
      have h1 := du_fan cs c w (PO ξ) χ.order s u
      rw [hF] at h1
      have h2 := rot_max cs χ hω hM hk m
      rw [e, ← Set.image_image (fun K => rot (m * (Real.pi / ((χ.order : ℝ) + 2))) '' K) (fun K => du cs u '' K), h1, h2]
    have hC := (hFan.2 ω hω k hk).1
    refine ⟨fun s' => by rw [hBip, hz, hF], hF, fun m u => by rw [hF, hz], ?_, hC, (hFan.2 ω hω k hk).2.1.1⟩
    rw [hF]
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨f, hf, hz⟩ := hC.2.2.2.2 z trivial
    obtain ⟨f', hf', hs⟩ := mem_xi_facet cs χ hf
    exact ⟨_, ⟨f', hf', rfl⟩, cone_mono _ hs hz⟩

end FTCOX
