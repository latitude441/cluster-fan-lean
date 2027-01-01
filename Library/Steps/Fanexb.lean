/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANEXB

open F1 F16 F74 FANCHAR
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The sector in the plane that is spanned by `ζ^j ω` and `ζ^(j+1) ω`. -/
def sec (χ : Bicolouring cs) (ω : B →₀ ℝ) (j : ℤ) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • FANREAL.zpw χ j (ω, 0) + t • FANREAL.zpw χ (j + 1) (ω, 0)}

end Defs

/-- The equation for the vectors of the second copy, for every finite irreducible Coxeter system: `v_b = ∑_a G_ab ζ^(E_ab) u_a`, with
`u_a = ρ₁[a; g l_a]` and `v_b = ρ₂[b; g r_0 l_b]`. -/
def VB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ k, IsDecoration cs χ k → ∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a → Lists χ a' → IsWindow χ a a' G → ∀ r : W, FANTWO.IsTrans χ a a' G 0 r →
      ∀ (g : W) (j : B), xiRay χ k ⟨true, ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (a' j))⟩⟩ =
        ∑ i, G i j • FANREAL.zpw χ (Eab χ a a' i j) (xiRay χ k ⟨false, ⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩⟩)

/-- Type `A_1`. (1) The maximal cones of the fan are the eight sectors between neighbouring vectors `ζ^j ω`. (2) For clusters `C`, `D` (one label each) the
matrix `G` is `(1)` with `E = 1` if `C = D` and `(-1)` with `E = 3` if `C ≠ D`; the maximal cone of `(C, D, g)` is spanned by `u` and `ζ u` if `C = D`,
and by `u` and `ζ⁻¹ u` if `C ≠ D`. (3) If the node is white, the labels `-α` and `α` have the times `0` and `2`, the vectors of the first copy are
`± ω'`, `± i ω'` and those of the second copy are `± ζ ω'`, `± ζ³ ω'`, where `ω' = ω/2` (the weight of the printed text).

Source. The fan paper, Example 13.1, and the geometry paper, Example 2.29.

Hand proof. Here W = {1, s}, h = 2, L = 4, gamma = s = -1, and the only labels are alpha and -alpha. With I = I_0 their times are 2 and 0, and with the other colouring 1 and 3. Each label is a cluster.
(2) Let the clusters be {a} and {a'}. If a = a', the expansion of the root of the second lift in the window is 1 times the first, at the same time, so G = (1) and E = 1. If a != a', the root is -1 times the root of the other label at a time 2 earlier, so G = (-1) and E = 3.
In general the vectors of the second copy are v_b = sum_a G_ab zeta^(E_ab) u_a. So v = zeta u for equal clusters, and v = -zeta^3 u = zeta^(-1) u for different ones, since zeta^4 = -1.
(1) The vector u is +-omega/2 turned by zeta^p, where p is the level of the label, so it is zeta^(p') omega/2 for some integer p'. By (2) each maximal cone is the sector between zeta^j omega and zeta^(j+1) omega for some j, and j matters only modulo 8. So the set of
maximal cones is contained in the set of the eight sectors. The number of maximal cones is |W| Cat(W)^2 = 2 * 2^2 = 8. So the two sets are equal.
(3) For the white node the levels are 0 and 2, and W changes the sign, so the vectors of the first copy are zeta^(2j) omega/2 and those of the second copy are zeta^(2j+1) omega/2 for j = 0, 1, 2, 3; conversely each of them occurs.

Fidelity. The printed weight is half of the formal dual vector, and rays do not depend on this factor. Clauses (1) and (2) hold for both colourings; clause (3) has the colouring of the print. The last sentence of the printed example, on the sign of
sin(3 theta), is not in the statement. -/
def TYPEA1 : Prop :=
  ∀ (M : CoxeterMatrix (Fin 1)) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : Fin 1 → Fin 1 →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      {K | ∃ f ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) f} = {K | ∃ j : ℤ, 0 ≤ j ∧ j < 8 ∧ K = sec χ (ω 0) j} ∧
      (∀ (a a' : Fin 1 → Fin 1 →₀ ℝ) (G : Matrix (Fin 1) (Fin 1) ℝ), Lists χ a → Lists χ a' → IsWindow χ a a' G →
        (a = a' → G 0 0 = 1 ∧ Eab χ a a' 0 0 = 1) ∧ (a ≠ a' → G 0 0 = -1 ∧ Eab χ a a' 0 0 = 3) ∧
        ∀ r : W, FANTWO.IsTrans χ a a' G 0 r → ∀ (g : W) (u v : (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)),
          u = xiRay χ k ⟨false, ⟨a 0, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a 0))⟩⟩ →
          v = xiRay χ k ⟨true, ⟨a' 0, F16.CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (a' 0))⟩⟩ →
          (a = a' → v = FANREAL.zpw χ 1 u) ∧ (a ≠ a' → v = FANREAL.zpw χ (-1) u)) ∧
      (χ.colour 0 = false → levIdx χ (-simpleRoot 0) = 0 ∧ levIdx χ (simpleRoot 0) = 2 ∧
        {z | ∃ v ∈ verts (cpf cs χ), z = xiRay χ k ⟨false, v⟩} = {z | ∃ j : ℤ, 0 ≤ j ∧ j < 4 ∧ z = FANREAL.zpw χ (2 * j) ((1 / 2 : ℝ) • ω 0, 0)} ∧
        {z | ∃ v ∈ verts (cpf cs χ), z = xiRay χ k ⟨true, v⟩} = {z | ∃ j : ℤ, 0 ≤ j ∧ j < 4 ∧ z = FANREAL.zpw χ (2 * j + 1) ((1 / 2 : ℝ) • ω 0, 0)})

/-- The almost positive roots of type `A_2` in the order of their times (the column `β(x)` of the table). -/
noncomputable def lab : Fin 5 → Fin 2 →₀ ℝ :=
  ![-simpleRoot 0, simpleRoot 1, simpleRoot 0 + simpleRoot 1, simpleRoot 0, -simpleRoot 1]

/-- The column `d_x` of the table. -/
noncomputable def dcol : Fin 5 → Fin 2 →₀ ℝ :=
  ![simpleRoot 0, simpleRoot 0 + simpleRoot 1, simpleRoot 1, -simpleRoot 0, -simpleRoot 0 - simpleRoot 1]

/-- The column `l_x` of the table, for the weights `w 0 = ω_1`, `w 1 = ω_2` of the printed text. -/
noncomputable def lcol (w : Fin 2 → Fin 2 →₀ ℝ) : Fin 5 → Fin 2 →₀ ℝ := ![w 0, w 1, w 1 - w 0, -w 0, -w 1]

/-- The node of the place in each row. -/
def node : Fin 5 → Fin 2 := ![0, 1, 0, 1, 0]

/-- Type `A_2` with `I_0 = {0}`, `I_1 = {1}` (the nodes `1` and `2` of the printed text). (1) The table: the rows are all labels; row `t` has the time `t`,
the root `d_x = c_0 β(x)`, the weight vector `l_x` and the orbit of the points `y`; the rays are `ζ^t y` and `ζ^(t+1) y`. (2) The example: the clusters
`C = {-α_1, α_2}`, `D = {α_1 + α_2, α_1}`, the matrix `G`, the matrix `(sin(θ E) G)`, their determinants `1` and `sin 2θ sin 4θ`, the sign of the second one
for `0 < θ < π/4` and its zero at `π/4`; and `det(m - (Up + Dn)) = m²(m² - 2)`, with the largest zero `√2 = 2 cos(π/4)`.

Source. The fan paper, Example 13.3 with its table.

Hand proof. In type A_2, h = 3 and the almost positive roots are the five labels of the list. The product of the two involutions maps -alpha_1 to alpha_1 + alpha_2, this to -alpha_2, and alpha_2 to alpha_1, alpha_1 to -alpha_1. This gives the levels 0, 1, 2, 3, 4 in the order of the list.
With s_1 alpha_1 = -alpha_1 and s_1 alpha_2 = alpha_1 + alpha_2 the columns d_x = c_0 beta(x) and l_x are computed line by line; the weights are omega_1 = (2 alpha_1 + alpha_2)/3 and omega_2 = (alpha_1 + 2 alpha_2)/3. The points over a label are the orbit of the weight of its node, and the
rays are zeta^t y and zeta^(t+1) y by the definition of the two copies.
Compatibility of -alpha_1, alpha_2 and of alpha_1 + alpha_2, alpha_1 is seen after one or two steps of the product of the involutions, where one label is a negative simple root. The expansions alpha_1 + alpha_2 = -(-alpha_1) + alpha_2 and alpha_1 = -(-alpha_1) give
G = ((-1, -1), (1, 0)), and the times give E = ((3, 4), (2, 3)). So det G = 1 and the matrix (sin(theta E_ab) G_ab) has the determinant sin(2 theta) sin(4 theta). For 0 < theta < pi/4 both factors are positive, and at pi/4 the second one is sin(pi) = 0.
The determinant formula for the operator Up + Dn gives det(m - (Up + Dn)) = det([E_ab]_m G_ab) / det G with [2]_m = m, [3]_m = m^2 - 1 and [4]_m = m^3 - 2m; this is m (m^3 - 2m) = m^2 (m^2 - 2). A real zero is 0 or has the square 2, so the largest is sqrt(2) = 2 cos(pi/4).

Fidelity. Same facts. The nodes are numbered 0 and 1. The expansions are written with the labels beta(x), and those of the print with the roots d_x = c_0 beta(x); c_0 is linear, so the coefficients are the same. -/
def TYPEA2B : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs), χ.colour 0 = false → χ.colour 1 = true →
    ∀ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω → ∀ k, IsDecoration cs χ k →
      (χ.order = 3 ∧ Function.Injective lab ∧ aPos cs = Finset.univ.image lab ∧ ∀ t : Fin 5, levIdx χ (lab t) = t ∧
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lab t) = dcol t ∧
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (lab t)) = lcol (fun i => (1 / 2 : ℝ) • ω i) t ∧
        (∀ y, (⟨lab t, y⟩ : CPFVtx (Fin 2)) ∈ verts (cpf cs χ) ↔ ∃ g : W, y = F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω (node t))) ∧
        ∀ y, (⟨lab t, y⟩ : CPFVtx (Fin 2)) ∈ verts (cpf cs χ) → xiRay χ k ⟨false, ⟨lab t, y⟩⟩ = FANREAL.zpw χ t (y, 0) ∧
          xiRay χ k ⟨true, ⟨lab t, y⟩⟩ = FANREAL.zpw χ (t + 1) (y, 0)) ∧
      ∃ a a' : Fin 2 → Fin 2 →₀ ℝ, ∃ G : Matrix (Fin 2) (Fin 2) ℝ, a = ![-simpleRoot 0, simpleRoot 1] ∧ a' = ![simpleRoot 0 + simpleRoot 1, simpleRoot 0] ∧
        G = !![-1, -1; 1, 0] ∧ Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧ G.det = 1 ∧
        (∀ θ : ℝ, (Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) * G i j) = !![-Real.sin (3 * θ), -Real.sin (4 * θ); Real.sin (2 * θ), 0] ∧
          (Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) * G i j).det = Real.sin (2 * θ) * Real.sin (4 * θ)) ∧
        (∀ θ : ℝ, 0 < θ → θ < Real.pi / 4 → 0 < Real.sin (2 * θ) * Real.sin (4 * θ)) ∧ Real.sin (2 * (Real.pi / 4)) * Real.sin (4 * (Real.pi / 4)) = 0 ∧
        (∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D →
          ∀ m : ℝ, LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ a a' G)) - (U + D)) = m ^ 2 * (m ^ 2 - 2)) ∧
        (∀ m : ℝ, m ^ 2 * (m ^ 2 - 2) = 0 → m ≤ √2) ∧ (√2) ^ 2 * ((√2) ^ 2 - 2) = 0 ∧ √2 = 2 * Real.cos (Real.pi / 4)

def UNIT_FANEXB : Prop := VB ∧ TYPEA1 ∧ TYPEA2B

end FANEXB

namespace FANEXB

open F1 F16 F74 FANCHAR
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem zpw_smul (n : ℤ) (r : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : FANREAL.zpw χ n (r • z) = r • FANREAL.zpw χ n z := by
  rw [FANREAL.zpw_eq, FANREAL.zpw_eq, map_smul]

theorem zpw_sum (n : ℤ) (f : B → (B →₀ ℝ) × (B →₀ ℝ)) : FANREAL.zpw χ n (∑ i, f i) = ∑ i, FANREAL.zpw χ n (f i) := by
  rw [FANREAL.zpw_eq, map_sum]; exact Finset.sum_congr rfl fun i _ => (FANREAL.zpw_eq cs χ n _).symm

theorem zpw_turn (n : ℤ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : FANREAL.zpw χ (n * ((χ.order : ℤ) + 2)) z = ((-1 : ℝ) ^ n) • z := by
  unfold FANREAL.zpw
  have e : ((n * ((χ.order : ℤ) + 2) : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) = n * Real.pi := by
    have : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp
  rw [e, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
  simp only [zero_smul, sub_zero, zero_add, Prod.smul_def]

theorem ray_zpw (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) (h : Bool) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    xiRay χ k ⟨h, v⟩ = FANREAL.zpw χ (levIdx χ v.root + (if h then 1 else 0)) (v.pt, 0) := by
  rw [FANRS.ray_int cs χ hM hk h hv]
  unfold FANREAL.zpw
  have e : Real.pi * ((levIdx χ v.root + (if h then 1 else 0) : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ) =
      ((levIdx χ v.root + (if h then 1 else 0) : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) := by push_cast; ring
  rw [e]; simp only [smul_zero, sub_zero, add_zero]

theorem vert_mk {b : B →₀ ℝ} (hb : b ∈ aPos cs) (g : W) : (⟨b, ρ g (xv χ b)⟩ : CPFVtx B) ∈ verts (cpf cs χ) := (F44.Vert.mem_verts_cpf cs χ _).2 ⟨hb, g, rfl⟩

end

theorem vb : VB := by
  intro B W _ _ M _ _ cs hM χ k hk a a' G ha ha' hG r hr g j
  have hl := FANPAIRS.lev_range cs χ hM ha
  have hl' := FANPAIRS.lev_range cs χ hM ha'
  have hP := FANDET.pair cs χ hM ha ha' (FANPAIRS.win_det cs χ hM ha ha' hG)
  have h1 := hr j 0 (by rw [FANPAIRS.time_zero]; exact (hl' j).1) (by rw [FANPAIRS.time_zero, zero_add]; exact (hl' j).2)
  rw [FANPAIRS.lft_zero] at h1
  have h2 : F16.CoxeterSystem.geometricRepresentation cs r (xv χ (a' j)) = ∑ i, (G i j * ((-1 : ℝ) ^ num χ (a i) (a' j))) • xv χ (a i) := by
    rw [h1]
    unfold FANTWO.yG FANCUTF.yv
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zero_add]
    rw [mul_smul]
    by_cases hz : G i j = 0
    · rw [hz, zero_smul, zero_smul]
    have hfar : ¬ (levIdx χ (a i) : ℤ) < levIdx χ (a' j) - χ.order := fun h => hz (hP.G_far h)
    congr 1
    have hi := hl i; have hj := hl' j
    by_cases hc : (levIdx χ (a i) : ℤ) ≤ levIdx χ (a' j) + 1
    · have hn : num χ (a i) (a' j) = 0 := by unfold num; rw [ite_eq_right hfar, ite_eq_left hc]
      rw [hn, FANPAIRS.time_zero, ite_eq_left hi.1, FANPAIRS.lft_zero, zpow_zero, one_smul]
    · have hn : num χ (a i) (a' j) = -1 := by unfold num; rw [ite_eq_right hfar, ite_eq_right hc]
      rw [hn, ite_eq_right (by unfold time; omega), FANTWO.lft_gam]
      simp [FANPAIRS.lft_zero]
  rw [ray_zpw cs χ hM hk true (vert_mk cs χ (FANCHAR.mem_ap cs χ ha' j) _)]
  have h3 : ∀ i, FANREAL.zpw χ (Eab χ a a' i j) (xiRay χ k ⟨false, ⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩⟩) =
      ((-1 : ℝ) ^ num χ (a i) (a' j)) • FANREAL.zpw χ (levIdx χ (a' j) + 1) (F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i)), 0) := by
    intro i
    rw [ray_zpw cs χ hM hk false (vert_mk cs χ (FANCHAR.mem_ap cs χ ha i) _), ← FANREAL.zpw_add]
    have : Eab χ a a' i j + ((levIdx χ (a i) : ℤ) + (if false = true then 1 else 0)) = (-num χ (a i) (a' j)) * ((χ.order : ℤ) + 2) + (levIdx χ (a' j) + 1) := by
      unfold Eab time; simp; ring
    simp only at this ⊢
    rw [this, FANREAL.zpw_add, zpw_turn, zpow_neg]
    congr 1
    rw [← inv_zpow]; norm_num
  simp only [h3, smul_smul]
  simp only [ite_true]
  rw [FANFLIP.mul_ap, h2, map_sum]
  have h4 : ((∑ i, F16.CoxeterSystem.geometricRepresentation cs g ((G i j * ((-1 : ℝ) ^ num χ (a i) (a' j))) • xv χ (a i)), 0) : (B →₀ ℝ) × (B →₀ ℝ)) =
      ∑ i, (G i j * ((-1 : ℝ) ^ num χ (a i) (a' j))) • ((F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i)), 0) : (B →₀ ℝ) × (B →₀ ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    · rw [Prod.snd_sum]; exact (Finset.sum_eq_zero fun i _ => by simp).symm
  rw [h4, zpw_sum]
  exact Finset.sum_congr rfl fun i _ => zpw_smul cs χ _ _ _

section One
variable {M : CoxeterMatrix (Fin 1)} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem irr1 : IsIrreducible M := by
  refine ⟨⟨0⟩, ?_⟩
  exact { preconnected := fun u v => by rw [Subsingleton.elim u v], nonempty := ⟨0⟩ }

theorem w2 (g : W) : g = 1 ∨ g = cs.simple 0 := by
  refine cs.simple_induction_left (p := fun g => g = 1 ∨ g = cs.simple 0) g (Or.inl rfl) ?_
  intro w i hw
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases hw with rfl | rfl
  · exact Or.inr (mul_one _)
  · exact Or.inl (cs.simple_mul_simple_self 0)

theorem order1 : χ.order = 2 := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue _ _ _ cs irr1 χ
  exact (FANEX.unitProof_FANEX.2.2 M W cs χ ω hω k hk).1.2.1

theorem cox1 : χ.prod true * χ.prod false = cs.simple 0 := by
  rcases w2 cs (χ.prod true * χ.prod false) with h | h
  · have := order1 cs χ
    unfold Bicolouring.order at this
    rw [h, orderOf_one] at this; omega
  · exact h

theorem sa : F16.CoxeterSystem.geometricRepresentation cs (cs.simple 0) (simpleRoot 0) = -simpleRoot 0 := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self]; module

theorem ap1 {b : Fin 1 →₀ ℝ} (hb : b ∈ aPos cs) : b = simpleRoot 0 ∨ b = -simpleRoot 0 := by
  rcases (F16.CpfApi.mem_aPos cs b).1 hb with h | ⟨i, h⟩
  · obtain ⟨⟨w, i, h2⟩, -⟩ := h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases w2 cs w with rfl | rfl
    · rw [F16.Glue.geometricRepresentation_one_apply] at h2; exact Or.inl h2.symm
    · rw [sa] at h2; exact Or.inr h2.symm
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Or.inr h

theorem ap1p : simpleRoot 0 ∈ aPos cs := (F16.CpfApi.mem_aPos cs _).2 (Or.inl (F26.Glue.simpleRoot_mem_positiveRoots cs 0))
theorem ap1n : -simpleRoot 0 ∈ aPos cs := (F16.CpfApi.mem_aPos cs _).2 (Or.inr ⟨0, rfl⟩)

theorem ne1 : (simpleRoot 0 : Fin 1 →₀ ℝ) ≠ -simpleRoot 0 := fun h => by
  have := DFunLike.congr_fun h 0
  simp only [simpleRoot, Finsupp.single_eq_same, Finsupp.neg_apply] at this
  linarith

include cs in
theorem om1 {ω : Fin 1 → Fin 1 →₀ ℝ} (hω : IsFundamentalWeights M ω) : ω 0 = simpleRoot 0 := by
  have := FANREAL.expand cs hω (simpleRoot 0)
  rw [Fin.sum_univ_one, F16.Glue.geometricForm_simpleRoot_self, one_smul] at this
  exact this.symm

theorem xv1 : xv χ (simpleRoot 0) = (1 / 2 : ℝ) • simpleRoot 0 := by
  rw [F44.Bridge.xv_eq_iff, cox1, map_smul, sa]; module

theorem xv1n : xv χ (-simpleRoot 0) = -((1 / 2 : ℝ) • simpleRoot 0) := by rw [F47.OptApi.xv_neg, xv1]

theorem lv1 : (levIdx χ (simpleRoot 0) = 2 ∧ levIdx χ (-simpleRoot 0) = 0) ∨ (levIdx χ (simpleRoot 0) = 1 ∧ levIdx χ (-simpleRoot 0) = 3) := by
  have hLEV : ∀ {a : Fin 1 →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs irr1 χ
  have hL := F44.OptApi.levelsL1_at cs irr1 χ
  have htop := F44.top_levels cs χ hL
  have ho := order1 cs χ
  rw [ho] at htop
  cases hc : χ.colour 0
  · left
    exact ⟨hLEV (by omega) (by rw [htop.1]; exact ⟨0, hc, rfl⟩), hLEV (by omega) (by simp only [lev]; exact ⟨-simpleRoot 0, ⟨0, hc, rfl⟩, rfl⟩)⟩
  · right
    exact ⟨hLEV (by omega) (by simp only [lev]; exact ⟨simpleRoot 0, ⟨0, hc, rfl⟩, rfl⟩), hLEV (by omega) (by rw [htop.2]; exact ⟨0, hc, rfl⟩)⟩

theorem lv1w (hc : χ.colour 0 = false) : levIdx χ (simpleRoot 0) = 2 ∧ levIdx χ (-simpleRoot 0) = 0 := by
  rcases lv1 cs χ with h | h
  · exact h
  · have hLEV : ∀ {a : Fin 1 →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs irr1 χ
    have := hLEV (a := -simpleRoot 0) (p := 0) (by omega) (by simp only [lev]; exact ⟨-simpleRoot 0, ⟨0, hc, rfl⟩, rfl⟩)
    omega

theorem gmat {a a' : Fin 1 → Fin 1 →₀ ℝ} {G : Matrix (Fin 1) (Fin 1) ℝ} (ha : Lists χ a) (ha' : Lists χ a') (hG : IsWindow χ a a' G) :
    (a = a' → G 0 0 = 1 ∧ Eab χ a a' 0 0 = 1) ∧ (a ≠ a' → G 0 0 = -1 ∧ Eab χ a a' 0 0 = 3) := by
  have h := hG 0
  rw [Fin.sum_univ_one] at h
  have ho := order1 cs χ
  have hinv : (cs.simple 0)⁻¹ = cs.simple 0 := cs.inv_simple 0
  have lm : ∀ v, lft χ (-1) v = -F16.CoxeterSystem.geometricRepresentation cs (cs.simple 0) v := fun v => by
    unfold lft; rw [cox1, zpow_neg_one, zpow_neg_one, hinv]; norm_num
  have hs : ∀ {r r' : ℝ}, r • (simpleRoot 0 : Fin 1 →₀ ℝ) = r' • simpleRoot 0 → r = r' := fun {r r'} h => by
    have := DFunLike.congr_fun h 0
    simpa [simpleRoot] using this
  have hne : ∀ {b b' : Fin 1 →₀ ℝ}, a 0 = b → a' 0 = b' → b ≠ b' → a ≠ a' := fun h1 h2 h3 h4 => h3 (by rw [← h1, ← h2, h4])
  have heq : ∀ {b : Fin 1 →₀ ℝ}, a 0 = b → a' 0 = b → a = a' := fun h1 h2 => funext fun i => by rw [Subsingleton.elim i 0, h1, h2]
  have hl := lv1 cs χ
  rcases ap1 cs (FANCHAR.mem_ap cs χ ha 0) with e | e <;> rcases ap1 cs (FANCHAR.mem_ap cs χ ha' 0) with e' | e'
  · have hE : num χ (simpleRoot 0) (simpleRoot 0) = 0 := by unfold num; split_ifs <;> omega
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd (heq e e') h⟩
    · rw [e, e', hE, FANPAIRS.lft_zero] at h; exact (hs (by rw [one_smul]; exact h)).symm
    · unfold Eab time; rw [e, e', hE]; ring
  · refine ⟨fun h => absurd h (hne e e' ne1), fun _ => ?_⟩
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hE : num χ (simpleRoot 0) (-simpleRoot 0) = -1 := by unfold num; split_ifs <;> omega
      constructor
      · rw [e, e', hE, lm, sa, neg_neg] at h; exact (hs (by rw [neg_one_smul]; exact h)).symm
      · unfold Eab time; rw [e, e', hE, h1, h2, ho]; norm_num
    · have hE : num χ (simpleRoot 0) (-simpleRoot 0) = 0 := by unfold num; split_ifs <;> omega
      constructor
      · rw [e, e', hE, FANPAIRS.lft_zero] at h; exact (hs (by rw [neg_one_smul]; exact h)).symm
      · unfold Eab time; rw [e, e', hE, h1, h2, ho]; norm_num
  · refine ⟨fun h => absurd h (hne e e' ne1.symm), fun _ => ?_⟩
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hE : num χ (-simpleRoot 0) (simpleRoot 0) = 0 := by unfold num; split_ifs <;> omega
      constructor
      · rw [e, e', hE, FANPAIRS.lft_zero, smul_neg, ← neg_smul] at h
        have := hs (r := 1) (r' := -G 0 0) (by rw [one_smul]; exact h); linarith
      · unfold Eab time; rw [e, e', hE, h1, h2, ho]; norm_num
    · have hE : num χ (-simpleRoot 0) (simpleRoot 0) = -1 := by unfold num; split_ifs <;> omega
      constructor
      · rw [e, e', hE, lm, map_neg, sa, neg_neg, smul_neg, ← neg_smul] at h
        have := hs (r := 1) (r' := -G 0 0) (by rw [one_smul]; exact h); linarith
      · unfold Eab time; rw [e, e', hE, h1, h2, ho]; norm_num
  · have hE : num χ (-simpleRoot 0) (-simpleRoot 0) = 0 := by unfold num; split_ifs <;> omega
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd (heq e e') h⟩
    · rw [e, e', hE, FANPAIRS.lft_zero, smul_neg, neg_inj] at h; exact (hs (by rw [one_smul]; exact h)).symm
    · unfold Eab time; rw [e, e', hE]; ring

theorem rho1 (g : W) (v : Fin 1 →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation cs g v = v ∨ F16.CoxeterSystem.geometricRepresentation cs g v = -v := by
  have hv : v = v 0 • simpleRoot 0 := Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp [simpleRoot]
  rcases w2 cs g with rfl | rfl
  · left; rw [map_one]; rfl
  · right; rw [hv, map_smul, sa, smul_neg]

theorem sec_per (ω : Fin 1 →₀ ℝ) (j n : ℤ) : sec χ ω (j + n * 8) = sec χ ω j := by
  have e : ∀ i : ℤ, FANREAL.zpw χ (i + n * 8) (ω, 0) = FANREAL.zpw χ i (ω, 0) := fun i => by
    rw [FANREAL.zpw_add, show n * 8 = (n + n) * ((χ.order : ℤ) + 2) by rw [order1 cs χ]; push_cast; ring, zpw_turn, (FANPAIRS.even_add_self n).neg_one_zpow, one_smul]
  unfold sec
  rw [show j + n * 8 + 1 = (j + 1) + n * 8 by ring]
  simp only [e]

theorem u_form {ω0 : Fin 1 →₀ ℝ} (hω0 : ω0 = simpleRoot 0) {k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {b : Fin 1 →₀ ℝ} (hb : b ∈ aPos cs) (g : W) (h : Bool) :
    ∃ n : ℤ, xiRay χ k ⟨h, ⟨b, F16.CoxeterSystem.geometricRepresentation cs g (xv χ b)⟩⟩ =
      FANREAL.zpw χ (levIdx χ b + (if h then 1 else 0) + n * 4) ((1 / 2 : ℝ) • ω0, 0) := by
  have key : ∃ n : ℤ, F16.CoxeterSystem.geometricRepresentation cs g (xv χ b) = ((-1 : ℝ) ^ n) • ((1 / 2 : ℝ) • ω0) := by
    rcases ap1 cs hb with rfl | rfl <;> rcases rho1 cs g (xv χ _) with h | h <;> rw [h]
    · exact ⟨0, by rw [xv1, hω0]; simp⟩
    · exact ⟨1, by rw [xv1, hω0]; simp⟩
    · exact ⟨1, by rw [xv1n, hω0]; simp⟩
    · exact ⟨0, by rw [xv1n, hω0]; simp⟩
  obtain ⟨n, hn⟩ := key
  refine ⟨n, ?_⟩
  rw [ray_zpw cs χ irr1 hk h (vert_mk cs χ hb g)]
  simp only
  rw [hn, FANREAL.zpw_add cs χ ((levIdx χ b : ℤ) + (if h then 1 else 0)), show n * 4 = n * ((χ.order : ℤ) + 2) by rw [order1 cs χ]; push_cast; ring, zpw_turn]
  congr 1
  refine Prod.ext rfl (by simp)

theorem cone2 {k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))} {x y : XiVtx (Fin 1)} (hxy : x ≠ y) :
    coneOf (xiRay χ k) {x, y} = {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • xiRay χ k x + t • xiRay χ k y} := by
  ext z
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l x, l y, hl x (by simp), hl y (by simp), Finset.sum_pair hxy⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨fun v => if v = x then s else t, fun v _ => by beta_reduce; split_ifs <;> assumption, ?_⟩
    rw [Finset.sum_pair hxy]
    beta_reduce
    rw [ ite_eq_left rfl, ite_eq_right hxy.symm]

theorem scale_sec {ω0 : Fin 1 →₀ ℝ} (j : ℤ) :
    {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω0, 0) + t • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω0, 0)} = sec χ ω0 j := by
  have e : (((1 / 2 : ℝ) • ω0, 0) : (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)) = (1 / 2 : ℝ) • (ω0, 0) := Prod.ext rfl (by simp)
  ext z
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    exact ⟨s * (1 / 2), t * (1 / 2), by positivity, by positivity, by rw [e, zpw_smul cs, zpw_smul cs, smul_smul, smul_smul]⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨s * 2, t * 2, by positivity, by positivity, ?_⟩
    rw [e, zpw_smul cs, zpw_smul cs, smul_smul, smul_smul]; norm_num [mul_assoc]

theorem pair_ray {k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {a a' : Fin 1 → Fin 1 →₀ ℝ} {G : Matrix (Fin 1) (Fin 1) ℝ}
    (ha : Lists χ a) (ha' : Lists χ a') (hG : IsWindow χ a a' G) {r : W} (hr : FANTWO.IsTrans χ a a' G 0 r) (g : W) :
    (a = a' → xiRay χ k ⟨true, ⟨a' 0, F16.CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (a' 0))⟩⟩ =
        FANREAL.zpw χ 1 (xiRay χ k ⟨false, ⟨a 0, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a 0))⟩⟩)) ∧
      (a ≠ a' → xiRay χ k ⟨true, ⟨a' 0, F16.CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (a' 0))⟩⟩ =
        FANREAL.zpw χ (-1) (xiRay χ k ⟨false, ⟨a 0, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a 0))⟩⟩)) := by
  have h := vb _ W M cs irr1 χ k hk a a' G ha ha' hG r hr g 0
  rw [Fin.sum_univ_one] at h
  obtain ⟨g1, g2⟩ := gmat cs χ ha ha' hG
  constructor
  · intro e
    rw [h, (g1 e).1, (g1 e).2, one_smul]
  · intro e
    rw [h, (g2 e).1, (g2 e).2, show (3 : ℤ) = -1 + 1 * ((χ.order : ℤ) + 2) by rw [order1 cs χ]; norm_num, add_comm (-1 : ℤ), FANREAL.zpw_add, zpw_turn, zpow_one, smul_smul]
    norm_num

theorem typeA1 : TYPEA1 := by
  intro M W _ _ cs χ ω hω k hk
  have hω0 := om1 cs hω
  refine ⟨?_, fun a a' G ha ha' hG => ⟨(gmat cs χ ha ha' hG).1, (gmat cs χ ha ha' hG).2, fun r hr g u v hu hv => ?_⟩, fun hc => ?_⟩
  · have hsub : {K | ∃ f ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) f} ⊆ {K | ∃ j : ℤ, 0 ≤ j ∧ j < 8 ∧ K = sec χ (ω 0) j} := by
      rintro K ⟨f, hf, rfl⟩
      obtain ⟨C, C', hC, hC', g, r, hs, rfl⟩ := (F79.mem_facets_xi_iff cs χ ω k f).1 hf
      obtain ⟨a, ha, rfl⟩ := FANDET.exists_list cs χ hC
      obtain ⟨a', ha', rfl⟩ := FANDET.exists_list cs χ hC'
      obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR _ W M cs irr1 χ).1 a a' ha ha').1
      have hr := FANPAIRS.sheet_trans cs χ irr1 ha ha' hG hω hk hs
      have huniv : ∀ x : Fin 1 → Fin 1 →₀ ℝ, Finset.univ.image x = {x 0} := fun x => by rw [Finset.univ_unique, Finset.image_singleton]; rfl
      obtain ⟨n, hn⟩ := u_form cs χ hω0 hk (FANCHAR.mem_ap cs χ ha 0) g false
      have hp := pair_ray cs χ hk ha ha' hG hr g
      rw [huniv, huniv, Finset.image_singleton, Finset.image_singleton, ← Finset.insert_eq, cone2 cs χ (fun h => absurd (congrArg XiVtx.half h) (by simp))]
      have fin : ∀ j : ℤ, ∃ j' : ℤ, 0 ≤ j' ∧ j' < 8 ∧ sec χ (ω 0) j = sec χ (ω 0) j' := fun j =>
        ⟨j % 8, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), by
          conv_lhs => rw [← Int.emod_add_mul_ediv j 8, mul_comm (8 : ℤ)]
          exact sec_per cs χ _ _ _⟩
      set p : ℤ := levIdx χ (a 0) + (if false = true then 1 else 0) + n * 4 with hpdef
      by_cases e : a = a'
      · obtain ⟨j', h1, h2, h3⟩ := fin p
        refine ⟨j', h1, h2, ?_⟩
        rw [hp.1 e, hn, ← h3, ← scale_sec cs χ p, ← FANREAL.zpw_add, add_comm 1 p]
      · obtain ⟨j', h1, h2, h3⟩ := fin (p - 1)
        refine ⟨j', h1, h2, ?_⟩
        rw [hp.2 e, hn, ← h3, ← scale_sec cs χ (p - 1), ← FANREAL.zpw_add, sub_add_cancel, show -1 + p = p - 1 by ring]
        ext z
        exact ⟨fun ⟨s, t, hs, ht, h⟩ => ⟨t, s, ht, hs, by rw [h, add_comm]⟩, fun ⟨s, t, hs, ht, h⟩ => ⟨t, s, ht, hs, by rw [h, add_comm]⟩⟩
    have hR : {K | ∃ j : ℤ, 0 ≤ j ∧ j < 8 ∧ K = sec χ (ω 0) j} = (sec χ (ω 0)) '' (Finset.Ico (0 : ℤ) 8 : Finset ℤ) := by
      ext K; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_Ico, Set.mem_Ico]
      exact ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j, ⟨h1, h2⟩, h3.symm⟩, fun ⟨j, ⟨h1, h2⟩, h3⟩ => ⟨j, h1, h2, h3.symm⟩⟩
    have hcard := ((FANCOUNT.unitProof_FANCOUNT _ W M cs irr1 χ).2 ω hω k hk).2.2.1.2
    have hex := FANEX.unitProof_FANEX.2.2 M W cs χ ω hω k hk
    have hcat : FANCOUNT.Cat χ = 2 := by
      unfold FANCOUNT.Cat
      rw [← hex.1.2.2.1, ← Nat.card_eq_finsetCard (aPos cs)]
      refine (Nat.card_congr (Equiv.ofBijective (fun a : aPos cs => (⟨{(a : Fin 1 →₀ ℝ)}, (hex.1.2.2.2 _).2 ⟨a, a.2, rfl⟩⟩ : {C : Finset (Fin 1 →₀ ℝ) // IsCluster χ C})) ⟨?_, ?_⟩)).symm
      · intro a b h
        exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
      · rintro ⟨C, hC⟩
        obtain ⟨a, ha, h⟩ := (hex.1.2.2.2 C).1 hC
        exact ⟨⟨a, ha⟩, Subtype.ext h.symm⟩
    rw [hcat, hex.1.1] at hcard
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (by rw [hR]; exact (Finset.finite_toSet _).image _)
    rw [hcard, hR]
    refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]; simp
  · subst hu; subst hv; exact pair_ray cs χ hk ha ha' hG hr g
  · obtain ⟨l1, l2⟩ := lv1w cs χ hc
    have lb : ∀ b ∈ aPos cs, ∃ i : ℤ, (levIdx χ b : ℤ) = 2 * i := fun b hb => by
      rcases ap1 cs hb with rfl | rfl
      · exact ⟨1, by rw [l1]; norm_num⟩
      · exact ⟨0, by rw [l2]; norm_num⟩
    have per : ∀ (i n : ℤ) z, FANREAL.zpw χ (i + n * 8) z = FANREAL.zpw χ i z := fun i n z => by
      rw [FANREAL.zpw_add, show n * 8 = (n + n) * ((χ.order : ℤ) + 2) by rw [order1 cs χ]; push_cast; ring, zpw_turn, (FANPAIRS.even_add_self n).neg_one_zpow, one_smul]
    have rays : ∀ h : Bool, {z | ∃ v ∈ verts (cpf cs χ), z = xiRay χ k ⟨h, v⟩} =
        {z | ∃ j : ℤ, 0 ≤ j ∧ j < 4 ∧ z = FANREAL.zpw χ (2 * j + (if h then 1 else 0)) ((1 / 2 : ℝ) • ω 0, 0)} := by
      intro h
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨hb, g, hg⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
        obtain ⟨n, hn⟩ := u_form cs χ hω0 hk hb g h
        rw [← hg] at hn
        obtain ⟨i, hi⟩ := lb _ hb
        refine ⟨(i + 2 * n) % 4, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), hn.trans ?_⟩
        rw [← per (2 * ((i + 2 * n) % 4) + (if h then 1 else 0)) ((i + 2 * n) / 4), hi]
        congr 1
        have := Int.emod_add_mul_ediv (i + 2 * n) 4
        linarith
      · rintro ⟨j, h1, h2, rfl⟩
        have hz : ∀ (b : Fin 1 →₀ ℝ) (hb : b ∈ aPos cs) (g : W) (i : ℤ), F16.CoxeterSystem.geometricRepresentation cs g (xv χ b) = ((-1 : ℝ) ^ i) • ((1 / 2 : ℝ) • ω 0) →
            2 * j = levIdx χ b + i * 4 → ∃ v ∈ verts (cpf cs χ), FANREAL.zpw χ (2 * j + (if h then 1 else 0)) ((1 / 2 : ℝ) • ω 0, 0) = xiRay χ k ⟨h, v⟩ := by
          intro b hb g i e1 e2
          refine ⟨_, vert_mk cs χ hb g, ?_⟩
          rw [ray_zpw cs χ irr1 hk h (vert_mk cs χ hb g)]
          simp only
          rw [e1, e2, show (levIdx χ b : ℤ) + i * 4 + (if h then 1 else 0) = levIdx χ b + (if h then 1 else 0) + i * ((χ.order : ℤ) + 2) by rw [order1 cs χ]; push_cast; ring,
            FANREAL.zpw_add, zpw_turn]
          congr 1
          exact Prod.ext rfl (by simp)
        have s1 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple 0) (xv χ (simpleRoot 0)) = -((1 / 2 : ℝ) • ω 0) := by rw [xv1, map_smul, sa, hω0, smul_neg]
        have s0 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple 0) (xv χ (-simpleRoot 0)) = (1 / 2 : ℝ) • ω 0 := by rw [xv1n, map_neg, map_smul, sa, hω0, smul_neg, neg_neg]
        obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        · exact hz _ (ap1n cs) (cs.simple 0) 0 (by rw [s0]; simp) (by rw [l2]; norm_num)
        · exact hz _ (ap1p cs) 1 0 (by rw [map_one, Module.End.one_apply, xv1, hω0]; simp) (by rw [l1]; norm_num)
        · exact hz _ (ap1n cs) 1 1 (by rw [map_one, Module.End.one_apply, xv1n, hω0]; simp) (by rw [l2]; norm_num)
        · exact hz _ (ap1p cs) (cs.simple 0) 1 (by rw [s1]; simp) (by rw [l1]; norm_num)
    have h1 := rays false
    have h2 := rays true
    simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at h1 h2
    exact ⟨l2, l1, h1, h2⟩

end One

section Two
variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem irrm {m : ℕ} (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) : IsIrreducible (CoxeterMatrix.I (m - 2)) ∧ χ.order = m := by
  obtain ⟨F⟩ := P6DIHBR.exists_frame hm cs χ
  exact ⟨P6DIHBR.irr F, P6DIHBR.order_eq' F⟩

include cs χ in
theorem irr2 : IsIrreducible (CoxeterMatrix.I 1) := (irrm (m := 3) le_rfl cs χ).1

theorem order2 : χ.order = 3 := (irrm (m := 3) le_rfl cs χ).2

theorem f01 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I 1) (simpleRoot 0) (simpleRoot 1) = -(1 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have : (CoxeterMatrix.I 1) 0 1 = 3 := rfl
  rw [this]; push_cast; rw [Real.cos_pi_div_three]

theorem f10 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I 1) (simpleRoot 1) (simpleRoot 0) = -(1 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have : (CoxeterMatrix.I 1) 1 0 = 3 := rfl
  rw [this]; push_cast; rw [Real.cos_pi_div_three]

theorem s00 : ρ (cs.simple 0) (simpleRoot 0) = -simpleRoot 0 := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self]; module
theorem s11 : ρ (cs.simple 1) (simpleRoot 1) = -simpleRoot 1 := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self]; module
theorem s01 : ρ (cs.simple 0) (simpleRoot 1) = simpleRoot 0 + simpleRoot 1 := by
  rw [F16.Glue.geometricRepresentation_simple_apply, f01]; module
theorem s10 : ρ (cs.simple 1) (simpleRoot 0) = simpleRoot 0 + simpleRoot 1 := by
  rw [F16.Glue.geometricRepresentation_simple_apply, f10]; module

variable (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true)
include h0 h1

theorem prodF : χ.prod false = cs.simple 0 := by
  have e : (Finset.univ.filter fun i => χ.colour i = false) = {0} := by ext i; fin_cases i <;> simp [h0, h1]
  unfold Bicolouring.prod
  exact (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)

theorem prodT : χ.prod true = cs.simple 1 := by
  have e : (Finset.univ.filter fun i => χ.colour i = true) = {1} := by ext i; fin_cases i <;> simp [h0, h1]
  unfold Bicolouring.prod
  exact (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)

omit [Group W] [Finite W] h0 h1 in
theorem co (x y x' y' : ℝ) : x • (simpleRoot 0 : Fin 2 →₀ ℝ) + y • simpleRoot 1 = x' • simpleRoot 0 + y' • simpleRoot 1 ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have a := DFunLike.congr_fun h 0
    have b := DFunLike.congr_fun h 1
    simp [simpleRoot] at a b
    exact ⟨a, b⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem gen (a : Fin 2 →₀ ℝ) (hw : a ≠ simpleRoot 0) (hb : a ≠ -simpleRoot 1) : Rphi χ a = ρ (cs.simple 1) (ρ (cs.simple 0) a) := by
  unfold Rphi
  rw [ite_eq_right, ite_eq_right, prodF cs χ h0 h1, prodT cs χ h0 h1, map_mul]; rfl
  · rintro ⟨i, hi, h⟩; fin_cases i
    · simp [h0] at hi
    · exact hb h
  · rintro ⟨i, hi, h⟩; fin_cases i
    · exact hw h
    · simp [h1] at hi

omit [Group W] [Finite W] h0 h1 in
theorem nes : (-simpleRoot 0 : Fin 2 →₀ ℝ) ≠ simpleRoot 0 ∧ (-simpleRoot 0 : Fin 2 →₀ ℝ) ≠ -simpleRoot 1 ∧ (simpleRoot 1 : Fin 2 →₀ ℝ) ≠ simpleRoot 0 ∧
    (simpleRoot 1 : Fin 2 →₀ ℝ) ≠ -simpleRoot 1 ∧ (simpleRoot 0 + simpleRoot 1 : Fin 2 →₀ ℝ) ≠ simpleRoot 0 ∧ (simpleRoot 0 + simpleRoot 1 : Fin 2 →₀ ℝ) ≠ -simpleRoot 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have a := DFunLike.congr_fun h 0
    have b := DFunLike.congr_fun h 1
    simp [simpleRoot] at a b <;> linarith

theorem R0 : Rphi χ (-simpleRoot 0) = simpleRoot 0 + simpleRoot 1 := by
  rw [gen cs χ h0 h1 _ nes.1 nes.2.1, map_neg, s00, neg_neg, s10]
theorem R1 : Rphi χ (simpleRoot 1) = simpleRoot 0 := by
  rw [gen cs χ h0 h1 _ nes.2.2.1 nes.2.2.2.1, s01, map_add, s10, s11]; module
theorem R2 : Rphi χ (simpleRoot 0 + simpleRoot 1) = -simpleRoot 1 := by
  rw [gen cs χ h0 h1 _ nes.2.2.2.2.1 nes.2.2.2.2.2, map_add, s00, s01, neg_add_cancel_left, s11]
theorem R3 : Rphi χ (simpleRoot 0) = -simpleRoot 0 := by
  unfold Rphi; rw [ite_eq_left ⟨0, h0, rfl⟩]

theorem labs : (∀ t : Fin 5, lab t ∈ aPos cs ∧ levIdx χ (lab t) = t) ∧ Function.Injective lab := by
  have hM := irr2 cs χ
  have ho := order2 cs χ
  have hLEV : ∀ {a : Fin 2 →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs hM χ
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have htop := F44.top_levels cs χ hL
  rw [ho] at htop
  have key : ∀ t : Fin 5, lab t ∈ lev χ t := by
    intro t
    fin_cases t
    · simp only [lev]; exact ⟨-simpleRoot 0, ⟨0, h0, rfl⟩, rfl⟩
    · simp only [lev]; exact ⟨simpleRoot 1, ⟨1, h1, rfl⟩, rfl⟩
    · simp only [lev]; exact ⟨-simpleRoot 0, ⟨0, h0, rfl⟩, R0 cs χ h0 h1⟩
    · change simpleRoot 0 ∈ lev χ 3; rw [htop.1]; exact ⟨0, h0, rfl⟩
    · change -simpleRoot 1 ∈ lev χ (3 + 1); rw [htop.2]; exact ⟨1, h1, rfl⟩
  have k2 : ∀ t : Fin 5, levIdx χ (lab t) = t := fun t => hLEV (by omega) (key t)
  exact ⟨fun t => ⟨hL.1 t (by omega) (key t), k2 t⟩, fun t t' h => Fin.ext (by rw [← k2 t, ← k2 t', h])⟩

theorem cl (a : Fin 2 → Fin 2 →₀ ℝ) (hi : a 0 ≠ a 1) (hm : ∀ i, a i ∈ aPos cs) (h : Compat χ (a 0) (a 1)) (h' : Compat χ (a 1) (a 0)) : Lists χ a := by
  have inj : Function.Injective a := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e hi | exact absurd e.symm hi
  refine ⟨inj, (F76.OneSheet.isCluster_iff cs χ _).2 ⟨(F44.Bridge.mem_gammaC_iff χ _).2 ⟨?_, ?_⟩, by rw [Finset.card_image_of_injective _ inj]; rfl⟩⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hm i
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hxy | exact h | exact h'

omit h0 h1 in
include cs in
theorem wts {ω : Fin 2 → Fin 2 →₀ ℝ} (hω : IsFundamentalWeights (CoxeterMatrix.I 1) ω) :
    (1 / 2 : ℝ) • ω 0 = (2 / 3 : ℝ) • simpleRoot 0 + (1 / 3 : ℝ) • simpleRoot 1 ∧ (1 / 2 : ℝ) • ω 1 = (1 / 3 : ℝ) • simpleRoot 0 + (2 / 3 : ℝ) • simpleRoot 1 := by
  have a := FANREAL.expand cs hω (simpleRoot 0)
  have b := FANREAL.expand cs hω (simpleRoot 1)
  rw [Fin.sum_univ_two, F16.Glue.geometricForm_simpleRoot_self, f10] at a
  rw [Fin.sum_univ_two, F16.Glue.geometricForm_simpleRoot_self, f01] at b
  constructor
  · rw [a, b]; module
  · rw [a, b]; module

theorem xvs : xv χ (-simpleRoot 0) = (-(1 / 3) : ℝ) • simpleRoot 0 + (1 / 3 : ℝ) • simpleRoot 1 ∧ xv χ (simpleRoot 1) = (1 / 3 : ℝ) • simpleRoot 0 + (2 / 3 : ℝ) • simpleRoot 1 ∧
    xv χ (simpleRoot 0 + simpleRoot 1) = (2 / 3 : ℝ) • simpleRoot 0 + (1 / 3 : ℝ) • simpleRoot 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [F44.Bridge.xv_eq_iff, prodF cs χ h0 h1, prodT cs χ h0 h1, F16.Glue.geometricRepresentation_mul_apply]
    simp only [map_add, map_smul, map_neg, s00, s01, s10, s11]
    module

theorem typeA2core {ω : Fin 2 → Fin 2 →₀ ℝ} (hω : IsFundamentalWeights (CoxeterMatrix.I 1) ω) (t : Fin 5) :
    ρ (cs.simple 0) (lab t) = dcol t ∧ ρ (cs.simple 0) (xv χ (lab t)) = lcol (fun i => (1 / 2 : ℝ) • ω i) t ∧
      ∃ u : W, xv χ (lab t) = ρ u ((1 / 2 : ℝ) • ω (node t)) := by
  obtain ⟨x0, x1, x2⟩ := xvs cs χ h0 h1
  obtain ⟨w0, w1⟩ := wts cs hω
  fin_cases t
  · refine ⟨?_, ?_, cs.simple 0, ?_⟩
    · change ρ (cs.simple 0) (-simpleRoot 0) = simpleRoot 0; rw [map_neg, s00, neg_neg]
    · change ρ (cs.simple 0) (xv χ (-simpleRoot 0)) = (1 / 2 : ℝ) • ω 0
      rw [x0, w0]; simp only [map_add, map_smul, s00, s01]; module
    · change xv χ (-simpleRoot 0) = ρ (cs.simple 0) ((1 / 2 : ℝ) • ω 0)
      rw [x0, w0]; simp only [map_add, map_smul, s00, s01]; module
  · refine ⟨s01 cs, ?_, 1, ?_⟩
    · change ρ (cs.simple 0) (xv χ (simpleRoot 1)) = (1 / 2 : ℝ) • ω 1
      rw [x1, w1]; simp only [map_add, map_smul, s00, s01]; module
    · change xv χ (simpleRoot 1) = ρ 1 ((1 / 2 : ℝ) • ω 1)
      rw [x1, w1, F16.Glue.geometricRepresentation_one_apply]
  · refine ⟨?_, ?_, 1, ?_⟩
    · change ρ (cs.simple 0) (simpleRoot 0 + simpleRoot 1) = simpleRoot 1; rw [map_add, s00, s01, neg_add_cancel_left]
    · change ρ (cs.simple 0) (xv χ (simpleRoot 0 + simpleRoot 1)) = (1 / 2 : ℝ) • ω 1 - (1 / 2 : ℝ) • ω 0
      rw [x2, w0, w1]; simp only [map_add, map_smul, s00, s01]; module
    · change xv χ (simpleRoot 0 + simpleRoot 1) = ρ 1 ((1 / 2 : ℝ) • ω 0)
      rw [x2, w0, F16.Glue.geometricRepresentation_one_apply]
  · have hx : xv χ (simpleRoot 0) = -xv χ (-simpleRoot 0) := by rw [F47.OptApi.xv_neg, neg_neg]
    refine ⟨s00 cs, ?_, cs.simple 1, ?_⟩
    · change ρ (cs.simple 0) (xv χ (simpleRoot 0)) = -((1 / 2 : ℝ) • ω 0)
      rw [hx, x0, w0]; simp only [map_add, map_smul, map_neg, s00, s01]; module
    · change xv χ (simpleRoot 0) = ρ (cs.simple 1) ((1 / 2 : ℝ) • ω 1)
      rw [hx, x0, w1]; simp only [map_add, map_smul, s10, s11]; module
  · refine ⟨?_, ?_, cs.simple 1 * cs.simple 0, ?_⟩
    · change ρ (cs.simple 0) (-simpleRoot 1) = -simpleRoot 0 - simpleRoot 1; rw [map_neg, s01]; module
    · change ρ (cs.simple 0) (xv χ (-simpleRoot 1)) = -((1 / 2 : ℝ) • ω 1)
      rw [F47.OptApi.xv_neg, x1, w1]; simp only [map_add, map_smul, map_neg, s00, s01]; module
    · change xv χ (-simpleRoot 1) = ρ (cs.simple 1 * cs.simple 0) ((1 / 2 : ℝ) • ω 0)
      rw [F47.OptApi.xv_neg, x1, w0, F16.Glue.geometricRepresentation_mul_apply]
      simp only [map_add, map_smul, map_neg, s00, s01, s10, s11]; module

end Two

theorem typeA2 : TYPEA2B := by
  intro W _ _ cs χ h0 h1 ω hω k hk
  have hM := irr2 cs χ
  have ho := order2 cs χ
  obtain ⟨hl, hinj⟩ := labs cs χ h0 h1
  have hap : aPos cs = Finset.univ.image lab := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx; exact (hl t).1
    · rw [Finset.card_image_of_injective _ hinj, (FANEX.rank2 3 le_rfl W cs χ ω hω k hk).1.2.2.1]; simp
  refine ⟨⟨ho, hinj, hap, fun t => ?_⟩, ?_⟩
  · obtain ⟨c1, c2, u, hu⟩ := typeA2core cs χ h0 h1 hω t
    refine ⟨(hl t).2, by rw [prodF cs χ h0 h1]; exact c1, by rw [prodF cs χ h0 h1]; exact c2, fun y => ?_, fun y hy => ?_⟩
    · rw [F44.Vert.mem_verts_cpf cs χ]
      constructor
      · rintro ⟨-, g, hg⟩
        exact ⟨g * u, by rw [F16.Glue.geometricRepresentation_mul_apply, ← hu]; exact hg⟩
      · rintro ⟨g, hg⟩
        refine ⟨(hl t).1, g * u⁻¹, ?_⟩
        change y = _
        rw [F16.Glue.geometricRepresentation_mul_apply]
        change y = F16.CoxeterSystem.geometricRepresentation cs g (F16.CoxeterSystem.geometricRepresentation cs u⁻¹ (xv χ (lab t)))
        rw [hu, F16.Glue.geometricRepresentation_inv_apply_apply, hg]
    · have a := ray_zpw cs χ hM hk false hy
      have b := ray_zpw cs χ hM hk true hy
      simp only [(hl t).2, Bool.false_eq_true, ite_false, ite_true, add_zero] at a b
      exact ⟨a, b⟩
  · have r0 := R0 cs χ h0 h1
    have r1 := R1 cs χ h0 h1
    have r2 := R2 cs χ h0 h1
    have r3 := R3 cs χ h0 h1
    have z01 : (-simpleRoot 0 : Fin 2 →₀ ℝ) 1 = 0 := by simp [simpleRoot]
    have z10 : (-simpleRoot 1 : Fin 2 →₀ ℝ) 0 = 0 := by simp [simpleRoot]
    have l0 : levIdx χ (-simpleRoot 0) = 0 := (hl 0).2
    have l1 : levIdx χ (simpleRoot 1) = 1 := (hl 1).2
    have l2 : levIdx χ (simpleRoot 0 + simpleRoot 1) = 2 := (hl 2).2
    have l3 : levIdx χ (simpleRoot 0) = 3 := (hl 3).2
    have la : Lists χ ![-simpleRoot 0, simpleRoot 1] := by
      refine cl cs χ h0 h1 _ (fun h => absurd (hinj (a₁ := 0) (a₂ := 1) h) (by decide)) (fun i => ?_) ⟨2, 1, ?_, ?_⟩ ⟨2, 0, ?_, ?_⟩
      · fin_cases i
        · exact (hl 0).1
        · exact (hl 1).1
      · change Rphi χ (Rphi χ (-simpleRoot 0)) = _; rw [r0, r2]
      · change (Rphi χ (Rphi χ (simpleRoot 1))) 1 = _; rw [r1, r3, z01]
      · change Rphi χ (Rphi χ (simpleRoot 1)) = _; rw [r1, r3]
      · change (Rphi χ (Rphi χ (-simpleRoot 0))) 0 = _; rw [r0, r2, z10]
    have la' : Lists χ ![simpleRoot 0 + simpleRoot 1, simpleRoot 0] := by
      refine cl cs χ h0 h1 _ (fun h => absurd (hinj (a₁ := 2) (a₂ := 3) h) (by decide)) (fun i => ?_) ⟨1, 1, ?_, ?_⟩ ⟨1, 0, ?_, ?_⟩
      · fin_cases i
        · exact (hl 2).1
        · exact (hl 3).1
      · exact r2
      · change (Rphi χ (simpleRoot 0)) 1 = _; rw [r3, z01]
      · exact r3
      · change (Rphi χ (simpleRoot 0 + simpleRoot 1)) 0 = _; rw [r2, z10]
    have n0 : ∀ i j : Fin 2, num χ (![-simpleRoot 0, simpleRoot 1] i) (![simpleRoot 0 + simpleRoot 1, simpleRoot 0] j) = 0 := by
      intro i j
      unfold num
      fin_cases i <;> fin_cases j <;> simp [l0, l1, l2, l3, ho]
    have hw : IsWindow χ ![-simpleRoot 0, simpleRoot 1] ![simpleRoot 0 + simpleRoot 1, simpleRoot 0] !![-1, -1; 1, 0] := by
      intro j
      rw [Fin.sum_univ_two, n0, n0, FANPAIRS.lft_zero, FANPAIRS.lft_zero]
      fin_cases j <;> simp
    have hdet : (!![-1, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by rw [Matrix.det_fin_two_of]; norm_num
    have hE : ∀ i j : Fin 2, Eab χ ![-simpleRoot 0, simpleRoot 1] ![simpleRoot 0 + simpleRoot 1, simpleRoot 0] i j = !![3, 4; 2, 3] i j := by
      intro i j
      unfold Eab time
      rw [n0]
      fin_cases i <;> fin_cases j <;> simp [l0, l1, l2, l3]
    refine ⟨_, _, _, rfl, rfl, rfl, la, la', hw, hdet, fun θ => ?_, fun θ hθ hθ' => ?_, ?_, fun U D hU hD m => ?_, fun m hm => ?_, ?_, ?_⟩
    · have hS : (Matrix.of fun i j => Real.sin (θ * (Eab χ ![-simpleRoot 0, simpleRoot 1] ![simpleRoot 0 + simpleRoot 1, simpleRoot 0] i j : ℝ)) *
          (!![-1, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j) = !![-Real.sin (3 * θ), -Real.sin (4 * θ); Real.sin (2 * θ), 0] := by
        ext i j
        rw [Matrix.of_apply, hE]
        fin_cases i <;> fin_cases j <;> simp [mul_comm]
      refine ⟨hS, ?_⟩
      rw [hS, Matrix.det_fin_two_of]; ring
    · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    · rw [show 4 * (Real.pi / 4) = Real.pi by ring, Real.sin_pi, mul_zero]
    · have h := (((FANCHAR.unitProof_FANCHAR _ W _ cs hM χ).1 _ _ la la').2 _ hw).2.2 U D hU hD |>.1 m
      rw [hdet, one_mul] at h
      rw [← h]
      have s1 : (Polynomial.Chebyshev.S ℝ 1).eval m = m := by rw [Polynomial.Chebyshev.S_one, Polynomial.eval_X]
      have s2 : (Polynomial.Chebyshev.S ℝ 2).eval m = m ^ 2 - 1 := by rw [Polynomial.Chebyshev.S_two]; simp
      have s3 : (Polynomial.Chebyshev.S ℝ 3).eval m = m ^ 3 - 2 * m := by
        rw [show (3 : ℤ) = 1 + 2 by norm_num, Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, show (1 : ℤ) + 1 = 2 by norm_num, s1, s2]; ring
      have hB : brM χ ![-simpleRoot 0, simpleRoot 1] ![simpleRoot 0 + simpleRoot 1, simpleRoot 0] !![-1, -1; 1, 0] m = !![-(m ^ 2 - 1), -(m ^ 3 - 2 * m); m, 0] := by
        ext i j
        unfold brM
        rw [Matrix.of_apply, hE]
        fin_cases i <;> fin_cases j <;> simp [s1, s2, s3]
      rw [hB, Matrix.det_fin_two_of]; ring
    · rcases mul_eq_zero.1 hm with h | h
      · rw [pow_eq_zero_iff (by norm_num)] at h; rw [h]; positivity
      · exact Real.le_sqrt_of_sq_le (by linarith)
    · rw [Real.sq_sqrt (by norm_num)]; norm_num
    · rw [Real.cos_pi_div_four]; ring

theorem unitProof_FANEXB : UNIT_FANEXB := ⟨vb, typeA1, typeA2⟩

end FANEXB
