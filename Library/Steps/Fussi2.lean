/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussa1
public import Library.Steps.Fusspl

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FUSSI2

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSA1

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Facets
variable {P : Type} [LinearOrder P]

/-- the two neighbours `(T, j)`, `(T + 1, j)` on the line `j` and the two neighbours `(T + B, j + 1)`, `(T + B + 1, j + 1)` on the line `j + 1`. -/
def quad (pt : ℤ → ℤ → P) (T j B : ℤ) : Finset P := {pt T j, pt (T + 1) j, pt (T + B) (j + 1), pt (T + B + 1) (j + 1)}

/-- the edge `(T, j) - (T + m, j + s)` and its translate by `(m i + 1, s i)`. -/
def strip (pt : ℤ → ℤ → P) (m : ℕ) (T j s i : ℤ) : Finset P :=
  {pt T j, pt (T + m) (j + s), pt (T + (m * i + 1)) (j + s * i), pt (T + (m * (i + 1) + 1)) (j + s * (i + 1))}

/-- The maximal cones: the quads with `|B| ≤ m` and the strips with `s = ±1` and `1 ≤ i ≤ h - 1`. -/
def Fac (pt : ℤ → ℤ → P) (h m : ℕ) (c : Finset P) : Prop :=
  (∃ T j B : ℤ, -(m : ℤ) ≤ B ∧ B ≤ m ∧ c = quad pt T j B) ∨
  ∃ T j s i : ℤ, (s = 1 ∨ s = -1) ∧ 1 ≤ i ∧ i ≤ (h : ℤ) - 1 ∧ c = strip pt m T j s i

end Facets

/-- Then `h ≥ 3`,
and `ζ` acts on the rays of the two copies of the vertices of `CPF^(m)(W)` as the vertex map `zt`. Let `e_0`, `e_1` be the two fundamental weights and
`e_(q+1) + e_(q-1) = 2 cos(π/h) e_q`. `Φ` has `2h(mh + 2)(2m + h)` maximal cones; they are the quads and the strips of `Fac`, where `pt T q` is the vertex with the ray `ζ^T e_q`. -/
def FANI2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → 3 ≤ χ.order ∧
      (∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) →
        ray χ m (zt χ m a).cp (zt χ m a).vx = rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m a.cp a.vx)) ∧
      ∃ (e : ℤ → (B →₀ ℝ)) (pt : ℤ → ℤ → Cop Bool (FussVtx B)) (Φ : Finset (Finset (Cop Bool (FussVtx B)))),
        (∃ i j : B, χ.colour i = false ∧ χ.colour j = true ∧ e 0 = TWM.fundW M i ∧ e 1 = TWM.fundW M j) ∧
        (∀ q : ℤ, e (q + 1) + e (q - 1) = (2 * Real.cos (Real.pi / χ.order)) • e q) ∧
        (∀ T q : ℤ, (pt T q).vx ∈ verts (cpfL cs χ m) ∧ ray χ m (pt T q).cp (pt T q).vx = rotL B (Real.pi * T / ((m : ℝ) * (χ.order : ℝ) + 2)) (e q, 0)) ∧
        (∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) → ∃ T q, a = pt T q) ∧
        IsFussFan cs χ m Φ ∧ ConjInv χ m Φ ∧ (∀ c ∈ Φ, c.image (zt χ m) ∈ Φ) ∧
        (facets Φ).card = 2 * χ.order * (m * χ.order + 2) * (2 * m + χ.order) ∧
        ∀ c, c ∈ facets Φ ↔ Fac pt χ.order m c

/--
For every set `H` of pairs `(j, w)`, the orbit complex of the maps `R^j w` on the part of `CPF^(m)(W)` over `Y` is pure and Cohen-Macaulay over `ℤ`, of dimension `s - 1`, where `2s` is the real
dimension of the space of the `z ∈ Y ⊗ ℂ` with `w z = exp(2πi j/L) z` for all `(j, w) ∈ H`. For every `w ∈ W`, the orbit complexes `K₁`, `K₂` of `S₁ w`, `S₂ w` have
`H̃_i(K₁; ℤ) ≅ H̃^(d-2-i)(K₂; ℤ)`, `d = dim (Y ∩ ker(w - 1)) + dim (Y ∩ ker(w + 1))`; if `w Y ⊆ Y`, then `d = dim (Y ∩ ker(w² - 1))`.

Source. Corollary 9.5 of an earlier version of "Cluster parking functions and the doubled cluster fan"; it is not printed in the present version.

Hand proof. In rank one and in rank two there is, for every `m >= 1`, a complete fan of level `m` on the ray vectors of the two copies that is invariant under the group, under the rotation and under complex conjugation; in rank one the cones are the sectors of a plane, and in rank two they
are written down by hand (the first member of the unit). The general reduction theorem for a complete fan of this kind then gives all claims:
(1) The fan induces a complete fan on the solution space of the maps in `H` over `Y`. The orbit complex is the part of its sphere in one copy. So it is pure and Cohen-Macaulay, and two times its dimension plus two is the real dimension of the solution space.
(2) For the reflections `S_1 w` and `S_2 w` the orbit complexes are the parts of one sphere of dimension `d-1` on the two copies. Each is a deformation retract of the complement of the other, so Alexander duality gives the isomorphism between homology and
cohomology. If `w` maps `Y` into itself, the two eigenspaces for `1` and `-1` add up to the kernel of `w^2 - 1`.

Fidelity. The rank is at most two and `m >= 1` is any integer; `Y` is the space of the vectors fixed by a set of elements of `W`. The rotation numbers have the sign `+` in the exponent. The wording of the earlier version was not compared. -/
def CORI2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B ≤ 2 →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ D : Set W,
      (∀ H : Set (ℕ × W), IsPure (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) ∧ IsCM (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) ∧
        2 * (dim (orbitS (cpfmOn cs χ m (fixSet cs D)) (rotT χ m '' H)) + 1) = (Module.finrank ℝ (eigS χ m (fixSet cs D) H) : ℤ)) ∧
      ∀ w : W,
        let Y := fixSet cs D
        let g := F16.CoxeterSystem.geometricRepresentation cs w
        let d := Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g - 1)) + Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g + 1))
        (∀ i : ℤ, Nonempty (homology (orbitS (cpfmOn cs χ m Y) {fun v => S12 χ m false (fuAct cs w v)}) i ≃ₗ[ℤ]
          cohomology (orbitS (cpfmOn cs χ m Y) {fun v => S12 χ m true (fuAct cs w v)}) ((d : ℤ) - 2 - i))) ∧
        ((∀ y ∈ Y, g y ∈ Y) → d = Module.finrank ℝ ↥(Y ⊓ LinearMap.ker (g * g - 1)))

def UNIT_FUSSI2 : Prop := FANI2 ∧ CORI2

end FUSSI2

namespace FUSSI2

/-! ## 1. Rank one tensors in `ℝ² ⊗ ℝ²` -/

section Geo

/-- `V ⊗ ℂ` for `V = ℝ²`: (real part, imaginary part). -/
abbrev E4 := (ℝ × ℝ) × (ℝ × ℝ)

/-- the vector `e_j ⊗ ζ^T`: `e_j` at the angle `jψ`, `ζ^T` at the angle `Tφ` -/
noncomputable def ry (ψ φ : ℝ) (T j : ℤ) : E4 :=
  ((Real.cos (j * ψ) * Real.cos (T * φ), Real.sin (j * ψ) * Real.cos (T * φ)), (Real.cos (j * ψ) * Real.sin (T * φ), Real.sin (j * ψ) * Real.sin (T * φ)))

/-- the determinant of four vectors -/
def dt (a b c d : E4) : ℝ :=
  (a.1.1 * b.1.2 - a.1.2 * b.1.1) * (c.2.1 * d.2.2 - c.2.2 * d.2.1) - (a.1.1 * b.2.1 - a.2.1 * b.1.1) * (c.1.2 * d.2.2 - c.2.2 * d.1.2) +
  (a.1.1 * b.2.2 - a.2.2 * b.1.1) * (c.1.2 * d.2.1 - c.2.1 * d.1.2) + (a.1.2 * b.2.1 - a.2.1 * b.1.2) * (c.1.1 * d.2.2 - c.2.2 * d.1.1) -
  (a.1.2 * b.2.2 - a.2.2 * b.1.2) * (c.1.1 * d.2.1 - c.2.1 * d.1.1) + (a.2.1 * b.2.2 - a.2.2 * b.2.1) * (c.1.1 * d.1.2 - c.1.2 * d.1.1)

/-- the determinant as a linear form in the third vector -/
def dtL (a b d : E4) : E4 →ₗ[ℝ] ℝ where
  toFun c := dt a b c d
  map_add' x y := by simp only [dt, Prod.fst_add, Prod.snd_add]; ring
  map_smul' r x := by simp only [dt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

theorem dt_first (a b d : E4) : dt a b a d = 0 := by unfold dt; ring
theorem dt_second (a b d : E4) : dt a b b d = 0 := by unfold dt; ring
theorem dt_last (a b d : E4) : dt a b d d = 0 := by unfold dt; ring
theorem dt_swap (a b c d : E4) : dt a b d c = -dt a b c d := by unfold dt; ring

/-- four vectors with a determinant that is not 0 are independent -/
theorem dt_ind {a b c d : E4} (h : dt a b c d ≠ 0) {x y z w : ℝ} (h0 : x • a + y • b + z • c + w • d = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have h1 := congrArg (fun v : E4 => v.1.1) h0
  have h2 := congrArg (fun v : E4 => v.1.2) h0
  have h3 := congrArg (fun v : E4 => v.2.1) h0
  have h4 := congrArg (fun v : E4 => v.2.2) h0
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2 h3 h4
  have e : ∀ v : E4, v.1.1 = 0 → v.1.2 = 0 → v.2.1 = 0 → v.2.2 = 0 → v = 0 := fun v e1 e2 e3 e4 => Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4)
  have k1 : x * dt a b c d = dt (x • a + y • b + z • c + w • d) b c d := by
    simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have k2 : y * dt a b c d = dt a (x • a + y • b + z • c + w • d) c d := by
    simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have k3 : z * dt a b c d = dt a b (x • a + y • b + z • c + w • d) d := by
    simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have k4 : w * dt a b c d = dt a b c (x • a + y • b + z • c + w • d) := by
    simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [h0] at k1 k2 k3 k4
  have z1 : dt 0 b c d = 0 := by simp [dt]
  have z2 : dt a 0 c d = 0 := by simp [dt]
  have z3 : dt a b 0 d = 0 := by simp [dt]
  have z4 : dt a b c 0 = 0 := by simp [dt]
  rw [z1] at k1; rw [z2] at k2; rw [z3] at k3; rw [z4] at k4
  exact ⟨(mul_eq_zero.1 k1).resolve_right h, (mul_eq_zero.1 k2).resolve_right h, (mul_eq_zero.1 k3).resolve_right h, (mul_eq_zero.1 k4).resolve_right h⟩

variable (ψ φ : ℝ)

/-- **the determinant of four rank one tensors** -/
theorem dt_ry (T₁ j₁ T₂ j₂ T₃ j₃ T₄ j₄ : ℤ) : dt (ry ψ φ T₁ j₁) (ry ψ φ T₂ j₂) (ry ψ φ T₃ j₃) (ry ψ φ T₄ j₄) =
    Real.sin (((j₂ - j₁ : ℤ) : ℝ) * ψ) * Real.sin (((j₄ - j₃ : ℤ) : ℝ) * ψ) * (Real.sin (((T₃ - T₁ : ℤ) : ℝ) * φ) * Real.sin (((T₄ - T₂ : ℤ) : ℝ) * φ)) -
    Real.sin (((j₃ - j₁ : ℤ) : ℝ) * ψ) * Real.sin (((j₄ - j₂ : ℤ) : ℝ) * ψ) * (Real.sin (((T₂ - T₁ : ℤ) : ℝ) * φ) * Real.sin (((T₄ - T₃ : ℤ) : ℝ) * φ)) := by
  have hs : ∀ (a b : ℤ) (t : ℝ), Real.sin (((a - b : ℤ) : ℝ) * t) = Real.sin (a * t) * Real.cos (b * t) - Real.cos (a * t) * Real.sin (b * t) := by
    intro a b t; rw [Int.cast_sub, sub_mul, Real.sin_sub]
  rw [hs, hs, hs, hs, hs, hs, hs, hs]
  unfold dt ry
  ring

end Geo

/-! ## 2. The sign law in rank two -/

section Sign

/-- `sin(iπ/h) sin(mπ/L) < sin(π/h) sin((mi + 1)π/L)` for `0 ≤ i ≤ h`, `L = mh + 2` -/
theorem sign2 {h m : ℕ} (hh : 3 ≤ h) (hm : 1 ≤ m) {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ h) :
    0 ≤ Real.sin (i * (Real.pi / h)) * Real.sin (m * (Real.pi / (m * h + 2))) ∧
    Real.sin (i * (Real.pi / h)) * Real.sin (m * (Real.pi / (m * h + 2))) < Real.sin (Real.pi / h) * Real.sin ((m * i + 1) * (Real.pi / (m * h + 2))) := by
  have hp := Real.pi_pos
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have i0 : (0 : ℝ) ≤ i := by exact_mod_cast h0
  have i1 : (i : ℝ) ≤ h := by exact_mod_cast h1
  have hL : (0 : ℝ) < m * h + 2 := by positivity
  set θ := (m : ℝ) * (Real.pi / (m * h + 2)) with hθ
  set ψ := Real.pi / (h : ℝ) with hψ
  have hψ0 : 0 < ψ := by positivity
  have hθ0 : 0 < θ := by positivity
  have hψh : (h : ℝ) * ψ = Real.pi := by rw [hψ]; field_simp
  have hθh : (h : ℝ) * θ + 2 * (Real.pi / (m * h + 2)) = Real.pi := by rw [hθ]; field_simp
  have hlt : θ < ψ := by
    have : (h : ℝ) * θ < h * ψ := by rw [hψh]; have : 0 < Real.pi / (m * h + 2) := by positivity
                                     linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have hψ3 : ψ ≤ Real.pi / 3 := by
    rw [hψ]; exact div_le_div_of_nonneg_left hp.le (by norm_num) hh'
  set u := (i : ℝ) - h / 2 with hu
  have e1 : (i : ℝ) * ψ = Real.pi / 2 + u * ψ := by rw [← hψh]; ring
  have e2 : ((m : ℝ) * i + 1) * (Real.pi / (m * h + 2)) = Real.pi / 2 + u * θ := by
    have : ((m : ℝ) * i + 1) * (Real.pi / (m * h + 2)) = i * θ + Real.pi / (m * h + 2) := by rw [hθ]; ring
    rw [this, hu]; linarith [hθh]
  have a1 : |u| ≤ h / 2 := by rw [abs_le]; constructor <;> linarith
  have a2 : |u * ψ| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hψ0]
    calc |u| * ψ ≤ h / 2 * ψ := mul_le_mul_of_nonneg_right a1 hψ0.le
      _ = Real.pi / 2 := by rw [← hψh]; ring
  have a3 : |u * θ| ≤ |u * ψ| := by
    rw [abs_mul u θ, abs_mul u ψ, abs_of_pos hψ0, abs_of_pos hθ0]
    exact mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
  have a4 : |u * θ| < Real.pi / 2 := by
    calc |u * θ| = |u| * θ := by rw [abs_mul, abs_of_pos hθ0]
      _ ≤ h / 2 * θ := mul_le_mul_of_nonneg_right a1 hθ0.le
      _ < Real.pi / 2 := by have : 0 < Real.pi / (m * h + 2) := by positivity
                            linarith [hθh]
  rw [e1, e2, add_comm (Real.pi / 2), add_comm (Real.pi / 2), Real.sin_add_pi_div_two, Real.sin_add_pi_div_two]
  have c0 : 0 ≤ Real.cos (u * ψ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le (u * ψ)], (le_abs_self _).trans a2⟩
  have c1 : Real.cos (u * ψ) ≤ Real.cos (u * θ) := by
    rw [← Real.cos_abs (u * ψ), ← Real.cos_abs (u * θ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) a3
  have c2 : 0 < Real.cos (u * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le (u * θ)], (le_abs_self _).trans_lt a4⟩
  have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have s1 : Real.sin θ < Real.sin ψ := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hlt
  refine ⟨mul_nonneg c0 s0.le, ?_⟩
  calc Real.cos (u * ψ) * Real.sin θ ≤ Real.cos (u * θ) * Real.sin θ := mul_le_mul_of_nonneg_right c1 s0.le
    _ < Real.cos (u * θ) * Real.sin ψ := mul_lt_mul_of_pos_left s1 c2
    _ = Real.sin ψ * Real.cos (u * θ) := mul_comm _ _

/-- the squared form -/
theorem sign2_sq {h m : ℕ} (hh : 3 ≤ h) (hm : 1 ≤ m) {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ h) :
    0 < Real.sin (Real.pi / h) * Real.sin (Real.pi / h) * (Real.sin ((m * i + 1) * (Real.pi / (m * h + 2))) * Real.sin ((m * i + 1) * (Real.pi / (m * h + 2)))) -
      Real.sin (i * (Real.pi / h)) * Real.sin (i * (Real.pi / h)) * (Real.sin (m * (Real.pi / (m * h + 2))) * Real.sin (m * (Real.pi / (m * h + 2)))) := by
  obtain ⟨a, b⟩ := sign2 hh hm h0 h1
  have := mul_self_lt_mul_self a b
  linarith

/-- `sin((n - 1/2) t)` and `sin((n + 1/2) t)`, `t = π/N`, have one sign if `N` does not divide `n` -/
theorem half_sin {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : ¬ (N : ℤ) ∣ n) {l l' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (h : l * Real.sin ((n - 1 / 2) * (Real.pi / N)) + l' * Real.sin ((n + 1 / 2) * (Real.pi / N)) = 0) : l = 0 ∧ l' = 0 := by
  have hp := Real.pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  set q := n / (N : ℤ)
  set r := n % (N : ℤ)
  have e : n = r + N * q := (Int.emod_add_mul_ediv n N).symm
  have r0 : 0 < r := lt_of_le_of_ne (Int.emod_nonneg _ hNz.ne') fun h0 => hn (Int.dvd_of_emod_eq_zero h0.symm)
  have r1 : r < N := Int.emod_lt_of_pos _ hNz
  have r0' : (1 : ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (r : ℝ) + 1 ≤ N := by exact_mod_cast r1
  have e' : (n : ℝ) = r + N * q := by exact_mod_cast e
  have k : ∀ c : ℝ, Real.sin ((n + c) * (Real.pi / N)) = (-1) ^ q * Real.sin ((r + c) * (Real.pi / N)) := by
    intro c
    rw [← Real.sin_add_int_mul_pi]
    congr 1; rw [e']; field_simp; ring
  have p : ∀ c : ℝ, -1 < c → c < 1 → 0 < Real.sin ((r + c) * (Real.pi / N)) := by
    intro c c0 c1
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by linarith) (by positivity)
    · calc (r + c) * (Real.pi / N) < N * (Real.pi / N) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = Real.pi := by field_simp
  have h2 : (-1 : ℝ) ^ q * (l * Real.sin ((r + (-(1 / 2))) * (Real.pi / N)) + l' * Real.sin ((r + 1 / 2) * (Real.pi / N))) = 0 := by
    rw [← h, sub_eq_add_neg, k, k]; ring
  have h3 := (mul_eq_zero.1 h2).resolve_left (zpow_ne_zero _ (by norm_num))
  have p1 := p (-(1 / 2)) (by norm_num) (by norm_num)
  have p2 := p (1 / 2) (by norm_num) (by norm_num)
  have m1 := mul_nonneg hl p1.le
  have m2 := mul_nonneg hl' p2.le
  exact ⟨(mul_eq_zero.1 (by linarith : l * Real.sin ((r + (-(1 / 2))) * (Real.pi / N)) = 0)).resolve_right p1.ne',
    (mul_eq_zero.1 (by linarith : l' * Real.sin ((r + 1 / 2) * (Real.pi / N)) = 0)).resolve_right p2.ne'⟩

end Sign

end FUSSI2

namespace FUSSI2

open F1 F74

/-! ## 3. The star of an edge -/

section Gon
variable {P : Type} [LinearOrder P] {ρ : P → E4} {F : Finset P → Prop}

/-- the facets that contain `a` and `b` are the sets `{a, b, q_i, q_(i+1)}` of a cyclic sequence `q`, all with a positive determinant -/
structure Star (ρ : P → E4) (F : Finset P → Prop) (a b : P) where
  n : ℕ
  hn : 3 ≤ n
  q : ℤ → P
  hq : ∀ i k, q i = q k ↔ (n : ℤ) ∣ i - k
  ha : ∀ i, q i ≠ a
  hb : ∀ i, q i ≠ b
  hab : a ≠ b
  fac : ∀ i, F {a, b, q i, q (i + 1)}
  all : ∀ c, F c → a ∈ c → b ∈ c → ∃ i, c = {a, b, q i, q (i + 1)}
  pos : ∀ i, 0 < dt (ρ a) (ρ b) (ρ (q i)) (ρ (q (i + 1)))

theorem ridge_core {a b x y z : P} (hab : a ≠ b) (hax : x ≠ a) (hbx : x ≠ b) (hay : y ≠ a) (hby : y ≠ b) (haz : z ≠ a) (hbz : z ≠ b) (hxy : x ≠ y) (hzx : z ≠ x)
    (hF : F {a, b, y, z}) (hall : ∀ c, F c → a ∈ c → b ∈ c → y ∈ c → c = {a, b, x, y} ∨ c = {a, b, y, z})
    (hd : dt (ρ a) (ρ b) (ρ x) (ρ y) * dt (ρ a) (ρ b) (ρ z) (ρ y) < 0) :
    (∃! c', F c' ∧ c' ≠ {a, b, x, y} ∧ ({a, b, x, y} : Finset P).erase x ⊆ c') ∧
    ∀ c', F c' → c' ≠ {a, b, x, y} → ({a, b, x, y} : Finset P).erase x ⊆ c' →
      ∃ ℓ : E4 →ₗ[ℝ] ℝ, ℓ (ρ x) = 1 ∧ (∀ d ∈ ({a, b, x, y} : Finset P).erase x, ℓ (ρ d) = 0) ∧ ∀ d ∈ c', d ∉ ({a, b, x, y} : Finset P) → ℓ (ρ d) < 0 := by
  have er : ({a, b, x, y} : Finset P).erase x = {a, b, y} := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2 | h2 | h2⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact absurd h2 h1
      · exact Or.inr (Or.inr h2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hax.symm, Or.inl rfl⟩
      · exact ⟨hbx.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hxy.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have key : ∀ c', F c' → c' ≠ {a, b, x, y} → ({a, b, x, y} : Finset P).erase x ⊆ c' → c' = {a, b, y, z} := by
    intro c' h1 h2 h3
    rw [er] at h3
    exact (hall c' h1 (h3 (by simp)) (h3 (by simp)) (h3 (by simp))).resolve_left h2
  refine ⟨⟨{a, b, y, z}, ⟨hF, ?_, ?_⟩, fun c' h => key c' h.1 h.2.1 h.2.2⟩, ?_⟩
  · intro h
    have : x ∈ ({a, b, y, z} : Finset P) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h
    exacts [hax h, hbx h, hxy h, hzx h.symm]
  · rw [er]; intro t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · intro c' h1 h2 h3
    have hne : dt (ρ a) (ρ b) (ρ x) (ρ y) ≠ 0 := fun h => by rw [h, zero_mul] at hd; exact lt_irrefl _ hd
    refine ⟨(dt (ρ a) (ρ b) (ρ x) (ρ y))⁻¹ • dtL (ρ a) (ρ b) (ρ y), ?_, ?_, ?_⟩
    · exact inv_mul_cancel₀ hne
    · rw [er]
      intro d hd'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
      change (dt (ρ a) (ρ b) (ρ x) (ρ y))⁻¹ * dt (ρ a) (ρ b) (ρ d) (ρ y) = 0
      rcases hd' with rfl | rfl | rfl
      · rw [dt_first, mul_zero]
      · rw [dt_second, mul_zero]
      · rw [dt_last, mul_zero]
    · intro d hd1 hd2
      rw [key c' h1 h2 h3] at hd1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
      have : d = z := by tauto
      rw [this]
      change (dt (ρ a) (ρ b) (ρ x) (ρ y))⁻¹ * dt (ρ a) (ρ b) (ρ z) (ρ y) < 0
      have h5 : (dt (ρ a) (ρ b) (ρ x) (ρ y))⁻¹ * dt (ρ a) (ρ b) (ρ z) (ρ y) =
        (dt (ρ a) (ρ b) (ρ x) (ρ y) * dt (ρ a) (ρ b) (ρ z) (ρ y)) * ((dt (ρ a) (ρ b) (ρ x) (ρ y))⁻¹ * (dt (ρ a) (ρ b) (ρ x) (ρ y))⁻¹) := by field_simp
      rw [h5]
      exact mul_neg_of_neg_of_pos hd (mul_self_pos.2 (inv_ne_zero hne))

theorem Star.ridge {a b : P} (S : Star ρ F a b) {c : Finset P} (hc : F c) (ha : a ∈ c) (hb : b ∈ c) {x : P} (hx : x ∈ c) (hxa : x ≠ a) (hxb : x ≠ b) :
    (∃! c', F c' ∧ c' ≠ c ∧ c.erase x ⊆ c') ∧
    ∀ c', F c' → c' ≠ c → c.erase x ⊆ c' →
      ∃ ℓ : E4 →ₗ[ℝ] ℝ, ℓ (ρ x) = 1 ∧ (∀ d ∈ c.erase x, ℓ (ρ d) = 0) ∧ ∀ d ∈ c', d ∉ c → ℓ (ρ d) < 0 := by
  obtain ⟨i, rfl⟩ := S.all c hc ha hb
  have hn := S.hn
  have ne1 : ∀ i, S.q i ≠ S.q (i + 1) := fun i h => by
    have := Int.eq_zero_of_abs_lt_dvd ((S.hq _ _).1 h) (by rw [show i - (i + 1) = -1 by ring]; norm_num; omega); omega
  have ne2 : ∀ i, S.q i ≠ S.q (i + 1 + 1) := fun i h => by
    have := Int.eq_zero_of_abs_lt_dvd ((S.hq _ _).1 h) (by rw [show i - (i + 1 + 1) = -2 by ring]; norm_num; omega); omega
  have nxt : ∀ i k, S.q i = S.q k → S.q (i + 1) = S.q (k + 1) := fun i k h => (S.hq _ _).2 (by rw [show i + 1 - (k + 1) = i - k by ring]; exact (S.hq _ _).1 h)
  have prv : ∀ i k, S.q (i + 1) = S.q (k + 1) → S.q i = S.q k := fun i k h => (S.hq _ _).2 (by rw [show i - k = i + 1 - (k + 1) by ring]; exact (S.hq _ _).1 h)
  have hx' : x = S.q i ∨ x = S.q (i + 1) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
  rcases hx' with rfl | rfl
  · refine ridge_core (z := S.q (i + 1 + 1)) S.hab (S.ha _) (S.hb _) (S.ha _) (S.hb _) (S.ha _) (S.hb _) (ne1 i) (ne2 i).symm (S.fac (i + 1)) ?_ ?_
    · intro c' h1 h2 h3 h4
      obtain ⟨k, rfl⟩ := S.all c' h1 h2 h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with h | h | h | h
      · exact absurd h (S.ha _)
      · exact absurd h (S.hb _)
      · right; rw [← h, ← nxt _ _ h]
      · left; rw [← h, ← prv _ _ h]
    · have h1 := S.pos i
      have h2 := S.pos (i + 1)
      rw [dt_swap (ρ a) (ρ b) (ρ (S.q (i + 1))) (ρ (S.q (i + 1 + 1)))]
      exact mul_neg_of_pos_of_neg h1 (neg_neg_of_pos h2)
  · have hi : i = i - 1 + 1 := by ring
    have e : ({a, b, S.q i, S.q (i + 1)} : Finset P) = {a, b, S.q (i + 1), S.q i} := by rw [Finset.pair_comm (S.q i)]
    rw [e]
    have hz : ∀ c : Finset P, c = {a, b, S.q (i - 1), S.q i} → c = {a, b, S.q i, S.q (i - 1)} := fun c h => by rw [h, Finset.pair_comm (S.q (i - 1))]
    refine ridge_core (z := S.q (i - 1)) S.hab (S.ha _) (S.hb _) (S.ha _) (S.hb _) (S.ha _) (S.hb _) (ne1 i).symm (by have := ne2 (i - 1); rwa [← hi] at this) ?_ ?_ ?_
    · have := S.fac (i - 1)
      rw [← hi, hz _ rfl] at this; exact this
    · intro c' h1 h2 h3 h4
      obtain ⟨k, rfl⟩ := S.all c' h1 h2 h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with h | h | h | h
      · exact absurd h (S.ha _)
      · exact absurd h (S.hb _)
      · left; rw [← h, ← nxt _ _ h, Finset.pair_comm (S.q i)]
      · right
        have h5 := prv (i - 1) k (by rw [← hi]; exact h)
        rw [← h, ← h5]; exact hz _ rfl
    · have h1 := S.pos i
      have h2 := S.pos (i - 1)
      rw [← hi] at h2
      rw [dt_swap (ρ a) (ρ b) (ρ (S.q i)) (ρ (S.q (i + 1)))]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos h1) h2

theorem sum4 {a b x y : P} (hab : a ≠ b) (hax : x ≠ a) (hbx : x ≠ b) (hay : y ≠ a) (hby : y ≠ b) (hxy : x ≠ y) (l : P → ℝ) :
    ∑ t ∈ ({a, b, x, y} : Finset P), l t • ρ t = l a • ρ a + l b • ρ b + l x • ρ x + l y • ρ y := by
  rw [Finset.sum_insert (by simp [hab, hax.symm, hay.symm]), Finset.sum_insert (by simp [hbx.symm, hby.symm]), Finset.sum_pair hxy]; abel

theorem ind4 {a b x y : P} (hab : a ≠ b) (hax : x ≠ a) (hbx : x ≠ b) (hay : y ≠ a) (hby : y ≠ b) (hxy : x ≠ y) (hd : dt (ρ a) (ρ b) (ρ x) (ρ y) ≠ 0) :
    LinearIndependent ℝ (fun t : ({a, b, x, y} : Finset P) => ρ t.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg t
  let l : P → ℝ := fun y' => if h : y' ∈ ({a, b, x, y} : Finset P) then g ⟨y', h⟩ else 0
  have hl : ∀ t : ({a, b, x, y} : Finset P), l t.1 = g t := fun t => by simp only [l]; rw [dite_eq_left t.2]
  have h0 : ∑ t ∈ ({a, b, x, y} : Finset P), l t • ρ t = 0 := by
    rw [← Finset.sum_coe_sort _ (fun t => l t • ρ t), ← hg]
    exact Finset.sum_congr rfl fun t _ => by rw [hl]
  rw [sum4 hab hax hbx hay hby hxy] at h0
  obtain ⟨h1, h2, h3, h4⟩ := dt_ind hd h0
  rw [← hl]
  have := t.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h | h <;> rw [h] <;> assumption

end Gon

end FUSSI2

namespace FUSSI2

open F1 F74

/-! ## 4. The lattice of the rays -/

section Lat
variable {P : Type} [LinearOrder P] {ρ : P → E4} {h m : ℕ} {pt : ℤ → ℤ → P}

/-- the points `pt T j` are the points of `ℤ²` modulo `(L, h)` and `(0, 2h)`, `L = mh + 2`, and `pt T j` has the ray `e_j ⊗ ζ^T` -/
structure Lat (h m : ℕ) (ρ : P → E4) (pt : ℤ → ℤ → P) : Prop where
  eq : ∀ T j T' j', pt T j = pt T' j' ↔ ∃ a b : ℤ, T' = T + a * (m * h + 2) ∧ j' = j + a * h + 2 * b * h
  ray : ∀ T j, ρ (pt T j) = ry (Real.pi / h) (Real.pi / (m * h + 2)) T j

variable (H : Lat h m ρ pt) (hh : 3 ≤ h) (hm : 1 ≤ m)

include H in
theorem shift {T j T' j' : ℤ} (e : pt T j = pt T' j') (x y : ℤ) : pt (T + x) (j + y) = pt (T' + x) (j' + y) := by
  obtain ⟨a, b, h1, h2⟩ := (H.eq _ _ _ _).1 e
  exact (H.eq _ _ _ _).2 ⟨a, b, by rw [h1]; ring, by rw [h2]; ring⟩

include H in
theorem quad_shift {T j T' j' : ℤ} (e : pt T j = pt T' j') (B : ℤ) : quad pt T j B = quad pt T' j' B := by
  have h0 := shift H e
  unfold quad
  rw [e, add_assoc T B 1, add_assoc T' B 1, h0, h0 (B + 1), show pt (T + 1) j = pt (T' + 1) j' by simpa using h0 1 0]

include H in
theorem strip_shift {T j T' j' : ℤ} (e : pt T j = pt T' j') (s i : ℤ) : strip pt m T j s i = strip pt m T' j' s i := by
  have h0 := shift H e
  unfold strip
  rw [e, h0, h0, h0]

include H in
/-- the copy of a point is the parity of `T - mj` -/
theorem par {T j T' j' : ℤ} (e : pt T j = pt T' j') : ∃ k : ℤ, T' - m * j' = T - m * j + 2 * k := by
  obtain ⟨a, b, h1, h2⟩ := (H.eq _ _ _ _).1 e
  exact ⟨a - b * m * h, by rw [h1, h2]; ring⟩

include H in
theorem ne_par {T j T' j' : ℤ} (k : ℤ) (hk : T' - m * j' = T - m * j + (2 * k + 1)) : pt T j ≠ pt T' j' := fun e => by
  obtain ⟨k', h'⟩ := par H e; omega

include H hh in
/-- equal points at a small distance -/
theorem small {T j T' j' : ℤ} (e : pt T j = pt T' j') (h1 : |T' - T| < m * h + 2) (h2 : |j' - j| < 2 * h) : T' = T ∧ j' = j := by
  obtain ⟨a, b, e1, e2⟩ := (H.eq _ _ _ _).1 e
  have a0 : a = 0 := by
    have : ((m : ℤ) * h + 2) ∣ T' - T := ⟨a, by rw [e1]; ring⟩
    have := Int.eq_zero_of_abs_lt_dvd this h1
    have h3 : a * ((m : ℤ) * h + 2) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right (by positivity)
  subst a0
  have : (2 * (h : ℤ)) ∣ j' - j := ⟨b, by rw [e2]; ring⟩
  have := Int.eq_zero_of_abs_lt_dvd this h2
  exact ⟨by rw [e1]; ring, by linarith⟩

include hh hm in
theorem L_big : (2 * (m : ℤ) + 1 < m * h + 2) ∧ (m : ℤ) * h + 2 ≥ 5 ∧ (m : ℤ) ≤ m * h := by
  have h1 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  have h2 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

include H hh hm in
/-- an edge inside a quad -/
theorem quad_edge {T j B T' j' B' : ℤ} (b1 : -(m : ℤ) ≤ B) (b2 : B ≤ m) (b1' : -(m : ℤ) ≤ B') (b2' : B' ≤ m)
    (h1 : pt T j ∈ quad pt T' j' B') (h2 : pt (T + B) (j + 1) ∈ quad pt T' j' B') :
    ∃ x x' : ℤ, (x = 0 ∨ x = 1) ∧ (x' = 0 ∨ x' = 1) ∧ -(m : ℤ) ≤ B + x - x' ∧ B + x - x' ≤ m ∧ quad pt T' j' B' = quad pt (T - x) j (B + x - x') := by
  obtain ⟨hL, hL5, -⟩ := L_big hh hm
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  -- offsets of the two points in the quad
  have off : ∀ {S i : ℤ}, pt S i ∈ quad pt T' j' B' → ∃ u y : ℤ, (y = 0 ∧ (u = 0 ∨ u = 1) ∨ y = 1 ∧ (u = B' ∨ u = B' + 1)) ∧ pt S i = pt (T' + u) (j' + y) := by
    intro S i hS
    unfold quad at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with e | e | e | e
    · exact ⟨0, 0, by simp, by rw [e, add_zero, add_zero]⟩
    · exact ⟨1, 0, by simp, by rw [e, add_zero]⟩
    · exact ⟨B', 1, by simp, e⟩
    · exact ⟨B' + 1, 1, by simp, by rw [e, add_assoc]⟩
  obtain ⟨u, y, hu, e1⟩ := off h1
  obtain ⟨u', y', hu', e2⟩ := off h2
  have e3 := (shift H e1 B 1).symm.trans e2
  obtain ⟨g1, g2⟩ := small H hh e3 (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega)
  have hy : y = 0 := by omega
  have hy' : y' = 1 := by omega
  subst hy hy'
  have hx : u = 0 ∨ u = 1 := by omega
  refine ⟨u, u' - B', hx, by omega, by omega, by omega, ?_⟩
  have e4 := (shift H e1 (-u) 0).symm
  rw [show T' + u + -u = T' by ring, show j' + 0 + 0 = j' by ring, show T + -u = T - u by ring, add_zero] at e4
  rw [quad_shift H e4, show B + u - (u' - B') = B' by omega]

include H in
/-- a strip from its other edge -/
theorem strip_flip {s : ℤ} (hs : s = 1 ∨ s = -1) (T j i : ℤ) : strip pt m T j s i = strip pt m (T + (m * i + 1)) (j + s * i) s (h - i) := by
  have e1 : pt (T + (m * i + 1) + (m * (h - i) + 1)) (j + s * i + s * (h - i)) = pt T j := by
    refine ((H.eq _ _ _ _).2 ?_).symm
    rcases hs with rfl | rfl
    · exact ⟨1, 0, by ring, by ring⟩
    · exact ⟨1, -1, by ring, by ring⟩
  have e2 : pt (T + (m * i + 1) + (m * (h - i + 1) + 1)) (j + s * i + s * (h - i + 1)) = pt (T + m) (j + s) := by
    rw [← shift H e1]; congr 1 <;> ring
  have e3 : pt (T + (m * i + 1) + m) (j + s * i + s) = pt (T + (m * (i + 1) + 1)) (j + s * (i + 1)) := by congr 1 <;> ring
  unfold strip
  rw [e1, e2, e3]
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

include H hh hm in
/-- an edge inside a strip -/
theorem strip_edge {T j B T' j' s i k : ℤ} (b1 : -(m : ℤ) ≤ B) (b2 : B ≤ m) (hk : B = m + 2 * k) (hs : s = 1 ∨ s = -1) (i1 : 1 ≤ i) (i2 : i ≤ (h : ℤ) - 1)
    (h1 : pt T j ∈ strip pt m T' j' s i) (h2 : pt (T + B) (j + 1) ∈ strip pt m T' j' s i) :
    ∃ i', 1 ≤ i' ∧ i' ≤ (h : ℤ) - 1 ∧ ((s = 1 ∧ B = m ∧ strip pt m T' j' s i = strip pt m T j 1 i') ∨
      (s = -1 ∧ B = -m ∧ strip pt m T' j' s i = strip pt m (T + B) (j + 1) (-1) i')) := by
  obtain ⟨hL, hL5, -⟩ := L_big hh hm
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  -- the case where both points are on the first edge
  have first : ∀ (T₀ j₀ i₀ : ℤ), (pt T j = pt T₀ j₀ ∨ pt T j = pt (T₀ + m) (j₀ + s)) → (pt (T + B) (j + 1) = pt T₀ j₀ ∨ pt (T + B) (j + 1) = pt (T₀ + m) (j₀ + s)) →
      (s = 1 ∧ B = m ∧ strip pt m T₀ j₀ s i₀ = strip pt m T j 1 i₀) ∨ (s = -1 ∧ B = -m ∧ strip pt m T₀ j₀ s i₀ = strip pt m (T + B) (j + 1) (-1) i₀) := by
    intro T₀ j₀ i₀ g1 g2
    have w : ∀ {u y u' y' : ℤ}, pt T j = pt (T₀ + u) (j₀ + y) → pt (T + B) (j + 1) = pt (T₀ + u') (j₀ + y') → |u' - u| ≤ m → |y' - y| ≤ 1 → u' = u + B ∧ y' = y + 1 := by
      intro u y u' y' e1 e2 l1 l2
      have e3 := (shift H e1 B 1).symm.trans e2
      rw [abs_le] at l1 l2
      obtain ⟨g1, g2⟩ := small H hh e3 (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega)
      exact ⟨by omega, by omega⟩
    have z : ∀ {S n : ℤ}, pt S n = pt T₀ j₀ → pt S n = pt (T₀ + 0) (j₀ + 0) := fun e => by rw [e, add_zero, add_zero]
    have as1 : |s| ≤ 1 := by rcases hs with rfl | rfl <;> simp
    have am : |(m : ℤ)| ≤ m := by rw [abs_of_nonneg (by omega)]
    rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
    · have := w (z g1) (z g2) (by simp) (by simp); omega
    · have := w (z g1) g2 (by simpa using am) (by simpa using as1)
      left
      have hs1 : s = 1 := by omega
      subst hs1
      exact ⟨rfl, by omega, (strip_shift H g1 _ _).symm⟩
    · have := w g1 (z g2) (by rw [zero_sub, abs_neg]; exact am) (by rw [zero_sub, abs_neg]; exact as1)
      right
      have hs1 : s = -1 := by omega
      subst hs1
      exact ⟨rfl, by omega, (strip_shift H g2 _ _).symm⟩
    · have := w g1 g2 (by simp) (by simp); omega
  have sp : ∃ k' : ℤ, (m : ℤ) - m * s = 2 * k' := by rcases hs with rfl | rfl; exacts [⟨0, by ring⟩, ⟨m, by ring⟩]
  obtain ⟨k', hk'⟩ := sp
  have mem : ∀ {S n : ℤ}, pt S n ∈ strip pt m T' j' s i → ((pt S n = pt T' j' ∨ pt S n = pt (T' + m) (j' + s)) ∧ ∃ q : ℤ, T' - m * j' = S - m * n + 2 * q) ∨
      ((pt S n = pt (T' + (m * i + 1)) (j' + s * i) ∨ pt S n = pt (T' + (m * i + 1) + m) (j' + s * i + s)) ∧ ∃ q : ℤ, T' - m * j' = S - m * n + 2 * q + 1) := by
    intro S n hS
    unfold strip at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    have t1 : (m : ℤ) * i - m * (s * i) = 2 * (k' * i) := by linear_combination i * hk'
    rcases hS with e | e | e | e
    · obtain ⟨q, hq⟩ := par H e
      exact Or.inl ⟨Or.inl e, q, hq⟩
    · obtain ⟨q, hq⟩ := par H e
      exact Or.inl ⟨Or.inr e, q - k', by linear_combination hq - hk'⟩
    · obtain ⟨q, hq⟩ := par H e
      exact Or.inr ⟨Or.inl e, q - k' * i - 1, by linear_combination hq - t1⟩
    · obtain ⟨q, hq⟩ := par H e
      refine Or.inr ⟨Or.inr (by rw [e]; congr 1 <;> ring), q - k' * i - k' - 1, by linear_combination hq - t1 - hk'⟩
  have pp : (T + B) - (m : ℤ) * (j + 1) = T - m * j + 2 * k := by rw [hk]; ring
  rcases mem h1 with ⟨g1, q, hq⟩ | ⟨g1, q, hq⟩ <;> rcases mem h2 with ⟨g2, q', hq'⟩ | ⟨g2, q', hq'⟩
  · exact ⟨i, i1, i2, first T' j' i g1 g2⟩
  · omega
  · omega
  · refine ⟨h - i, by omega, by omega, ?_⟩
    rw [strip_flip H hs]
    exact first _ _ (h - i) g1 g2

end Lat

end FUSSI2

namespace FUSSI2

open F1 F74

/-! ## 5. The two kinds of stars -/

section Cyc

theorem cyc4_q {P : Type} {p0 p1 p2 p3 : P} (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) (i k : ℤ) :
    (if i % 4 = 0 then p0 else if i % 4 = 1 then p1 else if i % 4 = 2 then p2 else p3) = (if k % 4 = 0 then p0 else if k % 4 = 1 then p1 else if k % 4 = 2 then p2 else p3) ↔
      ((4 : ℕ) : ℤ) ∣ i - k := by
  have hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hi with hi | hi | hi | hi <;> rcases hk with hk | hk | hk | hk <;> simp only [hi, hk] <;> norm_num <;>
    first
    | omega
    | (constructor
       · intro h0; first | exact absurd h0 h01 | exact absurd h0 h02 | exact absurd h0 h03 | exact absurd h0 h12 | exact absurd h0 h13 | exact absurd h0 h23 |
           exact absurd h0.symm h01 | exact absurd h0.symm h02 | exact absurd h0.symm h03 | exact absurd h0.symm h12 | exact absurd h0.symm h13 | exact absurd h0.symm h23
       · intro h0; omega)

theorem emod_succ {n : ℤ} (hn : 0 < n) (i : ℤ) : (i % n + 1 < n ∧ (i + 1) % n = i % n + 1) ∨ (i % n + 1 = n ∧ (i + 1) % n = 0) := by
  have h1 := Int.emod_lt_of_pos i hn
  have h0 := Int.emod_nonneg i hn.ne'
  have e : i + 1 = (i % n + 1) + n * (i / n) := by linarith [Int.emod_add_mul_ediv i n]
  rcases lt_or_eq_of_le (show i % n + 1 ≤ n by omega) with h | h
  · left; refine ⟨h, ?_⟩
    rw [e, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) h
  · right; refine ⟨h, ?_⟩
    rw [e, Int.add_mul_emod_self_left, h, Int.emod_self]

end Cyc

section Stars
variable {P : Type} [LinearOrder P] {ρ : P → E4} {h m : ℕ} {pt : ℤ → ℤ → P}
variable (H : Lat h m ρ pt) (hh : 3 ≤ h) (hm : 1 ≤ m)

include H hh in
theorem dis {T j T' j' : ℤ} (h1 : |T' - T| < m * h + 2) (h2 : |j' - j| < 2 * h) (h3 : T' ≠ T ∨ j' ≠ j) : pt T j ≠ pt T' j' := fun e => by
  obtain ⟨g1, g2⟩ := small H hh e h1 h2
  rcases h3 with h3 | h3
  · exact h3 g1
  · exact h3 g2

theorem dt_sq (ψ φ : ℝ) (T j B e e' : ℤ) : dt (ry ψ φ T j) (ry ψ φ (T + B) (j + 1)) (ry ψ φ (T + e) j) (ry ψ φ (T + B + e') (j + 1)) =
    Real.sin ψ * Real.sin ψ * (Real.sin (e * φ) * Real.sin (e' * φ)) := by
  rw [dt_ry, show j + 1 - j = 1 by ring, show j - j = 0 by ring, show T + e - T = e by ring, show T + B + e' - (T + B) = e' by ring]
  simp

include hm in
theorem sin_pos_ang (hh : 3 ≤ h) : 0 < Real.sin (Real.pi / h) ∧ 0 < Real.sin (Real.pi / (m * h + 2)) := by
  have hp := Real.pi_pos
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
  · exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos (by linarith : (0 : ℝ) < m) (by linarith : (0 : ℝ) < h)])

/-! ### The square -/

theorem quad_a (T j B : ℤ) : ({pt T j, pt (T + B) (j + 1), pt (T + 1) j, pt (T + B + 1) (j + 1)} : Finset P) = quad pt T j B := by
  unfold quad; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem quad_b (T j B : ℤ) : ({pt T j, pt (T + B) (j + 1), pt (T + B + 1) (j + 1), pt (T + -1) j} : Finset P) = quad pt (T - 1) j (B + 1) := by
  unfold quad
  rw [show T - 1 + 1 = T by ring, show T - 1 + (B + 1) = T + B by ring, show T - 1 = T + -1 by ring]
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem quad_c (T j B : ℤ) : ({pt T j, pt (T + B) (j + 1), pt (T + -1) j, pt (T + B + -1) (j + 1)} : Finset P) = quad pt (T - 1) j B := by
  unfold quad
  rw [show T - 1 + 1 = T by ring, show T - 1 + B + 1 = T + B by ring, show T - 1 + B = T + B + -1 by ring, show T - 1 = T + -1 by ring]
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem quad_d (T j B : ℤ) : ({pt T j, pt (T + B) (j + 1), pt (T + B + -1) (j + 1), pt (T + 1) j} : Finset P) = quad pt T j (B - 1) := by
  unfold quad
  rw [show T + (B - 1) + 1 = T + B by ring, show T + (B - 1) = T + B + -1 by ring]
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

include H hh hm in
/-- the star of an edge `(T, j) - (T + B, j + 1)` with `|B| < m` has four facets -/
theorem star_sq {T j B k : ℤ} (b1 : -(m : ℤ) < B) (b2 : B < m) (hk : B = m + 2 * k) : Nonempty (Star ρ (Fac pt h m) (pt T j) (pt (T + B) (j + 1))) := by
  obtain ⟨hL, hL5, -⟩ := L_big hh hm
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  obtain ⟨s1, s2⟩ := sin_pos_ang (h := h) hm hh
  have D : ∀ {T j T' j' : ℤ}, |T' - T| < m * h + 2 → |j' - j| < 2 * h → (T' ≠ T ∨ j' ≠ j) → pt T j ≠ pt T' j' := fun h1 h2 h3 => dis H hh h1 h2 h3
  have j0 : ∀ j : ℤ, |j - j| < 2 * (h : ℤ) := fun j => by rw [sub_self, abs_zero]; omega
  have j1 : ∀ j : ℤ, |j + 1 - j| < 2 * (h : ℤ) := fun j => by rw [abs_lt]; constructor <;> omega
  have j2 : ∀ j : ℤ, |j - (j + 1)| < 2 * (h : ℤ) := fun j => by rw [abs_lt]; constructor <;> omega
  let q : ℤ → P := fun i => if i % 4 = 0 then pt (T + 1) j else if i % 4 = 1 then pt (T + B + 1) (j + 1) else if i % 4 = 2 then pt (T + -1) j else pt (T + B + -1) (j + 1)
  have q0 : ∀ i, i % 4 = 0 → q i = pt (T + 1) j ∧ q (i + 1) = pt (T + B + 1) (j + 1) := fun i hi => by
    simp only [q]; rw [show (i + 1) % 4 = 1 by omega, hi]; simp
  have q1 : ∀ i, i % 4 = 1 → q i = pt (T + B + 1) (j + 1) ∧ q (i + 1) = pt (T + -1) j := fun i hi => by
    simp only [q]; rw [show (i + 1) % 4 = 2 by omega, hi]; simp
  have q2 : ∀ i, i % 4 = 2 → q i = pt (T + -1) j ∧ q (i + 1) = pt (T + B + -1) (j + 1) := fun i hi => by
    simp only [q]; rw [show (i + 1) % 4 = 3 by omega, hi]; simp
  have q3 : ∀ i, i % 4 = 3 → q i = pt (T + B + -1) (j + 1) ∧ q (i + 1) = pt (T + 1) j := fun i hi => by
    simp only [q]; rw [show (i + 1) % 4 = 0 by omega, hi]; simp
  have cs : ∀ i : ℤ, i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := fun i => by omega
  refine ⟨⟨4, by norm_num, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i k'
    refine cyc4_q ?_ ?_ ?_ ?_ ?_ ?_ i k'
    · exact D (by rw [abs_lt]; constructor <;> omega) (j1 j) (Or.inr (by omega))
    · exact D (by rw [abs_lt]; constructor <;> omega) (j0 j) (Or.inl (by omega))
    · exact D (by rw [abs_lt]; constructor <;> omega) (j1 j) (Or.inr (by omega))
    · exact D (by rw [abs_lt]; constructor <;> omega) (j2 j) (Or.inr (by omega))
    · exact D (by rw [abs_lt]; constructor <;> omega) (j0 _) (Or.inl (by omega))
    · exact D (by rw [abs_lt]; constructor <;> omega) (j1 j) (Or.inr (by omega))
  · intro i
    rcases cs i with hi | hi | hi | hi
    · rw [(q0 i hi).1]; exact D (by rw [abs_lt]; constructor <;> omega) (j0 j) (Or.inl (by omega))
    · rw [(q1 i hi).1]; exact D (by rw [abs_lt]; constructor <;> omega) (j2 j) (Or.inr (by omega))
    · rw [(q2 i hi).1]; exact D (by rw [abs_lt]; constructor <;> omega) (j0 j) (Or.inl (by omega))
    · rw [(q3 i hi).1]; exact D (by rw [abs_lt]; constructor <;> omega) (j2 j) (Or.inr (by omega))
  · intro i
    rcases cs i with hi | hi | hi | hi
    · rw [(q0 i hi).1]; exact D (by rw [abs_lt]; constructor <;> omega) (j1 j) (Or.inr (by omega))
    · rw [(q1 i hi).1]; exact D (by rw [abs_lt]; constructor <;> omega) (j0 _) (Or.inl (by omega))
    · rw [(q2 i hi).1]; exact D (by rw [abs_lt]; constructor <;> omega) (j1 j) (Or.inr (by omega))
    · rw [(q3 i hi).1]; exact D (by rw [abs_lt]; constructor <;> omega) (j0 _) (Or.inl (by omega))
  · exact D (by rw [abs_lt]; constructor <;> omega) (j1 j) (Or.inr (by omega))
  · intro i
    rcases cs i with hi | hi | hi | hi
    · rw [(q0 i hi).1, (q0 i hi).2, quad_a]; exact Or.inl ⟨_, _, _, by omega, by omega, rfl⟩
    · rw [(q1 i hi).1, (q1 i hi).2, quad_b]; exact Or.inl ⟨_, _, _, by omega, by omega, rfl⟩
    · rw [(q2 i hi).1, (q2 i hi).2, quad_c]; exact Or.inl ⟨_, _, _, by omega, by omega, rfl⟩
    · rw [(q3 i hi).1, (q3 i hi).2, quad_d]; exact Or.inl ⟨_, _, _, by omega, by omega, rfl⟩
  · rintro c (⟨T', j', B', c1, c2, rfl⟩ | ⟨T', j', s, i, hs, i1, i2, rfl⟩) ha hb
    · obtain ⟨x, x', hx, hx', -, -, e⟩ := quad_edge H hh hm b1.le b2.le c1 c2 ha hb
      rw [e]
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
      · refine ⟨0, ?_⟩; rw [(q0 0 rfl).1, (q0 0 rfl).2, quad_a]; congr 1 <;> ring
      · refine ⟨3, ?_⟩; rw [(q3 3 rfl).1, (q3 3 rfl).2, quad_d]; congr 1 <;> ring
      · refine ⟨1, ?_⟩; rw [(q1 1 rfl).1, (q1 1 rfl).2, quad_b]; congr 1 <;> ring
      · refine ⟨2, ?_⟩; rw [(q2 2 rfl).1, (q2 2 rfl).2, quad_c]; congr 1 <;> ring
    · obtain ⟨i', -, -, h0 | h0⟩ := strip_edge H hh hm b1.le b2.le hk hs i1 i2 ha hb <;> omega
  · intro i
    have n1 : ∀ x : ℝ, Real.sin (((-1 : ℤ) : ℝ) * x) = -Real.sin x := fun x => by push_cast; rw [neg_one_mul, Real.sin_neg]
    have n2 : ∀ x : ℝ, Real.sin (((1 : ℤ) : ℝ) * x) = Real.sin x := fun x => by push_cast; rw [one_mul]
    have p := mul_pos (mul_pos s1 s1) (mul_pos s2 s2)
    rcases cs i with hi | hi | hi | hi
    · rw [(q0 i hi).1, (q0 i hi).2, H.ray, H.ray, H.ray, H.ray, dt_sq, n2]; exact p
    · rw [(q1 i hi).1, (q1 i hi).2, H.ray, H.ray, H.ray, H.ray, dt_swap, dt_sq, n2, n1]; linarith
    · rw [(q2 i hi).1, (q2 i hi).2, H.ray, H.ray, H.ray, H.ray, dt_sq, n1]; linarith
    · rw [(q3 i hi).1, (q3 i hi).2, H.ray, H.ray, H.ray, H.ray, dt_swap, dt_sq, n2, n1]; linarith

/-! ### The polygon with `h + 2` sides -/

/-- the point number `k` of the polygon -/
def gp (pt : ℤ → ℤ → P) (m : ℕ) (T j s k : ℤ) : P := pt (T + (m * k + 1)) (j + s * k)

include H in
theorem gp_h {s : ℤ} (hs : s = 1 ∨ s = -1) (T j : ℤ) : gp pt m T j s h = pt (T + -1) j ∧ gp pt m T j s (h + 1) = pt (T + m + -1) (j + s) := by
  unfold gp
  have e1 : pt (T + (m * h + 1)) (j + s * h) = pt (T + -1) j := by
    refine ((H.eq _ _ _ _).2 ?_).symm
    rcases hs with rfl | rfl
    · exact ⟨1, 0, by ring, by ring⟩
    · exact ⟨1, -1, by ring, by ring⟩
  refine ⟨e1, ?_⟩
  have := shift H e1 m s
  rw [show T + (m * h + 1) + m = T + (m * (h + 1) + 1) by ring, show j + s * h + s = j + s * (h + 1) by ring, show T + -1 + (m : ℤ) = T + m + -1 by ring] at this
  exact this

include H in
/-- the three facets of the polygon that are quads -/
theorem gon_quad {s : ℤ} (hs : s = 1 ∨ s = -1) (T j : ℤ) :
    (s = 1 → ({pt T j, pt (T + m) (j + s), gp pt m T j s 0, gp pt m T j s 1} : Finset P) = quad pt T j m ∧
      ({pt T j, pt (T + m) (j + s), gp pt m T j s h, gp pt m T j s (h + 1)} : Finset P) = quad pt (T - 1) j m ∧
      ({pt T j, pt (T + m) (j + s), gp pt m T j s (h + 1), gp pt m T j s 0} : Finset P) = quad pt T j (m - 1)) ∧
    (s = -1 → ({pt T j, pt (T + m) (j + s), gp pt m T j s 0, gp pt m T j s 1} : Finset P) = quad pt (T + m) (j - 1) (-m) ∧
      ({pt T j, pt (T + m) (j + s), gp pt m T j s h, gp pt m T j s (h + 1)} : Finset P) = quad pt (T + m - 1) (j - 1) (-m) ∧
      ({pt T j, pt (T + m) (j + s), gp pt m T j s (h + 1), gp pt m T j s 0} : Finset P) = quad pt (T + m - 1) (j - 1) (-m + 1)) := by
  obtain ⟨e1, e2⟩ := gp_h H hs T j
  have e3 : gp pt m T j s 0 = pt (T + 1) j := by unfold gp; congr 1 <;> ring
  have e4 : gp pt m T j s 1 = pt (T + m + 1) (j + s) := by unfold gp; congr 1 <;> ring
  rw [e1, e2, e3, e4]
  constructor
  · rintro rfl
    exact ⟨quad_a _ _ _, quad_c _ _ _, quad_d _ _ _⟩
  · rintro rfl
    unfold quad
    rw [show j - 1 + 1 = j by ring, show T + m + -(m : ℤ) = T by ring, show T + m - 1 + 1 = T + m by ring, show T + m - 1 + -(m : ℤ) = T + -1 by ring,
      show T + m - 1 + (-(m : ℤ) + 1) = T by ring, show T + -1 + 1 = T by ring, show j + -1 = j - 1 by ring, show T + m + -1 = T + m - 1 by ring]
    refine ⟨?_, ?_, ?_⟩ <;> ext t <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

include H hh hm in
theorem gp_inj {T j s i k : ℤ} (hs : s = 1 ∨ s = -1) (i0 : 0 ≤ i) (i1 : i < h + 2) (k0 : 0 ≤ k) (k1 : k < h + 2) (e : gp pt m T j s i = gp pt m T j s k) : i = k := by
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨a, b, e1, e2⟩ := (H.eq _ _ _ _).1 e
  have f1 : (m : ℤ) * (k - i) = a * (m * h + 2) := by linear_combination e1
  have f2 : s * (k - i) = h * (a + 2 * b) := by linear_combination e2
  obtain ⟨c, hc⟩ : ∃ c : ℤ, k - i = h * c := by
    rcases hs with rfl | rfl
    · exact ⟨a + 2 * b, by linarith⟩
    · exact ⟨-(a + 2 * b), by linarith⟩
  have c1 : c < 2 := by nlinarith
  have c2 : -2 < c := by nlinarith
  rw [hc] at f1
  have hX : (3 : ℤ) ≤ m * h := by nlinarith
  have hc' : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl | rfl
  · exfalso
    rcases le_or_gt 0 a with ha | ha
    · nlinarith [mul_nonneg ha (by linarith : (0 : ℤ) ≤ m * h + 2)]
    · nlinarith
  · omega
  · exfalso
    rcases le_or_gt a 0 with ha | ha
    · nlinarith
    · nlinarith

theorem sin_s {s : ℤ} (hs : s = 1 ∨ s = -1) (k : ℤ) (x : ℝ) : Real.sin (((s * k : ℤ) : ℝ) * x) = s * Real.sin (k * x) ∧ (s : ℝ) * s = 1 := by
  rcases hs with rfl | rfl
  · simp
  · refine ⟨?_, by norm_num⟩
    push_cast; rw [show (-1 : ℝ) * k * x = -(k * x) by ring, Real.sin_neg]; ring

include H hh hm in
/-- the determinants along the polygon are positive -/
theorem gon_pos {s : ℤ} (hs : s = 1 ∨ s = -1) (T j : ℤ) :
    (∀ k : ℤ, 0 ≤ k → k ≤ h → 0 < dt (ρ (pt T j)) (ρ (pt (T + m) (j + s))) (ρ (gp pt m T j s k)) (ρ (gp pt m T j s (k + 1)))) ∧
    0 < dt (ρ (pt T j)) (ρ (pt (T + m) (j + s))) (ρ (gp pt m T j s (h + 1))) (ρ (gp pt m T j s 0)) := by
  obtain ⟨s1, s2⟩ := sin_pos_ang (h := h) hm hh
  have hss := (sin_s hs 1 0).2
  constructor
  · intro k k0 k1
    unfold gp
    rw [H.ray, H.ray, H.ray, H.ray, dt_ry, show j + s - j = s * 1 by ring, show j + s * (k + 1) - (j + s * k) = s * 1 by ring, show j + s * k - j = s * k by ring,
      show j + s * (k + 1) - (j + s) = s * k by ring, show T + (m * k + 1) - T = m * k + 1 by ring, show T + (m * (k + 1) + 1) - (T + m) = m * k + 1 by ring,
      show T + m - T = m by ring, show T + (m * (k + 1) + 1) - (T + (m * k + 1)) = m by ring, (sin_s hs 1 _).1, (sin_s hs k _).1]
    have h1 := sign2_sq hh hm k0 k1
    push_cast at h1 ⊢
    rw [one_mul]
    refine h1.trans_eq ?_
    linear_combination (Real.sin (k * (Real.pi / h)) * Real.sin (k * (Real.pi / h)) * (Real.sin (m * (Real.pi / (m * h + 2))) * Real.sin (m * (Real.pi / (m * h + 2)))) -
      Real.sin (Real.pi / h) * Real.sin (Real.pi / h) * (Real.sin ((m * k + 1) * (Real.pi / (m * h + 2))) * Real.sin ((m * k + 1) * (Real.pi / (m * h + 2))))) * hss
  · rw [(gp_h H hs T j).2, show gp pt m T j s 0 = pt (T + 1) j by unfold gp; congr 1 <;> ring]
    rw [H.ray, H.ray, H.ray, H.ray, dt_ry, show j + s - j = s * 1 by ring, show j - (j + s) = s * (-1) by ring, show T + m + -1 - T = m - 1 by ring, show T + 1 - (T + m) = 1 - m by ring,
      show T + m - T = m by ring, show T + 1 - (T + m + -1) = 2 - m by ring, (sin_s hs 1 _).1, (sin_s hs (-1) _).1]
    set φ := Real.pi / ((m : ℝ) * h + 2)
    push_cast
    have p := mul_pos (mul_pos s1 s1) (mul_pos s2 s2)
    refine p.trans_eq ?_
    rw [show ((1 : ℝ) - m) * φ = φ - m * φ by ring, show ((m : ℝ) - 1) * φ = m * φ - φ by ring, show ((2 : ℝ) - m) * φ = φ + φ - m * φ by ring, one_mul, neg_one_mul, Real.sin_neg,
      Real.sin_sub, Real.sin_sub, Real.sin_sub, Real.sin_add, Real.cos_add]
    have e1 := Real.sin_sq_add_cos_sq φ
    have e2 := Real.sin_sq_add_cos_sq (m * φ)
    generalize Real.sin φ = x at *
    generalize Real.cos φ = y at *
    generalize Real.sin (m * φ) = u at *
    generalize Real.cos (m * φ) = v at *
    generalize Real.sin (Real.pi / h) = w at *
    linear_combination (-(w * w * x * x) * s * s) * e2 - (w * w * x * x) * hss

end Stars

end FUSSI2

namespace FUSSI2

open F1 F74

/-! ## 6. Each edge has a star; the ridges -/

section Edge
variable {P : Type} [LinearOrder P] {ρ : P → E4} {h m : ℕ} {pt : ℤ → ℤ → P}
variable (H : Lat h m ρ pt) (hh : 3 ≤ h) (hm : 1 ≤ m)

include H in
theorem gon_fac {s : ℤ} (hs : s = 1 ∨ s = -1) (T j : ℤ) (hm : 1 ≤ m) : (∀ k : ℤ, 0 ≤ k → k ≤ h → Fac pt h m {pt T j, pt (T + m) (j + s), gp pt m T j s k, gp pt m T j s (k + 1)}) ∧
    Fac pt h m {pt T j, pt (T + m) (j + s), gp pt m T j s (h + 1), gp pt m T j s 0} := by
  obtain ⟨q1, q2⟩ := gon_quad H hs T j
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  constructor
  · intro k k0 k1
    rcases eq_or_lt_of_le k0 with rfl | k0
    · rcases hs with hs | hs
      · rw [zero_add, (q1 hs).1]; exact Or.inl ⟨_, _, _, by omega, by omega, rfl⟩
      · rw [zero_add, (q2 hs).1]; exact Or.inl ⟨_, _, _, by omega, by omega, rfl⟩
    · rcases eq_or_lt_of_le k1 with rfl | k1
      · rcases hs with hs | hs
        · rw [(q1 hs).2.1]; exact Or.inl ⟨_, _, _, by omega, by omega, rfl⟩
        · rw [(q2 hs).2.1]; exact Or.inl ⟨_, _, _, by omega, by omega, rfl⟩
      · exact Or.inr ⟨T, j, s, k, hs, by omega, by omega, rfl⟩
  · rcases hs with hs | hs
    · rw [(q1 hs).2.2]; exact Or.inl ⟨_, _, _, by omega, by omega, rfl⟩
    · rw [(q2 hs).2.2]; exact Or.inl ⟨_, _, _, by omega, by omega, rfl⟩

include H hh hm in
/-- the star of an edge in the direction `(m, ±1)` has `h + 2` facets -/
theorem star_gon {s : ℤ} (hs : s = 1 ∨ s = -1) (T j : ℤ) : Nonempty (Star ρ (Fac pt h m) (pt T j) (pt (T + m) (j + s))) := by
  obtain ⟨hL, hL5, -⟩ := L_big hh hm
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨f1, f2⟩ := gon_fac H hs T j hm
  obtain ⟨p1, p2⟩ := gon_pos H hh hm hs T j
  obtain ⟨g1, g2⟩ := gon_quad H hs T j
  have hn : (0 : ℤ) < h + 2 := by omega
  have r0 : ∀ i : ℤ, 0 ≤ i % ((h : ℤ) + 2) := fun i => Int.emod_nonneg _ hn.ne'
  have r1 : ∀ i : ℤ, i % ((h : ℤ) + 2) < h + 2 := fun i => Int.emod_lt_of_pos _ hn
  have small_mod : ∀ k : ℤ, 0 ≤ k → k < (h : ℤ) + 2 → k % ((h : ℤ) + 2) = k := fun k a b => Int.emod_eq_of_lt a b
  have msk : ∃ k' : ℤ, (m : ℤ) * s - m = 2 * k' := by rcases hs with rfl | rfl; exacts [⟨0, by ring⟩, ⟨-m, by ring⟩]
  obtain ⟨k', hk'⟩ := msk
  have get : ∀ k : ℤ, 0 ≤ k → k ≤ h → ∃ i : ℤ, ({pt T j, pt (T + m) (j + s), gp pt m T j s k, gp pt m T j s (k + 1)} : Finset P) =
      {pt T j, pt (T + m) (j + s), gp pt m T j s (i % ((h : ℤ) + 2)), gp pt m T j s ((i + 1) % ((h : ℤ) + 2))} := fun k a b =>
    ⟨k, by rw [small_mod k a (by omega), small_mod (k + 1) (by omega) (by omega)]⟩
  have get2 : ∃ i : ℤ, ({pt T j, pt (T + m) (j + s), gp pt m T j s (h + 1), gp pt m T j s 0} : Finset P) =
      {pt T j, pt (T + m) (j + s), gp pt m T j s (i % ((h : ℤ) + 2)), gp pt m T j s ((i + 1) % ((h : ℤ) + 2))} :=
    ⟨h + 1, by rw [small_mod (h + 1) (by omega) (by omega), show (h : ℤ) + 1 + 1 = h + 2 by ring, Int.emod_self]⟩
  refine ⟨⟨h + 2, by omega, fun i => gp pt m T j s (i % ((h : ℤ) + 2)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i k
    rw [show ((h + 2 : ℕ) : ℤ) = (h : ℤ) + 2 by push_cast; ring, Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact ⟨fun e => gp_inj H hh hm hs (r0 i) (r1 i) (r0 k) (r1 k) e, fun e => by simp only [e]⟩
  · intro i
    refine (ne_par H (-(k' * (i % ((h : ℤ) + 2)))) ?_).symm
    linear_combination (-(i % ((h : ℤ) + 2))) * hk'
  · intro i
    refine (ne_par H (-(k' * (i % ((h : ℤ) + 2) - 1))) ?_).symm
    linear_combination (-(i % ((h : ℤ) + 2) - 1)) * hk'
  · refine dis H hh (by rw [abs_lt]; constructor <;> omega) ?_ (Or.inl (by omega))
    rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> omega
  · intro i
    rcases emod_succ hn i with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b]; exact f1 _ (r0 i) (by omega)
    · rw [b, show i % ((h : ℤ) + 2) = h + 1 by omega]; exact f2
  · rintro c (⟨T', j', B', c1, c2, rfl⟩ | ⟨T', j', s', i, hs', i1, i2, rfl⟩) ha hb
    · rcases hs with hs | hs
      · have hb' := hb
        rw [hs] at hb'
        obtain ⟨x, x', hx, hx', l1, l2, e⟩ := quad_edge H hh hm (by omega) (le_refl (m : ℤ)) c1 c2 ha hb'
        rw [e]
        rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
        · obtain ⟨i, hi⟩ := get 0 le_rfl (by omega)
          exact ⟨i, by rw [← hi, zero_add, (g1 hs).1]; congr 1 <;> ring⟩
        · obtain ⟨i, hi⟩ := get2
          exact ⟨i, by rw [← hi, (g1 hs).2.2]; congr 1 <;> ring⟩
        · omega
        · obtain ⟨i, hi⟩ := get h (by omega) le_rfl
          exact ⟨i, by rw [← hi, (g1 hs).2.1]; congr 1 <;> ring⟩
      · have hb' := hb
        rw [hs, show j + -1 = j - 1 by ring] at hb'
        have ha' := ha
        rw [show pt T j = pt (T + m + -(m : ℤ)) (j - 1 + 1) by congr 1 <;> ring] at ha'
        obtain ⟨x, x', hx, hx', l1, l2, e⟩ := quad_edge H hh hm (le_refl (-(m : ℤ))) (by omega) c1 c2 hb' ha'
        rw [e]
        rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
        · obtain ⟨i, hi⟩ := get 0 le_rfl (by omega)
          exact ⟨i, by rw [← hi, zero_add, (g2 hs).1]; congr 1 <;> ring⟩
        · omega
        · obtain ⟨i, hi⟩ := get2
          exact ⟨i, by rw [← hi, (g2 hs).2.2]; congr 1 <;> ring⟩
        · obtain ⟨i, hi⟩ := get h (by omega) le_rfl
          exact ⟨i, by rw [← hi, (g2 hs).2.1]; congr 1 <;> ring⟩
    · rcases hs with hs | hs
      · have hb' := hb
        rw [hs] at hb'
        obtain ⟨i', j1, j2, ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩⟩ := strip_edge H hh hm (by omega) (le_refl (m : ℤ)) (k := 0) (by ring) hs' i1 i2 ha hb'
        · obtain ⟨i, hi⟩ := get i' (by omega) (by omega)
          exact ⟨i, by rw [← hi, e3, hs]; rfl⟩
        · omega
      · have hb' := hb
        rw [hs, show j + -1 = j - 1 by ring] at hb'
        have ha' := ha
        rw [show pt T j = pt (T + m + -(m : ℤ)) (j - 1 + 1) by congr 1 <;> ring] at ha'
        obtain ⟨i', j1, j2, ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩⟩ := strip_edge H hh hm (le_refl (-(m : ℤ))) (by omega) (k := -m) (by ring) hs' i1 i2 hb' ha'
        · omega
        · obtain ⟨i, hi⟩ := get i' (by omega) (by omega)
          exact ⟨i, by rw [← hi, e3, hs, show T + m + -(m : ℤ) = T by ring, show j - 1 + 1 = j by ring]; rfl⟩
  · intro i
    rcases emod_succ hn i with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b]; exact p1 _ (r0 i) (by omega)
    · rw [b, show i % ((h : ℤ) + 2) = h + 1 by omega]; exact p2

/-- one of the two orders of an edge has a star -/
def Good (ρ : P → E4) (F : Finset P → Prop) (a b : P) : Prop := Nonempty (Star ρ F a b) ∨ Nonempty (Star ρ F b a)

include H hh hm in
theorem good_edge {T j B k : ℤ} (b1 : -(m : ℤ) ≤ B) (b2 : B ≤ m) (hk : B = m + 2 * k) : Good ρ (Fac pt h m) (pt T j) (pt (T + B) (j + 1)) := by
  rcases eq_or_lt_of_le b1 with e | b1
  · right
    have := star_gon H hh hm (s := -1) (Or.inr rfl) (T + B) (j + 1)
    rwa [show T + B + (m : ℤ) = T by omega, show j + 1 + -1 = j by ring] at this
  · rcases eq_or_lt_of_le b2 with rfl | b2
    · exact Or.inl (star_gon H hh hm (Or.inl rfl) T j)
    · exact Or.inl (star_sq H hh hm b1 b2 hk)

include H hh hm in
/-- each point of a facet is outside of an edge of the facet that has a star -/
theorem opp_edge {c : Finset P} (hc : Fac pt h m c) {x : P} (hx : x ∈ c) : ∃ a b, a ∈ c ∧ b ∈ c ∧ x ≠ a ∧ x ≠ b ∧ Good ρ (Fac pt h m) a b := by
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  rcases hc with ⟨T, j, B, b1, b2, rfl⟩ | ⟨T, j, s, i, hs, i1, i2, rfl⟩
  · obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, B = m + 2 * k ∨ B = m + 2 * k + 1 := ⟨(B - m) / 2, by omega⟩
    · have g1 := good_edge H hh hm (T := T) (j := j) b1 b2 hk
      have g2 := good_edge H hh hm (T := T + 1) (j := j) b1 b2 hk
      have e : pt (T + 1 + B) (j + 1) = pt (T + B + 1) (j + 1) := by congr 1; ring
      rw [e] at g2
      have n1 : pt T j ≠ pt (T + 1) j := ne_par H 0 (by ring)
      have n2 : pt T j ≠ pt (T + B + 1) (j + 1) := ne_par H k (by rw [hk]; ring)
      have n3 : pt (T + B) (j + 1) ≠ pt (T + 1) j := ne_par H (-k) (by rw [hk]; ring)
      have n4 : pt (T + B) (j + 1) ≠ pt (T + B + 1) (j + 1) := ne_par H 0 (by ring)
      unfold quad at hx ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨_, _, by simp, by simp, n1, n2, g2⟩
      · exact ⟨_, _, by simp, by simp, n1.symm, n3.symm, g1⟩
      · exact ⟨_, _, by simp, by simp, n3, n4, g2⟩
      · exact ⟨_, _, by simp, by simp, n2.symm, n4.symm, g1⟩
    · have g1 := good_edge H hh hm (T := T) (j := j) (B := B + 1) (k := k + 1) (by omega) (by omega) (by omega)
      have g2 := good_edge H hh hm (T := T + 1) (j := j) (B := B - 1) (k := k) (by omega) (by omega) (by omega)
      have e : pt (T + 1 + (B - 1)) (j + 1) = pt (T + B) (j + 1) := by congr 1; ring
      rw [e] at g2
      rw [← add_assoc] at g1
      have n1 : pt T j ≠ pt (T + 1) j := ne_par H 0 (by ring)
      have n2 : pt T j ≠ pt (T + B) (j + 1) := ne_par H k (by rw [hk]; ring)
      have n3 : pt (T + B + 1) (j + 1) ≠ pt (T + 1) j := ne_par H (-k - 1) (by rw [hk]; ring)
      have n4 : pt (T + B) (j + 1) ≠ pt (T + B + 1) (j + 1) := ne_par H 0 (by ring)
      unfold quad at hx ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨_, _, by simp, by simp, n1, n2, g2⟩
      · exact ⟨_, _, by simp, by simp, n1.symm, n3.symm, g1⟩
      · exact ⟨_, _, by simp, by simp, n2.symm, n4, g1⟩
      · exact ⟨_, _, by simp, by simp, n3, n4.symm, g2⟩
  · have g : ∀ T j, Good ρ (Fac pt h m) (pt T j) (pt (T + m) (j + s)) := fun T j => Or.inl (star_gon H hh hm hs T j)
    have g1 := g T j
    have g2 := g (T + (m * i + 1)) (j + s * i)
    have e : pt (T + (m * i + 1) + m) (j + s * i + s) = pt (T + (m * (i + 1) + 1)) (j + s * (i + 1)) := by congr 1 <;> ring
    rw [e] at g2
    have msk : ∃ k' : ℤ, (m : ℤ) - m * s = 2 * k' := by rcases hs with rfl | rfl; exacts [⟨0, by ring⟩, ⟨m, by ring⟩]
    obtain ⟨k', hk'⟩ := msk
    have n1 : pt T j ≠ pt (T + (m * i + 1)) (j + s * i) := ne_par H (k' * i) (by linear_combination i * hk')
    have n2 : pt T j ≠ pt (T + (m * (i + 1) + 1)) (j + s * (i + 1)) := ne_par H (k' * (i + 1)) (by linear_combination (i + 1) * hk')
    have n3 : pt (T + m) (j + s) ≠ pt (T + (m * i + 1)) (j + s * i) := ne_par H (k' * (i - 1)) (by linear_combination (i - 1) * hk')
    have n4 : pt (T + m) (j + s) ≠ pt (T + (m * (i + 1) + 1)) (j + s * (i + 1)) := ne_par H (k' * i) (by linear_combination i * hk')
    unfold strip at hx ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨_, _, by simp, by simp, n1, n2, g2⟩
    · exact ⟨_, _, by simp, by simp, n3, n4, g2⟩
    · exact ⟨_, _, by simp, by simp, n1.symm, n3.symm, g1⟩
    · exact ⟨_, _, by simp, by simp, n2.symm, n4.symm, g1⟩

end Edge

end FUSSI2

namespace FUSSI2

open F1 F74

/-! ## 7. The generic point -/

section Pt
variable {P : Type} [LinearOrder P] {ρ : P → E4} {h m : ℕ} {pt : ℤ → ℤ → P}
variable (H : Lat h m ρ pt) (hh : 3 ≤ h) (hm : 1 ≤ m)

/-- the determinant of a `2 × 2` matrix, and its four term expansion on rank one tensors -/
def QQ (z : E4) : ℝ := z.1.1 * z.2.2 - z.1.2 * z.2.1

theorem QQ_four (ψ φ l₀ l₁ l₂ l₃ : ℝ) (T₀ j₀ T₁ j₁ T₂ j₂ T₃ j₃ : ℤ) :
    QQ (l₀ • ry ψ φ T₀ j₀ + l₁ • ry ψ φ T₁ j₁ + l₂ • ry ψ φ T₂ j₂ + l₃ • ry ψ φ T₃ j₃) =
      l₀ * l₁ * (Real.sin (((j₁ - j₀ : ℤ) : ℝ) * ψ) * Real.sin (((T₁ - T₀ : ℤ) : ℝ) * φ)) + l₀ * l₂ * (Real.sin (((j₂ - j₀ : ℤ) : ℝ) * ψ) * Real.sin (((T₂ - T₀ : ℤ) : ℝ) * φ)) +
      l₀ * l₃ * (Real.sin (((j₃ - j₀ : ℤ) : ℝ) * ψ) * Real.sin (((T₃ - T₀ : ℤ) : ℝ) * φ)) + l₁ * l₂ * (Real.sin (((j₂ - j₁ : ℤ) : ℝ) * ψ) * Real.sin (((T₂ - T₁ : ℤ) : ℝ) * φ)) +
      l₁ * l₃ * (Real.sin (((j₃ - j₁ : ℤ) : ℝ) * ψ) * Real.sin (((T₃ - T₁ : ℤ) : ℝ) * φ)) + l₂ * l₃ * (Real.sin (((j₃ - j₂ : ℤ) : ℝ) * ψ) * Real.sin (((T₃ - T₂ : ℤ) : ℝ) * φ)) := by
  have hs : ∀ (a b : ℤ) (t : ℝ), Real.sin (((a - b : ℤ) : ℝ) * t) = Real.sin (a * t) * Real.cos (b * t) - Real.cos (a * t) * Real.sin (b * t) := by
    intro a b t; rw [Int.cast_sub, sub_mul, Real.sin_sub]
  simp only [hs]
  unfold QQ ry
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- contraction with the line `n` -/
noncomputable def KK (ψ : ℝ) (n : ℤ) : E4 →ₗ[ℝ] ℝ where
  toFun z := Real.cos (n * ψ) * z.2.2 - Real.sin (n * ψ) * z.2.1
  map_add' x y := by simp only [Prod.snd_add, Prod.fst_add]; ring
  map_smul' r x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

theorem KK_ry (ψ φ : ℝ) (n T j : ℤ) : KK ψ n (ry ψ φ T j) = Real.sin (((j - n : ℤ) : ℝ) * ψ) * Real.sin (T * φ) := by
  rw [Int.cast_sub, sub_mul, Real.sin_sub]
  change Real.cos (n * ψ) * (Real.sin (j * ψ) * Real.sin (T * φ)) - Real.sin (n * ψ) * (Real.cos (j * ψ) * Real.sin (T * φ)) = _
  ring

/-- the generic point `(e_0 + e_1) ⊗ (1 + ζ)` -/
noncomputable def gen (ψ φ : ℝ) : E4 := ry ψ φ 0 0 + ry ψ φ 1 0 + ry ψ φ 0 1 + ry ψ φ 1 1

theorem gen_QQ (ψ φ : ℝ) : QQ (gen ψ φ) = 0 := by
  have := QQ_four ψ φ 1 1 1 1 0 0 1 0 0 1 1 1
  simp only [one_smul] at this
  unfold gen
  rw [this]
  norm_num

include hm in
theorem gen_KK (hh : 3 ≤ h) (n : ℤ) : KK (Real.pi / h) n (gen (Real.pi / h) (Real.pi / (m * h + 2))) ≠ 0 := by
  obtain ⟨s1, s2⟩ := sin_pos_ang (h := h) hm hh
  have hp := Real.pi_pos
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  intro e
  unfold gen at e
  rw [map_add, map_add, map_add, KK_ry, KK_ry, KK_ry, KK_ry] at e
  simp only [Int.cast_zero, zero_mul, Real.sin_zero, mul_zero, zero_add, add_zero, Int.cast_one, one_mul] at e
  rw [← add_mul] at e
  have e1 := (mul_eq_zero.1 e).resolve_right s2.ne'
  set ψ := Real.pi / (h : ℝ) with hψ
  have hψ0 : 0 < ψ := by positivity
  have hψ3 : ψ ≤ Real.pi / 3 := by rw [hψ]; exact div_le_div_of_nonneg_left hp.le (by norm_num) hh'
  have e2 : Real.sin (((0 - n : ℤ) : ℝ) * ψ) + Real.sin (((1 - n : ℤ) : ℝ) * ψ) = 2 * Real.sin ((1 / 2 - n) * ψ) * Real.cos (ψ / 2) := by
    rw [show ((0 - n : ℤ) : ℝ) * ψ = (1 / 2 - n) * ψ - ψ / 2 by push_cast; ring, show ((1 - n : ℤ) : ℝ) * ψ = (1 / 2 - n) * ψ + ψ / 2 by push_cast; ring, Real.sin_sub, Real.sin_add]; ring
  rw [e2] at e1
  have c0 : 0 < Real.cos (ψ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e3 := (mul_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right c0.ne')).resolve_left two_ne_zero
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 e3
  have e4 : (2 * k * h : ℝ) = 1 - 2 * n := by
    have : (k : ℝ) * Real.pi = (1 / 2 - n) * Real.pi / h := by rw [hk, hψ]; ring
    rw [eq_div_iff (by positivity)] at this
    have h2 : Real.pi * (2 * k * h - (1 - 2 * n)) = 0 := by linear_combination 2 * this
    linarith [(mul_eq_zero.1 h2).resolve_left hp.ne']
  have e5 : 2 * (k * (h : ℤ)) = 1 - 2 * n := by
    have h5 : ((2 * (k * (h : ℤ)) : ℤ) : ℝ) = ((1 - 2 * n : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h5
  omega

theorem sin_nn {N : ℕ} (hN : 0 < N) {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ N) : 0 ≤ Real.sin (x * (Real.pi / N)) := by
  have hp := Real.pi_pos
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have h0' : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have h1' : (x : ℝ) ≤ N := by exact_mod_cast h1
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  calc x * (Real.pi / N) ≤ N * (Real.pi / N) := mul_le_mul_of_nonneg_right h1' (by positivity)
    _ = Real.pi := by field_simp

theorem sin_po {N : ℕ} {x : ℤ} (h0 : 0 < x) (h1 : x < N) : 0 < Real.sin (x * (Real.pi / N)) := by
  have hp := Real.pi_pos
  have h0' : (0 : ℝ) < x := by exact_mod_cast h0
  have h1' : (x : ℝ) < N := by exact_mod_cast h1
  have : (0 : ℝ) < N := h0'.trans h1'
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc x * (Real.pi / N) < N * (Real.pi / N) := mul_lt_mul_of_pos_right h1' (by positivity)
    _ = Real.pi := by field_simp

include hh hm in
/-- the generic point is in no cone of a strip -/
theorem gen_strip {T j s i : ℤ} (hs : s = 1 ∨ s = -1) (i1 : 1 ≤ i) (i2 : i ≤ (h : ℤ) - 1) {l₀ l₁ l₂ l₃ : ℝ} (n0 : 0 ≤ l₀) (n1 : 0 ≤ l₁) (n2 : 0 ≤ l₂) (n3 : 0 ≤ l₃) :
    gen (Real.pi / h) (Real.pi / (m * h + 2)) ≠ l₀ • ry (Real.pi / h) (Real.pi / (m * h + 2)) T j + l₁ • ry (Real.pi / h) (Real.pi / (m * h + 2)) (T + m) (j + s) +
      l₂ • ry (Real.pi / h) (Real.pi / (m * h + 2)) (T + (m * i + 1)) (j + s * i) + l₃ • ry (Real.pi / h) (Real.pi / (m * h + 2)) (T + (m * (i + 1) + 1)) (j + s * (i + 1)) := by
  intro e
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have kk := fun n => gen_KK (h := h) hm hh n
  have q0 := gen_QQ (Real.pi / h) (Real.pi / (m * h + 2))
  rw [e] at q0 kk
  have hcast : ((m : ℝ) * h + 2) = ((m * h + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at q0 kk
  rw [QQ_four, show j + s - j = s * 1 by ring, show j + s * i - j = s * i by ring, show j + s * (i + 1) - j = s * (i + 1) by ring, show j + s * i - (j + s) = s * (i - 1) by ring,
    show j + s * (i + 1) - (j + s) = s * i by ring, show j + s * (i + 1) - (j + s * i) = s * 1 by ring, show T + m - T = m by ring, show T + (m * i + 1) - T = m * i + 1 by ring,
    show T + (m * (i + 1) + 1) - T = m * (i + 1) + 1 by ring, show T + (m * i + 1) - (T + m) = m * (i - 1) + 1 by ring, show T + (m * (i + 1) + 1) - (T + m) = m * i + 1 by ring,
    show T + (m * (i + 1) + 1) - (T + (m * i + 1)) = m by ring, (sin_s hs 1 _).1, (sin_s hs i _).1, (sin_s hs (i + 1) _).1, (sin_s hs (i - 1) _).1] at q0
  have hss := (sin_s hs 1 0).2
  have hh0 : 0 < h := by omega
  have a1 := sin_po (N := h) (x := 1) (by omega) (by omega)
  have a2 := sin_po (N := h) (x := i) (by omega) (by omega)
  have a3 := sin_nn (N := h) (x := i + 1) hh0 (by omega) (by omega)
  have a4 := sin_nn (N := h) (x := i - 1) hh0 (by omega) (by omega)
  have b1 := sin_po (N := m * h + 2) (x := m) (by omega) (by push_cast; nlinarith)
  have b2 := sin_po (N := m * h + 2) (x := m * i + 1) (by nlinarith) (by push_cast; nlinarith)
  have b3 := sin_po (N := m * h + 2) (x := m * (i + 1) + 1) (by nlinarith) (by push_cast; nlinarith)
  have b4 := sin_po (N := m * h + 2) (x := m * (i - 1) + 1) (by nlinarith) (by push_cast; nlinarith)
  have K : ∀ (n T' j' : ℤ), KK (Real.pi / h) n (ry (Real.pi / h) (Real.pi / ((m * h + 2 : ℕ) : ℝ)) T' j') = Real.sin (((j' - n : ℤ) : ℝ) * (Real.pi / h)) * Real.sin (T' * (Real.pi / ((m * h + 2 : ℕ) : ℝ))) :=
    fun n T' j' => KK_ry _ _ n T' j'
  simp only [map_add, map_smul, K, smul_eq_mul] at kk
  have k0 := kk j
  have k1 := kk (j + s)
  have k2 := kk (j + s * i)
  have k3 := kk (j + s * (i + 1))
  clear kk K e
  rw [show j - j = s * 0 by ring, show j + s - j = s * 1 by ring, show j + s * i - j = s * i by ring, show j + s * (i + 1) - j = s * (i + 1) by ring,
    (sin_s hs 0 _).1, (sin_s hs 1 _).1, (sin_s hs i _).1, (sin_s hs (i + 1) _).1] at k0
  rw [show j - (j + s) = s * (-1) by ring, show j + s - (j + s) = s * 0 by ring, show j + s * i - (j + s) = s * (i - 1) by ring, show j + s * (i + 1) - (j + s) = s * i by ring,
    (sin_s hs 0 _).1, (sin_s hs (-1) _).1, (sin_s hs i _).1, (sin_s hs (i - 1) _).1] at k1
  rw [show j + s * i - (j + s * i) = s * 0 by ring, (sin_s hs 0 _).1] at k2
  rw [show j + s * (i + 1) - (j + s * (i + 1)) = s * 0 by ring, (sin_s hs 0 _).1] at k3
  simp only [Int.cast_zero, zero_mul, Real.sin_zero, mul_zero] at k0 k1 k2 k3
  generalize Real.sin (((1 : ℤ) : ℝ) * (Real.pi / h)) = A1 at *
  generalize Real.sin ((i : ℝ) * (Real.pi / h)) = A2 at *
  generalize Real.sin (((i + 1 : ℤ) : ℝ) * (Real.pi / h)) = A3 at *
  generalize Real.sin (((i - 1 : ℤ) : ℝ) * (Real.pi / h)) = A4 at *
  have cm : (((m : ℕ) : ℤ) : ℝ) = (m : ℝ) := by norm_cast
  generalize Real.sin ((((m : ℕ) : ℤ) : ℝ) * (Real.pi / ((m * h + 2 : ℕ) : ℝ))) = B1 at *
  generalize Real.sin (((m * i + 1 : ℤ) : ℝ) * (Real.pi / ((m * h + 2 : ℕ) : ℝ))) = B2 at *
  generalize Real.sin (((m * (i + 1) + 1 : ℤ) : ℝ) * (Real.pi / ((m * h + 2 : ℕ) : ℝ))) = B3 at *
  generalize Real.sin (((m * (i - 1) + 1 : ℤ) : ℝ) * (Real.pi / ((m * h + 2 : ℕ) : ℝ))) = B4 at *
  have t1 : 0 ≤ l₀ * l₁ * (A1 * B1) := by positivity
  have t2 : 0 ≤ l₀ * l₂ * (A2 * B2) := by positivity
  have t3 : 0 ≤ l₀ * l₃ * (A3 * B3) := by positivity
  have t4 : 0 ≤ l₁ * l₂ * (A4 * B4) := by positivity
  have t5 : 0 ≤ l₁ * l₃ * (A2 * B2) := by positivity
  have t6 : 0 ≤ l₂ * l₃ * (A1 * B1) := by positivity
  have t : l₀ * l₁ * (A1 * B1) + l₀ * l₂ * (A2 * B2) + l₀ * l₃ * (A3 * B3) + l₁ * l₂ * (A4 * B4) + l₁ * l₃ * (A2 * B2) + l₂ * l₃ * (A1 * B1) = 0 := by
    linear_combination (s : ℝ) * q0 - (l₀ * l₁ * (A1 * B1) + l₀ * l₂ * (A2 * B2) + l₀ * l₃ * (A3 * B3) + l₁ * l₂ * (A4 * B4) + l₁ * l₃ * (A2 * B2) + l₂ * l₃ * (A1 * B1)) * hss
  have u1 : l₀ * l₁ = 0 := (mul_eq_zero.1 (by linarith : l₀ * l₁ * (A1 * B1) = 0)).resolve_right (by positivity)
  have u2 : l₀ * l₂ = 0 := (mul_eq_zero.1 (by linarith : l₀ * l₂ * (A2 * B2) = 0)).resolve_right (by positivity)
  have u5 : l₁ * l₃ = 0 := (mul_eq_zero.1 (by linarith : l₁ * l₃ * (A2 * B2) = 0)).resolve_right (by positivity)
  have u6 : l₂ * l₃ = 0 := (mul_eq_zero.1 (by linarith : l₂ * l₃ * (A1 * B1) = 0)).resolve_right (by positivity)
  have u3 : l₀ * (l₃ * A3) = 0 := (mul_eq_zero.1 (by linarith : l₀ * (l₃ * A3) * B3 = 0)).resolve_right b3.ne'
  have u4 : l₁ * (l₂ * A4) = 0 := (mul_eq_zero.1 (by linarith : l₁ * (l₂ * A4) * B4 = 0)).resolve_right b4.ne'
  by_cases z0 : l₀ = 0
  · by_cases z1 : l₁ = 0
    · rcases mul_eq_zero.1 u6 with z2 | z3
      · apply k3; rw [z0, z1, z2]; ring
      · apply k2; rw [z0, z1, z3]; ring
    · have z3 := (mul_eq_zero.1 u5).resolve_left z1
      have z2 := (mul_eq_zero.1 u4).resolve_left z1
      apply k1; rw [z0, z3]
      linear_combination (s : ℝ) * Real.sin (((T + (m * i + 1) : ℤ) : ℝ) * (Real.pi / ((m * h + 2 : ℕ) : ℝ))) * z2
  · have z1 := (mul_eq_zero.1 u1).resolve_left z0
    have z2 := (mul_eq_zero.1 u2).resolve_left z0
    have z3 := (mul_eq_zero.1 u3).resolve_left z0
    apply k0; rw [z1, z2]
    linear_combination (s : ℝ) * Real.sin (((T + (m * (i + 1) + 1) : ℤ) : ℝ) * (Real.pi / ((m * h + 2 : ℕ) : ℝ))) * z3

end Pt

end FUSSI2

namespace FUSSI2

open F1 F74

/-! ## 8. The generic point is in one quad; the certificate -/

section Cert
variable {P : Type} [LinearOrder P] {ρ : P → E4} {h m : ℕ} {pt : ℤ → ℤ → P}
variable (H : Lat h m ρ pt) (hh : 3 ≤ h) (hm : 1 ≤ m)

include hh in
theorem two_dir {j : ℤ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x * Real.cos (j * (Real.pi / h)) + y * Real.cos (((j + 1 : ℤ) : ℝ) * (Real.pi / h)) = 1 + Real.cos (Real.pi / h))
    (h2 : x * Real.sin (j * (Real.pi / h)) + y * Real.sin (((j + 1 : ℤ) : ℝ) * (Real.pi / h)) = Real.sin (Real.pi / h)) : (2 * (h : ℤ)) ∣ j ∧ x = 1 ∧ y = 1 := by
  have hp := Real.pi_pos
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have s1 : 0 < Real.sin (Real.pi / h) := (sin_pos_ang (h := h) (m := 1) le_rfl hh).1
  set ψ := Real.pi / (h : ℝ) with hψ
  have e : x * Real.sin ((j - 1 / 2) * ψ) + y * Real.sin ((j + 1 / 2) * ψ) = 0 := by
    rw [show ((j : ℝ) - 1 / 2) * ψ = j * ψ - ψ / 2 by ring, show ((j : ℝ) + 1 / 2) * ψ = ((j + 1 : ℤ) : ℝ) * ψ - ψ / 2 by push_cast; ring, Real.sin_sub, Real.sin_sub]
    have d1 : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
    have d2 : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
    rw [d1] at h2; rw [d2] at h1
    linear_combination Real.cos (ψ / 2) * h2 - Real.sin (ψ / 2) * h1
  by_cases hj : (h : ℤ) ∣ j
  · obtain ⟨b, rfl⟩ := hj
    have f1 : (((h : ℤ) * b : ℤ) : ℝ) * ψ = 0 + b * Real.pi := by rw [hψ]; push_cast; field_simp; ring
    have f2 : (((h : ℤ) * b + 1 : ℤ) : ℝ) * ψ = ψ + b * Real.pi := by rw [Int.cast_add, add_mul, f1]; push_cast; ring
    rw [f1, f2, Real.cos_add_int_mul_pi, Real.cos_add_int_mul_pi, Real.cos_zero] at h1
    rw [f1, f2, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.sin_zero] at h2
    have g1 : ((-1 : ℝ) ^ b * y - 1) * Real.sin ψ = 0 := by linear_combination h2
    have g2 := (mul_eq_zero.1 g1).resolve_right s1.ne'
    have g3 : (-1 : ℝ) ^ b * x = 1 := by linear_combination h1 - Real.cos ψ * g2
    rcases Int.even_or_odd b with hb | hb
    · rw [hb.neg_one_zpow] at g2 g3
      obtain ⟨r, rfl⟩ := hb
      exact ⟨⟨r, by ring⟩, by linarith, by linarith⟩
    · rw [hb.neg_one_zpow] at g3; linarith
  · exfalso
    obtain ⟨rfl, rfl⟩ := half_sin (N := h) (by omega) hj hx hy e
    rw [zero_mul, zero_mul, add_zero] at h2
    exact s1.ne h2

include hh hm in
theorem gen_quad0 {j : ℤ} {l₀ l₁ l₂ l₃ : ℝ} (n0 : 0 ≤ l₀) (n1 : 0 ≤ l₁) (n2 : 0 ≤ l₂) (n3 : 0 ≤ l₃)
    (e : gen (Real.pi / h) (Real.pi / (m * h + 2)) = l₀ • ry (Real.pi / h) (Real.pi / (m * h + 2)) 0 j + l₁ • ry (Real.pi / h) (Real.pi / (m * h + 2)) 1 j +
      l₂ • ry (Real.pi / h) (Real.pi / (m * h + 2)) 0 (j + 1) + l₃ • ry (Real.pi / h) (Real.pi / (m * h + 2)) 1 (j + 1)) :
    (2 * (h : ℤ)) ∣ j ∧ l₀ = 1 ∧ l₁ = 1 ∧ l₂ = 1 ∧ l₃ = 1 := by
  obtain ⟨s1, s2⟩ := sin_pos_ang (h := h) hm hh
  have c1 := congrArg (fun v : E4 => v.1.1) e
  have c2 := congrArg (fun v : E4 => v.1.2) e
  have c3 := congrArg (fun v : E4 => v.2.1) e
  have c4 := congrArg (fun v : E4 => v.2.2) e
  simp only [gen, ry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, Int.cast_one, one_mul, mul_zero, add_zero,
    zero_add, mul_one] at c1 c2 c3 c4
  have k3 : (l₁ * Real.cos (j * (Real.pi / h)) + l₃ * Real.cos (((j + 1 : ℤ) : ℝ) * (Real.pi / h)) - (1 + Real.cos (Real.pi / h))) * Real.sin (Real.pi / (m * h + 2)) = 0 := by linear_combination -c3
  have k4 : (l₁ * Real.sin (j * (Real.pi / h)) + l₃ * Real.sin (((j + 1 : ℤ) : ℝ) * (Real.pi / h)) - Real.sin (Real.pi / h)) * Real.sin (Real.pi / (m * h + 2)) = 0 := by linear_combination -c4
  have k3' := (mul_eq_zero.1 k3).resolve_right s2.ne'
  have k4' := (mul_eq_zero.1 k4).resolve_right s2.ne'
  obtain ⟨d, rfl, rfl⟩ := two_dir (j := j) (x := l₁) (y := l₃) hh n1 n3 (by linarith) (by linarith)
  obtain ⟨-, rfl, rfl⟩ := two_dir (j := j) (x := l₀) (y := l₂) hh n0 n2 (by linear_combination -c1 - Real.cos (Real.pi / (m * h + 2)) * k3') (by linear_combination -c2 - Real.cos (Real.pi / (m * h + 2)) * k4')
  exact ⟨d, rfl, rfl, rfl, rfl⟩

include H hh hm in
theorem gen_quad {T j B : ℤ} (b1 : -(m : ℤ) ≤ B) (b2 : B ≤ m) {l₀ l₁ l₂ l₃ : ℝ} (n0 : 0 ≤ l₀) (n1 : 0 ≤ l₁) (n2 : 0 ≤ l₂) (n3 : 0 ≤ l₃)
    (e : gen (Real.pi / h) (Real.pi / (m * h + 2)) = l₀ • ry (Real.pi / h) (Real.pi / (m * h + 2)) T j + l₁ • ry (Real.pi / h) (Real.pi / (m * h + 2)) (T + 1) j +
      l₂ • ry (Real.pi / h) (Real.pi / (m * h + 2)) (T + B) (j + 1) + l₃ • ry (Real.pi / h) (Real.pi / (m * h + 2)) (T + B + 1) (j + 1)) :
    quad pt T j B = quad pt 0 0 0 ∧ l₀ = 1 ∧ l₁ = 1 ∧ l₂ = 1 ∧ l₃ = 1 := by
  obtain ⟨s1, s2⟩ := sin_pos_ang (h := h) hm hh
  obtain ⟨hL, hL5, -⟩ := L_big hh hm
  have kk := fun n => gen_KK (h := h) hm hh n
  rw [e] at kk
  simp only [map_add, map_smul, KK_ry, smul_eq_mul] at kk
  have k0 := kk j
  have k1 := kk (j + 1)
  rw [show j - j = 0 by ring] at k0
  rw [show j + 1 - (j + 1) = 0 by ring] at k1
  simp only [Int.cast_zero, zero_mul, Real.sin_zero, mul_zero, zero_add, add_zero] at k0 k1
  have c1 := congrArg (fun v : E4 => v.1.1) e
  have c2 := congrArg (fun v : E4 => v.1.2) e
  have c3 := congrArg (fun v : E4 => v.2.1) e
  have c4 := congrArg (fun v : E4 => v.2.2) e
  simp only [gen, ry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, Int.cast_one, one_mul, mul_zero, add_zero,
    zero_add, mul_one] at c1 c2 c3 c4
  have hcast : ((m : ℝ) * h + 2) = ((m * h + 2 : ℕ) : ℝ) := by push_cast; ring
  set ψ := Real.pi / (h : ℝ) with hψ
  set φ := Real.pi / ((m : ℝ) * h + 2) with hφ
  have d1 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have d2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  have hz : ∀ S : ℤ, Real.sin (((S : ℝ) - 1 / 2) * φ) = Real.sin (S * φ) * Real.cos (φ / 2) - Real.cos (S * φ) * Real.sin (φ / 2) ∧
      Real.sin (((S : ℝ) + 1 / 2) * φ) = Real.sin (((S + 1 : ℤ) : ℝ) * φ) * Real.cos (φ / 2) - Real.cos (((S + 1 : ℤ) : ℝ) * φ) * Real.sin (φ / 2) := by
    intro S
    rw [show ((S : ℝ) - 1 / 2) * φ = S * φ - φ / 2 by ring, show ((S : ℝ) + 1 / 2) * φ = ((S + 1 : ℤ) : ℝ) * φ - φ / 2 by push_cast; ring, Real.sin_sub, Real.sin_sub]
    exact ⟨rfl, rfl⟩
  set A := l₀ * Real.sin (((T : ℝ) - 1 / 2) * φ) + l₁ * Real.sin (((T : ℝ) + 1 / 2) * φ) with hA
  set A' := l₂ * Real.sin ((((T + B : ℤ) : ℝ) - 1 / 2) * φ) + l₃ * Real.sin ((((T + B : ℤ) : ℝ) + 1 / 2) * φ) with hA'
  rw [(hz T).1, (hz T).2] at hA
  rw [(hz (T + B)).1, (hz (T + B)).2] at hA'
  have r1 : A * Real.cos (j * ψ) + A' * Real.cos (((j + 1 : ℤ) : ℝ) * ψ) = 0 := by
    rw [hA, hA']
    linear_combination Real.sin (φ / 2) * c1 - Real.cos (φ / 2) * c3 + (1 + Real.cos ψ) * Real.cos (φ / 2) * d1 - (1 + Real.cos ψ) * Real.sin (φ / 2) * d2
  have r2 : A * Real.sin (j * ψ) + A' * Real.sin (((j + 1 : ℤ) : ℝ) * ψ) = 0 := by
    rw [hA, hA']
    linear_combination Real.sin (φ / 2) * c2 - Real.cos (φ / 2) * c4 + Real.sin ψ * Real.cos (φ / 2) * d1 - Real.sin ψ * Real.sin (φ / 2) * d2
  have r3 : Real.sin (((j + 1 : ℤ) : ℝ) * ψ) * Real.cos (j * ψ) - Real.cos (((j + 1 : ℤ) : ℝ) * ψ) * Real.sin (j * ψ) = Real.sin ψ := by
    rw [← Real.sin_sub]; congr 1; push_cast; ring
  have A0 : A = 0 := by
    have : A * Real.sin ψ = 0 := by linear_combination Real.sin (((j + 1 : ℤ) : ℝ) * ψ) * r1 - Real.cos (((j + 1 : ℤ) : ℝ) * ψ) * r2 - A * r3
    exact (mul_eq_zero.1 this).resolve_right s1.ne'
  have A0' : A' = 0 := by
    have : A' * Real.sin ψ = 0 := by linear_combination Real.cos ((j : ℝ) * ψ) * r2 - Real.sin ((j : ℝ) * ψ) * r1 - A' * r3
    exact (mul_eq_zero.1 this).resolve_right s1.ne'
  rw [← (hz T).1, ← (hz T).2] at hA
  rw [← (hz (T + B)).1, ← (hz (T + B)).2] at hA'
  have dT : ((m * h + 2 : ℕ) : ℤ) ∣ T := by
    by_contra hn
    obtain ⟨z0, z1⟩ := half_sin (N := m * h + 2) (by omega) hn n0 n1 (by rw [← hcast, ← hφ, ← hA]; exact A0)
    apply k1; rw [z0, z1]; ring
  have dB : ((m * h + 2 : ℕ) : ℤ) ∣ T + B := by
    by_contra hn
    obtain ⟨z0, z1⟩ := half_sin (N := m * h + 2) (by omega) hn n2 n3 (by rw [← hcast, ← hφ, ← hA']; exact A0')
    apply k0; rw [z0, z1]; ring
  have hB : B = 0 := by
    have := (Int.dvd_add_right dT).1 dB
    exact Int.eq_zero_of_abs_lt_dvd this (by push_cast; rw [abs_lt]; constructor <;> omega)
  subst hB
  obtain ⟨a, ha⟩ := dT
  have e0 : pt T j = pt 0 (j - a * h) := (H.eq _ _ _ _).2 ⟨-a, 0, by rw [ha]; push_cast; ring, by ring⟩
  have w : ∀ x y : ℤ, ry ψ φ (T + x) (j + y) = ry ψ φ (0 + x) (j - a * h + y) := fun x y => by
    rw [hψ, hφ, ← H.ray, ← H.ray, shift H e0]
  have w0 := w 0 0
  have w1 := w 1 0
  have w2 := w 0 1
  have w3 := w 1 1
  simp only [add_zero, zero_add] at w0 w1 w2 w3 e
  rw [w0, w1, w2, w3] at e
  obtain ⟨d, t⟩ := gen_quad0 hh hm n0 n1 n2 n3 e
  refine ⟨?_, t⟩
  rw [quad_shift H e0]
  obtain ⟨b, hb⟩ := d
  exact quad_shift H ((H.eq _ _ _ _).2 ⟨0, -b, by ring, by rw [hb]; ring⟩) 0

/-! ### The certificate -/

include H hh hm in
theorem fac_form {c : Finset P} (hc : Fac pt h m c) : ∃ a b x y, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y ∧ c = {a, b, x, y} ∧ dt (ρ a) (ρ b) (ρ x) (ρ y) ≠ 0 := by
  obtain ⟨x0, hx0⟩ : c.Nonempty := by
    rcases hc with ⟨T, j, B, b1, b2, rfl⟩ | ⟨T, j, s, i, hs, i1, i2, rfl⟩
    · exact ⟨pt T j, by simp [quad]⟩
    · exact ⟨pt T j, by simp [strip]⟩
  have key : ∀ {a b : P}, Star ρ (Fac pt h m) a b → a ∈ c → b ∈ c → ∃ a b x y, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y ∧ c = {a, b, x, y} ∧ dt (ρ a) (ρ b) (ρ x) (ρ y) ≠ 0 := by
    intro a b S ha hb
    obtain ⟨i, hi⟩ := S.all c hc ha hb
    refine ⟨a, b, S.q i, S.q (i + 1), S.hab, S.ha _, S.hb _, S.ha _, S.hb _, fun e => ?_, hi, (S.pos i).ne'⟩
    have hn := S.hn
    have := Int.eq_zero_of_abs_lt_dvd ((S.hq _ _).1 e) (by rw [show i - (i + 1) = -1 by ring]; norm_num; omega); omega
  obtain ⟨a, b, ha, hb, -, -, hS | hS⟩ := opp_edge H hh hm hc hx0
  · obtain ⟨S⟩ := hS; exact key S ha hb
  · obtain ⟨S⟩ := hS; exact key S hb ha

include H hh hm in
theorem fac_card {c : Finset P} (hc : Fac pt h m c) : c.card = 4 := by
  obtain ⟨a, b, x, y, h1, h2, h3, h4, h5, h6, rfl, -⟩ := fac_form H hh hm hc
  rw [Finset.card_insert_of_notMem (by simp [h1, h2.symm, h4.symm]), Finset.card_insert_of_notMem (by simp [h3.symm, h5.symm]), Finset.card_pair h6]

include H hh hm in
/-- the generic point is in one facet only, and there with all coefficients positive -/
theorem gen_fac {c : Finset P} (hc : Fac pt h m c) {l : P → ℝ} (hl : ∀ a, 0 ≤ l a) (e : gen (Real.pi / h) (Real.pi / (m * h + 2)) = ∑ a ∈ c, l a • ρ a) :
    c = quad pt 0 0 0 ∧ ∀ a ∈ c, 0 < l a := by
  obtain ⟨hL, hL5, -⟩ := L_big hh hm
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  rcases hc with ⟨T, j, B, b1, b2, rfl⟩ | ⟨T, j, s, i, hs, i1, i2, rfl⟩
  · have D : ∀ {T j T' j' : ℤ}, |T' - T| < m * h + 2 → |j' - j| < 2 * h → (T' ≠ T ∨ j' ≠ j) → pt T j ≠ pt T' j' := fun h1 h2 h3 => dis H hh h1 h2 h3
    have n1 : pt T j ≠ pt (T + 1) j := D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inl (by omega))
    have n2 : pt (T + B) (j + 1) ≠ pt T j := D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inr (by omega))
    have n3 : pt (T + B) (j + 1) ≠ pt (T + 1) j := D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inr (by omega))
    have n4 : pt (T + B + 1) (j + 1) ≠ pt T j := D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inr (by omega))
    have n5 : pt (T + B + 1) (j + 1) ≠ pt (T + 1) j := D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inr (by omega))
    have n6 : pt (T + B) (j + 1) ≠ pt (T + B + 1) (j + 1) := D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inl (by omega))
    unfold quad at e
    rw [sum4 n1 n2 n3 n4 n5 n6, H.ray, H.ray, H.ray, H.ray] at e
    obtain ⟨g, t0, t1, t2, t3⟩ := gen_quad H hh hm b1 b2 (hl _) (hl _) (hl _) (hl _) e
    refine ⟨g, fun a ha => ?_⟩
    unfold quad at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rw [t0]; exact one_pos
    · rw [t1]; exact one_pos
    · rw [t2]; exact one_pos
    · rw [t3]; exact one_pos
  · exfalso
    have msk : ∃ k' : ℤ, (m : ℤ) - m * s = 2 * k' := by rcases hs with rfl | rfl; exacts [⟨0, by ring⟩, ⟨m, by ring⟩]
    obtain ⟨k', hk'⟩ := msk
    have n1 : pt T j ≠ pt (T + (m * i + 1)) (j + s * i) := ne_par H (k' * i) (by linear_combination i * hk')
    have n2 : pt T j ≠ pt (T + (m * (i + 1) + 1)) (j + s * (i + 1)) := ne_par H (k' * (i + 1)) (by linear_combination (i + 1) * hk')
    have n3 : pt (T + m) (j + s) ≠ pt (T + (m * i + 1)) (j + s * i) := ne_par H (k' * (i - 1)) (by linear_combination (i - 1) * hk')
    have n4 : pt (T + m) (j + s) ≠ pt (T + (m * (i + 1) + 1)) (j + s * (i + 1)) := ne_par H (k' * i) (by linear_combination i * hk')
    have n0 : ∀ T j, pt T j ≠ pt (T + m) (j + s) := fun T j => by
      refine dis H hh (by rw [abs_lt]; constructor <;> omega) ?_ (Or.inl (by omega))
      rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> omega
    have n5 : pt (T + (m * i + 1)) (j + s * i) ≠ pt (T + (m * (i + 1) + 1)) (j + s * (i + 1)) := by
      have := n0 (T + (m * i + 1)) (j + s * i)
      rwa [show pt (T + (m * i + 1) + m) (j + s * i + s) = pt (T + (m * (i + 1) + 1)) (j + s * (i + 1)) by congr 1 <;> ring] at this
    unfold strip at e
    rw [sum4 (n0 T j) n1.symm n3.symm n2.symm n4.symm n5, H.ray, H.ray, H.ray, H.ray] at e
    exact gen_strip hh hm hs i1 i2 (hl _) (hl _) (hl _) (hl _) e

variable {Φ : Finset (Finset P)} (hΦ : ∀ c, c ∈ Φ ↔ ∃ c', Fac pt h m c' ∧ c ⊆ c')

include H hh hm hΦ in
theorem facets_iff {c : Finset P} : c ∈ facets Φ ↔ Fac pt h m c := by
  unfold F1.facets
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c', h3, h4⟩ := (hΦ c).1 h1
    rw [h2 c' ((hΦ c').2 ⟨c', h3, Finset.Subset.refl _⟩) h4]; exact h3
  · intro h1
    refine ⟨(hΦ c).2 ⟨c, h1, Finset.Subset.refl _⟩, fun t ht hs => ?_⟩
    obtain ⟨c', h3, h4⟩ := (hΦ t).1 ht
    exact Finset.eq_of_subset_of_card_le hs ((Finset.card_le_card h4).trans (by rw [fac_card H hh hm h3, fac_card H hh hm h1]))

include hm in
theorem fac0 : Fac pt h m (quad pt 0 0 0) := Or.inl ⟨0, 0, 0, by omega, by omega, rfl⟩

include H hh hm hΦ in
/-- **the certificate** -/
theorem cert : Nonempty (F76.FanCert (⊤ : Submodule ℝ E4) ρ Φ) := by
  have ff := fun {c} => facets_iff H hh hm hΦ (c := c)
  have ridge : ∀ {c : Finset P}, Fac pt h m c → ∀ {x}, x ∈ c → (∃! c', Fac pt h m c' ∧ c' ≠ c ∧ c.erase x ⊆ c') ∧
      ∀ c', Fac pt h m c' → c' ≠ c → c.erase x ⊆ c' → ∃ ℓ : E4 →ₗ[ℝ] ℝ, ℓ (ρ x) = 1 ∧ (∀ d ∈ c.erase x, ℓ (ρ d) = 0) ∧ ∀ d ∈ c', d ∉ c → ℓ (ρ d) < 0 := by
    intro c hc x hx
    obtain ⟨a, b, ha, hb, h1, h2, hS | hS⟩ := opp_edge H hh hm hc hx
    · obtain ⟨S⟩ := hS; exact S.ridge hc ha hb hx h1 h2
    · obtain ⟨S⟩ := hS; exact S.ridge hc hb ha hx h2 h1
  have h00 := fac0 (pt := pt) (h := h) hm
  have gs : gen (Real.pi / h) (Real.pi / (m * h + 2)) = ∑ a ∈ quad pt 0 0 0, (1 : ℝ) • ρ a := by
    obtain ⟨hL, hL5, -⟩ := L_big hh hm
    have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
    have D : ∀ {T j T' j' : ℤ}, |T' - T| < m * h + 2 → |j' - j| < 2 * h → (T' ≠ T ∨ j' ≠ j) → pt T j ≠ pt T' j' := fun h1 h2 h3 => dis H hh h1 h2 h3
    unfold quad
    simp only [zero_add, add_zero]
    rw [sum4 (l := fun _ => (1 : ℝ)) (D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inl (by omega)))
      (D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inr (by omega)))
      (D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inr (by omega)))
      (D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inr (by omega)))
      (D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inr (by omega)))
      (D (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (Or.inl (by omega))), H.ray, H.ray, H.ray, H.ray]
    simp only [one_smul]; rfl
  refine ⟨⟨⟨(hΦ ∅).2 ⟨_, h00, Finset.empty_subset _⟩, fun s hs t ht => ?_⟩, ?_, ?_, fun _ _ _ _ => Submodule.mem_top, ?_, ?_, gen (Real.pi / h) (Real.pi / (m * h + 2)), Submodule.mem_top, ?_, ?_⟩⟩
  · obtain ⟨c', h1, h2⟩ := (hΦ s).1 hs
    exact (hΦ t).2 ⟨c', h1, ht.trans h2⟩
  · intro c hc
    rw [fac_card H hh hm (ff.1 hc), finrank_top]
    simp [Module.finrank_prod]
  · intro c hc
    obtain ⟨a, b, x, y, h1, h2, h3, h4, h5, h6, rfl, h7⟩ := fac_form H hh hm (ff.1 hc)
    exact ind4 h1 h2 h3 h4 h5 h6 h7
  · intro c hc x hx
    obtain ⟨c', ⟨h1, h2, h3⟩, h4⟩ := (ridge (ff.1 hc) hx).1
    exact ⟨c', ⟨ff.2 h1, h2, h3⟩, fun d hd => h4 d ⟨ff.1 hd.1, hd.2⟩⟩
  · intro c hc x hx c' hc' hne hs
    exact (ridge (ff.1 hc) hx).2 c' (ff.1 hc') hne hs
  · rintro c hc s hs ⟨l, hl, hp⟩
    let l1 : P → ℝ := fun x => if x ∈ s then l x else 0
    have hl1 : ∀ x, 0 ≤ l1 x := fun x => by simp only [l1]; split_ifs with h; exacts [hl x h, le_rfl]
    have h1 : gen (Real.pi / h) (Real.pi / (m * h + 2)) = ∑ x ∈ c, l1 x • ρ x := by
      rw [hp]
      simp only [l1, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hs.1]
    have h2 := (gen_fac H hh hm (ff.1 hc) hl1 h1).2
    apply hs.2
    intro x hx
    by_contra hxs
    have h4 : l1 x = 0 := by simp only [l1]; rw [ite_eq_right hxs]
    have := h2 x hx
    rw [h4] at this; exact lt_irrefl _ this
  · refine ⟨quad pt 0 0 0, ⟨ff.2 h00, fun _ => 1, fun _ _ => zero_le_one, gs⟩, ?_⟩
    rintro c ⟨hc, l, hl, hp⟩
    let l1 : P → ℝ := fun x => if x ∈ c then l x else 0
    have hl1 : ∀ x, 0 ≤ l1 x := fun x => by simp only [l1]; split_ifs with h; exacts [hl x h, le_rfl]
    refine (gen_fac H hh hm (ff.1 hc) hl1 ?_).1
    rw [hp]
    exact Finset.sum_congr rfl fun x hx => by simp only [l1]; rw [ite_eq_left hx]

include H hh hm hΦ in
/-- **the fan** in the coordinates `ℝ² ⊗ ℝ²` -/
theorem fan4 : IsCompleteFan (⊤ : Submodule ℝ E4) ρ Φ := by
  obtain ⟨c⟩ := cert H hh hm hΦ
  exact F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ c

end Cert

end FUSSI2

namespace FUSSI2

open F1

/-! ## 13. The number of maximal cones -/

section Count
variable {P : Type} [LinearOrder P] {ρ : P → E4} {h m : ℕ} {pt : ℤ → ℤ → P} (H : Lat h m ρ pt) (hh : 3 ≤ h) (hm : 1 ≤ m)

include H in
theorem jmod {T j T' j' : ℤ} (e : pt T j = pt T' j') : (h : ℤ) ∣ j' - j := by
  obtain ⟨a, b, -, h2⟩ := (H.eq _ _ _ _).1 e
  exact ⟨a + 2 * b, by rw [h2]; ring⟩

include H hh hm in
theorem quad_inj {T j B T' j' B' : ℤ} (b1 : -(m : ℤ) ≤ B) (b2 : B ≤ m) (b1' : -(m : ℤ) ≤ B') (b2' : B' ≤ m) (e : quad pt T' j' B' = quad pt T j B) : pt T' j' = pt T j ∧ B' = B := by
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hL : 3 * (m : ℤ) ≤ m * h := by nlinarith
  have mem : ∀ {S i : ℤ}, pt S i ∈ quad pt T' j' B' → ∃ u y : ℤ, (y = 0 ∧ (u = 0 ∨ u = 1) ∨ y = 1 ∧ (u = B ∨ u = B + 1)) ∧ pt S i = pt (T + u) (j + y) := by
    intro S i hS
    rw [e] at hS
    unfold quad at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with h | h | h | h
    · exact ⟨0, 0, Or.inl ⟨rfl, Or.inl rfl⟩, by rw [h, add_zero, add_zero]⟩
    · exact ⟨1, 0, Or.inl ⟨rfl, Or.inr rfl⟩, by rw [h, add_zero]⟩
    · exact ⟨B, 1, Or.inr ⟨rfl, Or.inl rfl⟩, h⟩
    · exact ⟨B + 1, 1, Or.inr ⟨rfl, Or.inr rfl⟩, by rw [h, add_assoc]⟩
  have q1 : pt T' j' ∈ quad pt T' j' B' := by unfold quad; simp
  have q2 : pt (T' + 1) (j' + 0) ∈ quad pt T' j' B' := by unfold quad; simp
  have q3 : pt (T' + B') (j' + 1) ∈ quad pt T' j' B' := by unfold quad; simp
  have q4 : pt (T' + (B' + 1)) (j' + 1) ∈ quad pt T' j' B' := by unfold quad; simp [add_assoc]
  obtain ⟨u, y, uy, e1⟩ := mem q1
  obtain ⟨u2, y2, uy2, e2⟩ := mem q2
  obtain ⟨u3, y3, uy3, e3⟩ := mem q3
  obtain ⟨u4, y4, uy4, e4⟩ := mem q4
  have sh := shift H e1
  rw [sh] at e2 e3 e4
  have y0 : y = 0 := by
    have := jmod H e3
    have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have u0 : u = 0 := by
    obtain ⟨r1, r2⟩ := small H hh e2 (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  subst y0 u0
  obtain ⟨r1, r2⟩ := small H hh e3 (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩)
  obtain ⟨r3, r4⟩ := small H hh e4 (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩)
  exact ⟨by rw [e1, add_zero, add_zero], by omega⟩

include H hh hm in
theorem strip_inj {T j s i T' j' s' i' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (i1 : 1 ≤ i) (i2 : i ≤ (h : ℤ) - 1) (i1' : 1 ≤ i') (i2' : i' ≤ (h : ℤ) - 1)
    (p : ∃ r, T' - m * j' = T - m * j + 2 * r) (e : strip pt m T' j' s' i' = strip pt m T j s i) : pt T' j' = pt T j ∧ s' = s ∧ i' = i := by
  obtain ⟨r, hr⟩ := p
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hL : 3 * (m : ℤ) ≤ m * h := by nlinarith
  have mi : ∀ x : ℤ, 0 ≤ x → x ≤ h → 0 ≤ (m : ℤ) * x ∧ (m : ℤ) * x ≤ m * h := fun x h0 h1 => ⟨by positivity, by nlinarith⟩
  have sb : ∀ (s x : ℤ), (s = 1 ∨ s = -1) → s * x = x ∨ s * x = -x := by rintro s x (rfl | rfl) <;> simp
  have mem : ∀ {x : P}, x ∈ strip pt m T' j' s' i' → x = pt T j ∨ x = pt (T + m) (j + s) ∨ x = pt (T + (m * i + 1)) (j + s * i) ∨ x = pt (T + (m * (i + 1) + 1)) (j + s * (i + 1)) := by
    intro x hx; rw [e] at hx; unfold strip at hx; simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have q1 := mem (show pt T' j' ∈ _ by unfold strip; simp)
  have q2 := mem (show pt (T' + m) (j' + s') ∈ _ by unfold strip; simp)
  have q3 := mem (show pt (T' + (m * i' + 1)) (j' + s' * i') ∈ _ by unfold strip; simp)
  have q4 := mem (show pt (T' + (m * (i' + 1) + 1)) (j' + s' * (i' + 1)) ∈ _ by unfold strip; simp)
  have sp : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∃ z, s = 1 + 2 * z := by rintro s (rfl | rfl); exacts [⟨0, by ring⟩, ⟨-1, by ring⟩]
  obtain ⟨z, hz⟩ := sp s hs
  obtain ⟨z', hz'⟩ := sp s' hs'
  -- parity
  have no3 : ∀ {X Y : ℤ} (t : ℤ), X - m * Y = T - m * j + 2 * t → pt X Y ≠ pt (T + (m * i + 1)) (j + s * i) ∧ pt X Y ≠ pt (T + (m * (i + 1) + 1)) (j + s * (i + 1)) := by
    intro X Y t ht
    exact ⟨ne_par H (-t - m * i * z) (by rw [ht, hz]; ring), ne_par H (-t - m * (i + 1) * z) (by rw [ht, hz]; ring)⟩
  have no1 : ∀ {X Y : ℤ} (t : ℤ), X - m * Y = T - m * j + (2 * t + 1) → pt X Y ≠ pt T j ∧ pt X Y ≠ pt (T + m) (j + s) := by
    intro X Y t ht
    exact ⟨ne_par H (-t - 1) (by rw [ht]; ring), ne_par H (-t - 1 - m * z) (by rw [ht, hz]; ring)⟩
  have c1 : pt T' j' = pt T j := by
    rcases q1 with h1 | h1 | h1 | h1
    · exact h1
    · exfalso
      have sh := shift H h1 m s'
      rw [sh] at q2
      rcases q2 with h2 | h2 | h2 | h2
      · obtain ⟨g1, -⟩ := small H hh h2 (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩); omega
      · obtain ⟨g1, -⟩ := small H hh h2 (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩); omega
      · exact (no3 (-(m * (z + z'))) (by rw [hz, hz']; ring)).1 h2
      · exact (no3 (-(m * (z + z'))) (by rw [hz, hz']; ring)).2 h2
    · exact absurd h1 (no3 r hr).1
    · exact absurd h1 (no3 r hr).2
  have sh := shift H c1
  rw [sh] at q2 q3 q4
  have ss : s' = s := by
    rcases q2 with h2 | h2 | h2 | h2
    · obtain ⟨g1, -⟩ := small H hh h2 (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩); omega
    · obtain ⟨-, g1⟩ := small H hh h2 (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩); omega
    · exact absurd h2 (no3 (-(m * z')) (by rw [hz']; ring)).1
    · exact absurd h2 (no3 (-(m * z')) (by rw [hz']; ring)).2
  subst ss
  have bd : ∀ x y : ℤ, 1 ≤ x → x ≤ h → 1 ≤ y → y ≤ h → pt (T + (m * x + 1)) (j + s' * x) = pt (T + (m * y + 1)) (j + s' * y) → x = y := by
    intro x y x1 x2 y1 y2 hxy
    have g1 := mi x (by omega) x2
    have g2 := mi y (by omega) y2
    have g4 : |j + s' * y - (j + s' * x)| < 2 * (h : ℤ) := by rcases hs with g | g <;> rw [g] <;> exact abs_lt.2 ⟨by omega, by omega⟩
    obtain ⟨g3, -⟩ := small H hh hxy (abs_lt.2 ⟨by omega, by omega⟩) g4
    have : (m : ℤ) * (y - x) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (by omega)
    omega
  refine ⟨c1, rfl, ?_⟩
  rcases q3 with h2 | h2 | h2 | h2
  · exact absurd h2 (no1 (-(m * i' * z')) (by rw [hz']; ring)).1
  · exact absurd h2 (no1 (-(m * i' * z')) (by rw [hz']; ring)).2
  · exact bd _ _ i1' (by omega) i1 (by omega) h2
  · have g1 := bd _ _ i1' (by omega) (by omega) (by omega) h2
    rcases q4 with h2 | h2 | h2 | h2
    · exact absurd h2 (no1 (-(m * (i' + 1) * z')) (by rw [hz']; ring)).1
    · exact absurd h2 (no1 (-(m * (i' + 1) * z')) (by rw [hz']; ring)).2
    · have := bd _ _ (by omega) (by omega) i1 (by omega) h2; omega
    · have := bd _ _ (by omega) (by omega) (by omega) (by omega) h2; omega

include H hh in
theorem quad_ne_strip {T j B T' j' s i : ℤ} (hs : s = 1 ∨ s = -1) (i1 : 1 ≤ i) (i2 : i ≤ (h : ℤ) - 1) : quad pt T j B ≠ strip pt m T' j' s i := by
  intro e
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  have mem : ∀ {X Y : ℤ}, pt X Y ∈ strip pt m T' j' s i → ∃ y : ℤ, (y = 0 ∨ y = 1) ∧ (h : ℤ) ∣ Y - (j + y) := by
    intro X Y hx
    rw [← e] at hx
    unfold quad at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h1 | h1 | h1 | h1
    · exact ⟨0, Or.inl rfl, by rw [add_zero]; exact jmod H h1.symm⟩
    · exact ⟨0, Or.inl rfl, by rw [add_zero]; exact jmod H h1.symm⟩
    · exact ⟨1, Or.inr rfl, jmod H h1.symm⟩
    · exact ⟨1, Or.inr rfl, jmod H h1.symm⟩
  obtain ⟨y0, k0, d0⟩ := mem (show pt T' j' ∈ _ by unfold strip; simp)
  obtain ⟨y1, k1, d1⟩ := mem (show pt (T' + m) (j' + s) ∈ _ by unfold strip; simp)
  obtain ⟨y2, k2, d2⟩ := mem (show pt (T' + (m * i + 1)) (j' + s * i) ∈ _ by unfold strip; simp)
  obtain ⟨y3, k3, d3⟩ := mem (show pt (T' + (m * (i + 1) + 1)) (j' + s * (i + 1)) ∈ _ by unfold strip; simp)
  have a1 := Int.eq_zero_of_abs_lt_dvd (dvd_sub d1 d0) (abs_lt.2 ⟨by omega, by omega⟩)
  have a2 : (h : ℤ) ∣ s - (y3 - y2) := by
    have := dvd_sub d3 d2
    rwa [show j' + s * (i + 1) - (j + y3) - (j' + s * i - (j + y2)) = s - (y3 - y2) by ring] at this
  have a3 := Int.eq_zero_of_abs_lt_dvd a2 (abs_lt.2 ⟨by omega, by omega⟩)
  have a4 : (h : ℤ) ∣ s * i := by
    have := dvd_sub d2 d0
    rwa [show j' + s * i - (j + y2) - (j' - (j + y0)) = s * i - (y2 - y0) by ring, show y2 - y0 = 0 by omega, sub_zero] at this
  have a5 : (h : ℤ) ∣ i := by rcases hs with rfl | rfl <;> simpa using a4
  have := Int.eq_zero_of_abs_lt_dvd a5 (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- the base points -/
def bp (pt : ℤ → ℤ → P) (m : ℕ) (d x : ℕ) : P := pt (m * x + d) x

include H hh in
theorem bp_inj {d x d' x' : ℕ} (hd : d < 2) (hd' : d' < 2) (hx : x < h * (m * h + 2)) (hx' : x' < h * (m * h + 2)) (e : bp pt m d x = bp pt m d' x') : d = d' ∧ x = x' := by
  obtain ⟨k, hk⟩ := par H e
  have dd : d = d' := by
    have : (d' : ℤ) = d + 2 * k := by linear_combination hk
    omega
  subst dd
  obtain ⟨a, b, h1, h2⟩ := (H.eq _ _ _ _).1 e
  have ha : a = b * m * h := by
    have : 2 * a = 2 * (b * m * h) := by linear_combination (m : ℤ) * h2 - h1
    linarith
  have dv : ((h * (m * h + 2) : ℕ) : ℤ) ∣ (x' : ℤ) - x := ⟨b, by rw [h2, ha]; push_cast; ring⟩
  have := Int.eq_zero_of_abs_lt_dvd dv (abs_lt.2 ⟨by omega, by omega⟩)
  exact ⟨rfl, by omega⟩

include H hh in
/-- each point is a base point -/
theorem bp_sur (T j : ℤ) : ∃ d x : ℕ, d < 2 ∧ x < h * (m * h + 2) ∧ (d : ℤ) = (T - m * j) % 2 ∧ pt T j = pt (m * x + d) x := by
  have hN : (0 : ℤ) < ((h * (m * h + 2) : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < h * (m * h + 2))
  set N : ℤ := ((h * (m * h + 2) : ℕ) : ℤ) with hNd
  set y := j - (T - m * j) / 2 * h with hy
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (T - m * j) (by norm_num : (2 : ℤ) ≠ 0))
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg y hN.ne')
  have h1 := Int.emod_lt_of_pos (T - m * j) (by norm_num : (0 : ℤ) < 2)
  have h2 := Int.emod_lt_of_pos y hN
  have h3 := Int.emod_add_mul_ediv (T - m * j) 2
  have h4 := Int.emod_add_mul_ediv y N
  rw [hd] at h1 h3
  rw [hx] at h2 h4
  refine ⟨d, x, by omega, by omega, hd.symm, (H.eq _ _ _ _).2 ⟨-((T - m * j) / 2) - m * h * (y / N), -(y / N), ?_, ?_⟩⟩
  · have hN' : N = h * (m * h + 2) := by rw [hNd]; push_cast; ring
    rw [hN'] at h4 ⊢
    linear_combination (m : ℤ) * h4 + h3 + (m : ℤ) * hy
  · have hN' : N = h * (m * h + 2) := by rw [hNd]; push_cast; ring
    rw [hN'] at h4 ⊢
    linear_combination h4 + hy

include H hh hm in
/-- **the number of facets** -/
theorem fac_count {F : Finset (Finset P)} (hF : ∀ c, c ∈ F ↔ Fac pt h m c) : F.card = 2 * h * (m * h + 2) * (2 * m + h) := by
  set N := h * (m * h + 2) with hN
  let D1 : Finset (ℕ × ℕ × ℕ) := Finset.range 2 ×ˢ Finset.range N ×ˢ Finset.range (2 * m + 1)
  let D2 : Finset (ℕ × ℕ × ℕ) := Finset.range 2 ×ˢ Finset.range N ×ˢ Finset.range (h - 1)
  let sg : ℕ → ℤ := fun e => 1 - 2 * e
  let f1 : ℕ × ℕ × ℕ → Finset P := fun p => quad pt (m * p.2.1 + p.1) p.2.1 ((p.2.2 : ℤ) - m)
  let f2 : ℕ × ℕ × ℕ → Finset P := fun p => strip pt m (m * p.2.1 + (0 : ℕ)) p.2.1 (sg p.1) ((p.2.2 : ℤ) + 1)
  have hsg : ∀ e, e < 2 → sg e = 1 ∨ sg e = -1 := by
    intro e he
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · left; rfl
    · right; rfl
  have e : F = D1.image f1 ∪ D2.image f2 := by
    ext c
    rw [hF, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨T, j, B, b1, b2, rfl⟩ | ⟨T, j, s, i, hs, i1, i2, rfl⟩)
      · left
        obtain ⟨d, x, hd, hx, -, hp⟩ := bp_sur H hh T j
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ B + m)
        refine ⟨(d, x, n), ?_, ?_⟩
        · simp only [D1, Finset.mem_product, Finset.mem_range]; exact ⟨hd, hx, by omega⟩
        · simp only [f1]; rw [quad_shift H hp, ← hn]; congr 1; ring
      · right
        have key : ∀ T j i : ℤ, 1 ≤ i → i ≤ (h : ℤ) - 1 → (T - m * j) % 2 = 0 → ∃ a ∈ D2, f2 a = strip pt m T j s i := by
          intro T j i i1 i2 hp0
          obtain ⟨d, x, hd, hx, hd', hp⟩ := bp_sur H hh T j
          obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i - 1)
          have d0 : d = 0 := by omega
          subst d0
          obtain ⟨e, he, hse⟩ : ∃ e, e < 2 ∧ sg e = s := by
            rcases hs with rfl | rfl
            · exact ⟨0, by norm_num, rfl⟩
            · exact ⟨1, by norm_num, rfl⟩
          refine ⟨(e, x, n), ?_, ?_⟩
          · simp only [D2, Finset.mem_product, Finset.mem_range]; exact ⟨he, hx, by omega⟩
          · simp only [f2]; rw [strip_shift H hp, hse, ← hn]; congr 1; ring
        rcases Int.emod_two_eq_zero_or_one (T - m * j) with hp | hp
        · exact key T j i i1 i2 hp
        · rw [strip_flip H hs]
          refine key _ _ _ (by omega) (by omega) ?_
          obtain ⟨z, hz⟩ : ∃ z, s = 1 + 2 * z := by rcases hs with rfl | rfl; exacts [⟨0, by ring⟩, ⟨-1, by ring⟩]
          rw [show T + (m * i + 1) - m * (j + s * i) = (T - m * j) + 1 + 2 * (-(m * i * z)) by rw [hz]; ring]
          omega
    · rintro (⟨⟨d, x, n⟩, hp, rfl⟩ | ⟨⟨e, x, n⟩, hp, rfl⟩)
      · simp only [D1, Finset.mem_product, Finset.mem_range] at hp
        exact Or.inl ⟨_, _, (n : ℤ) - m, by omega, by omega, rfl⟩
      · simp only [D2, Finset.mem_product, Finset.mem_range] at hp
        exact Or.inr ⟨_, _, sg e, (n : ℤ) + 1, hsg e hp.1, by omega, by omega, rfl⟩
  have i1 : Set.InjOn f1 D1 := by
    rintro ⟨d, x, n⟩ hp ⟨d', x', n'⟩ hp' e
    simp only [D1, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hp'
    have e' : quad pt (m * (x : ℤ) + (d : ℤ)) x ((n : ℤ) - m) = quad pt (m * (x' : ℤ) + (d' : ℤ)) x' ((n' : ℤ) - m) := e
    obtain ⟨g1, g2⟩ := quad_inj H hh hm (by omega) (by omega) (by omega) (by omega) e'
    obtain ⟨g3, g4⟩ := bp_inj H hh hp.1 hp'.1 hp.2.1 hp'.2.1 g1
    have g5 : n = n' := by omega
    rw [g3, g4, g5]
  have i2 : Set.InjOn f2 D2 := by
    rintro ⟨d, x, n⟩ hp ⟨d', x', n'⟩ hp' e
    simp only [D2, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hp'
    have e' : strip pt m (m * (x : ℤ) + (0 : ℕ)) x (sg d) ((n : ℤ) + 1) = strip pt m (m * (x' : ℤ) + (0 : ℕ)) x' (sg d') ((n' : ℤ) + 1) := e
    obtain ⟨g1, g2, g3⟩ := strip_inj H hh hm (hsg _ hp'.1) (hsg _ hp.1) (by omega) (by omega) (by omega) (by omega) ⟨0, by push_cast; ring⟩ e'
    obtain ⟨-, g4⟩ := bp_inj H hh two_pos two_pos hp.2.1 hp'.2.1 g1
    have g5 : n = n' := by omega
    have g6 : d = d' := by simp only [sg] at g2; omega
    rw [g4, g5, g6]
  have dj : Disjoint (D1.image f1) (D2.image f2) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨⟨d, x, n⟩, hp, e⟩ := Finset.mem_image.1 h2
    simp only [D2, Finset.mem_product, Finset.mem_range] at hp
    have e' : strip pt m (m * (x : ℤ) + (0 : ℕ)) x (sg d) ((n : ℤ) + 1) = quad pt (m * p.2.1 + p.1) p.2.1 ((p.2.2 : ℤ) - m) := e
    exact quad_ne_strip H hh (hsg d hp.1) (by omega) (by omega) e'.symm
  rw [e, Finset.card_union_of_disjoint dj, Finset.card_image_of_injOn i1, Finset.card_image_of_injOn i2]
  simp only [D1, D2, Finset.card_product, Finset.card_range]
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  rw [hN, Nat.add_sub_cancel]
  ring

end Count

end FUSSI2

namespace FUSSI2

open F1 F74

/-! ## 9. Transport, the symmetries of the facets, the two copies -/

section Num

theorem ry_eq {h m : ℕ} (hh : 3 ≤ h) (T j T' j' : ℤ) : ry (Real.pi / h) (Real.pi / (m * h + 2)) T j = ry (Real.pi / h) (Real.pi / (m * h + 2)) T' j' ↔
    ∃ a b : ℤ, T' = T + a * (m * h + 2) ∧ j' = j + a * h + 2 * b * h := by
  have hp := Real.pi_pos
  have hh' : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hL : (0 : ℝ) < (m : ℝ) * h + 2 := by positivity
  have shψ : ∀ (x c : ℤ), ((x + c * h : ℤ) : ℝ) * (Real.pi / h) = x * (Real.pi / h) + c * Real.pi := fun x c => by push_cast; field_simp
  have shφ : ∀ (x c : ℤ), ((x + c * (m * h + 2) : ℤ) : ℝ) * (Real.pi / (m * h + 2)) = x * (Real.pi / (m * h + 2)) + c * Real.pi := fun x c => by push_cast; field_simp
  have sq1 : ∀ c : ℤ, (-1 : ℝ) ^ c * (-1 : ℝ) ^ c = 1 := fun c => by rw [← mul_zpow]; norm_num
  constructor
  · intro e
    have c1 := congrArg (fun v : E4 => v.1.1) e
    have c2 := congrArg (fun v : E4 => v.1.2) e
    have c3 := congrArg (fun v : E4 => v.2.1) e
    have c4 := congrArg (fun v : E4 => v.2.2) e
    simp only [ry] at c1 c2 c3 c4
    have s0 : Real.sin (((j' - j : ℤ) : ℝ) * (Real.pi / h)) = 0 := by
      rw [Int.cast_sub, sub_mul, Real.sin_sub]
      have t := Real.sin_sq_add_cos_sq ((T' : ℝ) * (Real.pi / (m * h + 2)))
      set S := Real.sin (j' * (Real.pi / h)) * Real.cos (j * (Real.pi / h)) - Real.cos (j' * (Real.pi / h)) * Real.sin (j * (Real.pi / h))
      have k1 : S * Real.cos (T' * (Real.pi / (m * h + 2))) = 0 := by simp only [S]; linear_combination Real.sin (j * (Real.pi / h)) * c1 - Real.cos (j * (Real.pi / h)) * c2
      have k2 : S * Real.sin (T' * (Real.pi / (m * h + 2))) = 0 := by simp only [S]; linear_combination Real.sin (j * (Real.pi / h)) * c3 - Real.cos (j * (Real.pi / h)) * c4
      linear_combination Real.sin (T' * (Real.pi / (m * h + 2))) * k2 + Real.cos (T' * (Real.pi / (m * h + 2))) * k1 - S * t
    obtain ⟨c, hc⟩ := Real.sin_eq_zero_iff.1 s0
    have ej : j' = j + c * h := by
      have : ((j' - j : ℤ) : ℝ) = c * h := by
        have h2 : (c : ℝ) * Real.pi * h = ((j' - j : ℤ) : ℝ) * Real.pi := by rw [hc]; field_simp
        exact (mul_right_cancel₀ hp.ne' (by linarith : (c : ℝ) * h * Real.pi = ((j' - j : ℤ) : ℝ) * Real.pi)).symm
      have h3 : j' - j = c * h := by exact_mod_cast this
      linarith
    subst ej
    rw [shψ, Real.cos_add_int_mul_pi] at c1 c3
    rw [shψ, Real.sin_add_int_mul_pi] at c2 c4
    have t := Real.sin_sq_add_cos_sq ((j : ℝ) * (Real.pi / h))
    have g1 : Real.cos (T * (Real.pi / (m * h + 2))) = (-1) ^ c * Real.cos (T' * (Real.pi / (m * h + 2))) := by
      linear_combination Real.cos (j * (Real.pi / h)) * c1 + Real.sin (j * (Real.pi / h)) * c2 + ((-1) ^ c * Real.cos (T' * (Real.pi / (m * h + 2))) - Real.cos (T * (Real.pi / (m * h + 2)))) * t
    have g2 : Real.sin (T * (Real.pi / (m * h + 2))) = (-1) ^ c * Real.sin (T' * (Real.pi / (m * h + 2))) := by
      linear_combination Real.cos (j * (Real.pi / h)) * c3 + Real.sin (j * (Real.pi / h)) * c4 + ((-1) ^ c * Real.sin (T' * (Real.pi / (m * h + 2))) - Real.sin (T * (Real.pi / (m * h + 2)))) * t
    have s1 : Real.sin (((T' - T : ℤ) : ℝ) * (Real.pi / (m * h + 2))) = 0 := by
      rw [Int.cast_sub, sub_mul, Real.sin_sub, g1, g2]; ring
    have t' := Real.sin_sq_add_cos_sq ((T' : ℝ) * (Real.pi / (m * h + 2)))
    have s2 : Real.cos (((T' - T : ℤ) : ℝ) * (Real.pi / (m * h + 2))) = (-1) ^ c := by
      rw [Int.cast_sub, sub_mul, Real.cos_sub, g1, g2]; linear_combination (-1) ^ c * t'
    obtain ⟨d, hd⟩ := Real.sin_eq_zero_iff.1 s1
    have eT : T' = T + d * (m * h + 2) := by
      have : ((T' - T : ℤ) : ℝ) = d * (m * h + 2) := by
        have h2 : (d : ℝ) * Real.pi * (m * h + 2) = ((T' - T : ℤ) : ℝ) * Real.pi := by rw [hd]; field_simp
        exact (mul_right_cancel₀ hp.ne' (by linarith : (d : ℝ) * (m * h + 2) * Real.pi = ((T' - T : ℤ) : ℝ) * Real.pi)).symm
      have h3 : T' - T = d * (m * h + 2) := by exact_mod_cast this
      linarith
    rw [← hd, Real.cos_int_mul_pi] at s2
    have par : ∃ r, d = c + 2 * r := by
      rcases Int.even_or_odd d with h1 | h1 <;> rcases Int.even_or_odd c with h2 | h2
      · obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2; exact ⟨x - y, by omega⟩
      · rw [h1.neg_one_zpow, h2.neg_one_zpow] at s2; norm_num at s2
      · rw [h1.neg_one_zpow, h2.neg_one_zpow] at s2; norm_num at s2
      · obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2; exact ⟨x - y, by omega⟩
    obtain ⟨r, hr⟩ := par
    exact ⟨d, -r, eT, by rw [hr]; ring⟩
  · rintro ⟨a, b, rfl, rfl⟩
    rw [show j + a * h + 2 * b * h = j + (a + 2 * b) * h by ring]
    have e2 : (-1 : ℝ) ^ (a + 2 * b) = (-1) ^ a := by rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
    unfold ry
    rw [shψ, shφ, Real.cos_add_int_mul_pi, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, e2]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · dsimp only; linear_combination -(Real.cos (j * (Real.pi / h)) * Real.cos (T * (Real.pi / (m * h + 2)))) * sq1 a
    · dsimp only; linear_combination -(Real.sin (j * (Real.pi / h)) * Real.cos (T * (Real.pi / (m * h + 2)))) * sq1 a
    · dsimp only; linear_combination -(Real.cos (j * (Real.pi / h)) * Real.sin (T * (Real.pi / (m * h + 2)))) * sq1 a
    · dsimp only; linear_combination -(Real.sin (j * (Real.pi / h)) * Real.sin (T * (Real.pi / (m * h + 2)))) * sq1 a

end Num

/-- a complete fan is transported by a linear equivalence -/
theorem fan_equiv {U U' ι : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U'] [LinearOrder ι] (f : U ≃ₗ[ℝ] U') {ρ : ι → U} {ρ' : ι → U'} {Φ : Finset (Finset ι)}
    (hρ : ∀ a, ρ' a = f (ρ a)) (hF : IsCompleteFan ⊤ ρ Φ) : IsCompleteFan ⊤ ρ' Φ := by
  obtain ⟨h1, -, h3, h4, h5⟩ := hF
  have key : ∀ c x, x ∈ coneOf ρ' c ↔ f.symm x ∈ coneOf ρ c := by
    intro c x
    have hs : ∀ l : ι → ℝ, ∑ a ∈ c, l a • ρ' a = f (∑ a ∈ c, l a • ρ a) := fun l => by
      rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hρ, map_smul]
    constructor
    · rintro ⟨l, hl, hx⟩; exact ⟨l, hl, by rw [hx, hs, f.symm_apply_apply]⟩
    · rintro ⟨l, hl, hx⟩; exact ⟨l, hl, by rw [hs, ← hx, f.apply_symm_apply]⟩
  refine ⟨h1, fun _ _ _ _ => Submodule.mem_top, fun c hc => ?_, fun c hc c' hc' => ?_, fun x _ => ?_⟩
  · have := (h3 c hc).map' f.toLinearMap (LinearEquiv.ker f)
    have e : (fun a : c => ρ' (a : ι)) = f.toLinearMap ∘ fun a : c => ρ (a : ι) := funext fun a => hρ _
    rw [e]; exact this
  · ext x
    rw [Set.mem_inter_iff, key, key, key, ← Set.mem_inter_iff, h4 c hc c' hc']
  · obtain ⟨c, hc, h⟩ := h5 (f.symm x) Submodule.mem_top
    exact ⟨c, hc, (key c x).2 h⟩

section Sym
variable {P : Type} [LinearOrder P] {ρ : P → E4} {h m : ℕ} {pt : ℤ → ℤ → P}

/-- the signed affine maps of the lattice keep the facets -/
theorem fac_map {τ : P → P} {ε s a d : ℤ} (hε : ε = 1 ∨ ε = -1) (hs : s = 1 ∨ s = -1) (hτ : ∀ T j, τ (pt T j) = pt (ε * T + a) (s * j + d)) {c : Finset P} (hc : Fac pt h m c) :
    Fac pt h m (c.image τ) := by
  rcases hc with ⟨T, j, B, b1, b2, rfl⟩ | ⟨T, j, s', i, hs', i1, i2, rfl⟩
  · left
    have e0 : (quad pt T j B).image τ = {pt (ε * T + a) (s * j + d), pt (ε * (T + 1) + a) (s * j + d), pt (ε * (T + B) + a) (s * (j + 1) + d), pt (ε * (T + B + 1) + a) (s * (j + 1) + d)} := by
      unfold quad; simp only [Finset.image_insert, Finset.image_singleton, hτ]
    rw [e0]
    rcases hε with rfl | rfl <;> rcases hs with rfl | rfl
    · refine ⟨T + a, j + d, B, b1, b2, ?_⟩
      unfold quad
      rw [show 1 * T + a = T + a by ring, show 1 * (T + 1) + a = T + a + 1 by ring, show 1 * (T + B) + a = T + a + B by ring, show 1 * (T + B + 1) + a = T + a + B + 1 by ring,
        show 1 * j + d = j + d by ring, show 1 * (j + 1) + d = j + d + 1 by ring]
    · refine ⟨T + B + a, -j - 1 + d, -B, by omega, by omega, ?_⟩
      unfold quad
      rw [show 1 * T + a = T + B + a + -B by ring, show 1 * (T + 1) + a = T + B + a + -B + 1 by ring, show 1 * (T + B) + a = T + B + a by ring, show 1 * (T + B + 1) + a = T + B + a + 1 by ring,
        show -1 * j + d = -j - 1 + d + 1 by ring, show -1 * (j + 1) + d = -j - 1 + d by ring]
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine ⟨-T - 1 + a, j + d, -B, by omega, by omega, ?_⟩
      unfold quad
      rw [show -1 * T + a = -T - 1 + a + 1 by ring, show -1 * (T + 1) + a = -T - 1 + a by ring, show -1 * (T + B) + a = -T - 1 + a + -B + 1 by ring, show -1 * (T + B + 1) + a = -T - 1 + a + -B by ring,
        show 1 * j + d = j + d by ring, show 1 * (j + 1) + d = j + d + 1 by ring]
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine ⟨-T - B - 1 + a, -j - 1 + d, B, by omega, by omega, ?_⟩
      unfold quad
      rw [show -1 * T + a = -T - B - 1 + a + B + 1 by ring, show -1 * (T + 1) + a = -T - B - 1 + a + B by ring, show -1 * (T + B) + a = -T - B - 1 + a + 1 by ring,
        show -1 * (T + B + 1) + a = -T - B - 1 + a by ring, show -1 * j + d = -j - 1 + d + 1 by ring, show -1 * (j + 1) + d = -j - 1 + d by ring]
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · right
    have e0 : (strip pt m T j s' i).image τ = {pt (ε * T + a) (s * j + d), pt (ε * (T + m) + a) (s * (j + s') + d), pt (ε * (T + (m * i + 1)) + a) (s * (j + s' * i) + d),
        pt (ε * (T + (m * (i + 1) + 1)) + a) (s * (j + s' * (i + 1)) + d)} := by
      unfold strip; simp only [Finset.image_insert, Finset.image_singleton, hτ]
    rw [e0]
    have hss : s * s' = 1 ∨ s * s' = -1 := by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
    rcases hε with rfl | rfl
    · refine ⟨T + a, s * j + d, s * s', i, hss, i1, i2, ?_⟩
      unfold strip
      rw [show 1 * T + a = T + a by ring, show 1 * (T + m) + a = T + a + m by ring, show 1 * (T + (m * i + 1)) + a = T + a + (m * i + 1) by ring,
        show 1 * (T + (m * (i + 1) + 1)) + a = T + a + (m * (i + 1) + 1) by ring, show s * (j + s') + d = s * j + d + s * s' by ring,
        show s * (j + s' * i) + d = s * j + d + s * s' * i by ring, show s * (j + s' * (i + 1)) + d = s * j + d + s * s' * (i + 1) by ring]
    · refine ⟨-T - (m * (i + 1) + 1) + a, s * (j + s' * (i + 1)) + d, -(s * s'), i, by omega, i1, i2, ?_⟩
      unfold strip
      rw [show -1 * T + a = -T - (m * (i + 1) + 1) + a + (m * (i + 1) + 1) by ring, show -1 * (T + m) + a = -T - (m * (i + 1) + 1) + a + (m * i + 1) by ring,
        show -1 * (T + (m * i + 1)) + a = -T - (m * (i + 1) + 1) + a + m by ring, show -1 * (T + (m * (i + 1) + 1)) + a = -T - (m * (i + 1) + 1) + a by ring,
        show s * (j + s' * i) + d = s * (j + s' * (i + 1)) + d + -(s * s') by ring, show s * (j + s') + d = s * (j + s' * (i + 1)) + d + -(s * s') * i by ring,
        show s * j + d = s * (j + s' * (i + 1)) + d + -(s * s') * (i + 1) by ring]
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- the points of a facet with one parity are in one edge -/
theorem half_edge {cp : P → Bool} (hcp : ∀ T j, cp (pt T j) = decide ((T - m * j) % 2 = 1)) {c : Finset P} (hc : Fac pt h m c) (b : Bool) :
    ∃ T j B k : ℤ, -(m : ℤ) ≤ B ∧ B ≤ m ∧ B = m + 2 * k ∧ ∀ a ∈ c, cp a = b → a = pt T j ∨ a = pt (T + B) (j + 1) := by
  have flip : ∀ {T j T' j' : ℤ} (r : ℤ), T' - m * j' = T - m * j + 2 * r + 1 → cp (pt T' j') = !cp (pt T j) := by
    intro T j T' j' r hr
    rw [hcp, hcp, hr]
    rcases Int.emod_two_eq_zero_or_one (T - m * j) with h0 | h0
    · rw [show (T - m * j + 2 * r + 1) % 2 = 1 by omega, h0]; rfl
    · rw [show (T - m * j + 2 * r + 1) % 2 = 0 by omega, h0]; rfl
  have nb : ∀ {x y : Bool}, x = y → (!x) = y → False := by decide
  -- four points in two edges
  have two : ∀ {T₁ j₁ B₁ k₁ T₂ j₂ B₂ k₂ : ℤ} {p q r t : P}, -(m : ℤ) ≤ B₁ → B₁ ≤ m → B₁ = m + 2 * k₁ → -(m : ℤ) ≤ B₂ → B₂ ≤ m → B₂ = m + 2 * k₂ →
      ({p, q} : Finset P) = {pt T₁ j₁, pt (T₁ + B₁) (j₁ + 1)} → ({r, t} : Finset P) = {pt T₂ j₂, pt (T₂ + B₂) (j₂ + 1)} → cp q = cp p → cp r = (!cp p) → cp t = (!cp p) →
      ∃ T j B k : ℤ, -(m : ℤ) ≤ B ∧ B ≤ m ∧ B = m + 2 * k ∧ ∀ a ∈ ({p, q, r, t} : Finset P), cp a = b → a = pt T j ∨ a = pt (T + B) (j + 1) := by
    intro T₁ j₁ B₁ k₁ T₂ j₂ B₂ k₂ p q r t g1 g2 g3 g4 g5 g6 e1 e2 c1 c2 c3
    by_cases hb : cp p = b
    · refine ⟨T₁, j₁, B₁, k₁, g1, g2, g3, fun a ha hab => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      have : a ∈ ({p, q} : Finset P) := by
        rcases ha with rfl | rfl | rfl | rfl
        · simp
        · simp
        · rw [c2] at hab; exact (nb hb hab).elim
        · rw [c3] at hab; exact (nb hb hab).elim
      rw [e1] at this; simpa using this
    · refine ⟨T₂, j₂, B₂, k₂, g4, g5, g6, fun a ha hab => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      have : a ∈ ({r, t} : Finset P) := by
        rcases ha with rfl | rfl | rfl | rfl
        · exact absurd hab hb
        · rw [c1] at hab; exact absurd hab hb
        · simp
        · simp
      rw [e2] at this; simpa using this
  have same : ∀ {T j T' j' : ℤ} (r : ℤ), T' - m * j' = T - m * j + 2 * r → cp (pt T' j') = cp (pt T j) := by
    intro T j T' j' r hr
    rw [hcp, hcp, hr, show (T - m * j + 2 * r) % 2 = (T - m * j) % 2 by omega]
  rcases hc with ⟨T, j, B, b1, b2, rfl⟩ | ⟨T, j, s, i, hs, i1, i2, rfl⟩
  · obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, B = m + 2 * k ∨ B = m + 2 * k + 1 := ⟨(B - m) / 2, by omega⟩
    · have := two (T₁ := T) (j₁ := j) (B₁ := B) (k₁ := k) (T₂ := T + 1) (j₂ := j) (B₂ := B) (k₂ := k) (p := pt T j) (q := pt (T + B) (j + 1)) (r := pt (T + 1) j) (t := pt (T + B + 1) (j + 1))
        b1 b2 hk b1 b2 hk rfl (by rw [show T + 1 + B = T + B + 1 by ring]) (same k (by rw [hk]; ring)) (flip 0 (by ring)) (flip k (by rw [hk]; ring))
      have e : quad pt T j B = {pt T j, pt (T + B) (j + 1), pt (T + 1) j, pt (T + B + 1) (j + 1)} := (quad_a T j B).symm
      rw [e]; exact this
    · have := two (T₁ := T) (j₁ := j) (B₁ := B + 1) (k₁ := k + 1) (T₂ := T + 1) (j₂ := j) (B₂ := B - 1) (k₂ := k) (p := pt T j) (q := pt (T + B + 1) (j + 1)) (r := pt (T + 1) j) (t := pt (T + B) (j + 1))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [show T + (B + 1) = T + B + 1 by ring]) (by rw [show T + 1 + (B - 1) = T + B by ring]) (same (k + 1) (by rw [hk]; ring)) (flip 0 (by ring)) (flip k (by rw [hk]; ring))
      have e : quad pt T j B = {pt T j, pt (T + B + 1) (j + 1), pt (T + 1) j, pt (T + B) (j + 1)} := by
        unfold quad; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [e]; exact this
  · rcases hs with rfl | rfl
    · exact two (T₁ := T) (j₁ := j) (B₁ := m) (k₁ := 0) (T₂ := T + (m * i + 1)) (j₂ := j + 1 * i) (B₂ := m) (k₂ := 0) (by omega) le_rfl (by ring) (by omega) le_rfl (by ring) rfl
        (by rw [show T + (m * i + 1) + m = T + (m * (i + 1) + 1) by ring, show j + 1 * i + 1 = j + 1 * (i + 1) by ring]) (same 0 (by ring)) (flip 0 (by ring)) (flip 0 (by ring))
    · exact two (T₁ := T + m) (j₁ := j + -1) (B₁ := -m) (k₁ := -m) (T₂ := T + (m * (i + 1) + 1)) (j₂ := j + -1 * (i + 1)) (B₂ := -m) (k₂ := -m) le_rfl (by omega) (by ring) le_rfl (by omega) (by ring)
        (by rw [Finset.pair_comm, show T + m + -(m : ℤ) = T by ring, show j + -1 + 1 = j by ring])
        (by rw [Finset.pair_comm, show T + (m * (i + 1) + 1) + -(m : ℤ) = T + (m * i + 1) by ring, show j + -1 * (i + 1) + 1 = j + -1 * i by ring]) (same m (by ring)) (flip (m * i) (by ring)) (flip (m * (i + 1)) (by ring))

end Sym

end FUSSI2

namespace FUSSI2

open F1 F16 F74

/-! ## 10. The dihedral group on the plane -/

section Dih
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "bl" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the two nodes; the order of the Coxeter element is the entry of the Coxeter matrix, and it is at least 3 -/
theorem nodes (hirr : IsIrreducible M) (hB : Fintype.card B = 2) (χ : Bicolouring cs) : ∃ k j : B, χ.colour k = false ∧ χ.colour j = true ∧ k ≠ j ∧ (∀ i, i = k ∨ i = j) ∧
    χ.order = M k j ∧ 3 ≤ χ.order ∧ χ.prod false = cs.simple k ∧ χ.prod true = cs.simple j := by
  obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hB)
  have hall : ∀ i, i = x ∨ i = y := fun i => by have := Finset.mem_univ i; rw [hu] at this; simpa using this
  have hadj : (coxeterGraph M).Adj x y := by
    by_contra hn
    have hbot : coxeterGraph M = ⊥ := by
      ext a b
      rw [SimpleGraph.bot_adj, iff_false]
      intro h
      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
      · exact h.ne rfl
      · exact hn h
      · exact hn h.symm
      · exact h.ne rfl
    have := hirr.2.preconnected x y
    rw [hbot, SimpleGraph.reachable_bot] at this
    exact hxy this
  have main : ∀ k j : B, (coxeterGraph M).Adj k j → χ.colour k = false → χ.colour j = true → (∀ i, i = k ∨ i = j) → k ≠ j ∧ χ.order = M k j ∧ 3 ≤ χ.order ∧ χ.prod false = cs.simple k ∧ χ.prod true = cs.simple j := by
    intro k j h ck cj hkj
    have hne := h.ne
    have p1 : χ.prod false = cs.simple k := by
      unfold Bicolouring.prod
      have : Finset.univ.filter (fun i => χ.colour i = false) = {k} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases hkj i with rfl | rfl
        · simp [ck]
        · simp [cj, hne.symm]
      exact (Finset.noncommProd_congr this (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)
    have p2 : χ.prod true = cs.simple j := by
      unfold Bicolouring.prod
      have : Finset.univ.filter (fun i => χ.colour i = true) = {j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases hkj i with rfl | rfl
        · simp [ck, hne]
        · simp [cj]
      exact (Finset.noncommProd_congr this (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)
    have ho : χ.order = M k j := by
      unfold Bicolouring.order
      rw [p1, p2, F16.Glue.orderOf_simple_mul_simple, M.symmetric]
    have h2 := SGINST.two_le_order cs χ hirr
    have h3 : M k j ≠ 2 := by
      rcases (SimpleGraph.fromRel_adj _ k j).mp h with ⟨-, h' | h'⟩
      · exact h'
      · rwa [M.symmetric] at h'
    exact ⟨hne, ho, by omega, p1, p2⟩
  have hc := F16.Glue.colour_ne_of_adj χ hadj
  cases hx : χ.colour x <;> cases hy : χ.colour y
  · rw [hx, hy] at hc; exact absurd rfl hc
  · obtain ⟨h1, h2, h3, h4, h5⟩ := main x y hadj hx hy hall
    exact ⟨x, y, hx, hy, h1, hall, h2, h3, h4, h5⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := main y x hadj.symm hy hx (fun i => (hall i).symm)
    exact ⟨y, x, hy, hx, h1, fun i => (hall i).symm, h2, h3, h4, h5⟩
  · rw [hx, hy] at hc; exact absurd rfl hc

include cs in
theorem weight_pair (i j : B) : bl (simpleRoot j) (TWM.fundW M i) = if j = i then 1 / 2 else 0 := by
  have g : ∀ x k, TWM.corootPair M x k = 2 * bl (simpleRoot k) x := fun x k => by
    unfold TWM.corootPair
    rw [F16.Glue.geometricForm_simpleRoot_self, div_one, F16.Glue.geometricForm_comm]
  have spec : ∃ x : B →₀ ℝ, ∀ k : B, TWM.corootPair M x k = if k = i then 1 else 0 := by
    obtain ⟨ω, hω⟩ := F24.Glue.exists_isFundamentalWeights cs
    refine ⟨(2 : ℝ)⁻¹ • ω i, fun k => ?_⟩
    have hk : bl (simpleRoot k) (ω i) = if k = i then 1 else 0 := hω i k
    rw [g, map_smul, hk]; split_ifs <;> simp
  have hj : TWM.corootPair M (TWM.fundW M i) j = if j = i then 1 else 0 := by
    have := Classical.epsilon_spec spec j
    unfold TWM.fundW
    convert this
  rw [g] at hj
  split_ifs at hj ⊢ <;> linarith

variable {k j : B} (hkj : k ≠ j) (hall : ∀ i, i = k ∨ i = j) {h : ℕ} (hM : M k j = h) (hh : 3 ≤ h)

/-- the second basis vector of the plane -/
noncomputable def fv (M : CoxeterMatrix B) (k j : B) (h : ℕ) : B →₀ ℝ := (Real.sin (Real.pi / h))⁻¹ • (TWM.fundW M j - Real.cos (Real.pi / h) • TWM.fundW M k)

/-- the vector at the angle `iπ/h` -/
noncomputable def ev (M : CoxeterMatrix B) (k j : B) (h : ℕ) (i : ℤ) : B →₀ ℝ := Real.cos (i * (Real.pi / h)) • TWM.fundW M k + Real.sin (i * (Real.pi / h)) • fv M k j h

include hh in
theorem sψ : 0 < Real.sin (Real.pi / h) := (sin_pos_ang (h := h) (m := 1) le_rfl hh).1

include hh in
theorem ev_zero : ev M k j h 0 = TWM.fundW M k := by unfold ev; simp

include hh in
theorem fv_eq : TWM.fundW M j = Real.cos (Real.pi / h) • TWM.fundW M k + Real.sin (Real.pi / h) • fv M k j h := by
  unfold fv
  rw [smul_smul, mul_inv_cancel₀ (sψ hh).ne', one_smul]; abel

include hh in
theorem ev_one : ev M k j h 1 = TWM.fundW M j := by rw [fv_eq (M := M) (k := k) (j := j) hh]; unfold ev; simp

include cs hkj hh in
theorem pair_k (i : ℤ) : bl (simpleRoot k) (ev M k j h i) = (Real.cos (i * (Real.pi / h)) - Real.sin (i * (Real.pi / h)) * ((Real.sin (Real.pi / h))⁻¹ * Real.cos (Real.pi / h))) / 2 ∧
    bl (simpleRoot j) (ev M k j h i) = Real.sin (i * (Real.pi / h)) * (Real.sin (Real.pi / h))⁻¹ / 2 := by
  unfold ev fv
  simp only [map_add, map_sub, map_smul, smul_eq_mul, weight_pair cs, if_true, if_neg hkj, if_neg hkj.symm]
  constructor <;> ring

include cs hall hkj hM hh in
/-- the simple roots -/
theorem roots_eq : simpleRoot k = (2 : ℝ) • TWM.fundW M k - (2 * Real.cos (Real.pi / h)) • TWM.fundW M j ∧
    simpleRoot j = (2 : ℝ) • TWM.fundW M j - (2 * Real.cos (Real.pi / h)) • TWM.fundW M k := by
  have hM' : M j k = h := by rw [M.symmetric]; exact hM
  constructor
  · rw [← sub_eq_zero]
    refine F9.EO.eq_zero_of_form_eq_zero cs fun i => ?_
    change bl (simpleRoot i) _ = 0
    simp only [map_sub, map_smul, smul_eq_mul, weight_pair cs]
    rcases hall i with rfl | rfl
    · rw [F16.Glue.geometricForm_simpleRoot_self]; simp [hkj]
    · rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM']; simp [hkj.symm]; ring
  · rw [← sub_eq_zero]
    refine F9.EO.eq_zero_of_form_eq_zero cs fun i => ?_
    change bl (simpleRoot i) _ = 0
    simp only [map_sub, map_smul, smul_eq_mul, weight_pair cs]
    rcases hall i with rfl | rfl
    · rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]; simp [hkj]; ring
    · rw [F16.Glue.geometricForm_simpleRoot_self]; simp [hkj.symm]

include hall hkj hM hh in
/-- the two simple reflections are `i ↦ 2 - i` and `i ↦ -i` on the angles -/
theorem refl_ev (i : ℤ) : σ (cs.simple k) (ev M k j h i) = ev M k j h (2 - i) ∧ σ (cs.simple j) (ev M k j h i) = ev M k j h (-i) := by
  obtain ⟨r1, r2⟩ := roots_eq cs hkj hall hM hh
  obtain ⟨p1, p2⟩ := pair_k cs hkj hh i
  have s0 := (sψ (h := h) hh).ne'
  have t := Real.sin_sq_add_cos_sq (Real.pi / h)
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, p1, p2, r1, r2, fv_eq (M := M) (k := k) (j := j) hh]
  unfold ev
  have a1 : Real.cos (((2 - i : ℤ) : ℝ) * (Real.pi / h)) = (2 * Real.cos (Real.pi / h) ^ 2 - 1) * Real.cos (i * (Real.pi / h)) + 2 * Real.sin (Real.pi / h) * Real.cos (Real.pi / h) * Real.sin (i * (Real.pi / h)) := by
    rw [show ((2 - i : ℤ) : ℝ) * (Real.pi / h) = 2 * (Real.pi / h) - i * (Real.pi / h) by push_cast; ring, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
  have a2 : Real.sin (((2 - i : ℤ) : ℝ) * (Real.pi / h)) = 2 * Real.sin (Real.pi / h) * Real.cos (Real.pi / h) * Real.cos (i * (Real.pi / h)) - (2 * Real.cos (Real.pi / h) ^ 2 - 1) * Real.sin (i * (Real.pi / h)) := by
    rw [show ((2 - i : ℤ) : ℝ) * (Real.pi / h) = 2 * (Real.pi / h) - i * (Real.pi / h) by push_cast; ring, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]
  have a3 : Real.cos (((-i : ℤ) : ℝ) * (Real.pi / h)) = Real.cos (i * (Real.pi / h)) := by rw [show ((-i : ℤ) : ℝ) * (Real.pi / h) = -(i * (Real.pi / h)) by push_cast; ring, Real.cos_neg]
  have a4 : Real.sin (((-i : ℤ) : ℝ) * (Real.pi / h)) = -Real.sin (i * (Real.pi / h)) := by rw [show ((-i : ℤ) : ℝ) * (Real.pi / h) = -(i * (Real.pi / h)) by push_cast; ring, Real.sin_neg]
  rw [a1, a2, a3, a4]
  generalize Real.sin (Real.pi / h) = S at *
  generalize Real.cos (Real.pi / h) = C at *
  generalize Real.sin (i * (Real.pi / h)) = x at *
  generalize Real.cos (i * (Real.pi / h)) = y at *
  constructor
  · match_scalars
    · field_simp; linear_combination (-2 * x * C) * t
    · field_simp; ring
  · match_scalars
    · field_simp; ring
    · field_simp; ring

include hall hkj hM hh in
/-- each element of `W` is a signed even translation of the angles -/
theorem act_ev (g : W) : ∃ s c : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i, σ g (ev M k j h i) = ev M k j h (s * i + 2 * c) := by
  refine cs.simple_induction_left (p := fun g => ∃ s c : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i, σ g (ev M k j h i) = ev M k j h (s * i + 2 * c)) g ?_ ?_
  · exact ⟨1, 0, Or.inl rfl, fun i => by rw [F16.Glue.geometricRepresentation_one_apply]; congr 1; ring⟩
  · rintro w i ⟨s, c, hs, hw⟩
    rcases hall i with rfl | rfl
    · refine ⟨-s, 1 - c, by omega, fun i' => ?_⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, hw, (refl_ev cs hkj hall hM hh _).1]; congr 1; ring
    · refine ⟨-s, -c, by omega, fun i' => ?_⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, hw, (refl_ev cs hkj hall hM hh _).2]; congr 1; ring

include hall hkj hM hh in
theorem gam_ev (n : ℤ) (i : ℤ) : σ ((cs.simple k * cs.simple j) ^ n) (ev M k j h i) = ev M k j h (i + 2 * n) := by
  have one : ∀ i, σ (cs.simple k * cs.simple j) (ev M k j h i) = ev M k j h (i + 2) := fun i => by
    rw [F16.Glue.geometricRepresentation_mul_apply, (refl_ev cs hkj hall hM hh _).2, (refl_ev cs hkj hall hM hh _).1]; congr 1; ring
  have inv : ∀ i, σ (cs.simple k * cs.simple j)⁻¹ (ev M k j h i) = ev M k j h (i - 2) := fun i => by
    have := one (i - 2)
    rw [show i - 2 + 2 = i by ring] at this
    rw [← this, F16.Glue.geometricRepresentation_inv_apply_apply]
  induction n using Int.induction_on generalizing i with
  | zero => rw [zpow_zero, F16.Glue.geometricRepresentation_one_apply]; congr 1; ring
  | succ n ih => rw [zpow_add_one, F16.Glue.geometricRepresentation_mul_apply, one, ih]; congr 1; ring
  | pred n ih => rw [zpow_sub_one, F16.Glue.geometricRepresentation_mul_apply, inv, ih]; congr 1; ring

include cs hall hkj hM hh in
/-- the form of two vectors of the plane -/
theorem form_ev : ∃ β : ℝ, 0 < β ∧ ∀ i i' : ℤ, bl (ev M k j h i) (ev M k j h i') = β * Real.cos (((i - i' : ℤ) : ℝ) * (Real.pi / h)) := by
  obtain ⟨r1, r2⟩ := roots_eq cs hkj hall hM hh
  have s0 := (sψ (h := h) hh).ne'
  have w := weight_pair cs
  have w1 := w k k
  have w2 := w k j
  have w3 := w j k
  have w4 := w j j
  rw [if_pos rfl] at w1 w4
  rw [if_neg hkj.symm] at w2
  rw [if_neg hkj] at w3
  rw [r1] at w1 w3
  rw [r2] at w2 w4
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at w1 w2 w3 w4
  have cm := F16.Glue.geometricForm_comm (M := M) (TWM.fundW M j) (TWM.fundW M k)
  have hne : TWM.fundW M k ≠ 0 := fun e => by
    have := w k k; rw [e, map_zero, if_pos rfl] at this; norm_num at this
  have pos := F16.Glue.geometricForm_pos cs (TWM.fundW M k) hne
  refine ⟨bl (TWM.fundW M k) (TWM.fundW M k), pos, fun i i' => ?_⟩
  have t := Real.sin_sq_add_cos_sq (Real.pi / h)
  unfold ev fv
  rw [Int.cast_sub, sub_mul, Real.cos_sub]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [cm] at w2 ⊢
  rw [cm] at w1
  generalize bl (TWM.fundW M k) (TWM.fundW M k) = β at *
  generalize bl (TWM.fundW M k) (TWM.fundW M j) = γ at *
  generalize bl (TWM.fundW M j) (TWM.fundW M j) = δ at *
  generalize Real.sin (Real.pi / h) = S at *
  generalize Real.cos (Real.pi / h) = C at *
  have g1 : γ = C * β := by linarith
  have g2 : δ = β := by rw [g1] at w1 w4; nlinarith
  rw [g1, g2]
  generalize Real.sin (i * (Real.pi / h)) = x
  generalize Real.sin (i' * (Real.pi / h)) = x'
  generalize Real.cos (i * (Real.pi / h)) = y
  generalize Real.cos (i' * (Real.pi / h)) = y'
  field_simp
  linear_combination (-(x * x')) * t

end Dih

end FUSSI2

namespace FUSSI2

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSPL

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-! ## 11. The bridge -/

section Bridge
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the node of the time `t` -/
def nd (k j : B) (t : ℤ) : B := if t % 2 = 0 then k else j

theorem sin_dvd {h : ℕ} (hh : 0 < h) (n : ℤ) : Real.sin (n * (Real.pi / h)) = 0 ↔ (h : ℤ) ∣ n := by
  have hp := Real.pi_pos
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h2 : (c : ℝ) * h * Real.pi = n * Real.pi := by
      have : (c : ℝ) * Real.pi * h = n * Real.pi := by rw [hc]; field_simp
      linarith
    have h3 : c * (h : ℤ) = n := by exact_mod_cast mul_right_cancel₀ hp.ne' h2
    exact ⟨c, by rw [← h3]; ring⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by push_cast; field_simp⟩

/-- what the bridge uses of the place model -/
structure PM (χ : Bicolouring cs) (m : ℕ) (k j : B) (V : ℤ → (B →₀ ℝ) → FussVtx B) : Prop where
  emp : ∅ ∈ cpfL cs χ m
  vert : ∀ t g, V t (σ g (ev M k j χ.order t)) ∈ verts (cpfL cs χ m)
  ray : ∀ t g b, FUSSRAY.ray χ m b (V t (σ g (ev M k j χ.order t))) = rotL B (((m * t + if b then 1 else 0 : ℤ) : ℝ) * (Real.pi / (m * χ.order + 2))) (σ g (ev M k j χ.order t), 0)
  sur : ∀ v ∈ verts (cpfL cs χ m), ∃ t g, v = V t (σ g (ev M k j χ.order t))
  edge : ∀ (t κ : ℤ), 0 ≤ κ → κ ≤ m → ∀ g, ({V t (σ g (ev M k j χ.order t)), V (t + 1 + κ * χ.order) (σ g (ev M k j χ.order (t + 1 + κ * χ.order)))} : Finset (FussVtx B)) ∈ cpfL cs χ m
  face : ∀ f ∈ cpfL cs χ m, f = ∅ ∨ (∃ t g, f = {V t (σ g (ev M k j χ.order t))}) ∨
    ∃ (t κ : ℤ) (g : W), 0 ≤ κ ∧ κ ≤ m ∧ f = {V t (σ g (ev M k j χ.order t)), V (t + 1 + κ * χ.order) (σ g (ev M k j χ.order (t + 1 + κ * χ.order)))}

theorem place_model (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {k j : B} (ck : χ.colour k = false) (cj : χ.colour j = true) (hkj : k ≠ j) (hall : ∀ i, i = k ∨ i = j)
    (hB : Fintype.card B = 2) (hM : M k j = χ.order) (hh : 3 ≤ χ.order) (p1 : χ.prod false = cs.simple k) (p2 : χ.prod true = cs.simple j) : ∃ V, PM cs χ m k j V := by
  classical
  obtain ⟨st, V, -, h1, -, ⟨h3a, h3b, -⟩, -, -, h6, h7⟩ := FUSSPL.unitProof_FUSSPL B W M cs hirr χ m hm
  have pl : ∀ t, IsPl χ (t, nd k j t) := by
    intro t
    unfold IsPl nd
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · simp [h, ck]
    · simp [h, cj]
  have pl' : ∀ x : ℤ × B, IsPl χ x → x = (x.1, nd k j x.1) := by
    rintro ⟨t, i⟩ hx
    unfold IsPl at hx
    unfold nd
    dsimp only at hx ⊢
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · rcases hall i with rfl | rfl
      · simp [h]
      · rw [cj, h] at hx; exact absurd hx (by decide)
    · rcases hall i with rfl | rfl
      · rw [ck, h] at hx; exact absurd hx (by decide)
      · simp [h]
  have hl : ∀ t, lv χ (t, nd k j t) = ev M k j χ.order t := by
    intro t
    unfold lv Fw nd
    dsimp only
    rw [p1, p2, F16.Glue.geometricRepresentation_mul_apply]
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · rw [if_pos h, if_pos h, F16.Glue.geometricRepresentation_one_apply, ← ev_zero (M := M) (k := k) (j := j) hh, gam_ev cs hkj hall hM hh]
      congr 1; omega
    · rw [if_neg (by omega), if_neg (by omega), ← ev_one (M := M) (k := k) (j := j) hh, (refl_ev cs hkj hall hM hh _).1, gam_ev cs hkj hall hM hh]
      congr 1; omega
  have hd : ∀ t, dv χ (t, nd k j t) = ev M k j χ.order t - ev M k j χ.order (t + 2) := by
    intro t
    rw [(h1 _ (pl t)).2.1.2.2, hl, p1, p2]
    have := gam_ev cs hkj hall hM hh 1 t
    rw [zpow_one] at this
    rw [this]; rfl
  obtain ⟨β, hβ, hform⟩ := form_ev cs hkj hall hM hh
  have pair0 : ∀ t t', F16.CoxeterMatrix.geometricForm M (dv χ (t, nd k j t)) (lv χ (t', nd k j t')) = 0 ↔ (χ.order : ℤ) ∣ t + 1 - t' := by
    intro t t'
    rw [hd, hl, map_sub, LinearMap.sub_apply, hform, hform, ← sin_dvd (by omega : 0 < χ.order)]
    have e : β * Real.cos (((t - t' : ℤ) : ℝ) * (Real.pi / χ.order)) - β * Real.cos (((t + 2 - t' : ℤ) : ℝ) * (Real.pi / χ.order)) =
        2 * β * Real.sin (Real.pi / χ.order) * Real.sin (((t + 1 - t' : ℤ) : ℝ) * (Real.pi / χ.order)) := by
      rw [show ((t - t' : ℤ) : ℝ) * (Real.pi / χ.order) = ((t + 1 - t' : ℤ) : ℝ) * (Real.pi / χ.order) - Real.pi / χ.order by push_cast; ring,
        show ((t + 2 - t' : ℤ) : ℝ) * (Real.pi / χ.order) = ((t + 1 - t' : ℤ) : ℝ) * (Real.pi / χ.order) + Real.pi / χ.order by push_cast; ring, Real.cos_sub, Real.cos_add]
      ring
    rw [e]
    have s0 := sψ (h := χ.order) hh
    constructor
    · intro h; exact (mul_eq_zero.1 h).resolve_left (by positivity)
    · intro h; rw [h, mul_zero]
  have hpos : (0 : ℤ) < χ.order := by omega
  refine ⟨fun t y => V (t, nd k j t) y, ⟨(h6 0 ∅).2 ⟨∅, 1, ⟨by simp, by simp⟩, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t g
    have := (h3a _ (pl t) g).1
    rwa [hl] at this
  · intro t g b
    have := (h3a _ (pl t) g).2 b
    rw [hl] at this
    rw [this]
    congr 2
    cases b <;> push_cast <;> ring
  · intro v hv
    obtain ⟨x, g, hx, -, -, e⟩ := h3b v hv
    refine ⟨x.1, g, ?_⟩
    rw [pl' x hx, hl] at e; exact e
  · intro t κ k0 k1 g
    refine (h6 t _).2 ⟨{(t, nd k j t), (t + 1 + κ * χ.order, nd k j (t + 1 + κ * χ.order))}, g, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      have b1 : 0 ≤ κ * (χ.order : ℤ) := mul_nonneg k0 hpos.le
      have b2 : κ * (χ.order : ℤ) ≤ m * χ.order := mul_le_mul_of_nonneg_right k1 hpos.le
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨pl _, le_rfl, by dsimp only; omega⟩
      · rw [Finset.mem_singleton.1 hx]; exact ⟨pl _, by dsimp only; omega, by dsimp only; omega⟩
    · intro x hx y hy hxy hle
      have b1 : 0 ≤ κ * (χ.order : ℤ) := mul_nonneg k0 hpos.le
      rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
      · exact absurd rfl hxy
      · rw [Finset.mem_singleton.1 hy, pair0]; exact ⟨-κ, by ring⟩
      · rw [Finset.mem_singleton.1 hx] at hle; dsimp only at hle; omega
      · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact absurd rfl hxy
    · rw [Finset.image_insert, Finset.image_singleton, hl, hl]
  · intro f hf
    obtain ⟨C, g, hC, rfl⟩ := (h6 0 f).1 hf
    have hcard : C.card ≤ 2 := by
      have := (h7 0 C hC).2.fintype_card_le_finrank
      rwa [Fintype.card_coe, Module.finrank_finsupp_self, hB] at this
    have two : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → ∃ κ : ℤ, 0 ≤ κ ∧ κ ≤ m ∧ y.1 = x.1 + 1 + κ * χ.order := by
      intro x hx y hy hxy hle
      have h8 := hC.2 x hx y hy hxy hle
      obtain ⟨px, x1, x2⟩ := hC.1 x hx
      obtain ⟨py, y1, y2⟩ := hC.1 y hy
      have ex := pl' x px
      have ey := pl' y py
      have hne : x.1 ≠ y.1 := fun e => hxy (by rw [ex, ey, e])
      rw [ex, ey, pair0] at h8
      obtain ⟨c, hc⟩ := h8
      refine ⟨-c, ?_, ?_, by linarith [mul_comm c (χ.order : ℤ)]⟩
      · by_contra hneg
        have : 1 ≤ c := by omega
        nlinarith
      · by_contra hneg
        have : c + 1 ≤ -m := by omega
        nlinarith
    rcases Nat.lt_or_ge C.card 1 with h8 | h8
    · left
      have h0 : C = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [h0, Finset.image_empty]
    · right
      rcases Nat.lt_or_ge C.card 2 with h9 | h9
      · left
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (by omega : C.card = 1)
        refine ⟨x.1, g, ?_⟩
        rw [Finset.image_singleton]
        have := pl' x (hC.1 x (Finset.mem_singleton_self x)).1
        rw [this, hl]
      · right
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (by omega : C.card = 2)
        have ex := pl' x (hC.1 x (by simp)).1
        have ey := pl' y (hC.1 y (by simp)).1
        rcases le_total x.1 y.1 with hle | hle
        · obtain ⟨κ, k0, k1, e⟩ := two x (by simp) y (by simp) hxy hle
          refine ⟨x.1, κ, g, k0, k1, ?_⟩
          rw [Finset.image_insert, Finset.image_singleton, ← e]
          rw [ex, ey, hl, hl]
        · obtain ⟨κ, k0, k1, e⟩ := two y (by simp) x (by simp) hxy.symm hle
          refine ⟨y.1, κ, g, k0, k1, ?_⟩
          rw [Finset.image_insert, Finset.image_singleton, ← e, Finset.pair_comm]
          rw [ex, ey, hl, hl]

end Bridge

end FUSSI2

namespace FUSSI2

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSPL FUSSA1

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-! ## 12. The fan -/

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the coordinates of the plane -/
noncomputable def L1 (M : CoxeterMatrix B) (k j : B) (h : ℕ) : (ℝ × ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  (LinearMap.toSpanSingleton ℝ _ (TWM.fundW M k)).coprod (LinearMap.toSpanSingleton ℝ _ (fv M k j h))

theorem L1_apply (k j : B) (h : ℕ) (a b : ℝ) : L1 M k j h (a, b) = a • TWM.fundW M k + b • fv M k j h := rfl

include cs in
theorem L1_equiv {k j : B} (hkj : k ≠ j) {h : ℕ} (hh : 3 ≤ h) (hB : Fintype.card B = 2) : ∃ f : (ℝ × ℝ) ≃ₗ[ℝ] (B →₀ ℝ), ∀ a b, f (a, b) = a • TWM.fundW M k + b • fv M k j h := by
  have inj : Function.Injective (L1 M k j h) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ e
    rw [L1_apply] at e
    have s0 := (sψ (h := h) hh).ne'
    have w := weight_pair cs
    have e1 := congrArg (F16.CoxeterMatrix.geometricForm M (simpleRoot j)) e
    have e2 := congrArg (F16.CoxeterMatrix.geometricForm M (simpleRoot k)) e
    unfold fv at e1 e2
    simp only [map_add, map_sub, map_smul, smul_eq_mul, w, if_true, if_neg hkj, if_neg hkj.symm, map_zero, mul_zero, zero_add, sub_zero] at e1 e2
    have hb : b = 0 := by
      rcases mul_eq_zero.1 e1 with h1 | h1
      · exact h1
      · exact absurd h1 (mul_ne_zero (inv_ne_zero s0) (by norm_num))
    rw [hb] at e2
    have ha : a = 0 := by linarith
    rw [ha, hb]; rfl
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (B →₀ ℝ) := by
    rw [Module.finrank_finsupp_self, hB, Module.finrank_prod, Module.finrank_self]
  exact ⟨LinearMap.linearEquivOfInjective (L1 M k j h) inj hd, fun a b => rfl⟩

/-- the vector `ζ^T e_i` -/
noncomputable def rv (M : CoxeterMatrix B) (k j : B) (h m : ℕ) (T i : ℤ) : (B →₀ ℝ) × (B →₀ ℝ) := rotL B (T * (Real.pi / (m * h + 2))) (ev M k j h i, 0)

theorem fac_pt {P : Type} [LinearOrder P] {pt : ℤ → ℤ → P} {h m : ℕ} {c : Finset P} (hc : Fac pt h m c) : ∀ a ∈ c, ∃ T i, a = pt T i := by
  intro a ha
  rcases hc with ⟨T, j, B, -, -, rfl⟩ | ⟨T, j, s, i, -, -, -, rfl⟩
  · unfold quad at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h <;> exact ⟨_, _, h⟩
  · unfold strip at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h <;> exact ⟨_, _, h⟩

theorem sub_pair {P : Type} [DecidableEq P] {s : Finset P} {a b : P} (h : s ⊆ {a, b}) : s = ∅ ∨ s = {a} ∨ s = {b} ∨ s = {a, b} := by
  have h' : ∀ x ∈ s, x = a ∨ x = b := fun x hx => by simpa using h hx
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · right; right; right
    refine Finset.Subset.antisymm h fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.1 hx]; exact hb
  · right; left
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx => (h' x hx).resolve_right ?_⟩
    rintro rfl; exact hb hx
  · right; right; left
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hb, fun x hx => (h' x hx).resolve_left ?_⟩
    rintro rfl; exact ha hx
  · left
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    rcases h' x hx with rfl | rfl
    · exact ha hx
    · exact hb hx

/-- the four symmetries, the faces and the facets of the fan -/
theorem core (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {k j : B} (ck : χ.colour k = false) (cj' : χ.colour j = true) (hkj : k ≠ j) (hall : ∀ i, i = k ∨ i = j)
    (hB : Fintype.card B = 2) (hM : M k j = χ.order) (hh : 3 ≤ χ.order) (p1 : χ.prod false = cs.simple k) (p2 : χ.prod true = cs.simple j) :
    ∃ (pt : ℤ → ℤ → Cop Bool (FussVtx B)) (Φ : Finset (Finset (Cop Bool (FussVtx B)))),
      (∀ T i, (pt T i).vx ∈ verts (cpfL cs χ m) ∧ ray χ m (pt T i).cp (pt T i).vx = rv M k j χ.order m T i) ∧
      (∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) → ∃ T i, a = pt T i) ∧
      (∀ T i T' i', pt T i = pt T' i' ↔ ∃ a b : ℤ, T' = T + a * (m * χ.order + 2) ∧ i' = i + a * χ.order + 2 * b * χ.order) ∧
      IsFussFan cs χ m Φ ∧ ConjInv χ m Φ ∧ (∀ c ∈ Φ, c.image (zt χ m) ∈ Φ) ∧
      (∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) → ray χ m (zt χ m a).cp (zt χ m a).vx = rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m a.cp a.vx)) ∧
      (∃ ρ4 : Cop Bool (FussVtx B) → E4, Lat χ.order m ρ4 pt) ∧ ∀ c, c ∈ facets Φ ↔ Fac pt χ.order m c := by
  classical
  obtain ⟨V, hV⟩ := place_model cs hirr χ hm ck cj' hkj hall hB hM hh p1 p2
  obtain ⟨u1, u2, -, u4, -, -⟩ := FUSSRAY.unitProof_FUSSRAY B W M cs hirr χ m hm
  obtain ⟨f, hf⟩ := L1_equiv (M := M) cs hkj hh hB
  set h := χ.order with hdef
  have hpos : (0 : ℤ) < h := by omega
  let F : E4 ≃ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearEquiv.prodCongr f f
  have hF : ∀ T i, F (ry (Real.pi / h) (Real.pi / (m * h + 2)) T i) = rv M k j h m T i := by
    intro T i
    change (f _, f _) = _
    unfold rv ev
    rw [rotL_apply, hf, hf]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [smul_zero, sub_zero]; module
    · dsimp only; rw [smul_zero, add_zero]; module
  have rv_eq : ∀ T i T' i', rv M k j h m T i = rv M k j h m T' i' ↔ ∃ a b : ℤ, T' = T + a * (m * h + 2) ∧ i' = i + a * h + 2 * b * h := by
    intro T i T' i'
    rw [← hF, ← hF, F.injective.eq_iff, ry_eq hh]
  -- the point of the lattice
  let q : ℤ → ℤ → ℤ := fun T i => (T - m * i) / 2
  let pt : ℤ → ℤ → Cop Bool (FussVtx B) := fun T i => ⟨decide ((T - m * i) % 2 = 1), V (i - q T i * h) (σ 1 (ev M k j h (i - q T i * h)))⟩
  have hv : ∀ T i, (pt T i).vx ∈ verts (cpfL cs χ m) := fun T i => hV.vert _ _
  have hr : ∀ T i, ray χ m (pt T i).cp (pt T i).vx = rv M k j h m T i := by
    intro T i
    refine (hV.ray (i - q T i * h) 1 (decide ((T - m * i) % 2 = 1))).trans ?_
    rw [F16.Glue.geometricRepresentation_one_apply]
    refine ((rv_eq _ _ _ _).2 ⟨q T i, 0, ?_, by ring⟩)
    have hb : (if decide ((T - m * i) % 2 = 1) = true then (1 : ℤ) else 0) = (T - m * i) % 2 := by
      rcases Int.emod_two_eq_zero_or_one (T - m * i) with h0 | h0 <;> simp [h0]
    rw [hb]
    have := Int.emod_add_mul_ediv (T - m * i) 2
    change (T - m * i) % 2 + 2 * q T i = _ at this
    linear_combination -this
  have uniq : ∀ {a : Cop Bool (FussVtx B)} {T i : ℤ}, a.vx ∈ verts (cpfL cs χ m) → ray χ m a.cp a.vx = rv M k j h m T i → a = pt T i := by
    rintro ⟨b, v⟩ T i ha e
    obtain ⟨e1, e2⟩ := (u2 v ha b).2 _ (hv T i) (pt T i).cp 1 one_pos (by rw [one_smul, hr]; exact e)
    rw [e1, e2]
  have pt_eq : ∀ T i T' i', pt T i = pt T' i' ↔ ∃ a b : ℤ, T' = T + a * (m * h + 2) ∧ i' = i + a * h + 2 * b * h := by
    intro T i T' i'
    rw [← rv_eq]
    exact ⟨fun e => by rw [← hr, ← hr, e], fun e => uniq (hv T i) ((hr T i).trans e)⟩
  have vx : ∀ (t : ℤ) (g : W) (s c : ℤ) (b : Bool), (∀ i, σ g (ev M k j h i) = ev M k j h (s * i + 2 * c)) →
      (⟨b, V t (σ g (ev M k j h t))⟩ : Cop Bool (FussVtx B)) = pt (m * t + if b then 1 else 0) (s * t + 2 * c) := by
    intro t g s c b hg
    refine uniq (hV.vert t g) ?_
    dsimp only
    rw [hV.ray, hg]; rfl
  have act := act_ev cs hkj hall hM hh
  have sur : ∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) → ∃ T i, a = pt T i := by
    rintro ⟨b, v⟩ ha
    obtain ⟨t, g, rfl⟩ := hV.sur v ha
    obtain ⟨s, c, -, hg⟩ := act g
    exact ⟨_, _, vx t g s c b hg⟩
  let ρ4 : Cop Bool (FussVtx B) → E4 := fun a => F.symm (ray χ m a.cp a.vx)
  have H : Lat h m ρ4 pt := ⟨pt_eq, fun T i => by
    change F.symm _ = _
    rw [hr, ← hF, F.symm_apply_apply]⟩
  let U : Finset (Cop Bool (FussVtx B)) := (verts (cpfL cs χ m)).image (Cop.mk false) ∪ (verts (cpfL cs χ m)).image (Cop.mk true)
  let Φ : Finset (Finset (Cop Bool (FussVtx B))) := U.powerset.filter fun c => ∃ c', Fac pt h m c' ∧ c ⊆ c'
  have hU : ∀ T i, pt T i ∈ U := by
    intro T i
    have h1 := hv T i
    rcases hp : pt T i with ⟨b, v⟩
    rw [hp] at h1
    cases b
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
  have hΦ : ∀ c, c ∈ Φ ↔ ∃ c', Fac pt h m c' ∧ c ⊆ c' := by
    intro c
    refine ⟨fun hc => (Finset.mem_filter.1 hc).2, fun hc => Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun a ha => ?_, hc⟩⟩
    obtain ⟨c', h1, h2⟩ := hc
    obtain ⟨T, i, rfl⟩ := fac_pt h1 a (h2 ha)
    exact hU T i
  have fan : IsCompleteFan ⊤ (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) Φ := by
    refine fan_equiv F (ρ := ρ4) (fun a => ?_) (fan4 H hh hm hΦ)
    exact (F.apply_symm_apply _).symm
  -- invariance
  have inv : ∀ {τ : Cop Bool (FussVtx B) → Cop Bool (FussVtx B)} {ε s a d : ℤ}, (ε = 1 ∨ ε = -1) → (s = 1 ∨ s = -1) → (∀ T i, τ (pt T i) = pt (ε * T + a) (s * i + d)) →
      ∀ c ∈ Φ, c.image τ ∈ Φ := by
    intro τ ε s a d hε hs hτ c hc
    obtain ⟨c', h1, h2⟩ := (hΦ c).1 hc
    exact (hΦ _).2 ⟨_, fac_map hε hs hτ h1, Finset.image_subset_image h2⟩
  have hcp : ∀ T i, (pt T i).cp = decide ((T - m * i) % 2 = 1) := fun T i => rfl
  -- the edges
  have edge_mem : ∀ T i D k' : ℤ, -(m : ℤ) ≤ D → D ≤ m → D = m + 2 * k' → ({(pt T i).vx, (pt (T + D) (i + 1)).vx} : Finset (FussVtx B)) ∈ cpfL cs χ m := by
    intro T i D k' b1 b2 hk
    have h1 := hV.edge (i - q T i * h) (-k') (by omega) (by omega) 1
    have e1 : q (T + D) (i + 1) = q T i + k' := by
      change (T + D - m * (i + 1)) / 2 = (T - m * i) / 2 + k'
      rw [show T + D - m * (i + 1) = T - m * i + k' * 2 by rw [hk]; ring, Int.add_mul_ediv_right _ _ (by norm_num)]
    have e2 : i - q T i * h + 1 + -k' * h = i + 1 - q (T + D) (i + 1) * h := by rw [e1]; ring
    rw [e2] at h1
    exact h1
  have halves : ∀ (b : Bool) (s : Finset (FussVtx B)), s.image (Cop.mk b) ∈ Φ ↔ s ∈ cpfL cs χ m := by
    intro b s
    have one : ∀ v ∈ verts (cpfL cs χ m), ({v} : Finset (FussVtx B)) ∈ cpfL cs χ m := fun v hv => (Finset.mem_filter.1 hv).2
    constructor
    · intro hs
      obtain ⟨c', h1, h2⟩ := (hΦ _).1 hs
      obtain ⟨T, i, D, k', b1, b2, hk, h3⟩ := half_edge (cp := Cop.cp) hcp h1 b
      have h4 : s ⊆ {(pt T i).vx, (pt (T + D) (i + 1)).vx} := by
        intro v hv
        have h5 := h3 ⟨b, v⟩ (h2 (Finset.mem_image_of_mem _ hv)) rfl
        rcases h5 with h5 | h5
        · rw [← h5]; simp
        · rw [← h5]; simp
      rcases sub_pair h4 with h5 | h5 | h5 | h5
      · rw [h5]; exact hV.emp
      · rw [h5]; exact one _ (hv _ _)
      · rw [h5]; exact one _ (hv _ _)
      · rw [h5]; exact edge_mem T i D k' b1 b2 hk
    · intro hs
      rw [hΦ]
      rcases hV.face s hs with rfl | ⟨t, g, rfl⟩ | ⟨t, κ, g, k0, k1, rfl⟩
      · exact ⟨_, fac0 (pt := pt) (h := h) hm, by simp⟩
      · obtain ⟨s', c, -, hg⟩ := act g
        rw [Finset.image_singleton, vx t g s' c b hg]
        refine ⟨quad pt (m * t + if b then 1 else 0) (s' * t + 2 * c) 0, Or.inl ⟨_, _, 0, by omega, by omega, rfl⟩, ?_⟩
        unfold quad; simp
      · obtain ⟨s', c, hs', hg⟩ := act g
        rw [Finset.image_insert, Finset.image_singleton, vx t g s' c b hg, vx _ g s' c b hg]
        have e : pt (m * (t + 1 + κ * h) + if b then 1 else 0) (s' * (t + 1 + κ * h) + 2 * c) = pt ((m * t + if b then 1 else 0) + (m - 2 * κ)) (s' * t + 2 * c + s') := by
          rcases hs' with rfl | rfl
          · exact (pt_eq _ _ _ _).2 ⟨-κ, 0, by ring, by ring⟩
          · exact (pt_eq _ _ _ _).2 ⟨-κ, κ, by ring, by ring⟩
        rw [e]
        generalize (m * t + if b then (1 : ℤ) else 0) = T
        rcases hs' with rfl | rfl
        · refine ⟨quad pt T (1 * t + 2 * c) (m - 2 * κ), Or.inl ⟨_, _, _, by omega, by omega, rfl⟩, ?_⟩
          unfold quad
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          tauto
        · refine ⟨quad pt (T + (m - 2 * κ)) (-1 * t + 2 * c + -1) (-(m - 2 * κ)), Or.inl ⟨_, _, _, by omega, by omega, rfl⟩, ?_⟩
          unfold quad
          rw [show T + (m - 2 * κ) + -(m - 2 * κ) = T by ring, show -1 * t + 2 * c + -1 + 1 = -1 * t + 2 * c by ring]
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          tauto
  have rot_rv : ∀ (n T i : ℤ), rotL B (n * (Real.pi / (m * h + 2))) (rv M k j h m T i) = rv M k j h m (T + n) i := by
    intro n T i
    unfold rv
    rw [← rotL_add]; congr 1; congr 1; push_cast; ring
  have ang1 : Real.pi / ((m : ℝ) * (h : ℝ) + 2) = ((1 : ℤ) : ℝ) * (Real.pi / (m * h + 2)) := by push_cast; ring
  have it : ∀ (n : ℕ) (v : FussVtx B), v ∈ verts (cpfL cs χ m) → (fuR χ m)^[n] v ∈ verts (cpfL cs χ m) := by
    intro n
    induction n with
    | zero => intro v hv; exact hv
    | succ n ih => intro v hv; exact ih _ (u1 v hv).2.1
  have zt_ray : ∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) → (zt χ m a).vx ∈ verts (cpfL cs χ m) ∧
      ray χ m (zt χ m a).cp (zt χ m a).vx = rotL B (Real.pi / ((m : ℝ) * (h : ℝ) + 2)) (ray χ m a.cp a.vx) := by
    rintro ⟨b, v⟩ ha
    cases b
    · exact ⟨ha, (u1 v ha).2.2.2.1.symm⟩
    · have h1 := it (m * h + 1) v ha
      have h2 := (u1 _ h1).2.2.2.2.1
      rw [← Function.iterate_succ_apply' (fuR χ m), (u4 v ha).1] at h2
      exact ⟨h1, h2.symm⟩
  refine ⟨pt, Φ, fun T i => ⟨hv T i, hr T i⟩, sur, pt_eq, ⟨fan, halves, ?_, ?_⟩, ?_, ?_, fun a ha => (zt_ray a ha).2, ⟨ρ4, H⟩, fun c => facets_iff H hh hm hΦ⟩
  · intro w
    obtain ⟨s, c, hs, hg⟩ := act w
    refine inv (ε := 1) (s := s) (a := 0) (d := 2 * c) (Or.inl rfl) hs fun T i => ?_
    refine uniq ((u1 _ (hv T i)).1 w).1 ?_
    change ray χ m (pt T i).cp (fuAct cs w (pt T i).vx) = _
    rw [((u1 _ (hv T i)).1 w).2, hr]
    unfold rv wL
    rw [rotL_apply, rotL_apply, LinearMap.prodMap_apply]
    dsimp only
    rw [map_sub, map_add, map_smul, map_smul, map_smul, map_smul, map_zero, hg]
    congr 3 <;> push_cast <;> ring_nf
  · refine inv (ε := 1) (s := 1) (a := -2) (d := 0) (Or.inl rfl) (Or.inl rfl) fun T i => ?_
    have R2 : ∀ v ∈ verts (cpfL cs χ m), ∀ b, ray χ m b v = rotL B (((2 : ℤ) : ℝ) * (Real.pi / (m * h + 2))) (ray χ m b (fuR χ m v)) := by
      intro v hv b
      have two : ∀ z, rotL B (((2 : ℤ) : ℝ) * (Real.pi / (m * h + 2))) z = rotL B (Real.pi / ((m : ℝ) * (h : ℝ) + 2)) (rotL B (Real.pi / ((m : ℝ) * (h : ℝ) + 2)) z) := fun z => by
        rw [← rotL_add]; congr 1; congr 1; push_cast; ring
      have g1 := (u1 v hv).2.2.2.1
      have g2 := (u1 v hv).2.2.2.2.1
      have g3 := (u1 _ (u1 v hv).2.1).2.2.2.1
      rw [two]
      cases b
      · rw [g3, g2]
      · rw [g2, g1]
    refine uniq (u1 _ (hv T i)).2.1 ?_
    have g := R2 _ (hv T i) (pt T i).cp
    rw [hr] at g
    have g' := congrArg (rotL B (((-2 : ℤ) : ℝ) * (Real.pi / (m * h + 2)))) g
    rw [rot_rv, ← rotL_add] at g'
    rw [show 1 * T + -2 = T + -2 by ring, show 1 * i + 0 = i by ring, g', show ((-2 : ℤ) : ℝ) * (Real.pi / (m * h + 2)) + ((2 : ℤ) : ℝ) * (Real.pi / (m * h + 2)) = 0 by push_cast; ring]
    rw [rotL_apply]; simp
    rfl
  · refine inv (ε := -1) (s := 1) (a := 0) (d := 0) (Or.inr rfl) (Or.inl rfl) fun T i => ?_
    have hc : ∀ (b : Bool) (v : FussVtx B), v ∈ verts (cpfL cs χ m) → S12 χ m b v ∈ verts (cpfL cs χ m) ∧ ray χ m b (S12 χ m b v) = cj (ray χ m b v) := by
      intro b v hv
      obtain ⟨-, -, g1, -, -, g2, g3⟩ := u1 v hv
      cases b
      · exact ⟨it _ _ g1, g2.symm⟩
      · exact ⟨it _ _ g1, g3.symm⟩
    refine uniq (hc _ _ (hv T i)).1 ?_
    change ray χ m (pt T i).cp (S12 χ m (pt T i).cp (pt T i).vx) = _
    rw [(hc _ _ (hv T i)).2, hr, show -1 * T + 0 = -T by ring, show 1 * i + 0 = i by ring]
    unfold rv cj
    rw [rotL_apply, rotL_apply]
    dsimp only
    rw [show ((-T : ℤ) : ℝ) * (Real.pi / (m * h + 2)) = -(T * (Real.pi / (m * h + 2))) by push_cast; ring, Real.cos_neg, Real.sin_neg]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [smul_zero, smul_zero]
    · dsimp only
      simp only [smul_zero, add_zero, neg_smul]
  · refine inv (ε := 1) (s := 1) (a := 1) (d := 0) (Or.inl rfl) (Or.inl rfl) fun T i => ?_
    refine uniq (zt_ray _ (hv T i)).1 ?_
    rw [(zt_ray _ (hv T i)).2, hr, ang1, rot_rv]
    congr 1 <;> ring

end Main

end FUSSI2

namespace FUSSI2

open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSA1

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

theorem ev_rec {B : Type} (M : CoxeterMatrix B) (k j : B) (h : ℕ) (q : ℤ) : ev M k j h (q + 1) + ev M k j h (q - 1) = (2 * Real.cos (Real.pi / h)) • ev M k j h q := by
  unfold ev
  rw [show ((q + 1 : ℤ) : ℝ) * (Real.pi / h) = q * (Real.pi / h) + Real.pi / h by push_cast; ring, show ((q - 1 : ℤ) : ℝ) * (Real.pi / h) = q * (Real.pi / h) - Real.pi / h by push_cast; ring,
    Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  module

theorem fan_part : FANI2 := by
  intro B W _ _ M _ _ cs hirr hB χ m hm
  obtain ⟨k, j, ck, cj', hkj, hall, hM, hh, p1, p2⟩ := nodes cs hirr hB χ
  obtain ⟨pt, Φ, h1, h2, -, h3, h4, h5, h6, ⟨ρ4, H⟩, h7⟩ := core cs hirr χ hm ck cj' hkj hall hB hM.symm hh p1 p2
  refine ⟨hh, h6, ev M k j χ.order, pt, Φ, ⟨k, j, ck, cj', ev_zero hh, ev_one hh⟩, ev_rec M k j _, fun T q => ⟨(h1 T q).1, ?_⟩, h2, h3, h4, h5, ?_, h7⟩
  · rw [(h1 T q).2]
    unfold rv
    congr 2; ring
  · exact fac_count H hh hm h7

theorem cor_part : CORI2 := by
  intro B W _ _ M _ _ cs hirr hB χ m hm D
  obtain ⟨Φ, hF, hC⟩ : ∃ Φ, IsFussFan cs χ m Φ ∧ ConjInv χ m Φ := by
    have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.2 hirr.1
    rcases Nat.lt_or_ge (Fintype.card B) 2 with h | h
    · obtain ⟨-, -, Φ, h1, h2, -⟩ := FUSSA1.unitProof_FUSSA1 B W M cs hirr (by omega) χ m hm
      exact ⟨Φ, h1, h2⟩
    · obtain ⟨-, -, -, -, Φ, -, -, -, -, h1, h2, -⟩ := fan_part B W M cs hirr (by omega) χ m hm
      exact ⟨Φ, h1, h2⟩
  exact ⟨fun H => FUSSRED.unitProof_FUSSRED.1 B W M cs hirr χ m hm Φ hF D H, fun w => FUSSRED.unitProof_FUSSRED.2.1 B W M cs hirr χ m hm Φ hF hC D w⟩

theorem unitProof_FUSSI2 : UNIT_FUSSI2 := ⟨fan_part, cor_part⟩

end FUSSI2
