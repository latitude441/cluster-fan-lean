/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6sec3
public import Library.Steps.Cambord
public import Library.Steps.Carter

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6RHO

open F1 F16 P6V Classical

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `R(C, D)`: the positive roots `r` with `(r, l_b) ≤ 0` for every `b ∈ C` and `(r, l_a) ≥ 0` for every `a ∈ D`. -/
def SepRoots (χ : Bicolouring cs) (C D : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {r | r ∈ positiveRoots cs ∧ (∀ b ∈ C, F16.CoxeterMatrix.geometricForm M r (lpt χ b) ≤ 0) ∧
    ∀ a ∈ D, 0 ≤ F16.CoxeterMatrix.geometricForm M r (lpt χ a)}

/-- `U(C, D)`: the span of `R(C, D)`. (The span of the empty set is zero.) -/
noncomputable def SepSpace (χ : Bicolouring cs) (C D : Finset (B →₀ ℝ)) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ (SepRoots χ C D)

/-- The map `x ↦ c_w x_{c_w x}`; -/
noncomputable def res (χ : Bicolouring cs) (x : B →₀ ℝ) : B →₀ ℝ :=
  lpt χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) x)

/-- The bilinear form `X(x, y) = ((1 - c')⁻¹ x, y)`. -/
noncomputable def eul (χ : Bicolouring cs) (x y : B →₀ ℝ) : ℝ := F16.CoxeterMatrix.geometricForm M (res χ x) y

/-- The rule of the closed formula, for a linear operator `f` and a subspace `U`: `x - f x` is the vector of `U` whose
pairings `X(·, y)` with the vectors `y ∈ U` are the numbers `(x, y)`. -/
def Rule (χ : Bicolouring cs) (U : Submodule ℝ (B →₀ ℝ)) (f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) : Prop :=
  ∀ x, x - f x ∈ U ∧ ∀ y ∈ U, eul χ (x - f x) y = F16.CoxeterMatrix.geometricForm M x y

/-- The cone of the nonnegative combinations of the roots `C_c'^i(u)` of a `c'`-sortable element `u`. -/
def rootCone (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W) : Set (B →₀ ℝ) :=
  {r | ∃ n : B → ℝ, (∀ i, 0 ≤ n i) ∧ r = ∑ i, n i • L84F.camRoot cs (CAMBORD.cword χ) u i}

/-- The set `R(C, D)` read from the two `c'`-sortable elements `v` of `C` and `u` of `D`: the inversions of `v` (the positive
roots `r` with `v⁻¹ r` negative) that lie in the cone of the roots `C_c'^i(u)`. -/
def SortRoots (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v u : W) : Set (B →₀ ℝ) :=
  {r | r ∈ positiveRoots cs ∧ F16.CoxeterSystem.geometricRepresentation cs v⁻¹ r ∉ positiveRoots cs ∧ r ∈ rootCone cs χ u}

/-- `v` is the `c'`-sortable element of the cone of `C`. -/
def SortOf (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (v : W) : Prop :=
  L84F.IsSortable cs (CAMBORD.cword χ) v ∧ CAMBORD.lcone χ C = CAMBORD.camCone cs (CAMBORD.cword χ) v

/-- The roots `β_i = s_1 ⋯ s_(i-1) α_(s_i)` of a word `s_1 s_2 ⋯ s_k`, in this order (the inversions of `s_1 ⋯ s_k` when the
word is reduced). -/
noncomputable def wordRoots (cs : CoxeterSystem M W) : List B → List (B →₀ ℝ)
  | [] => []
  | s :: ω => simpleRoot s :: (wordRoots cs ω).map (F16.CoxeterSystem.geometricRepresentation cs (cs.simple s))

/-- Selection from a list of vectors, from left to right: `β` is kept when it lies in the set `A` and not in the space `U`
spanned so far; a kept vector is added to the space. -/
noncomputable def pick (A : Set (B →₀ ℝ)) : List (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → List (B →₀ ℝ)
  | [], _ => []
  | β :: L, U => if β ∈ A ∧ β ∉ U then β :: pick A L (U ⊔ Submodule.span ℝ {β}) else pick A L U

end Defs

/-- for every finite irreducible Coxeter system, either colouring, and every pair of clusters `C`, `D`, the partner element
`ρ(C, D)` exists, is unique, and is given by each of the closed formulas (2), (3), (4) and (6). -/
def UNIT_P6RHO : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs,
      -- (0) `res` is the inverse of `1 - c'`, `c' = c_w c_b`
      (∀ x : B →₀ ℝ, res χ x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (res χ x) = x) ∧
      ∀ C ∈ clusters χ, ∀ D ∈ clusters χ,
        -- (1) the cones of `C` and `D` have exactly one `c'`-sortable element each, and `R(C, D)` is read from these two
        ((∃! v : W, SortOf χ C v) ∧ (∃! u : W, SortOf χ D u) ∧
          ∀ v u : W, SortOf χ C v → SortOf χ D u → SepRoots χ C D = SortRoots cs χ v u) ∧
        -- the partner element `ρ = ρ(C, D)`: it exists and is unique
        ∃ ρ : W, (Partner χ C D ρ ∧ ∀ ρ' : W, Partner χ C D ρ' → ρ' = ρ) ∧
          -- (2) the closed formula, in any basis `r` of the span of `R(C, D)`, with the Gram matrix `K` of the form `X`
          (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r : ι → B →₀ ℝ), LinearIndependent ℝ r →
            Submodule.span ℝ (Set.range r) = SepSpace χ C D →
            ∀ K : Matrix ι ι ℝ, (∀ i j, K i j = eul χ (r i) (r j)) → IsUnit K.det ∧
              ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs ρ x =
                x - ∑ i, (∑ j, F16.CoxeterMatrix.geometricForm M x (r j) * K⁻¹ j i) • r i) ∧
          -- (3) the same without a basis: `ρ` satisfies the rule on `U(C, D)`, and it is the only linear operator that does
          (∀ f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ),
            Rule χ (SepSpace χ C D) f ↔ f = F16.CoxeterSystem.geometricRepresentation cs ρ) ∧
          -- (4) `ρ` is the only element of `W` below `c'` in the absolute order whose moved space is `U(C, D)`
          (∀ w : W, (PRINTBR.absOrd cs w (χ.prod false * χ.prod true) ∧ PRINTBR.movSp cs w = SepSpace χ C D) ↔ w = ρ) ∧
          PRINTBR.reflLen cs ρ = Module.finrank ℝ (SepSpace χ C D) ∧
          -- (5) the trivial case
          (ρ = 1 ↔ SepRoots χ C D = ∅) ∧ (ρ = 1 ↔ CAMBORD.ClusterLE χ C D) ∧
          -- (6) the product form. Let `s_1 ⋯ s_k` be the `c'`-sorting word of the sortable element `v` of `C`, and keep, from
          -- left to right, each of its roots `β_i` that lies in the cone of the roots of `u` (the sortable element of `D`) and
          -- not in the span of the roots kept before it. The kept roots `b_1, …, b_m` span `U(C, D)`, `m` is the reflection
          -- length of `ρ`, and `ρ x` is `x` reflected in `b_1`, then in `b_2`, and so on: `ρ = t_(b_m) ⋯ t_(b_1)`.
          ∀ v u : W, SortOf χ C v → SortOf χ D u → ∀ K : List (Set B), K.Pairwise (fun Y Z => Z ⊆ Y) →
            cs.wordProd (L84F.blockWord (CAMBORD.cword χ) K) = v →
            cs.length v = (L84F.blockWord (CAMBORD.cword χ) K).length →
            Submodule.span ℝ {r | r ∈ pick (rootCone cs χ u) (wordRoots cs (L84F.blockWord (CAMBORD.cword χ) K)) ⊥} =
                SepSpace χ C D ∧
              (pick (rootCone cs χ u) (wordRoots cs (L84F.blockWord (CAMBORD.cword χ) K)) ⊥).length = PRINTBR.reflLen cs ρ ∧
              ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs ρ x =
                (pick (rootCone cs χ u) (wordRoots cs (L84F.blockWord (CAMBORD.cword χ) K)) ⊥).foldl
                  (fun y r => reflectIn M r y) x

end P6RHO

namespace HXP6RHOAux

open F1 F16 P6V Classical P6SEC3 HXP6SEC3Aux P6RHO
open private column_data terminal_iff zero_pairing_for_compat cluster_labels cluster_expansion from Library.Steps.P6dom
open private gram_lower g_le_label support_pairing gramBounds order from Library.Steps.P6lkgen

attribute [local instance] F16.CPFVtx.linearOrder

set_option maxHeartbeats 1000000

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

/-! ### The map `(1 - c')⁻¹` and the form `X(x, y) = ((1 - c')⁻¹ x, y)` -/

theorem zero_of_self (cs : CoxeterSystem M W) {x : V} (h : G x x ≤ 0) : x = 0 := by
  by_contra hx
  exact absurd (F16.Glue.geometricForm_pos cs x hx) (not_lt.mpr h)

theorem gc (x y : V) : G x y = G y x := F16.Glue.geometricForm_comm x y

theorem lpt_sub (y : V) : lpt χ (σ (χ.prod false) y) - σ (χ.prod false * χ.prod true) (lpt χ (σ (χ.prod false) y)) = y := by
  have h1 := congrArg (σ (χ.prod false)) (F44.Bridge.xv_sub cs χ (σ (χ.prod false) y))
  have h2 : σ (χ.prod false) (σ (χ.prod false) y) = y := by
    rw [← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod false) (χ.prod false) y,
      F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]
  rw [h2, map_sub] at h1
  refine Eq.trans ?_ h1
  simp only [lpt, ← F16.Glue.geometricRepresentation_mul_apply, mul_assoc]

theorem one_sub_bij (χ : Bicolouring cs) :
    Function.Bijective (LinearMap.id - σ (χ.prod false * χ.prod true) : V →ₗ[ℝ] V) := by
  have hs : Function.Surjective (LinearMap.id - σ (χ.prod false * χ.prod true) : V →ₗ[ℝ] V) :=
    fun y => ⟨_, lpt_sub (χ := χ) y⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

/-- `N = (1 - c')⁻¹`. -/
noncomputable def N (χ : Bicolouring cs) : V ≃ₗ[ℝ] V := (LinearEquiv.ofBijective _ (one_sub_bij (cs := cs) χ)).symm

theorem N_spec (x : V) : N χ x - σ (χ.prod false * χ.prod true) (N χ x) = x :=
  (LinearEquiv.ofBijective _ (one_sub_bij χ)).apply_symm_apply x

theorem N_eq {x z : V} (h : z - σ (χ.prod false * χ.prod true) z = x) : N χ x = z := by
  unfold N
  rw [LinearEquiv.symm_apply_eq]
  exact h.symm

/-- `X(x, y) = ((1 - c')⁻¹ x, y)`. -/
noncomputable def X (χ : Bicolouring cs) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.comp (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (N χ).toLinearMap

theorem X_apply (x y : V) : X χ x y = G (N χ x) y := rfl

theorem X_add (x y : V) : X χ x y + X χ y x = G x y := by
  obtain ⟨u, hu⟩ : ∃ u, u = N χ x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = N χ y := ⟨_, rfl⟩
  have h1 := N_spec (χ := χ) x
  have h2 := N_spec (χ := χ) y
  have h3 := isometry (cs := cs) (χ.prod false * χ.prod true) u v
  rw [X_apply, X_apply, ← hu, ← hv]
  rw [← hu] at h1
  rw [← hv] at h2
  rw [← h1, ← h2]
  simp only [map_sub, LinearMap.sub_apply]
  rw [h3, gc v u, gc v (σ (χ.prod false * χ.prod true) u)]
  ring

theorem X_self (x : V) : X χ x x = G x x / 2 := by
  have := X_add (χ := χ) x x
  linarith

theorem X_zero {x : V} (h : X χ x x ≤ 0) : x = 0 := by
  rw [X_self] at h
  exact zero_of_self cs (by linarith)

theorem N_d {a : V} (h : ¬ SUP1.Terminal χ a) : N χ (dvec χ a) = lpt χ a :=
  N_eq (by rw [d_diff h, l_N h])

theorem X_d {a : V} (h : ¬ SUP1.Terminal χ a) (y : V) : X χ (dvec χ a) y = G (lpt χ a) y := by
  rw [X_apply, N_d h]

theorem X_d_right {a : V} (h : ¬ SUP1.Terminal χ a) (x : V) : X χ x (dvec χ a) = -G x (lpt χ (Rphi χ a)) := by
  have h1 := X_add (χ := χ) x (dvec χ a)
  have h2 : G x (dvec χ a) = G x (lpt χ a) - G x (lpt χ (Rphi χ a)) := by rw [d_diff h, map_sub]
  rw [X_d h, gc (lpt χ a) x] at h1
  linarith

/-! ### Every vector lies in the cone of a cluster -/

theorem cover (hirr : IsIrreducible M) (χ : Bicolouring cs) (x : V) :
    ∃ D ∈ clusters χ, ∃ n : V → ℝ, (∀ z ∈ D, 0 ≤ n z) ∧ x = ∑ z ∈ D, n z • lpt χ z := by
  obtain ⟨g, hg⟩ := F8.exists_mem_closedChamber cs x
  obtain ⟨D, hD, h⟩ := HXCAMBORDAux.exists_cham hirr χ g⁻¹
  refine ⟨D, hD, ?_⟩
  have hx : x ∈ CAMBORD.chamber cs g⁻¹ := fun i => by
    have := hg i
    rw [gc, adjoint, gc]
    exact this
  exact h hx

/-! ### Pairings inside one cluster -/

/-- `(d_a, l_b) ≥ 0` for labels `a`, `b` of one cluster. -/
theorem d_l_nonneg (hirr : IsIrreducible M) {D : Finset V} (hD : D ∈ clusters χ) {a b : V} (ha : a ∈ D) (hb : b ∈ D) :
    0 ≤ G (dvec χ a) (lpt χ b) := by
  have hL := cluster_labels hD
  by_cases hT : SUP1.Terminal χ a
  · rw [d_T hT]; simp
  rcases Nat.lt_or_ge (col χ a) (col χ b) with h | h
  · have hne : a ≠ b := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [d_N hT, zero_pairing_for_compat hirr (hL ha) (hL hb) h.le (face_compat hD ha hb hne)]
  · exact (law1 hirr (hL ha) (hL hb) hT).1 (by omega)

/-- `(d_a, l_b) = 0` for distinct labels `a`, `b` of one cluster with `col a ≤ col b`. -/
theorem d_l_zero (hirr : IsIrreducible M) {D : Finset V} (hD : D ∈ clusters χ) {a b : V} (ha : a ∈ D) (hb : b ∈ D)
    (hne : a ≠ b) (h : col χ a ≤ col χ b) : G (dvec χ a) (lpt χ b) = 0 := by
  have hL := cluster_labels hD
  by_cases hT : SUP1.Terminal χ a
  · rw [d_T hT]; simp
  · rw [d_N hT, zero_pairing_for_compat hirr (hL ha) (hL hb) h (face_compat hD ha hb hne)]

/-! ### The early part of `g^C_a` -/

/-- `(1 - c')⁻¹ (d_a - t_a)` is the part of `g^C_a` on the labels of `C` in the columns up to `col a`. -/
theorem early (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ aPos cs)
    (hT : ¬ SUP1.Terminal χ a) (hg : IsG χ C a g) :
    ∃ c : V → ℝ, N χ (dvec χ a - (lpt χ a - g)) = ∑ b ∈ C.filter (fun b => col χ b ≤ col χ a), c b • lpt χ b := by
  have hL := cluster_labels hC
  obtain ⟨c, hc⟩ := cluster_expansion hirr hC g
  refine ⟨c, N_eq ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ b ∈ C.filter (fun b => col χ b ≤ col χ a), c b • lpt χ b := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ b ∈ C.filter (fun b => ¬ col χ b ≤ col χ a), c b • lpt χ b := ⟨_, rfl⟩
  have hAE : g = A + E := by rw [hc, hA, hE, Finset.sum_filter_add_sum_filter_not]
  rw [← hA]
  obtain ⟨TA, hTA⟩ : ∃ y, y = σ (χ.prod false * χ.prod true) A := ⟨_, rfl⟩
  obtain ⟨Tl, hTl⟩ : ∃ y, y = σ (χ.prod false * χ.prod true) (lpt χ a) := ⟨_, rfl⟩
  have hd : dvec χ a = lpt χ a - Tl := by rw [d_diff hT, l_N hT, hTl]
  have hao : col χ a < χ.order := not_T_col hirr ha hT
  -- `(c' A, E) = (A, E)`
  have h1 : G TA E = G A E := by
    rw [hTA, hA, hE]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun e he => congrArg _ (Finset.sum_congr rfl fun b hb => ?_)
    obtain ⟨hbC, hbc⟩ := Finset.mem_filter.mp hb
    obtain ⟨heC, hec⟩ := Finset.mem_filter.mp he
    have hbT : ¬ SUP1.Terminal χ b := fun h => by
      have := (terminal_iff hirr (hL hbC)).mp h; omega
    have h2 := d_l_zero hirr hC hbC heC (fun e' => by rw [e'] at hbc; exact hec hbc) (by omega)
    rw [d_diff hbT, l_N hbT, map_sub, LinearMap.sub_apply] at h2
    rw [sub_eq_zero.mp h2]
  -- `(l_a, A) = (g, A)` and `(c' l_a, E) = (g, E)`
  have h3 : G (lpt χ a) A = G g A := by
    rw [hA]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hbC, hbc⟩ := Finset.mem_filter.mp hb
    have h2 := (law1 hirr ha (hL hbC) hT).1 (by omega)
    rw [gc g, hg b hbC, beta_eq hirr ha (hL hbC), max_eq_left (by linarith), add_zero]
  have h4 : G Tl E = G g E := by
    rw [hE]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hbC, hbc⟩ := Finset.mem_filter.mp hb
    have h2 := (law1 hirr ha (hL hbC) hT).2 (by omega)
    rw [gc g, hg b hbC, beta_eq hirr ha (hL hbC), max_eq_right (by linarith), hd, map_sub, LinearMap.sub_apply]
    ring_nf
  have h5 : G g g = G (lpt χ a) (lpt χ a) := gram_inv hirr hC ha ha hg hg (Or.inl rfl)
  have h6 : G TA TA = G A A := by rw [hTA, isometry]
  have h7 : G Tl Tl = G (lpt χ a) (lpt χ a) := by rw [hTl, isometry]
  have h8 : G Tl TA = G (lpt χ a) A := by rw [hTl, hTA, isometry]
  have h9 : Tl - (TA + E) = 0 := by
    apply zero_of_self cs
    have e1 : G g g = G A A + 2 * G A E + G E E := by
      rw [hAE]; simp only [map_add, LinearMap.add_apply]; rw [gc E A]; ring
    have e2 : G g g = G g A + G g E := by conv_lhs => rw [hAE, map_add, ← hAE]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    rw [gc E TA, gc TA Tl, gc E Tl, h8, h3, h4, h7, h6, h1]
    linarith
  rw [← hTA, hd]
  have : Tl = TA + E := sub_eq_zero.mp h9
  rw [this, hAE]; abel

/-! ### The sign law for `X(d_a - t_a, t_a')` -/

theorem xi_zero_col (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a a' g g' : V} (ha : a ∈ aPos cs)
    (ha' : a' ∈ aPos cs) (hg : IsG χ C a g) (hg' : IsG χ C a' g')
    (h : SUP1.Terminal χ a ∨ SUP1.Terminal χ a' ∨ col χ a ≤ col χ a' + 1) :
    X χ (dvec χ a - (lpt χ a - g)) (lpt χ a' - g') = 0 := by
  by_cases hT : SUP1.Terminal χ a
  · rw [d_T hT, isG_last hirr hC ha hT hg]; simp
  by_cases hT' : SUP1.Terminal χ a'
  · rw [isG_last hirr hC ha' hT' hg']; simp
  have hcol : col χ a ≤ col χ a' + 1 := (h.resolve_left hT).resolve_left hT'
  obtain ⟨c, hc⟩ := early hirr hC ha hT hg
  rw [X_apply, hc, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun b hb => ?_
  obtain ⟨hbC, hbc⟩ := Finset.mem_filter.mp hb
  rw [map_smul, LinearMap.smul_apply, isG_iff hirr hC ha' hg' hbC,
    min_eq_left ((law1 hirr ha' (cluster_labels hC hbC) hT').1 (by omega)), smul_zero]

theorem xi_add {a a' g g' : V} (hT : ¬ SUP1.Terminal χ a) (hT' : ¬ SUP1.Terminal χ a') :
    X χ (dvec χ a - (lpt χ a - g)) (lpt χ a' - g') + X χ (dvec χ a' - (lpt χ a' - g')) (lpt χ a - g) =
      G (lpt χ a) (lpt χ a') - G g g' := by
  have h := X_add (χ := χ) (lpt χ a - g) (lpt χ a' - g')
  have h1 := X_d hT (lpt χ a' - g')
  have h2 := X_d hT' (lpt χ a - g)
  rw [map_sub (X χ) (dvec χ a), map_sub (X χ) (dvec χ a'), LinearMap.sub_apply, LinearMap.sub_apply, h1, h2]
  have h3 : G (lpt χ a - g) (lpt χ a' - g') =
      G (lpt χ a) (lpt χ a') - G (lpt χ a) g' - G g (lpt χ a') + G g g' := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [h3] at h
  rw [map_sub (G (lpt χ a)), map_sub (G (lpt χ a')), gc (lpt χ a') (lpt χ a), gc (lpt χ a') g]
  linarith

theorem xi_nonpos (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a a' g g' : V} (ha : a ∈ aPos cs)
    (ha' : a' ∈ aPos cs) (hg : IsG χ C a g) (hg' : IsG χ C a' g') :
    X χ (dvec χ a - (lpt χ a - g)) (lpt χ a' - g') ≤ 0 := by
  by_cases h : SUP1.Terminal χ a ∨ SUP1.Terminal χ a' ∨ col χ a ≤ col χ a' + 1
  · exact (xi_zero_col hirr hC ha ha' hg hg' h).le
  push Not at h
  obtain ⟨hT, hT', hc⟩ := h
  have h1 := xi_add (χ := χ) (g := g) (g' := g') hT hT'
  rw [xi_zero_col hirr hC ha' ha hg' hg (Or.inr (Or.inr (by omega))), add_zero] at h1
  have h2 := gram_lower hirr hC ha ha' (fun e => by rw [e] at hc; omega) hg hg'
  rw [h1]; linarith

theorem xi_zero (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a a' g g' : V} (ha : a ∈ aPos cs)
    (ha' : a' ∈ aPos cs) (hg : IsG χ C a g) (hg' : IsG χ C a' g') (hcp : a = a' ∨ Compat χ a a') :
    X χ (dvec χ a - (lpt χ a - g)) (lpt χ a' - g') = 0 := by
  by_cases h : SUP1.Terminal χ a ∨ SUP1.Terminal χ a' ∨ col χ a ≤ col χ a' + 1
  · exact xi_zero_col hirr hC ha ha' hg hg' h
  push Not at h
  obtain ⟨hT, hT', hc⟩ := h
  have h1 := xi_add (χ := χ) (g := g) (g' := g') hT hT'
  rw [xi_zero_col hirr hC ha' ha hg' hg (Or.inr (Or.inr (by omega))), add_zero] at h1
  rw [h1, gram_inv hirr hC ha ha' hg hg' hcp, sub_self]

/-! ### Expansion of a vector with nonnegative coordinates in the roots `d_z` of one cluster -/

theorem expansion (hirr : IsIrreducible M) (χ : Bicolouring cs) {t : V} (ht : ∀ k, 0 ≤ t k) :
    ∃ D ∈ clusters χ, ∃ n : V → ℝ, (∀ z ∈ D, 0 ≤ n z) ∧ t = ∑ z ∈ D, n z • dvec χ z := by
  obtain ⟨D, hD, n, hn, e⟩ := cover hirr χ (N χ t)
  have hL := cluster_labels hD
  refine ⟨D, hD, n, hn, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = t - ∑ z ∈ D, n z • dvec χ z := ⟨_, rfl⟩
  have h1 : N χ δ = ∑ z ∈ D.filter (fun z => SUP1.Terminal χ z), n z • lpt χ z := by
    rw [hδ, map_sub, e, map_sum, ← Finset.sum_filter_add_sum_filter_not D (fun z => SUP1.Terminal χ z),
      ← Finset.sum_filter_add_sum_filter_not D (fun z => SUP1.Terminal χ z) (fun z => N χ (n z • dvec χ z))]
    have h2 : ∑ z ∈ D.filter (fun z => SUP1.Terminal χ z), N χ (n z • dvec χ z) = 0 :=
      Finset.sum_eq_zero fun z hz => by rw [d_T (Finset.mem_filter.mp hz).2, smul_zero, map_zero]
    have h3 : ∑ z ∈ D.filter (fun z => ¬ SUP1.Terminal χ z), N χ (n z • dvec χ z) =
        ∑ z ∈ D.filter (fun z => ¬ SUP1.Terminal χ z), n z • lpt χ z :=
      Finset.sum_congr rfl fun z hz => by rw [map_smul, N_d (Finset.mem_filter.mp hz).2]
    rw [h2, h3]; abel
  have h4 : X χ δ δ ≤ 0 := by
    rw [X_apply, h1, map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonpos fun z hz => ?_
    obtain ⟨hzD, hzT⟩ := Finset.mem_filter.mp hz
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (hn z hzD) ?_
    have h5 : G (lpt χ z) (∑ y ∈ D, n y • dvec χ y) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun y hy => ?_
      by_cases hyT : SUP1.Terminal χ y
      · rw [d_T hyT]; simp
      · have h6 := (terminal_iff hirr (hL hzD)).mp hzT
        have h7 := not_T_col hirr (hL hy) hyT
        rw [map_smul, gc, d_l_zero hirr hD hy hzD (fun e' => hyT (by rw [e']; exact hzT)) (by omega), smul_zero]
    obtain ⟨k, rfl⟩ := T_last hzT
    rw [hδ, map_sub, h5, sub_zero, pairL]
    have := ht k
    linarith
  have h5 := X_zero h4
  rw [hδ] at h5
  exact sub_eq_zero.mp h5

/-! ### Membership: `t^C_a` lies in the cone of `R(C, D)` for `a ∈ D` -/

theorem exists_gf (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) :
    ∃ g : V → V, ∀ a ∈ aPos cs, IsG χ C a (g a) := by
  have h := (partners_folds (cs := cs) (χ := χ) hirr).2.1 C hC
  choose! g hg using fun a ha => (h a ha).exists
  exact ⟨g, hg⟩

/-- `t^C_a` is a nonnegative combination of roots `d_z` that are `≤ 0` on `C`; the labels `z` lie in one cluster. -/
theorem below (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) :
    ∃ E ∈ clusters χ, ∃ n : V → ℝ, (∀ z ∈ E, 0 ≤ n z) ∧ lpt χ a - g = ∑ z ∈ E, n z • dvec χ z ∧
      ∀ z ∈ E, n z ≠ 0 → ∀ b ∈ C, G (dvec χ z) (lpt χ b) ≤ 0 := by
  obtain ⟨E, hE, n, hn, e⟩ := expansion hirr χ (t := lpt χ a - g) fun k => by
    have := g_le_label hirr hC ha hg k
    rw [Finsupp.sub_apply]; linarith
  refine ⟨E, hE, n, hn, e, ?_⟩
  have hL := cluster_labels hE
  obtain ⟨gf, hgf⟩ := exists_gf hirr hC
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ z ∈ E, n z • (dvec χ z - (lpt χ z - gf z)) := ⟨_, rfl⟩
  have h1 : lpt χ a - g - δ = ∑ z ∈ E, n z • (lpt χ z - gf z) := by
    rw [e, hδ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← smul_sub]; congr 1; abel
  have h2 : X χ δ (lpt χ a - g - δ) = 0 := by
    rw [h1, hδ]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun y hy => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply]
    have : X χ (dvec χ y - (lpt χ y - gf y)) (lpt χ z - gf z) = 0 :=
      xi_zero hirr hC (hL hy) (hL hz) (hgf y (hL hy)) (hgf z (hL hz)) (by
        by_cases h : y = z
        · exact Or.inl h
        · exact Or.inr (face_compat hE hy hz h))
    rw [this, smul_zero, smul_zero]
  have h3 : X χ δ (lpt χ a - g) ≤ 0 := by
    rw [hδ, map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonpos fun z hz => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hn z hz) (xi_nonpos hirr hC (hL hz) ha (hgf z (hL hz)) hg)
  have h4 : δ = 0 := X_zero (χ := χ) (by rw [map_sub] at h2; linarith)
  intro z hz hz0 b hb
  have h5 : ∑ y ∈ E, n y * (G (dvec χ y) (lpt χ b) - min 0 (G (dvec χ y) (lpt χ b))) = 0 := by
    have h6 : G δ (lpt χ b) = 0 := by rw [h4]; simp
    rw [hδ, map_sum, LinearMap.sum_apply] at h6
    refine Eq.trans ?_ h6
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub, LinearMap.sub_apply, gc (lpt χ y - gf y),
      isG_iff hirr hC (hL hy) (hgf y (hL hy)) hb]
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
    mul_nonneg (hn y hy) (sub_nonneg.mpr (min_le_right _ _))).mp h5 z hz
  have h8 := (mul_eq_zero.mp h7).resolve_left hz0
  have h9 := min_le_left (0 : ℝ) (G (dvec χ z) (lpt χ b))
  linarith

theorem above (hirr : IsIrreducible M) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {a g : V} (ha : a ∈ D)
    (hg : IsG χ C a g) {z h : V} (hz : z ∈ aPos cs) (hh : IsG χ D z h) :
    X χ (lpt χ a - g) (lpt χ z - h) ≤ 0 := by
  have haP := cluster_labels hD ha
  obtain ⟨E, hE, n, hn, e, hneg⟩ := below hirr hD hz hh
  rw [e, map_sum]
  refine Finset.sum_nonpos fun y hy => ?_
  rw [map_smul, smul_eq_mul]
  rcases eq_or_ne (n y) 0 with h0 | h0
  · rw [h0, zero_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (hn y hy) ?_
  have hyP := cluster_labels hE hy
  by_cases hyT : SUP1.Terminal χ y
  · rw [d_T hyT]; simp
  have hRy := R_mem (χ := χ) hirr hyP
  rw [X_d_right hyT, neg_nonpos]
  have h1 := support_pairing hirr hC haP hRy hg
  have h2 : 0 ≤ G (dvec χ a) (lpt χ (Rphi χ y)) := by
    by_cases haT : SUP1.Terminal χ a
    · rw [d_T haT]; simp
    · have h3 := X_d haT (dvec χ y)
      rw [X_d_right hyT, gc (lpt χ a)] at h3
      have := hneg y hy h0 a ha
      linarith
  rw [beta_eq hirr haP hRy, max_eq_left (by linarith), add_zero] at h1
  rw [map_sub, LinearMap.sub_apply]; linarith

/-- For `a ∈ D` the vector `t^C_a = l_a - g^C_a` is a nonnegative combination of roots of `R(C, D)`. -/
theorem in_cone (hirr : IsIrreducible M) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {a g : V}
    (ha : a ∈ D) (hg : IsG χ C a g) :
    ∃ E ∈ clusters χ, ∃ n : V → ℝ, (∀ z ∈ E, 0 ≤ n z) ∧ lpt χ a - g = ∑ z ∈ E, n z • dvec χ z ∧
      ∀ z ∈ E, n z ≠ 0 → dvec χ z ≠ 0 → dvec χ z ∈ SepRoots χ C D := by
  have haP := cluster_labels hD ha
  obtain ⟨E, hE, n, hn, e, hneg⟩ := below hirr hC haP hg
  refine ⟨E, hE, n, hn, e, ?_⟩
  have hL := cluster_labels hE
  obtain ⟨gf, hgf⟩ := exists_gf hirr hD
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ z ∈ E, n z • (lpt χ z - gf z) := ⟨_, rfl⟩
  have h1 : lpt χ a - g - δ = ∑ z ∈ E, n z • (dvec χ z - (lpt χ z - gf z)) := by
    rw [e, hδ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => (smul_sub _ _ _).symm
  have h2 : X χ (lpt χ a - g - δ) δ = 0 := by
    rw [h1, hδ]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun y hy => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply]
    have : X χ (dvec χ y - (lpt χ y - gf y)) (lpt χ z - gf z) = 0 :=
      xi_zero hirr hD (hL hy) (hL hz) (hgf y (hL hy)) (hgf z (hL hz)) (by
        by_cases h : y = z
        · exact Or.inl h
        · exact Or.inr (face_compat hE hy hz h))
    rw [this, smul_zero, smul_zero]
  have h3 : X χ (lpt χ a - g) δ ≤ 0 := by
    rw [hδ, map_sum]
    refine Finset.sum_nonpos fun z hz => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hn z hz) (above hirr hC hD ha hg (hL hz) (hgf z (hL hz)))
  have h4 : δ = 0 := X_zero (χ := χ) (by rw [map_sub, LinearMap.sub_apply] at h2; linarith)
  intro z hz hz0 hd0
  have hzT : ¬ SUP1.Terminal χ z := fun h => hd0 (d_T h)
  refine ⟨d_pos hirr (hL hz) hzT, hneg z hz hz0, fun a' ha' => ?_⟩
  have h5 : ∑ y ∈ E, n y * -(min 0 (G (dvec χ y) (lpt χ a'))) = 0 := by
    have h6 : -(G δ (lpt χ a')) = 0 := by rw [h4]; simp
    rw [hδ, map_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib] at h6
    refine Eq.trans ?_ h6
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, gc (lpt χ y - gf y),
      isG_iff hirr hD (hL hy) (hgf y (hL hy)) ha']
    ring
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
    mul_nonneg (hn y hy) (neg_nonneg.mpr (min_le_left _ _))).mp h5 z hz
  have h8 := (mul_eq_zero.mp h7).resolve_left hz0
  have h9 := min_le_right (0 : ℝ) (G (dvec χ z) (lpt χ a'))
  linarith

theorem in_span (hirr : IsIrreducible M) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {a g : V}
    (ha : a ∈ D) (hg : IsG χ C a g) : lpt χ a - g ∈ SepSpace χ C D := by
  obtain ⟨E, hE, n, _, e, h⟩ := in_cone hirr hC hD ha hg
  rw [e]
  refine Submodule.sum_mem _ fun z hz => ?_
  rcases eq_or_ne (n z) 0 with h0 | h0
  · rw [h0, zero_smul]; exact Submodule.zero_mem _
  rcases eq_or_ne (dvec χ z) 0 with h1 | h1
  · rw [h1, smul_zero]; exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h z hz h0 h1))

/-! ### The pairing with the roots of `R(C, D)` -/

theorem pairing (hirr : IsIrreducible M) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {a g β : V}
    (ha : a ∈ D) (hg : IsG χ C a g) (hβ : β ∈ SepRoots χ C D) : X χ (lpt χ a - g) β = G (lpt χ a) β := by
  obtain ⟨hpos, hCβ, hDβ⟩ := hβ
  have haP := cluster_labels hD ha
  obtain ⟨e, heP, heT, he⟩ := HXCAMBORDAux.label_of_root χ hpos
  have hd : dvec χ e = β := by rw [d_N heT]; exact he
  subst hd
  obtain ⟨gf, hgf⟩ := exists_gf hirr hC
  have hge := hgf e heP
  have ht : lpt χ e - gf e = dvec χ e := by
    apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
    intro b hb
    rw [gc, isG_iff hirr hC heP hge hb, min_eq_right (hCβ b hb)]
  by_cases haT : SUP1.Terminal χ a
  · rw [isG_last hirr hC haP haT hg]
    have h1 := hDβ a ha
    have h2 : G (lpt χ a) (dvec χ e) ≤ 0 := by
      obtain ⟨k, rfl⟩ := T_last haT
      rw [pairL]
      have := d_nonneg (χ := χ) hirr heP k
      linarith
    rw [gc] at h1
    rw [le_antisymm h2 h1]; simp
  have h1 : X χ (dvec χ a - (lpt χ a - g)) (dvec χ e) = 0 := by
    rw [← ht]
    by_cases h : col χ a ≤ col χ e + 1
    · exact xi_zero_col hirr hC haP heP hg hge (Or.inr (Or.inr h))
    push Not at h
    refine le_antisymm (xi_nonpos hirr hC haP heP hg hge) ?_
    have h2 := xi_add (χ := χ) (g := g) (g' := gf e) haT heT
    rw [xi_zero_col hirr hC heP haP hge hg (Or.inr (Or.inr (by omega))), add_zero] at h2
    have h3 := (gramBounds hirr C hC e heP a haP (by omega)
      (by have := not_T_col hirr haP haT; omega) (gf e) g hge hg).2
    have h4 := hDβ a ha
    rw [d_diff heT, map_sub, LinearMap.sub_apply] at h4
    rw [h2, gc (lpt χ a), gc g]; linarith
  rw [map_sub, LinearMap.sub_apply, X_d haT] at h1
  linarith

/-! ### The operator `1 - ρ` -/

/-- `x - ρ x` lies in `U(C, D)`. -/
theorem moved_mem (hirr : IsIrreducible M) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {ρ : W}
    (hρ : Partner χ C D ρ) (x : V) : x - σ ρ x ∈ SepSpace χ C D := by
  obtain ⟨c, hc⟩ := cluster_expansion hirr hD x
  have h : x - σ ρ x = ∑ a ∈ D, c a • (lpt χ a - σ ρ (lpt χ a)) := by
    conv_lhs => rw [hc]
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_sub]
  rw [h]
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (in_span hirr hC hD ha fun b hb => hρ b hb a ha)

/-- `X(x - ρ x, y) = (x, y)` for `y ∈ U(C, D)`. -/
theorem moved_pair (hirr : IsIrreducible M) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {ρ : W}
    (hρ : Partner χ C D ρ) (x : V) {y : V} (hy : y ∈ SepSpace χ C D) : X χ (x - σ ρ x) y = G x y := by
  have h1 : ∀ β ∈ SepRoots χ C D, X χ (x - σ ρ x) β = G x β := by
    intro β hβ
    obtain ⟨c, hc⟩ := cluster_expansion hirr hD x
    have h : x - σ ρ x = ∑ a ∈ D, c a • (lpt χ a - σ ρ (lpt χ a)) := by
      conv_lhs => rw [hc]
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_sub]
    rw [h]
    conv_rhs => rw [hc]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      pairing hirr hC hD ha (fun b hb => hρ b hb a ha) hβ]
  induction hy using Submodule.span_induction with
  | mem β hβ => exact h1 β hβ
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul r y _ hy => rw [map_smul, map_smul, hy]

/-- A vector of a subspace `U` is determined by its pairings `X(·, y)`, `y ∈ U`. -/
theorem X_unique {U : Submodule ℝ V} {u v : V} (hu : u ∈ U) (hv : v ∈ U) (h : ∀ y ∈ U, X χ u y = X χ v y) : u = v := by
  have h1 := h (u - v) (U.sub_mem hu hv)
  refine sub_eq_zero.mp (X_zero (χ := χ) ?_)
  rw [map_sub (X χ) u v, LinearMap.sub_apply, h1, sub_self]

/-- The rule (range in `U`, pairing on `U`) fixes the operator, for every subspace `U`. -/
theorem rule_unique {U : Submodule ℝ V} {f f' : V →ₗ[ℝ] V} (h1 : ∀ x, x - f x ∈ U) (h1' : ∀ x, x - f' x ∈ U)
    (h2 : ∀ x, ∀ y ∈ U, X χ (x - f x) y = G x y) (h2' : ∀ x, ∀ y ∈ U, X χ (x - f' x) y = G x y) : f = f' := by
  refine LinearMap.ext fun x => ?_
  have h := X_unique (χ := χ) (h1 x) (h1' x) fun y hy => by rw [h2 _ y hy, h2' _ y hy]
  exact sub_right_injective h

omit [Fintype B] [Group W] [Finite W] in
/-- A linear map that is injective on `U` and maps `U` into `P` is onto `P` when `dim P ≤ dim U`. -/
theorem onto_of_inj {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (U P : Submodule ℝ E)
    (L : E →ₗ[ℝ] E) (h : ∀ u ∈ U, L u ∈ P) (hi : ∀ u ∈ U, L u = 0 → u = 0)
    (hd : Module.finrank ℝ P ≤ Module.finrank ℝ U) : ∀ p ∈ P, ∃ u ∈ U, L u = p := by
  have h1 : U.map L ≤ P := by rintro _ ⟨u, hu, rfl⟩; exact h u hu
  have h2 : Module.finrank ℝ (U.map L) = Module.finrank ℝ U := by
    have hinj : Function.Injective (L.domRestrict U) := by
      intro u v e
      have e' : L u = L v := e
      exact Subtype.ext (sub_eq_zero.mp (hi _ (U.sub_mem u.2 v.2) (by rw [map_sub, e', sub_self])))
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective (L.domRestrict U) hinj), LinearMap.range_domRestrict]
  have h3 := Submodule.eq_of_le_of_finrank_le h1 (by rw [h2]; exact hd)
  intro p hp
  rw [← h3] at hp
  exact hp

/-- An operator with the rule has range of `1 - f` equal to `U`. -/
theorem rule_range {U : Submodule ℝ V} {f : V →ₗ[ℝ] V} (h1 : ∀ x, x - f x ∈ U)
    (h2 : ∀ x, ∀ y ∈ U, X χ (x - f x) y = G x y) : LinearMap.range (f - LinearMap.id) = U := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have := U.neg_mem (h1 x)
    rwa [neg_sub] at this
  · intro u hu
    obtain ⟨x, _, h⟩ := onto_of_inj U U (LinearMap.id - f) (fun x _ => h1 x) (fun x hx h => by
      have h3 : x - f x = 0 := h
      have h4 := h2 x x hx
      rw [h3] at h4
      exact zero_of_self cs (by rw [← h4]; simp)) le_rfl u hu
    have h3 : x - f x = u := h
    exact ⟨-x, by rw [← h3]; simp [sub_eq_add_neg, add_comm]⟩

/-! ### Reflection length -/

theorem movSp_mul (u w : W) : PRINTBR.movSp cs (u * w) ≤ PRINTBR.movSp cs u ⊔ PRINTBR.movSp cs w := by
  rintro _ ⟨x, rfl⟩
  have h : (σ (u * w) - LinearMap.id : V →ₗ[ℝ] V) x = (σ u - LinearMap.id : V →ₗ[ℝ] V) (σ w x) + (σ w - LinearMap.id : V →ₗ[ℝ] V) x := by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, F16.Glue.geometricRepresentation_mul_apply]; abel
  rw [h]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

theorem refl_len (w : W) : PRINTBR.reflLen cs w = Module.finrank ℝ (PRINTBR.movSp cs w) :=
  CARTER.unitProof_CARTER.1 B W M cs w

theorem refl_len_fix (w : W) : PRINTBR.reflLen cs w + Module.finrank ℝ (PRINTBR.fixSp cs w) = Fintype.card B :=
  CARTER.unitProof_CARTER.2.1 B W M cs w

theorem len_cox (χ : Bicolouring cs) : PRINTBR.reflLen cs (χ.prod false * χ.prod true) = Fintype.card B := by
  have h := refl_len_fix (cs := cs) (χ.prod false * χ.prod true)
  have h1 : PRINTBR.fixSp cs (χ.prod false * χ.prod true) = ⊥ := by
    rw [PRINTBR.fixSp, LinearMap.ker_eq_bot']
    intro x hx
    apply (one_sub_bij χ).1
    rw [map_zero, ← neg_zero, ← hx]; simp
  rw [h1, finrank_bot] at h
  exact h

/-- An element with the rule on `U` lies below `c'` in the absolute order. -/
theorem rule_below {U : Submodule ℝ V} {w : W} (h1 : ∀ x, x - σ w x ∈ U) (h2 : ∀ x, ∀ y ∈ U, X χ (x - σ w x) y = G x y) :
    PRINTBR.absOrd cs w (χ.prod false * χ.prod true) := by
  unfold PRINTBR.absOrd
  apply le_antisymm
  · have hr : PRINTBR.movSp cs w = U := rule_range (χ := χ) h1 h2
    have h3 : Module.finrank ℝ U ≤ Module.finrank ℝ (PRINTBR.fixSp cs (w⁻¹ * (χ.prod false * χ.prod true))) := by
      have hmem : ∀ u : U, N χ (u : V) ∈ PRINTBR.fixSp cs (w⁻¹ * (χ.prod false * χ.prod true)) := by
        rintro ⟨u, hu⟩
        have h4 : N χ u - σ w (N χ u) = u :=
          X_unique (χ := χ) (h1 _) hu fun y hy => by rw [h2 _ y hy, X_apply]
        have h5 := N_spec (χ := χ) u
        have h6 : σ (χ.prod false * χ.prod true) (N χ u) = σ w (N χ u) := by
          have := h5.trans h4.symm
          exact sub_right_injective this
        show N χ u ∈ LinearMap.ker _
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, F16.Glue.geometricRepresentation_mul_apply, h6,
          ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply, sub_self]
      refine LinearMap.finrank_le_finrank_of_injective
        (f := ((N χ).toLinearMap.comp U.subtype).codRestrict (PRINTBR.fixSp cs (w⁻¹ * (χ.prod false * χ.prod true))) hmem) ?_
      intro u v h
      have h7 : N χ (u : V) = N χ (v : V) := congrArg Subtype.val h
      exact Subtype.ext ((N χ).injective h7)
    have h8 := refl_len_fix (cs := cs) (w⁻¹ * (χ.prod false * χ.prod true))
    rw [len_cox, refl_len w, hr]
    omega
  · rw [refl_len, refl_len w, refl_len (w⁻¹ * _)]
    have h := movSp_mul (cs := cs) w (w⁻¹ * (χ.prod false * χ.prod true))
    rw [mul_inv_cancel_left] at h
    exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- An element below `c'` in the absolute order satisfies the rule on its moved space. -/
theorem below_rule {w : W} (h : PRINTBR.absOrd cs w (χ.prod false * χ.prod true)) (x : V) {y : V}
    (hy : y ∈ PRINTBR.movSp cs w) : X χ (x - σ w x) y = G x y := by
  unfold PRINTBR.absOrd at h
  rw [len_cox] at h
  have h1 := refl_len_fix (cs := cs) (w⁻¹ * (χ.prod false * χ.prod true))
  have h2 : ∀ z ∈ PRINTBR.fixSp cs (w⁻¹ * (χ.prod false * χ.prod true)), σ (χ.prod false * χ.prod true) z = σ w z := by
    intro z hz
    have h3 : σ (w⁻¹ * (χ.prod false * χ.prod true)) z - z = 0 := hz
    have h4 := congrArg (σ w) (sub_eq_zero.mp h3)
    rwa [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left] at h4
  -- `1 - c'` maps the fixed space of `w⁻¹ c'` onto the moved space of `w`
  have hmem : ∀ z : PRINTBR.fixSp cs (w⁻¹ * (χ.prod false * χ.prod true)),
      (LinearMap.id - σ (χ.prod false * χ.prod true) : V →ₗ[ℝ] V) (z : V) ∈ PRINTBR.movSp cs w := by
    rintro ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg]
    rw [h2 z hz]; abel
  have hdim : Module.finrank ℝ (PRINTBR.movSp cs w) ≤
      Module.finrank ℝ (PRINTBR.fixSp cs (w⁻¹ * (χ.prod false * χ.prod true))) := by
    rw [← refl_len]; omega
  obtain ⟨z, hz, h5⟩ := onto_of_inj _ _ (LinearMap.id - σ (χ.prod false * χ.prod true) : V →ₗ[ℝ] V)
    (fun z hz => hmem ⟨z, hz⟩) (fun z _ h => (one_sub_bij χ).1 (by rw [h, map_zero])) hdim y hy
  replace h5 : z - σ (χ.prod false * χ.prod true) z = y := h5
  have h6 : N χ y = z := N_eq h5
  have h7 := X_add (χ := χ) (x - σ w x) y
  rw [X_apply y, h6] at h7
  have h8 : y = z - σ w z := by rw [← h5, h2 z hz]
  have h9 := isometry (cs := cs) w x z
  have e1 : G (x - σ w x) y - G z (x - σ w x) = G x y := by
    rw [h8, gc z]
    simp only [map_sub, LinearMap.sub_apply]
    rw [h9]; ring
  linarith

/-! ### The sortable form of `R(C, D)` -/

/-- The vectors `l_a`, `a ∈ D`, and the roots `C_c'^i(u)` are dual to each other up to positive factors. -/
theorem dual_rays (hirr : IsIrreducible M) {D : Finset V} (hD : D ∈ clusters χ) {u : W} (hu : SortOf χ D u) :
    ∃ r : V → B, (∀ a ∈ D, 0 < G (L84F.camRoot cs (CAMBORD.cword χ) u (r a)) (lpt χ a) ∧
      ∀ i, i ≠ r a → G (L84F.camRoot cs (CAMBORD.cword χ) u i) (lpt χ a) = 0) ∧ ∀ a ∈ D, ∀ b ∈ D, r a = r b → a = b := by
  obtain ⟨u', hu', hrays⟩ := HXCAMBORDAux.exists_v χ hD
  have he : u' = u := HXCAMBORDAux.good_unique ⟨hu', HXCAMBORDAux.cone_eq hirr hD hu' hrays⟩ hu
  subst he
  have h1 : ∀ a ∈ D, ∃ i : B, 0 < G (L84F.camRoot cs (CAMBORD.cword χ) u' i) (lpt χ a) ∧
      ∀ i', i' ≠ i → G (L84F.camRoot cs (CAMBORD.cword χ) u' i') (lpt χ a) = 0 := fun a ha => by
    obtain ⟨_, i, _, h2, h3⟩ := hrays a ha
    exact ⟨i, h2, fun i' hne => h3 i' ((HXCAMBORDAux.cox_cword χ).2 i') hne⟩
  haveI : Nonempty B := hirr.1
  choose! r hr using h1
  refine ⟨r, hr, ?_⟩
  have hcard : (Finset.univ : Finset B).card ≤ (D.image r).card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have h0 : L84F.camRoot cs (CAMBORD.cword χ) u' i = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hD
      intro a ha
      rw [(hr a ha).2 i fun e => hi (e ▸ Finset.mem_image_of_mem r ha)]
      simp
    have h2 := root_unit (HXCAMBORDAux.cam_root χ hu' i)
    rw [h0] at h2
    simp at h2
  have h3 : (D.image r).card = D.card :=
    le_antisymm Finset.card_image_le (by rw [HXP6S3Aux.card_of_mem_clusters hD, ← Finset.card_univ]; exact hcard)
  have h4 := Finset.card_image_iff.mp h3
  exact fun a ha b hb e => h4 ha hb e

theorem nonneg_iff (hirr : IsIrreducible M) {D : Finset V} (hD : D ∈ clusters χ) {u : W} (hu : SortOf χ D u) (x : V) :
    (∀ a ∈ D, 0 ≤ G x (lpt χ a)) ↔
      ∃ n : B → ℝ, (∀ i, 0 ≤ n i) ∧ x = ∑ i, n i • L84F.camRoot cs (CAMBORD.cword χ) u i := by
  constructor
  · intro h
    obtain ⟨r, hr, hinj⟩ := dual_rays hirr hD hu
    refine ⟨fun i => ∑ a ∈ D.filter (fun a => r a = i),
      G x (lpt χ a) / G (L84F.camRoot cs (CAMBORD.cword χ) u i) (lpt χ a), fun i => Finset.sum_nonneg fun a ha => ?_, ?_⟩
    · obtain ⟨haD, rfl⟩ := Finset.mem_filter.mp ha
      exact div_nonneg (h a haD) (hr a haD).1.le
    · apply HXP6S3Aux.eq_of_cluster_pairings hirr hD
      intro a ha
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single (r a)]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        beta_reduce
        rw [Finset.sum_eq_single a]
        · rw [div_mul_cancel₀ _ (hr a ha).1.ne']
        · intro b hb hne
          obtain ⟨hbD, hb'⟩ := Finset.mem_filter.mp hb
          exact absurd (hinj b hbD a ha hb') hne
        · intro hn; exact absurd (show a ∈ D.filter (fun b => r b = r a) from Finset.mem_filter.mpr ⟨ha, rfl⟩) hn
      · intro i _ hne
        rw [map_smul, LinearMap.smul_apply, (hr a ha).2 i hne, smul_zero]
      · intro hn; exact absurd (Finset.mem_univ _) hn
  · rintro ⟨n, hn, rfl⟩ a ha
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine mul_nonneg (hn i) ?_
    have h := HXCAMBORDAux.lpt_mem_cone χ ha
    rw [hu.2] at h
    exact h i ((HXCAMBORDAux.cox_cword χ).2 i)

theorem sort_roots (hirr : IsIrreducible M) {C D : Finset V} (hD : D ∈ clusters χ) {v u : W}
    (hv : SortOf χ C v) (hu : SortOf χ D u) : SepRoots χ C D = SortRoots cs χ v u := by
  ext β
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (HXCAMBORDAux.inv_v hv.1 hv.2 h1).mpr h2, (nonneg_iff hirr hD hu β).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (HXCAMBORDAux.inv_v hv.1 hv.2 h1).mp h2, (nonneg_iff hirr hD hu β).mpr h3⟩

theorem sort_unique (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) : ∃! v : W, SortOf χ C v := by
  obtain ⟨v, hv⟩ := HXCAMBORDAux.good_exists hirr hC
  exact ⟨v, hv, fun w hw => HXCAMBORDAux.good_unique hw hv⟩

/-! ### The matrix form -/

theorem matrix_form {U : Submodule ℝ V} {f : V →ₗ[ℝ] V} (h1 : ∀ x, x - f x ∈ U)
    (h2 : ∀ x, ∀ y ∈ U, X χ (x - f x) y = G x y) {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι → V}
    (hr : LinearIndependent ℝ r) (hU : Submodule.span ℝ (Set.range r) = U) {K : Matrix ι ι ℝ}
    (hK : ∀ i j, K i j = X χ (r i) (r j)) :
    IsUnit K.det ∧ ∀ x, f x = x - ∑ i, (∑ j, G x (r j) * K⁻¹ j i) • r i := by
  have hrU : ∀ i, r i ∈ U := fun i => hU ▸ Submodule.subset_span ⟨i, rfl⟩
  have hsum : ∀ (n : ι → ℝ) (j : ι), X χ (∑ i, n i • r i) (r j) = Matrix.vecMul n K j := by
    intro n j
    rw [map_sum, LinearMap.sum_apply]
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hK]
  have hdet : IsUnit K.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨n, hn, h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have h3 : X χ (∑ i, n i • r i) (∑ i, n i • r i) = 0 := by
      rw [map_sum (X χ (∑ i, n i • r i))]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, hsum, h]; simp
    have h4 := X_zero h3.le
    exact hn (funext fun i => Fintype.linearIndependent_iff.mp hr n h4 i)
  refine ⟨hdet, fun x => ?_⟩
  have h5 := h1 x
  rw [← hU] at h5
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h5
  have h6 : Matrix.vecMul n K = fun j => G x (r j) := by
    funext j
    rw [← hsum, hn, h2 x _ (hrU j)]
  have h7 : n = Matrix.vecMul (fun j => G x (r j)) K⁻¹ := by
    rw [← h6, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  have h8 : ∑ i, (∑ j, G x (r j) * K⁻¹ j i) • r i = x - f x := by
    rw [← hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h7]; rfl
  rw [h8]; abel

theorem eul_X (x y : V) : eul χ x y = X χ x y := by
  rw [X_apply, N_eq (lpt_sub x)]; rfl

theorem sep_empty (hirr : IsIrreducible M) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {ρ : W}
    (hρ : Partner χ C D ρ) : ρ = 1 ↔ SepRoots χ C D = ∅ := by
  constructor
  · rintro rfl
    refine Set.eq_empty_iff_forall_notMem.mpr fun β hβ => ?_
    have h := moved_pair hirr hC hD hρ β (Submodule.subset_span hβ)
    rw [F16.Glue.geometricRepresentation_one_apply, sub_self, root_unit hβ.1.1] at h
    simp at h
  · intro h
    apply F16.Glue.geometricRepresentation_injective cs
    refine LinearMap.ext fun x => ?_
    have h1 := moved_mem hirr hC hD hρ x
    rw [SepSpace, h, Submodule.span_empty, Submodule.mem_bot] at h1
    rw [F16.Glue.geometricRepresentation_one_apply]
    exact (sub_eq_zero.mp h1).symm

theorem order_trivial (hirr : IsIrreducible M) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {ρ : W}
    (hρ : Partner χ C D ρ) : ρ = 1 ↔ CAMBORD.ClusterLE χ C D := by
  constructor
  · rintro rfl
    have h := order hirr D hD C hC fun k hk g hg => by
      have h1 : IsG χ C k (lpt χ k) := fun b hb => by
        have := hρ b hb k (Finset.mem_filter.mp hk).1
        rwa [F16.Glue.geometricRepresentation_one_apply] at this
      rw [isG_unique hirr hC hg h1, sub_self]
    rcases h with h | h
    · rw [h]; exact Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  · intro h
    rw [sep_empty hirr hC hD hρ]
    refine Set.eq_empty_iff_forall_notMem.mpr fun β hβ => ?_
    have h1 := HXCAMBORDAux.neg_mono_le hirr h hβ.1 hβ.2.1
    have h2 : β = 0 := HXP6S3Aux.eq_of_cluster_pairings hirr hD fun a ha => by
      rw [le_antisymm (h1 a ha) (hβ.2.2 a ha)]; simp
    have h3 := root_unit (cs := cs) hβ.1.1
    rw [h2] at h3
    simp at h3

/-! ### The product form -/

theorem prefix_filter {q : B → Prop} : ∀ (c ω : List B), c.Nodup → ω <+: c.filter (fun i => q i) →
    ω = c.filter (fun i => i ∈ ω)
  | [], ω, _, h => by simpa using h
  | x :: c, ω, hc, h => by
    obtain ⟨hx, hc'⟩ := List.nodup_cons.mp hc
    by_cases hq : q x
    · rw [List.filter_cons_of_pos (by simpa using hq)] at h
      rcases ω with _ | ⟨y, ω⟩
      · simp
      · obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.mp h
        have ih := prefix_filter c ω hc' h'
        rw [List.filter_cons_of_pos (by simp)]
        congr 1
        conv_lhs => rw [ih]
        refine List.filter_congr fun i hi => ?_
        have : i ≠ y := fun e => hx (e ▸ hi)
        simp [this]
    · rw [List.filter_cons_of_neg (by simpa using hq)] at h
      have ih := prefix_filter c ω hc' h
      have hxω : x ∉ ω := fun hm => hx (List.mem_of_mem_filter (h.subset hm))
      rw [List.filter_cons_of_neg (by simpa using hxω)]
      exact ih

theorem prefix_block {c : List B} (hc : c.Nodup) : ∀ (K : List (Set B)) (ω : List B), K.Pairwise (fun Y Z => Z ⊆ Y) →
    ω <+: L84F.blockWord c K → ∃ K' : List (Set B), K'.Pairwise (fun Y Z => Z ⊆ Y) ∧ L84F.blockWord c K' = ω ∧
      ∀ Y ∈ K', ∃ Z ∈ K, Y ⊆ Z
  | [], ω, _, h => ⟨[], List.Pairwise.nil, (List.prefix_nil.mp h).symm, by simp⟩
  | X :: K, ω, hK, h => by
    obtain ⟨hX, hK'⟩ := List.pairwise_cons.mp hK
    have e : L84F.blockWord c (X :: K) = c.filter (fun i => i ∈ X) ++ L84F.blockWord c K := by
      simp [L84F.blockWord]
    rw [e] at h
    have h' : ω <+: c.filter (fun i => i ∈ X) ∨ ∃ ω', ω = c.filter (fun i => i ∈ X) ++ ω' ∧ ω' <+: L84F.blockWord c K := by
      rcases List.prefix_or_prefix_of_prefix h (List.prefix_append _ _) with h1 | ⟨ω', h1⟩
      · exact Or.inl h1
      · refine Or.inr ⟨ω', h1.symm, ?_⟩
        rw [← h1] at h
        exact (List.prefix_append_right_inj _).mp h
    rcases h' with h1 | ⟨ω', rfl, h1⟩
    · refine ⟨[{i | i ∈ ω}], List.pairwise_singleton _ _, ?_, fun Y hY => ⟨X, List.mem_cons_self, ?_⟩⟩
      · have := prefix_filter c ω hc h1
        conv_rhs => rw [this]
        simp only [L84F.blockWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.filter_congr fun i _ => by simp only [Set.mem_setOf_eq]
      · rw [List.mem_singleton.mp hY]
        intro i hi
        have := List.of_mem_filter (h1.subset hi)
        simpa using this
    · obtain ⟨K', h2, h3, h4⟩ := prefix_block hc K ω' hK' h1
      refine ⟨X :: K', List.pairwise_cons.mpr ⟨fun Y hY => ?_, h2⟩, by simp [L84F.blockWord, ← h3], fun Y hY => ?_⟩
      · obtain ⟨Z, hZ, h5⟩ := h4 Y hY
        exact h5.trans (hX Z hZ)
      · rcases List.mem_cons.mp hY with rfl | hY
        · exact ⟨Y, List.mem_cons_self, subset_rfl⟩
        · obtain ⟨Z, hZ, h5⟩ := h4 Y hY
          exact ⟨Z, List.mem_cons_of_mem _ hZ, h5⟩

omit [Fintype B] [Finite W] in
theorem wordRoots_snoc : ∀ (ω : List B) (s : B),
    wordRoots cs (ω ++ [s]) = wordRoots cs ω ++ [σ (cs.wordProd ω) (simpleRoot s)]
  | [], s => by simp [wordRoots]
  | t :: ω, s => by
    rw [List.cons_append, wordRoots, wordRoots_snoc ω s, wordRoots, List.map_append, List.cons_append,
      CoxeterSystem.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply]
    rfl

theorem pick_snoc (A : Set V) (β : V) : ∀ (L : List V) (U : Submodule ℝ V),
    pick A (L ++ [β]) U = pick A L U ++
      if β ∈ A ∧ β ∉ U ⊔ Submodule.span ℝ {r | r ∈ pick A L U} then [β] else []
  | [], U => by simp [pick]
  | γ :: L, U => by
    by_cases h : γ ∈ A ∧ γ ∉ U
    · have e : U ⊔ Submodule.span ℝ {r | r ∈ γ :: pick A L (U ⊔ Submodule.span ℝ {γ})} =
          U ⊔ Submodule.span ℝ {γ} ⊔ Submodule.span ℝ {r | r ∈ pick A L (U ⊔ Submodule.span ℝ {γ})} := by
        have e1 : {r | r ∈ γ :: pick A L (U ⊔ Submodule.span ℝ {γ})} =
            {γ} ∪ {r | r ∈ pick A L (U ⊔ Submodule.span ℝ {γ})} := by ext r; simp
        rw [e1, Submodule.span_union, sup_assoc]
      have e2 : ∀ L' : List V, pick A (γ :: L') U = γ :: pick A L' (U ⊔ Submodule.span ℝ {γ}) := fun L' => by
        rw [pick, ite_eq_left h]
      rw [List.cons_append, e2, e2, e, pick_snoc A β L]; rfl
    · have e2 : ∀ L' : List V, pick A (γ :: L') U = pick A L' U := fun L' => by rw [pick, ite_eq_right h]
      rw [List.cons_append, e2, e2, pick_snoc A β L]

/-- The kept vectors are linearly independent modulo `U`. -/
theorem pick_dim (A : Set V) : ∀ (L : List V) (U : Submodule ℝ V),
    Module.finrank ℝ (U ⊔ Submodule.span ℝ {r | r ∈ pick A L U} : Submodule ℝ V) = Module.finrank ℝ U + (pick A L U).length
  | [], U => by
    have : {r : V | r ∈ pick A [] U} = ∅ := by ext r; simp [pick]
    rw [this, Submodule.span_empty, sup_bot_eq]; simp [pick]
  | γ :: L, U => by
    by_cases h : γ ∈ A ∧ γ ∉ U
    · have e1 : {r | r ∈ γ :: pick A L (U ⊔ Submodule.span ℝ {γ})} =
          {γ} ∪ {r | r ∈ pick A L (U ⊔ Submodule.span ℝ {γ})} := by ext r; simp
      have e2 : pick A (γ :: L) U = γ :: pick A L (U ⊔ Submodule.span ℝ {γ}) := by rw [pick, ite_eq_left h]
      have h1 : Module.finrank ℝ (U ⊔ Submodule.span ℝ {γ} : Submodule ℝ V) = Module.finrank ℝ U + 1 := by
        apply le_antisymm
        · exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
            (Nat.add_le_add_left (finrank_span_singleton (K := ℝ) (v := γ) fun e => h.2 (by rw [e]; exact U.zero_mem)).le _)
        · refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun e => h.2 ?_)
          rw [e]
          exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self γ)
      rw [e2, e1, Submodule.span_union, ← sup_assoc, pick_dim A L, h1, List.length_cons]
      omega
    · have e2 : pick A (γ :: L) U = pick A L U := by rw [pick, ite_eq_right h]
      rw [e2, pick_dim A L U]

theorem inv_split {w : W} {s : B} (hs : σ w (simpleRoot s) ∈ positiveRoots cs) {γ : V}
    (hγ : γ ∈ positiveRoots cs) : σ (w * cs.simple s)⁻¹ γ ∉ positiveRoots cs ↔
      σ w⁻¹ γ ∉ positiveRoots cs ∨ γ = σ w (simpleRoot s) := by
  have h := (HXCAMBORDAux.inv_step cs hs (u := w * cs.simple s)).mp (HXCAMBORDAux.inv_refl cs _)
  constructor
  · intro h3
    by_contra hn
    push Not at hn
    obtain ⟨h4, h5⟩ := hn
    have h6 : σ w⁻¹ γ ≠ simpleRoot s := fun e => h5 (by
      rw [← e, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply])
    have h7 := L84F.gr_pos cs s h4 h6
    rw [mul_inv_rev, cs.inv_simple, F16.Glue.geometricRepresentation_mul_apply] at h3
    exact h3 h7
  · rintro (h1 | rfl)
    · exact h.1 γ hγ h1
    · exact h.2

/-- One step along the sorting word. -/
theorem fold_step (hirr : IsIrreducible M) {C C' D : Finset V} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ)
    (hD : D ∈ clusters χ) {w : W} {s : B} (hs : σ w (simpleRoot s) ∈ positiveRoots cs) (hw : SortOf χ C w)
    (hw' : SortOf χ C' (w * cs.simple s)) {ρ ρ' : W} (hρ : Partner χ C D ρ) (hρ' : Partner χ C' D ρ') :
    ((∀ a ∈ D, 0 ≤ G (σ w (simpleRoot s)) (lpt χ a)) ∧ σ w (simpleRoot s) ∉ SepSpace χ C D →
      SepSpace χ C' D = SepSpace χ C D ⊔ Submodule.span ℝ {σ w (simpleRoot s)} ∧
        ∀ x, σ ρ' x = reflectIn M (σ w (simpleRoot s)) (σ ρ x)) ∧
    (¬ ((∀ a ∈ D, 0 ≤ G (σ w (simpleRoot s)) (lpt χ a)) ∧ σ w (simpleRoot s) ∉ SepSpace χ C D) →
      SepSpace χ C' D = SepSpace χ C D ∧ ρ' = ρ) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = σ w (simpleRoot s) := ⟨_, rfl⟩
  have hinv : ∀ γ ∈ positiveRoots cs, (∀ b ∈ C', G γ (lpt χ b) ≤ 0) ↔ (∀ b ∈ C, G γ (lpt χ b) ≤ 0) ∨ γ = β :=
    fun γ hγ => by
      rw [← HXCAMBORDAux.inv_v hw'.1 hw'.2 hγ, ← HXCAMBORDAux.inv_v hw.1 hw.2 hγ, hβ]
      exact inv_split hs hγ
  rw [← hβ] at hs ⊢
  have hβC : ¬ ∀ b ∈ C, G β (lpt χ b) ≤ 0 := fun h => by
    have h1 := (HXCAMBORDAux.inv_v hw.1 hw.2 hs).mpr h
    apply h1
    change σ w⁻¹ β ∈ positiveRoots cs
    rw [hβ, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
    exact L84F.sr_pos cs s
  have hβC' : ∀ b ∈ C', G β (lpt χ b) ≤ 0 := (hinv β hs).mpr (Or.inr rfl)
  -- the roots of the two pairs
  have hS1 : (∀ a ∈ D, 0 ≤ G β (lpt χ a)) → SepRoots χ C' D = SepRoots χ C D ∪ {β} := fun h => by
    ext γ
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases (hinv γ h1).mp h2 with h4 | h4
      · exact Or.inl ⟨h1, h4, h3⟩
      · exact Or.inr h4
    · rintro (⟨h1, h2, h3⟩ | h4)
      · exact ⟨h1, (hinv γ h1).mpr (Or.inl h2), h3⟩
      · rw [Set.mem_singleton_iff.mp h4]; exact ⟨hs, hβC', h⟩
  have hS2 : ¬ (∀ a ∈ D, 0 ≤ G β (lpt χ a)) → SepRoots χ C' D = SepRoots χ C D := fun h => by
    ext γ
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases (hinv γ h1).mp h2 with h4 | h4
      · exact ⟨h1, h4, h3⟩
      · exact absurd (h4 ▸ h3) h
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (hinv γ h1).mpr (Or.inl h2), h3⟩
  have hsame : SepSpace χ C' D = SepSpace χ C D → ρ' = ρ := fun h => by
    apply F16.Glue.geometricRepresentation_injective cs
    exact rule_unique (χ := χ) (moved_mem hirr hC' hD hρ') (fun x => h ▸ moved_mem hirr hC hD hρ x)
      (fun x y hy => moved_pair hirr hC' hD hρ' x hy) (fun x y hy => moved_pair hirr hC hD hρ x (h ▸ hy))
  constructor
  · rintro ⟨h1, h2⟩
    have hU : SepSpace χ C' D = SepSpace χ C D ⊔ Submodule.span ℝ {β} := by
      rw [SepSpace, hS1 h1, Submodule.span_union]; rfl
    refine ⟨hU, ?_⟩
    have hne : C ≠ C' := fun e => hβC (e ▸ hβC')
    obtain ⟨r, hr, hr'⟩ := (HXCAMBORDAux.cham_step hirr hC hC' (hβ ▸ hs) (HXCAMBORDAux.good_cham hw)
      (HXCAMBORDAux.good_cham hw')).resolve_left hne
    have hrC' : ∀ b ∈ C', G r (lpt χ b) ≤ 0 := fun b hb => by
      by_cases hbC : b ∈ C
      · rw [gc, hr.2.2.2 b (Finset.mem_inter.mpr ⟨hbC, hb⟩)]
      · obtain ⟨a, ha⟩ := HXCAMBORDAux.sdiff_single hr
        have haC : a ∈ C \ C' := by rw [ha]; exact Finset.mem_singleton_self a
        exact ((HXCAMBORDAux.wall_opp hirr hC hC' hr haC (Finset.mem_sdiff.mpr ⟨hb, hbC⟩)).1 (hr' a haC)).le
    have hrβ : r = β := by
      refine ((hinv r hr.2.2.1).mp hrC').resolve_left fun h => ?_
      obtain ⟨a, ha⟩ := HXCAMBORDAux.sdiff_single hr
      have haC : a ∈ C \ C' := by rw [ha]; exact Finset.mem_singleton_self a
      exact absurd (h a (Finset.mem_sdiff.mp haC).1) (not_le.mpr (hr' a haC))
    subst hrβ
    have hf := (partners_folds (cs := cs) (χ := χ) hirr).2.2 C hC C' hC' D hD r hr (fun e => σ ρ (lpt χ e))
      (fun e => σ ρ' (lpt χ e)) (fun e he b hb => hρ b hb e he) (fun e he b hb => hρ' b hb e he)
    rcases hf with hf | hf
    · exfalso
      have h3 : ρ' = ρ := HXP6JUAux.eq_of_action_on_cluster hirr hD hf
      have h4 : PRINTBR.movSp cs ρ' = SepSpace χ C' D := rule_range (χ := χ) (moved_mem hirr hC' hD hρ')
        fun x y hy => moved_pair hirr hC' hD hρ' x hy
      have h5 : PRINTBR.movSp cs ρ = SepSpace χ C D := rule_range (χ := χ) (moved_mem hirr hC hD hρ)
        fun x y hy => moved_pair hirr hC hD hρ x hy
      apply h2
      rw [← h5, ← h3, h4]
      exact Submodule.subset_span (by rw [hS1 h1]; exact Or.inr rfl)
    · intro x
      obtain ⟨c, hc⟩ := cluster_expansion hirr hD x
      have hlin : ∀ (S : Finset V) (f : V → V), reflectIn M r (∑ a ∈ S, c a • f a) = ∑ a ∈ S, c a • reflectIn M r (f a) := by
        intro S f
        simp only [reflectIn, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div, Finset.sum_smul, smul_smul]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by congr 1; ring
      rw [hc, map_sum, map_sum]
      simp only [map_smul]
      rw [hlin D fun a => σ ρ (lpt χ a)]
      exact Finset.sum_congr rfl fun a ha => by rw [hf a ha]
  · intro h
    have hU : SepSpace χ C' D = SepSpace χ C D := by
      by_cases h1 : ∀ a ∈ D, 0 ≤ G β (lpt χ a)
      · have h2 : β ∈ SepSpace χ C D := by
          by_contra hn; exact h ⟨h1, hn⟩
        rw [SepSpace, hS1 h1, Submodule.span_union, sup_eq_left.mpr]; · rfl
        rw [Submodule.span_le]
        rintro _ rfl
        exact h2
      · rw [SepSpace, hS2 h1]; rfl
    exact ⟨hU, hsame hU⟩

theorem product_form (hirr : IsIrreducible M) {D : Finset V} (hD : D ∈ clusters χ) {u : W} (hu : SortOf χ D u) (ω : List B) :
    (∀ ω' : List B, ω' <+: ω → L84F.IsSortable cs (CAMBORD.cword χ) (cs.wordProd ω')) → cs.IsReduced ω →
    ∀ C ∈ clusters χ, SortOf χ C (cs.wordProd ω) → ∀ ρ : W, Partner χ C D ρ →
      Submodule.span ℝ {r | r ∈ pick (rootCone cs χ u) (wordRoots cs ω) ⊥} = SepSpace χ C D ∧
        ∀ x, σ ρ x = (pick (rootCone cs χ u) (wordRoots cs ω) ⊥).foldl (fun y r => reflectIn M r y) x := by
  induction ω using List.reverseRecOn with
  | nil =>
    intro _ _ C hC hw ρ hρ
    have h1 : SepRoots χ C D = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun γ hγ => ?_
      have h := (HXCAMBORDAux.inv_v hw.1 hw.2 hγ.1).mpr hγ.2.1
      apply h
      change σ (cs.wordProd [])⁻¹ γ ∈ positiveRoots cs
      rw [CoxeterSystem.wordProd_nil, inv_one, F16.Glue.geometricRepresentation_one_apply]
      exact hγ.1
    have h2 := (sep_empty hirr hC hD hρ).mpr h1
    subst h2
    refine ⟨?_, fun x => ?_⟩
    · simp [wordRoots, pick, SepSpace, h1]
    · simp [wordRoots, pick]
  | append_singleton ω s ih =>
    intro hpre hred C' hC' hw' ρ' hρ'
    have hpre' : ∀ ω' : List B, ω' <+: ω → L84F.IsSortable cs (CAMBORD.cword χ) (cs.wordProd ω') :=
      fun ω' h => hpre ω' (h.trans (List.prefix_append _ _))
    have hred' : cs.IsReduced ω := by
      have := hred.take ω.length
      rwa [List.take_left] at this
    obtain ⟨C, hC, hrays⟩ := HXCAMBORDAux.exists_C χ (hpre' ω List.prefix_rfl)
    have hw : SortOf χ C (cs.wordProd ω) := ⟨hpre' ω List.prefix_rfl, HXCAMBORDAux.cone_eq hirr hC (hpre' ω List.prefix_rfl) hrays⟩
    obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
    have hprod : cs.wordProd (ω ++ [s]) = cs.wordProd ω * cs.simple s := by
      rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton]
    have hs : σ (cs.wordProd ω) (simpleRoot s) ∈ positiveRoots cs := by
      refine (HXCAMBORDAux.asc_iff cs _ s).mp ?_
      have h1 : cs.length (cs.wordProd (ω ++ [s])) = (ω ++ [s]).length := hred
      have h2 : cs.length (cs.wordProd ω) = ω.length := hred'
      rw [← hprod, h1, h2]; simp
    rw [hprod] at hw'
    obtain ⟨ih1, ih2⟩ := ih hpre' hred' C hC hw ρ hρ
    obtain ⟨h1, h2⟩ := fold_step hirr hC hC' hD hs hw hw' hρ hρ'
    rw [wordRoots_snoc, pick_snoc, bot_sup_eq, ih1]
    have hcone : σ (cs.wordProd ω) (simpleRoot s) ∈ rootCone cs χ u ↔
        ∀ a ∈ D, 0 ≤ G (σ (cs.wordProd ω) (simpleRoot s)) (lpt χ a) := (nonneg_iff hirr hD hu _).symm
    rw [hcone]
    split_ifs with h
    · obtain ⟨h3, h4⟩ := h1 h
      constructor
      · have e : {r | r ∈ pick (rootCone cs χ u) (wordRoots cs ω) ⊥ ++ [σ (cs.wordProd ω) (simpleRoot s)]} =
            {r | r ∈ pick (rootCone cs χ u) (wordRoots cs ω) ⊥} ∪ {σ (cs.wordProd ω) (simpleRoot s)} := by
          ext r; simp [or_comm]
        rw [e, Submodule.span_union, ih1, h3]
      · intro x
        rw [List.foldl_append, ← ih2 x, h4 x]; rfl
    · obtain ⟨h3, h4⟩ := h2 h
      rw [List.append_nil]
      exact ⟨by rw [ih1, h3], fun x => by rw [h4, ih2 x]⟩

theorem product_unit (hirr : IsIrreducible M) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {ρ : W}
    (hρ : Partner χ C D ρ) {v u : W} (hv : SortOf χ C v) (hu : SortOf χ D u) {K : List (Set B)}
    (hK : K.Pairwise (fun Y Z => Z ⊆ Y)) (h1 : cs.wordProd (L84F.blockWord (CAMBORD.cword χ) K) = v)
    (h2 : cs.length v = (L84F.blockWord (CAMBORD.cword χ) K).length) :
    Submodule.span ℝ {r | r ∈ pick (rootCone cs χ u) (wordRoots cs (L84F.blockWord (CAMBORD.cword χ) K)) ⊥} = SepSpace χ C D ∧
      ∀ x, σ ρ x = (pick (rootCone cs χ u) (wordRoots cs (L84F.blockWord (CAMBORD.cword χ) K)) ⊥).foldl
        (fun y r => reflectIn M r y) x := by
  have hred : cs.IsReduced (L84F.blockWord (CAMBORD.cword χ) K) := by
    change cs.length _ = _
    rw [h1, h2]
  refine product_form hirr hD hu _ (fun ω' h => ?_) hred C hC (by rw [h1]; exact hv) ρ hρ
  obtain ⟨K', h3, h4, _⟩ := prefix_block (HXCAMBORDAux.cox_cword χ).1 K ω' hK h
  refine ⟨K', h3, by rw [h4], ?_⟩
  rw [h4]
  obtain ⟨t, ht⟩ := h
  have := (ht ▸ hred : cs.IsReduced (ω' ++ t)).take ω'.length
  rw [List.take_left] at this
  exact this

end HXP6RHOAux

open HXP6RHOAux P6V F16 in

theorem P6RHO.unitProof_P6RHO : P6RHO.UNIT_P6RHO := by
  intro B W _ M _ _ cs hirr χ
  classical
  refine ⟨fun x => lpt_sub x, fun C hC D hD => ⟨⟨sort_unique hirr hC, sort_unique hirr hD, fun v u hv hu =>
    sort_roots hirr hD hv hu⟩, ?_⟩⟩
  obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
  have h1 := moved_mem hirr hC hD hρ
  have h2 : ∀ x, ∀ y ∈ P6RHO.SepSpace χ C D, X χ (x - F16.CoxeterSystem.geometricRepresentation cs ρ x) y =
      F16.CoxeterMatrix.geometricForm M x y := fun x y hy => moved_pair hirr hC hD hρ x hy
  have hr : PRINTBR.movSp cs ρ = P6RHO.SepSpace χ C D := rule_range (χ := χ) h1 h2
  refine ⟨ρ, ⟨hρ, fun ρ' h' => HXP6JUAux.partner_unique hirr hC hD h' hρ⟩, ?_, ?_, ?_, ?_, sep_empty hirr hC hD hρ,
    order_trivial hirr hC hD hρ, fun v u hv hu K hK h3 h4 => ?_⟩
  · intro ι _ _ r hr hU K hK
    exact matrix_form (χ := χ) h1 h2 hr hU fun i j => by rw [hK, eul_X]
  · intro f
    constructor
    · intro hf
      exact rule_unique (χ := χ) (fun x => (hf x).1) h1 (fun x y hy => by rw [← eul_X]; exact (hf x).2 y hy) h2
    · rintro rfl
      exact fun x => ⟨h1 x, fun y hy => by rw [eul_X]; exact h2 x y hy⟩
  · intro w
    constructor
    · rintro ⟨h3, h4⟩
      apply F16.Glue.geometricRepresentation_injective cs
      refine rule_unique (χ := χ) (U := P6RHO.SepSpace χ C D) (fun x => ?_) h1
        (fun x y hy => below_rule h3 x (h4 ▸ hy)) h2
      rw [← h4]
      exact ⟨-x, by simp [sub_eq_add_neg, add_comm]⟩
    · rintro rfl
      exact ⟨rule_below (χ := χ) h1 h2, hr⟩
  · rw [refl_len, hr]
  · obtain ⟨h5, h6⟩ := product_unit hirr hC hD hρ hv hu hK h3 h4
    refine ⟨h5, ?_, h6⟩
    have h7 := pick_dim (P6RHO.rootCone cs χ u) (P6RHO.wordRoots cs (L84F.blockWord (CAMBORD.cword χ) K)) ⊥
    rw [bot_sup_eq, h5, finrank_bot, zero_add] at h7
    rw [refl_len, hr, h7]
