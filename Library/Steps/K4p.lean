/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R0b
public import Library.Steps.G3w
public import Library.Steps.W2
public import Library.Steps.W3
public import Library.Steps.F4b
public import Library.Steps.K1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace K4

open F26

/-- the face `[S, g]` is stable under
`F ∘ w`: `F S = S`, `w g λ_b = -g λ_{F b}` for the labels `b ∈ S` that are not fixed negative simple labels
(`b ∉ {-α_j :
The faces of `K(F, w)` are the pairs `[S, g]` with this condition. -/
def IsStable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (w g : W) (S : Finset (B →₀ ℝ)) : Prop :=
  E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) ∧
    (∀ b ∈ S, (∀ j : B, χ.colour j = e → b ≠ -simpleRoot j) →
      CoxeterSystem.geometricRepresentation cs w
          (CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b)) =
        -CoxeterSystem.geometricRepresentation cs g
          (E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b))) ∧
    (∀ j : B, χ.colour j = e → -simpleRoot j ∈ S →
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)) =
        CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j))

/-- `W` irreducible of
rank `n ≥ 1`, `J` = the colour class `e`, `w ∈ W`, `p ∈ Fix(w)` off the hyperplanes of the roots not orthogonal to
`Fix(w)`, `Q = W p`. u ω_j = ω_j}`.  If some face of `U_q` is new at `q` (a face `[S, g]` of `K(F, w)`: with `g⁻¹ p = q`; -/
def UNIT_K4 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ q : B →₀ ℝ, (∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) →
    ∀ gq : W, CoxeterSystem.geometricRepresentation cs gq q = p →
    -- some face of U_q is new at q
    (∃ (S : Finset (B →₀ ℝ)) (g : W), S ∈ F16.gammaC (Glue.toF16 χ) ∧ IsStable χ e w g S ∧
      CoxeterSystem.geometricRepresentation cs g⁻¹ p = q ∧ ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) →
    -- (α_j, q) = 0 for every j ∈ J \ A_q
    ∀ j : B, χ.colour j = e →
      ¬ CoxeterSystem.geometricRepresentation cs (R0B.conj w gq) (TWM.fundW M j) = TWM.fundW M j →
      E1.formP M (simpleRoot j) q = 0

end K4

namespace K4PAux

open F26

section Form

variable {B : Type} {M : CoxeterMatrix B}

theorem fadd (x u v : B →₀ ℝ) : E1.formP M x (u + v) = E1.formP M x u + E1.formP M x v := by
  unfold E1.formP
  rw [map_add]
  ring

theorem fsub (x u v : B →₀ ℝ) : E1.formP M x (u - v) = E1.formP M x u - E1.formP M x v := by
  unfold E1.formP
  rw [map_sub]
  ring

theorem fsmul (x : B →₀ ℝ) (r : ℝ) (u : B →₀ ℝ) : E1.formP M x (r • u) = r * E1.formP M x u := by
  unfold E1.formP
  rw [map_smul, smul_eq_mul]
  ring

theorem fneg (x u : B →₀ ℝ) : E1.formP M x (-u) = -E1.formP M x u := by
  unfold E1.formP
  rw [map_neg]
  ring

theorem fsymm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x := by
  unfold E1.formP
  rw [F16.Glue.geometricForm_comm]

theorem fsubl (u v x : B →₀ ℝ) : E1.formP M (u - v) x = E1.formP M u x - E1.formP M v x := by
  rw [fsymm, fsub, fsymm x u, fsymm x v]

theorem fsmull (r : ℝ) (u x : B →₀ ℝ) : E1.formP M (r • u) x = r * E1.formP M u x := by
  rw [fsymm, fsmul, fsymm x u]

theorem fnegl (u x : B →₀ ℝ) : E1.formP M (-u) x = -E1.formP M u x := by
  rw [fsymm, fneg, fsymm x u]

/-- `(γ, c μ + v) = c (γ, μ) + (γ, v)`. -/
theorem fexp (γ μ v : B →₀ ℝ) (c : ℝ) : E1.formP M γ (c • μ + v) = c * E1.formP M γ μ + E1.formP M γ v := by
  rw [fadd, fsmul]

theorem mem_cc (y : B →₀ ℝ) : y ∈ F8.closedChamber M ↔ ∀ i, 0 ≤ E1.formP M (simpleRoot i) y := by
  constructor
  · intro h i
    have h1 : 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) y := h i
    unfold E1.formP
    exact mul_nonneg (by norm_num) h1
  · intro h
    show ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y
    intro i
    have h1 := h i
    unfold E1.formP at h1
    have h2 : 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) y := by linarith
    exact h2

end Form

section Cox

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem mul_apply (cs : CoxeterSystem M W) (a b : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (a * b) v =
      CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs b v) :=
  F26.Glue.geometricRepresentation_mul_apply cs a b v

theorem inv_apply_apply (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs a⁻¹ (CoxeterSystem.geometricRepresentation cs a v) = v :=
  F26.Glue.geometricRepresentation_inv_apply_apply cs a v

theorem apply_inv_apply (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs a⁻¹ v) = v :=
  F26.Glue.geometricRepresentation_apply_inv_apply cs a v

/-- The form is `W`-invariant. -/
theorem formP_inv (cs : CoxeterSystem M W) (x : W) (a b : B →₀ ℝ) :
    E1.formP M (CoxeterSystem.geometricRepresentation cs x a) (CoxeterSystem.geometricRepresentation cs x b) =
      E1.formP M a b := by
  have h := F26.Glue.geometricForm_geometricRepresentation cs x a b
  unfold E1.formP
  exact congrArg (fun t => 2 * t) h

theorem form_conj (cs : CoxeterSystem M W) (w : W) (a v : B →₀ ℝ) :
    E1.formP M a (CoxeterSystem.geometricRepresentation cs w v) =
      E1.formP M (CoxeterSystem.geometricRepresentation cs w⁻¹ a) v := by
  rw [← formP_inv cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ a) v, apply_inv_apply]

theorem mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F26.Glue.geometricRepresentation_mem_roots cs w hβ

theorem refl_apply (cs : CoxeterSystem M W) {γ : B →₀ ℝ} {t : W} (hγ : γ ∈ roots cs)
    (ht : F16.IsRootReflection cs γ t) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs t x = x - E1.formP M γ x • γ :=
  (W2.unitProof_W2 B W M cs).1 γ t hγ ht x

/-- Every root has a reflection. -/
theorem exists_refl (cs : CoxeterSystem M W) {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) :
    ∃ t : W, F16.IsRootReflection cs γ t := by
  obtain ⟨w, i, h⟩ := hγ
  refine ⟨w * cs.simple i * w⁻¹, ?_⟩
  unfold F16.IsRootReflection
  exact ⟨w, i, h, rfl⟩

/-- `(γ, γ) = 2` for a root. -/
theorem form_self (cs : CoxeterSystem M W) {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) : E1.formP M γ γ = 2 := by
  obtain ⟨w, i, rfl⟩ := hγ
  rw [formP_inv]
  exact HXE1Aux.G_self i

/-- `t_γ (t_γ x) = x`. -/
theorem refl_refl (cs : CoxeterSystem M W) {γ : B →₀ ℝ} {t : W} (hγ : γ ∈ roots cs)
    (ht : F16.IsRootReflection cs γ t) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs t (CoxeterSystem.geometricRepresentation cs t x) = x := by
  rw [refl_apply cs hγ ht (CoxeterSystem.geometricRepresentation cs t x), refl_apply cs hγ ht x, fsub, fsmul,
    form_self cs hγ]
  ext k
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

theorem roots_finite (cs : CoxeterSystem M W) : (roots cs).Finite := by
  refine Set.Finite.subset (Set.finite_range
    (fun p : W × B => CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2))) ?_
  rintro β ⟨w, i, rfl⟩
  exact ⟨(w, i), rfl⟩

theorem ne_zero_coord {γ : B →₀ ℝ} (h : γ ≠ 0) : ∃ i, γ i ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  exact h (Finsupp.ext (fun k => by simpa using hcon k))

/-- `ρ = Σ_k ω_k` pairs with `γ` to the sum of its coordinates. -/
theorem form_rho (cs : CoxeterSystem M W) (y : B →₀ ℝ) :
    E1.formP M y (∑ k, TWM.fundW M k) = ∑ k, y k := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h2 : E1.formP M y (TWM.fundW M k) = y k := by
    rw [fsymm]
    exact HXE1Aux.weight_pair cs k y
  exact h2

theorem rho_pos (cs : CoxeterSystem M W) {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) :
    0 < E1.formP M γ (∑ k, TWM.fundW M k) := by
  rw [form_rho cs]
  have h := (F26.Glue.mem_positiveRoots_iff cs γ).mp hγ
  obtain ⟨i, hi⟩ := ne_zero_coord (F26.Glue.root_ne_zero cs h.1)
  exact Finset.sum_pos' (fun k _ => h.2 k) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h.2 i) (Ne.symm hi)⟩

theorem rho_neg (cs : CoxeterSystem M W) {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) (hn : γ ∉ positiveRoots cs) :
    E1.formP M γ (∑ k, TWM.fundW M k) < 0 := by
  obtain ⟨i, hi⟩ := ne_zero_coord (F26.Glue.root_ne_zero cs hγ)
  rcases lt_or_gt_of_ne hi with h | h
  · have h1 := rho_pos cs (F26.Glue.neg_mem_positiveRoots_of_neg cs hγ h)
    rw [fnegl] at h1
    linarith
  · exact absurd (F26.Glue.mem_positiveRoots_of_pos cs hγ h) hn

/-- A root and its negative are not both positive. -/
theorem not_pos_neg (cs : CoxeterSystem M W) {γ : B →₀ ℝ} (h1 : γ ∈ positiveRoots cs)
    (h2 : -γ ∈ positiveRoots cs) : False := by
  have a := rho_pos cs h1
  have b := rho_pos cs h2
  rw [fnegl] at b
  linarith

end Cox

/-- The sign step of the chamber argument, in real numbers. -/
theorem sign_step {m r z c : ℝ} (hm : m ≠ 0) (hlt : |z| + |r| < c * |m|) (hr : 0 ≤ c * m + r) :
    0 ≤ c * m + z := by
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · rw [abs_of_neg hneg] at hlt
    have e : c * -m = -(c * m) := by ring
    rw [e] at hlt
    have := le_abs_self r
    have := abs_nonneg z
    linarith
  · rw [abs_of_pos hpos] at hlt
    have := neg_abs_le z
    have := abs_nonneg r
    linarith

end K4PAux

namespace K4CH

open F26

/-- `Φ_X = {γ ∈ Φ : (γ, x) = 0 for every x ∈ X}`: the roots orthogonal to a set `X ⊆ V` (for `X = λ_S` this is `Φ_S`,
for `X = {q}` it is `Φ_q`). -/
def PhiX {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) :
    Set (B →₀ ℝ) :=
  {γ | γ ∈ roots cs ∧ ∀ x ∈ X, E1.formP M γ x = 0}

/-- `W(Φ_X)`: -/
def HX {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) : Subgroup W :=
  Subgroup.closure {t : W | ∃ γ ∈ PhiX cs X, F16.IsRootReflection cs γ t}

/-- for every finite Coxeter system,
every set `X ⊆ V` and every `v ∈ V`, the orbit `W(Φ_X) v` meets the closed chamber
`{x : (γ, x) ≥ 0 for every γ ∈ Φ_X ∩ Φ⁺}` in exactly one point `q`. -/
def UNIT_CH : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (X : Set (B →₀ ℝ)) (v : B →₀ ℝ),
    ∃ q : B →₀ ℝ,
      (∃ h ∈ HX cs X, CoxeterSystem.geometricRepresentation cs h v = q) ∧
      (∀ γ ∈ PhiX cs X, γ ∈ positiveRoots cs → 0 ≤ E1.formP M γ q) ∧
      ∀ h ∈ HX cs X,
        (∀ γ ∈ PhiX cs X, γ ∈ positiveRoots cs → 0 ≤ E1.formP M γ (CoxeterSystem.geometricRepresentation cs h v)) →
          CoxeterSystem.geometricRepresentation cs h v = q

section Bridge

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem mem_PhiX (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) {γ : B →₀ ℝ} :
    γ ∈ PhiX cs X ↔ γ ∈ roots cs ∧ ∀ x ∈ X, E1.formP M γ x = 0 := Iff.rfl

theorem HX_eq (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) :
    HX cs X = Subgroup.closure {t : W | ∃ γ ∈ F16.roots cs, F16.IsRootReflection cs γ t ∧
      ∀ x ∈ X, W2.formP M γ x = 0} := by
  unfold HX
  congr 1
  ext t
  constructor
  · rintro ⟨γ, hγ, ht⟩
    obtain ⟨hγr, hX⟩ := (mem_PhiX cs X).mp hγ
    exact ⟨γ, hγr, ht, hX⟩
  · rintro ⟨γ, hγ, ht, hX⟩
    exact ⟨γ, (mem_PhiX cs X).mpr ⟨hγ, hX⟩, ht⟩

theorem mem_HX_iff (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) (h : W) :
    h ∈ HX cs X ↔ ∀ x ∈ X, CoxeterSystem.geometricRepresentation cs h x = x := by
  rw [HX_eq]
  exact ((W2.unitProof_W2 B W M cs).2 X h).symm

end Bridge

end K4CH

namespace K4PAux

open F26

section K2Bridge

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem memNQ (q γ : B →₀ ℝ) : γ ∈ R0.NQ cs q ↔ γ ∈ positiveRoots cs ∧ E1.formP M γ q < 0 := Iff.rfl

/-- `Φ_S = Φ_X` for `X = λ_S`. -/
theorem PhiS_eq (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) :
    G3.PhiS χ e S = K4CH.PhiX cs (E1.lamP (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ))) := by
  ext γ
  constructor
  · rintro ⟨h1, h2⟩
    refine (K4CH.mem_PhiX cs _).mpr ⟨h1, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact h2 b hb
  · intro h
    obtain ⟨h1, h2⟩ := (K4CH.mem_PhiX cs _).mp h
    show γ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0
    exact ⟨h1, fun b hb => h2 _ ⟨b, hb, rfl⟩⟩

end K2Bridge

end K4PAux

namespace K4P

open F26

open Classical in
/-- `J*`: the `j ∈ J` (colour class `e`) such that some label `b ∈ S` that is not a fixed negative simple label
(`b ≠ -α_k` for every `k ∈ J`) has `b_j ≠ 0`. -/
noncomputable def Jstar {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Finset B :=
  Finset.univ.filter (fun j => χ.colour j = e ∧
    ∃ b ∈ S, (∀ k : B, χ.colour k = e → b ≠ -simpleRoot k) ∧ b j ≠ 0)

theorem mem_Jstar {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (j : B) :
    j ∈ Jstar χ e S ↔ (χ.colour j = e ∧ ∃ b ∈ S, (∀ k : B, χ.colour k = e → b ≠ -simpleRoot k) ∧ b j ≠ 0) := by
  unfold Jstar
  simp

/-- The condition for `[S, g]` written for `w' = g⁻¹ w g` (`u^h = w'`): `F S = S`,
`w' λ_b = -λ_{F b}` for the labels of `S` that are not fixed negative simple labels, `w' ω_j = ω_j` for `-α_j ∈ S`, `j ∈ J`. -/
def StableAt {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (w' : W) (S : Finset (B →₀ ℝ)) : Prop :=
  E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) ∧
    (∀ b ∈ S, (∀ j : B, χ.colour j = e → b ≠ -simpleRoot j) →
      CoxeterSystem.geometricRepresentation cs w' (E1.lamP (Glue.toF16 χ) e b) =
        -E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) ∧
    (∀ j : B, χ.colour j = e → -simpleRoot j ∈ S →
      CoxeterSystem.geometricRepresentation cs w' (TWM.fundW M j) = TWM.fundW M j)

/-- `θ` acts as `c_K`: `θ x = x - Σ_{k ∈ K} (α_k, x) α_k`. -/
def ThetaAct {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (K : Finset B) (θ : W) :
    Prop :=
  ∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs θ x = x - ∑ k ∈ K, E1.formP M (simpleRoot k) x • simpleRoot k

/-- Piece Fix: under the section's hypotheses on `p`, for `g₁ q = p = g₂ q` the conjugates `g₁⁻¹ w g₁` and
`g₂⁻¹ w g₂` have the same fixed vectors (both fixed spaces are the orthogonal space of the roots orthogonal to `q`). -/
def PieceFix : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (w : W) (p : B →₀ ℝ),
    CoxeterSystem.geometricRepresentation cs w p = p →
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    ∀ (q : B →₀ ℝ) (g₁ g₂ : W), CoxeterSystem.geometricRepresentation cs g₁ q = p →
      CoxeterSystem.geometricRepresentation cs g₂ q = p → ∀ x : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs (R0B.conj w g₁) x = x →
        CoxeterSystem.geometricRepresentation cs (R0B.conj w g₂) x = x

/-- Piece Theta: for a set `K` of nodes of one colour class there is `θ ∈ W` acting as `c_K` (the product of the commuting
simple reflections `s_k`, `k ∈ K`). -/
def PieceTheta : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (K : Finset B), (∀ k ∈ K, χ.colour k = e) → ∃ θ : W, ThetaAct cs K θ

/-- Piece Step1 (step (i)): `θ w'` fixes every `λ_b`, `b ∈ S`, for `θ = c_{J*}`. -/
def PieceStep1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w' θ : W) (S : Finset (B →₀ ℝ)),
    S ∈ F16.gammaC (Glue.toF16 χ) → StableAt χ e w' S → ThetaAct cs (Jstar χ e S) θ →
    ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs (θ * w') (E1.lamP (Glue.toF16 χ) e b) = E1.lamP (Glue.toF16 χ) e b

/-- Piece Chamber: -/
def PieceChamber : Prop := K4CH.UNIT_CH

/-- Piece Step23 (steps (ii) and (iii)): with the chamber fact, `θ Φ_S⁺ = Φ_S⁺`, `θ q = q`, so
`(α_k, q) = 0` for `k ∈ J*`. -/
def PieceStep23 : Prop :=
  K4CH.UNIT_CH →
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w' θ : W) (S : Finset (B →₀ ℝ)) (q : B →₀ ℝ),
    S ∈ F16.gammaC (Glue.toF16 χ) → StableAt χ e w' S → ThetaAct cs (Jstar χ e S) θ →
    (∀ b ∈ S, CoxeterSystem.geometricRepresentation cs (θ * w') (E1.lamP (Glue.toF16 χ) e b) = E1.lamP (Glue.toF16 χ) e b) →
    CoxeterSystem.geometricRepresentation cs w' q = q →
    (∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) →
    ∀ k ∈ Jstar χ e S, E1.formP M (simpleRoot k) q = 0

/-- Piece Step4 (step (iv)): for `j ∈ J \ J*` with `(α_j, q) ≠ 0`, `w'` fixes `ω_j`. -/
def PieceStep4 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w' θ : W) (S : Finset (B →₀ ℝ)) (q : B →₀ ℝ),
    S ∈ F16.gammaC (Glue.toF16 χ) → StableAt χ e w' S → ThetaAct cs (Jstar χ e S) θ →
    (∀ b ∈ S, CoxeterSystem.geometricRepresentation cs (θ * w') (E1.lamP (Glue.toF16 χ) e b) = E1.lamP (Glue.toF16 χ) e b) →
    CoxeterSystem.geometricRepresentation cs w' q = q →
    (∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) →
    (∀ k ∈ Jstar χ e S, E1.formP M (simpleRoot k) q = 0) →
    ∀ j : B, χ.colour j = e → j ∉ Jstar χ e S → E1.formP M (simpleRoot j) q ≠ 0 →
      CoxeterSystem.geometricRepresentation cs w' (TWM.fundW M j) = TWM.fundW M j

theorem stableAt_of (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (w g : W) (S : Finset (B →₀ ℝ)) (h : K4.IsStable χ e w g S) :
    StableAt χ e (g⁻¹ * w * g) S := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun b hb hnf => ?_, fun j hj hm => ?_⟩
  · rw [K4PAux.mul_apply, K4PAux.mul_apply, h2 b hb hnf, map_neg, K4PAux.inv_apply_apply]
  · rw [K4PAux.mul_apply, K4PAux.mul_apply, h3 j hj hm, K4PAux.inv_apply_apply]

theorem unit_of_pieces (hFix : PieceFix) (hTh : PieceTheta) (h1 : PieceStep1) (hCh : PieceChamber)
    (h23 : PieceStep23) (h4 : PieceStep4) : K4.UNIT_K4 := by
  intro B W _ M _ _ cs _hirr _hrank χ e w p hp hP q _hq gq hgq hnew j hj hnot
  obtain ⟨S, g, hS, hst, hgp, hN⟩ := hnew
  have hgq' : CoxeterSystem.geometricRepresentation cs g q = p := by
    rw [← hgp, K4PAux.apply_inv_apply]
  have hwq : CoxeterSystem.geometricRepresentation cs (g⁻¹ * w * g) q = q := by
    rw [K4PAux.mul_apply, K4PAux.mul_apply, hgq', hp, hgp]
  have hSt := stableAt_of B W M cs χ e w g S hst
  obtain ⟨θ, hθ⟩ := hTh B W M cs χ e (Jstar χ e S) (fun k hk => ((mem_Jstar χ e S k).mp hk).1)
  have hfix := h1 B W M cs χ e (g⁻¹ * w * g) θ S hS hSt hθ
  have hz := h23 hCh B W M cs χ e (g⁻¹ * w * g) θ S q hS hSt hθ hfix hwq hN
  by_cases hjs : j ∈ Jstar χ e S
  · exact hz j hjs
  · by_contra hne
    have hw := h4 B W M cs χ e (g⁻¹ * w * g) θ S q hS hSt hθ hfix hwq hN hz j hj hjs hne
    exact hnot (hFix B W M cs w p hp hP q g gq hgq' hgq (TWM.fundW M j) hw)

end K4P

namespace K4CH

open F26

section Proof

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem fix_span (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) {h : W} (hh : h ∈ HX cs X) {μ : B →₀ ℝ}
    (hμ : μ ∈ Submodule.span ℝ X) : CoxeterSystem.geometricRepresentation cs h μ = μ :=
  (HXW2Aux.fix_span cs X h).mp ((mem_HX_iff cs X h).mp hh) μ hμ

/-- A combination `μ` of `X` that is not orthogonal to any root of a finite set `R` that is not orthogonal to `X`. -/
theorem generic (X : Set (B →₀ ℝ)) (R : Finset (B →₀ ℝ)) :
    ∃ μ ∈ Submodule.span ℝ X, ∀ δ ∈ R, (∃ x ∈ X, E1.formP M δ x ≠ 0) → E1.formP M δ μ ≠ 0 := by
  classical
  refine Finset.induction_on R ?_ ?_
  · exact ⟨0, Submodule.zero_mem _, fun δ hδ => by simp at hδ⟩
  · intro δ0 R _ ih
    obtain ⟨μ, hμX, hμ⟩ := ih
    by_cases hc : (∃ x ∈ X, E1.formP M δ0 x ≠ 0) ∧ E1.formP M δ0 μ = 0
    · obtain ⟨⟨x0, hx0X, hx0⟩, h0⟩ := hc
      obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
        (insert (0 : ℝ) (R.image (fun δ => -(E1.formP M δ μ) / E1.formP M δ x0)))
      refine ⟨μ + s • x0, Submodule.add_mem _ hμX (Submodule.smul_mem _ s (Submodule.subset_span hx0X)), ?_⟩
      intro δ hδ hδX
      rw [K4PAux.fadd, K4PAux.fsmul]
      rcases Finset.mem_insert.mp hδ with hd0 | hδR
      · rw [hd0, h0, zero_add]
        have hs0 : s ≠ 0 := by
          rintro rfl
          exact hs (Finset.mem_insert_self _ _)
        exact mul_ne_zero hs0 hx0
      · have hm := hμ δ hδR hδX
        by_cases hd : E1.formP M δ x0 = 0
        · rw [hd, mul_zero, add_zero]
          exact hm
        · intro he
          apply hs
          apply Finset.mem_insert_of_mem
          apply Finset.mem_image.mpr
          refine ⟨δ, hδR, ?_⟩
          rw [div_eq_iff hd]
          linarith
    · refine ⟨μ, hμX, ?_⟩
      intro δ hδ hδX
      rcases Finset.mem_insert.mp hδ with hd0 | hδR
      · intro h0
        rw [hd0] at hδX h0
        exact hc ⟨hδX, h0⟩
      · exact hμ δ hδR hδX

/-- Uniqueness: if `x` and `h x` (`h ∈ W(Φ_X)`) both lie in the closed chamber of `Φ_X ∩ Φ⁺`, then `h x = x`. -/
theorem uniq (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) {x : B →₀ ℝ} {h : W} (hh : h ∈ HX cs X)
    (hx : ∀ γ ∈ PhiX cs X, γ ∈ positiveRoots cs → 0 ≤ E1.formP M γ x)
    (hhx : ∀ γ ∈ PhiX cs X, γ ∈ positiveRoots cs →
      0 ≤ E1.formP M γ (CoxeterSystem.geometricRepresentation cs h x)) :
    CoxeterSystem.geometricRepresentation cs h x = x := by
  classical
  have hRf := K4PAux.roots_finite cs
  obtain ⟨μ, hμX, hμ⟩ := generic (M := M) X hRf.toFinset
  have hμ' : ∀ δ ∈ roots cs, E1.formP M δ μ = 0 → δ ∈ PhiX cs X := by
    intro δ hδ h0
    refine (mem_PhiX cs X).mpr ⟨hδ, fun y hy => ?_⟩
    by_contra hne
    exact hμ δ (hRf.mem_toFinset.mpr hδ) ⟨y, hy, hne⟩ h0
  have hfix : CoxeterSystem.geometricRepresentation cs h μ = μ := fix_span cs X hh hμX
  obtain ⟨ρ, hρ⟩ : ∃ ρ : B →₀ ℝ, ρ = ∑ k, TWM.fundW M k := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ := (hRf.image (fun δ => (|E1.formP M δ x| +
    |E1.formP M δ (CoxeterSystem.geometricRepresentation cs h x)| + |E1.formP M δ ρ|) /
    |E1.formP M δ μ|)).bddAbove
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ δ ∈ roots cs, E1.formP M δ μ ≠ 0 →
      |E1.formP M δ x| + |E1.formP M δ (CoxeterSystem.geometricRepresentation cs h x)| + |E1.formP M δ ρ| <
        c * |E1.formP M δ μ| := by
    refine ⟨C + 1, fun δ hδ hne => ?_⟩
    have h1 : (|E1.formP M δ x| + |E1.formP M δ (CoxeterSystem.geometricRepresentation cs h x)| +
        |E1.formP M δ ρ|) / |E1.formP M δ μ| ≤ C := hC ⟨δ, hδ, rfl⟩
    have hp : 0 < |E1.formP M δ μ| := abs_pos.mpr hne
    rw [div_le_iff₀ hp] at h1
    have e : (C + 1) * |E1.formP M δ μ| = C * |E1.formP M δ μ| + |E1.formP M δ μ| := by ring
    rw [e]
    linarith
  obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber cs (c • μ + ρ)
  have hw' : CoxeterSystem.geometricRepresentation cs w (c • μ + ρ) ∈ F8.closedChamber M := hw
  have hwr := (K4PAux.mem_cc _).mp hw'
  have step : ∀ z : B →₀ ℝ, (∀ γ ∈ PhiX cs X, γ ∈ positiveRoots cs → 0 ≤ E1.formP M γ z) →
      (∀ δ ∈ roots cs, E1.formP M δ μ ≠ 0 → |E1.formP M δ z| + |E1.formP M δ ρ| < c * |E1.formP M δ μ|) →
      CoxeterSystem.geometricRepresentation cs w (c • μ + z) ∈ F8.closedChamber M := by
    intro z hz hcz
    refine (K4PAux.mem_cc _).mpr (fun i => ?_)
    have hr := hwr i
    rw [K4PAux.form_conj] at hr ⊢
    have hδ : CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot i) ∈ roots cs :=
      F26.Glue.apply_simpleRoot_mem_roots cs w⁻¹ i
    generalize CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot i) = δ at hr hδ ⊢
    rw [K4PAux.fexp] at hr ⊢
    by_cases h0 : E1.formP M δ μ = 0
    · rw [h0, mul_zero, zero_add] at hr ⊢
      have hpos : δ ∈ positiveRoots cs := by
        by_contra hn
        have h3 := K4PAux.rho_neg cs hδ hn
        rw [← hρ] at h3
        linarith
      exact hz δ (hμ' δ hδ h0) hpos
    · exact K4PAux.sign_step h0 (hcz δ hδ h0) hr
  have h1 := step x hx (fun δ hδ hne => by
    have := hc δ hδ hne
    have := abs_nonneg (E1.formP M δ (CoxeterSystem.geometricRepresentation cs h x))
    linarith)
  have h2 := step (CoxeterSystem.geometricRepresentation cs h x) hhx (fun δ hδ hne => by
    have := hc δ hδ hne
    have := abs_nonneg (E1.formP M δ x)
    linarith)
  have hha : CoxeterSystem.geometricRepresentation cs h (c • μ + x) =
      c • μ + CoxeterSystem.geometricRepresentation cs h x := by
    rw [map_add, map_smul, hfix]
  have hconj : CoxeterSystem.geometricRepresentation cs (w * h * w⁻¹)
      (CoxeterSystem.geometricRepresentation cs w (c • μ + x)) =
      CoxeterSystem.geometricRepresentation cs w (c • μ + CoxeterSystem.geometricRepresentation cs h x) := by
    rw [K4PAux.mul_apply, K4PAux.mul_apply, K4PAux.inv_apply_apply, hha]
  rw [← hconj] at h2
  have key : CoxeterSystem.geometricRepresentation cs (w * h * w⁻¹)
      (CoxeterSystem.geometricRepresentation cs w (c • μ + x)) =
      CoxeterSystem.geometricRepresentation cs w (c • μ + x) :=
    F8.eq_of_mem_closedChamber cs (x := CoxeterSystem.geometricRepresentation cs w (c • μ + x))
      (w := w * h * w⁻¹) h1 h2
  rw [hconj] at key
  have key2 := congrArg (fun v => CoxeterSystem.geometricRepresentation cs w⁻¹ v) key
  simp only [K4PAux.inv_apply_apply] at key2
  exact add_left_cancel key2

/-- Existence: a point of the orbit with the largest `(·, ρ)` lies in the closed chamber. -/
theorem exists_ch (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) (v : B →₀ ℝ) :
    ∃ h ∈ HX cs X, ∀ γ ∈ PhiX cs X, γ ∈ positiveRoots cs →
      0 ≤ E1.formP M γ (CoxeterSystem.geometricRepresentation cs h v) := by
  obtain ⟨h0, hh0, hmax⟩ := Set.exists_max_image (HX cs X : Set W)
    (fun h => E1.formP M (CoxeterSystem.geometricRepresentation cs h v) (∑ k, TWM.fundW M k))
    (Set.toFinite _) ⟨1, (HX cs X).one_mem⟩
  refine ⟨h0, hh0, fun γ hγ hpos => ?_⟩
  by_contra hneg
  push_neg at hneg
  have hγr : γ ∈ roots cs := ((mem_PhiX cs X).mp hγ).1
  obtain ⟨t, ht⟩ := K4PAux.exists_refl cs hγr
  have htH : t ∈ HX cs X := Subgroup.subset_closure ⟨γ, hγ, ht⟩
  have h1 : E1.formP M (CoxeterSystem.geometricRepresentation cs (t * h0) v) (∑ k, TWM.fundW M k) ≤
      E1.formP M (CoxeterSystem.geometricRepresentation cs h0 v) (∑ k, TWM.fundW M k) :=
    hmax (t * h0) ((HX cs X).mul_mem htH hh0)
  rw [K4PAux.mul_apply, K4PAux.refl_apply cs hγr ht, K4PAux.fsubl, K4PAux.fsmull] at h1
  have h2 := K4PAux.rho_pos cs hpos
  have h3 := mul_neg_of_neg_of_pos hneg h2
  linarith

end Proof

theorem unitProof_CH : UNIT_CH := by
  intro B W _ M _ _ cs X v
  obtain ⟨h0, hh0, hch⟩ := exists_ch cs X v
  refine ⟨CoxeterSystem.geometricRepresentation cs h0 v, ⟨h0, hh0, rfl⟩, hch, fun h hh hhv => ?_⟩
  have hk : h * h0⁻¹ ∈ HX cs X := (HX cs X).mul_mem hh ((HX cs X).inv_mem hh0)
  have e : CoxeterSystem.geometricRepresentation cs h v =
      CoxeterSystem.geometricRepresentation cs (h * h0⁻¹) (CoxeterSystem.geometricRepresentation cs h0 v) := by
    rw [K4PAux.mul_apply, K4PAux.inv_apply_apply]
  rw [e] at hhv ⊢
  exact uniq cs X hk hch hhv

end K4CH

theorem K4P.pieceChamber_proof : K4P.PieceChamber := K4CH.unitProof_CH

namespace K4P

open F26

section S1

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem fsum {B : Type} {M : CoxeterMatrix B} (x : B →₀ ℝ) {ι : Type} (K : Finset ι) (f : ι → B →₀ ℝ) :
    E1.formP M x (∑ i ∈ K, f i) = ∑ i ∈ K, E1.formP M x (f i) := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]

theorem form_simple_zero {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    E1.formP M (simpleRoot i) (simpleRoot j) = 0 := by
  have h0 := Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij h
  show 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0
  rw [mul_eq_zero]
  exact Or.inr h0

theorem form_simple_self (k : B) : E1.formP M (simpleRoot k) (simpleRoot k) = 2 := by
  show 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot k) = 2
  have h : F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot k) = 1 :=
    Glue.geometricForm_simpleRoot_self (M := M) k
  rw [h]
  norm_num

theorem simple_apply' (cs : CoxeterSystem M W)
    (k : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple k) v = v - E1.formP M (simpleRoot k) v • simpleRoot k :=
  Glue.geometricRepresentation_simple_apply cs k v

theorem w3a (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (i : B) :
    E1.formP M (simpleRoot i) (TWM.fundW M i) = 1 :=
  (W3.unitProof_W3 B W M cs (Glue.toF16 χ) e).1 i

theorem w3b (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (i l : B) (h : l ≠ i) :
    E1.formP M (simpleRoot l) (TWM.fundW M i) = 0 :=
  (W3.unitProof_W3 B W M cs (Glue.toF16 χ) e).2.1 i l h

theorem w3f (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (hb : b ∈ F16.aPos cs)
    (hnf : ∀ j : B, χ.colour j = e → b ≠ -simpleRoot j) :
    E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod e) (E1.lamP (Glue.toF16 χ) e b) :=
  (W3.unitProof_W3 B W M cs (Glue.toF16 χ) e).2.2.2.2.2.1 b hb (fun ⟨j, hj, h⟩ => hnf j hj h)

theorem cJ_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e), E1.formP M (simpleRoot i) v • simpleRoot i :=
  Glue.prod_apply cs χ e v

theorem pairL (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (j : B) (hj : χ.colour j = e) :
    E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e b) = b j := by
  classical
  unfold E1.lamP
  rw [fsum, Finset.sum_eq_single j]
  · rw [K4PAux.fsmul, w3a cs χ e j, mul_one]
    show (if χ.colour j = e then b j else -b j) = b j
    rw [if_pos hj]
  · intro i _ hij
    rw [K4PAux.fsmul, w3b cs χ e i j (Ne.symm hij), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- `λ_{-α_k} = -ω_k` for `k ∈ J`. -/
theorem lam_neg (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (hk : χ.colour k = e) :
    E1.lamP (Glue.toF16 χ) e (-simpleRoot k) = -TWM.fundW M k := by
  classical
  unfold E1.lamP
  rw [Finset.sum_eq_single k]
  · show (if χ.colour k = e then (-simpleRoot k : B →₀ ℝ) k else -(-simpleRoot k : B →₀ ℝ) k) • TWM.fundW M k =
      -TWM.fundW M k
    rw [if_pos hk, Finsupp.neg_apply, Glue.simpleRoot_apply_self, neg_one_smul]
  · intro i _ hik
    have h0 : (simpleRoot k : B →₀ ℝ) i = 0 := by
      show (Finsupp.single k (1 : ℝ)) i = 0
      rw [Finsupp.single_apply, if_neg (Ne.symm hik)]
    simp [h0]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- A fixed negative simple label `-α_k` of a cluster face `S` gives `k ∉ J*` (compatibility: `b_k = 0`). -/
theorem not_mem_Jstar (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ))
    (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (k : B) (hm : -simpleRoot k ∈ S) : k ∉ Jstar χ e S := by
  intro hk
  obtain ⟨hkc, b, hb, hnf, hbk⟩ := (mem_Jstar χ e S k).mp hk
  have hS' := (F16.CpfApi.mem_gammaC_iff (Glue.toF16 χ) S).mp hS
  have hne : -simpleRoot k ≠ b := fun h => hnf k hkc h.symm
  have hc := hS'.2 _ hm b hb hne
  have hneg : -F16.simpleRoot k ∈ F16.aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨k, rfl⟩)
  have h0 := ((F49.C1Api.compat_c1 cs (Glue.toF16 χ)).2 _ hneg b (hS'.1 hb) 0 k rfl).mp hc
  exact hbk h0

end S1

end K4P

namespace K4P

open F26

theorem pieceTheta_proof : PieceTheta := by
  intro B W _ M _ _ cs χ e K hK
  classical
  revert hK
  refine Finset.induction_on K ?_ ?_
  · intro _
    exact ⟨1, fun x => by simp⟩
  · intro k K hk ih hK
    obtain ⟨θ, hθ⟩ := ih (fun i hi => hK i (Finset.mem_insert_of_mem hi))
    refine ⟨cs.simple k * θ, fun x => ?_⟩
    have hz : ∀ i ∈ K, E1.formP M (simpleRoot k) (simpleRoot i) = 0 := by
      intro i hi
      have hne : k ≠ i := fun h => hk (h ▸ hi)
      exact form_simple_zero χ hne ((hK k (Finset.mem_insert_self k K)).trans (hK i (Finset.mem_insert_of_mem hi)).symm)
    have hk' : E1.formP M (simpleRoot k) (x - ∑ i ∈ K, E1.formP M (simpleRoot i) x • simpleRoot i) =
        E1.formP M (simpleRoot k) x := by
      rw [K4PAux.fsub, fsum, Finset.sum_eq_zero (fun i hi => by rw [K4PAux.fsmul, hz i hi, mul_zero]), sub_zero]
    rw [K4PAux.mul_apply, hθ x, simple_apply', Finset.sum_insert hk, hk']
    abel

end K4P

namespace K4P

open F26

theorem fixA {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (w : W)
    (p : B →₀ ℝ) (hp : CoxeterSystem.geometricRepresentation cs w p = p)
    (hP : ∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔ ∀ γ ∈ roots cs, E1.formP M γ p = 0 → E1.formP M γ x = 0 := by
  constructor
  · intro hx γ hγ h0
    by_contra hne
    exact hP γ hγ ⟨x, hx, hne⟩ h0
  · intro hx
    have h1 : w ∈ Subgroup.closure {t : W | ∃ γ ∈ F16.roots cs, F16.IsRootReflection cs γ t ∧
        ∀ y ∈ {y : B →₀ ℝ | CoxeterSystem.geometricRepresentation cs w y = y}, W2.formP M γ y = 0} :=
      ((W2.unitProof_W2 B W M cs).2 {y | CoxeterSystem.geometricRepresentation cs w y = y} w).mp (fun y hy => hy)
    have h2 : w ∈ Subgroup.closure {t : W | ∃ γ ∈ F16.roots cs, F16.IsRootReflection cs γ t ∧
        ∀ y ∈ ({x} : Set (B →₀ ℝ)), W2.formP M γ y = 0} := by
      refine Subgroup.closure_mono ?_ h1
      rintro t ⟨γ, hγ, ht, hX⟩
      refine ⟨γ, hγ, ht, ?_⟩
      rintro y rfl
      exact hx γ hγ (hX p hp)
    exact ((W2.unitProof_W2 B W M cs).2 {x} w).mpr h2 x rfl

theorem pieceFix_proof : PieceFix := by
  intro B W _ M _ _ cs w p hp hP q g₁ g₂ h1 h2 x hx
  have hx' : CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g₁ x) =
      CoxeterSystem.geometricRepresentation cs g₁ x := by
    have h := congrArg (CoxeterSystem.geometricRepresentation cs g₁) hx
    unfold R0B.conj at h
    rwa [K4PAux.mul_apply, K4PAux.mul_apply, K4PAux.apply_inv_apply] at h
  have hA := (fixA cs w p hp hP (CoxeterSystem.geometricRepresentation cs g₁ x)).mp hx'
  have hB : CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g₂ x) =
      CoxeterSystem.geometricRepresentation cs g₂ x := by
    refine (fixA cs w p hp hP (CoxeterSystem.geometricRepresentation cs g₂ x)).mpr ?_
    intro γ hγ h0
    have hδ : CoxeterSystem.geometricRepresentation cs (g₁ * g₂⁻¹) γ ∈ roots cs := K4PAux.mem_roots cs _ hγ
    have hq : q = CoxeterSystem.geometricRepresentation cs g₂⁻¹ p := by
      rw [← h2, K4PAux.inv_apply_apply]
    have e1 : E1.formP M (CoxeterSystem.geometricRepresentation cs (g₁ * g₂⁻¹) γ) p = 0 := by
      rw [K4PAux.mul_apply, ← h1, K4PAux.formP_inv, hq, K4PAux.formP_inv]
      exact h0
    have e2 := hA _ hδ e1
    have e3 : E1.formP M γ (CoxeterSystem.geometricRepresentation cs g₂ x) =
        E1.formP M (CoxeterSystem.geometricRepresentation cs (g₁ * g₂⁻¹) γ)
          (CoxeterSystem.geometricRepresentation cs g₁ x) := by
      rw [K4PAux.mul_apply, K4PAux.formP_inv, K4PAux.form_conj]
    rw [e3]
    exact e2
  unfold R0B.conj
  rw [K4PAux.mul_apply, K4PAux.mul_apply, hB, K4PAux.inv_apply_apply]

end K4P

namespace K4P

open F26

theorem pieceStep1_proof : PieceStep1 := by
  intro B W _ M _ _ cs χ e w' θ S hS hst hθ b hb
  classical
  rw [K4PAux.mul_apply]
  by_cases hfix : ∃ k, χ.colour k = e ∧ b = -simpleRoot k
  · obtain ⟨k, hk, rfl⟩ := hfix
    have hkJ := not_mem_Jstar cs χ e S hS k hb
    rw [lam_neg cs χ e k hk, map_neg, hst.2.2 k hk hb, map_neg, hθ]
    have h0 : ∑ i ∈ Jstar χ e S, E1.formP M (simpleRoot i) (TWM.fundW M k) • simpleRoot i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hik : i ≠ k := fun h => hkJ (h ▸ hi)
      rw [w3b cs χ e k i hik, zero_smul]
    rw [h0, sub_zero]
  · have hnf : ∀ j, χ.colour j = e → b ≠ -simpleRoot j := fun j hj h => hfix ⟨j, hj, h⟩
    have hbA : b ∈ F16.aPos cs := ((F16.CpfApi.mem_gammaC_iff (Glue.toF16 χ) S).mp hS).1 hb
    rw [hst.2.1 b hb hnf, map_neg, w3f cs χ e b hbA hnf, map_neg, neg_neg, hθ, cJ_apply]
    have hin : ∀ k ∈ Jstar χ e S,
        E1.formP M (simpleRoot k) (E1.lamP (Glue.toF16 χ) e b -
          ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
            E1.formP M (simpleRoot i) (E1.lamP (Glue.toF16 χ) e b) • simpleRoot i) =
        -E1.formP M (simpleRoot k) (E1.lamP (Glue.toF16 χ) e b) := by
      intro k hk
      have hkc : χ.colour k = e := ((mem_Jstar χ e S k).mp hk).1
      rw [K4PAux.fsub, fsum, Finset.sum_eq_single k]
      · rw [K4PAux.fsmul, form_simple_self]
        ring
      · intro i hi hik
        rw [K4PAux.fsmul, form_simple_zero χ (Ne.symm hik) (hkc.trans (Finset.mem_filter.mp hi).2.symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkc⟩) h
    have hsum : ∑ k ∈ Jstar χ e S,
        E1.formP M (simpleRoot k) (E1.lamP (Glue.toF16 χ) e b -
          ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
            E1.formP M (simpleRoot i) (E1.lamP (Glue.toF16 χ) e b) • simpleRoot i) • simpleRoot k =
        ∑ k ∈ Jstar χ e S, (-E1.formP M (simpleRoot k) (E1.lamP (Glue.toF16 χ) e b)) • simpleRoot k :=
      Finset.sum_congr rfl (fun k hk => by rw [hin k hk])
    have hJs : Jstar χ e S ⊆ Finset.univ.filter (fun i => χ.colour i = e) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, ((mem_Jstar χ e S k).mp hk).1⟩
    have hsub : ∑ i ∈ Jstar χ e S, E1.formP M (simpleRoot i) (E1.lamP (Glue.toF16 χ) e b) • simpleRoot i =
        ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
          E1.formP M (simpleRoot i) (E1.lamP (Glue.toF16 χ) e b) • simpleRoot i := by
      refine Finset.sum_subset hJs (fun i hi hni => ?_)
      have hic : χ.colour i = e := (Finset.mem_filter.mp hi).2
      rw [pairL cs χ e b i hic]
      have hbi : b i = 0 := by
        by_contra hbi
        exact hni ((mem_Jstar χ e S i).mpr ⟨hic, b, hb, hnf, hbi⟩)
      rw [hbi, zero_smul]
    rw [hsum]
    simp only [neg_smul, Finset.sum_neg_distrib]
    rw [hsub]
    abel

end K4P

namespace K4P

open F26

section S23

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `c_K` on vectors: `x - Σ_{k ∈ K} (α_k, x) α_k`. -/
noncomputable def fK (M : CoxeterMatrix B) (K : Finset B) (x : B →₀ ℝ) : B →₀ ℝ :=
  x - ∑ k ∈ K, E1.formP M (simpleRoot k) x • simpleRoot k

theorem fsumL {ι : Type} (K : Finset ι) (f : ι → B →₀ ℝ) (x : B →₀ ℝ) :
    E1.formP M (∑ i ∈ K, f i) x = ∑ i ∈ K, E1.formP M (f i) x := by
  rw [K4PAux.fsymm, fsum]
  exact Finset.sum_congr rfl (fun i _ => K4PAux.fsymm _ _)

theorem pair_fK_in {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (K : Finset B)
    (hK : ∀ k ∈ K, χ.colour k = e) {j : B} (hj : j ∈ K) (x : B →₀ ℝ) :
    E1.formP M (simpleRoot j) (fK M K x) = -E1.formP M (simpleRoot j) x := by
  unfold fK
  rw [K4PAux.fsub, fsum, Finset.sum_eq_single j]
  · rw [K4PAux.fsmul, form_simple_self]
    ring
  · intro i hi hij
    rw [K4PAux.fsmul, form_simple_zero χ (Ne.symm hij) ((hK j hj).trans (hK i hi).symm), mul_zero]
  · intro h
    exact absurd hj h

theorem pair_fK_out {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (K : Finset B)
    (hK : ∀ k ∈ K, χ.colour k = e) {j : B} (hj : j ∉ K) (hjc : χ.colour j = e) (x : B →₀ ℝ) :
    E1.formP M (simpleRoot j) (fK M K x) = E1.formP M (simpleRoot j) x := by
  unfold fK
  rw [K4PAux.fsub, fsum, Finset.sum_eq_zero (fun i hi => by
    rw [K4PAux.fsmul, form_simple_zero χ (fun h => hj (by rw [h]; exact hi)) (hjc.trans (hK i hi).symm), mul_zero]),
    sub_zero]

theorem fK_fK {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (K : Finset B)
    (hK : ∀ k ∈ K, χ.colour k = e) (x : B →₀ ℝ) : fK M K (fK M K x) = x := by
  have hs : ∑ j ∈ K, E1.formP M (simpleRoot j) (fK M K x) • simpleRoot j =
      ∑ j ∈ K, (-E1.formP M (simpleRoot j) x) • simpleRoot j :=
    Finset.sum_congr rfl (fun j hj => by rw [pair_fK_in χ e K hK hj x])
  show fK M K x - ∑ j ∈ K, E1.formP M (simpleRoot j) (fK M K x) • simpleRoot j = x
  rw [hs]
  unfold fK
  simp only [neg_smul, Finset.sum_neg_distrib]
  abel

theorem fK_insert [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (K : Finset B)
    (hK : ∀ k ∈ K, χ.colour k = e) {k : B} (hk : k ∉ K) (hkc : χ.colour k = e) (x : B →₀ ℝ) :
    fK M (insert k K) x = CoxeterSystem.geometricRepresentation cs (cs.simple k) (fK M K x) := by
  rw [simple_apply', pair_fK_out χ e K hK hk hkc]
  unfold fK
  rw [Finset.sum_insert hk]
  abel

theorem fK_simple_out {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (K : Finset B)
    (hK : ∀ k ∈ K, χ.colour k = e) {k : B} (hk : k ∉ K) (hkc : χ.colour k = e) :
    fK M K (simpleRoot k) = simpleRoot k := by
  unfold fK
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [form_simple_zero χ (fun h => hk (by rw [← h]; exact hi)) ((hK i hi).trans hkc.symm), zero_smul]), sub_zero]

theorem fK_symm (K : Finset B) (γ x : B →₀ ℝ) : E1.formP M γ (fK M K x) = E1.formP M (fK M K γ) x := by
  unfold fK
  rw [K4PAux.fsub, K4PAux.fsubl, fsum, fsumL]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [K4PAux.fsmul, K4PAux.fsmull, K4PAux.fsymm γ (simpleRoot k)]
  ring

/-- `c_K` (K in one colour class) maps a positive root other than the `α_k`, `k ∈ K`, to a positive root. -/
theorem fK_pos (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (K : Finset B) :
    (∀ k ∈ K, χ.colour k = e) → ∀ γ ∈ positiveRoots cs, (∀ k ∈ K, γ ≠ simpleRoot k) → fK M K γ ∈ positiveRoots cs := by
  classical
  refine Finset.induction_on K ?_ ?_
  · intro _ γ hγ _
    unfold fK
    simp only [Finset.sum_empty, sub_zero]
    exact hγ
  · intro k K hk ih hK γ hγ hne
    have hK' : ∀ i ∈ K, χ.colour i = e := fun i hi => hK i (Finset.mem_insert_of_mem hi)
    have hkc := hK k (Finset.mem_insert_self k K)
    have hv := ih hK' γ hγ (fun i hi => hne i (Finset.mem_insert_of_mem hi))
    rw [fK_insert cs χ e K hK' hk hkc]
    refine (Glue.simple_apply_mem_positiveRoots cs k hv ?_).1
    intro heq
    apply hne k (Finset.mem_insert_self k K)
    have h2 := congrArg (fK M K) heq
    rw [fK_fK χ e K hK', fK_simple_out χ e K hK' hk hkc] at h2
    exact h2

end S23

end K4P

namespace K4P

open F26

theorem pieceStep23_proof : PieceStep23 := by
  intro hCh B W _ M _ _ cs χ e w' θ S q hS hst hθ hfix hwq hN k hk
  classical
  have hK : ∀ i ∈ Jstar χ e S, χ.colour i = e := fun i hi => ((mem_Jstar χ e S i).mp hi).1
  have hθf : ∀ x, CoxeterSystem.geometricRepresentation cs θ x = fK M (Jstar χ e S) x := fun x => hθ x
  let X : Set (B →₀ ℝ) := E1.lamP (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ))
  have hy : θ * w' ∈ K4CH.HX cs X := (K4CH.mem_HX_iff cs X _).mpr (by
    rintro _ ⟨b, hb, rfl⟩
    exact hfix b hb)
  have hchq : ∀ γ ∈ K4CH.PhiX cs X, γ ∈ positiveRoots cs → 0 ≤ E1.formP M γ q := by
    intro γ hγ hp
    by_contra hlt
    push_neg at hlt
    exact hN γ ((K4PAux.memNQ q γ).mpr ⟨hp, hlt⟩) (by rw [K4PAux.PhiS_eq]; exact hγ)
  have hPhi : ∀ γ ∈ K4CH.PhiX cs X, CoxeterSystem.geometricRepresentation cs θ γ ∈ K4CH.PhiX cs X := by
    intro γ hγ
    obtain ⟨hγr, hγX⟩ := (K4CH.mem_PhiX cs X).mp hγ
    refine (K4CH.mem_PhiX cs X).mpr ⟨K4PAux.mem_roots cs θ hγr, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    have e1 : CoxeterSystem.geometricRepresentation cs θ γ =
        CoxeterSystem.geometricRepresentation cs (θ * w') (CoxeterSystem.geometricRepresentation cs w'⁻¹ γ) := by
      rw [K4PAux.mul_apply, K4PAux.apply_inv_apply]
    rw [e1, ← hfix b hb, K4PAux.formP_inv, ← K4PAux.form_conj]
    by_cases hfx : ∃ j, χ.colour j = e ∧ b = -simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := hfx
      rw [lam_neg cs χ e j hj, map_neg, hst.2.2 j hj hb, ← lam_neg cs χ e j hj]
      exact hγX _ ⟨_, hb, rfl⟩
    · rw [hst.2.1 b hb (fun j hj h => hfx ⟨j, hj, h⟩), K4PAux.fneg, neg_eq_zero]
      have hFb : E3A.Flab (Glue.toF16 χ) e b ∈ S := by
        have h1 : E3A.Flab (Glue.toF16 χ) e b ∈ E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) := ⟨b, hb, rfl⟩
        rw [hst.1] at h1
        exact h1
      exact hγX _ ⟨_, hFb, rfl⟩
  have hpos : ∀ γ ∈ K4CH.PhiX cs X, γ ∈ positiveRoots cs →
      CoxeterSystem.geometricRepresentation cs θ γ ∈ positiveRoots cs := by
    intro γ hγ hp
    rw [hθf]
    refine fK_pos cs χ e (Jstar χ e S) hK γ hp ?_
    intro i hi heq
    obtain ⟨hic, b, hb, _, hbi⟩ := (mem_Jstar χ e S i).mp hi
    have h1 := ((K4CH.mem_PhiX cs X).mp hγ).2 _ ⟨b, hb, rfl⟩
    rw [heq, pairL cs χ e b i hic] at h1
    exact hbi h1
  have hchθ : ∀ γ ∈ K4CH.PhiX cs X, γ ∈ positiveRoots cs →
      0 ≤ E1.formP M γ (CoxeterSystem.geometricRepresentation cs (θ * w') q) := by
    intro γ hγ hp
    rw [K4PAux.mul_apply, hwq, hθf, fK_symm, ← hθf]
    exact hchq _ (hPhi γ hγ) (hpos γ hγ hp)
  have h1q : CoxeterSystem.geometricRepresentation cs 1 q = q := by simp
  obtain ⟨q0, _, _, huniq⟩ := hCh B W M cs X q
  have e1 := huniq 1 (K4CH.HX cs X).one_mem (fun γ hγ hp => by rw [h1q]; exact hchq γ hγ hp)
  have e2 := huniq (θ * w') hy hchθ
  have hq : CoxeterSystem.geometricRepresentation cs θ q = q := by
    have e3 : CoxeterSystem.geometricRepresentation cs (θ * w') q = q := by rw [e2, ← e1, h1q]
    rwa [K4PAux.mul_apply, hwq] at e3
  have h4 : ∑ i ∈ Jstar χ e S, E1.formP M (simpleRoot i) q • simpleRoot i = 0 := by
    have h5 := hθ q
    rw [hq] at h5
    exact sub_eq_self.mp h5.symm
  have hsr : ∀ i : B, (simpleRoot i : B →₀ ℝ) k = if i = k then 1 else 0 := fun i => by
    show (Finsupp.single i (1 : ℝ)) k = _
    rw [Finsupp.single_apply]
  have h6 := congrArg (fun v : B →₀ ℝ => v k) h4
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
    Pi.zero_apply, hsr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hk, ite_true] at h6
  exact h6

end K4P

namespace K4P

open F26

section S4

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem single_eq (i : B) (c : ℝ) : Finsupp.single i c = c • simpleRoot i := by
  show Finsupp.single i c = c • Finsupp.single i (1 : ℝ)
  rw [Finsupp.smul_single_one]

theorem formP_zero_left (q : B →₀ ℝ) : E1.formP M (0 : B →₀ ℝ) q = 0 := by
  rw [show (0 : B →₀ ℝ) = (0 : ℝ) • (0 : B →₀ ℝ) by simp, K4PAux.fsmull, zero_mul]

theorem faddl (x y q : B →₀ ℝ) : E1.formP M (x + y) q = E1.formP M x q + E1.formP M y q := by
  rw [K4PAux.fsymm, K4PAux.fadd, K4PAux.fsymm q x, K4PAux.fsymm q y]

/-- `(α_i, ω_j) = δ_ij`. -/
theorem coord_fund (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (x : B →₀ ℝ) (j : B) :
    E1.formP M x (TWM.fundW M j) = x j := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single x]
  rw [fsumL, Finset.sum_eq_single j]
  · rw [single_eq, K4PAux.fsmull, w3a cs χ e j, mul_one]
  · intro i _ hij
    rw [single_eq, K4PAux.fsmull, w3b cs χ e j i hij, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- a positive root `δ` of `Φ_S` with `(δ, q) = 0`
has `δ_j = 0`, when `α_j ∈ Φ_S`, `(α_j, q) > 0` and `q` is in the closed chamber of `Φ_S ∩ Φ⁺`. -/
theorem star (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ))
    (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (q : B →₀ ℝ) (j : B) (hjS : simpleRoot j ∈ G3.PhiS χ e S)
    (hch : ∀ γ ∈ G3.PhiS χ e S, γ ∈ positiveRoots cs → 0 ≤ E1.formP M γ q)
    (hjq : 0 < E1.formP M (simpleRoot j) q) (δ : B →₀ ℝ) (hδ : δ ∈ G3.PhiS χ e S)
    (hδp : δ ∈ positiveRoots cs) (hδq : E1.formP M δ q = 0) : δ j = 0 := by
  classical
  have hF4 := (F4B.unitProof_F4B B W M cs (Glue.toF16 χ) e S hS j hjS).2
  have hQ : ∀ x ∈ HXF4BAux.PosF (Glue.toF16 χ) e S, HXF4BAux.Nn x ∧ x ≠ 0 := by
    intro x hx
    obtain ⟨hxS, hxp⟩ := (HXF4BAux.mem_PosF (Glue.toF16 χ) e S).mp hx
    refine ⟨fun k => ((Glue.mem_positiveRoots_iff cs x).mp hxp).2 k, fun h0 => ?_⟩
    have h2 := K4PAux.form_self cs hxS.1
    rw [h0, formP_zero_left] at h2
    norm_num at h2
  have hmult : ∀ β ∈ HXF4BAux.PosF (Glue.toF16 χ) e S, ∀ γ ∈ HXF4BAux.PosF (Glue.toF16 χ) e S, ∀ t : ℝ, 0 < t →
      β = t • γ → β = γ := by
    intro β hβ γ hγ t ht hbt
    have hβr := ((HXF4BAux.mem_PosF (Glue.toF16 χ) e S).mp hβ).1.1
    have hγr := ((HXF4BAux.mem_PosF (Glue.toF16 χ) e S).mp hγ).1.1
    have h1 := K4PAux.form_self cs hβr
    rw [hbt, K4PAux.fsmul, K4PAux.fsmull, K4PAux.form_self cs hγr] at h1
    have ht1 : t = 1 := by nlinarith
    rw [hbt, ht1, one_smul]
  have hδQ : δ ∈ HXF4BAux.PosF (Glue.toF16 χ) e S := (HXF4BAux.mem_PosF (Glue.toF16 χ) e S).mpr ⟨hδ, hδp⟩
  have hspan := HXF4BAux.gen _ _ rfl hQ hmult δ hδQ
  suffices key : ∀ v (hv : v ∈ Submodule.span NNReal ((((HXF4BAux.PosF (Glue.toF16 χ) e S).filter
      (fun δ => δ ∉ Submodule.span NNReal ((((HXF4BAux.PosF (Glue.toF16 χ) e S).erase δ) : Finset (B →₀ ℝ)) :
        Set (B →₀ ℝ)))) : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))),
      0 ≤ E1.formP M v q ∧ (E1.formP M v q = 0 → v j = 0) from (key δ hspan).2 hδq
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    simp only [Finset.mem_coe, Finset.mem_filter] at hx
    have hPi : x ∈ F4B.PiS (Glue.toF16 χ) e S := (HXF4BAux.PiS_iff (Glue.toF16 χ) e S).mpr hx
    obtain ⟨hxS, hxp⟩ := (HXF4BAux.mem_PosF (Glue.toF16 χ) e S).mp hx.1
    refine ⟨hch x hxS hxp, fun h0 => hF4 x hPi ?_⟩
    intro hxj
    rw [hxj] at h0
    have h0' : E1.formP M (simpleRoot j) q = 0 := h0
    linarith
  | zero =>
    refine ⟨by rw [formP_zero_left], fun _ => ?_⟩
    simp
  | add x y _ _ hx hy =>
    refine ⟨by rw [faddl]; linarith [hx.1, hy.1], fun h0 => ?_⟩
    rw [faddl] at h0
    have h1 : E1.formP M x q = 0 := by linarith [hx.1, hy.1]
    have h2 : E1.formP M y q = 0 := by linarith [hx.1, hy.1]
    rw [Finsupp.add_apply, hx.2 h1, hy.2 h2, add_zero]
  | smul a x _ hx =>
    rw [NNReal.smul_def]
    refine ⟨by rw [K4PAux.fsmull]; exact mul_nonneg a.2 hx.1, fun h0 => ?_⟩
    rw [K4PAux.fsmull] at h0
    rcases mul_eq_zero.mp h0 with ha | hxq
    · rw [Finsupp.smul_apply, ha, zero_smul]
    · rw [Finsupp.smul_apply, hx.2 hxq, smul_zero]

end S4

end K4P

namespace K4P

open F26

theorem pieceStep4_proof : PieceStep4 := by
  intro B W _ M _ _ cs χ e w' θ S q hS hst hθ hfix hwq hN hz j hj hjs hne
  classical
  by_cases hm : -simpleRoot j ∈ S
  · exact hst.2.2 j hj hm
  have hjr : simpleRoot j ∈ roots cs := ((Glue.mem_positiveRoots_iff cs _).mp (Glue.simpleRoot_mem_positiveRoots cs j)).1
  have hjS : simpleRoot j ∈ G3.PhiS χ e S := by
    show simpleRoot j ∈ roots cs ∧ ∀ b ∈ S, E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e b) = 0
    refine ⟨hjr, fun b hb => ?_⟩
    by_cases hfx : ∃ k, χ.colour k = e ∧ b = -simpleRoot k
    · obtain ⟨k, hk, rfl⟩ := hfx
      have hkj : k ≠ j := fun h => hm (h ▸ hb)
      rw [lam_neg cs χ e k hk, K4PAux.fneg, w3b cs χ e k j (Ne.symm hkj), neg_zero]
    · rw [pairL cs χ e b j hj]
      by_contra hbj
      exact hjs ((mem_Jstar χ e S j).mpr ⟨hj, b, hb, fun k hk h => hfx ⟨k, hk, h⟩, hbj⟩)
  have hch : ∀ γ ∈ G3.PhiS χ e S, γ ∈ positiveRoots cs → 0 ≤ E1.formP M γ q := by
    intro γ hγ hp
    by_contra hlt
    push_neg at hlt
    exact hN γ ((K4PAux.memNQ q γ).mpr ⟨hp, hlt⟩) hγ
  have hjq : 0 < E1.formP M (simpleRoot j) q :=
    lt_of_le_of_ne (hch _ hjS (Glue.simpleRoot_mem_positiveRoots cs j)) (Ne.symm hne)
  have hstar : ∀ δ ∈ G3.PhiS χ e S, E1.formP M δ q = 0 → δ j = 0 := by
    intro δ hδ hδq
    have hδ' : δ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M δ (E1.lamP (Glue.toF16 χ) e b) = 0 := hδ
    obtain ⟨hδr, hδX⟩ := hδ'
    rcases (Glue.root_nonneg_or_nonpos cs δ hδr).1 with hnn | hnp
    · exact star cs χ e S hS q j hjS hch hjq δ hδ ((Glue.mem_positiveRoots_iff cs δ).mpr ⟨hδr, hnn⟩) hδq
    · have hnr : -δ ∈ roots cs := (Glue.neg_mem_roots_iff cs δ).mpr hδr
      have hn : -δ ∈ G3.PhiS χ e S := by
        show -δ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M (-δ) (E1.lamP (Glue.toF16 χ) e b) = 0
        exact ⟨hnr, fun b hb => by rw [K4PAux.fnegl, hδX b hb, neg_zero]⟩
      have hnp' : -δ ∈ positiveRoots cs := (Glue.mem_positiveRoots_iff cs (-δ)).mpr
        ⟨hnr, fun i => by rw [Finsupp.neg_apply]; linarith [hnp i]⟩
      have h1 := star cs χ e S hS q j hjS hch hjq (-δ) hn hnp' (by rw [K4PAux.fnegl, hδq, neg_zero])
      rw [Finsupp.neg_apply, neg_eq_zero] at h1
      exact h1
  have hθq : CoxeterSystem.geometricRepresentation cs θ q = q := by
    rw [hθ q, Finset.sum_eq_zero (fun k hk => by rw [hz k hk, zero_smul]), sub_zero]
  have hyq : CoxeterSystem.geometricRepresentation cs (θ * w') q = q := by
    rw [K4PAux.mul_apply, hwq, hθq]
  let X' : Set (B →₀ ℝ) := {x | (∃ b ∈ S, x = E1.lamP (Glue.toF16 χ) e b) ∨ x = q}
  have h1 : θ * w' ∈ Subgroup.closure {t : W | ∃ γ ∈ F16.roots cs, F16.IsRootReflection cs γ t ∧
      ∀ x ∈ X', W2.formP M γ x = 0} :=
    ((W2.unitProof_W2 B W M cs).2 X' (θ * w')).mp (by
      rintro x (⟨b, hb, rfl⟩ | rfl)
      · exact hfix b hb
      · exact hyq)
  have h2 : θ * w' ∈ Subgroup.closure {t : W | ∃ γ ∈ F16.roots cs, F16.IsRootReflection cs γ t ∧
      ∀ x ∈ ({TWM.fundW M j} : Set (B →₀ ℝ)), W2.formP M γ x = 0} := by
    refine Subgroup.closure_mono ?_ h1
    rintro t ⟨γ, hγ, ht, hX⟩
    refine ⟨γ, hγ, ht, ?_⟩
    rintro x rfl
    have hγS : γ ∈ G3.PhiS χ e S := by
      show γ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0
      exact ⟨hγ, fun b hb => hX _ (Or.inl ⟨b, hb, rfl⟩)⟩
    have hγq : E1.formP M γ q = 0 := hX q (Or.inr rfl)
    show E1.formP M γ (TWM.fundW M j) = 0
    rw [coord_fund cs χ e γ j]
    exact hstar γ hγS hγq
  have hyj : CoxeterSystem.geometricRepresentation cs (θ * w') (TWM.fundW M j) = TWM.fundW M j :=
    ((W2.unitProof_W2 B W M cs).2 {TWM.fundW M j} (θ * w')).mpr h2 _ rfl
  have hθj : CoxeterSystem.geometricRepresentation cs θ (TWM.fundW M j) = TWM.fundW M j := by
    rw [hθ, Finset.sum_eq_zero (fun k hk => by
      rw [w3b cs χ e j k (fun h => hjs (h ▸ hk)), zero_smul]), sub_zero]
  calc CoxeterSystem.geometricRepresentation cs w' (TWM.fundW M j)
      = CoxeterSystem.geometricRepresentation cs θ⁻¹ (CoxeterSystem.geometricRepresentation cs θ
          (CoxeterSystem.geometricRepresentation cs w' (TWM.fundW M j))) := (K4PAux.inv_apply_apply cs θ _).symm
    _ = CoxeterSystem.geometricRepresentation cs θ⁻¹
          (CoxeterSystem.geometricRepresentation cs (θ * w') (TWM.fundW M j)) := by rw [K4PAux.mul_apply]
    _ = CoxeterSystem.geometricRepresentation cs θ⁻¹ (TWM.fundW M j) := by rw [hyj]
    _ = CoxeterSystem.geometricRepresentation cs θ⁻¹
          (CoxeterSystem.geometricRepresentation cs θ (TWM.fundW M j)) := by rw [hθj]
    _ = TWM.fundW M j := K4PAux.inv_apply_apply cs θ _

end K4P

theorem K4.unitProof_K4 : K4.UNIT_K4 := by
  exact K4P.unit_of_pieces K4P.pieceFix_proof K4P.pieceTheta_proof K4P.pieceStep1_proof K4P.pieceChamber_proof
    K4P.pieceStep23_proof K4P.pieceStep4_proof

theorem K4.IsStable_bridge : @K4.IsStable = @K1.IsStable := rfl
