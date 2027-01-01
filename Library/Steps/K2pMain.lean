/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R0b
public import Library.Steps.G3w
public import Library.Steps.W2
public import Library.Steps.K1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace K2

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

/-- `[S, g'] = [S, g]`, that is `[S, g']` is a form of the face `[S, g]`: the two faces have the same
points, `g' λ_b = g λ_b` for every label `b ∈ S`. -/
def SameFace {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (g g' : W) : Prop :=
  ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs g' (E1.lamP (Glue.toF16 χ) e b) =
    CoxeterSystem.geometricRepresentation cs g (E1.lamP (Glue.toF16 χ) e b)

/-- `W(Φ_S)`: -/
def WPhiS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Subgroup W :=
  Subgroup.closure {t : W | ∃ γ ∈ G3.PhiS χ e S, F16.IsRootReflection cs γ t}

/-- `W` irreducible of rank `n ≥ 1`, `J` = the colour
class `e`, `w ∈ W`, `p ∈ Fix(w)` off the hyperplanes of the roots not orthogonal to `Fix(w)`, `Q = W p`.  `O` = the
set of the vectors `g'⁻¹ p` over all forms `[S, g']` of `A` (`SameFace`).  Then (1) `O` is the orbit `W(Φ_S) g⁻¹ p`; (3) so `A` is new at exactly one `q ∈ Q` (`A ∈ U_q`, that is `q ∈ O`, and
`N(q) ∩ Φ_S = ∅`), and `A ∈ U_q` for `q ≠ q_A` only if `|N(q)| > |N(q_A)|`. -/
def UNIT_K2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 0 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (w : W) (p : B →₀ ℝ),
    -- p ∈ Fix(w)
    CoxeterSystem.geometricRepresentation cs w p = p →
    -- p off the hyperplanes of the roots that are not orthogonal to Fix(w)
    (∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w y = y ∧ E1.formP M γ y ≠ 0) →
      E1.formP M γ p ≠ 0) →
    -- A = [S, g] a face of K(F, w)
    ∀ (S : Finset (B →₀ ℝ)) (g : W), S ∈ F16.gammaC (Glue.toF16 χ) → IsStable χ e w g S →
      let O : Set (B →₀ ℝ) :=
        {v | ∃ g' : W, SameFace χ e S g g' ∧ CoxeterSystem.geometricRepresentation cs g'⁻¹ p = v}
      -- (1) the orbit W(Φ_S) g⁻¹ p
      O = {v | ∃ x ∈ WPhiS χ e S,
            CoxeterSystem.geometricRepresentation cs x (CoxeterSystem.geometricRepresentation cs g⁻¹ p) = v} ∧
      ∃ qA ∈ O,
        -- (2) N(q_A) ∩ Φ_S = ∅, q_A the only such point of O, and |N(q)| > |N(q_A)| for every other q ∈ O
        (∀ γ ∈ R0.NQ cs qA, γ ∉ G3.PhiS χ e S) ∧
        (∀ q ∈ O, (∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) → q = qA) ∧
        (∀ q ∈ O, q ≠ qA → (R0.NQ cs qA).ncard < (R0.NQ cs q).ncard) ∧
        -- (3) A is new at exactly one q ∈ Q (namely q_A)
        (∀ q : B →₀ ℝ, ((∃ x : W, CoxeterSystem.geometricRepresentation cs x p = q) ∧ q ∈ O ∧
            ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) ↔ q = qA)

end K2

namespace K2PAux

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

end K2PAux

namespace K2CH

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

end K2CH

namespace K2PAux

open F26

section K2Bridge

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem memNQ (q γ : B →₀ ℝ) : γ ∈ R0.NQ cs q ↔ γ ∈ positiveRoots cs ∧ E1.formP M γ q < 0 := Iff.rfl

/-- `Φ_S = Φ_X` for `X = λ_S`. -/
theorem PhiS_eq (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) :
    G3.PhiS χ e S = K2CH.PhiX cs (E1.lamP (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ))) := by
  ext γ
  constructor
  · rintro ⟨h1, h2⟩
    refine (K2CH.mem_PhiX cs _).mpr ⟨h1, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact h2 b hb
  · intro h
    obtain ⟨h1, h2⟩ := (K2CH.mem_PhiX cs _).mp h
    show γ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0
    exact ⟨h1, fun b hb => h2 _ ⟨b, hb, rfl⟩⟩

/-- `W(Φ_S) = W(Φ_X)` for `X = λ_S`. -/
theorem WPhiS_eq (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) :
    K2.WPhiS χ e S = K2CH.HX cs (E1.lamP (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ))) := by
  unfold K2.WPhiS K2CH.HX
  rw [PhiS_eq]

end K2Bridge

end K2PAux

namespace K2P

open F26

/-- Piece Same: -/
def PieceSame : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (g g' : W),
    K2.SameFace χ e S g g' ↔ g⁻¹ * g' ∈ K2.WPhiS χ e S

/-- Piece Chamber: -/
def PieceChamber : Prop := K2CH.UNIT_CH

/-- Piece Descent: for a positive root `γ` with `(γ, q) < 0` and the reflection `t = t_γ`,
`|N(t q)| < |N(q)|`. -/
def PieceDescent : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (γ q : B →₀ ℝ) (t : W), γ ∈ positiveRoots cs → E1.formP M γ q < 0 → F16.IsRootReflection cs γ t →
    (R0.NQ cs (CoxeterSystem.geometricRepresentation cs t q)).ncard < (R0.NQ cs q).ncard

theorem unit_of_pieces (hS : PieceSame) (hC : PieceChamber) (hD : PieceDescent) : K2.UNIT_K2 := by
  intro B W _ M _ _ cs _ _ χ e w p _ _ S g _ _ O
  obtain ⟨X, hX⟩ : ∃ X : Set (B →₀ ℝ), X = E1.lamP (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) := ⟨_, rfl⟩
  have hW : K2.WPhiS χ e S = K2CH.HX cs X := by rw [hX]; exact K2PAux.WPhiS_eq χ e S
  have hP : G3.PhiS χ e S = K2CH.PhiX cs X := by rw [hX]; exact K2PAux.PhiS_eq χ e S
  have hO : ∀ v, v ∈ O ↔ ∃ x ∈ K2CH.HX cs X,
      CoxeterSystem.geometricRepresentation cs x (CoxeterSystem.geometricRepresentation cs g⁻¹ p) = v := by
    intro v
    show (∃ g' : W, K2.SameFace χ e S g g' ∧ CoxeterSystem.geometricRepresentation cs g'⁻¹ p = v) ↔ _
    constructor
    · rintro ⟨g', hsame, rfl⟩
      refine ⟨g'⁻¹ * g, ?_, ?_⟩
      · have h1 := (hS B W M cs χ e S g g').mp hsame
        rw [hW] at h1
        have e2 : g'⁻¹ * g = (g⁻¹ * g')⁻¹ := by rw [mul_inv_rev, inv_inv]
        rw [e2]
        exact (K2CH.HX cs X).inv_mem h1
      · rw [← K2PAux.mul_apply, mul_assoc, mul_inv_cancel, mul_one]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨g * x⁻¹, ?_, ?_⟩
      · apply (hS B W M cs χ e S g (g * x⁻¹)).mpr
        rw [hW, ← mul_assoc, inv_mul_cancel, one_mul]
        exact (K2CH.HX cs X).inv_mem hx
      · rw [mul_inv_rev, inv_inv, K2PAux.mul_apply]
  have hNiff : ∀ q : B →₀ ℝ, (∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S) ↔
      (∀ γ ∈ K2CH.PhiX cs X, γ ∈ positiveRoots cs → 0 ≤ E1.formP M γ q) := by
    intro q
    rw [hP]
    constructor
    · intro h γ hγ hpos
      by_contra hneg
      push_neg at hneg
      exact h γ ((K2PAux.memNQ q γ).mpr ⟨hpos, hneg⟩) hγ
    · intro h γ hγN hγP
      obtain ⟨hpos, hneg⟩ := (K2PAux.memNQ q γ).mp hγN
      have := h γ hγP hpos
      linarith
  obtain ⟨qA, ⟨h0, hh0, hqA⟩, hqch, huniq⟩ :=
    hC B W M cs X (CoxeterSystem.geometricRepresentation cs g⁻¹ p)
  refine ⟨Set.ext fun v => (hO v).trans (by rw [Set.mem_setOf_eq, hW]), qA, (hO qA).mpr ⟨h0, hh0, hqA⟩,
    (hNiff qA).mpr hqch, ?_, ?_, ?_⟩
  · intro q hq hqN
    obtain ⟨x, hx, rfl⟩ := (hO q).mp hq
    exact huniq x hx ((hNiff _).mp hqN)
  · have key : ∀ n : ℕ, ∀ q ∈ O, (R0.NQ cs q).ncard = n → q ≠ qA → (R0.NQ cs qA).ncard < n := by
      intro n
      refine Nat.strong_induction_on n ?_
      intro n ih q hq hn hne
      by_cases hch : ∀ γ ∈ K2CH.PhiX cs X, γ ∈ positiveRoots cs → 0 ≤ E1.formP M γ q
      · obtain ⟨x, hx, rfl⟩ := (hO q).mp hq
        exact absurd (huniq x hx hch) hne
      · push_neg at hch
        obtain ⟨γ, hγ, hpos, hneg⟩ := hch
        have hγr : γ ∈ roots cs := ((K2CH.mem_PhiX cs X).mp hγ).1
        obtain ⟨t, ht⟩ := K2PAux.exists_refl cs hγr
        have htH : t ∈ K2CH.HX cs X := Subgroup.subset_closure ⟨γ, hγ, ht⟩
        have hq1 : CoxeterSystem.geometricRepresentation cs t q ∈ O := by
          obtain ⟨x, hx, rfl⟩ := (hO q).mp hq
          exact (hO _).mpr ⟨t * x, (K2CH.HX cs X).mul_mem htH hx, K2PAux.mul_apply cs t x _⟩
        have hlt := hD B W M cs γ q t hpos hneg ht
        rw [hn] at hlt
        by_cases he : CoxeterSystem.geometricRepresentation cs t q = qA
        · rw [← he]
          exact hlt
        · exact lt_trans (ih _ hlt (CoxeterSystem.geometricRepresentation cs t q) hq1 rfl he) hlt
    intro q hq hne
    exact key _ q hq rfl hne
  · intro q
    constructor
    · rintro ⟨-, hq, hqN⟩
      obtain ⟨x, hx, rfl⟩ := (hO q).mp hq
      exact huniq x hx ((hNiff _).mp hqN)
    · rintro rfl
      refine ⟨⟨h0 * g⁻¹, ?_⟩, (hO _).mpr ⟨h0, hh0, hqA⟩, (hNiff _).mpr hqch⟩
      rw [K2PAux.mul_apply, hqA]

end K2P

namespace K2CH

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
      rw [K2PAux.fadd, K2PAux.fsmul]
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
  have hRf := K2PAux.roots_finite cs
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
  have hwr := (K2PAux.mem_cc _).mp hw'
  have step : ∀ z : B →₀ ℝ, (∀ γ ∈ PhiX cs X, γ ∈ positiveRoots cs → 0 ≤ E1.formP M γ z) →
      (∀ δ ∈ roots cs, E1.formP M δ μ ≠ 0 → |E1.formP M δ z| + |E1.formP M δ ρ| < c * |E1.formP M δ μ|) →
      CoxeterSystem.geometricRepresentation cs w (c • μ + z) ∈ F8.closedChamber M := by
    intro z hz hcz
    refine (K2PAux.mem_cc _).mpr (fun i => ?_)
    have hr := hwr i
    rw [K2PAux.form_conj] at hr ⊢
    have hδ : CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot i) ∈ roots cs :=
      F26.Glue.apply_simpleRoot_mem_roots cs w⁻¹ i
    generalize CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot i) = δ at hr hδ ⊢
    rw [K2PAux.fexp] at hr ⊢
    by_cases h0 : E1.formP M δ μ = 0
    · rw [h0, mul_zero, zero_add] at hr ⊢
      have hpos : δ ∈ positiveRoots cs := by
        by_contra hn
        have h3 := K2PAux.rho_neg cs hδ hn
        rw [← hρ] at h3
        linarith
      exact hz δ (hμ' δ hδ h0) hpos
    · exact K2PAux.sign_step h0 (hcz δ hδ h0) hr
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
    rw [K2PAux.mul_apply, K2PAux.mul_apply, K2PAux.inv_apply_apply, hha]
  rw [← hconj] at h2
  have key : CoxeterSystem.geometricRepresentation cs (w * h * w⁻¹)
      (CoxeterSystem.geometricRepresentation cs w (c • μ + x)) =
      CoxeterSystem.geometricRepresentation cs w (c • μ + x) :=
    F8.eq_of_mem_closedChamber cs (x := CoxeterSystem.geometricRepresentation cs w (c • μ + x))
      (w := w * h * w⁻¹) h1 h2
  rw [hconj] at key
  have key2 := congrArg (fun v => CoxeterSystem.geometricRepresentation cs w⁻¹ v) key
  simp only [K2PAux.inv_apply_apply] at key2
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
  obtain ⟨t, ht⟩ := K2PAux.exists_refl cs hγr
  have htH : t ∈ HX cs X := Subgroup.subset_closure ⟨γ, hγ, ht⟩
  have h1 : E1.formP M (CoxeterSystem.geometricRepresentation cs (t * h0) v) (∑ k, TWM.fundW M k) ≤
      E1.formP M (CoxeterSystem.geometricRepresentation cs h0 v) (∑ k, TWM.fundW M k) :=
    hmax (t * h0) ((HX cs X).mul_mem htH hh0)
  rw [K2PAux.mul_apply, K2PAux.refl_apply cs hγr ht, K2PAux.fsubl, K2PAux.fsmull] at h1
  have h2 := K2PAux.rho_pos cs hpos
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
    rw [K2PAux.mul_apply, K2PAux.inv_apply_apply]
  rw [e] at hhv ⊢
  exact uniq cs X hk hch hhv

end K2CH

namespace K2P

open F26

theorem pieceDescent_proof : PieceDescent := by
  intro B W _ M _ _ cs γ q t hγ hq ht
  classical
  have hγr : γ ∈ roots cs := ((F26.Glue.mem_positiveRoots_iff cs γ).mp hγ).1
  have hT : ∀ y, CoxeterSystem.geometricRepresentation cs t y = y - E1.formP M γ y • γ :=
    K2PAux.refl_apply cs hγr ht
  have hself := K2PAux.form_self cs hγr
  have hTT := K2PAux.refl_refl cs hγr ht
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (B →₀ ℝ) → (B →₀ ℝ), ∀ β, ψ β =
      if CoxeterSystem.geometricRepresentation cs t β ∈ positiveRoots cs then
        CoxeterSystem.geometricRepresentation cs t β else β := ⟨_, fun _ => rfl⟩
  have hswap : ∀ β, E1.formP M β (CoxeterSystem.geometricRepresentation cs t q) =
      E1.formP M (CoxeterSystem.geometricRepresentation cs t β) q := by
    intro β
    rw [hT q, hT β, K2PAux.fsub, K2PAux.fsmul, K2PAux.fsubl, K2PAux.fsmull, K2PAux.fsymm β γ]
    ring
  have hmaps : ∀ β ∈ R0.NQ cs (CoxeterSystem.geometricRepresentation cs t q), ψ β ∈ R0.NQ cs q := by
    intro β hβ
    obtain ⟨hβp, hβq⟩ := (K2PAux.memNQ _ β).mp hβ
    by_cases hc : CoxeterSystem.geometricRepresentation cs t β ∈ positiveRoots cs
    · rw [hψ, if_pos hc]
      exact (K2PAux.memNQ _ _).mpr ⟨hc, by rw [← hswap]; exact hβq⟩
    · rw [hψ, if_neg hc]
      refine (K2PAux.memNQ _ _).mpr ⟨hβp, ?_⟩
      have hpos : 0 < E1.formP M γ β := by
        by_contra hle
        push_neg at hle
        apply hc
        have hβr := (F26.Glue.mem_positiveRoots_iff cs β).mp hβp
        have hγc := ((F26.Glue.mem_positiveRoots_iff cs γ).mp hγ).2
        refine (F26.Glue.mem_positiveRoots_iff cs _).mpr ⟨K2PAux.mem_roots cs t hβr.1, fun i => ?_⟩
        rw [hT β]
        simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
        nlinarith [hβr.2 i, hγc i]
      have h1 : E1.formP M β (CoxeterSystem.geometricRepresentation cs t q) =
          E1.formP M β q - E1.formP M γ q * E1.formP M β γ := by
        rw [hT q, K2PAux.fsub, K2PAux.fsmul]
      rw [h1, K2PAux.fsymm β γ] at hβq
      have h2 := mul_neg_of_neg_of_pos hq hpos
      linarith
  have hinj : Set.InjOn ψ (R0.NQ cs (CoxeterSystem.geometricRepresentation cs t q)) := by
    intro β1 hβ1 β2 hβ2 he
    rw [hψ, hψ] at he
    by_cases c1 : CoxeterSystem.geometricRepresentation cs t β1 ∈ positiveRoots cs <;>
      by_cases c2 : CoxeterSystem.geometricRepresentation cs t β2 ∈ positiveRoots cs
    · rw [if_pos c1, if_pos c2] at he
      have h3 := congrArg (fun v => CoxeterSystem.geometricRepresentation cs t v) he
      simp only [hTT] at h3
      exact h3
    · rw [if_pos c1, if_neg c2] at he
      exfalso
      apply c2
      rw [← he, hTT]
      exact ((K2PAux.memNQ _ β1).mp hβ1).1
    · rw [if_neg c1, if_pos c2] at he
      exfalso
      apply c1
      rw [he, hTT]
      exact ((K2PAux.memNQ _ β2).mp hβ2).1
    · rw [if_neg c1, if_neg c2] at he
      exact he
  have hγN : γ ∈ R0.NQ cs q := (K2PAux.memNQ _ _).mpr ⟨hγ, hq⟩
  have hγnot : γ ∉ ψ '' R0.NQ cs (CoxeterSystem.geometricRepresentation cs t q) := by
    rintro ⟨β, hβ, he⟩
    obtain ⟨hβp, hβq⟩ := (K2PAux.memNQ _ β).mp hβ
    rw [hψ] at he
    by_cases c : CoxeterSystem.geometricRepresentation cs t β ∈ positiveRoots cs
    · rw [if_pos c] at he
      have h1 : β = CoxeterSystem.geometricRepresentation cs t γ := by rw [← he, hTT]
      have h2 : CoxeterSystem.geometricRepresentation cs t γ = -γ := by
        rw [hT γ, hself]
        ext k
        simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.neg_apply]
        ring
      rw [h1, h2] at hβp
      exact K2PAux.not_pos_neg cs hγ hβp
    · rw [if_neg c] at he
      rw [he] at hβq
      have h1 : E1.formP M γ (CoxeterSystem.geometricRepresentation cs t q) =
          E1.formP M γ q - E1.formP M γ q * E1.formP M γ γ := by
        rw [hT q, K2PAux.fsub, K2PAux.fsmul]
      rw [h1, hself] at hβq
      linarith
  have hfin : (R0.NQ cs q).Finite :=
    (F26.Glue.positiveRoots_finite cs).subset (fun β hβ => ((K2PAux.memNQ _ β).mp hβ).1)
  have hsub : ψ '' R0.NQ cs (CoxeterSystem.geometricRepresentation cs t q) ⊆ R0.NQ cs q := by
    rintro _ ⟨β, hβ, rfl⟩
    exact hmaps β hβ
  have hss : ψ '' R0.NQ cs (CoxeterSystem.geometricRepresentation cs t q) ⊂ R0.NQ cs q :=
    (Set.ssubset_iff_of_subset hsub).mpr ⟨γ, hγN, hγnot⟩
  rw [← hinj.ncard_image]
  exact Set.ncard_lt_ncard hss hfin

end K2P

namespace K2P

open F26

theorem pieceSame_proof : PieceSame := by
  intro B W _ M _ _ cs χ e S g g'
  rw [K2PAux.WPhiS_eq, K2CH.mem_HX_iff]
  unfold K2.SameFace
  constructor
  · intro h x hx
    obtain ⟨b, hb, rfl⟩ := hx
    rw [K2PAux.mul_apply, h b hb, K2PAux.inv_apply_apply]
  · intro h b hb
    have h1 := h _ ⟨b, hb, rfl⟩
    rw [K2PAux.mul_apply] at h1
    have h2 := congrArg (fun v => CoxeterSystem.geometricRepresentation cs g v) h1
    simp only [K2PAux.apply_inv_apply] at h2
    exact h2

end K2P

theorem K2.unitProof_K2 : K2.UNIT_K2 := by
  exact K2P.unit_of_pieces K2P.pieceSame_proof K2CH.unitProof_CH K2P.pieceDescent_proof

theorem K2.IsStable_bridge : @K2.IsStable = @K1.IsStable := rfl
