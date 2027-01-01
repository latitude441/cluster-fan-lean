/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1t32np
public import Library.Steps.P1p36np
public import Library.Steps.P1t23d
public import Library.Steps.P1t23c
public import Library.Steps.P1jb
public import Library.Base062.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P1APPA

open F1 F16 P1OD3

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `λ` on the labels (`m = 1`: the labels are the almost positive roots). -/
noncomputable def lamb {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (B →₀ ℝ) → B →₀ ℝ := TWU.lamV χ

/-- `t_K`: the involution of the labels that fixes `-Π_J` and is `c_K` on the other labels (`J` colour `true`, `K` colour `false`). -/
noncomputable def tK {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (B →₀ ℝ) → B →₀ ℝ := F49.tauC χ false

/-- A cluster: a face of the cluster complex `Δ = gammaC χ` with `n` labels. -/
def IsClu {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop := C ∈ gammaC χ ∧ C.card = Fintype.card B

/-- The wall root `g(C, a)`. -/
noncomputable def g (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : B →₀ ℝ := wallR cs (lamb χ) C a

/-- `e_C(a) ∈ {1, -1}`: the sign of `(g(C, a), λ(a))`. -/
noncomputable def e (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : ℤ := wallSign cs (lamb χ) C a

/-- `C ∖ a = C' ∖ a'`, `e_C(a) = -1` and `e_{C'}(a') = 1`. -/
def Before (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) : Prop :=
  IsClu χ C ∧ IsClu χ C' ∧ C ≠ C' ∧ ∃ a ∈ C, ∃ a' ∈ C', C.erase a = C'.erase a' ∧ e cs χ C a = -1 ∧ e cs χ C' a' = 1

/-- A strict linear order of the clusters that extends "directly before". -/
def IsOrder (cs : CoxeterSystem M W) (χ : Bicolouring cs) (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop) : Prop :=
  ((∀ C, ¬ lt C C) ∧ (∀ C₁ C₂ C₃, lt C₁ C₂ → lt C₂ C₃ → lt C₁ C₃) ∧
    (∀ C ∈ gammaC χ, ∀ C' ∈ gammaC χ, C.card = Fintype.card B → C'.card = Fintype.card B → C ≠ C' → lt C C' ∨ lt C' C)) ∧
  ∀ C C', Before cs χ C C' → lt C C'

/-- The face `[f, z] = {(a, z λ(a)) : a ∈ f}`. -/
noncomputable def fc (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (z : W) : Finset (CPFVtx B) := faceX cs (lamb χ) f z

/-- `CPF`: the faces `[f, z]`, `f ∈ Δ`, `z ∈ W`. -/
noncomputable def CPF (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Finset (Finset (CPFVtx B)) := Xc cs (lamb χ) (gammaC χ)

open Classical in
/-- The faces `f ⊆ Φ⁺` of `Δ`. -/
noncomputable def posF (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Finset (Finset (B →₀ ℝ)) :=
  (gammaC χ).filter fun f => ∀ a ∈ f, a ∈ positiveRoots cs

/-- `CPF⁺`: the faces `[f, z]` with `f ⊆ Φ⁺`. -/
noncomputable def CPFp (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Finset (Finset (CPFVtx B)) := Xc cs (lamb χ) (posF cs χ)

open Classical in
/-- `t(C, z) = {a ∈ C : e_C(a) = 1 or z g(C, a) ∈ -Φ⁺}`. -/
noncomputable def tset (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (z : W) : Finset (B →₀ ℝ) :=
  C.filter fun a => e cs χ C a = 1 ∨ IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z (g cs χ C a))

open Classical in
/-- `t⁺(C, z) = {a ∈ C : e_{t_K C}(t_K a) = -1 or z c_J g(t_K C, t_K a) ∈ -Φ⁺}`. -/
noncomputable def tsetp (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (z : W) : Finset (B →₀ ℝ) :=
  C.filter fun a => e cs χ (C.image (tK χ)) (tK χ a) = -1 ∨
    IsNegRoot cs (CoxeterSystem.geometricRepresentation cs (z * χ.prod true) (g cs χ (C.image (tK χ)) (tK χ a)))

/-- A listing of the facets `[C, z]` of `CPF`, each once: `[C, z]` before `[C', z']` if `ℓ(z) < ℓ(z')`, or if `z = z'` and `C` before `C'`. -/
def IsList (cs : CoxeterSystem M W) (χ : Bicolouring cs) (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop) (N : ℕ)
    (Cs : ℕ → Finset (B →₀ ℝ)) (zs : ℕ → W) : Prop :=
  (∀ i < N, IsClu χ (Cs i)) ∧ (∀ C, IsClu χ C → ∀ z, ∃ i < N, Cs i = C ∧ zs i = z) ∧
  (∀ i < N, ∀ j < N, Cs i = Cs j → zs i = zs j → i = j) ∧
  ∀ i j, i < j → j < N → cs.length (zs i) ≤ cs.length (zs j) ∧ (zs i = zs j → lt (Cs i) (Cs j))

open Classical in
/-- A listing of the facets `[C, z]`, `C ⊆ Φ⁺`, of `CPF⁺`, each once: `[C, z]` before `[C', z']` if `ℓ(z c_J) < ℓ(z' c_J)`, or if `z = z'` and `t_K C'` comes
before `t_K C`. -/
def IsListp (cs : CoxeterSystem M W) (χ : Bicolouring cs) (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop) (N : ℕ)
    (Cs : ℕ → Finset (B →₀ ℝ)) (zs : ℕ → W) : Prop :=
  (∀ i < N, IsClu χ (Cs i) ∧ ∀ a ∈ Cs i, a ∈ positiveRoots cs) ∧
  (∀ C, IsClu χ C → (∀ a ∈ C, a ∈ positiveRoots cs) → ∀ z, ∃ i < N, Cs i = C ∧ zs i = z) ∧
  (∀ i < N, ∀ j < N, Cs i = Cs j → zs i = zs j → i = j) ∧
  ∀ i j, i < j → j < N → cs.length (zs i * χ.prod true) ≤ cs.length (zs j * χ.prod true) ∧
    (zs i = zs j → lt ((Cs j).image (tK χ)) ((Cs i).image (tK χ)))

open Classical in
/-- `D_1(C) = {a ∈ C : e_C(a) = 1}`. -/
noncomputable def D1 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) := C.filter fun a => e cs χ C a = 1

open Classical in
/-- `D_1⁺(C) = {a ∈ C : e_{t_K C}(t_K a) = -1}`. -/
noncomputable def D1p (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  C.filter fun a => e cs χ (C.image (tK χ)) (tK χ a) = -1

/-- **Theorem A.1 (Reading and Speyer), whole, proved**: every face lies in a maximal face, a maximal face has `n` labels, the
vectors of a face are independent, `cone(f) ∩ cone(f') = cone(f ∩ f')`, and the cones cover `V`. -/
def THMA1 : Prop :=
  P1T23S.F1FAN ∧ P1T23D.F2UNION ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)), ¬ Relation.TransGen (Before cs χ) C C

/-- **Theorem A.2, whole**: `CPF` at `m = 1`, every finite `W` and every colouring.  Such orders and listings exist; every listing is a shelling, with facets of
`n` vertices (so `CPF` is pure of dimension `n - 1`), and the faces that `[C, z]` adds are those whose label set contains `t(C, z)`. -/
def THMA2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    (∃ lt, IsOrder cs χ lt) ∧ ∀ lt, IsOrder cs χ lt → (∃ N Cs zs, IsList cs χ lt N Cs zs) ∧
      ∀ N Cs zs, IsList cs χ lt N Cs zs →
        SHL.IsShelling (CPF cs χ) N (fun i => fc cs χ (Cs i) (zs i)) ∧ dim (CPF cs χ) + 1 = (Fintype.card B : ℤ) ∧
        ∀ i < N, ∀ f, f ⊆ Cs i → ((∀ j < i, ¬ fc cs χ f (zs i) ⊆ fc cs χ (Cs j) (zs j)) ↔ tset cs χ (Cs i) (zs i) ⊆ f)

/-- **Theorem A.3, whole**: the same for the positive part `CPF⁺`, with the key `ℓ(z c_J)`, the reversed order on the `t_K C`, and `t⁺(C, z)`. -/
def THMA3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    ∀ lt, IsOrder cs χ lt → (∃ N Cs zs, IsListp cs χ lt N Cs zs) ∧
      ∀ N Cs zs, IsListp cs χ lt N Cs zs →
        SHL.IsShelling (CPFp cs χ) N (fun i => fc cs χ (Cs i) (zs i)) ∧ dim (CPFp cs χ) + 1 = (Fintype.card B : ℤ) ∧
        ∀ i < N, ∀ f, f ⊆ Cs i → ((∀ j < i, ¬ fc cs χ f (zs i) ⊆ fc cs χ (Cs j) (zs j)) ↔ tsetp cs χ (Cs i) (zs i) ⊆ f)

open Classical in
/-- **Corollary A.4, whole.**  `WY cs λ f` is `W_f`, `DesY cs λ f` is `Des(W_f; q)`. -/
def CORA4 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    hX (CPF cs χ) (Fintype.card B) =
      ∑ C ∈ (gammaC χ).filter (fun C => IsClu χ C),
        Polynomial.X ^ (D1 cs χ C).card *
          (((Nat.card W / (WY cs (lamb χ) (D1 cs χ C)).card : ℕ) : Polynomial ℤ) * DesY cs (lamb χ) (D1 cs χ C)) ∧
    hX (CPFp cs χ) (Fintype.card B) =
      ∑ C ∈ (gammaC χ).filter (fun C => IsClu χ C ∧ ∀ a ∈ C, a ∈ positiveRoots cs),
        Polynomial.X ^ (D1p cs χ C).card *
          (((Nat.card W / (WY cs (lamb χ) ((D1p cs χ C).image (tK χ))).card : ℕ) : Polynomial ℤ) *
            DesY cs (lamb χ) ((D1p cs χ C).image (tK χ)))

/-- **Lemma A.5 (two sides), whole**; `PiY cs λ f` is `Π(f)`. -/
def LEMA5 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    ∀ f ∈ gammaC χ, ∀ s : ℤ, (s = 1 ∨ s = -1) →
      (∃! C, IsClu χ C ∧ f ⊆ C ∧ ∀ a ∈ C, a ∉ f → e cs χ C a = s) ∧
      ∀ C, IsClu χ C → f ⊆ C → (∀ a ∈ C, a ∉ f → e cs χ C a = s) →
        (↑((C \ f).image (g cs χ C)) : Set (B →₀ ℝ)) = PiY cs (lamb χ) f

open Classical in
/-- **Lemma A.6, whole.**  `y = λ` or `y = -λ ∘ t_K`; `wallR cs y C a`, `wallSign cs y C a`, `PiY cs y f` are `g_y(C, a)`, `e^y_C(a)`, `Π_y(f)`. e^y_C(a) = 1}`. -/
def LEMA6 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (y : (B →₀ ℝ) → B →₀ ℝ), (y = lamb χ ∨ y = fun a => -lamb χ (tK χ a)) →
    ∀ (Γ : Finset (Finset (B →₀ ℝ))) (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop),
    Γ ⊆ gammaC χ → Γ.Nonempty → (∀ f ∈ Γ, ∀ f', f' ⊆ f → f' ∈ Γ) →
    ((∀ C, ¬ lt C C) ∧ (∀ C₁ C₂ C₃, lt C₁ C₂ → lt C₂ C₃ → lt C₁ C₃) ∧
      (∀ C ∈ Γ, ∀ C' ∈ Γ, C.card = Fintype.card B → C'.card = Fintype.card B → C ≠ C' → lt C C' ∨ lt C' C)) →

    (∀ f ∈ Γ, (∃! C, (C ∈ Γ ∧ C.card = Fintype.card B) ∧ f ⊆ C ∧ ∀ a ∈ C, a ∉ f → wallSign cs y C a = -1) ∧
      ∀ C ∈ Γ, C.card = Fintype.card B → f ⊆ C → (∀ a ∈ C, a ∉ f → wallSign cs y C a = -1) →
        (↑((C \ f).image (wallR cs y C)) : Set (B →₀ ℝ)) = PiY cs y f) →

    (∀ C ∈ Γ, C.card = Fintype.card B → ∀ a ∈ C, wallSign cs y C a = 1 →
      ∃ C' ∈ Γ, C'.card = Fintype.card B ∧ lt C' C ∧ C.erase a ⊂ C') →
    -- `Γ` is pure, with the clusters as facets
    (∀ f ∈ Γ, (∀ f' ∈ Γ, f ⊆ f' → f' = f) ↔ f.card = Fintype.card B) ∧ (∀ f ∈ Γ, ∃ C ∈ Γ, C.card = Fintype.card B ∧ f ⊆ C) ∧
    ∀ C ∈ Γ, C.card = Fintype.card B →

      (∀ f, f ⊆ C → ((∀ C' ∈ Γ, C'.card = Fintype.card B → f ⊆ C' → C' ≠ C → lt C C') ↔ C.filter (fun a => wallSign cs y C a = 1) ⊆ f)) ∧

      (∀ k ∈ C, wallR cs y C k ∈ positiveRoots cs ∧
        ∀ b ∈ C, b ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs y C k) (y b) = 0) ∧
      (↑((C \ C.filter (fun a => wallSign cs y C a = 1)).image (wallR cs y C)) : Set (B →₀ ℝ)) =
        PiY cs y (C.filter fun a => wallSign cs y C a = 1)

/-- Theorems A.1, A.2, A.3, Corollary A.4 and Lemmas A.5, A.6 of the earlier paper on shellings. -/
def UNIT_P1APPA : Prop := THMA1 ∧ THMA2 ∧ THMA3 ∧ CORA4 ∧ LEMA5 ∧ LEMA6

end P1APPA

namespace HXP1APPAAux

open F1 F16 P1OD3 P1APPA

attribute [local instance] F16.CPFVtx.linearOrder

open private rotatedFace rotatedWall rotatedPi wallPair_ne rotatedSign positiveSheetFace positiveCompletion completionWalls
  precedingCluster from Library.Steps.P1t32o

theorem hw : P1O2A.WALLY := P1WALLY.unitProof_P1WALLY
theorem h34 : P1T3S.L34 := P1L34.unitProof_P1L34
theorem hF : P1T3S.F1FAN := P1T23F1.unitProof_P1T23F1

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem memf {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

theorem memi {α β : Type*} {inst : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β inst f s ↔ ∃ a ∈ s, f a = b := @Finset.mem_image α β inst f s b

local notation "Gf" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => CoxeterSystem.geometricRepresentation cs

/-! ### The exchanged colouring -/

theorem lam_ex (χ : Bicolouring cs) (v : B →₀ ℝ) : yM (F62.swapChi χ) false v = -lamb χ v := HXP1JBAux.lam_swap χ v

theorem tau_ex (χ : Bicolouring cs) : F49.tauC (F62.swapChi χ) true = tK χ := funext fun a => HXP1JBAux.tau_swap χ true a

theorem gam_ex (χ : Bicolouring cs) : gammaC (F62.swapChi χ) = gammaC χ := F62.Shared.gammaC_swapChi cs χ

theorem ex_ex (χ : Bicolouring cs) : F62.swapChi (F62.swapChi χ) = χ := F62.Shared.swapChi_swapChi χ

theorem wall_neg (y : (B →₀ ℝ) → B →₀ ℝ) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : wallR cs (fun v => -y v) C a = wallR cs y C a := by
  unfold wallR
  congr 1
  funext r
  apply propext
  refine and_congr_right fun _ => forall_congr' fun b => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [map_neg, neg_eq_zero]

theorem PiY_neg (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) : PiY cs (fun v => -y v) f = PiY cs y f := by
  have h : PhiY cs (fun v => -y v) f = PhiY cs y f := by
    ext r
    simp [PhiY]
  simp only [PiY, h]

theorem WY_neg (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) : WY cs (fun v => -y v) f = WY cs y f := by
  unfold WY
  ext w
  rw [memf, memf]
  simp only [map_neg, neg_inj]

theorem DesY_neg (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) : DesY cs (fun v => -y v) f = DesY cs y f := by
  unfold DesY
  rw [WY_neg, PiY_neg]

theorem y_ex (χ : Bicolouring cs) : yM (F62.swapChi χ) false = fun v => -lamb χ v := funext fun v => lam_ex χ v

theorem y_ex_true (χ : Bicolouring cs) : yM (F62.swapChi χ) true = fun v => lamb χ (tK χ v) := by
  funext v
  change -TWU.lamV (F62.swapChi χ) (F49.tauC (F62.swapChi χ) true v) = _
  rw [tau_ex]
  have h := lam_ex χ (tK χ v)
  change TWU.lamV (F62.swapChi χ) (tK χ v) = _ at h
  rw [h, neg_neg]

theorem g_ex (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : wallR cs (yM (F62.swapChi χ) false) C a = g cs χ C a := by
  rw [y_ex, wall_neg]
  rfl

theorem pair_ne (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) {a : B →₀ ℝ} (ha : a ∈ C) : Gf (g cs χ C a) (lamb χ a) ≠ 0 :=
  wallPair_ne χ hw hF (E := C) hC ha

theorem sign_flip {y : (B →₀ ℝ) → B →₀ ℝ} {C : Finset (B →₀ ℝ)} {a : B →₀ ℝ} (h : Gf (wallR cs y C a) (y a) ≠ 0) :
    wallSign cs (fun v => -y v) C a = -wallSign cs y C a := by
  unfold wallSign
  rw [wall_neg, map_neg]
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_left (by linarith), ite_eq_right (not_lt.mpr h.le), neg_neg]
  · rw [ite_eq_right (by linarith), ite_eq_left h]

theorem e_ex (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) {a : B →₀ ℝ} (ha : a ∈ C) :
    wallSign cs (yM (F62.swapChi χ) false) C a = -e cs χ C a := by
  rw [y_ex]
  exact sign_flip (pair_ne χ hC ha)

theorem e_cases (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : e cs χ C a = 1 ∨ e cs χ C a = -1 := by
  unfold e wallSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem clu_ex (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} : P1T3S.IsClu (F62.swapChi χ) C ↔ IsClu χ C := by
  unfold P1T3S.IsClu IsClu
  rw [gam_ex]

theorem before_ex (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) : P1T3S.DB cs (F62.swapChi χ) C C' ↔ Before cs χ C C' := by
  unfold P1T3S.DB Before
  rw [clu_ex, clu_ex]
  refine and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun _ => ?_
  refine exists_congr fun a => and_congr_right fun ha => exists_congr fun a' => and_congr_right fun ha' => and_congr_right fun _ => ?_
  rw [e_ex χ h1 ha, e_ex χ h2 ha']
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> omega

/-! ### Faces and points -/

theorem mem_face (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) (z : W) (v : CPFVtx B) :
    v ∈ faceX cs y f z ↔ ∃ a ∈ f, (⟨a, σ z (y a)⟩ : CPFVtx B) = v := by
  unfold faceX
  rw [memi]

theorem face_sub_iff (y : (B →₀ ℝ) → B →₀ ℝ) (f C : Finset (B →₀ ℝ)) (z z' : W) :
    faceX cs y f z ⊆ faceX cs y C z' ↔ ∀ a ∈ f, a ∈ C ∧ σ z (y a) = σ z' (y a) := by
  constructor
  · intro h a ha
    obtain ⟨b, hb, he⟩ := (mem_face y C z' _).mp (h ((mem_face y f z _).mpr ⟨a, ha, rfl⟩))
    obtain ⟨h1, h2⟩ := CPFVtx.mk.inj he
    subst h1
    exact ⟨hb, h2.symm⟩
  · intro h v hv
    obtain ⟨a, ha, rfl⟩ := (mem_face y f z v).mp hv
    obtain ⟨h1, h2⟩ := h a ha
    exact (mem_face y C z' _).mpr ⟨a, h1, by rw [h2]⟩

theorem face_sub_neg (y : (B →₀ ℝ) → B →₀ ℝ) (f C : Finset (B →₀ ℝ)) (z z' : W) :
    faceX cs (fun v => -y v) f z ⊆ faceX cs (fun v => -y v) C z' ↔ faceX cs y f z ⊆ faceX cs y C z' := by
  rw [face_sub_iff, face_sub_iff]
  simp only [map_neg, neg_inj]

theorem face_card (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) (z : W) : (faceX cs y f z).card = f.card := by
  unfold faceX
  refine Finset.card_image_of_injective _ fun a b h => (CPFVtx.mk.inj h).1

theorem mem_Xc (y : (B →₀ ℝ) → B →₀ ℝ) (Γ : Finset (Finset (B →₀ ℝ))) (S : Finset (CPFVtx B)) :
    S ∈ Xc cs y Γ ↔ ∃ f ∈ Γ, ∃ z : W, S = faceX cs y f z := by
  let _ : Fintype W := Fintype.ofFinite W
  unfold Xc
  rw [memi]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2, rfl⟩
  · rintro ⟨f, hf, z, rfl⟩
    exact ⟨(f, z), Finset.mem_product.mpr ⟨hf, Finset.mem_univ _⟩, rfl⟩

theorem sub_face {y : (B →₀ ℝ) → B →₀ ℝ} {C : Finset (B →₀ ℝ)} {z : W} {S : Finset (CPFVtx B)} (h : S ⊆ faceX cs y C z) :
    ∃ f ⊆ C, S = faceX cs y f z := by
  classical
  refine ⟨C.filter fun a => (⟨a, σ z (y a)⟩ : CPFVtx B) ∈ S, Finset.filter_subset _ _, ?_⟩
  ext v
  rw [mem_face]
  constructor
  · intro hv
    obtain ⟨a, ha, rfl⟩ := (mem_face y C z v).mp (h hv)
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hv⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2

theorem Xc_complex (y : (B →₀ ℝ) → B →₀ ℝ) {Γ : Finset (Finset (B →₀ ℝ))} (hne : ∅ ∈ Γ) (hcl : ∀ f ∈ Γ, ∀ f', f' ⊆ f → f' ∈ Γ) :
    IsComplex (Xc cs y Γ) := by
  constructor
  · refine (mem_Xc y Γ _).mpr ⟨∅, hne, 1, ?_⟩
    symm
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨a, ha, _⟩ := (mem_face y ∅ 1 v).mp hv
    exact Finset.notMem_empty a ha
  · intro S hS T hT
    obtain ⟨f, hf, z, rfl⟩ := (mem_Xc y Γ S).mp hS
    obtain ⟨f', hf', rfl⟩ := sub_face hT
    exact (mem_Xc y Γ _).mpr ⟨f', hcl f hf f' hf', z, rfl⟩

/-- From the restriction faces of a listing of the facets to the shelling of the complex. -/
theorem shelling_of (y : (B →₀ ℝ) → B →₀ ℝ) {Γ : Finset (Finset (B →₀ ℝ))} (hne : ∅ ∈ Γ) (hcl : ∀ f ∈ Γ, ∀ f', f' ⊆ f → f' ∈ Γ)
    (hcov : ∀ f ∈ Γ, ∃ C ∈ Γ, C.card = Fintype.card B ∧ f ⊆ C) {N : ℕ} {Cs : ℕ → Finset (B →₀ ℝ)} {zs : ℕ → W}
    (h1 : ∀ i < N, Cs i ∈ Γ ∧ (Cs i).card = Fintype.card B) (h2 : ∀ C ∈ Γ, C.card = Fintype.card B → ∀ z, ∃ i < N, Cs i = C ∧ zs i = z)
    {T : ℕ → Finset (B →₀ ℝ)} (hT : ∀ i < N, T i ⊆ Cs i)
    (hr : ∀ i < N, ∀ f, f ⊆ Cs i → ((∀ j < i, ¬ faceX cs y f (zs i) ⊆ faceX cs y (Cs j) (zs j)) ↔ T i ⊆ f)) :
    SHL.IsShelling (Xc cs y Γ) N (fun i => faceX cs y (Cs i) (zs i)) ∧ dim (Xc cs y Γ) + 1 = (Fintype.card B : ℤ) := by
  have hK := Xc_complex (cs := cs) y hne hcl
  have hsub : ∀ (f f' : Finset (B →₀ ℝ)) (z : W), faceX cs y f z ⊆ faceX cs y f' z ↔ f ⊆ f' := fun f f' z => by
    rw [face_sub_iff]
    exact ⟨fun h a ha => (h a ha).1, fun h a ha => ⟨h ha, rfl⟩⟩
  have hA : ∀ i < N, ∀ S, S ⊆ faceX cs y (Cs i) (zs i) →
      ((S ∈ Xc cs y Γ ∧ ∀ j < i, ¬ S ⊆ faceX cs y (Cs j) (zs j)) ↔ faceX cs y (T i) (zs i) ⊆ S) := by
    intro i hi S hS
    obtain ⟨f, hf, rfl⟩ := sub_face hS
    rw [hsub, ← hr i hi f hf]
    exact ⟨fun h => h.2, fun h => ⟨(mem_Xc y Γ _).mpr ⟨f, hcl _ (h1 i hi).1 f hf, zs i, rfl⟩, h⟩⟩
  have hB : ∀ S ∈ Xc cs y Γ, ∃ i < N, S ⊆ faceX cs y (Cs i) (zs i) := by
    intro S hS
    obtain ⟨f, hf, z, rfl⟩ := (mem_Xc y Γ S).mp hS
    obtain ⟨C, hC, hCn, hfC⟩ := hcov f hf
    obtain ⟨i, hi, e1, e2⟩ := h2 C hC hCn z
    refine ⟨i, hi, ?_⟩
    rw [e1, e2, hsub]
    exact hfC
  have h := HXP1SEC34Aux.listing (n := Fintype.card B) (F := fun i => faceX cs y (Cs i) (zs i))
    (R := fun i => faceX cs y (T i) (zs i)) hK (fun i hi => by rw [face_card, (h1 i hi).2]) (fun i hi => (hsub _ _ _).mpr (hT i hi)) hA hB
  exact ⟨h.1, h.2.1⟩

/-- Orders and listings exist. -/
theorem list_exists {P : Finset (B →₀ ℝ) → Prop} {Γ : Finset (Finset (B →₀ ℝ))} (hP : ∀ C, P C ↔ C ∈ Γ)
    {lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop} (hirr : ∀ C, ¬ lt C C) (htr : ∀ C₁ C₂ C₃, lt C₁ C₂ → lt C₂ C₃ → lt C₁ C₃)
    (htot : ∀ C ∈ Γ, ∀ C' ∈ Γ, C ≠ C' → lt C C' ∨ lt C' C) (len : W → ℕ) :
    ∃ (N : ℕ) (Cs : ℕ → Finset (B →₀ ℝ)) (zs : ℕ → W), (∀ i < N, P (Cs i)) ∧ (∀ C, P C → ∀ z, ∃ i < N, Cs i = C ∧ zs i = z) ∧
      (∀ i < N, ∀ j < N, Cs i = Cs j → zs i = zs j → i = j) ∧
      ∀ i j, i < j → j < N → len (zs i) ≤ len (zs j) ∧ (zs i = zs j → lt (Cs i) (Cs j)) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let rk : Finset (B →₀ ℝ) → ℕ := fun C => (Γ.filter fun D => lt D C).card
  have hrk : ∀ C ∈ Γ, ∀ C' ∈ Γ, rk C < rk C' → lt C C' := by
    intro C hC C' hC' h
    by_contra hn
    have hne : C ≠ C' := fun e => (e ▸ h).false
    have h' := (htot C hC C' hC' hne).resolve_left hn
    have : rk C' ≤ rk C := Finset.card_le_card fun D hD => by
      obtain ⟨d1, d2⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨d1, htr _ _ _ d2 h'⟩
    omega
  have hrk' : ∀ C ∈ Γ, ∀ C' ∈ Γ, lt C C' → rk C < rk C' := by
    intro C hC C' hC' h
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun D hD => ?_) |>.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, h⟩, fun h' =>
      hirr C (Finset.mem_filter.mp h').2⟩)
    obtain ⟨d1, d2⟩ := Finset.mem_filter.mp hD
    exact Finset.mem_filter.mpr ⟨d1, htr _ _ _ d2 h⟩
  let num : W → ℕ := fun z => (Fintype.equivFin W z).val
  let key : Finset (B →₀ ℝ) × W → ℕ ×ₗ ℕ ×ₗ ℕ := fun p => toLex (len p.2, toLex (num p.2, rk p.1))
  have hkey : ∀ p q, key p = key q → num p.2 = num q.2 ∧ rk p.1 = rk q.1 := by
    intro p q h
    have h1 := congrArg (fun x : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex (ofLex x).2)) h
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hnum : ∀ z z' : W, num z = num z' → z = z' := fun z z' h => (Fintype.equivFin W).injective (Fin.ext h)
  obtain ⟨N, p, hmem, hcov, huniq, hord⟩ := HXP1LISTXAux.enumerateByKey (Γ ×ˢ (Finset.univ : Finset W)) (∅, 1) key (by
    intro p hp q hq h
    obtain ⟨h1, h2⟩ := hkey p q h
    have hp' := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1
    have hq' := (Finset.mem_product.mp (Finset.mem_coe.mp hq)).1
    refine Prod.ext ?_ (hnum _ _ h1)
    by_contra hne
    rcases htot _ hp' _ hq' hne with h | h
    · exact (hrk' _ hp' _ hq' h).ne h2
    · exact (hrk' _ hq' _ hp' h).ne h2.symm)
  refine ⟨N, fun i => (p i).1, fun i => (p i).2, fun i hi => (hP _).mpr (Finset.mem_product.mp (hmem i hi)).1, fun C hC z => ?_,
    fun i hi j hj h1 h2 => huniq i hi j hj (Prod.ext h1 h2), fun i j hij hj => ?_⟩
  · obtain ⟨i, hi, he⟩ := hcov (C, z) (Finset.mem_product.mpr ⟨(hP C).mp hC, Finset.mem_univ _⟩)
    exact ⟨i, hi, congrArg Prod.fst he, congrArg Prod.snd he⟩
  · have h := hord i j hij hj
    have h' := (Prod.Lex.toLex_lt_toLex).mp h
    constructor
    · rcases h' with h1 | ⟨h1, -⟩
      · exact h1.le
      · exact h1.le
    · intro hz
      have hz' : (p i).2 = (p j).2 := hz
      rcases h' with h1 | ⟨-, h1⟩
      · simp only [hz'] at h1
        exact (lt_irrefl _ h1).elim
      · rcases (Prod.Lex.toLex_lt_toLex).mp h1 with h2 | ⟨-, h2⟩
        · simp only [hz'] at h2
          exact (lt_irrefl _ h2).elim
        · exact hrk _ (Finset.mem_product.mp (hmem i (hij.trans hj))).1 _ (Finset.mem_product.mp (hmem j hj)).1 h2

/-! ### The cluster complex -/

theorem gam_empty (χ : Bicolouring cs) : ∅ ∈ gammaC χ := (CpfApi.gammaC_isComplex cs χ).1

theorem gam_sub (χ : Bicolouring cs) : ∀ f ∈ gammaC χ, ∀ f', f' ⊆ f → f' ∈ gammaC χ := fun f hf f' h => (CpfApi.gammaC_isComplex cs χ).2 f hf f' h

theorem gam_cov (χ : Bicolouring cs) : ∀ f ∈ gammaC χ, ∃ C ∈ gammaC χ, C.card = Fintype.card B ∧ f ⊆ C := by
  intro f hf
  obtain ⟨h1, h2, -⟩ := hF B W M cs χ
  obtain ⟨C, hC, hfC, hmax⟩ := h1 f hf
  exact ⟨C, hC, h2 C hC hmax, hfC⟩

theorem mem_posF (χ : Bicolouring cs) {f : Finset (B →₀ ℝ)} : f ∈ posF cs χ ↔ f ∈ gammaC χ ∧ ∀ a ∈ f, a ∈ positiveRoots cs := by
  unfold posF
  rw [memf]

theorem h1_full (χ : Bicolouring cs) : ∀ f ∈ gammaC (F62.swapChi χ), ∃! C, (C ∈ gammaC (F62.swapChi χ) ∧ C.card = Fintype.card B) ∧ f ⊆ C ∧
    ∀ a ∈ C, a ∉ f → wallSign cs (yM (F62.swapChi χ) false) C a = 1 := fun f hf => (h34 B W M cs (F62.swapChi χ) f hf 1 (Or.inl rfl)).1

theorem h1_full' (χ : Bicolouring cs) : ∀ f ∈ gammaC (F62.swapChi χ), ∀ C ∈ gammaC (F62.swapChi χ), C.card = Fintype.card B → f ⊆ C →
    (∀ a ∈ C, a ∉ f → wallSign cs (yM (F62.swapChi χ) false) C a = 1) →
      (↑((C \ f).image (wallR cs (yM (F62.swapChi χ) false) C)) : Set (B →₀ ℝ)) = PiY cs (yM (F62.swapChi χ) false) f :=
  fun f hf C hC hn hfC hs => (h34 B W M cs (F62.swapChi χ) f hf 1 (Or.inl rfl)).2 C ⟨hC, hn⟩ hfC hs

theorem h2_full (χ : Bicolouring cs) {lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop} (hdb : ∀ C C', P1T3S.DB cs χ C C' → lt C C') :
    ∀ C ∈ gammaC χ, C.card = Fintype.card B → ∀ a ∈ C, wallSign cs (yM χ false) C a = -1 →
      ∃ C' ∈ gammaC χ, C'.card = Fintype.card B ∧ lt C' C ∧ C.erase a ⊂ C' := by
  intro C hC hn a ha hs
  have hr := gam_sub χ C hC (C.erase a) (Finset.erase_subset _ _)
  obtain ⟨D, ⟨⟨hD, hDn⟩, hsub, hsign⟩, -⟩ := (h34 B W M cs χ (C.erase a) hr 1 (Or.inl rfl)).1
  have hcard : (C.erase a).card + 1 = Fintype.card B := (Finset.card_erase_add_one ha).trans hn
  have hstrict : C.erase a ⊂ D := ⟨hsub, fun h => by have := Finset.card_le_card h; omega⟩
  obtain ⟨d, hdD, hdg⟩ := Finset.exists_of_ssubset hstrict
  have hne : D ≠ C := by
    rintro rfl
    have := hsign a ha (Finset.notMem_erase a D)
    omega
  have her : D.erase d = C.erase a := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact fun x hx => Finset.mem_erase.mpr ⟨fun h => hdg (h ▸ hx), hsub hx⟩
    · have := Finset.card_erase_add_one hdD
      omega
  exact ⟨D, hD, hDn, hdb _ _ ⟨⟨hD, hDn⟩, ⟨hC, hn⟩, hne, d, hdD, a, ha, her, hsign d hdD hdg, hs⟩, hstrict⟩

theorem order_ex (χ : Bicolouring cs) {lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop} (h : IsOrder cs χ lt) :
    ((∀ C, ¬ lt C C) ∧ (∀ C₁ C₂ C₃, lt C₁ C₂ → lt C₂ C₃ → lt C₁ C₃) ∧
      (∀ C ∈ gammaC (F62.swapChi χ), ∀ C' ∈ gammaC (F62.swapChi χ), C.card = Fintype.card B → C'.card = Fintype.card B → C ≠ C' →
        lt C C' ∨ lt C' C)) ∧ ∀ C C', P1T3S.DB cs (F62.swapChi χ) C C' → lt C C' := by
  rw [gam_ex]
  exact ⟨h.1, fun C C' h' => h.2 C C' ((before_ex χ C C').mp h')⟩

theorem acyclic (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : ¬ Relation.TransGen (Before cs χ) C C := by
  intro h
  refine P1T23C.unitProof_P1T23C B W M cs (F62.swapChi χ) C ?_
  have hg : ∀ {D}, Relation.TransGen (Before cs χ) C D → Relation.TransGen (P1T23C.DB cs (F62.swapChi χ)) C D := by
    intro D hD
    induction hD with
    | single h => exact .single ((before_ex χ _ _).mpr h)
    | tail _ h ih => exact .tail ih ((before_ex χ _ _).mpr h)
  exact hg h

theorem order_exists (χ : Bicolouring cs) : ∃ lt, IsOrder cs χ lt := by
  let r : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop := Relation.ReflTransGen (Before cs χ)
  have hpo : IsPartialOrder (Finset (B →₀ ℝ)) r :=
    { refl := fun _ => Relation.ReflTransGen.refl
      trans := fun _ _ _ => Relation.ReflTransGen.trans
      antisymm := by
        intro a b hab hba
        by_contra hne
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with h | h
        · exact hne h.symm
        · exact acyclic χ a (h.trans_left hba) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  refine ⟨fun a b => s a b ∧ a ≠ b, ⟨fun C h => h.2 rfl, fun a b c h1 h2 => ⟨hs.trans _ _ _ h1.1 h2.1, ?_⟩, fun C _ C' _ _ _ hne => ?_⟩, fun C C' h => ?_⟩
  · rintro rfl
    exact h1.2 (hs.antisymm _ _ h1.1 h2.1)
  · rcases hs.total C C' with h | h
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, hne.symm⟩
  · exact ⟨hrs _ _ (Relation.ReflTransGen.single h), h.2.2.1⟩

theorem listing_ex (χ : Bicolouring cs) {lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop} {N : ℕ} {Cs : ℕ → Finset (B →₀ ℝ)} {zs : ℕ → W}
    (hL : IsList cs χ lt N Cs zs) : IsSheetList cs (gammaC (F62.swapChi χ)) lt N Cs zs := by
  rw [gam_ex]
  exact ⟨hL.1, fun C hC hn z => hL.2.1 C ⟨hC, hn⟩ z, hL.2.2.1, hL.2.2.2⟩

theorem tset_ex (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) (z : W) :
    tY cs (yM (F62.swapChi χ) false) z C = tset cs χ C z := by
  ext a
  unfold tset
  rw [P1O2A.mem_tY, memf]
  refine and_congr_right fun ha => ?_
  rw [e_ex χ hC ha, g_ex]
  refine or_congr ?_ Iff.rfl
  constructor <;> intro h <;> omega

theorem restr_full (χ : Bicolouring cs) {lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop} (hlt : IsOrder cs χ lt) {N : ℕ}
    {Cs : ℕ → Finset (B →₀ ℝ)} {zs : ℕ → W} (hL : IsList cs χ lt N Cs zs) : ∀ i < N, ∀ f, f ⊆ Cs i →
      ((∀ j < i, ¬ fc cs χ f (zs i) ⊆ fc cs χ (Cs j) (zs j)) ↔ tset cs χ (Cs i) (zs i) ⊆ f) := by
  intro i hi f hf
  obtain ⟨h1, h2⟩ := order_ex χ hlt
  have h := P1P36NP.unitProof_A B W M cs (F62.swapChi χ) false (gammaC (F62.swapChi χ)) lt Finset.Subset.rfl ⟨∅, gam_empty _⟩ (gam_sub _) h1
    (h1_full χ) (h1_full' χ) (h2_full (F62.swapChi χ) h2) N Cs zs (listing_ex χ hL) i hi f hf
  rw [tset_ex χ (hL.1 i hi)] at h
  rw [← h]
  refine forall_congr' fun j => forall_congr' fun _ => not_congr ?_
  rw [y_ex, face_sub_neg]
  rfl

theorem thmA2 : THMA2 := by
  intro B W _ _ M _ _ cs χ
  refine ⟨order_exists χ, fun lt hlt => ⟨?_, fun N Cs zs hL => ?_⟩⟩
  · classical
    exact list_exists (P := IsClu χ) (Γ := (gammaC χ).filter fun C => C.card = Fintype.card B) (fun C => by rw [Finset.mem_filter]; rfl)
      hlt.1.1 hlt.1.2.1 (fun C hC C' hC' hne =>
        hlt.1.2.2 C (Finset.mem_filter.mp hC).1 C' (Finset.mem_filter.mp hC').1 (Finset.mem_filter.mp hC).2 (Finset.mem_filter.mp hC').2 hne) cs.length
  · have hr := restr_full χ hlt hL
    have hT : ∀ i < N, tset cs χ (Cs i) (zs i) ⊆ Cs i := fun i _ a ha => by
      unfold tset at ha
      exact (memf.mp ha).1
    obtain ⟨a, b⟩ := shelling_of (cs := cs) (lamb χ) (gam_empty χ) (gam_sub χ) (gam_cov χ) hL.1 (fun C hC hn z => hL.2.1 C ⟨hC, hn⟩ z) hT hr
    exact ⟨a, b, hr⟩

/-! ### The positive part -/

theorem image_ex (χ : Bicolouring cs) (d : DecidableEq (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) :
    @Finset.image _ _ d (F49.tauC (F62.swapChi χ) true) C = C.image (tK χ) := by
  ext v
  rw [memi, memi, tau_ex]

theorem listp_ex (χ : Bicolouring cs) {lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop} {N : ℕ} {Cs : ℕ → Finset (B →₀ ℝ)} {zs : ℕ → W}
    (hL : IsListp cs χ lt N Cs zs) : P1T32O.LIST32 cs (F62.swapChi χ) lt N Cs zs := by
  have hc : (F62.swapChi χ).prod false = χ.prod true := F62.Shared.swapChi_prod χ false
  obtain ⟨h1, h2, h3, h4⟩ := hL
  refine ⟨fun i hi => ⟨by rw [gam_ex]; exact (h1 i hi).1.1, (h1 i hi).2, (h1 i hi).1.2⟩, fun C hC hp hn z => ?_, h3, fun i j hij hj => ?_⟩
  · rw [gam_ex] at hC
    exact h2 C ⟨hC, hn⟩ hp z
  · rw [hc]
    refine ⟨(h4 i j hij hj).1, fun h => ?_⟩
    have h' := (h4 i j hij hj).2 h
    rw [image_ex, image_ex]
    convert h'

theorem tK_clu (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) : IsClu χ (C.image (tK χ)) := by
  have h := rotatedFace (F62.swapChi χ) (C := C) (by rw [gam_ex]; exact hC.1)
  rw [image_ex, gam_ex] at h
  exact ⟨h.1, h.2.1.trans hC.2⟩

theorem tsetp_ex (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) (z : W) :
    P1T32O.tplus cs (F62.swapChi χ) z C = tsetp cs χ C z := by
  have hc : (F62.swapChi χ).prod false = χ.prod true := F62.Shared.swapChi_prod χ false
  have him : ∀ d : DecidableEq (B →₀ ℝ), @Finset.image _ _ d (tK χ) C = C.image (tK χ) := fun d => by
    ext v
    exact memi.trans memi.symm
  ext a
  unfold P1T32O.tplus tsetp
  rw [memf, memf]
  refine and_congr_right fun ha => ?_
  have ha' : tK χ a ∈ C.image (tK χ) := Finset.mem_image_of_mem _ ha
  rw [image_ex, tau_ex, e_ex χ (tK_clu χ hC) ha', g_ex, hc, him]
  refine or_congr ?_ Iff.rfl
  constructor <;> intro h <;> omega

theorem restr_pos (χ : Bicolouring cs) {lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop} (hlt : IsOrder cs χ lt) {N : ℕ}
    {Cs : ℕ → Finset (B →₀ ℝ)} {zs : ℕ → W} (hL : IsListp cs χ lt N Cs zs) : ∀ i < N, ∀ f, f ⊆ Cs i →
      ((∀ j < i, ¬ fc cs χ f (zs i) ⊆ fc cs χ (Cs j) (zs j)) ↔ tsetp cs χ (Cs i) (zs i) ⊆ f) := by
  intro i hi f hf
  obtain ⟨h1, h2⟩ := order_ex χ hlt
  have h := P1T32NP.unitProof_P1T32NP B W M cs (F62.swapChi χ) lt h1 h2 N Cs zs (listp_ex χ hL) i hi f hf
  rw [tsetp_ex χ (hL.1 i hi).1] at h
  rw [← h]
  refine forall_congr' fun j => forall_congr' fun _ => not_congr ?_
  rw [y_ex, face_sub_neg]
  rfl

theorem posF_ex (χ : Bicolouring cs) (d : DecidablePred fun C : Finset (B →₀ ℝ) => ∀ a ∈ C, a ∈ positiveRoots cs) :
    @Finset.filter _ (fun C : Finset (B →₀ ℝ) => ∀ a ∈ C, a ∈ positiveRoots cs) d (gammaC (F62.swapChi χ)) = posF cs χ := by
  ext f
  rw [memf, mem_posF, gam_ex]

theorem pos_sub (χ : Bicolouring cs) : ∀ f ∈ posF cs χ, ∀ f', f' ⊆ f → f' ∈ posF cs χ := fun f hf f' h => by
  obtain ⟨h1, h2⟩ := (mem_posF χ).mp hf
  exact (mem_posF χ).mpr ⟨gam_sub χ f h1 f' h, fun a ha => h2 a (h ha)⟩

theorem pos_empty (χ : Bicolouring cs) : ∅ ∈ posF cs χ := (mem_posF χ).mpr ⟨gam_empty χ, fun a ha => absurd ha (Finset.notMem_empty a)⟩

theorem h1_pos (χ : Bicolouring cs) : ∀ f ∈ posF cs χ, ∃! C, (C ∈ posF cs χ ∧ C.card = Fintype.card B) ∧ f ⊆ C ∧
    ∀ a ∈ C, a ∉ f → wallSign cs (yM (F62.swapChi χ) true) C a = 1 := by
  classical
  intro f hf
  have h := positiveCompletion (F62.swapChi χ) hw h34 hF f (by
    rw [Finset.mem_filter, gam_ex]
    exact (mem_posF χ).mp hf)
  have e1 : ∀ C, C ∈ (gammaC (F62.swapChi χ)).filter (fun C => ∀ a ∈ C, a ∈ positiveRoots cs) ↔ C ∈ posF cs χ := fun C => by
    rw [Finset.mem_filter, gam_ex, mem_posF]
  obtain ⟨C, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  refine ⟨C, ⟨⟨(e1 C).mp h1, h2⟩, h3, h4⟩, fun D hD => h5 D ⟨⟨(e1 D).mpr hD.1.1, hD.1.2⟩, hD.2.1, hD.2.2⟩⟩

theorem pos_cov (χ : Bicolouring cs) : ∀ f ∈ posF cs χ, ∃ C ∈ posF cs χ, C.card = Fintype.card B ∧ f ⊆ C := fun f hf => by
  obtain ⟨C, ⟨⟨h1, h2⟩, h3, -⟩, -⟩ := h1_pos χ f hf
  exact ⟨C, h1, h2, h3⟩

theorem thmA3 : THMA3 := by
  intro B W _ _ M _ _ cs χ lt hlt
  refine ⟨?_, fun N Cs zs hL => ?_⟩
  · classical
    have hinj : ∀ C, IsClu χ C → (C.image (tK χ)).image (tK χ) = C := fun C hC => by
      have h := rotatedFace (F62.swapChi χ) (C := C) (by rw [gam_ex]; exact hC.1)
      rw [image_ex, image_ex] at h
      exact h.2.2
    obtain ⟨N, Cs, zs, h1, h2, h3, h4⟩ := list_exists (W := W) (P := fun C => IsClu χ C ∧ ∀ a ∈ C, a ∈ positiveRoots cs)
      (Γ := (gammaC χ).filter fun C => C.card = Fintype.card B ∧ ∀ a ∈ C, a ∈ positiveRoots cs)
      (fun C => by rw [Finset.mem_filter]; exact and_assoc)
      (lt := fun C C' => lt (C'.image (tK χ)) (C.image (tK χ))) (fun C => hlt.1.1 _) (fun a b c h1 h2 => hlt.1.2.1 _ _ _ h2 h1)
      (fun C hC C' hC' hne => by
        obtain ⟨c1, c2, -⟩ := Finset.mem_filter.mp hC
        obtain ⟨d1, d2, -⟩ := Finset.mem_filter.mp hC'
        have hc := tK_clu χ (C := C) ⟨c1, c2⟩
        have hd := tK_clu χ (C := C') ⟨d1, d2⟩
        refine (hlt.1.2.2 _ hd.1 _ hc.1 hd.2 hc.2 fun e => hne ?_)
        rw [← hinj C ⟨c1, c2⟩, ← hinj C' ⟨d1, d2⟩, e])
      (fun z => cs.length (z * χ.prod true))
    refine ⟨N, Cs, zs, h1, fun C hC hp z => h2 C ⟨hC, hp⟩ z, h3, fun i j hij hj => ⟨(h4 i j hij hj).1, fun h => ?_⟩⟩
    have h' := (h4 i j hij hj).2 h
    convert h'
  · have hr := restr_pos χ hlt hL
    have hT : ∀ i < N, tsetp cs χ (Cs i) (zs i) ⊆ Cs i := fun i _ a ha => by
      unfold tsetp at ha
      exact (memf.mp ha).1
    obtain ⟨a, b⟩ := shelling_of (cs := cs) (lamb χ) (pos_empty χ) (pos_sub χ) (pos_cov χ)
      (fun i hi => ⟨(mem_posF χ).mpr ⟨(hL.1 i hi).1.1, (hL.1 i hi).2⟩, (hL.1 i hi).1.2⟩)
      (fun C hC hn z => hL.2.1 C ⟨((mem_posF χ).mp hC).1, hn⟩ ((mem_posF χ).mp hC).2 z) hT hr
    exact ⟨a, b, hr⟩

/-! ### The `h`-polynomials -/

theorem hX_neg (y : (B →₀ ℝ) → B →₀ ℝ) (Γ : Finset (Finset (B →₀ ℝ))) (n : ℕ) : hX (Xc cs (fun v => -y v) Γ) n = hX (Xc cs y Γ) n := by
  classical
  have him : ∀ (f : Finset (B →₀ ℝ)) (z : W), (faceX cs y f z).image F62.negPt = faceX cs (fun v => -y v) f z := by
    intro f z
    ext v
    rw [Finset.mem_image, mem_face]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_face y f z u).mp hu
      exact ⟨a, ha, by simp [F62.negPt]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (mem_face y f z _).mpr ⟨a, ha, rfl⟩, by simp [F62.negPt]⟩
  unfold hX
  symm
  refine Finset.sum_bij (fun S _ => S.image F62.negPt) (fun S hS => ?_) (fun S _ T _ h => ?_) (fun S hS => ?_) fun S _ => ?_
  · obtain ⟨f, hf, z, rfl⟩ := (mem_Xc y Γ S).mp hS
    rw [him]
    exact (mem_Xc _ Γ _).mpr ⟨f, hf, z, rfl⟩
  · exact Finset.image_injective F62.Shared.negPt_injective h
  · obtain ⟨f, hf, z, rfl⟩ := (mem_Xc _ Γ S).mp hS
    exact ⟨_, (mem_Xc y Γ _).mpr ⟨f, hf, z, rfl⟩, him f z⟩
  · rw [Finset.card_image_of_injective _ F62.Shared.negPt_injective]

theorem mem_WY (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) (w : W) : w ∈ WY cs y f ↔ ∀ a ∈ f, σ w (y a) = y a := by
  unfold WY
  exact memf.trans (and_iff_right (@Finset.mem_univ _ (_) _))

/-- The stabiliser and the descent polynomial for `λ ∘ t_K` on `f` are those for `λ` on `t_K f`. -/
theorem WY_im (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) : WY cs (fun v => lamb χ (tK χ v)) f = WY cs (lamb χ) (f.image (tK χ)) := by
  ext w
  rw [mem_WY, mem_WY]
  simp only [Finset.forall_mem_image]

theorem PiY_im (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) : PiY cs (fun v => lamb χ (tK χ v)) f = PiY cs (lamb χ) (f.image (tK χ)) := by
  have h : PhiY cs (fun v => lamb χ (tK χ v)) f = PhiY cs (lamb χ) (f.image (tK χ)) := by
    ext r
    simp [PhiY]
  simp only [PiY, h]

theorem DesY_im (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    DesY cs (fun v => lamb χ (tK χ v)) f = DesY cs (lamb χ) (f.image (tK χ)) := by
  unfold DesY
  rw [WY_im, PiY_im]

theorem wall_true (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) {a : B →₀ ℝ} (ha : a ∈ C) :
    wallR cs (yM (F62.swapChi χ) true) C a = g cs χ (C.image (tK χ)) (tK χ a) := by
  have h := rotatedWall (F62.swapChi χ) (C := C) (by rw [gam_ex]; exact hC.1) ha
  rw [image_ex, tau_ex, g_ex] at h
  exact h

theorem sign_true (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) {a : B →₀ ℝ} (ha : a ∈ C) :
    wallSign cs (yM (F62.swapChi χ) true) C a = e cs χ (C.image (tK χ)) (tK χ a) := by
  have h := rotatedSign (F62.swapChi χ) hw hF (C := C) ((clu_ex χ).mpr hC) ha
  rw [image_ex, tau_ex, e_ex χ (tK_clu χ hC) (Finset.mem_image_of_mem _ ha), neg_neg] at h
  exact h

theorem DY_full (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) : DY cs (yM (F62.swapChi χ) false) C = D1 cs χ C := by
  ext a
  unfold DY D1
  rw [memf, memf]
  refine and_congr_right fun ha => ?_
  rw [e_ex χ hC ha]
  constructor <;> intro h <;> omega

theorem DY_pos (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) : DY cs (yM (F62.swapChi χ) true) C = D1p cs χ C := by
  ext a
  unfold DY D1p
  rw [memf, memf]
  refine and_congr_right fun ha => ?_
  rw [sign_true χ hC ha]

theorem h1_pos' (χ : Bicolouring cs) : ∀ f ∈ posF cs χ, ∀ C ∈ posF cs χ, C.card = Fintype.card B → f ⊆ C →
    (∀ a ∈ C, a ∉ f → wallSign cs (yM (F62.swapChi χ) true) C a = 1) →
      (↑((C \ f).image (wallR cs (yM (F62.swapChi χ) true) C)) : Set (B →₀ ℝ)) = PiY cs (yM (F62.swapChi χ) true) f := by
  classical
  intro f hf C hC hn hfC hs
  have e1 : ∀ C, C ∈ (gammaC (F62.swapChi χ)).filter (fun C => ∀ a ∈ C, a ∈ positiveRoots cs) ↔ C ∈ posF cs χ := fun C => by
    rw [Finset.mem_filter, gam_ex, mem_posF]
  have h := completionWalls (F62.swapChi χ) hw h34 hF f (by convert (e1 f).mpr hf) C (by convert (e1 C).mpr hC) hn hfC hs
  convert h

theorem h2_pos (χ : Bicolouring cs) {lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop} (hdb : ∀ C C', P1T3S.DB cs (F62.swapChi χ) C C' → lt C C') :
    ∀ C ∈ posF cs χ, C.card = Fintype.card B → ∀ a ∈ C, wallSign cs (yM (F62.swapChi χ) true) C a = -1 →
      ∃ C' ∈ posF cs χ, C'.card = Fintype.card B ∧ lt (C.image (tK χ)) (C'.image (tK χ)) ∧ C.erase a ⊂ C' := by
  classical
  intro C hC hn a ha hs
  have e1 : ∀ C, C ∈ (gammaC (F62.swapChi χ)).filter (fun C => ∀ a ∈ C, a ∈ positiveRoots cs) ↔ C ∈ posF cs χ := fun C => by
    rw [Finset.mem_filter, gam_ex, mem_posF]
  obtain ⟨D, h1, h2, h3, h4⟩ := precedingCluster (F62.swapChi χ) hw h34 hF lt hdb C (by convert (e1 C).mpr hC) hn a ha hs
  rw [image_ex, image_ex] at h3
  refine ⟨D, (e1 D).mp (by convert h1), h2, h3, ?_⟩
  convert h4

theorem Xc_pos (χ : Bicolouring cs) : Xc cs (yM (F62.swapChi χ) true) (posF cs χ) = Xc cs (yM (F62.swapChi χ) false) (posF cs χ) := by
  ext S
  rw [mem_Xc, mem_Xc]
  refine exists_congr fun f => and_congr_right fun hf => ?_
  have hp := ((mem_posF χ).mp hf).2
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z * (F62.swapChi χ).prod false, ?_⟩
    rw [← positiveSheetFace (F62.swapChi χ) _ f hp, mul_assoc, F49.BaseApi.prod_mul_self16, mul_one]
  · rintro ⟨z, rfl⟩
    exact ⟨z * (F62.swapChi χ).prod false, (positiveSheetFace (F62.swapChi χ) z f hp).symm⟩

theorem corA4 : CORA4 := by
  intro B W _ _ M _ _ cs χ
  obtain ⟨lt, hlt⟩ := order_exists χ
  obtain ⟨o1, o2⟩ := order_ex χ hlt
  constructor
  · have h := P1P36NP.unitProof_H B W M cs (F62.swapChi χ) false (gammaC (F62.swapChi χ)) lt Finset.Subset.rfl ⟨∅, gam_empty _⟩ (gam_sub _) o1
      (h1_full χ) (h1_full' χ) (h2_full (F62.swapChi χ) o2)
    rw [gam_ex, y_ex, hX_neg] at h
    refine h.trans (Finset.sum_congr ?_ fun C hC => ?_)
    · ext C
      rw [memf, memf]
      exact and_congr_right fun h => ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
    · have hC' : IsClu χ C := (memf.mp hC).2
      have hd := DY_full χ hC'
      rw [y_ex] at hd
      rw [hd, WY_neg, DesY_neg]
  · have hinj : ∀ C, IsClu χ C → (C.image (tK χ)).image (tK χ) = C := fun C hC => by
      have h := rotatedFace (F62.swapChi χ) (C := C) (by rw [gam_ex]; exact hC.1)
      rw [image_ex, image_ex] at h
      exact h.2.2
    have h := P1P36NP.unitProof_H B W M cs (F62.swapChi χ) true (posF cs χ) (fun C C' => lt (C'.image (tK χ)) (C.image (tK χ)))
      (fun f hf => by rw [gam_ex]; exact ((mem_posF χ).mp hf).1) ⟨∅, pos_empty χ⟩ (pos_sub χ)
      ⟨fun C => hlt.1.1 _, fun a b c h1 h2 => hlt.1.2.1 _ _ _ h2 h1, fun C hC C' hC' c2 d2 hne => by
        have c1 := ((mem_posF χ).mp hC).1
        have d1 := ((mem_posF χ).mp hC').1
        have hc := tK_clu χ (C := C) ⟨c1, c2⟩
        have hd := tK_clu χ (C := C') ⟨d1, d2⟩
        refine (hlt.1.2.2 _ hd.1 _ hc.1 hd.2 hc.2 fun e => hne ?_)
        rw [← hinj C ⟨c1, c2⟩, ← hinj C' ⟨d1, d2⟩, e]⟩
      (h1_pos χ) (h1_pos' χ) (h2_pos χ o2)
    rw [Xc_pos, y_ex, hX_neg] at h
    refine h.trans (Finset.sum_congr ?_ fun C hC => ?_)
    · ext C
      rw [memf, memf, mem_posF]
      exact ⟨fun h => ⟨h.1.1, ⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1.2⟩⟩
    · have hC' : IsClu χ C := (memf.mp hC).2.1
      rw [DY_pos χ hC', y_ex_true, WY_im, DesY_im]

/-! ### Lemmas A.5 and A.6 -/

theorem lemA5 : LEMA5 := by
  intro B W _ _ M _ _ cs χ f hf s hs
  have hs' : -s = 1 ∨ -s = -1 := by omega
  obtain ⟨⟨C, ⟨h1, h2, h3⟩, h4⟩, h5⟩ := h34 B W M cs (F62.swapChi χ) f (by rw [gam_ex]; exact hf) (-s) hs'
  have key : ∀ D, IsClu χ D → ((∀ a ∈ D, a ∉ f → wallSign cs (yM (F62.swapChi χ) false) D a = -s) ↔ ∀ a ∈ D, a ∉ f → e cs χ D a = s) :=
    fun D hD => forall_congr' fun a => forall_congr' fun ha => forall_congr' fun _ => by
      rw [e_ex χ hD ha]
      constructor <;> intro h <;> omega
  constructor
  · have hC : IsClu χ C := (clu_ex χ).mp h1
    exact ⟨C, ⟨hC, h2, (key C hC).mp h3⟩, fun D hD => h4 D ⟨(clu_ex χ).mpr hD.1, hD.2.1, (key D hD.1).mpr hD.2.2⟩⟩
  · intro D hD hfD hsD
    have h := h5 D ((clu_ex χ).mpr hD) hfD ((key D hD).mpr hsD)
    rw [y_ex, PiY_neg] at h
    rw [← h]
    ext v
    simp only [Finset.coe_image, Set.mem_image]
    refine exists_congr fun a => ?_
    have e0 : wallR cs (fun v => -lamb χ v) D a = g cs χ D a := by rw [wall_neg]; rfl
    rw [e0]

/-- A cluster is a maximal face. -/
theorem clu_max (χ : Bicolouring cs) {C f : Finset (B →₀ ℝ)} (hC : IsClu χ C) (hf : f ∈ gammaC χ) (h : C ⊆ f) : f = C := by
  obtain ⟨D, -, hDn, hfD⟩ := gam_cov χ f hf
  have h1 : C = D := Finset.eq_of_subset_of_card_le (h.trans hfD) (by rw [hDn, hC.2])
  exact (h.antisymm (h1 ▸ hfD)).symm

theorem lemA6 : LEMA6 := by
  classical
  intro B W _ _ M _ _ cs χ y hy Γ lt hsub hne hcl hlt H1 H2
  have hcov : ∀ f ∈ Γ, ∃ C ∈ Γ, C.card = Fintype.card B ∧ f ⊆ C := fun f hf => by
    obtain ⟨C, ⟨⟨h1, h2⟩, h3, -⟩, -⟩ := (H1 f hf).1
    exact ⟨C, h1, h2, h3⟩
  refine ⟨fun f hf => ⟨fun h => ?_, fun h f' hf' hff' => clu_max χ ⟨hsub hf, h⟩ (hsub hf') hff'⟩, hcov, fun C hC hCn => ⟨fun f hfC => ?_, ?_, ?_⟩⟩
  · obtain ⟨C, hC, hCn, hfC⟩ := hcov f hf
    rw [← h C hC hfC, hCn]
  · have hfΓ := hcl C hC f hfC
    -- no element of `D(C)` is missing in `f` if `C` is first over `f`
    have hfirst : ∀ E ∈ Γ, E.card = Fintype.card B → f ⊆ E → (∀ C' ∈ Γ, C'.card = Fintype.card B → f ⊆ C' → C' ≠ E → lt E C') →
        E.filter (fun a => wallSign cs y E a = 1) ⊆ f := by
      intro E hE hEn hfE hmin a ha
      obtain ⟨haE, hae⟩ := Finset.mem_filter.mp ha
      by_contra haf
      obtain ⟨C', hC', hCn', hltC, hss⟩ := H2 E hE hEn a haE hae
      have hfC' : f ⊆ C' := fun x hx => hss.1 (Finset.mem_erase.mpr ⟨fun h => haf (h ▸ hx), hfE hx⟩)
      have hne' : C' ≠ E := fun h => hlt.1 E (h ▸ hltC)
      exact hlt.1 _ (hlt.2.1 _ _ _ hltC (hmin C' hC' hCn' hfC' hne'))
    refine ⟨hfirst C hC hCn hfC, fun hD => ?_⟩
    have hsg : ∀ (E : Finset (B →₀ ℝ)), E.filter (fun a => wallSign cs y E a = 1) ⊆ f → ∀ a ∈ E, a ∉ f → wallSign cs y E a = -1 := by
      intro E hE a ha haf
      by_contra hn
      refine haf (hE (Finset.mem_filter.mpr ⟨ha, ?_⟩))
      revert hn
      unfold wallSign
      split_ifs
      · exact fun _ => rfl
      · exact fun h => absurd rfl h
    -- the first cluster over `f`
    let P := Γ.filter fun E => E.card = Fintype.card B ∧ f ⊆ E
    have hmP : ∀ E, E ∈ P ↔ E ∈ Γ ∧ E.card = Fintype.card B ∧ f ⊆ E := fun E => Finset.mem_filter
    let rk : Finset (B →₀ ℝ) → ℕ := fun E => (P.filter fun D => lt D E).card
    obtain ⟨E, hEP, hEmin⟩ := Finset.exists_min_image P rk ⟨C, (hmP C).mpr ⟨hC, hCn, hfC⟩⟩
    obtain ⟨hE, hEn, hfE⟩ := (hmP E).mp hEP
    have hmin : ∀ C' ∈ Γ, C'.card = Fintype.card B → f ⊆ C' → C' ≠ E → lt E C' := by
      intro C' h1 h2 h3 h4
      refine (hlt.2.2 E hE C' h1 hEn h2 h4.symm).resolve_right fun h => ?_
      have hle := hEmin C' ((hmP C').mpr ⟨h1, h2, h3⟩)
      refine absurd hle (not_le.mpr (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun D hD => ?_).mpr
        ⟨C', Finset.mem_filter.mpr ⟨(hmP C').mpr ⟨h1, h2, h3⟩, h⟩, fun h' => hlt.1 C' (Finset.mem_filter.mp h').2⟩)))
      obtain ⟨d1, d2⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨d1, hlt.2.1 _ _ _ d2 h⟩
    have hEC : E = C := (H1 f hfΓ).1.unique ⟨⟨hE, hEn⟩, hfE, hsg E (hfirst E hE hEn hfE hmin)⟩ ⟨⟨hC, hCn⟩, hfC, hsg C hD⟩
    rw [hEC] at hmin
    exact hmin
  · -- the wall roots
    have hC' : IsClu χ C := ⟨hsub hC, hCn⟩
    intro k hk
    have hx : ∀ b : Bool, (y = fun v => -yM (F62.swapChi χ) b v) → wallR cs y C k ∈ positiveRoots cs ∧
        ∀ b ∈ C, b ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs y C k) (y b) = 0 := by
      intro b hb
      have h := hw B W M cs (F62.swapChi χ) b C (by rw [gam_ex]; exact hC'.1) hCn k hk
      rw [hb, wall_neg]
      refine ⟨h.1, fun c hc hne' => ?_⟩
      have h' := h.2 c hc hne'
      simp only [map_neg]
      rw [h', neg_zero]
    rcases hy with rfl | rfl
    · refine hx false (funext fun v => ?_)
      rw [lam_ex, neg_neg]
    · refine hx true (funext fun v => ?_)
      rw [y_ex_true]
  · have hDC : C.filter (fun a => wallSign cs y C a = 1) ⊆ C := Finset.filter_subset _ _
    have h := (H1 _ (hcl C hC _ hDC)).2 C hC hCn hDC (fun a ha haf => by
      by_contra hn
      refine haf (Finset.mem_filter.mpr ⟨ha, ?_⟩)
      revert hn
      unfold wallSign
      split_ifs
      · exact fun _ => rfl
      · exact fun h => absurd rfl h)
    convert h

end Gen

end HXP1APPAAux

theorem P1APPA.unitProof_P1APPA : P1APPA.UNIT_P1APPA :=
  ⟨⟨P1T23F1.unitProof_P1T23F1, P1T23D.unitProof_P1T23D, fun _ _ _ _ _ _ _ _ χ C => HXP1APPAAux.acyclic χ C⟩, HXP1APPAAux.thmA2, HXP1APPAAux.thmA3,
    HXP1APPAAux.corA4, HXP1APPAAux.lemA5, HXP1APPAAux.lemA6⟩
