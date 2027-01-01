/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L85win
public import Library.Steps.L85cyc
public import Library.Steps.Rowdim4
public import Library.Steps.Rotcm
public import Library.Steps.D2first
public import Library.Steps.P1l35a
public import Library.Steps.P1l35b
public import Library.Steps.P1m1
public import Library.StepsL3s.L3split
public import Library.Base048.EdgeAux
public import Library.Base052.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace L85REAL

open F1 F16 F18

attribute [local instance] F16.AtomOf.linearOrder F16.CPFVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- `K` is pure, shellable and Cohen-Macaulay over `ℤ`, and its dimension is `d`. -/
def PureShellable {V : Type} [LinearOrder V] (K : Finset (Finset V)) (d : ℤ) : Prop := IsPure K ∧ SHL.Shellable K ∧ IsCM K ∧ dim K = d

/-- `Fix(ε w)`: the points `x` of `V` with `ε • w x = x`. For `ε = 1` it is `Fix(w)`, for `ε = -1` it is `Fix(-w)`. -/
noncomputable def fixS (Q : CoxFactor) (ε : ℝ) (w : Q.G) : Submodule ℝ (Q.B →₀ ℝ) :=
  LinearMap.ker (ε • F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id)

/-- The orbit complex of `w` on `CPF(W)` is pure and shellable, of dimension `dim Fix(w) - 1`.

Source. A partial answer to Question 13.4 of the paper on the doubled cluster fan, for j = 0.

Hand proof. For j = 0 the eigenvalue is 1 and E = ker(w - 1). For an atom A of the orbit complex of w take the sum of
its points; it lies in E. On each face these sums are linearly independent. Order the labels by rank. This gives a
system of base windows, and for each face the mirrors that contain its vectors cut a neighbourhood into the chambers
of an arrangement. An earlier theorem says that a system of this kind has facets with dim E vertices and that the
complex is shellable. So the orbit complex is pure of dimension dim E - 1 and shellable, and a shellable complex is
Cohen-Macaulay.

Fidelity. The question asks for each eigenvalue; this is the case of the eigenvalue 1. The dimension of the real space
E is the number s of the question. The version over each flat is the statement REALROWS below.
-/
def COR913A : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), PureShellable (orbitC (cpf Q.cs Q.chi) (act Q.cs w)) ((Module.finrank ℝ (fixS Q 1 w) : ℤ) - 1)

/-- For even `h` the orbit complex of `R^((h+2)/2) ∘ w` is pure and shellable, so Cohen-Macaulay over `ℤ`, of dimension
`dim Fix(-w) - 1`.

Source. A partial answer to Question 13.4 of the paper on the doubled cluster fan, for the eigenvalue -1.

Hand proof. Let h be even and j = (h+2)/2. Then R^j acts on the vectors of the labels with a sign -1, so the invariant
faces of R^j o w have their vectors in E = ker(w + 1). The argument of COR913A applies to -w in place of w: the
vectors of the atoms are independent on faces, and the shelling theorem for such systems gives a pure shellable
complex of dimension dim E - 1.

Fidelity. Only h even and this one exponent. For odd h the eigenvalue -1 does not occur.
-/
def COR913B : Prop :=
  ∀ Q : CoxFactor, Even Q.chi.order → ∀ w : Q.G,
    PureShellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[(Q.chi.order + 2) / 2] (act Q.cs w v)) ((Module.finrank ℝ (fixS Q (-1) w) : ℤ) - 1)

/-- The orbit complex of `R^k ∘ w` is shellable for every `k` for which `exp(2πik/(h+2))` is real.

Source. A partial answer to Question 13.4 of the paper on the doubled cluster fan, for all real eigenvalues.

Hand proof. The number exp(2 pi i k/(h+2)) is real exactly when h + 2 divides 2k. Then either h + 2 divides k, and the
eigenvalue is 1, or h is even and k is an odd multiple of (h+2)/2, and the eigenvalue is -1. Both cases are one
statement on R^k o w for h + 2 dividing 2k; its proof is the argument of COR913A with the sign (-1)^(2k/(h+2)).

Fidelity. The statement gives shellability only; purity and the dimension are in REALROWS. It covers only real
eigenvalues. For eigenvalues that are not real the question stays open in this statement.
-/
def COR913C : Prop :=
  ∀ (Q : CoxFactor) (k : ℕ), (Complex.exp (2 * Real.pi * Complex.I * k / ((Q.chi.order : ℂ) + 2))).im = 0 →
    ∀ w : Q.G, SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[k] (act Q.cs w v))

/-- Theorem 9.6, first sentence: for every flat `X` (the fixed space of a set `D` of reflections) the complex `Δ_X`, the faces of `CPF(W)` with all
points in `X`, is pure and shellable of dimension `dim X - 1`. -/
def THM96A : Prop :=
  ∀ (Q : CoxFactor) (D : Set Q.G), (∀ g ∈ D, Q.cs.IsReflection g) →
    PureShellable (ROTCM.cpfOn Q.cs Q.chi (ROTCM.fixSet Q.cs D)) ((Module.finrank ℝ (ROTCM.fixSet Q.cs D) : ℤ) - 1)

/-- Theorem 9.6, second sentence: the orbit complex of every `u ∈ W` is shellable. -/
def THM96B : Prop := ∀ (Q : CoxFactor) (u : Q.G), SHL.Shellable (orbitC (cpf Q.cs Q.chi) (act Q.cs u))

/-- Theorem 9.6, third sentence: if `w₀ = -1`, the same holds for the orbit complex of `R^((h+2)/2) ∘ w` for every `w ∈ W`. -/
def THM96C : Prop :=
  ∀ Q : CoxFactor, (∀ x, F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) x = -x) → ∀ w : Q.G,
    PureShellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[(Q.chi.order + 2) / 2] (act Q.cs w v)) ((Module.finrank ℝ (fixS Q (-1) w) : ℤ) - 1)

/-- if `h + 2` divides `2j`, then for every `u ∈ W` and every flat `X` the orbit complex of
`R^j ∘ u` on the part of `CPF(W)` over `X` is pure and shellable, of dimension `dim (X ∩ Fix(ε u)) - 1`, where `ε = (-1)^(2j/(h+2))`.
(`D = ∅` gives `X = V`, the row itself.) -/
def REALROWS : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ), (Q.chi.order + 2) ∣ 2 * j → ∀ (u : Q.G) (D : Set Q.G), (∀ g ∈ D, Q.cs.IsReflection g) →
    PureShellable (orbitC (ROTCM.cpfOn Q.cs Q.chi (ROTCM.fixSet Q.cs D)) (ROTCM.rowT Q.chi (j, u)))
      ((Module.finrank ℝ ↥(ROTCM.fixSet Q.cs D ⊓ fixS Q ((-1) ^ (2 * j / (Q.chi.order + 2))) u) : ℤ) - 1)

/-- The rows that are left have
`j ≥ 1`, `h + 2` does not divide `2j`, and the fixed space of `exp(2πij/(h+2)) u` in `V ⊗ ℂ` has real dimension at least 6. -/
def PERMREST : Prop :=
  L85Cyc.PERM ↔ ∀ (Q : CoxFactor) (j : ℕ), 1 ≤ j → ¬ (Q.chi.order + 2) ∣ 2 * j → ∀ u : Q.G,
    6 ≤ Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) → SHL.Shellable (L85Cyc.Rot Q j u)

def UNIT_L85REAL : Prop := COR913A ∧ COR913B ∧ COR913C ∧ THM96A ∧ THM96B ∧ THM96C ∧ REALROWS ∧ PERMREST

end L85REAL

namespace L85REAL

open Finset SlantClass OwnerShell

section Arr

variable {A : Type*} [DecidableEq A] {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}

/-- the closed cell of the point `p` of the arrangement of the forms `φ i`, `i ∈ Φ` -/
def InCell (Φ : Finset ι) (φ : ι → Module.Dual ℝ V) (p q : V) : Prop :=
  ∀ i ∈ Φ, (0 < φ i p → 0 ≤ φ i q) ∧ (φ i p < 0 → φ i q ≤ 0) ∧ (φ i p = 0 → φ i q = 0)

/-- one weak sign of each form on the rays of `S` -/
def OneSign (Φ : Finset ι) (φ : ι → Module.Dual ℝ V) (x : A → V) (S : Finset A) : Prop :=
  ∀ i ∈ Φ, (∀ a ∈ S, 0 ≤ φ i (x a)) ∨ ∀ a ∈ S, φ i (x a) ≤ 0

theorem abs_sum_sign {S : Finset A} {f : A → ℝ} (h : (∀ a ∈ S, 0 ≤ f a) ∨ ∀ a ∈ S, f a ≤ 0) : |∑ a ∈ S, f a| = ∑ a ∈ S, |f a| := by
  rcases h with h | h
  · rw [abs_of_nonneg (Finset.sum_nonneg h)]; exact Finset.sum_congr rfl fun a ha => (abs_of_nonneg (h a ha)).symm
  · rw [abs_of_nonpos (Finset.sum_nonpos h), ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a ha => (abs_of_nonpos (h a ha)).symm

/-- if the absolute value of a sum is the sum of the absolute values, each term has the weak sign of the sum -/
theorem sign_of_abs_sum {S : Finset A} {f : A → ℝ} (h : ∑ a ∈ S, |f a| ≤ |∑ a ∈ S, f a|) {a : A} (ha : a ∈ S) :
    (0 < ∑ b ∈ S, f b → 0 ≤ f a) ∧ (∑ b ∈ S, f b < 0 → f a ≤ 0) ∧ (∑ b ∈ S, f b = 0 → f a = 0) := by
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · rw [abs_of_pos hp] at h
    have h1 : ∑ b ∈ S, (|f b| - f b) ≤ 0 := by rw [Finset.sum_sub_distrib]; linarith
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sub_nonneg.2 (le_abs_self (f b))).1
      (le_antisymm h1 (Finset.sum_nonneg fun b _ => sub_nonneg.2 (le_abs_self (f b)))) a ha
    have := abs_nonneg (f a); linarith
  · rw [abs_of_neg hp] at h
    have h1 : ∑ b ∈ S, (|f b| + f b) ≤ 0 := by rw [Finset.sum_add_distrib]; linarith
    have h0 : ∀ b ∈ S, 0 ≤ |f b| + f b := fun b _ => by have := neg_abs_le (f b); linarith
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg h0).1 (le_antisymm h1 (Finset.sum_nonneg h0)) a ha
    have := abs_nonneg (f a); linarith
  · rw [hp, abs_zero] at h
    exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => abs_nonneg (f b)).1 (le_antisymm h (Finset.sum_nonneg fun b _ => abs_nonneg _)) a ha)

theorem arr_fan [FiniteDimensional ℝ V] {I : Finset A} {x : A → V} {K : Finset (Finset A)} {Φ : Finset ι} {φ : ι → Module.Dual ℝ V} (hI : ∀ S ∈ K, S ⊆ I)
    (down : ∀ S ∈ K, ∀ T, T ⊆ S → T ∈ K) (cov : ∀ p : V, ∃ S ∈ K, ∃ c : A → ℝ, (∀ a ∈ S, 0 < c a) ∧ p = ∑ a ∈ S, c a • x a)
    (sgn : ∀ S ∈ K, OneSign Φ φ x S) (cell : ∀ S ∈ K, ∀ a ∈ I, InCell Φ φ (∑ b ∈ S, x b) (x a) → a ∈ S) :
    FanPolytope I x (fun a => ∑ i ∈ Φ, |φ i (x a)|) K := by
  -- the height of a point, and its value on a cone
  have hH : ∀ S ∈ K, ∀ c : A → ℝ, (∀ a ∈ S, 0 ≤ c a) → ∑ i ∈ Φ, |φ i (∑ a ∈ S, c a • x a)| = ∑ a ∈ S, c a * ∑ i ∈ Φ, |φ i (x a)| := fun S hS c hc => by
    rw [Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sum, abs_sum_sign (f := fun a => φ i (c a • x a))]
    · exact Finset.sum_congr rfl fun a ha => by rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (hc a ha)]
    · refine (sgn S hS i hi).imp (fun h a ha => ?_) fun h a ha => ?_ <;> rw [map_smul, smul_eq_mul]
      · exact mul_nonneg (hc a ha) (h a ha)
      · exact mul_nonpos_of_nonneg_of_nonpos (hc a ha) (h a ha)
  refine ⟨down, fun f => ?_, fun S => ⟨fun hS => ?_, ?_⟩⟩
  · obtain ⟨p, hp⟩ := (Module.evalEquiv ℝ V).surjective f
    obtain ⟨S, hS, c, hc, he⟩ := cov p
    refine ⟨∑ a ∈ S, c a * ∑ i ∈ Φ, |φ i (x a)|, fun y hy => ?_⟩
    have h1 : f y = y p := by rw [← hp]; rfl
    rw [h1, he, map_sum]
    exact Finset.sum_le_sum fun a ha => by
      rw [map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hy a (hI S hS ha)) (hc a ha).le
  · -- a cone: the sum of the forms with the signs of the cone
    let s : ι → ℝ := fun i => SignType.sign (φ i (∑ b ∈ S, x b))
    have hs : ∀ i q, s i * φ i q ≤ |φ i q| ∧ (s i * φ i q = |φ i q| → (0 < φ i (∑ b ∈ S, x b) → 0 ≤ φ i q) ∧ (φ i (∑ b ∈ S, x b) < 0 → φ i q ≤ 0) ∧ (φ i (∑ b ∈ S, x b) = 0 → φ i q = 0)) := by
      intro i q
      rcases lt_trichotomy (φ i (∑ b ∈ S, x b)) 0 with h | h | h
      · have : s i = -1 := by show ((SignType.sign _ : SignType) : ℝ) = _; rw [sign_neg h]; simp
        rw [this]
        refine ⟨by have := neg_abs_le (φ i q); linarith, fun h1 => ⟨fun h2 => absurd h2 (not_lt.2 h.le), fun _ => ?_, fun h2 => absurd h2 h.ne⟩⟩
        have := abs_nonneg (φ i q); linarith
      · have : s i = 0 := by show ((SignType.sign _ : SignType) : ℝ) = _; rw [h]; simp
        rw [this, zero_mul]
        exact ⟨abs_nonneg _, fun h1 => ⟨fun h2 => absurd h2 (not_lt.2 h.le), fun h2 => absurd h2 (not_lt.2 h.ge), fun _ => abs_eq_zero.1 h1.symm⟩⟩
      · have : s i = 1 := by show ((SignType.sign _ : SignType) : ℝ) = _; rw [sign_pos h]; simp
        rw [this, one_mul]
        refine ⟨le_abs_self _, fun h1 => ⟨fun _ => ?_, fun h2 => absurd h2 (not_lt.2 h.le), fun h2 => absurd h2 h.ne'⟩⟩
        rw [h1]; exact abs_nonneg _
    have hy : ∀ q, (∑ i ∈ Φ, s i • φ i) q = ∑ i ∈ Φ, s i * φ i q := fun q => by simp [LinearMap.sum_apply]
    refine ⟨∑ i ∈ Φ, s i • φ i, fun a _ => ?_, fun a => ⟨fun ha => ⟨hI S hS ha, ?_⟩, fun ⟨ha, he⟩ => cell S hS a ha fun i hi => ?_⟩⟩
    · rw [ev_apply, hy]; exact Finset.sum_le_sum fun i _ => (hs i _).1
    · rw [ev_apply, hy]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := abs_sum_sign (f := fun a => φ i (x a)) (sgn S hS i hi)
      have h2 := sign_of_abs_sum h1.ge ha
      rw [← map_sum] at h2
      rcases lt_trichotomy (φ i (∑ b ∈ S, x b)) 0 with h | h | h
      · have : s i = -1 := by show ((SignType.sign _ : SignType) : ℝ) = _; rw [sign_neg h]; simp
        rw [this, abs_of_nonpos (h2.2.1 h)]; ring
      · rw [h2.2.2 h]; simp
      · have : s i = 1 := by show ((SignType.sign _ : SignType) : ℝ) = _; rw [sign_pos h]; simp
        rw [this, abs_of_nonneg (h2.1 h)]; ring
    · rw [ev_apply, hy] at he
      have h1 : ∑ i ∈ Φ, (|φ i (x a)| - s i * φ i (x a)) = 0 := by rw [Finset.sum_sub_distrib, he, sub_self]
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (hs i (x a)).1).1 h1 i hi
      exact (hs i _).2 (by linarith)
  · -- a vertex set of the polytope
    rintro ⟨y, hy, hyS⟩
    obtain ⟨T, hT, c, hc, he⟩ := cov (∑ a ∈ S, x a)
    have h1 : y (∑ a ∈ S, x a) = ∑ a ∈ S, ∑ i ∈ Φ, |φ i (x a)| := by
      rw [map_sum]; exact Finset.sum_congr rfl fun a ha => ((hyS a).1 ha).2
    have h2 : ∑ i ∈ Φ, |φ i (∑ a ∈ S, x a)| ≤ ∑ a ∈ S, ∑ i ∈ Φ, |φ i (x a)| := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => by rw [map_sum]; exact Finset.abs_sum_le_sum_abs _ _
    have h3 : ∑ i ∈ Φ, |φ i (∑ a ∈ S, x a)| = ∑ a ∈ T, c a * ∑ i ∈ Φ, |φ i (x a)| := by rw [he]; exact hH T hT c fun a ha => (hc a ha).le
    have h4 : y (∑ a ∈ S, x a) = ∑ a ∈ T, c a * y (x a) := by rw [he, map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
    have h5 : ∀ a ∈ T, c a * y (x a) ≤ c a * ∑ i ∈ Φ, |φ i (x a)| := fun a ha => mul_le_mul_of_nonneg_left (hy a (hI T hT ha)) (hc a ha).le
    have h6 : ∑ a ∈ T, c a * y (x a) = ∑ a ∈ T, c a * ∑ i ∈ Φ, |φ i (x a)| :=
      le_antisymm (Finset.sum_le_sum h5) (by rw [← h4, h1, ← h3]; exact h2)
    have hTS : T ⊆ S := fun a ha => (hyS a).2 ⟨hI T hT ha, mul_left_cancel₀ (hc a ha).ne' ((Finset.sum_eq_sum_iff_of_le h5).1 h6 a ha)⟩
    have h7 : ∑ a ∈ S, ∑ i ∈ Φ, |φ i (x a)| = ∑ i ∈ Φ, |φ i (∑ a ∈ S, x a)| := by rw [h3, ← h6, ← h4, h1]
    have h8 : ∀ i ∈ Φ, |φ i (∑ a ∈ S, x a)| = ∑ a ∈ S, |φ i (x a)| := by
      rw [Finset.sum_comm] at h7
      exact (Finset.sum_eq_sum_iff_of_le fun i _ => by rw [map_sum]; exact Finset.abs_sum_le_sum_abs _ _).1 h7.symm
    have hST : S ⊆ T := fun a ha => by
      refine cell T hT a ((hyS a).1 ha).1 fun i hi => ?_
      have h9 := h8 i hi
      rw [map_sum] at h9
      have h10 := sign_of_abs_sum h9.ge ha
      rw [← map_sum, he, map_sum] at h10
      have hcs : ∀ b ∈ T, φ i (c b • x b) = c b * φ i (x b) := fun b _ => by rw [map_smul, smul_eq_mul]
      rw [Finset.sum_congr rfl hcs] at h10
      rw [map_sum]
      rcases sgn T hT i hi with hs | hs
      · refine ⟨fun hp => h10.1 ?_, fun hp => absurd hp (not_lt.2 (Finset.sum_nonneg hs)), fun hp => h10.2.2 ?_⟩
        · obtain ⟨b, hb, hb'⟩ := (Finset.sum_pos_iff_of_nonneg hs).1 hp
          exact (Finset.sum_pos_iff_of_nonneg fun b hb => mul_nonneg (hc b hb).le (hs b hb)).2 ⟨b, hb, mul_pos (hc b hb) hb'⟩
        · have := (Finset.sum_eq_zero_iff_of_nonneg hs).1 hp
          exact Finset.sum_eq_zero fun b hb => by rw [this b hb, mul_zero]
      · refine ⟨fun hp => absurd hp (not_lt.2 (Finset.sum_nonpos hs)), fun hp => h10.2.1 ?_, fun hp => h10.2.2 ?_⟩
        · obtain ⟨b, hb, hb'⟩ := (Finset.sum_neg_iff_of_nonpos hs).1 hp
          exact (Finset.sum_neg_iff_of_nonpos fun b hb => mul_nonpos_of_nonneg_of_nonpos (hc b hb).le (hs b hb)).2 ⟨b, hb, mul_neg_of_pos_of_neg (hc b hb) hb'⟩
        · have := (Finset.sum_eq_zero_iff_of_nonpos hs).1 hp
          exact Finset.sum_eq_zero fun b hb => by rw [this b hb, mul_zero]
    rw [Finset.Subset.antisymm hST hTS]; exact hT

end Arr

section Split

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {ι : Type*}

/-- no ray is blue. -/
theorem arr_split [Finite α] {K : Set (Finset α)} (hdown : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (lab : α → β) (v : α → E) (Fl : Set (Submodule ℝ E)) (ρ : Finset α) (B : Set β)
    (Φ : Finset ι) (φ : ι → Module.Dual ℝ E) (hφ : ∀ i ∈ Φ, ∀ a ∈ ρ, φ i (v a) = 0)
    (cov : ∀ p : E, ∃ S ∈ win K lab ρ B, ∃ c : α → ℝ, (∀ a ∈ S, 0 < c a) ∧ p - ∑ a ∈ S, c a • v a ∈ Submodule.span ℝ (v '' (ρ : Set α)))
    (sgn : ∀ S ∈ win K lab ρ B, OneSign Φ φ v S) (cell : ∀ S ∈ win K lab ρ B, ∀ a, {a} ∈ win K lab ρ B → InCell Φ φ (∑ b ∈ S, v b) (v a) → a ∈ S)
    (hFl : ∀ X ∈ Fl, (∀ a ∈ ρ, v a ∈ X) → ∃ Ψ : Set ι, (∀ i ∈ Ψ, i ∈ Φ) ∧ ∀ z, z ∈ X ↔ ∀ i ∈ Ψ, φ i z = 0) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V), Nonempty (SplitFan K lab v Fl ρ B V) := by
  classical
  have := Fintype.ofFinite α
  let N : Submodule ℝ E := Submodule.span ℝ (v '' (ρ : Set α))
  have hN : ∀ i ∈ Φ, N ≤ LinearMap.ker (φ i) := fun i hi => Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact hφ i hi a ha)
  let ψ : ι → Module.Dual ℝ (E ⧸ N) := fun i => if h : i ∈ Φ then N.liftQ (φ i) (hN i h) else 0
  have hψ : ∀ i ∈ Φ, ∀ z, ψ i (N.mkQ z) = φ i z := fun i hi z => by show (if h : i ∈ Φ then N.liftQ (φ i) (hN i h) else 0) _ = _; rw [dite_eq_left hi]; rfl
  let K' : Finset (Finset α) := Finset.univ.filter fun s => s ∈ win K lab ρ B
  have hK' : ∀ s, s ∈ K' ↔ s ∈ win K lab ρ B := fun s => by simp [K']
  have hwd : ∀ s ∈ win K lab ρ B, ∀ t, t ⊆ s → t ∈ win K lab ρ B := fun s hs t ht =>
    ⟨Finset.disjoint_of_subset_left ht hs.1, hdown _ hs.2.1 _ (Finset.union_subset_union ht subset_rfl), fun a ha => hs.2.2 a (ht ha)⟩
  let I : Finset α := Finset.univ.filter fun a => {a} ∈ win K lab ρ B
  have hI : ∀ a, a ∈ I ↔ {a} ∈ win K lab ρ B := fun a => by simp [I]
  have hKI : ∀ S ∈ K', S ⊆ I := fun S hS a ha => (hI a).2 (hwd S ((hK' S).1 hS) _ (Finset.singleton_subset_iff.2 ha))
  let x : α → E ⧸ N := fun a => N.mkQ (v a)
  have hsum : ∀ S : Finset α, ∑ b ∈ S, x b = N.mkQ (∑ b ∈ S, v b) := fun S => (map_sum _ _ _).symm
  have hcov : ∀ p : E ⧸ N, ∃ S ∈ K', ∃ c : α → ℝ, (∀ a ∈ S, 0 < c a) ∧ p = ∑ a ∈ S, c a • x a := fun p => by
    obtain ⟨p, rfl⟩ := N.mkQ_surjective p
    obtain ⟨S, hS, c, hc, h⟩ := cov p
    refine ⟨S, (hK' S).2 hS, c, hc, ?_⟩
    have h1 : N.mkQ (p - ∑ a ∈ S, c a • v a) = 0 := (Submodule.Quotient.mk_eq_zero N).2 h
    rw [map_sub, sub_eq_zero, map_sum] at h1
    rw [h1]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have hsgn : ∀ S ∈ K', OneSign Φ ψ x S := fun S hS i hi => by
    refine (sgn S ((hK' S).1 hS) i hi).imp (fun h a ha => ?_) fun h a ha => ?_ <;> (show _ ≤ _; first | rw [hψ i hi]) <;> exact h a ha
  have hker : ∀ X ∈ Fl, (∀ a ∈ ρ, v a ∈ X) → ∀ z, N.mkQ z ∈ X.map N.mkQ ↔ z ∈ X := fun X _ hρ z => by
    have hNX : N ≤ X := Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact hρ a ha)
    refine ⟨?_, fun h => Submodule.mem_map_of_mem h⟩
    rintro ⟨z', hz', he⟩
    have h1 : z - z' ∈ N := by
      have : N.mkQ (z - z') = 0 := by rw [map_sub, he, sub_self]
      exact (Submodule.Quotient.mk_eq_zero N).1 this
    have := X.add_mem (hNX h1) hz'
    rwa [sub_add_cancel] at this
  refine ⟨E ⧸ N, inferInstance, inferInstance, inferInstance, ⟨⟨I, x, fun a => ∑ i ∈ Φ, |ψ i (x a)|, K', I, fun X => X.map N.mkQ, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · refine arr_fan hKI (fun S hS T hT => (hK' T).2 (hwd S ((hK' S).1 hS) T hT)) hcov hsgn fun S hS a ha h => ?_
    refine cell S ((hK' S).1 hS) a ((hI a).1 ha) fun i hi => ?_
    have := h i hi
    rwa [hsum, hψ i hi, hψ i hi] at this
  · ext S
    exact ⟨fun h => (hK' S).1 h.1, fun h => ⟨(hK' S).2 h, hKI S ((hK' S).2 h)⟩⟩
  · intro X hX hρ p hp
    obtain ⟨S, hS, c, hc, he⟩ := hcov p
    refine ⟨S, hS, fun a ha => ?_, c, hc, he⟩
    obtain ⟨Ψ, hΨ, hz⟩ := hFl X hX hρ
    refine (hker X hX hρ _).2 ((hz _).2 fun i hi => ?_)
    have h1 : ψ i p = 0 := by
      obtain ⟨z, hzX, rfl⟩ := hp
      rw [hψ i (hΨ i hi)]; exact (hz z).1 hzX i hi
    rw [he, map_sum] at h1
    have h2 : ∀ b ∈ S, ψ i (c b • x b) = c b * φ i (v b) := fun b _ => by rw [map_smul, smul_eq_mul, hψ i (hΨ i hi)]
    rw [Finset.sum_congr rfl h2] at h1
    have h3 : c a * φ i (v a) = 0 := by
      rcases sgn S ((hK' S).1 hS) i (hΨ i hi) with h | h
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun b hb => mul_nonneg (hc b hb).le (h b hb)).1 h1 a ha
      · exact (Finset.sum_eq_zero_iff_of_nonpos fun b hb => mul_nonpos_of_nonneg_of_nonpos (hc b hb).le (h b hb)).1 h1 a ha
    exact (mul_eq_zero.1 h3).resolve_left (hc a ha).ne'
  · intro X hX hρ a _
    exact (hker X hX hρ _).symm
  · intro X hX hρ S hS _
    rw [Finset.sdiff_eq_empty_iff_subset.2 (hKI S hS), Finset.card_empty, zero_add]
    have h1 := LinearMap.finrank_range_add_finrank_ker (N.mkQ ∘ₗ X.subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype] at h1
    have h2 : Module.finrank ℝ (LinearMap.ker (N.mkQ ∘ₗ X.subtype)) ≤ Module.finrank ℝ N := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      exact (LinearMap.finrank_le_finrank_of_injective (f := (X.subtype.restrict (p := N.comap X.subtype) (q := N) fun z hz => hz)) fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : N => (z : E)) h)))
    have h3 : Module.finrank ℝ N ≤ ρ.card := by
      have := finrank_span_finset_le_card (R := ℝ) (ρ.image v)
      rw [Finset.coe_image] at this
      exact this.trans Finset.card_image_le
    omega

end Split

end L85REAL

namespace L85REAL

open F1 F16 P6V D2P D2INT Classical
open private compat_of_near from Library.Steps.P6dom

section Stab

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)
local notation "l" => P6V.lpt χ

theorem rdich {β : V} (h : β ∈ roots cs) : β ∈ positiveRoots cs ∨ -β ∈ positiveRoots cs := by
  obtain ⟨w, i, rfl⟩ := h
  by_cases h : σ w (simpleRoot i) ∈ positiveRoots cs
  · exact .inl h
  · refine .inr (not_not.1 fun h1 => h ((P1MIN1.dich_proved B W M cs (simpleRoot i) w ⟨F16.Glue.simpleRoot_mem_roots cs i, fun k => ?_⟩).2 h1))
    unfold simpleRoot
    rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem exists_refl {β : V} (h : β ∈ roots cs) : ∃ t : W, F16.IsRootReflection cs β t := by
  obtain ⟨w, i, h⟩ := h; exact ⟨_, w, i, h, rfl⟩

/-- `Φ⁺` orthogonal to `λ(A)` is nonnegative on `λ(C)` -/
def Dom (χ' : Bicolouring cs) (A C : Finset V) : Prop :=
  ∀ β ∈ positiveRoots cs, (∀ a ∈ A, G β (lpt χ' a) = 0) → ∀ c ∈ C, 0 ≤ G β (lpt χ' c)

theorem form_sum (β : V) (C : Finset V) (c : V → ℝ) : G β (∑ a ∈ C, c a • l a) = ∑ a ∈ C, c a * G β (l a) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]

/-- an element `q ≠ 1` of the pointwise stabiliser of `λ(A)` inverts a positive root orthogonal to `λ(A)` -/
theorem exists_inv {A : Finset V} {q : W} (hq : ∀ a ∈ A, σ q (l a) = l a) (h1 : q ≠ 1) :
    ∃ β ∈ positiveRoots cs, (∀ a ∈ A, G β (l a) = 0) ∧ -(σ q β) ∈ positiveRoots cs := by
  by_contra hn
  push Not at hn
  have hy : ∀ a, P1OD3.yM χ false a = l a := fun a => by
    show (if false = true then _ else TWU.lamV χ a) = _
    rw [ite_eq_right (by simp)]; exact lam_l a
  have h2 := P1L35B.unitProof_P1L35B B W M cs χ false A q (fun r hr => by
    refine (P1MIN1.dich_proved B W M cs r q hr.1).2 fun h => hn r hr.1 (fun a ha => ?_) h
    rw [← hy]; exact hr.2 a ha) q⁻¹ (by
      unfold P1OD3.WY
      simp only [Finset.mem_filter]
      refine ⟨@Finset.mem_univ W (Fintype.ofFinite W) _, fun a ha => ?_⟩
      rw [hy]
      conv_lhs => rw [← hq a ha]
      exact inv_ap cs q (l a)) (fun h => h1 (inv_eq_one.1 h))
  rw [mul_inv_cancel, cs.length_one] at h2
  exact absurd h2 (Nat.not_lt_zero _)

/-- If `q` fixes `λ(A)` and moves a point of the cone (nonnegative coordinates outside `A`) to a point that is
nonnegative on the positive roots orthogonal to `λ(A)`, then `q` fixes each `λ(a)` with a nonzero coordinate. -/
theorem fd {A C : Finset V} (hD : Dom χ A C) {c : V → ℝ} (hc : ∀ a ∈ C, a ∉ A → 0 ≤ c a) :
    ∀ (n : ℕ) (q : W), cs.length q = n → (∀ a ∈ A, σ q (l a) = l a) →
      (∀ β ∈ positiveRoots cs, (∀ a ∈ A, G β (l a) = 0) → 0 ≤ G β (σ q (∑ a ∈ C, c a • l a))) →
      ∀ a ∈ C, (a ∈ A ∨ c a ≠ 0) → σ q (l a) = l a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn hq hdom
    by_cases h1 : q = 1
    · subst h1; intro a _ _; exact F16.Glue.geometricRepresentation_one_apply cs _
    obtain ⟨β, hβ, hβA, hneg⟩ := exists_inv hq h1
    have hterm : ∀ a ∈ C, 0 ≤ c a * G β (l a) := fun a ha => by
      by_cases haA : a ∈ A
      · rw [hβA a haA, mul_zero]
      · exact mul_nonneg (hc a ha haA) (hD β hβ hβA a ha)
    have h2 : 0 ≤ G (-(σ q β)) (σ q (∑ a ∈ C, c a • l a)) := hdom _ hneg fun a ha => by
      rw [map_neg, LinearMap.neg_apply, neg_eq_zero]
      conv_lhs => rw [← hq a ha]
      rw [iso]; exact hβA a ha
    rw [map_neg, LinearMap.neg_apply, iso, form_sum] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 (le_antisymm (by linarith) (Finset.sum_nonneg hterm))
    obtain ⟨t, ht, htl⟩ := P1L35A.unitProof_P1L35A B W M cs β hβ
    have hta : ∀ a ∈ C, (a ∈ A ∨ c a ≠ 0) → σ t (l a) = l a := fun a ha h => ht _ (by
      rcases h with h | h
      · exact hβA a h
      · exact (mul_eq_zero.1 (h3 a ha)).resolve_left h)
    have htA : ∀ a ∈ A, σ t (l a) = l a := fun a ha => ht _ (hβA a ha)
    have htz : σ t (∑ a ∈ C, c a • l a) = ∑ a ∈ C, c a • l a := ht _ (by rw [form_sum]; exact Finset.sum_eq_zero h3)
    intro a ha h
    have h4 := ih _ (hn ▸ htl q hneg) (q * t) rfl (fun a ha => by rw [mul_ap, htA a ha, hq a ha]) (by rw [mul_ap, htz]; exact hdom) a ha h
    rwa [mul_ap, hta a ha h] at h4

/-- each point can be moved into the chamber by an element that fixes `λ(A)` -/
theorem exists_dom (hirr : IsIrreducible M) {A C : Finset V} (hC : C ∈ clusters χ) (hD : Dom χ A C) (p : V) :
    ∃ q : W, (∀ a ∈ A, σ q (l a) = l a) ∧ ∀ β ∈ positiveRoots cs, (∀ a ∈ A, G β (l a) = 0) → 0 ≤ G β (σ q⁻¹ p) := by
  have := Fintype.ofFinite W
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun q : W => ∀ a ∈ A, σ q (l a) = l a) (fun q => G (σ q⁻¹ p) (∑ c ∈ C, l c))
    ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a _ => F16.Glue.geometricRepresentation_one_apply cs _⟩⟩
  have hqA := (Finset.mem_filter.1 hq).2
  refine ⟨q, hqA, fun β hβ hβA => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨t, ht⟩ := exists_refl hβ.1
  have hpos : 0 < G β (∑ c ∈ C, l c) := by
    rw [map_sum]
    refine lt_of_le_of_ne (Finset.sum_nonneg (hD β hβ hβA)) fun h => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (hD β hβ hβA)).1 h.symm
    have h2 : G β = 0 := cluster_ext (χ := χ) hirr hC fun c hc => by rw [h1 c hc]; rfl
    exact F16.Glue.root_ne_zero cs hβ.1 (self_zero cs (by rw [h2]; rfl))
  have h1 := hmax (q * t⁻¹) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha => by
    have h2 : σ t (l a) = l a := by rw [refl_ap ht, hβA a ha, mul_zero, zero_smul, sub_zero]
    have h3 : σ t⁻¹ (l a) = l a := by conv_lhs => rw [← h2]
                                      exact inv_ap cs t _
    rw [mul_ap, h3, hqA a ha]⟩)
  rw [mul_inv_rev, inv_inv, mul_ap, refl_ap ht (σ q⁻¹ p), map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have := mul_neg_of_neg_of_pos hn hpos
  linarith

theorem lam_indep (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) : LinearIndependent ℝ fun b : C => l b := by
  have h := HXP6JUAux.span_lpt_of_cluster (χ := χ) hirr hC
  exact linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by rw [Fintype.card_coe, HXP6S3Aux.card_of_mem_clusters hC, Module.finrank_finsupp_self])

theorem coef_uniq (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {c c' : V → ℝ} (h : ∑ a ∈ C, c a • l a = ∑ a ∈ C, c' a • l a) : ∀ a ∈ C, c a = c' a := by
  intro a ha
  have h1 : ∑ i : C, (c i - c' i) • l i = 0 := by
    rw [Finset.sum_coe_sort C fun a => (c a - c' a) • l a]
    simp only [sub_smul]
    rw [Finset.sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (lam_indep hirr hC) (fun i => c i - c' i) h1 ⟨a, ha⟩)

/-- the wall roots of the chamber -/
theorem exists_wall (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} (hC : LocalFirst χ ρ A C) {a : V} (ha : a ∈ C) (haA : a ∉ A) :
    ∃ r ∈ positiveRoots cs, 0 < G r (l a) ∧ (∀ c ∈ C, c ≠ a → G r (l c) = 0) ∧ ∀ c ∈ A, G r (l c) = 0 := by
  obtain ⟨r, h1, h2, h3⟩ := first_dual hirr hρ hC ha haA
  exact ⟨r, h1, h2, h3, fun c hc => h3 c (hC.2.1 hc) fun e => haA (e ▸ hc)⟩

/-- coordinates of a point of the chamber -/
theorem exists_coef (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} (hC : LocalFirst χ ρ A C) {z : V}
    (hz : ∀ β ∈ positiveRoots cs, (∀ a ∈ A, G β (l a) = 0) → 0 ≤ G β z) :
    ∃ c : V → ℝ, z = ∑ a ∈ C, c a • l a ∧ ∀ a ∈ C, a ∉ A → 0 ≤ c a := by
  have h : z ∈ Submodule.span ℝ (Set.range fun b : C => l b) := by rw [HXP6JUAux.span_lpt_of_cluster (χ := χ) hirr hC.1]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
  have he : z = ∑ a ∈ C, (if h : a ∈ C then c ⟨a, h⟩ else 0) • l a := by
    rw [← hc, ← Finset.sum_coe_sort C]
    exact Finset.sum_congr rfl fun a _ => by rw [dite_eq_left a.2]
  refine ⟨_, he, fun a ha haA => ?_⟩
  obtain ⟨r, h1, h2, h3, h4⟩ := exists_wall hirr hρ hC ha haA
  have h5 := hz r h1 h4
  rw [he, form_sum, Finset.sum_eq_single a (fun b hb hba => by rw [h3 b hb hba, mul_zero]) (fun h => absurd ha h)] at h5
  exact nonneg_of_mul_nonneg_left h5 h2

/-- a letter order exists -/
theorem exists_order (χ : Bicolouring cs) : ∃ ρ : V → ℕ, IsLetterOrder χ ρ := by
  let e := (aPos cs).equivFin
  let ρ : V → ℕ := fun a => if h : a ∈ aPos cs then col χ a * (aPos cs).card + (e ⟨a, h⟩).val else 0
  have hρ : ∀ a (h : a ∈ aPos cs), ρ a = col χ a * (aPos cs).card + (e ⟨a, h⟩).val := fun a h => dite_eq_left h
  have hlt : ∀ a (ha : a ∈ aPos cs) b (hb : b ∈ aPos cs), col χ a < col χ b → ρ a < ρ b := fun a ha b hb h => by
    rw [hρ a ha, hρ b hb]
    have h1 : (col χ a + 1) * (aPos cs).card ≤ col χ b * (aPos cs).card := Nat.mul_le_mul_right _ h
    have h2 := (e ⟨a, ha⟩).isLt
    rw [add_mul, one_mul] at h1
    omega
  refine ⟨ρ, fun a ha b hb h => ?_, hlt⟩
  rcases lt_trichotomy (col χ a) (col χ b) with h1 | h1 | h1
  · exact absurd h (hlt a ha b hb h1).ne
  · have ha' : a ∈ aPos cs := ha
    have hb' : b ∈ aPos cs := hb
    rw [hρ a ha', hρ b hb', h1] at h
    exact congrArg Subtype.val (e.injective (Fin.ext (Nat.add_left_cancel h)))
  · exact absurd h (hlt b hb a ha h1).ne'

/-- a cluster is locally first when each earlier label that is compatible with the rest of the cluster is compatible with the label that it would replace -/
theorem localFirst_of (hirr : IsIrreducible M) {ρ : V → ℕ} (hρ : IsLetterOrder χ ρ) {A C : Finset V} (hC : C ∈ clusters χ) (hAC : A ⊆ C)
    (H : ∀ k ∈ C, k ∉ A → ∀ x ∈ aPos cs, (∀ c ∈ C, c ≠ k → Compat χ x c) → col χ x < col χ k → Compat χ k x) : LocalFirst χ ρ A C := by
  refine ⟨hC, hAC, fun k hk hkA x hx hcl hlt => ?_⟩
  have hxk : x ≠ k := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hxC := exch_notin hC hk hxk hcl
  obtain ⟨r, hr⟩ := ex_of hC hk hxC hcl
  have hCs := (F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have hDs := (F16.CpfApi.mem_gammaC_iff χ _).mp (HXP6S3Aux.mem_clusters_iff.mp hcl).1
  have hkP := hCs.1 hk
  rcases lt_or_eq_of_le (rho_col hρ hx hkP hlt.le) with h | h
  · refine hr.bad (H k hk hkA x hx (fun c hc hck => ?_) h)
    exact hDs.2 x (Finset.mem_insert_self _ _) c (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hck, hc⟩)) fun e => hxC (e ▸ hc)
  · exact hr.bad (compat_of_near hirr hkP hx hxk.symm h.ge (by omega))

/-- labels of one column have one weak sign under each positive root -/
theorem col_sign (hirr : IsIrreducible M) {β : V} (hβ : β ∈ positiveRoots cs) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : col χ a = col χ b)
    (h1 : 0 < G β (l a)) : 0 ≤ G β (l b) := by
  obtain ⟨y, -, -, -, hy⟩ := root_letter (χ := χ) hirr hβ
  by_contra hn
  have h2 := (hy a ha).1 h1
  have h3 := (hy b hb).2 (not_le.1 hn)
  omega

end Stab

end L85REAL

/-! # RealRow: the row `K(u, j)` at a real eigenvalue, `(h + 2) ∣ 2 j`

`sgn Q j = (-1)^(2j/(h+2))` is the eigenvalue. `T_pt`: the row map `R^j ∘ u` acts on the points as `sgn • u`. `exists_regular`: a
regular row exists at each such `j`. `exists_rank`: the order of time on the labels, with its exchange rule. -/

namespace L85REAL

open F1 F16 F18 F74 LAMPOLY
open HXT41 (levIdx)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the eigenvalue of the row `j` at a real place: `(-1)^(2j/(h+2))` -/
noncomputable def sgn (Q : CoxFactor) (j : ℕ) : ℝ := (-1) ^ (2 * j / (Q.chi.order + 2))

section Row

variable (Q : CoxFactor) (j : ℕ) (u : Q.G)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "G" => F16.CoxeterMatrix.geometricForm Q.M
local notation "T0" => ROTCM.rowT Q.chi (j, u)
local notation "Rj" => (Rphi Q.chi)^[j]
local notation "l" => P6V.lpt Q.chi

theorem sgn_sq : sgn Q j * sgn Q j = 1 := by unfold sgn; rw [← mul_pow]; norm_num

theorem sgn_or : sgn Q j = 1 ∨ sgn Q j = -1 := by
  have h := sgn_sq Q j
  have h1 : (sgn Q j - 1) * (sgn Q j + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h | h
  · left; linarith
  · right; linarith

variable {j}

/-- the row map acts on the points as `sgn • u` -/
theorem T_pt (hreal : (Q.chi.order + 2) ∣ 2 * j) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : (T0 v).pt = sgn Q j • σ u v.pt := by
  have hv' : act Q.cs u v ∈ verts (cpf Q.cs Q.chi) := HXRF.U01Aux.act_mem_verts_cpf Q u hv
  have hpt : (act Q.cs u v).pt = σ u v.pt := rfl
  show ((Rx Q.chi)^[j] (act Q.cs u v)).pt = _
  rw [F52.Shared.rx_iter_mod Q j hv', ← hpt]
  obtain ⟨L, hL⟩ : ∃ L, L = Q.chi.order + 2 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod j L
  have hlt := Nat.mod_lt j (show 0 < L by omega)
  unfold sgn
  rw [← hL] at hreal ⊢
  obtain ⟨m, hm⟩ := hreal
  have hdvd : L ∣ 2 * (j % L) := by
    rw [← hdm, mul_add] at hm
    exact (Nat.dvd_add_right (Dvd.intro (2 * (j / L)) (by ring) : L ∣ 2 * (L * (j / L)))).1 ⟨m, hm⟩
  obtain ⟨m', hm'⟩ := hdvd
  have hm2 : m' < 2 := by
    by_contra hc
    have : L * 2 ≤ L * m' := Nat.mul_le_mul_left _ (by omega)
    omega
  have hq : 2 * j / L = 2 * (j / L) + m' := by
    have : 2 * j = L * (2 * (j / L) + m') := by rw [mul_add, ← hm']; conv_lhs => rw [← hdm]
                                                ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  rw [hq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  interval_cases m'
  · have : j % L = 0 := by omega
    rw [this]; simp
  · have h2 : j % L = (Q.chi.order + 2) / 2 := by omega
    have heven : Even Q.chi.order := ⟨j % L - 1, by omega⟩
    rw [h2, HXRF.U01Aux.Rx_pow_half_succ Q heven hv', pow_one, neg_one_smul]
    exact HXRF.U01Aux.grp_longest_comp_dlin_opp Q _

/-- a vector that is positive on all simple roots, fixed by `-w₀` -/
theorem exists_rho : ∃ x : Q.B →₀ ℝ, (∀ i, 0 < G (simpleRoot i) x) ∧ σ (longest Q.cs Set.univ) x = -x := by
  classical
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have hx : ∀ i, G (simpleRoot i) (∑ k, ω k) = 1 := fun i => by
    rw [map_sum, Finset.sum_congr rfl fun k _ => hω k i]; simp
  have hsum : ∀ β : Q.B →₀ ℝ, G β (∑ k, ω k) = ∑ i, β i := fun β => by
    have h1 : β = ∑ i, β i • simpleRoot i := (Finsupp.univ_sum_single β).symm.trans (Finset.sum_congr rfl fun i _ => by simp [simpleRoot])
    conv_lhs => rw [h1]
    rw [D2P.comm, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, D2P.comm, hx, smul_eq_mul, mul_one]
  refine ⟨∑ k, ω k, fun i => by rw [hx]; exact one_pos, ?_⟩
  have h0 : ∀ x : Q.B →₀ ℝ, σ (longest Q.cs Set.univ) (Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) x) = -x := HXRF.U01Aux.grp_longest_comp_dlin_opp Q
  rw [← sub_eq_zero]
  refine D2P.self_zero Q.cs ?_
  have h1 : G (σ (longest Q.cs Set.univ) (∑ k, ω k) - -∑ k, ω k) = 0 := by
    refine LinearMap.ext fun y => ?_
    have h2 : G y (σ (longest Q.cs Set.univ) (∑ k, ω k)) = -∑ i, y i := by
      have h3 : y = -σ (longest Q.cs Set.univ) (Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) y) := by rw [h0, neg_neg]
      conv_lhs => rw [h3]
      rw [map_neg, LinearMap.neg_apply, D2P.iso, hsum, ← Equiv.sum_comp (HXRF.U01Aux.oppPerm Q)]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finsupp.mapDomain_apply_of_injective (HXRF.U01Aux.oppPerm Q).injective y i)
    rw [D2P.comm, map_sub, map_neg, h2, hsum, LinearMap.zero_apply]; ring
  rw [h1]; rfl

theorem exists_regular (hreal : (Q.chi.order + 2) ∣ 2 * j) : ∃ u0 : Q.G, RegularRow Q j u0 := by
  obtain ⟨x, hx, hw⟩ := exists_rho Q
  have hrow : ∀ u0 : Q.G, σ u0 x = sgn Q j • x → RegularRow Q j u0 := fun u0 h => by
    refine ⟨(x, 0), ?_, fun t ht hf => ?_⟩
    · rw [ROTCM.mem_rowFix]
      rintro _ rfl
      show ROTCM.rotL Q.B (2 * Real.pi * (j : ℝ) / ((Q.chi.order : ℝ) + 2)) (σ u0 x, σ u0 0) = _
      obtain ⟨m, hm⟩ := hreal
      have hth : 2 * Real.pi * (j : ℝ) / ((Q.chi.order : ℝ) + 2) = m * Real.pi := by
        have h1 : (2 : ℝ) * j = ((Q.chi.order : ℝ) + 2) * m := by exact_mod_cast hm
        have h2 : ((Q.chi.order : ℝ) + 2) ≠ 0 := by positivity
        rw [div_eq_iff h2]; linear_combination Real.pi * h1
      have hsg : sgn Q j = (-1) ^ m := by unfold sgn; rw [hm, Nat.mul_div_cancel_left _ (by omega)]
      rw [ROTCM.rotL_apply, hth, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, map_zero, h, ← hsg, smul_smul, sgn_sq]
      simp
    · have h1 : σ t x = x := congrArg Prod.fst hf
      have h2 : t = 1 := F73.Bridge.eq_one_of_mem_openChamber Q.cs hx fun i => by rw [h1]; exact hx i
      have h3 := ht.odd_length
      rw [h2, Q.cs.length_one] at h3
      exact absurd h3 (by decide)
  rcases sgn_or Q j with h | h
  · exact ⟨1, hrow 1 (by rw [h, one_smul]; exact F16.Glue.geometricRepresentation_one_apply Q.cs x)⟩
  · exact ⟨longest Q.cs Set.univ, hrow _ (by rw [h, neg_one_smul]; exact hw)⟩

/-- the time `τ` of an orbit, a one-to-one rank that follows it, and the exchange rule -/
theorem exists_rank (hreal : (Q.chi.order + 2) ∣ 2 * j) : ∃ τ rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ O, ∀ a ∈ O.1.val, τ O = levIdx Q.chi a) ∧
    (∀ a b, rk a = rk b → a = b) ∧ (∀ x y, τ x < τ y → rk x < rk y) ∧
    SlantClass.Exchange (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk := by
  classical
  obtain ⟨u0, hu0⟩ := exists_regular Q hreal
  have hG : IsComplex (gammaC Q.chi) := F16.CpfApi.gammaC_isComplex Q.cs Q.chi
  have hτ : ∀ O : {O // O ∈ verts (Lam Q.cs Q.chi j)}, ∃ t : ℕ, t ≤ Q.chi.order + 1 ∧ ∀ a ∈ O.1.val, t = levIdx Q.chi a := fun O => by
    have hO' := (mem_vert hG).1 O.2
    obtain ⟨h1, ⟨a, ha⟩, -, -⟩ := OrbitApi.mem_atoms_iff.1 hO'
    have hsub := ((F16.CpfApi.mem_gammaC_iff Q.chi _).1 h1).1
    refine ⟨levIdx Q.chi a, (HXT41.levIdx_spec Q.cs Q.irr Q.chi (hsub ha)).1, fun b hb => ?_⟩
    refine (atom_ind hG hO' (fun b => levIdx Q.chi b = levIdx Q.chi a) (fun b hb h => ?_) ha rfl b hb).symm
    have hb1 := HXT41.levIdx_spec Q.cs Q.irr Q.chi (hsub hb)
    obtain ⟨k, hk⟩ := hreal
    rw [L85PURE.lev_iter Q.cs Q.chi Q.irr j (hsub hb), hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact h
  choose τ hτb hτ using hτ
  let e := (Fintype.equivFin {O // O ∈ verts (Lam Q.cs Q.chi j)})
  let N := Fintype.card {O // O ∈ verts (Lam Q.cs Q.chi j)}
  let rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ := fun O => τ O * N + (e O).val
  have hlt : ∀ x y, τ x < τ y → rk x < rk y := fun x y hxy => by
    have h1 : (τ x + 1) * N ≤ τ y * N := Nat.mul_le_mul_right _ hxy
    have h2 := (e x).isLt
    have h3 : (τ x + 1) * N = τ x * N + N := by ring
    show τ x * N + (e x).val < τ y * N + (e y).val
    omega
  have hinj : ∀ a b, rk a = rk b → a = b := fun a b hab => by
    rcases lt_trichotomy (τ a) (τ b) with h1 | h1 | h1
    · exact absurd hab (hlt a b h1).ne
    · refine e.injective (Fin.ext ?_)
      have : τ a * N + (e a).val = τ b * N + (e b).val := hab
      rw [h1] at this; omega
    · exact absurd hab (hlt b a h1).ne'
  exact ⟨τ, rk, hτ, hinj, hlt, L85PURE.real_exchange Q j u0 hu0 hreal τ hτ 0 (by omega) rk hinj fun x y hxy => hlt x y (by
    have h1 := hτb x; have h2 := hτb y
    rwa [Nat.sub_zero, Nat.sub_zero, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy)⟩

end Row

end L85REAL

/-! # RealWin: faces of a real row, the base cluster, the covering and the sign lemma

`Eig Q j u` = the space `E = {x : sgn · u x = x}`. `mk q a` = the vertex over the label `a` with the point `q λ(a)`. `base_dom`: the cluster of the
base window is a chamber (`Dom`). `cov_core`: each point of `E` is a combination of the points of one invariant simplex over this cluster.
`perp`: a root orthogonal to the vector of an atom is orthogonal to each point of the atom. -/

namespace L85REAL

open F1 F16 F18 F74 LAMPOLY P6V
open HXT41 (levIdx)
open private compat_of_near from Library.Steps.P6dom

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Faces

variable (Q : CoxFactor)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "G" => F16.CoxeterMatrix.geometricForm Q.M
local notation "l" => P6V.lpt Q.chi

theorem clus_iff {C : Finset (Q.B →₀ ℝ)} : C ∈ clusters Q.chi ↔ F74.IsCluster Q.chi C := by
  rw [HXP6S3Aux.mem_clusters_iff]; exact Iff.rfl

/-- the vertex over the label `a` with the point `q λ(a)` -/
noncomputable def mk (q : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B := ⟨a, σ q (l a)⟩

theorem pt_l (q : Q.G) (a : Q.B →₀ ℝ) : σ q (xv Q.chi a) = σ (q * (Q.chi.prod false)⁻¹) (l a) := by
  unfold P6V.lpt; rw [D2P.mul_ap, D2P.inv_ap]

/-- a face lies over a cluster, with one group element for all its points -/
theorem face_form {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) : ∃ C ∈ clusters Q.chi, ∃ q : Q.G, ∀ x ∈ s, x.root ∈ C ∧ x.pt = σ q (l x.root) := by
  obtain ⟨p, hp, hsp⟩ := F74.Act.exists_facet_cpf Q.cs Q.chi hs
  obtain ⟨C, hC, w, rfl⟩ := (F74.Act.mem_facets_cpf_iff Q.cs Q.chi p).1 hp
  refine ⟨C, (clus_iff Q).2 hC, w * (Q.chi.prod false)⁻¹, fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hsp hx)
  exact ⟨ha, pt_l Q w a⟩

theorem mk_face {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ clusters Q.chi) (q : Q.G) {S : Finset (Q.B →₀ ℝ)} (hS : S ⊆ C) : S.image (mk Q q) ∈ cpf Q.cs Q.chi := by
  have h := (F74.Act.mem_facets_cpf_iff Q.cs Q.chi _).2 ⟨C, (clus_iff Q).1 hC, q * Q.chi.prod false, rfl⟩
  refine (cK0 Q).2 _ (Finset.mem_filter.1 h).1 _ ?_
  have e : (C.image fun a => (⟨a, σ (q * Q.chi.prod false) (xv Q.chi a)⟩ : CPFVtx Q.B)) = C.image (mk Q q) :=
    Finset.image_congr fun a _ => by unfold mk P6V.lpt; rw [D2P.mul_ap]
  rw [e]; exact Finset.image_subset_image hS

theorem ext_root {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) {x y : CPFVtx Q.B} (hx : x ∈ s) (hy : y ∈ s) (h : x.root = y.root) : x = y := by
  obtain ⟨C, -, q, hq⟩ := face_form Q hs
  have h1 := (hq x hx).2; have h2 := (hq y hy).2
  cases x; cases y; simp only at h h1 h2; subst h; rw [h1, h2]

theorem col_lev {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : col Q.chi a = levIdx Q.chi a := by
  classical
  obtain ⟨h1, h2⟩ := HXT41.levIdx_spec Q.cs Q.irr Q.chi ha
  have hle : col Q.chi a ≤ levIdx Q.chi a := Nat.sInf_le h2
  refine le_antisymm hle ?_
  have hm : a ∈ lev Q.chi (col Q.chi a) := Nat.sInf_mem (s := {i | a ∈ lev Q.chi i}) ⟨_, h2⟩
  have hex : ∃ i, i ≤ Q.chi.order + 1 ∧ a ∈ lev Q.chi i := ⟨_, h1, h2⟩
  have e : levIdx Q.chi a = Nat.find hex := by unfold HXT41.levIdx; rw [dite_eq_left hex]
  rw [e]; exact Nat.find_min' hex ⟨hle.trans h1, hm⟩

variable (j : ℕ) (u : Q.G)

local notation "T0" => ROTCM.rowT Q.chi (j, u)
local notation "Rj" => (Rphi Q.chi)^[j]

theorem Rx_face : ∀ (n : ℕ) (s : Finset (CPFVtx Q.B)), s ∈ cpf Q.cs Q.chi → s.image (Rx Q.chi)^[n] ∈ cpf Q.cs Q.chi := by
  intro n
  induction n with
  | zero => intro s hs; simpa using hs
  | succ n ih =>
    intro s hs
    obtain ⟨p, hp, hsp⟩ := F74.Act.exists_facet_cpf Q.cs Q.chi hs
    have h1 := (cK0 Q).2 _ (Finset.mem_filter.1 (ROTCM.facet_R Q hp)).1 _ (Finset.image_subset_image hsp)
    have h2 := ih _ h1
    rwa [Finset.image_image, ← Function.iterate_succ] at h2

theorem T_face {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) : s.image T0 ∈ cpf Q.cs Q.chi := by
  have h := Rx_face Q j _ (F16.CpfApi.act_mem_cpf Q.cs Q.chi s hs u)
  rwa [Finset.image_image] at h

theorem vert_of {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) {x : CPFVtx Q.B} (hx : x ∈ s) : x ∈ verts (cpf Q.cs Q.chi) := by
  have h := (cK0 Q).2 _ hs _ (Finset.singleton_subset_iff.2 hx)
  unfold F16.verts
  exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, h, Finset.mem_singleton_self x⟩, h⟩

variable {j}

/-- `C` is an invariant cluster, `A ⊆ C` invariant, `λ(C)` a chamber over `A`; the row map moves the points `g λ(a)`, `a ∈ A`, as the labels.
Then each point `p` with `sgn · u p = p` is a combination of the points `q λ(a)`, `a ∈ C`, with one `q` that agrees with `g` on `λ(A)`; the coefficients
are invariant and not negative outside `A`; and the row map moves the points with a nonzero coefficient as the labels. -/
theorem cov_core (hreal : (Q.chi.order + 2) ∣ 2 * j) {ρ : (Q.B →₀ ℝ) → ℕ} (hρ : D2INT.IsLetterOrder Q.chi ρ) {A C : Finset (Q.B →₀ ℝ)} (hC : D2P.LocalFirst Q.chi ρ A C)
    (hD : Dom Q.chi A C) (hRC : C.image Rj = C) (hRA : A.image Rj = A) {g : Q.G} (hg : ∀ a ∈ A, T0 (mk Q g a) = mk Q g (Rj a)) {p : Q.B →₀ ℝ} (hp : sgn Q j • σ u p = p) :
    ∃ (q : Q.G) (c : (Q.B →₀ ℝ) → ℝ), (∀ a ∈ A, σ q (l a) = σ g (l a)) ∧ p = ∑ a ∈ C, c a • σ q (l a) ∧ (∀ a ∈ C, a ∉ A → 0 ≤ c a) ∧
      (∀ a ∈ C, c (Rj a) = c a) ∧ ∀ a ∈ C, (a ∈ A ∨ c a ≠ 0) → T0 (mk Q q a) = mk Q q (Rj a) := by
  classical
  have hcc := hC.1
  have hAC := hC.2.1
  have hl : ∀ (w w' : Q.G) x, σ (w * w') x = σ w (σ w' x) := fun w w' x => D2P.mul_ap Q.cs w w' x
  have hinv : ∀ (w : Q.G) x, σ w (σ w⁻¹ x) = x := fun w x => by
    have := D2P.inv_ap Q.cs w⁻¹ x; rwa [inv_inv] at this
  -- the element that moves `g⁻¹ p` into the chamber
  obtain ⟨q', hq'A, hq'⟩ := exists_dom Q.irr hcc hD (σ g⁻¹ p)
  obtain ⟨c, hc, hc0⟩ := exists_coef Q.irr hρ hC hq'
  have hqA : ∀ a ∈ A, σ (g * q') (l a) = σ g (l a) := fun a ha => by rw [hl, hq'A a ha]
  have hpq : p = ∑ a ∈ C, c a • σ (g * q') (l a) := by
    have h1 : p = σ (g * q') (σ q'⁻¹ (σ g⁻¹ p)) := by rw [hl, hinv, hinv]
    conv_lhs => rw [h1]
    rw [hc, map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  -- the image of the facet
  have hF := mk_face Q hcc (g * q') (Finset.Subset.refl C)
  obtain ⟨C', -, q'', hq''⟩ := face_form Q (T_face Q j u hF)
  have hTm : ∀ a ∈ C, sgn Q j • σ u (σ (g * q') (l a)) = σ q'' (l (Rj a)) ∧ (T0 (mk Q (g * q') a)).root = Rj a := fun a ha => by
    have h1 := Finset.mem_image_of_mem (mk Q (g * q')) ha
    have h2 := (hq'' _ (Finset.mem_image_of_mem T0 h1)).2
    have h3 : (T0 (mk Q (g * q') a)).root = Rj a := T_root Q j u _
    rw [T_pt Q u hreal (vert_of Q hF h1), h3] at h2
    exact ⟨h2, h3⟩
  -- the coordinates of `p` in the image
  have hinjR : Set.InjOn Rj (C : Set (Q.B →₀ ℝ)) := Finset.injOn_of_card_image_eq (by rw [hRC])
  have hRm : ∀ a ∈ C, Rj a ∈ C := fun a ha => by
    have h := Finset.mem_image_of_mem Rj ha
    rwa [hRC] at h
  obtain ⟨c', hc'⟩ : ∃ c' : (Q.B →₀ ℝ) → ℝ, ∀ a ∈ C, c' (Rj a) = c a := by
    refine ⟨fun b => if h : ∃ a ∈ C, Rj a = b then c h.choose else 0, fun a ha => ?_⟩
    have h : ∃ a' ∈ C, Rj a' = Rj a := ⟨a, ha, rfl⟩
    show (if h : ∃ a' ∈ C, Rj a' = Rj a then c h.choose else 0) = _
    rw [dite_eq_left h, hinjR h.choose_spec.1 ha h.choose_spec.2]
  have hsumR : ∀ f : (Q.B →₀ ℝ) → (Q.B →₀ ℝ), ∑ b ∈ C, f b = ∑ a ∈ C, f (Rj a) := fun f => by
    conv_lhs => rw [← hRC]
    exact Finset.sum_image hinjR
  have hp2 : p = ∑ b ∈ C, c' b • σ q'' (l b) := by
    rw [hsumR fun b => c' b • σ q'' (l b)]
    conv_lhs => rw [← hp, hpq]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, smul_comm, (hTm a ha).1, hc' a ha]
  -- `q''` agrees with `g` on `A`
  have hq''A : ∀ b ∈ A, σ q'' (l b) = σ g (l b) := fun b hb => by
    rw [← hRA] at hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [← (hTm a (hAC ha)).1, hqA a ha]
    have h1 := congrArg CPFVtx.pt (hg a ha)
    rw [T_pt Q u hreal (vert_of Q (mk_face Q hcc g hAC) (Finset.mem_image_of_mem _ ha))] at h1
    exact h1
  -- the fundamental domain
  have hr := fd (χ := Q.chi) hD (c := c') (fun b hb hbA => by
      rw [← hRC] at hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      rw [hc' a ha]
      refine hc0 a ha fun haA => hbA ?_
      have h := Finset.mem_image_of_mem Rj haA
      rwa [hRA] at h) _ ((g * q')⁻¹ * q'') rfl (fun a ha => by rw [hl, hq''A a ha, ← hqA a ha]; exact D2P.inv_ap Q.cs _ _) (fun β hβ hβA => by
      have h1 : σ ((g * q')⁻¹ * q'') (∑ a ∈ C, c' a • l a) = σ q'⁻¹ (σ g⁻¹ p) := by
        rw [hl, map_sum, Finset.sum_congr rfl fun a _ => map_smul (σ q'') (c' a) (l a), ← hp2, mul_inv_rev, hl]
      rw [h1]; exact hq' β hβ hβA)
  have hr' : ∀ b ∈ C, (b ∈ A ∨ c' b ≠ 0) → σ q'' (l b) = σ (g * q') (l b) := fun b hb h => by
    have h1 := hr b hb h
    rw [hl] at h1
    have h2 := congrArg (σ (g * q')) h1
    rwa [hinv] at h2
  have hcc' : ∀ b ∈ C, c' b = c b := by
    refine coef_uniq (χ := Q.chi) Q.irr hcc ?_
    have h1 : σ (g * q') (∑ a ∈ C, c' a • l a) = σ (g * q') (∑ a ∈ C, c a • l a) := by
      rw [map_sum, map_sum]
      calc ∑ a ∈ C, σ (g * q') (c' a • l a) = ∑ b ∈ C, c' b • σ q'' (l b) := Finset.sum_congr rfl fun b hb => by
            rw [map_smul]
            by_cases h : c' b = 0
            · rw [h, zero_smul, zero_smul]
            · rw [hr' b hb (.inr h)]
        _ = ∑ a ∈ C, c a • σ (g * q') (l a) := by rw [← hp2]; exact hpq
        _ = _ := Finset.sum_congr rfl fun a _ => (map_smul _ _ _).symm
    have h2 := congrArg (σ (g * q')⁻¹) h1
    rwa [D2P.inv_ap, D2P.inv_ap] at h2
  have hcR : ∀ a ∈ C, c (Rj a) = c a := fun a ha => by rw [← hcc' _ (hRm a ha), hc' a ha]
  refine ⟨g * q', c, hqA, hpq, hc0, hcR, fun a ha h => ?_⟩
  have h1 : (T0 (mk Q (g * q') a)).pt = σ (g * q') (l (Rj a)) := by
    rw [T_pt Q u hreal (vert_of Q hF (Finset.mem_image_of_mem _ ha))]
    show sgn Q j • σ u (σ (g * q') (l a)) = _
    rw [(hTm a ha).1]
    refine hr' _ (hRm a ha) ?_
    rcases h with h | h
    · left; have h' := Finset.mem_image_of_mem Rj h; rwa [hRA] at h'
    · right; rw [hc' a ha]; exact h
  have h2 := (hTm a ha).2
  show _ = (⟨Rj a, σ (g * q') (l (Rj a))⟩ : CPFVtx Q.B)
  rw [← h1]
  conv_rhs => rw [← h2]

end Faces

section Base

variable (Q : CoxFactor) (j : ℕ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "G" => F16.CoxeterMatrix.geometricForm Q.M
local notation "l" => P6V.lpt Q.chi
local notation "Rj" => (Rphi Q.chi)^[j]

/-- the labels of the row: the vertices of `Lam(j)` -/
abbrev Lbl : Type := {O : AtomOf (Q.B →₀ ℝ) // O ∈ verts (Lam Q.cs Q.chi j)}

/-- two different labels are compatible: they lie in a common face of `Lam(j)` -/
abbrev cmp : Lbl Q j → Lbl Q j → Prop := fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j

/-- the union of the labels in `s` -/
noncomputable def uL (s : Finset (Lbl Q j)) : Finset (Q.B →₀ ℝ) := s.biUnion fun O => O.1.val

variable {Q j}

theorem mem_uL {s : Finset (Lbl Q j)} {a : Q.B →₀ ℝ} : a ∈ uL Q j s ↔ ∃ O ∈ s, a ∈ O.1.val := Finset.mem_biUnion

theorem uL_map (s : Finset (Lbl Q j)) : (s.map (Function.Embedding.subtype _)).biUnion AtomOf.val = uL Q j s := by
  ext a
  rw [mem_uL, Finset.mem_biUnion]
  constructor
  · rintro ⟨O, hO, ha⟩; obtain ⟨O', hO', rfl⟩ := Finset.mem_map.1 hO; exact ⟨O', hO', ha⟩
  · rintro ⟨O, hO, ha⟩; exact ⟨O.1, Finset.mem_map_of_mem _ hO, ha⟩

theorem lbl_atom (O : Lbl Q j) : O.1.val ∈ atoms (gammaC Q.chi) Rj := (mem_vert (cGa Q)).1 O.2

theorem lbl_gam (O : Lbl Q j) : O.1.val ∈ gammaC Q.chi := (OrbitApi.mem_atoms_iff.1 (lbl_atom O)).1

theorem lbl_pos (O : Lbl Q j) {a : Q.B →₀ ℝ} (ha : a ∈ O.1.val) : a ∈ aPos Q.cs := ((F16.CpfApi.mem_gammaC_iff Q.chi _).1 (lbl_gam O)).1 ha

theorem lbl_R (O : Lbl Q j) {a : Q.B →₀ ℝ} (ha : a ∈ O.1.val) : Rj a ∈ O.1.val :=
  OrbitApi.mem_of_image_eq (OrbitApi.mem_atoms_iff.1 (lbl_atom O)).2.2.1 ha

theorem lbl_eq {O O' : Lbl Q j} {a : Q.B →₀ ℝ} (h : a ∈ O.1.val) (h' : a ∈ O'.1.val) : O = O' :=
  Subtype.ext (atom_eq (cGa Q) (lbl_atom O) (lbl_atom O') h h')

theorem uL_R (s : Finset (Lbl Q j)) : (uL Q j s).image Rj = uL Q j s := by
  unfold uL
  rw [Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun O _ => (OrbitApi.mem_atoms_iff.1 (lbl_atom O)).2.2.1

theorem cmp_compat {x y : Lbl Q j} (h : cmp Q j x y) {a b : Q.B →₀ ℝ} (ha : a ∈ x.1.val) (hb : b ∈ y.1.val) : a ≠ b ∧ Compat Q.chi a b := by
  have hne : a ≠ b := fun e => h.1 (lbl_eq ha (e ▸ hb))
  refine ⟨hne, ((F16.CpfApi.mem_gammaC_iff Q.chi _).1 (mem_orb.1 h.2).2).2 a ?_ b ?_ hne⟩
  · exact Finset.mem_biUnion.2 ⟨x.1, by simp, ha⟩
  · exact Finset.mem_biUnion.2 ⟨y.1, by simp, hb⟩

theorem cmp_of {x y : Lbl Q j} (hne : x ≠ y) (h : ∀ a ∈ x.1.val, ∀ b ∈ y.1.val, Compat Q.chi a b ∧ Compat Q.chi b a) : cmp Q j x y := by
  have hG := F16.CpfApi.mem_gammaC_iff Q.chi
  refine ⟨hne, mem_orb.2 ⟨fun O hO => ?_, (hG _).2 ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩⟩⟩
  · rcases Finset.mem_insert.1 hO with rfl | hO
    · exact lbl_atom x
    · rw [Finset.mem_singleton.1 hO]; exact lbl_atom y
  · obtain ⟨O, hO, ha⟩ := Finset.mem_biUnion.1 ha
    rcases Finset.mem_insert.1 hO with rfl | hO
    · exact lbl_pos x ha
    · rw [Finset.mem_singleton.1 hO] at ha; exact lbl_pos y ha
  · obtain ⟨O, hO, ha⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨O', hO', hb⟩ := Finset.mem_biUnion.1 hb
    rcases Finset.mem_insert.1 hO with rfl | hO <;> rcases Finset.mem_insert.1 hO' with rfl | hO'
    · exact ((hG _).1 (lbl_gam x)).2 a ha b hb hab
    · rw [Finset.mem_singleton.1 hO'] at hb; exact (h a ha b hb).1
    · rw [Finset.mem_singleton.1 hO] at ha; exact (h b hb a ha).2
    · rw [Finset.mem_singleton.1 hO] at ha; rw [Finset.mem_singleton.1 hO'] at hb; exact ((hG _).1 (lbl_gam y)).2 a ha b hb hab

variable {τ rk : Lbl Q j → ℕ} (hτ : ∀ O, ∀ a ∈ O.1.val, τ O = levIdx Q.chi a)

include hτ in
theorem col_lbl {O : Lbl Q j} {a : Q.B →₀ ℝ} (ha : a ∈ O.1.val) : col Q.chi a = τ O := by rw [col_lev Q (lbl_pos O ha), hτ O a ha]

/-- each label lies in an orbit -/
theorem exists_lbl (hreal : (Q.chi.order + 2) ∣ 2 * j) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) : ∃ O : Lbl Q j, x ∈ O.1.val := by
  classical
  have hG := F16.CpfApi.mem_gammaC_iff Q.chi
  have hs : (aPos Q.cs).filter (fun y => levIdx Q.chi y = levIdx Q.chi x) ∈ gammaC Q.chi := (hG _).2 ⟨Finset.filter_subset _ _, fun a ha b hb hab => by
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha; obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
    have h1 : col Q.chi a = col Q.chi b := by rw [col_lev Q ha, col_lev Q hb, ha', hb']
    exact compat_of_near Q.irr ha hb hab h1.le (by omega)⟩
  have hlev : ∀ y ∈ aPos Q.cs, levIdx Q.chi (Rj y) = levIdx Q.chi y := fun y hy => by
    have hy1 := HXT41.levIdx_spec Q.cs Q.irr Q.chi hy
    obtain ⟨k, hk⟩ := hreal
    rw [L85PURE.lev_iter Q.cs Q.chi Q.irr j hy, hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hinv : ((aPos Q.cs).filter (fun y => levIdx Q.chi y = levIdx Q.chi x)).image Rj = (aPos Q.cs).filter (fun y => levIdx Q.chi y = levIdx Q.chi x) := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hz, hz'⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨R_mem Q.cs Q.chi Q.irr j hz, by rw [hlev z hz, hz']⟩
    · rw [Finset.card_image_of_injOn ((R_inj Q.cs Q.chi Q.irr j).mono fun y hy => (Finset.mem_filter.1 hy).1)]
  obtain ⟨S, h1, h2⟩ := ROTCM.exists_face (𝒯 := {Rj}) (cGa Q) hs (ROTCM.inv_singleton.2 hinv)
  rw [ROTCM.orbitS_singleton] at h1
  have hxS : x ∈ S.biUnion AtomOf.val := by rw [h2]; exact Finset.mem_filter.2 ⟨hx, rfl⟩
  obtain ⟨O, hO, hxO⟩ := Finset.mem_biUnion.1 hxS
  exact ⟨⟨O, (mem_vert (cGa Q)).2 ((mem_orb.1 h1).1 O hO)⟩, hxO⟩

include hτ in
/-- The base labels over a face complete it to one invariant cluster, and this cluster is locally first. -/
theorem base_dom (hreal : (Q.chi.order + 2) ∣ 2 * j) (hinj : ∀ a b, rk a = rk b → a = b) (hlt : ∀ x y, τ x < τ y → rk x < rk y)
    (hex : SlantClass.Exchange (cmp Q j) rk) {ρ : (Q.B →₀ ℝ) → ℕ} (hρ : D2INT.IsLetterOrder Q.chi ρ) {s : Finset (Lbl Q j)} (hs : SlantClass.Clique (cmp Q j) s) :
    ∃ D : Finset (Lbl Q j), Disjoint s D ∧ (∀ x, x ∈ SlantClass.flagBase (cmp Q j) rk s ↔ x ∈ D) ∧ D2P.LocalFirst Q.chi ρ (uL Q j s) (uL Q j (s ∪ D)) ∧
      Dom Q.chi (uL Q j s) (uL Q j (s ∪ D)) := by
  classical
  obtain ⟨u0, hu0⟩ := exists_regular Q hreal
  obtain ⟨D, h1, h2, h3⟩ := L85PURE.base_one_cluster Q j u0 hu0 rk hinj hex s hs
  have hC : uL Q j (s ∪ D) ∈ clusters Q.chi := by
    rw [clus_iff, ← uL_map]; exact (lam_full Q j u0 hu0 h3).1
  have hCg := (F16.CpfApi.mem_gammaC_iff Q.chi _).1 (HXP6S3Aux.mem_clusters_iff.1 hC).1
  have hsub : uL Q j s ⊆ uL Q j (s ∪ D) := Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left
  have hL44 : F44.LevelsL1 Q.chi := F44.levels_L1 Q
  have hLF : D2P.LocalFirst Q.chi ρ (uL Q j s) (uL Q j (s ∪ D)) := by
    refine localFirst_of Q.irr hρ hC hsub fun k hk hkA x hx hcx hlt' => ?_
    have hxk : x ≠ k := fun e => by rw [e] at hlt'; exact lt_irrefl _ hlt'
    by_cases hxC : x ∈ uL Q j (s ∪ D)
    · exact hCg.2 k hk x hxC hxk.symm
    obtain ⟨Ok, hOk, hkO⟩ := mem_uL.1 hk
    have hOkD : Ok ∈ D := (Finset.mem_union.1 hOk).resolve_left fun h => hkA (mem_uL.2 ⟨Ok, h, hkO⟩)
    obtain ⟨Ox, hxO⟩ := exists_lbl hreal hx
    have hOxs : Ox ∉ s ∪ D := fun h => hxC (mem_uL.2 ⟨Ox, h, hxO⟩)
    -- the orbit of `x` is compatible with each label of the face
    have hcomp : ∀ y ∈ Ox.1.val, ∀ a ∈ uL Q j s, Compat Q.chi y a ∧ Compat Q.chi a y := by
      refine atom_ind (cGa Q) (lbl_atom Ox) (fun y => ∀ a ∈ uL Q j s, Compat Q.chi y a ∧ Compat Q.chi a y) (fun y hy h a ha => ?_) hxO fun a ha => ?_
      · rw [← uL_R] at ha
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
        have hy' := lbl_pos Ox hy
        have ha'' : a' ∈ aPos Q.cs := hCg.1 (hsub ha')
        have key : ∀ (n : ℕ) (y a : Q.B →₀ ℝ), y ∈ aPos Q.cs → a ∈ aPos Q.cs → Compat Q.chi y a → Compat Q.chi ((Rphi Q.chi)^[n] y) ((Rphi Q.chi)^[n] a) := by
          intro n
          induction n with
          | zero => intro y a _ _ h; exact h
          | succ n ih =>
            intro y a hy ha h
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            exact ih _ _ (R_mem Q.cs Q.chi Q.irr 1 hy) (R_mem Q.cs Q.chi Q.irr 1 ha) ((F48.EdgeAux.compat_Rphi_iff Q.cs Q.chi hL44 hy ha).2 h)
        exact ⟨key j y a' hy' ha'' (h a' ha').1, key j a' y ha'' hy' (h a' ha').2⟩
      · have hak : a ≠ k := fun e => hkA (e ▸ ha)
        have h5 := hcx a (hsub ha) hak
        exact ⟨h5, (F44.Bridge.compat_symm Q.cs Q.irr Q.chi hx (hCg.1 (hsub ha)) fun e => hxC (e ▸ hsub ha)).1 h5⟩
    have hOxlk : Ox ∈ SlantClass.lkF (cmp Q j) s := ⟨fun h => hOxs (Finset.mem_union_left _ h), fun O hO =>
      cmp_of (fun e => hOxs (e ▸ Finset.mem_union_left _ hO)) fun a ha b hb => hcomp a ha b (mem_uL.2 ⟨O, hO, hb⟩)⟩
    have hrk : rk Ox < rk Ok := hlt _ _ (by rw [← col_lbl hτ hxO, ← col_lbl hτ hkO]; exact hlt')
    exact (cmp_compat (((h2 Ok).2 hOkD).2 Ox hOxlk hrk) hkO hxO).2
  exact ⟨D, h1, h2, hLF, fun β hβ hβA c hc => D2P.local_nonneg Q.irr hρ hLF hβ hβA c hc⟩

end Base

section Perp

variable (Q : CoxFactor) (j : ℕ) (u : Q.G)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "G" => F16.CoxeterMatrix.geometricForm Q.M
local notation "l" => P6V.lpt Q.chi

theorem root_move {β : Q.B →₀ ℝ} (h : β ∈ roots Q.cs) (w : Q.G) : σ w β ∈ roots Q.cs := by
  obtain ⟨w', i, rfl⟩ := h; exact ⟨w * w', i, D2P.mul_ap Q.cs w w' _⟩

theorem form_move (β : Q.B →₀ ℝ) (q : Q.G) (x : Q.B →₀ ℝ) : G β (σ q x) = G (σ q⁻¹ β) x := by
  rw [← D2P.iso Q.cs q⁻¹ β, D2P.inv_ap]

/-- a root that is orthogonal to the sum of the points `q λ(a)`, `a` in a set of labels of one column, is orthogonal to each of them -/
theorem perp {O : Finset (Q.B →₀ ℝ)} (hO : ∀ a ∈ O, a ∈ aPos Q.cs) (hcol : ∀ a ∈ O, ∀ b ∈ O, col Q.chi a = col Q.chi b) (q : Q.G) {β : Q.B →₀ ℝ} (hβ : β ∈ roots Q.cs)
    (h : G β (∑ a ∈ O, σ q (l a)) = 0) : ∀ a ∈ O, G β (σ q (l a)) = 0 := by
  have key : ∀ γ ∈ positiveRoots Q.cs, ∑ a ∈ O, G γ (l a) = 0 → ∀ a ∈ O, G γ (l a) = 0 := fun γ hγ h0 => by
    by_cases hp : ∃ a ∈ O, 0 < G γ (l a)
    · obtain ⟨a, ha, hpa⟩ := hp
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b hb => col_sign (χ := Q.chi) Q.irr hγ (hO a ha) (hO b hb) (hcol a ha b hb) hpa).1 h0
    · push Not at hp
      exact (Finset.sum_eq_zero_iff_of_nonpos hp).1 h0
  have h1 : ∑ a ∈ O, G (σ q⁻¹ β) (l a) = 0 := by
    rw [← h, map_sum]; exact Finset.sum_congr rfl fun a _ => (form_move Q β q _).symm
  intro a ha
  rw [form_move]
  rcases rdich (root_move Q hβ q⁻¹) with h2 | h2
  · exact key _ h2 h1 a ha
  · have h3 := key _ h2 (by simp only [map_neg, LinearMap.neg_apply, Finset.sum_neg_distrib]; rw [h1, neg_zero]) a ha
    rw [map_neg, LinearMap.neg_apply] at h3; exact neg_eq_zero.1 h3

end Perp

end L85REAL

/-! # RealSplit: each base window of a real row has a split fan without a blue ray

`Atm` = the atoms of the row (the vertices of `K(u, j)`), `vec A` = the sum of the points of the atom, `rowS` = the faces as sets of atoms, `lbA` = the label of an atom,
`Flat` = the flats of `E`: the subspaces that are cut out of `E` by reflecting hyperplanes. `real_split`: the split fan. `real_flats`: the row of each flat is pure and shellable. -/

namespace L85REAL

open F1 F16 F18 F74 LAMPOLY P6V
open HXT41 (levIdx)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Atoms

variable (Q : CoxFactor) (j : ℕ) (u : Q.G)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "G" => F16.CoxeterMatrix.geometricForm Q.M
local notation "l" => P6V.lpt Q.chi
local notation "T0" => ROTCM.rowT Q.chi (j, u)
local notation "Rj" => (Rphi Q.chi)^[j]

/-- the space `E` of the row: the points `x` with `sgn · u x = x` -/
noncomputable def Eig : Submodule ℝ (Q.B →₀ ℝ) := LinearMap.ker (sgn Q j • σ u - LinearMap.id)

/-- the atoms of the row: the vertices of `K(u, j)` -/
abbrev Atm : Type := {A : AtomOf (CPFVtx Q.B) // A ∈ verts (RotK Q j u)}

/-- the vector of an atom: the sum of its points -/
noncomputable def vec (A : AtomOf (CPFVtx Q.B)) : Q.B →₀ ℝ := ∑ x ∈ A.val, x.pt

/-- the faces of the row as sets of atoms -/
def rowS : Set (Finset (Atm Q j u)) := {s | s.map (Function.Embedding.subtype _) ∈ RotK Q j u}

/-- the union of a set of atoms -/
noncomputable def uA (s : Finset (Atm Q j u)) : Finset (CPFVtx Q.B) := s.biUnion fun A => A.1.val

variable {Q j u}

theorem mem_Eig {x : Q.B →₀ ℝ} : x ∈ Eig Q j u ↔ sgn Q j • σ u x = x := by
  unfold Eig; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl

theorem atm_atom (A : Atm Q j u) : A.1.val ∈ atoms (cpf Q.cs Q.chi) T0 := (mem_vert (cK0 Q)).1 A.2

theorem atm_cpf (A : Atm Q j u) : A.1.val ∈ cpf Q.cs Q.chi := (OrbitApi.mem_atoms_iff.1 (atm_atom A)).1

theorem atm_ne (A : Atm Q j u) : A.1.val.Nonempty := (OrbitApi.mem_atoms_iff.1 (atm_atom A)).2.1

theorem atm_im (A : Atm Q j u) : A.1.val.image T0 = A.1.val := (OrbitApi.mem_atoms_iff.1 (atm_atom A)).2.2.1

theorem atm_T (A : Atm Q j u) {x : CPFVtx Q.B} (hx : x ∈ A.1.val) : T0 x ∈ A.1.val := OrbitApi.mem_of_image_eq (atm_im A) hx

theorem atm_eq {A A' : Atm Q j u} {x : CPFVtx Q.B} (h : x ∈ A.1.val) (h' : x ∈ A'.1.val) : A = A' :=
  Subtype.ext (atom_eq (cK0 Q) (atm_atom A) (atm_atom A') h h')

/-- the label of an atom -/
noncomputable def lbA (A : Atm Q j u) : Lbl Q j := ⟨lab A.1, (mem_vert (cGa Q)).2 (lab_atom Q j u (atm_atom A))⟩

theorem mem_lbA {A : Atm Q j u} {a : Q.B →₀ ℝ} : a ∈ (lbA A).1.val ↔ ∃ x ∈ A.1.val, x.root = a := Finset.mem_image

theorem root_lbA {A : Atm Q j u} {x : CPFVtx Q.B} (h : x ∈ A.1.val) : x.root ∈ (lbA A).1.val := mem_lbA.2 ⟨x, h, rfl⟩

theorem mem_uA {s : Finset (Atm Q j u)} {x : CPFVtx Q.B} : x ∈ uA Q j u s ↔ ∃ A ∈ s, x ∈ A.1.val := Finset.mem_biUnion

theorem uA_map (s : Finset (Atm Q j u)) : (s.map (Function.Embedding.subtype _)).biUnion AtomOf.val = uA Q j u s := by
  ext a
  rw [mem_uA, Finset.mem_biUnion]
  constructor
  · rintro ⟨O, hO, ha⟩; obtain ⟨O', hO', rfl⟩ := Finset.mem_map.1 hO; exact ⟨O', hO', ha⟩
  · rintro ⟨O, hO, ha⟩; exact ⟨O.1, Finset.mem_map_of_mem _ hO, ha⟩

theorem mem_rowS {s : Finset (Atm Q j u)} : s ∈ rowS Q j u ↔ uA Q j u s ∈ cpf Q.cs Q.chi := by
  rw [← uA_map]
  refine ⟨fun h => (mem_orb.1 h).2, fun h => mem_orb.2 ⟨fun O hO => ?_, h⟩⟩
  obtain ⟨O', -, rfl⟩ := Finset.mem_map.1 hO; exact atm_atom O'

theorem rowS_down {s : Finset (Atm Q j u)} (hs : s ∈ rowS Q j u) {t : Finset (Atm Q j u)} (ht : t ⊆ s) : t ∈ rowS Q j u :=
  mem_rowS.2 ((cK0 Q).2 _ (mem_rowS.1 hs) _ (Finset.biUnion_subset_biUnion_of_subset_left _ ht))

theorem lbA_inj {s : Finset (Atm Q j u)} (hs : s ∈ rowS Q j u) {A B : Atm Q j u} (hA : A ∈ s) (hB : B ∈ s) (h : lbA A = lbA B) : A = B := by
  obtain ⟨x, hx⟩ := atm_ne A
  have h1 := root_lbA hx
  rw [h] at h1
  obtain ⟨y, hy, he⟩ := mem_lbA.1 h1
  have h2 := ext_root Q (mem_rowS.1 hs) (mem_uA.2 ⟨A, hA, hx⟩) (mem_uA.2 ⟨B, hB, hy⟩) he.symm
  exact atm_eq hx (h2 ▸ hy)

theorem mem_uL_im {s : Finset (Atm Q j u)} {a : Q.B →₀ ℝ} : a ∈ uL Q j (s.image lbA) ↔ ∃ x ∈ uA Q j u s, x.root = a := by
  rw [mem_uL]
  constructor
  · rintro ⟨O, hO, ha⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨x, hx, rfl⟩ := mem_lbA.1 ha
    exact ⟨x, mem_uA.2 ⟨A, hA, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨A, hA, hx⟩ := mem_uA.1 hx
    exact ⟨_, Finset.mem_image_of_mem _ hA, root_lbA hx⟩

theorem clique_im {s : Finset (Atm Q j u)} (hs : s ∈ rowS Q j u) : SlantClass.Clique (cmp Q j) (s.image lbA) := by
  intro x hx y hy hxy
  obtain ⟨C, hC, q, hq⟩ := face_form Q (mem_rowS.1 hs)
  have hCg := (F16.CpfApi.mem_gammaC_iff Q.chi _).1 (HXP6S3Aux.mem_clusters_iff.1 hC).1
  refine cmp_of hxy fun a ha b hb => ?_
  have hab : a ≠ b := fun e => hxy (lbl_eq ha (e ▸ hb))
  obtain ⟨x', hx', rfl⟩ := mem_uL_im.1 (mem_uL.2 ⟨x, hx, ha⟩)
  obtain ⟨y', hy', rfl⟩ := mem_uL_im.1 (mem_uL.2 ⟨y, hy, hb⟩)
  exact ⟨hCg.2 _ (hq x' hx').1 _ (hq y' hy').1 hab, hCg.2 _ (hq y' hy').1 _ (hq x' hx').1 hab.symm⟩

/-- the vector of an atom from its labels -/
theorem vec_form {A : Atm Q j u} {q : Q.G} (h : ∀ x ∈ A.1.val, x.pt = σ q (l x.root)) : vec Q A.1 = ∑ a ∈ (lbA A).1.val, σ q (l a) := by
  have e : (lbA A).1.val = A.1.val.image CPFVtx.root := rfl
  rw [e, Finset.sum_image fun x hx y hy he => ext_root Q (atm_cpf A) hx hy he]
  exact Finset.sum_congr rfl h

variable (hreal : (Q.chi.order + 2) ∣ 2 * j)

include hreal in
theorem vec_mem (A : Atm Q j u) : vec Q A.1 ∈ Eig Q j u := by
  rw [mem_Eig]
  unfold vec
  have hinj : Set.InjOn T0 (A.1.val : Set (CPFVtx Q.B)) := Finset.injOn_of_card_image_eq (by rw [atm_im])
  conv_rhs => rw [← atm_im A]
  rw [Finset.sum_image hinj, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x hx => (T_pt Q u hreal (vert_of Q (atm_cpf A) hx)).symm

/-- the vector of an atom as a point of `E` -/
noncomputable def vE (A : Atm Q j u) : Eig Q j u := ⟨vec Q A.1, vec_mem hreal A⟩

/-- the vectors of the atoms of a face are linearly independent -/
theorem vec_indep {s : Finset (Atm Q j u)} (hs : s ∈ rowS Q j u) : LinearIndependent ℝ fun A : s => vec Q A.1.1 := by
  classical
  obtain ⟨C, hC, q, hq⟩ := face_form Q (mem_rowS.1 hs)
  refine Fintype.linearIndependent_iff.2 fun f hf A => ?_
  let f' : Atm Q j u → ℝ := fun B => if h : B ∈ s then f ⟨B, h⟩ else 0
  have hf' : ∑ B ∈ s, f' B • vec Q B.1 = 0 := by
    rw [← Finset.sum_coe_sort s fun B => f' B • vec Q B.1]
    refine Eq.trans (Finset.sum_congr rfl fun B _ => ?_) hf
    show f' B.1 • vec Q B.1.1 = f B • vec Q B.1.1
    rw [show f' B.1 = f B from dite_eq_left B.2]
  let c : (Q.B →₀ ℝ) → ℝ := fun a => ∑ B ∈ s, if a ∈ (lbA B).1.val then f' B else 0
  have hsubC : ∀ B ∈ s, (lbA B).1.val ⊆ C := fun B hB a ha => by
    obtain ⟨x, hx, rfl⟩ := mem_lbA.1 ha; exact (hq x (mem_uA.2 ⟨B, hB, hx⟩)).1
  have h0 : ∑ a ∈ C, c a • l a = ∑ a ∈ C, (0 : ℝ) • l a := by
    have h1 : σ q (∑ a ∈ C, c a • l a) = 0 := by
      rw [← hf', map_sum]
      have h2 : ∀ a ∈ C, σ q (c a • l a) = ∑ B ∈ s, (if a ∈ (lbA B).1.val then f' B else 0) • σ q (l a) := fun a _ => by rw [map_smul, ← Finset.sum_smul]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [vec_form fun x hx => (hq x (mem_uA.2 ⟨B, hB, hx⟩)).2, Finset.smul_sum, ← Finset.sum_filter_add_sum_filter_not C fun a => a ∈ (lbA B).1.val]
      rw [Finset.sum_eq_zero (s := C.filter fun a => ¬ a ∈ (lbA B).1.val) fun a ha => by rw [ite_eq_right (Finset.mem_filter.1 ha).2, zero_smul], add_zero]
      have e : C.filter (fun a => a ∈ (lbA B).1.val) = (lbA B).1.val := by
        ext a; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsubC B hB h, h⟩⟩
      rw [e]
      exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]
    have h2 := congrArg (σ q⁻¹) h1
    rw [D2P.inv_ap, map_zero] at h2
    rw [h2]; simp
  obtain ⟨x, hx⟩ := atm_ne A.1
  have h1 := coef_uniq (χ := Q.chi) Q.irr hC h0 x.root (hsubC A.1 A.2 (root_lbA hx))
  have h2 : c x.root = f' A.1 := by
    show (∑ B ∈ s, if x.root ∈ (lbA B).1.val then f' B else 0) = _
    rw [Finset.sum_eq_single A.1 (fun B hB hne => ite_eq_right fun h => hne ?_) fun h => absurd A.2 h, ite_eq_left (root_lbA hx)]
    exact lbA_inj hs hB A.2 (lbl_eq h (root_lbA hx))
  rw [h2] at h1
  rw [← h1]
  show f A = if h : A.1 ∈ s then f ⟨A.1, h⟩ else 0
  rw [dite_eq_left A.2]

theorem vE_indep {s : Finset (Atm Q j u)} (hs : s ∈ rowS Q j u) : LinearIndependent ℝ fun A : s => vE hreal A.1 :=
  LinearIndependent.of_comp (Eig Q j u).subtype (vec_indep hs)

end Atoms

section Split

variable {Q : CoxFactor} {j : ℕ} {u : Q.G}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "G" => F16.CoxeterMatrix.geometricForm Q.M
local notation "l" => P6V.lpt Q.chi
local notation "T0" => ROTCM.rowT Q.chi (j, u)
local notation "Rj" => (Rphi Q.chi)^[j]

/-- the flats of `E`: a set of reflecting hyperplanes cuts them out of `E`. (No hyperplane gives `E`.) -/
def Flat (Q : CoxFactor) (j : ℕ) (u : Q.G) : Set (Submodule ℝ (Eig Q j u)) :=
  {X | ∃ Ψ : Set (Q.B →₀ ℝ), Ψ ⊆ roots Q.cs ∧ ∀ z, z ∈ X ↔ ∀ β ∈ Ψ, F16.CoxeterMatrix.geometricForm Q.M β z.1 = 0}

theorem posFin (Q : CoxFactor) : (positiveRoots Q.cs).Finite :=
  (Set.finite_range fun p : Q.G × Q.B => F16.CoxeterSystem.geometricRepresentation Q.cs p.1 (simpleRoot p.2)).subset fun β hβ => by
    obtain ⟨w, i, h⟩ := hβ.1; exact ⟨(w, i), h⟩

variable (hreal : (Q.chi.order + 2) ∣ 2 * j) {τ rk : Lbl Q j → ℕ} (hτ : ∀ O, ∀ a ∈ O.1.val, τ O = levIdx Q.chi a) (hinj : ∀ a b, rk a = rk b → a = b)
  (hlt : ∀ x y, τ x < τ y → rk x < rk y) (hex : SlantClass.Exchange (cmp Q j) rk)

include hτ hinj hlt hex in
/-- the fan of the arrangement of the mirrors that contain the vectors of `ρ`. No ray is blue. -/
theorem real_split {ρ : Finset (Atm Q j u)} (hρ : ρ ∈ rowS Q j u) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V),
      Nonempty (SlantClass.SplitFan (rowS Q j u) lbA (vE hreal) (Flat Q j u) ρ (SlantClass.flagBase (cmp Q j) rk (ρ.image lbA)) V) := by
  classical
  obtain ⟨o, ho⟩ := exists_order Q.chi
  obtain ⟨D, hdis, hB, hLF, hDom⟩ := base_dom hτ hreal hinj hlt hex ho (clique_im hρ)
  obtain ⟨A, hA⟩ : ∃ A, A = uL Q j (ρ.image lbA) := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C, C = uL Q j (ρ.image lbA ∪ D) := ⟨_, rfl⟩
  have hRA : A.image Rj = A := by rw [hA]; exact uL_R _
  have hRC : C.image Rj = C := by rw [hCd]; exact uL_R _
  rw [← hA, ← hCd] at hLF hDom
  have hcc := hLF.1
  have hAC := hLF.2.1
  have hmul : ∀ (w w' : Q.G) x, σ (w * w') x = σ w (σ w' x) := fun w w' x => D2P.mul_ap Q.cs w w' x
  have hinv : ∀ (w : Q.G) x, σ w (σ w⁻¹ x) = x := fun w x => by
    have := D2P.inv_ap Q.cs w⁻¹ x; rwa [inv_inv] at this
  -- the face `ρ`
  obtain ⟨C0, -, g, hg0⟩ := face_form Q (mem_rowS.1 hρ)
  have hAx : ∀ a ∈ A, ∃ x ∈ uA Q j u ρ, x.root = a := fun a ha => mem_uL_im.1 (hA ▸ ha)
  have hxA : ∀ x ∈ uA Q j u ρ, x.root ∈ A := fun x hx => by rw [hA]; exact mem_uL_im.2 ⟨x, hx, rfl⟩
  have hmkA : ∀ x ∈ uA Q j u ρ, x = mk Q g x.root := fun x hx => by
    have := (hg0 x hx).2
    cases x; simp only at this; rw [this]; rfl
  have hg : ∀ a ∈ A, T0 (mk Q g a) = mk Q g (Rj a) := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := hAx a ha
    rw [← hmkA x hx]
    obtain ⟨B, hB', hxB⟩ := mem_uA.1 hx
    rw [hmkA _ (mem_uA.2 ⟨B, hB', atm_T B hxB⟩), T_root]
  -- the labels of the window
  have hDC : ∀ O ∈ D, ∀ a ∈ O.1.val, a ∈ C ∧ a ∉ A := fun O hO a ha => by
    refine ⟨by rw [hCd]; exact mem_uL.2 ⟨O, Finset.mem_union_right _ hO, ha⟩, fun h => ?_⟩
    rw [hA] at h
    obtain ⟨O', hO', ha'⟩ := mem_uL.1 h
    exact Finset.disjoint_left.1 hdis hO' (lbl_eq ha' ha ▸ hO)
  have hwin : ∀ t ∈ SlantClass.win (rowS Q j u) lbA ρ (SlantClass.flagBase (cmp Q j) rk (ρ.image lbA)), ∃ q : Q.G, (∀ a ∈ A, σ q (l a) = σ g (l a)) ∧
      ∀ b ∈ t, lbA b ∈ D ∧ ∀ x ∈ b.1.val, x.pt = σ q (l x.root) := fun t ht => by
    obtain ⟨C2, -, q, hq⟩ := face_form Q (mem_rowS.1 ht.2.1)
    refine ⟨q, fun a ha => ?_, fun b hb => ⟨(hB _).1 (ht.2.2 b hb), fun x hx => (hq x (mem_uA.2 ⟨b, Finset.mem_union_left _ hb, hx⟩)).2⟩⟩
    obtain ⟨x, hx, rfl⟩ := hAx a ha
    obtain ⟨B, hB', hxB⟩ := mem_uA.1 hx
    rw [← (hg0 x hx).2, (hq x (mem_uA.2 ⟨B, Finset.mem_union_right _ hB', hxB⟩)).2]
  -- the roots orthogonal to the vectors of `ρ`
  let Φ : Finset (Q.B →₀ ℝ) := (posFin Q).toFinset.filter fun β => ∀ a ∈ ρ, G β (vec Q a.1) = 0
  have hΦ : ∀ β, β ∈ Φ ↔ β ∈ positiveRoots Q.cs ∧ ∀ a ∈ ρ, G β (vec Q a.1) = 0 := fun β => by simp [Φ]
  let φ : (Q.B →₀ ℝ) → Module.Dual ℝ (Eig Q j u) := fun β => (G β) ∘ₗ (Eig Q j u).subtype
  have hφ : ∀ β z, φ β z = G β z.1 := fun β z => rfl
  have hvec : ∀ a ∈ ρ, vec Q a.1 = ∑ b ∈ (lbA a).1.val, σ g (l b) := fun a ha => vec_form fun x hx => (hg0 x (mem_uA.2 ⟨a, ha, hx⟩)).2
  have hlA : ∀ a ∈ ρ, ∀ b ∈ (lbA a).1.val, b ∈ A := fun a ha b hb => by
    obtain ⟨x, hx, rfl⟩ := mem_lbA.1 hb; exact hxA x (mem_uA.2 ⟨a, ha, hx⟩)

  have hE1 : ∀ β ∈ roots Q.cs, (∀ a ∈ ρ, G β (vec Q a.1) = 0) → ∀ q : Q.G, (∀ a ∈ A, σ q (l a) = σ g (l a)) → ∀ a ∈ A, G (σ q⁻¹ β) (l a) = 0 := fun β hβ h q hq a ha => by
    obtain ⟨x, hx, rfl⟩ := hAx a ha
    obtain ⟨B, hB', hxB⟩ := mem_uA.1 hx
    have h1 := h B hB'
    rw [hvec B hB'] at h1
    have h2 := perp Q (O := (lbA B).1.val) (fun b hb => lbl_pos _ hb) (fun b hb b' hb' => by rw [col_lbl hτ hb, col_lbl hτ hb']) g hβ h1 _ (root_lbA hxB)
    rw [← form_move, hq _ ha]; exact h2

  have hE2 : ∀ γ ∈ positiveRoots Q.cs, (∀ a ∈ A, G γ (l a) = 0) → ∀ q : Q.G, (∀ a ∈ A, σ q (l a) = σ g (l a)) → σ q γ ∈ Φ ∨ -σ q γ ∈ Φ := fun γ hγ h q hq => by
    have h1 : ∀ a ∈ ρ, G (σ q γ) (vec Q a.1) = 0 := fun a ha => by
      rw [hvec a ha, map_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [← hq b (hlA a ha b hb), D2P.iso]; exact h b (hlA a ha b hb)
    rcases rdich (root_move Q hγ.1 q) with h2 | h2
    · exact .inl ((hΦ _).2 ⟨h2, h1⟩)
    · exact .inr ((hΦ _).2 ⟨h2, fun a ha => by rw [map_neg, LinearMap.neg_apply, h1 a ha, neg_zero]⟩)
  -- the value of a root of the group of the window on an atom
  have hval : ∀ (γ : Q.B →₀ ℝ) (q : Q.G) (b : Atm Q j u), (∀ x ∈ b.1.val, x.pt = σ q (l x.root)) → G (σ q γ) (vec Q b.1) = ∑ a ∈ (lbA b).1.val, G γ (l a) := fun γ q b hb => by
    rw [vec_form hb, map_sum]; exact Finset.sum_congr rfl fun a _ => D2P.iso Q.cs q γ (l a)
  refine arr_split (fun s hs t ht => rowS_down hs ht) lbA (vE hreal) (Flat Q j u) ρ _ Φ φ (fun β hβ a ha => ((hΦ β).1 hβ).2 a ha) (fun p => ?_) (fun S hS β hβ => ?_) (fun S hS a ha hcell => ?_) fun X hX hρX => ?_
  · -- the covering
    obtain ⟨q, c, hqA, hpc, hc0, hcR, hTq⟩ := cov_core Q u hreal ho hLF hDom hRC hRA hg (mem_Eig.1 p.2)
    let C1 : Finset (Q.B →₀ ℝ) := C.filter fun a => a ∈ A ∨ c a ≠ 0
    have hC1 : ∀ a, a ∈ C1 ↔ a ∈ C ∧ (a ∈ A ∨ c a ≠ 0) := fun a => Finset.mem_filter
    have hRm : ∀ a ∈ C, Rj a ∈ C := fun a ha => by
      have h := Finset.mem_image_of_mem Rj ha
      rwa [hRC] at h
    have hs := mk_face Q hcc q (Finset.filter_subset (fun a => a ∈ A ∨ c a ≠ 0) C)
    have hinjR : Set.InjOn Rj (C : Set (Q.B →₀ ℝ)) := Finset.injOn_of_card_image_eq (by rw [hRC])
    have hsT : (C1.image (mk Q q)).image T0 = C1.image (mk Q q) := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨ha1, ha2⟩ := (hC1 a).1 ha
        rw [hTq a ha1 ha2]
        refine Finset.mem_image_of_mem _ ((hC1 _).2 ⟨hRm a ha1, ha2.imp (fun h => ?_) fun h => ?_⟩)
        · have h' := Finset.mem_image_of_mem Rj h; rwa [hRA] at h'
        · rwa [hcR a ha1]
      · have hinjT : Set.InjOn T0 (C1.image (mk Q q) : Set (CPFVtx Q.B)) := fun x hx y hy he => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
          obtain ⟨ha1, ha2⟩ := (hC1 a).1 ha
          obtain ⟨hb1, hb2⟩ := (hC1 b).1 hb
          have h1 : T0 (mk Q q a) = T0 (mk Q q b) := he
          rw [hTq a ha1 ha2, hTq b hb1 hb2] at h1
          rw [hinjR ha1 hb1 (congrArg CPFVtx.root h1)]
        rw [Finset.card_image_of_injOn hinjT]
    obtain ⟨S', hS', hun⟩ := ex_un Q j u hs hsT
    obtain ⟨S, rfl⟩ := L85PURE.map_sub (L := fun A => A ∈ verts (RotK Q j u)) (C := S') fun O hO => (mem_vert (cK0 Q)).2 ((mem_orb.1 hS').1 O hO)
    have huS : uA Q j u S = C1.image (mk Q q) := by rw [← uA_map]; exact hun
    have hSK : S ∈ rowS Q j u := hS'
    have hSx : ∀ b ∈ S, ∀ x ∈ b.1.val, x.root ∈ C1 ∧ x = mk Q q x.root := fun b hb x hx => by
      have h1 : x ∈ C1.image (mk Q q) := huS ▸ mem_uA.2 ⟨b, hb, hx⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1; exact ⟨ha, rfl⟩
    have hρS : ρ ⊆ S := fun b hb => by
      obtain ⟨x, hx⟩ := atm_ne b
      have hxρ := mem_uA.2 ⟨b, hb, hx⟩
      have h1 : x ∈ uA Q j u S := by
        rw [huS]
        refine Finset.mem_image.2 ⟨x.root, (hC1 _).2 ⟨hAC (hxA x hxρ), .inl (hxA x hxρ)⟩, ?_⟩
        rw [hmkA x hxρ]
        exact congrArg (CPFVtx.mk x.root) (hqA _ (hxA x hxρ))
      obtain ⟨b', hb', hx'⟩ := mem_uA.1 h1
      rw [atm_eq hx hx']; exact hb'
    have hlD : ∀ b ∈ S, b ∉ ρ → lbA b ∈ D := fun b hb hbρ => by
      obtain ⟨x, hx⟩ := atm_ne b
      have h1 := ((hC1 _).1 (hSx b hb x hx).1).1
      rw [hCd] at h1
      obtain ⟨O, hO, hxO⟩ := mem_uL.1 h1
      rw [lbl_eq (root_lbA hx) hxO]
      refine (Finset.mem_union.1 hO).resolve_left fun h => hbρ ?_
      obtain ⟨b', hb', he⟩ := Finset.mem_image.1 h
      rw [lbA_inj hSK hb (hρS hb') (by rw [he]; exact lbl_eq (root_lbA hx) hxO)]; exact hb'
    have hk : ∀ b : Atm Q j u, ∃ k : ℝ, b ∈ S → ∀ a ∈ (lbA b).1.val, c a = k := fun b => by
      by_cases hb : b ∈ S
      · obtain ⟨x, hx⟩ := atm_ne b
        refine ⟨c x.root, fun _ => atom_ind (cGa Q) (lbl_atom (lbA b)) (fun a => c a = c x.root) (fun a ha h => ?_) (root_lbA hx) rfl⟩
        obtain ⟨y, hy, rfl⟩ := mem_lbA.1 ha
        rw [hcR _ ((hC1 _).1 (hSx b hb y hy).1).1]; exact h
      · exact ⟨0, fun h => absurd h hb⟩
    choose k hk using hk
    refine ⟨S \ ρ, ⟨Finset.sdiff_disjoint, ?_, fun b hb => (hB _).2 (hlD b (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2)⟩, k, fun b hb => ?_, ?_⟩
    · rw [Finset.sdiff_union_of_subset hρS]; exact hSK
    · obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.1 hb
      obtain ⟨x, hx⟩ := atm_ne b
      obtain ⟨h1, h2⟩ := hDC _ (hlD b hb1 hb2) _ (root_lbA hx)
      rw [← hk b hb1 _ (root_lbA hx)]
      exact lt_of_le_of_ne (hc0 _ h1 h2) (((hC1 _).1 (hSx b hb1 x hx).1).2.resolve_left h2).symm
    · have hsum : p = ∑ b ∈ S, k b • vE hreal b := by
        refine Subtype.ext ?_
        rw [Submodule.coe_sum]
        show p.1 = ∑ b ∈ S, k b • vec Q b.1
        have h1 : ∑ b ∈ S, k b • vec Q b.1 = ∑ x ∈ uA Q j u S, c x.root • x.pt := by
          unfold uA
          rw [Finset.sum_biUnion fun b hb b' hb' hne => Finset.disjoint_left.2 fun x hx hx' => hne (atm_eq hx hx')]
          refine Finset.sum_congr rfl fun b hb => ?_
          unfold vec
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun x hx => by rw [hk b hb _ (root_lbA hx)]
        rw [h1, huS, Finset.sum_image fun a _ b _ he => congrArg CPFVtx.root he, hpc]
        show _ = ∑ a ∈ C1, c a • σ q (l a)
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha ha' => ?_).symm
        have : c a = 0 := by
          by_contra h; exact ha' ((hC1 a).2 ⟨ha, .inr h⟩)
        rw [this, zero_smul]
      have hmem : ∑ b ∈ ρ, k b • vE hreal b ∈ Submodule.span ℝ (vE hreal '' (ρ : Set (Atm Q j u))) :=
        Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
      have h3 : ∀ x y : Eig Q j u, x + y - x = y := fun x y => add_sub_cancel_left x y
      rw [hsum, ← Finset.sum_sdiff hρS]
      exact (congrArg (· ∈ Submodule.span ℝ (vE hreal '' (ρ : Set (Atm Q j u)))) (h3 _ _)).mpr hmem
  · -- one sign
    obtain ⟨q, hqA, hq⟩ := hwin S hS
    obtain ⟨hβ1, hβ2⟩ := (hΦ β).1 hβ
    have h1 := hE1 β hβ1.1 hβ2 q hqA
    have hv : ∀ b ∈ S, φ β (vE hreal b) = ∑ a ∈ (lbA b).1.val, G (σ q⁻¹ β) (l a) := fun b hb => by
      rw [← hval _ q b (hq b hb).2, hinv]; rfl
    rcases rdich (root_move Q hβ1.1 q⁻¹) with h2 | h2
    · refine .inl fun b hb => ?_
      rw [hv b hb]; exact Finset.sum_nonneg fun a ha => hDom _ h2 h1 a (hDC _ (hq b hb).1 a ha).1
    · refine .inr fun b hb => ?_
      rw [hv b hb]
      refine Finset.sum_nonpos fun a ha => ?_
      have h3 := hDom _ h2 (fun a ha => by rw [map_neg, LinearMap.neg_apply, h1 a ha, neg_zero]) a (hDC _ (hq b hb).1 a ha).1
      rw [map_neg, LinearMap.neg_apply] at h3; linarith
  · -- the closed cell
    obtain ⟨q, hqA, hq⟩ := hwin S hS
    obtain ⟨qa, hqaA, hqa⟩ := hwin {a} ha
    obtain ⟨haD, hqa⟩ := hqa a (Finset.mem_singleton_self a)
    have hsumv : ∀ γ : Q.B →₀ ℝ, G (σ q γ) (∑ b ∈ S, vE hreal b : Eig Q j u).1 = ∑ b ∈ S, ∑ c ∈ (lbA b).1.val, G γ (l c) := fun γ => by
      rw [Submodule.coe_sum, map_sum]; exact Finset.sum_congr rfl fun b hb => hval γ q b (hq b hb).2
    have key : ∀ γ ∈ positiveRoots Q.cs, (∀ x ∈ A, G γ (l x) = 0) → 0 ≤ G (σ q γ) (vec Q a.1) ∧
        (∑ b ∈ S, ∑ c ∈ (lbA b).1.val, G γ (l c) = 0 → G (σ q γ) (vec Q a.1) = 0) := fun γ hγ hγA => by
      have h0 : 0 ≤ ∑ b ∈ S, ∑ c ∈ (lbA b).1.val, G γ (l c) :=
        Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun x hx => hDom γ hγ hγA x (hDC _ (hq b hb).1 x hx).1
      rcases hE2 γ hγ hγA q hqA with h | h
      · obtain ⟨h1, -, h3⟩ := hcell _ h
        rw [hφ, hφ, hsumv] at h1 h3
        refine ⟨?_, h3⟩
        rcases h0.lt_or_eq with h4 | h4
        · exact h1 h4
        · exact (h3 h4.symm).ge
      · obtain ⟨-, h2, h3⟩ := hcell _ h
        rw [hφ, hφ, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, hsumv] at h2 h3
        have h3' : ∑ b ∈ S, ∑ c ∈ (lbA b).1.val, G γ (l c) = 0 → G (σ q γ) (vec Q a.1) = 0 := fun h => neg_eq_zero.1 (h3 (by rw [h, neg_zero]))
        refine ⟨?_, h3'⟩
        rcases h0.lt_or_eq with h4 | h4
        · have := h2 (by linarith); have h5 : -(G (σ q γ) (vec Q a.1)) ≤ 0 := this; linarith
        · exact (h3' h4.symm).ge
    -- the atom `a` has the same points as the chamber of `S`
    have hsumC : ∑ x ∈ C, (if x ∈ (lbA a).1.val then (1 : ℝ) else 0) • l x = ∑ x ∈ (lbA a).1.val, l x := by
      rw [← Finset.sum_subset (fun x hx => (hDC _ haD x hx).1) fun x _ hx => by rw [ite_eq_right hx, zero_smul]]
      exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx, one_smul]
    have hfd := fd (χ := Q.chi) hDom (c := fun x => if x ∈ (lbA a).1.val then (1 : ℝ) else 0) (fun x _ _ => by split_ifs <;> norm_num) _ (q⁻¹ * qa) rfl
      (fun x hx => by rw [hmul, hqaA x hx, ← hqA x hx, D2P.inv_ap]) fun γ hγ hγA => by
        rw [hsumC, hmul, map_sum, ← vec_form hqa]
        rw [← D2P.iso Q.cs q γ, hinv]
        exact (key γ hγ hγA).1
    have hpts : ∀ x ∈ a.1.val, x.pt = σ q (l x.root) := fun x hx => by
      have h1 := hfd x.root (hDC _ haD _ (root_lbA hx)).1 (.inr (by rw [ite_eq_left (root_lbA hx)]; exact one_ne_zero))
      rw [hmul] at h1
      have h2 := congrArg (σ q) h1
      rw [hinv] at h2
      rw [hqa x hx, h2]
    obtain ⟨x0, hx0⟩ := atm_ne a
    obtain ⟨hx0C, hx0A⟩ := hDC _ haD _ (root_lbA hx0)
    by_contra haS
    have hno : ∀ b ∈ S, x0.root ∉ (lbA b).1.val := fun b hb h => by
      obtain ⟨y, hy, he⟩ := mem_lbA.1 h
      have h1 := (hq b hb).2 y hy
      have h2 := hpts x0 hx0
      have : y = x0 := by cases y; cases x0; simp only at he h1 h2; subst he; rw [h1, h2]
      exact haS (atm_eq (this ▸ hy) hx0 ▸ hb)
    obtain ⟨r, hr1, hr2, hr3, hr4⟩ := exists_wall Q.irr ho hLF hx0C hx0A
    have h1 := (key r hr1 hr4).2 (Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun x hx => hr3 x (hDC _ (hq b hb).1 x hx).1 fun e => hno b hb (e ▸ hx))
    rw [hval r q a hpts, Finset.sum_eq_single x0.root (fun x hx hne => hr3 x (hDC _ haD x hx).1 hne) fun h => absurd (root_lbA hx0) h] at h1
    exact absurd h1 hr2.ne'
  · -- the flats
    obtain ⟨Ψ, hΨ, hz⟩ := hX
    have hv0 : ∀ β ∈ Ψ, ∀ a ∈ ρ, G β (vec Q a.1) = 0 := fun β hβ a ha => (hz _).1 (hρX a ha) β hβ
    refine ⟨{β | β ∈ positiveRoots Q.cs ∧ (β ∈ Ψ ∨ -β ∈ Ψ)}, fun β hβ => (hΦ β).2 ⟨hβ.1, fun a ha => ?_⟩, fun z => (hz z).trans ⟨fun h β hβ => ?_, fun h β hβ => ?_⟩⟩
    · rcases hβ.2 with h | h
      · exact hv0 β h a ha
      · have := hv0 _ h a ha
        rw [map_neg, LinearMap.neg_apply] at this; exact neg_eq_zero.1 this
    · rw [hφ]
      rcases hβ.2 with h' | h'
      · exact h β h'
      · have := h _ h'
        rw [map_neg, LinearMap.neg_apply] at this; exact neg_eq_zero.1 this
    · rcases rdich (hΨ hβ) with h' | h'
      · exact h β ⟨h', .inl hβ⟩
      · have := h (-β) ⟨h', .inr (by rw [neg_neg]; exact hβ)⟩
        rw [hφ, map_neg, LinearMap.neg_apply] at this; exact neg_eq_zero.1 this

end Split

end L85REAL

/-! # RealMain: the rows and the flats at a real eigenvalue are pure and shellable -/

namespace L85REAL

open F1 F16 F18 F74 LAMPOLY P6V
open HXT41 (levIdx)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Transport

variable {α V : Type} [DecidableEq α] [LinearOrder V] {n : ℕ} {K : Set (Finset α)} {L : Finset (Finset V)}

/-- a pure shellable set of finite sets, moved along an injective map onto a complex -/
theorem move (f : α ↪ V) (hL : IsComplex L) (h1 : ∀ t ∈ K, t.map f ∈ L) (h2 : ∀ s ∈ L, ∃ t ∈ K, t.map f = s) (hp : SlantClass.PureN n K)
    (hs : SlantClass.Shellable n K) : IsPure L ∧ SHL.Shellable L ∧ dim L = (n : ℤ) - 1 := by
  classical
  have hle : ∀ s ∈ L, ∃ t ∈ K, s ⊆ t.map f ∧ t.card = n := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := h2 s hs
    obtain ⟨t', ht', hsub, hc⟩ := hp t ht
    exact ⟨t', ht', Finset.map_subset_map.2 hsub, hc⟩
  obtain ⟨t0, ht0, -, hc0⟩ := hle ∅ hL.1
  have hsup : L.sup Finset.card = n := by
    refine le_antisymm (Finset.sup_le fun s hs => ?_) ?_
    · obtain ⟨t, -, hsub, hc⟩ := hle s hs
      rw [← hc, ← Finset.card_map f]; exact Finset.card_le_card hsub
    · rw [← hc0, ← Finset.card_map f]; exact Finset.le_sup (f := Finset.card) (h1 t0 ht0)
  have hdim : dim L = (n : ℤ) - 1 := by unfold dim; rw [hsup]
  refine ⟨fun s hs => ?_, ?_, hdim⟩
  · obtain ⟨hsL, hmax⟩ := Finset.mem_filter.1 hs
    obtain ⟨t, ht, hsub, hc⟩ := hle s hsL
    rw [hmax _ (h1 t ht) hsub, Finset.card_map, hc, hdim]
  · obtain ⟨l, hnd, hmem, hsh⟩ := hs
    refine ⟨l.length, fun i => (l.getD i ∅).map f, ?_, fun S => ⟨fun hS => ?_, ?_⟩, fun i hi => ?_, fun i k hik hk => ?_⟩
    · exact List.length_pos_of_mem ((hmem t0).2 ⟨ht0, hc0⟩)
    · obtain ⟨t, ht, hsub, hc⟩ := hle S hS
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 ((hmem t).2 ⟨ht, hc⟩)
      refine ⟨i, hi, ?_⟩
      show S ⊆ (l.getD i ∅).map f
      rw [List.getD_eq_getElem _ _ hi, he]; exact hsub
    · rintro ⟨i, hi, hsub⟩
      change S ⊆ (l.getD i ∅).map f at hsub
      rw [List.getD_eq_getElem _ _ hi] at hsub
      exact hL.2 _ (h1 _ ((hmem _).1 (List.getElem_mem hi)).1) _ hsub
    · show (((l.getD i ∅).map f).card : ℤ) = _
      rw [List.getD_eq_getElem _ _ hi, Finset.card_map, ((hmem _).1 (List.getElem_mem hi)).2, hdim]; ring
    · have hi : i < l.length := hik.trans hk
      show (l.getD i ∅).map f ≠ (l.getD k ∅).map f ∧ ∃ m < k, (l.getD i ∅).map f ∩ (l.getD k ∅).map f ⊆ (l.getD m ∅).map f ∧
        ∃ x ∈ (l.getD k ∅).map f, (l.getD m ∅).map f ∩ (l.getD k ∅).map f = ((l.getD k ∅).map f).erase x
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
      refine ⟨fun h => ?_, ?_⟩
      · exact hik.ne ((hnd.getElem_inj_iff).1 (Finset.map_injective f h))
      · have hspl : l = l.take k ++ l[k] :: l.drop (k + 1) := by
          rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
        obtain ⟨H, hH, x, hx, h3, h4⟩ := hsh _ _ _ hspl l[i] (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩)
        obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.1 hH
        have hm1 : m < k := by omega
        have hm2 : m < l.length := by omega
        refine ⟨m, hm1, ?_, f x, Finset.mem_map_of_mem f hx, ?_⟩
        · rw [List.getD_eq_getElem _ _ hm2, ← Finset.map_inter]
          refine Finset.map_subset_map.2 (h3.trans ?_)
          rw [← h4]; exact Finset.inter_subset_left
        · rw [List.getD_eq_getElem _ _ hm2, ← Finset.map_inter, h4, Finset.map_erase]

end Transport

section Flats

variable {Q : CoxFactor} {j : ℕ} {u : Q.G}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "G" => F16.CoxeterMatrix.geometricForm Q.M
local notation "l" => P6V.lpt Q.chi
local notation "T0" => ROTCM.rowT Q.chi (j, u)

variable (hreal : (Q.chi.order + 2) ∣ 2 * j)

theorem rowS_labelled : SlantClass.Labelled (rowS Q j u) lbA (Fintype.card (Atm Q j u)) :=
  ⟨fun _ hs _ ht => rowS_down hs ht, fun _ hs _ hv _ hw h => lbA_inj hs hv hw h, fun s _ => Finset.card_le_univ s⟩

theorem rowS_empty : ∅ ∈ rowS Q j u := by
  have h0 : uA Q j u ∅ = ∅ := by unfold uA; exact Finset.biUnion_empty
  rw [mem_rowS, h0]; exact (cK0 Q).1

/-- one slant system of the row, with a split fan for each base window -/
theorem real_system : ∃ M : SlantClass.SlantSystem (rowS Q j u) lbA, ∀ ρ ∈ rowS Q j u, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V),
    Nonempty (SlantClass.SplitFan (rowS Q j u) lbA (vE hreal) (Flat Q j u) ρ (M.B (ρ.image lbA)) V) := by
  obtain ⟨τ, rk, hτ, hinj, hlt, hex⟩ := exists_rank Q hreal
  have hc : ∀ σ' ∈ SlantClass.Labs (rowS Q j u) lbA, SlantClass.Clique (cmp Q j) σ' := by
    rintro _ ⟨ρ, hρ, rfl⟩; exact clique_im hρ
  exact ⟨SlantClass.flagSystem (rowS Q j u) lbA hc hex, fun ρ hρ => real_split hreal hτ hinj hlt hex hρ⟩

/-- the faces of the row with all vectors in `X` -/
theorem real_flats {X : Submodule ℝ (Eig Q j u)} (hX : X ∈ Flat Q j u) :
    SlantClass.PureN (Module.finrank ℝ X) {s | s ∈ rowS Q j u ∧ ∀ a ∈ s, vE hreal a ∈ X} ∧
      SlantClass.Shellable (Module.finrank ℝ X) {s | s ∈ rowS Q j u ∧ ∀ a ∈ s, vE hreal a ∈ X} := by
  obtain ⟨M, hM⟩ := real_system (u := u) hreal
  have h := SlantClass.slant_split (𝕜 := ℝ) (E := Eig Q j u) (rowS_labelled (Q := Q) (j := j) (u := u)) rowS_empty M (vE hreal) (Flat Q j u) (fun s hs => vE_indep hreal hs) hM
  exact h X hX

/-- a reflection of `W` fixes a point if and only if its root is orthogonal to the point -/
theorem fix_iff {β : Q.B →₀ ℝ} (hβ : β ∈ roots Q.cs) (x : Q.B →₀ ℝ) : σ (F16.rootRefl Q.cs β) x = x ↔ G β x = 0 := by
  rw [F48.RootApi.rootRefl_apply Q.cs hβ]
  have hβ0 : β ≠ 0 := by
    rintro rfl
    obtain ⟨w, i, h⟩ := hβ
    have h1 := congrArg (σ w⁻¹) h
    rw [map_zero] at h1
    have h2 : (simpleRoot i : Q.B →₀ ℝ) = 0 := by rw [D2P.inv_ap] at h1; exact h1
    have h3 := congrArg (fun f : Q.B →₀ ℝ => f i) h2
    simp [simpleRoot] at h3
  constructor
  · intro h
    have h1 : (2 * G β x) • β = 0 := by rw [sub_eq_self] at h; exact h
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact absurd h2 hβ0
  · intro h; rw [h]; simp

variable (Q j u) in
/-- the part of `E` in a subspace `Y` of `V` -/
noncomputable def cut (Y : Submodule ℝ (Q.B →₀ ℝ)) : Submodule ℝ (Eig Q j u) := Y.comap (Eig Q j u).subtype

theorem cut_flat {D : Set Q.G} (hD : ∀ g ∈ D, Q.cs.IsReflection g) : cut Q j u (ROTCM.fixSet Q.cs D) ∈ Flat Q j u := by
  refine ⟨{β | β ∈ roots Q.cs ∧ F16.rootRefl Q.cs β ∈ D}, fun β h => h.1, fun z => ?_⟩
  show z.1 ∈ ROTCM.fixSet Q.cs D ↔ _
  rw [ROTCM.mem_fixSet]
  constructor
  · intro h β hβ; exact (fix_iff hβ.1 _).1 (h _ hβ.2)
  · intro h g hg
    obtain ⟨β, hβ, rfl⟩ := F48.RootApi.exists_root_of_isReflection Q.cs (hD g hg)
    exact (fix_iff hβ _).2 (h β ⟨hβ, hg⟩)

theorem cut_rank (Y : Submodule ℝ (Q.B →₀ ℝ)) : Module.finrank ℝ (cut Q j u Y) = Module.finrank ℝ ↥(Y ⊓ Eig Q j u) := by
  have h := (Submodule.equivMapOfInjective (Eig Q j u).subtype Subtype.val_injective (cut Q j u Y)).finrank_eq
  rw [h]
  unfold cut
  rw [Submodule.map_comap_subtype, inf_comm]

include hreal in
/-- the sum of the points of an atom lies in a flat exactly when each point does -/
theorem vec_flat {D : Set Q.G} (hD : ∀ g ∈ D, Q.cs.IsReflection g) (A : Atm Q j u) :
    vE hreal A ∈ cut Q j u (ROTCM.fixSet Q.cs D) ↔ ∀ x ∈ A.1.val, x.pt ∈ ROTCM.fixSet Q.cs D := by
  show vec Q A.1 ∈ ROTCM.fixSet Q.cs D ↔ _
  constructor
  · intro h x hx
    obtain ⟨τ, rk, hτ, -, -, -⟩ := exists_rank Q hreal
    rw [ROTCM.mem_fixSet] at h ⊢
    intro g hg
    obtain ⟨β, hβ, rfl⟩ := F48.RootApi.exists_root_of_isReflection Q.cs (hD g hg)
    have h1 := (fix_iff hβ _).1 (h _ hg)
    obtain ⟨C, -, q, hq⟩ := face_form Q (atm_cpf A)
    rw [vec_form fun y hy => (hq y hy).2] at h1
    have h2 := perp Q (O := (lbA A).1.val) (fun b hb => lbl_pos _ hb) (fun b hb b' hb' => by rw [col_lbl hτ hb, col_lbl hτ hb']) q hβ h1 _ (root_lbA hx)
    rw [(hq x hx).2]; exact (fix_iff hβ _).2 h2
  · intro h; exact Submodule.sum_mem _ h

theorem mem_on {Y : Submodule ℝ (Q.B →₀ ℝ)} {s : Finset (CPFVtx Q.B)} : s ∈ ROTCM.cpfOn Q.cs Q.chi Y ↔ s ∈ cpf Q.cs Q.chi ∧ ∀ v ∈ s, v.pt ∈ Y := by
  classical
  unfold ROTCM.cpfOn; exact Finset.mem_filter

theorem on_complex (Y : Submodule ℝ (Q.B →₀ ℝ)) : IsComplex (ROTCM.cpfOn Q.cs Q.chi Y) :=
  ⟨mem_on.2 ⟨(cK0 Q).1, fun v hv => absurd hv (Finset.notMem_empty v)⟩, fun _ hs _ ht =>
    mem_on.2 ⟨(cK0 Q).2 _ (mem_on.1 hs).1 _ ht, fun v hv => (mem_on.1 hs).2 v (ht hv)⟩⟩

theorem mem_atoms_on {Y : Submodule ℝ (Q.B →₀ ℝ)} {s : Finset (CPFVtx Q.B)} :
    s ∈ atoms (ROTCM.cpfOn Q.cs Q.chi Y) T0 ↔ s ∈ atoms (cpf Q.cs Q.chi) T0 ∧ ∀ v ∈ s, v.pt ∈ Y := by
  rw [OrbitApi.mem_atoms_iff, OrbitApi.mem_atoms_iff, mem_on]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨⟨h1, h3, h4, fun t ht hs => h5 t (mem_on.2 ⟨ht, fun v hv => h2 v (hs hv)⟩) hs⟩, h2⟩
  · rintro ⟨⟨h1, h3, h4, h5⟩, h2⟩
    exact ⟨⟨h1, h2⟩, h3, h4, fun t ht hs => h5 t (mem_on.1 ht).1 hs⟩

include hreal in

theorem row_flat {D : Set Q.G} (hD : ∀ g ∈ D, Q.cs.IsReflection g) :
    IsPure (orbitC (ROTCM.cpfOn Q.cs Q.chi (ROTCM.fixSet Q.cs D)) T0) ∧ SHL.Shellable (orbitC (ROTCM.cpfOn Q.cs Q.chi (ROTCM.fixSet Q.cs D)) T0) ∧
      dim (orbitC (ROTCM.cpfOn Q.cs Q.chi (ROTCM.fixSet Q.cs D)) T0) = (Module.finrank ℝ ↥(ROTCM.fixSet Q.cs D ⊓ Eig Q j u) : ℤ) - 1 := by
  classical
  obtain ⟨h1, h2⟩ := real_flats hreal (cut_flat (j := j) (u := u) hD)
  rw [cut_rank] at h1 h2
  refine move (Function.Embedding.subtype _) ?_ (fun t ht => ?_) (fun s hs => ?_) h1 h2
  · have hc := on_complex (Q := Q) (ROTCM.fixSet Q.cs D)
    refine ⟨mem_orb.2 ⟨fun O hO => absurd hO (Finset.notMem_empty O), by simpa using hc.1⟩, fun s hs t ht => ?_⟩
    obtain ⟨h1, h2⟩ := mem_orb.1 hs
    exact mem_orb.2 ⟨fun O hO => h1 O (ht hO), hc.2 _ h2 _ (Finset.biUnion_subset_biUnion_of_subset_left _ ht)⟩
  · obtain ⟨hK, hX⟩ := ht
    refine mem_orb.2 ⟨fun O hO => ?_, ?_⟩
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_map.1 hO
      exact mem_atoms_on.2 ⟨atm_atom A, (vec_flat hreal hD A).1 (hX A hA)⟩
    · rw [uA_map]
      refine mem_on.2 ⟨mem_rowS.1 hK, fun v hv => ?_⟩
      obtain ⟨A, hA, hv⟩ := mem_uA.1 hv
      exact (vec_flat hreal hD A).1 (hX A hA) v hv
  · obtain ⟨h3, h4⟩ := mem_orb.1 hs
    obtain ⟨t, rfl⟩ := L85PURE.map_sub (L := fun A => A ∈ verts (RotK Q j u)) (C := s) fun O hO => (mem_vert (cK0 Q)).2 (mem_atoms_on.1 (h3 O hO)).1
    refine ⟨t, ⟨mem_rowS.2 ?_, fun A hA => ?_⟩, rfl⟩
    · rw [← uA_map]; exact (mem_on.1 h4).1
    · exact (vec_flat hreal hD A).2 (mem_atoms_on.1 (h3 A.1 (Finset.mem_map_of_mem _ hA))).2

theorem fix_empty : ROTCM.fixSet Q.cs (∅ : Set Q.G) = ⊤ := by
  ext x; rw [ROTCM.mem_fixSet]; simp

theorem on_top : ROTCM.cpfOn Q.cs Q.chi (⊤ : Submodule ℝ (Q.B →₀ ℝ)) = cpf Q.cs Q.chi := by
  ext s; rw [mem_on]; simp

include hreal in
/-- THE ROW at a real eigenvalue is pure and shellable, of dimension `dim E - 1` -/
theorem row_real : IsPure (orbitC (cpf Q.cs Q.chi) T0) ∧ SHL.Shellable (orbitC (cpf Q.cs Q.chi) T0) ∧
    dim (orbitC (cpf Q.cs Q.chi) T0) = (Module.finrank ℝ (Eig Q j u) : ℤ) - 1 := by
  have h := row_flat (u := u) hreal (D := ∅) fun g hg => absurd hg (Set.notMem_empty g)
  rw [fix_empty, on_top, top_inf_eq] at h
  exact h

end Flats

section Delta

variable {Q : CoxFactor}

theorem rowT_one (v : CPFVtx Q.B) : ROTCM.rowT Q.chi (0, 1) v = v := F18.RkPiece.act_one_apply Q v

theorem atm_single (A : Atm Q 0 1) : ∃ v, A.1.val = {v} := by
  obtain ⟨v, hv⟩ := atm_ne A
  refine ⟨v, ((OrbitApi.mem_atoms_iff.1 (atm_atom A)).2.2.2 {v} ((cK0 Q).2 _ (atm_cpf A) _ (Finset.singleton_subset_iff.2 hv)) (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v) ?_).symm⟩
  rw [Finset.image_singleton, rowT_one]

theorem single_atom {v : CPFVtx Q.B} (hv : {v} ∈ cpf Q.cs Q.chi) : ({v} : Finset (CPFVtx Q.B)) ∈ atoms (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (0, 1)) :=
  OrbitApi.mem_atoms_iff.2 ⟨hv, Finset.singleton_nonempty v, by rw [Finset.image_singleton, rowT_one], fun t _ hs hn _ =>
    (Finset.Nonempty.subset_singleton_iff hn).1 hs⟩

theorem delta_flat {D : Set Q.G} (hD : ∀ g ∈ D, Q.cs.IsReflection g) :
    IsPure (ROTCM.cpfOn Q.cs Q.chi (ROTCM.fixSet Q.cs D)) ∧ SHL.Shellable (ROTCM.cpfOn Q.cs Q.chi (ROTCM.fixSet Q.cs D)) ∧
      dim (ROTCM.cpfOn Q.cs Q.chi (ROTCM.fixSet Q.cs D)) = (Module.finrank ℝ (ROTCM.fixSet Q.cs D) : ℤ) - 1 := by
  classical
  have hreal : (Q.chi.order + 2) ∣ 2 * 0 := by simp
  obtain ⟨h1, h2⟩ := real_flats hreal (cut_flat (j := 0) (u := 1) hD)
  have hE : Eig Q 0 1 = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [mem_Eig]
    have h1 : sgn Q 0 = 1 := by unfold sgn; simp
    rw [h1, one_smul, map_one]; rfl
  have hr : Module.finrank ℝ (cut Q 0 1 (ROTCM.fixSet Q.cs D)) = Module.finrank ℝ (ROTCM.fixSet Q.cs D) := by rw [cut_rank, hE, inf_top_eq]
  rw [hr] at h1 h2
  choose f hf using atm_single (Q := Q)
  have hinj : Function.Injective f := fun A B h => Subtype.ext (congrArg AtomOf.mk (by rw [hf A, hf B, h] : A.1.val = B.1.val))
  have hun : ∀ t : Finset (Atm Q 0 1), t.map ⟨f, hinj⟩ = uA Q 0 1 t := fun t => by
    ext v
    rw [mem_uA, Finset.mem_map]
    refine exists_congr fun A => and_congr_right fun _ => ?_
    rw [hf A, Finset.mem_singleton]; exact eq_comm
  refine move ⟨f, hinj⟩ (on_complex _) (fun t ht => ?_) (fun s hs => ?_) h1 h2
  · obtain ⟨hK, hX⟩ := ht
    rw [hun]
    refine mem_on.2 ⟨mem_rowS.1 hK, fun v hv => ?_⟩
    obtain ⟨A, hA, hv⟩ := mem_uA.1 hv
    exact (vec_flat hreal hD A).1 (hX A hA) v hv
  · obtain ⟨h3, h4⟩ := mem_on.1 hs
    have hat : ∀ v ∈ s, ({v} : Finset (CPFVtx Q.B)) ∈ atoms (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (0, 1)) := fun v hv =>
      single_atom ((cK0 Q).2 _ h3 _ (Finset.singleton_subset_iff.2 hv))
    let t : Finset (Atm Q 0 1) := Finset.univ.filter fun A => f A ∈ s
    have ht : uA Q 0 1 t = s := by
      rw [← hun]
      ext v
      rw [Finset.mem_map]
      constructor
      · rintro ⟨A, hA, rfl⟩; exact (Finset.mem_filter.1 hA).2
      · intro hv
        have h5 := hat v hv
        let A : Atm Q 0 1 := ⟨⟨{v}⟩, (mem_vert (cK0 Q)).2 h5⟩
        have h6 : f A = v := (Finset.singleton_injective (hf A)).symm
        exact ⟨A, Finset.mem_filter.2 ⟨Finset.mem_univ _, h6 ▸ hv⟩, h6⟩
    refine ⟨t, ⟨mem_rowS.2 (by rw [ht]; exact h3), fun A hA => (vec_flat hreal hD A).2 fun x hx => h4 x ?_⟩, by rw [hun, ht]⟩
    rw [← ht]; exact mem_uA.2 ⟨A, hA, hx⟩

end Delta

section Parity

/-- the exponent is a multiple of `(h + 2)/2` exactly when the eigenvalue `exp (2 π i k/(h + 2))` is real -/
theorem real_iff (h k : ℕ) : (Complex.exp (2 * Real.pi * Complex.I * k / ((h : ℂ) + 2))).im = 0 ↔ (h + 2) ∣ 2 * k := by
  have h2 : ((h : ℝ) + 2) ≠ 0 := by positivity
  have e : (2 * Real.pi * Complex.I * k / ((h : ℂ) + 2)) = ((2 * Real.pi * k / ((h : ℝ) + 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.exp_ofReal_mul_I_im, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [eq_div_iff h2] at hn
    have h3 : (n : ℝ) * ((h : ℝ) + 2) = 2 * k := mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hn)
    have h4 : (n : ℤ) * ((h : ℤ) + 2) = 2 * k := by exact_mod_cast h3
    have h5 : ((h + 2 : ℕ) : ℤ) ∣ ((2 * k : ℕ) : ℤ) := ⟨n, by push_cast; linarith⟩
    exact Int.natCast_dvd_natCast.1 h5
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h3 : (2 : ℝ) * k = ((h : ℝ) + 2) * m := by exact_mod_cast hm
    rw [eq_div_iff h2]; push_cast; linear_combination -Real.pi * h3

/-- if the longest element is `-1`, then `h` is even -/
theorem even_of_neg (Q : CoxFactor) (h : ∀ x, F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) x = -x) : Even Q.chi.order := by
  refine (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).1.2 fun i => ?_
  have h1 := HXRF.U01Aux.grp_longest_comp_dlin_opp Q (simpleRoot i)
  change F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) _ = _ at h1
  rw [h, neg_inj] at h1
  have h2 : HXRF.U01Aux.oppPerm Q i = i := by
    have h3 : Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) (simpleRoot i : Q.B →₀ ℝ) = simpleRoot i := h1
    unfold simpleRoot at h3
    rw [Finsupp.mapDomain_single] at h3
    exact Finsupp.single_left_injective one_ne_zero h3
  have h4 : F16.opp Q.cs Set.univ i = i := h2
  exact congrArg Q.chi.colour h4

end Parity

section Perm

theorem row_small (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) ≤ 5) : SHL.Shellable (L85Cyc.Rot Q j u) := by
  have h1 := (ROTCM.unitProof_ROTCM.1 Q j u).2.2
  refine UniA.unitProof_ROWDIM4.2.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi j u fun s hs => ?_
  have h2 : (s.card : ℤ) - 1 ≤ dim (orbitC (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u))) := by
    unfold dim
    have h3 : s.card ≤ (orbitC (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u))).sup Finset.card := Finset.le_sup (f := Finset.card) hs
    have h4 : (s.card : ℤ) ≤ ((orbitC (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u))).sup Finset.card : ℕ) := by exact_mod_cast h3
    linarith
  have h5 : (Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) : ℤ) ≤ 5 := by exact_mod_cast h
  have h6 : (s.card : ℤ) ≤ 2 := by omega
  exact_mod_cast h6

end Perm

end L85REAL

namespace L85REAL

open F1 F16 F18

attribute [local instance] F16.AtomOf.linearOrder F16.CPFVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem real_rows : REALROWS := fun Q j hj u D hD => by
  obtain ⟨h1, h2, h3⟩ := row_flat (u := u) hj hD
  exact ⟨h1, h2, HXSHCMAux.shellable_cm _ _ h2, h3⟩

theorem whole_rows (Q : CoxFactor) (j : ℕ) (hj : (Q.chi.order + 2) ∣ 2 * j) (u : Q.G) (ε : ℝ) (hε : (-1) ^ (2 * j / (Q.chi.order + 2)) = ε) :
    PureShellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[j] (act Q.cs u v)) ((Module.finrank ℝ (fixS Q ε u) : ℤ) - 1) := by
  subst hε
  obtain ⟨h1, h2, h3⟩ := row_real (u := u) hj
  exact ⟨h1, h2, HXSHCMAux.shellable_cm _ _ h2, h3⟩

theorem cor_a : COR913A := fun Q w => whole_rows Q 0 (by simp) w 1 (by simp)

theorem half_dvd {h : ℕ} (he : Even h) : 2 * ((h + 2) / 2) = h + 2 := by obtain ⟨m, rfl⟩ := he; omega

theorem cor_b : COR913B := fun Q he w =>
  whole_rows Q _ (by rw [half_dvd he]) w (-1) (by rw [half_dvd he, Nat.div_self (by omega), pow_one])

theorem cor_c : COR913C := fun Q k hk w => (whole_rows Q k ((real_iff _ _).1 hk) w _ rfl).2.1

theorem thm_a : THM96A := fun Q D hD => by
  obtain ⟨h1, h2, h3⟩ := delta_flat hD
  exact ⟨h1, h2, HXSHCMAux.shellable_cm _ _ h2, h3⟩

theorem perm_rest : PERMREST := by
  rw [PERMREST, L85Cyc.unitProof_L85CYC.2.1]
  constructor
  · intro h Q j hj _ u _; exact h Q j hj u
  · intro h Q j hj u
    by_cases h1 : (Q.chi.order + 2) ∣ 2 * j
    · exact (whole_rows Q j h1 u _ rfl).2.1
    · by_cases h2 : 6 ≤ Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)})
      · exact h Q j hj h1 u h2
      · exact row_small Q j u (by omega)

end L85REAL

theorem L85REAL.unitProof_L85REAL : L85REAL.UNIT_L85REAL :=
  ⟨L85REAL.cor_a, L85REAL.cor_b, L85REAL.cor_c, L85REAL.thm_a, fun Q u => (L85REAL.cor_a Q u).2.1, fun Q h => L85REAL.cor_b Q (L85REAL.even_of_neg Q h),
    L85REAL.real_rows, L85REAL.perm_rest⟩
