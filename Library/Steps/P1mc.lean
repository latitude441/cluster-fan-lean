/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1t64

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P1MC

open F1 F16 FUSS P1OF

/-- The product of `w a` over the labels `a` of `S` in increasing order. -/
noncomputable def wd {A G : Type} [Monoid G] (w : A → G) (ρ : A → ℕ) (S : Finset A) : G :=
  ((S.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b))).map w).prod

open Classical in
/-- The labels before `p`. -/
noncomputable def before {B : Type} (ρ : (B →₀ ℝ) × ℕ → ℕ) (S : Finset ((B →₀ ℝ) × ℕ)) (p : (B →₀ ℝ) × ℕ) :
    Finset ((B →₀ ℝ) × ℕ) :=
  S.filter fun a => ρ a < ρ p

/-- `ϑ_C(p) = u(C_{<p}) r_p u(C_{<p})⁻¹`. -/
noncomputable def thC {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (C : Finset ((B →₀ ℝ) × ℕ)) (p : (B →₀ ℝ) × ℕ) : W :=
  P1L61.uf cs ρ (before ρ C p) * rootRefl cs p.1 * (P1L61.uf cs ρ (before ρ C p))⁻¹

/-- The word `𝖰 = 𝖰_0 𝖰_1 ⋯ 𝖰_{mh+1}`: the half `𝖰_q` is the word of the `s_i`, `i ∈ I_q`, `I_q = K` (colour `false`) for `q` even and `I_q = J`
(colour `true`) for `q` odd.  `ι` matches the letters with the labels: it carries the labels of position `q` one to one onto `I_q`, so the `p`-th
letter, in the order `ρ` of the labels, is `s_{ι p}`. -/
def IsLetters {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (m : ℕ) (ι : (B →₀ ℝ) × ℕ → B) : Prop :=
  ∀ q ≤ m * χ.order + 1, Set.BijOn ι {p | p ∈ labelsM cs m ∧ pos χ m p = q} {i | χ.colour i = decide (q % 2 = 1)}

/-- The inversion reflection `ϱ_p = 𝗌_1 ⋯ 𝗌_{p-1} 𝗌_p 𝗌_{p-1} ⋯ 𝗌_1` of the letter `p`. -/
noncomputable def inv {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (ι : (B →₀ ℝ) × ℕ → B) (p : (B →₀ ℝ) × ℕ) : W :=
  wd (fun a => cs.simple (ι a)) ρ (before ρ (labelsM cs m) p) * cs.simple (ι p) *
    (wd (fun a => cs.simple (ι a)) ρ (before ρ (labelsM cs m) p))⁻¹

/-- `n` letters whose inversion reflections,
in increasing order, multiply to `γ⁻¹`. -/
def IsAssoFacet {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (ι : (B →₀ ℝ) × ℕ → B) (F : Finset ((B →₀ ℝ) × ℕ)) : Prop :=
  F ⊆ labelsM cs m ∧ F.card = Fintype.card B ∧ wd (inv cs m ρ ι) ρ F = (P1L61.gam χ)⁻¹

open Classical in
/-- The root configuration `r_𝖥(p) = (𝗌_1 ⋯ 𝗌_{p-1}` with the letters of `𝖥` omitted`)(α(𝗌_p))`. -/
noncomputable def rootConf {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (ι : (B →₀ ℝ) × ℕ → B) (F : Finset ((B →₀ ℝ) × ℕ)) (p : (B →₀ ℝ) × ℕ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (wd (fun a => cs.simple (ι a)) ρ (before ρ (labelsM cs m \ F) p)) (simpleRoot (ι p))

open Classical in
/-- **Lemmas 6.5, 6.6, 6.7 and 6.8 of the earlier paper on shellings, whole.** -/
def LEMMAS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      -- Lemma 6.6, first equivalence: `n` labels are an `m`-cluster if and only if `u(S) = γ`
      (∀ S ⊆ labelsM cs m, S.card = Fintype.card B → (IsCl χ m S ↔ P1L61.uf cs ρ S = P1L61.gam χ)) ∧
      -- Lemma 6.7
      (∀ C, IsCl χ m C → ∀ a ∈ C, ∀ p ∈ labelsM cs m, p ∉ C →
        (IsCl χ m (insert p (C.erase a)) ↔ thC cs ρ C p = thC cs ρ C a)) ∧
      (∀ C, IsCl χ m C → ∀ a ∈ C,
        P1T64.col χ m ρ C a = ((labelsM cs m).filter fun p => ρ p < ρ a ∧ p ∉ C ∧ thC cs ρ C p = thC cs ρ C a).card) ∧
      -- the letters of the word `𝖰` matched with the labels
      ∃ ι : (B →₀ ℝ) × ℕ → B, IsLetters χ m ι ∧
        -- Lemma 6.5: `ϱ_p = c_K r_p c_K`
        (∀ p ∈ labelsM cs m, inv cs m ρ ι p = χ.prod false * rootRefl cs p.1 * χ.prod false) ∧
        -- Lemma 6.6, second equivalence
        (∀ S ⊆ labelsM cs m, S.card = Fintype.card B → (P1L61.uf cs ρ S = P1L61.gam χ ↔ IsAssoFacet χ m ρ ι S)) ∧
        -- Lemma 6.8: the reflection in `r_𝖥(p)`, and the colour of `p ∈ 𝖥`, the number of the letters `j < p` outside `𝖥` with
        -- `r_𝖥(j) = ± r_𝖥(p)`
        (∀ C, IsCl χ m C →
          (∀ p ∈ labelsM cs m, rootRefl cs (rootConf cs m ρ ι C p) = χ.prod false * thC cs ρ C p * χ.prod false) ∧
          ∀ p ∈ C, ((labelsM cs m).filter fun j => ρ j < ρ p ∧ j ∉ C ∧
            (rootConf cs m ρ ι C j = rootConf cs m ρ ι C p ∨ rootConf cs m ρ ι C j = -rootConf cs m ρ ι C p)).card =
              P1T64.col χ m ρ C p)

/-- Lemmas 6.5 to 6.8 of the earlier paper on shellings. -/
def UNIT_P1MC : Prop := LEMMAS

end P1MC

namespace HXP1MCAux

open F1 F16 FUSS P1OF P1MC
open HXP1SEC2Aux (memf memi face_iff face_sub)
open HXP1T64Aux (sorted_unique ordList uf_split uf_insert_last uf_empty)
open HXP7FKBAux (mem_ins mem_er)
open private exit_E own exitRoot act adj lam_reflect twice from Library.Steps.P1l42
open private label_pos_zero pos_le_last wall_symm simple_lam_zero from Library.Steps.Propertyi

section Words

variable {A G : Type}

theorem mem_sd {d : DecidableEq A} {x : A} {s t : Finset A} : x ∈ @SDiff.sdiff (Finset A) (@Finset.instSDiff A d) s t ↔ x ∈ s ∧ x ∉ t :=
  Finset.mem_sdiff

theorem wd_congr [Monoid G] {w w' : A → G} {ρ : A → ℕ} {S : Finset A} (h : ∀ a ∈ S, w a = w' a) : wd w ρ S = wd w' ρ S := by
  unfold wd
  congr 1
  refine List.map_congr_left fun a ha => h a ?_
  exact Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp ha)

theorem wd_empty [Monoid G] {w : A → G} {ρ : A → ℕ} : wd w ρ ∅ = 1 := by
  unfold wd
  simp

theorem mem_before {B : Type} {ρ : (B →₀ ℝ) × ℕ → ℕ} {S : Finset ((B →₀ ℝ) × ℕ)} {p a : (B →₀ ℝ) × ℕ} :
    a ∈ before ρ S p ↔ a ∈ S ∧ ρ a < ρ p := by
  unfold before
  rw [memf]

/-- Concatenation: `S₁` before `S₂`. -/
theorem wd_append [Monoid G] {w : A → G} {ρ : A → ℕ} {S S₁ S₂ : Finset A} (hinj : Set.InjOn ρ (↑S : Set A))
    (hS : ∀ y, y ∈ S ↔ y ∈ S₁ ∨ y ∈ S₂) (hlt : ∀ a ∈ S₁, ∀ b ∈ S₂, ρ a < ρ b) : wd w ρ S = wd w ρ S₁ * wd w ρ S₂ := by
  obtain ⟨m0, o0⟩ := ordList S ρ hinj
  obtain ⟨m1, o1⟩ := ordList S₁ ρ (hinj.mono fun y hy => Finset.mem_coe.mpr ((hS y).mpr (Or.inl (Finset.mem_coe.mp hy))))
  obtain ⟨m2, o2⟩ := ordList S₂ ρ (hinj.mono fun y hy => Finset.mem_coe.mpr ((hS y).mpr (Or.inr (Finset.mem_coe.mp hy))))
  unfold wd
  rw [← List.prod_append, ← List.map_append]
  congr 2
  refine sorted_unique ρ o0 (List.pairwise_append.mpr ⟨o1, o2, fun a ha b hb => hlt a ((m1 a).mp ha) b ((m2 b).mp hb)⟩) fun a => ?_
  rw [m0, hS, List.mem_append, m1, m2]

theorem wd_single [Monoid G] {w : A → G} {ρ : A → ℕ} {x : A} {S : Finset A} (hS : ∀ y, y ∈ S ↔ y = x) : wd w ρ S = w x := by
  classical
  have : S = {x} := by
    ext y
    rw [hS, Finset.mem_singleton]
  subst this
  unfold wd
  simp

theorem wd_commute [Monoid G] {w : A → G} {ρ : A → ℕ} {S : Finset A} {g : G} (h : ∀ a ∈ S, Commute (w a) g) :
    Commute (wd w ρ S) g := by
  unfold wd
  refine Commute.list_prod_left _ _ fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  exact h a (Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp ha))

/-- Conjugation by an involution. -/
theorem wd_conj [Group G] {w : A → G} {ρ : A → ℕ} {S : Finset A} {k : G} (hk : k * k = 1) :
    wd (fun a => k * w a * k) ρ S = k * wd w ρ S * k := by
  unfold wd
  induction (S.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b))) with
  | nil => simp [hk]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    calc k * w a * k * (k * (l.map w).prod * k) = k * w a * (k * k) * (l.map w).prod * k := by group
      _ = _ := by rw [hk]; group

end Words

section Lab

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `u(S ∪ x) = ϑ_S(x) u(S)` for a label `x ∉ S`. -/
theorem uf_insert {ρ : (B →₀ ℝ) × ℕ → ℕ} {S T : Finset ((B →₀ ℝ) × ℕ)} {x : (B →₀ ℝ) × ℕ}
    (hT : ∀ y, y ∈ T ↔ y = x ∨ y ∈ S) (hx : x ∉ S) (hinj : Set.InjOn ρ (↑T : Set ((B →₀ ℝ) × ℕ))) :
    P1L61.uf cs ρ T = thC cs ρ S x * P1L61.uf cs ρ S := by
  classical
  let w : (B →₀ ℝ) × ℕ → W := fun a => rootRefl cs a.1
  let S₂ := S.filter fun a => ρ x < ρ a
  have hxT : x ∈ T := (hT x).mpr (Or.inl rfl)
  have hST : ∀ y ∈ S, y ∈ T := fun y hy => (hT y).mpr (Or.inr hy)
  have htri : ∀ y ∈ S, ρ y < ρ x ∨ ρ x < ρ y := fun y hy => by
    rcases lt_trichotomy (ρ y) (ρ x) with h | h | h
    · exact Or.inl h
    · exact (hx (hinj (Finset.mem_coe.mpr (hST y hy)) (Finset.mem_coe.mpr hxT) h ▸ hy)).elim
    · exact Or.inr h
  have hinjS : Set.InjOn ρ (↑S : Set ((B →₀ ℝ) × ℕ)) := hinj.mono fun y hy => Finset.mem_coe.mpr (hST y (Finset.mem_coe.mp hy))
  have e1 : wd w ρ S = wd w ρ (before ρ S x) * wd w ρ S₂ := by
    refine wd_append hinjS (fun y => ?_) fun a ha b hb => (mem_before.mp ha).2.trans (Finset.mem_filter.mp hb).2
    rw [mem_before, Finset.mem_filter]
    exact ⟨fun h => (htri y h).imp (fun h' => ⟨h, h'⟩) (fun h' => ⟨h, h'⟩), fun h => h.elim (fun h => h.1) (fun h => h.1)⟩
  have e2 : wd w ρ T = wd w ρ (insert x (before ρ S x)) * wd w ρ S₂ := by
    refine wd_append hinj (fun y => ?_) fun a ha b hb => ?_
    · rw [hT, Finset.mem_insert, mem_before, Finset.mem_filter]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · exact (htri y h).imp (fun h' => Or.inr ⟨h, h'⟩) (fun h' => ⟨h, h'⟩)
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr h.1
        · exact Or.inr h.1
    · have hb' := (Finset.mem_filter.mp hb).2
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hb'
      · exact (mem_before.mp ha).2.trans hb'
  have e3 : wd w ρ (insert x (before ρ S x)) = wd w ρ (before ρ S x) * w x := by
    rw [wd_append (S₁ := before ρ S x) (S₂ := {x}) (hinj.mono fun y hy => ?_) (fun y => ?_) fun a ha b hb => ?_]
    · rw [wd_single (x := x) fun y => Finset.mem_singleton]
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | h
      · exact Finset.mem_coe.mpr hxT
      · exact Finset.mem_coe.mpr (hST y (mem_before.mp h).1)
    · rw [Finset.mem_insert, Finset.mem_singleton, or_comm]
    · rw [Finset.mem_singleton] at hb
      exact hb ▸ (mem_before.mp ha).2
  change wd w ρ T = wd w ρ (before ρ S x) * w x * (wd w ρ (before ρ S x))⁻¹ * wd w ρ S
  rw [e2, e3, e1]
  group

/-! ### Lemma 6.7, from Lemma 6.6 -/

theorem thC_congr {ρ : (B →₀ ℝ) × ℕ → ℕ} {S T : Finset ((B →₀ ℝ) × ℕ)} {p : (B →₀ ℝ) × ℕ}
    (h : ∀ y, ρ y < ρ p → (y ∈ S ↔ y ∈ T)) : thC cs ρ S p = thC cs ρ T p := by
  have : before ρ S p = before ρ T p := by
    ext y
    rw [mem_before, mem_before]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(h y h2).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h y h2).mpr h1, h2⟩⟩
  unfold thC
  rw [this]

theorem refl_sq {m : ℕ} {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) : rootRefl cs a.1 * rootRefl cs a.1 = 1 :=
  F48.RootApi.rootRefl_mul_self cs (HXP1L24EAux.label_root cs ha)

/-- Two completions of a set `R` have the same `u` exactly when their `ϑ` in `R ∪ a` agree. -/
theorem exchange_iff {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} (hinj : Set.InjOn ρ ↑(labelsM cs m)) {C S : Finset ((B →₀ ℝ) × ℕ)}
    (hC : C ⊆ labelsM cs m) {a p : (B →₀ ℝ) × ℕ} (ha : a ∈ C) (hp : p ∈ labelsM cs m) (hpC : p ∉ C)
    (hS : ∀ y, y ∈ S ↔ y = p ∨ (y ∈ C ∧ y ≠ a)) :
    P1L61.uf cs ρ S = P1L61.uf cs ρ C ↔ thC cs ρ C p = thC cs ρ C a := by
  classical
  have hpa : p ≠ a := fun e => hpC (e ▸ ha)
  let R := C.erase a
  have hmR : ∀ y, y ∈ R ↔ y ∈ C ∧ y ≠ a := fun y => by rw [Finset.mem_erase, and_comm]
  have hRC : ∀ y ∈ R, y ∈ C := fun y hy => ((hmR y).mp hy).1
  have hpR : p ∉ R := fun h => hpC (hRC p h)
  have haR : a ∉ R := fun h => ((hmR a).mp h).2 rfl
  have hSl : ∀ y ∈ S, y ∈ labelsM cs m := fun y hy => ((hS y).mp hy).elim (fun h => h ▸ hp) fun h => hC h.1
  have e1 : P1L61.uf cs ρ S = thC cs ρ R p * P1L61.uf cs ρ R :=
    uf_insert (fun y => by rw [hS, hmR]) hpR (hinj.mono fun y hy => Finset.mem_coe.mpr (hSl y (Finset.mem_coe.mp hy)))
  have hCa : ∀ y, y ∈ C ↔ y = a ∨ y ∈ R := fun y => by
    rw [hmR]
    by_cases h : y = a
    · simp [h, ha]
    · simp [h]
  have e2 : P1L61.uf cs ρ C = thC cs ρ R a * P1L61.uf cs ρ R :=
    uf_insert hCa haR (hinj.mono fun y hy => Finset.mem_coe.mpr (hC (Finset.mem_coe.mp hy)))
  have ea : thC cs ρ C a = thC cs ρ R a := thC_congr fun y hy => by
    rw [hmR]
    exact ⟨fun h => ⟨h, fun e => (e ▸ hy).false⟩, fun h => h.1⟩
  rw [e1, e2, mul_left_inj, ea]
  rcases lt_trichotomy (ρ p) (ρ a) with h | h | h
  · have : thC cs ρ C p = thC cs ρ R p := thC_congr fun y hy => by
      rw [hmR]
      exact ⟨fun h' => ⟨h', fun e => by rw [e] at hy; omega⟩, fun h' => h'.1⟩
    rw [this]
  · exact (hpa (hinj (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr (hC ha)) h)).elim
  · -- `a` is before `p`
    have hb : P1L61.uf cs ρ (before ρ C p) = thC cs ρ R a * P1L61.uf cs ρ (before ρ R p) := by
      have h1 := uf_insert (cs := cs) (ρ := ρ) (S := before ρ R p) (T := before ρ C p) (x := a)
        (fun y => by
          rw [mem_before, mem_before, hCa]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h1, h2⟩
          · rintro (h1 | ⟨h1, h2⟩)
            · exact ⟨Or.inl h1, h1 ▸ h⟩
            · exact ⟨Or.inr h1, h2⟩)
        (fun h' => haR (mem_before.mp h').1)
        (hinj.mono fun y hy => Finset.mem_coe.mpr (hC (mem_before.mp (Finset.mem_coe.mp hy)).1))
      rw [h1]
      congr 1
      refine thC_congr fun y hy => ?_
      rw [mem_before]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', hy.trans h⟩⟩
    have ht : thC cs ρ R a * thC cs ρ R a = 1 := by
      unfold thC
      have := refl_sq (hC ha)
      calc _ = P1L61.uf cs ρ (before ρ R a) * (rootRefl cs a.1 * rootRefl cs a.1) * (P1L61.uf cs ρ (before ρ R a))⁻¹ := by group
        _ = 1 := by rw [this]; group
    have hpC' : thC cs ρ C p = thC cs ρ R a * thC cs ρ R p * (thC cs ρ R a)⁻¹ := by
      conv_lhs => unfold thC
      rw [hb]
      unfold thC
      group
    rw [hpC']
    constructor
    · intro e
      rw [e]
      group
    · intro e
      have h5 := congrArg (fun z => (thC cs ρ R a)⁻¹ * z * thC cs ρ R a) e
      simpa [mul_assoc] using h5

/-! ### Lemma 6.6: `u(S) = γ` makes the ordered pairing vanish -/

local notation "Gf" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => CoxeterSystem.geometricRepresentation cs

/-- The span of a list of vectors. -/
noncomputable def sp (l : List (B →₀ ℝ)) : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ {b | b ∈ l}

theorem span_insert_list (a : B →₀ ℝ) (t : List (B →₀ ℝ)) :
    sp (a :: t) = Submodule.span ℝ {a} ⊔ sp t := by
  unfold sp
  rw [← Submodule.span_union]
  congr 1
  ext x
  simp

/-- The independence of a list of vectors, one after the other. -/
def Ind : List (B →₀ ℝ) → Prop
  | [] => True
  | a :: t => a ∉ sp t ∧ Ind t

theorem finrank_one (a : B →₀ ℝ) : Module.finrank ℝ (Submodule.span ℝ {a}) ≤ 1 := by
  have h := finrank_span_finset_le_card (R := ℝ) ({a} : Finset (B →₀ ℝ))
  rw [Finset.card_singleton, Finset.coe_singleton] at h
  exact h

theorem finrank_le_length (l : List (B →₀ ℝ)) : Module.finrank ℝ (sp l) ≤ l.length := by
  induction l with
  | nil =>
    have : sp ([] : List (B →₀ ℝ)) = ⊥ := Submodule.span_eq_bot.mpr (by simp)
    rw [this]
    simp
  | cons a t ih =>
    rw [span_insert_list, List.length_cons]
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ {a}) (sp t)
    have h2 := finrank_one a
    omega

theorem ind_of_finrank (l : List (B →₀ ℝ)) : l.length ≤ Module.finrank ℝ (sp l) → Ind l := by
  induction l with
  | nil => intro _; trivial
  | cons a t ih =>
    intro h
    have hle := finrank_le_length t
    rw [List.length_cons] at h
    have hna : a ∉ sp t := by
      intro ha
      have : sp (a :: t) = sp t := by
        rw [span_insert_list, sup_eq_right, Submodule.span_singleton_le_iff_mem]
        exact ha
      rw [this] at h
      omega
    refine ⟨hna, ih ?_⟩
    rw [span_insert_list] at h
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ {a}) (sp t)
    have h2 := finrank_one a
    omega

/-- If `R` is the product of the reflections in an independent list of roots and `R⁻¹ v = v - b` with `b` in the list, then `v` is orthogonal to
every root before `b`. -/
theorem before_orth : ∀ (l : List (B →₀ ℝ)), (∀ x ∈ l, x ∈ roots cs) → Ind l → ∀ (v b : B →₀ ℝ),
    σ (CosetBridge.reflectWord cs l) (v - b) = v → ∀ l₁ l₂, l = l₁ ++ b :: l₂ → ∀ d ∈ l₁, Gf d v = 0 := by
  intro l
  induction l with
  | nil => intro _ _ v b _ l₁ l₂ h; simp at h
  | cons a t ih =>
    intro hroot hind v b hv l₁ l₂ hl d hd
    cases l₁ with
    | nil => simp at hd
    | cons a' l₁ =>
      obtain ⟨rfl, ht⟩ := List.cons.inj hl
      have ha := hroot a List.mem_cons_self
      have htr : ∀ x ∈ t, x ∈ roots cs := fun x hx => hroot x (List.mem_cons_of_mem _ hx)
      have hbt : b ∈ t := by rw [ht]; simp
      -- `R = r_a R'`, so `R' (v - b) = r_a v = v - 2 (a, v) a`
      have e1 : σ (CosetBridge.reflectWord cs t) (v - b) = v - (2 * Gf a v) • a := by
        have h : CosetBridge.reflectWord cs (a :: t) = rootRefl cs a * CosetBridge.reflectWord cs t := rfl
        rw [h, HXP1SEC2Aux.act_mul] at hv
        have h2 := congrArg (σ (rootRefl cs a)) hv
        rw [← HXP1SEC2Aux.act_mul, F48.RootApi.rootRefl_mul_self cs ha, F48.RootApi.rootRefl_apply cs ha] at h2
        rw [← h2]
        exact (F9.Glue.geometricRepresentation_one_apply cs _).symm
      have h3 := CosetBridge.word_displacement (cs := cs) t htr (v - b)
      have h3' : (v - (2 * Gf a v) • a) - (v - b) ∈ sp t := by
        have := h3
        change σ (CosetBridge.reflectWord cs t) (v - b) - (v - b) ∈ _ at this
        rwa [e1] at this
      have hb : b ∈ sp t := Submodule.subset_span hbt
      have h4 : (2 * Gf a v) • a ∈ sp t := by
        have := Submodule.sub_mem _ hb h3'
        have e : b - ((v - (2 * Gf a v) • a) - (v - b)) = (2 * Gf a v) • a := by abel
        rwa [e] at this
      have h0 : Gf a v = 0 := by
        by_contra hne
        apply hind.1
        have := Submodule.smul_mem _ (2 * Gf a v)⁻¹ h4
        rwa [smul_smul, inv_mul_cancel₀ (by simpa using hne), one_smul] at this
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h0
      · rw [h0, mul_zero, zero_smul, sub_zero] at e1
        exact ih htr hind.2 v b e1 l₁ l₂ ht d hd

theorem gam_fix {χ : Bicolouring cs} (v : B →₀ ℝ) (h : σ (P1L61.gam χ) v = v) : v = 0 := by
  apply F9.lemma0_fix cs (HXP1SEC2Aux.flip9 χ) v
  change σ ((HXP1SEC2Aux.flip9 χ).prod true * (HXP1SEC2Aux.flip9 χ).prod false) v = v
  rw [HXP1SEC2Aux.flip9_prod, HXP1SEC2Aux.flip9_prod]
  exact h

/-- The ordered pairing of `n` labels with `u(S) = γ`. -/
theorem pairing_of_product (χ : Bicolouring cs) {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} (hinj : Set.InjOn ρ ↑(labelsM cs m))
    {S : Finset ((B →₀ ℝ) × ℕ)} (hS : S ⊆ labelsM cs m) (hn : S.card = Fintype.card B) (hu : P1L61.uf cs ρ S = P1L61.gam χ)
    {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : ρ a < ρ b) : P1L42.E χ a.1 b.1 = 0 := by
  classical
  have hinjS : Set.InjOn ρ (↑S : Set ((B →₀ ℝ) × ℕ)) := hinj.mono fun y hy => Finset.mem_coe.mpr (hS (Finset.mem_coe.mp hy))
  obtain ⟨hmem, hord⟩ := ordList S ρ hinjS
  set L := S.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b)) with hL
  let l := L.map Prod.fst
  have hroot : ∀ x ∈ l, x ∈ roots cs := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact HXP1L24EAux.label_root cs (hS ((hmem c).mp hc))
  have hw : CosetBridge.reflectWord cs l = P1L61.gam χ := by
    rw [← hu]
    unfold CosetBridge.reflectWord P1L61.uf
    rw [List.map_map]
    rfl
  -- the roots span `V`
  have htop : sp l = ⊤ := by
    have hsurj : Function.Surjective (σ (P1L61.gam χ) - LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) := by
      apply LinearMap.injective_iff_surjective.mp
      intro x y hxy
      have : σ (P1L61.gam χ) (x - y) = x - y := by
        simp only [LinearMap.sub_apply, LinearMap.id_apply] at hxy
        rw [map_sub]
        have := sub_eq_sub_iff_add_eq_add.mp hxy
        rw [sub_eq_sub_iff_add_eq_add, this]
        abel
      exact sub_eq_zero.mp (gam_fix (χ := χ) _ this)
    rw [eq_top_iff]
    intro v _
    obtain ⟨y, rfl⟩ := hsurj v
    have h := CosetBridge.word_displacement (cs := cs) l hroot y
    rw [hw] at h
    exact h
  have hlen : l.length = Fintype.card B := by
    rw [← hn]
    simp [l, hL, List.length_mergeSort]
  have hind : Ind l := by
    apply ind_of_finrank
    rw [htop, finrank_top, Module.finrank_finsupp_self, hlen]
  -- the position of `b`
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem ((hmem b).mpr hb)
  have haL : a ∈ L₁ := by
    have := (hmem a).mpr ha
    rw [hsplit, List.mem_append, List.mem_cons] at this
    rcases this with h | rfl | h
    · exact h
    · exact (lt_irrefl _ hab).elim
    · rw [hsplit] at hord
      have h2 := (List.pairwise_append.mp hord).2.1
      exact (lt_asymm hab ((List.pairwise_cons.mp h2).1 a h)).elim
  -- `γ (x(b) - b) = x(b)`
  have hx : σ (CosetBridge.reflectWord cs l) (P1L61.xv χ b - b.1) = P1L61.xv χ b := by
    rw [hw]
    -- `x(b) - b = c_J λ(b)` and `γ c_J λ(b) = c_K λ(b)`
    have h1 : P1L61.xv χ b - b.1 = σ (χ.prod true) (lamL χ b) := by
      have h := HXP1L61Aux.colour_difference cs χ b.1
      change σ (χ.prod false) (TWU.lamV χ b.1) - σ (χ.prod true) (TWU.lamV χ b.1) = b.1 at h
      change σ (χ.prod false) (TWU.lamV χ b.1) - b.1 = σ (χ.prod true) (TWU.lamV χ b.1)
      exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
    rw [h1]
    unfold P1L61.gam
    rw [HXP1SEC2Aux.act_mul, HXP1SEC2Aux.act_prod_sq]
    rfl
  exact before_orth l hroot hind (P1L61.xv χ b) b.1 hx (L₁.map Prod.fst) (L₂.map Prod.fst)
    (by simp only [l, hsplit, List.map_append, List.map_cons]) a.1 (List.mem_map.mpr ⟨a, haL, rfl⟩)

/-! ### The sign of the pairing against the order of the slices -/

theorem E_step (χ : Bicolouring cs) (x y : B →₀ ℝ) :
    P1L42.E (P1T51B.swapC χ) (σ (χ.prod true) x) (σ (χ.prod true) y) = P1L42.E χ x y := by
  have h1 : ((P1T51B.swapC χ).prod false) = χ.prod true := HXP1T51BAux.Half.swap_prod χ false
  have h2 : ∀ v, TWU.lamV (P1T51B.swapC χ) v = -TWU.lamV χ v := by
    intro v
    unfold TWU.lamV
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold TWU.epsCol
    cases h : χ.colour i <;> simp [P1T51B.swapC, h]
  change Gf (σ (χ.prod true) x) (σ ((P1T51B.swapC χ).prod false) (TWU.lamV (P1T51B.swapC χ) (σ (χ.prod true) y))) =
    Gf x (σ (χ.prod false) (TWU.lamV χ y))
  rw [h1, h2, F16.Glue.geometricForm_geometricRepresentation cs]
  have h3 : TWU.lamV χ (σ (χ.prod true) y) = -σ (χ.prod false) (TWU.lamV χ y) := lam_reflect χ y
  rw [h3, neg_neg]

theorem pos_lab {x : B →₀ ℝ} {k : ℕ} {m : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ m) (hx : x ∈ positiveRoots cs) : (x, k) ∈ labelsM cs m :=
  (HXP1T51BAux.Half.label_iff m x k).2 ⟨h1, h2, Or.inl hx⟩

theorem not_neg_simple {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (i : B) : x ≠ -simpleRoot i := by
  intro h
  exact HXP1L41Aux.not_isNonneg_neg_simpleRoot i (h ▸ hx.2)

theorem one_le_pos (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {x : B →₀ ℝ} {k : ℕ} (hx : x ∈ positiveRoots cs)
    (hl : (x, k) ∈ labelsM cs m) : 1 ≤ pos χ m (x, k) := by
  by_contra h
  have h0 : pos χ m (x, k) = 0 := by omega
  obtain ⟨i, _, hi⟩ := (label_pos_zero χ hirr hl).1 h0
  exact not_neg_simple hx i (congrArg Prod.fst hi)

/-- For positive roots `a`, `b` with `a` not in a later slice than `b`: `E(b, a) ≥ 0`. -/
theorem sign (hirr : IsIrreducible M) : ∀ (n : ℕ) (χ : Bicolouring cs) {a b : B →₀ ℝ}, a ∈ positiveRoots cs → b ∈ positiveRoots cs →
    pos χ 1 (a, 1) = n → pos χ 1 (a, 1) ≤ pos χ 1 (b, 1) → 0 ≤ P1L42.E χ b a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro χ a b ha hb hn hab
    have hla := pos_lab (cs := cs) le_rfl (le_refl 1) ha
    have hlb := pos_lab (cs := cs) le_rfl (le_refl 1) hb
    by_cases hj : ∃ j, χ.colour j = true ∧ a = simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := hj
      have h := exit_E χ b j
      have he : exitRoot χ j = simpleRoot j := by simp [exitRoot, hj]
      rw [he] at h
      have := hb.2 j
      linarith
    · have hpa := one_le_pos (cs := cs) hirr χ ha hla
      have hstep := (P1L41.unitProof_P1L41 B W M cs hirr χ 1 le_rfl).2.1
      have h1 := hstep _ hla hpa
      have hHa : P1L41.H χ 1 (a, 1) = (σ (χ.prod true) a, 1) := HXP1L41Aux.H_ord χ 1 ha hj 1
      have hHl := (P1L41.unitProof_P1L41 B W M cs hirr χ 1 le_rfl).1 _ hla
      rw [hHa] at h1 hHl
      have hbj : ¬ ∃ j, χ.colour j = true ∧ b = simpleRoot j := by
        rintro ⟨j, hj', rfl⟩
        have h2 := hstep _ hlb (one_le_pos (cs := cs) hirr χ hb hlb)
        have hHb : P1L41.H χ 1 (simpleRoot j, 1) = (-simpleRoot j, 1) := by
          rw [HXP1L41Aux.H_simple χ 1 j hj' 1]
          simp
        rw [hHb] at h2
        have h3 : pos (P1L41.swapC χ) 1 (-simpleRoot j, 1) = 0 :=
          (label_pos_zero (P1L41.swapC χ) hirr ((HXP1T51BAux.Half.label_iff 1 _ 1).2 ⟨le_rfl, le_rfl, Or.inr ⟨⟨j, rfl⟩, rfl⟩⟩)).2
            ⟨j, by simp [P1L41.swapC, hj'], rfl⟩
        have h4 : pos (P1L41.swapC χ) 1 (σ (χ.prod true) a, 1) = 0 := by omega
        obtain ⟨i, _, hi⟩ := (label_pos_zero (P1L41.swapC χ) hirr hHl).1 h4
        have h5 : σ (χ.prod true) a = -simpleRoot i := congrArg Prod.fst hi
        exact not_neg_simple (HXP1T51BAux.Half.class_ordinary χ ha hj).1 i h5
      have hpb := one_le_pos (cs := cs) hirr χ hb hlb
      have h2 := hstep _ hlb hpb
      rw [HXP1L41Aux.H_ord χ 1 hb hbj 1] at h2
      have hpa' : σ (χ.prod true) a ∈ positiveRoots cs := (HXP1T51BAux.Half.class_ordinary χ ha hj).1
      have hpb' : σ (χ.prod true) b ∈ positiveRoots cs := (HXP1T51BAux.Half.class_ordinary χ hb hbj).1
      have h1' : pos (P1L41.swapC χ) 1 (σ (χ.prod true) a, 1) = pos χ 1 (a, 1) - 1 := h1
      have h2' : pos (P1L41.swapC χ) 1 (σ (χ.prod true) b, 1) = pos χ 1 (b, 1) - 1 := h2
      have h := ih (pos (P1L41.swapC χ) 1 (σ (χ.prod true) a, 1)) (by omega) (P1T51B.swapC χ) hpa' hpb' rfl
        (by
          change pos (P1L41.swapC χ) 1 (σ (χ.prod true) a, 1) ≤ pos (P1L41.swapC χ) 1 (σ (χ.prod true) b, 1)
          omega)
      rwa [E_step] at h

/-- The position of a positive label. -/
theorem pos_formula (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (k : ℕ) :
    pos χ m (x, k) = sliceOf χ x + (k - 1) * χ.order ∧ 1 ≤ sliceOf χ x ∧ sliceOf χ x ≤ χ.order := by
  refine ⟨HXP1L41Aux.pos_pos χ m hx.2 k, ?_⟩
  obtain ⟨n, hn, hl⟩ := HXP1L41Aux.layer_exists χ hirr true hx
  rw [HXP1L41Aux.slice_value χ hirr hn hl]
  omega

theorem compat_symm (χ : Bicolouring cs) (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m)
    (hb : b ∈ labelsM cs m) (hne : a ≠ b) (h : CompatP χ m a b) : CompatP χ m b a := by
  let Q := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr
  rw [HXP1L43AAux.compat_swap, HXP1L43AAux.criterion_irr Q m hm ha hb hne] at h
  rw [HXP1L43AAux.compat_swap, HXP1L43AAux.criterion_irr Q m hm hb ha hne.symm]
  unfold HXP1L43AAux.related at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h2, h1, fun h => ⟨(h3 h.symm).2, (h3 h.symm).1⟩⟩

theorem lamV_neg (χ : Bicolouring cs) (x : B →₀ ℝ) : TWU.lamV χ (-x) = -TWU.lamV χ x := by
  unfold TWU.lamV
  rw [Finsupp.sum_neg_index (by simp), Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_mul, neg_smul]

/-- The converse of the ordered pairing: labels in increasing order with vanishing forward pairing are compatible. -/
theorem compat_of_pairing (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) (hb : b ∈ labelsM cs m) (hab : ρ a < ρ b)
    (hE : P1L42.E χ a.1 b.1 = 0) : CompatP χ m a b := by
  have hne : a ≠ b := fun e => (e ▸ hab).false
  have hpos : pos χ m a ≤ pos χ m b := by
    by_contra h
    push Not at h
    exact lt_asymm hab (hρ.2 b hb a ha h)
  obtain ⟨x, k⟩ := a
  obtain ⟨y, l⟩ := b
  obtain ⟨hk1, hk2, hx⟩ := (HXP1T51BAux.Half.label_iff m x k).1 ha
  obtain ⟨hl1, hl2, hy⟩ := (HXP1T51BAux.Half.label_iff m y l).1 hb
  rcases hx with hx | ⟨⟨i, rfl⟩, rfl⟩
  · rcases hy with hy | ⟨⟨j, rfl⟩, rfl⟩
    · -- two positive labels
      obtain ⟨p1, p2, p3⟩ := pos_formula (cs := cs) hirr χ m hx k
      obtain ⟨q1, q2, q3⟩ := pos_formula (cs := cs) hirr χ m hy l
      have hkl : k ≤ l := by
        by_contra h
        push Not at h
        have : (l - 1 + 1) * χ.order ≤ (k - 1) * χ.order := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      have hcrit := P1L42.unitProof_P1L42 B W M cs hirr χ m hm x hx y hy k l hk1 hk2 hl1 hl2 hne
      rcases Nat.lt_or_ge k l with h | h
      · exact (hcrit.1 h).2 hE
      · have hkl' : k = l := le_antisymm hkl h
        refine (hcrit.2 hkl').2 ⟨hE.ge, ?_⟩
        refine sign (cs := cs) hirr _ χ hx hy rfl ?_
        obtain ⟨r1, -, -⟩ := pos_formula (cs := cs) hirr χ 1 hx 1
        obtain ⟨r2, -, -⟩ := pos_formula (cs := cs) hirr χ 1 hy 1
        rw [r1, r2]
        rw [p1, q1, hkl'] at hpos
        omega
    · -- `b = -α_j`: then `j` is in the class `J`, and the coefficient of `a` at `j` vanishes
      have hj : χ.colour j = true := by
        by_contra hc
        have hc' : χ.colour j = false := by simpa using hc
        have h0 : pos χ m (-simpleRoot j, 1) = 0 := (label_pos_zero χ hirr hb).2 ⟨j, hc', rfl⟩
        have := one_le_pos (cs := cs) hirr χ hx ha
        omega
      have h := exit_E χ x j
      have he : exitRoot χ j = simpleRoot j := by simp [exitRoot, hj]
      rw [he] at h
      have hE' : P1L42.E χ x (simpleRoot j) = 0 := by
        have : P1L42.E χ x (-simpleRoot j) = -P1L42.E χ x (simpleRoot j) := by
          unfold P1L42.E
          rw [lamV_neg, map_neg, map_neg]
        rw [this] at hE
        linarith
      have hxj : x j = 0 := by rw [← h, hE', mul_zero]
      exact compat_symm χ hirr hm hb ha hne.symm ⟨0, j, rfl, hxj⟩
  · -- `a = -α_i`
    refine ⟨0, i, rfl, ?_⟩
    change y i = 0
    rcases hy with hy | ⟨⟨j, rfl⟩, rfl⟩
    · have hi : χ.colour i = false := by
        by_contra hc
        have hc' : χ.colour i = true := by simpa using hc
        have h0 : pos χ m (-simpleRoot i, 1) = m * χ.order + 1 := by
          rw [HXP1L41Aux.pos_neg]
          simp [hc']
        obtain ⟨q1, q2, q3⟩ := pos_formula (cs := cs) hirr χ m hy l
        have : (l - 1 + 1) * χ.order ≤ m * χ.order := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      have h1 : σ (χ.prod false) (simpleRoot i) = -simpleRoot i := own χ i false hi
      have h2 : Gf (simpleRoot i) (lamL χ (y, l)) = 0 := by
        have h3 : P1L42.E χ (-simpleRoot i) y = Gf (simpleRoot i) (lamL χ (y, l)) := by
          unfold P1L42.E
          rw [← h1, F16.Glue.geometricForm_geometricRepresentation cs]
          rfl
        rw [← h3]
        exact hE
      exact (simple_lam_zero χ i (y, l)).1 h2
    · have hij : i ≠ j := fun e => hne (by rw [e])
      simp [simpleRoot, Ne.symm hij]

/-- **Lemma 6.6, first equivalence.** -/
theorem cluster_iff (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {S : Finset ((B →₀ ℝ) × ℕ)} (hS : S ⊆ labelsM cs m) (hn : S.card = Fintype.card B) :
    IsCl χ m S ↔ P1L61.uf cs ρ S = P1L61.gam χ := by
  constructor
  · intro h
    exact (P1L61.unitProof_P1L61 B W M cs hirr χ m hm ρ hρ S h.1).2 h
  · intro hu
    refine ⟨face_iff.mpr ⟨hS, fun a ha b hb hne => ?_⟩, hn⟩
    rcases lt_trichotomy (ρ a) (ρ b) with h | h | h
    · exact compat_of_pairing hirr χ hm hρ (hS ha) (hS hb) h (pairing_of_product χ hρ.1 hS hn hu ha hb h)
    · exact (hne (hρ.1 (Finset.mem_coe.mpr (hS ha)) (Finset.mem_coe.mpr (hS hb)) h)).elim
    · exact compat_symm χ hirr hm (hS hb) (hS ha) hne.symm
        (compat_of_pairing hirr χ hm hρ (hS hb) (hS ha) h (pairing_of_product χ hρ.1 hS hn hu hb ha h))

/-- **Lemma 6.7, the exchange.** -/
theorem exchange (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C S : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {a p : (B →₀ ℝ) × ℕ} (ha : a ∈ C)
    (hp : p ∈ labelsM cs m) (hpC : p ∉ C) (hS : ∀ y, y ∈ S ↔ y = p ∨ (y ∈ C ∧ y ≠ a)) :
    IsCl χ m S ↔ thC cs ρ C p = thC cs ρ C a := by
  classical
  have hCl := face_sub hC.1
  have hSl : S ⊆ labelsM cs m := fun y hy => ((hS y).mp hy).elim (fun h => h ▸ hp) fun h => hCl h.1
  have hcard : S.card = Fintype.card B := by
    have : S = insert p (C.erase a) := by
      ext y
      rw [hS, Finset.mem_insert, Finset.mem_erase, and_comm (a := y ≠ a)]
    rw [this, Finset.card_insert_of_notMem fun h => hpC (Finset.mem_of_mem_erase h), Finset.card_erase_add_one ha, hC.2]
  rw [cluster_iff hirr χ hm hρ hSl hcard, ← exchange_iff hρ.1 hCl ha hp hpC hS, (cluster_iff hirr χ hm hρ hCl hC.2).1 hC]

/-- **Lemma 6.7, the count.** -/
theorem col_theta (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ C)
    {F : Finset ((B →₀ ℝ) × ℕ)} (hF : ∀ p, p ∈ F ↔ p ∈ labelsM cs m ∧ ρ p < ρ a ∧ p ∉ C ∧ thC cs ρ C p = thC cs ρ C a) :
    P1T64.col χ m ρ C a = F.card := by
  unfold P1T64.col
  congr 1
  ext l
  rw [memf, hF]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hlC : l ∉ C := by
      intro hl
      have hc := h3.2
      have hsub : (insert l (C.erase a)).card ≤ (C.erase a).card := by
        refine Finset.card_le_card fun y hy => ?_
        rcases mem_ins.mp hy with rfl | h
        · exact mem_er.mpr ⟨h2, hl⟩
        · exact mem_er.mpr (mem_er.mp h)
      rw [Finset.card_erase_of_mem ha, hC.2] at hsub
      have hc' : (insert l (C.erase a)).card = Fintype.card B := by convert hc
      have : 0 < C.card := Finset.card_pos.mpr ⟨a, ha⟩
      rw [hC.2] at this
      omega
    refine ⟨h1, h4, hlC, (exchange hirr χ hm hρ hC ha h1 hlC fun y => ?_).1 h3⟩
    rw [mem_ins, mem_er, and_comm (a := y ≠ a)]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun e => (e ▸ h2).false, (exchange hirr χ hm hρ hC ha h1 h3 fun y => ?_).2 h4, h2⟩
    rw [mem_ins, mem_er, and_comm (a := y ≠ a)]

/-! ### Lemma 6.5: the letters of the word -/

theorem simple_inj' {i j : B} (h : (simpleRoot i : B →₀ ℝ) = simpleRoot j) : i = j := by
  classical
  by_contra hne
  have := congrArg (fun v : B →₀ ℝ => v i) h
  simp [simpleRoot, Ne.symm hne] at this

/-- The letter of a label of position `n`: after `n` half-steps the label is `-α_i`. -/
noncomputable def idx [Nonempty B] (m : ℕ) : ℕ → Bicolouring cs → (B →₀ ℝ) × ℕ → B
  | 0, _, a => Classical.epsilon fun i => a.1 = -simpleRoot i
  | n + 1, χ, a => idx m n (P1L41.swapC χ) (P1L41.H χ m a)

/-- `c_J c_K c_J ⋯`, `n` factors. -/
noncomputable def alt : ℕ → Bicolouring cs → W
  | 0, _ => 1
  | n + 1, χ => χ.prod true * alt n (P1L41.swapC χ)

/-- `c_{I_0} c_{I_1} ⋯ c_{I_{n-1}}`. -/
noncomputable def hv (χ : Bicolouring cs) : ℕ → W
  | 0 => 1
  | n + 1 => hv χ n * χ.prod (decide (n % 2 = 1))

theorem swap_prod' (χ : Bicolouring cs) (b : Bool) : (P1L41.swapC χ).prod b = χ.prod (!b) := HXP1T51BAux.Half.swap_prod χ b

theorem swap_order' (χ : Bicolouring cs) : (P1L41.swapC χ).order = χ.order := HXP1L41Aux.swap_order χ

theorem alt_succ (n : ℕ) : ∀ χ : Bicolouring cs, alt (n + 1) χ = alt n χ * χ.prod (decide (n % 2 = 0)) := by
  induction n with
  | zero => intro χ; simp [alt]
  | succ n ih =>
    intro χ
    change χ.prod true * alt (n + 1) (P1L41.swapC χ) = χ.prod true * alt n (P1L41.swapC χ) * _
    rw [ih, swap_prod', mul_assoc]
    congr 3
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h, Nat.add_mod]
    · simp [h, Nat.add_mod]

theorem hv_succ (χ : Bicolouring cs) (n : ℕ) : hv χ (n + 1) = χ.prod false * alt n χ := by
  induction n with
  | zero => simp [hv, alt]
  | succ n ih =>
    change hv χ (n + 1) * χ.prod (decide ((n + 1) % 2 = 1)) = _
    rw [ih, alt_succ, mul_assoc]
    congr 3
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h, Nat.add_mod]
    · simp [h, Nat.add_mod]

theorem idx_bij [Nonempty B] (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : ∀ χ : Bicolouring cs, n ≤ m * χ.order + 1 →
    Set.BijOn (idx m n χ) {a | a ∈ labelsM cs m ∧ pos χ m a = n} {i | χ.colour i = decide (n % 2 = 1)} := by
  induction n with
  | zero =>
    intro χ _
    have hval : ∀ i : B, idx m 0 χ (-simpleRoot i, 1) = i := by
      intro i
      have h := Classical.epsilon_spec (p := fun j : B => ((-simpleRoot i : B →₀ ℝ), 1).1 = -simpleRoot j) ⟨i, rfl⟩
      exact (simple_inj' (neg_injective h)).symm
    refine ⟨?_, ?_, ?_⟩
    · rintro a ⟨ha, h0⟩
      obtain ⟨i, hi, rfl⟩ := (label_pos_zero χ hirr ha).1 h0
      rw [Set.mem_ofPred_eq, hval]
      simpa using hi
    · rintro a ⟨ha, h0⟩ b ⟨hb, h1⟩ h
      obtain ⟨i, hi, rfl⟩ := (label_pos_zero χ hirr ha).1 h0
      obtain ⟨j, hj, rfl⟩ := (label_pos_zero χ hirr hb).1 h1
      rw [hval, hval] at h
      rw [h]
    · intro i hi
      have hi' : χ.colour i = false := by simpa using hi
      have hl : (-simpleRoot i, 1) ∈ labelsM cs m := (HXP1T51BAux.Half.label_iff m _ 1).2 ⟨le_rfl, hm, Or.inr ⟨⟨i, rfl⟩, rfl⟩⟩
      exact ⟨_, ⟨hl, (label_pos_zero χ hirr hl).2 ⟨i, hi', rfl⟩⟩, hval i⟩
  | succ n ih =>
    intro χ hn
    obtain ⟨p1, p2, p3, -⟩ := P1L41.unitProof_P1L41 B W M cs hirr χ m hm
    have hH : Set.BijOn (P1L41.H χ m) {a | a ∈ labelsM cs m ∧ pos χ m a = n + 1}
        {a | a ∈ labelsM cs m ∧ pos (P1L41.swapC χ) m a = n} := by
      refine ⟨?_, ?_, ?_⟩
      · rintro a ⟨ha, h0⟩
        exact ⟨p1 a ha, by rw [p2 a ha (by omega)]; omega⟩
      · rintro a ⟨ha, _⟩ b ⟨hb, _⟩ h
        exact HXP1T51BAux.halfStep_injOn χ hm (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h
      · rintro b ⟨hb, h0⟩
        obtain ⟨a, ha, rfl⟩ := HXP1T51BAux.Half.halfStep_onto χ m hm hb
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        change pos (P1L41.swapC χ) m (P1L41.H χ m a) = n at h0
        rcases Nat.eq_zero_or_pos (pos χ m a) with h | h
        · rw [p3 a ha h] at h0
          omega
        · rw [p2 a ha h] at h0
          omega
    have h2 := ih (P1L41.swapC χ) (by rw [swap_order']; omega)
    have h3 := h2.comp hH
    have e : {i | (P1L41.swapC χ).colour i = decide (n % 2 = 1)} = {i | χ.colour i = decide ((n + 1) % 2 = 1)} := by
      ext i
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      change (!χ.colour i) = _ ↔ _
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases χ.colour i <;> simp [h, Nat.add_mod]
    rw [e] at h3
    exact h3

theorem refl_simple (i : B) : rootRefl cs (-simpleRoot i) = cs.simple i := by
  rw [F48.RootApi.rootRefl_neg cs (F16.Glue.simpleRoot_mem_roots cs i), F48.RootApi.rootRefl_simpleRoot]

theorem commute_prod (χ : Bicolouring cs) {b : Bool} {i : B} (hi : χ.colour i = b) : Commute (cs.simple i) (χ.prod b) := by
  classical
  unfold F16.Bicolouring.prod
  refine Finset.noncommProd_commute _ _ _ _ fun j hj => ?_
  exact χ.comm i j (hi.trans (memf.mp hj).2.symm)

theorem commute_refl {χ : Bicolouring cs} {j : B} (hj : χ.colour j = true) :
    χ.prod true * cs.simple j * χ.prod true = cs.simple j := by
  rw [← (commute_prod χ hj).eq, mul_assoc, HXP1SEC2Aux.prod_sq, mul_one]

/-- One half-step conjugates the reflection by `c_J`. -/
theorem refl_step (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m)
    (hp : 1 ≤ pos χ m a) : rootRefl cs a.1 = χ.prod true * rootRefl cs (P1L41.H χ m a).1 * χ.prod true := by
  obtain ⟨x, k⟩ := a
  obtain ⟨hk1, hk2, hx⟩ := (HXP1T51BAux.Half.label_iff m x k).1 ha
  have hinv : (χ.prod true)⁻¹ = χ.prod true := inv_eq_of_mul_eq_one_left (HXP1SEC2Aux.prod_sq χ true)
  rcases hx with hx | ⟨⟨i, rfl⟩, rfl⟩
  · by_cases hj : ∃ j, χ.colour j = true ∧ x = simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := hj
      rw [HXP1L41Aux.H_simple χ m j hj k]
      have h2 : rootRefl cs (if k = 1 then ((-simpleRoot j : B →₀ ℝ), 1) else (simpleRoot j, k - 1)).1 = cs.simple j := by
        split_ifs
        · exact refl_simple j
        · exact F48.RootApi.rootRefl_simpleRoot cs j
      rw [h2, commute_refl hj]
      exact F48.RootApi.rootRefl_simpleRoot cs j
    · rw [HXP1L41Aux.H_ord χ m hx hj k]
      have h := F48.RootApi.rootRefl_conj cs hx.1 (χ.prod true)
      change rootRefl cs x = χ.prod true * rootRefl cs (σ (χ.prod true) x) * χ.prod true
      rw [h, hinv]
      have hs := HXP1SEC2Aux.prod_sq χ true
      calc rootRefl cs x = (χ.prod true * χ.prod true) * rootRefl cs x * (χ.prod true * χ.prod true) := by rw [hs]; simp
        _ = _ := by group
  · have hi : χ.colour i = true := by
      by_contra hc
      have : pos χ m (-simpleRoot i, 1) = 0 := (label_pos_zero χ hirr ha).2 ⟨i, by simpa using hc, rfl⟩
      omega
    rw [HXP1L41Aux.H_neg χ m i 1, hi]
    simp only [Bool.true_eq_false, ite_false]
    rw [F48.RootApi.rootRefl_simpleRoot, commute_refl hi]
    exact refl_simple i

theorem refl_idx [Nonempty B] (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : ∀ (χ : Bicolouring cs) {a : (B →₀ ℝ) × ℕ},
    a ∈ labelsM cs m → pos χ m a = n → rootRefl cs a.1 = alt n χ * cs.simple (idx m n χ a) * (alt n χ)⁻¹ := by
  induction n with
  | zero =>
    intro χ a ha h0
    obtain ⟨i, hi, rfl⟩ := (label_pos_zero χ hirr ha).1 h0
    have h := Classical.epsilon_spec (p := fun j : B => ((-simpleRoot i : B →₀ ℝ), 1).1 = -simpleRoot j) ⟨i, rfl⟩
    have hv : idx m 0 χ (-simpleRoot i, 1) = i := (simple_inj' (neg_injective h)).symm
    rw [hv, alt, one_mul, inv_one, mul_one]
    exact refl_simple i
  | succ n ih =>
    intro χ a ha hn
    obtain ⟨p1, p2, -, -⟩ := P1L41.unitProof_P1L41 B W M cs hirr χ m hm
    have h := ih (P1L41.swapC χ) (p1 a ha) (by rw [p2 a ha (by omega)]; omega)
    have hinv : (χ.prod true)⁻¹ = χ.prod true := inv_eq_of_mul_eq_one_left (HXP1SEC2Aux.prod_sq χ true)
    rw [refl_step hirr χ ha (by omega), h]
    change _ = χ.prod true * alt n (P1L41.swapC χ) * cs.simple (idx m n (P1L41.swapC χ) (P1L41.H χ m a)) *
      (χ.prod true * alt n (P1L41.swapC χ))⁻¹
    rw [mul_inv_rev, hinv]
    group

/-- The word of one half. -/
theorem wd_half (χ : Bicolouring cs) {ρ : (B →₀ ℝ) × ℕ → ℕ} {P : Finset ((B →₀ ℝ) × ℕ)} (hinj : Set.InjOn ρ (↑P : Set ((B →₀ ℝ) × ℕ)))
    {ι : (B →₀ ℝ) × ℕ → B} {c : Bool} (hι : Set.BijOn ι {p | p ∈ P} {i | χ.colour i = c}) :
    wd (fun a => cs.simple (ι a)) ρ P = χ.prod c := by
  classical
  obtain ⟨hmem, hord⟩ := ordList P ρ hinj
  set L := P.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b)) with hL
  have hnd : L.Nodup := hord.imp (fun {a b} hab e => (e ▸ hab).false)
  have hnd' : (L.map ι).Nodup := by
    refine (List.nodup_map_iff_inj_on hnd).mpr fun a ha b hb h => ?_
    exact hι.injOn ((hmem a).mp ha) ((hmem b).mp hb) h
  have hset : (L.map ι).toFinset = Finset.univ.filter (fun i => χ.colour i = c) := by
    ext i
    rw [List.mem_toFinset, List.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Finset.mem_univ _, hι.mapsTo ((hmem a).mp ha)⟩
    · rintro ⟨-, hi⟩
      obtain ⟨a, ha, rfl⟩ := hι.surjOn hi
      exact ⟨a, (hmem a).mpr ha, rfl⟩
  unfold wd
  have hcomm : Set.Pairwise (↑(L.map ι).toFinset : Set B) fun i j => Commute (cs.simple i) (cs.simple j) := by
    intro i hi j hj _
    rw [hset] at hi hj
    exact χ.comm i j ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm)
  have h := Finset.noncommProd_toFinset (L.map ι) cs.simple hcomm hnd'
  rw [List.map_map] at h
  have e : (fun a => cs.simple (ι a)) = cs.simple ∘ ι := rfl
  rw [e, ← h]
  unfold F16.Bicolouring.prod
  exact Finset.noncommProd_congr (by rw [hset]) (fun _ _ => rfl) _

/-- The word of the first `n` halves. -/
theorem wd_halves (χ : Bicolouring cs) {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs χ m ρ) {ι : (B →₀ ℝ) × ℕ → B}
    (hι : IsLetters χ m ι) (n : ℕ) (hn : n ≤ m * χ.order + 2) {P : Finset ((B →₀ ℝ) × ℕ)}
    (hP : ∀ a, a ∈ P ↔ a ∈ labelsM cs m ∧ pos χ m a < n) : wd (fun a => cs.simple (ι a)) ρ P = hv χ n := by
  classical
  induction n generalizing P with
  | zero =>
    have : P = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => absurd ((hP a).mp ha).2 (Nat.not_lt_zero _)
    rw [this, wd_empty]
    rfl
  | succ n ih =>
    have hsub : ∀ a ∈ P, a ∈ labelsM cs m := fun a ha => ((hP a).mp ha).1
    have hinj : Set.InjOn ρ (↑P : Set ((B →₀ ℝ) × ℕ)) := hρ.1.mono fun a ha => Finset.mem_coe.mpr (hsub a (Finset.mem_coe.mp ha))
    let P₁ := (labelsM cs m).filter fun a => pos χ m a < n
    let P₂ := (labelsM cs m).filter fun a => pos χ m a = n
    have h1 : ∀ a, a ∈ P₁ ↔ a ∈ labelsM cs m ∧ pos χ m a < n := fun a => Finset.mem_filter
    have h2 : ∀ a, a ∈ P₂ ↔ a ∈ labelsM cs m ∧ pos χ m a = n := fun a => Finset.mem_filter
    rw [wd_append (S₁ := P₁) (S₂ := P₂) hinj (fun y => ?_) fun a ha b hb => ?_, ih (by omega) h1]
    · change _ = hv χ n * χ.prod (decide (n % 2 = 1))
      congr 1
      refine wd_half χ (hρ.1.mono fun a ha => Finset.mem_coe.mpr ((h2 a).mp (Finset.mem_coe.mp ha)).1) ?_
      have e : {p | p ∈ P₂} = {p | p ∈ labelsM cs m ∧ pos χ m p = n} := Set.ext h2
      rw [e]
      exact hι n (by omega)
    · rw [hP, h1, h2, ← and_or_left]
      exact and_congr_right fun _ => Nat.lt_succ_iff_lt_or_eq
    · obtain ⟨a1, a2⟩ := (h1 a).mp ha
      obtain ⟨b1, b2⟩ := (h2 b).mp hb
      exact hρ.2 a a1 b b1 (by omega)

/-- `ϱ_p = c_{I_0} ⋯ c_{I_{q-1}} s_{ι p} (c_{I_0} ⋯ c_{I_{q-1}})⁻¹`, `q` the position of `p`. -/
theorem inv_eq (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {ι : (B →₀ ℝ) × ℕ → B} (hι : IsLetters χ m ι) {p : (B →₀ ℝ) × ℕ} (hp : p ∈ labelsM cs m) :
    P1MC.inv cs m ρ ι p = hv χ (pos χ m p) * cs.simple (ι p) * (hv χ (pos χ m p))⁻¹ := by
  classical
  have hle := pos_le_last χ hirr hp
  let P₁ := (labelsM cs m).filter fun a => pos χ m a < pos χ m p
  let P₂ := (labelsM cs m).filter fun a => pos χ m a = pos χ m p ∧ ρ a < ρ p
  have h1 : ∀ a, a ∈ P₁ ↔ a ∈ labelsM cs m ∧ pos χ m a < pos χ m p := fun a => Finset.mem_filter
  have h2 : ∀ a, a ∈ P₂ ↔ a ∈ labelsM cs m ∧ pos χ m a = pos χ m p ∧ ρ a < ρ p := fun a => Finset.mem_filter
  have hsplit : wd (fun a => cs.simple (ι a)) ρ (before ρ (labelsM cs m) p) =
      hv χ (pos χ m p) * wd (fun a => cs.simple (ι a)) ρ P₂ := by
    rw [wd_append (S₁ := P₁) (S₂ := P₂) (hρ.1.mono fun a ha => Finset.mem_coe.mpr (mem_before.mp (Finset.mem_coe.mp ha)).1)
      (fun y => ?_) fun a ha b hb => ?_, wd_halves χ hρ hι (pos χ m p) (by omega) h1]
    · rw [mem_before, h1, h2]
      constructor
      · rintro ⟨y1, y2⟩
        rcases lt_trichotomy (pos χ m y) (pos χ m p) with h | h | h
        · exact Or.inl ⟨y1, h⟩
        · exact Or.inr ⟨y1, h, y2⟩
        · exact (lt_asymm y2 (hρ.2 p hp y y1 h)).elim
      · rintro (⟨y1, y2⟩ | ⟨y1, y2, y3⟩)
        · exact ⟨y1, hρ.2 y y1 p hp y2⟩
        · exact ⟨y1, y3⟩
    · obtain ⟨a1, a2⟩ := (h1 a).mp ha
      obtain ⟨b1, b2, b3⟩ := (h2 b).mp hb
      exact hρ.2 a a1 b b1 (by omega)
  have hbij := hι (pos χ m p) hle
  have hcp : χ.colour (ι p) = decide (pos χ m p % 2 = 1) := hbij.mapsTo ⟨hp, rfl⟩
  have hcom : Commute (wd (fun a => cs.simple (ι a)) ρ P₂) (cs.simple (ι p)) := by
    refine wd_commute fun a ha => ?_
    obtain ⟨a1, a2, a3⟩ := (h2 a).mp ha
    have hca : χ.colour (ι a) = decide (pos χ m p % 2 = 1) := hbij.mapsTo ⟨a1, a2⟩
    exact χ.comm _ _ (hca.trans hcp.symm)
  unfold P1MC.inv
  rw [hsplit]
  set Y := wd (fun a => cs.simple (ι a)) ρ P₂
  set Z := hv χ (pos χ m p)
  calc Z * Y * cs.simple (ι p) * (Z * Y)⁻¹ = Z * (Y * cs.simple (ι p)) * Y⁻¹ * Z⁻¹ := by group
    _ = _ := by rw [hcom.eq]; group

/-- **Lemma 6.5.** -/
theorem letters (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs χ m ρ) :
    ∃ ι : (B →₀ ℝ) × ℕ → B, IsLetters χ m ι ∧
      ∀ p ∈ labelsM cs m, P1MC.inv cs m ρ ι p = χ.prod false * rootRefl cs p.1 * χ.prod false := by
  have hne : Nonempty B := hirr.1
  let ι : (B →₀ ℝ) × ℕ → B := fun a => idx m (pos χ m a) χ a
  have hι : IsLetters χ m ι := by
    intro q hq
    refine (idx_bij hirr hm q χ hq).congr fun a ha => ?_
    simp only [ι, ha.2]
  refine ⟨ι, hι, fun p hp => ?_⟩
  rw [inv_eq hirr χ hρ hι hp]
  have hr := refl_idx hirr hm (pos χ m p) χ hp rfl
  have hcp : χ.colour (ι p) = decide (pos χ m p % 2 = 1) := (hι (pos χ m p) (pos_le_last χ hirr hp)).mapsTo ⟨hp, rfl⟩
  have hK := HXP1SEC2Aux.prod_sq χ false
  have hinvK : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_left hK
  change _ = χ.prod false * rootRefl cs p.1 * χ.prod false
  rw [hr]
  change _ = χ.prod false * (alt (pos χ m p) χ * cs.simple (ι p) * (alt (pos χ m p) χ)⁻¹) * χ.prod false
  rcases Nat.eq_zero_or_pos (pos χ m p) with h | h
  · rw [h] at hcp ⊢
    have hc : χ.colour (ι p) = false := by simpa using hcp
    simp only [hv, alt, one_mul, inv_one, mul_one]
    rw [← (commute_prod χ hc).eq, mul_assoc, hK, mul_one]
  · obtain ⟨n, hn⟩ : ∃ n, pos χ m p = n + 1 := ⟨pos χ m p - 1, by omega⟩
    rw [hn] at hcp ⊢
    have hc : χ.colour (ι p) = decide (n % 2 = 0) := by
      rw [hcp]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]
    rw [hv_succ, alt_succ]
    have hcom := (commute_prod χ hc).eq
    set c := χ.prod (decide (n % 2 = 0))
    set k := χ.prod false
    set A := alt n χ
    calc k * A * cs.simple (ι p) * (k * A)⁻¹ = k * (A * cs.simple (ι p) * A⁻¹) * k⁻¹ := by group
      _ = k * (A * (cs.simple (ι p) * c) * c⁻¹ * A⁻¹) * k := by rw [hinvK]; group
      _ = _ := by rw [hcom]; group

/-! ### Lemma 6.8 -/

/-- The word of an initial segment `T` with the letters of `C` omitted. -/
theorem omit_word {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} (hinj : Set.InjOn ρ ↑(labelsM cs m)) (ι : (B →₀ ℝ) × ℕ → B)
    (C : Finset ((B →₀ ℝ) × ℕ)) (n : ℕ) : ∀ {T T₁ T₂ : Finset ((B →₀ ℝ) × ℕ)}, T.card = n → T ⊆ labelsM cs m →
      (∀ y ∈ T, ∀ z ∈ labelsM cs m, ρ z < ρ y → z ∈ T) → (∀ y, y ∈ T₁ ↔ y ∈ T ∧ y ∉ C) → (∀ y, y ∈ T₂ ↔ y ∈ T ∧ y ∈ C) →
      wd (fun a => cs.simple (ι a)) ρ T₁ = wd (P1MC.inv cs m ρ ι) ρ T₂ * wd (fun a => cs.simple (ι a)) ρ T := by
  classical
  induction n with
  | zero =>
    intro T T₁ T₂ hn _ _ h1 h2
    have h0 : T = ∅ := Finset.card_eq_zero.mp hn
    subst h0
    have e1 : T₁ = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => Finset.notMem_empty y ((h1 y).mp hy).1
    have e2 : T₂ = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => Finset.notMem_empty y ((h2 y).mp hy).1
    rw [e1, e2, wd_empty, wd_empty, one_mul]
  | succ n ih =>
    intro T T₁ T₂ hn hT hinit h1 h2
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxT, hmax⟩ := Finset.exists_max_image T ρ hne
    have hinjT : Set.InjOn ρ (↑T : Set ((B →₀ ℝ) × ℕ)) := hinj.mono fun y hy => Finset.mem_coe.mpr (hT (Finset.mem_coe.mp hy))
    have hlt : ∀ y ∈ T, y ≠ x → ρ y < ρ x := fun y hy hyx =>
      lt_of_le_of_ne (hmax y hy) fun e => hyx (hinjT (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hxT) e)
    let T' := T.erase x
    have hmT' : ∀ y, y ∈ T' ↔ y ∈ T ∧ y ≠ x := fun y => by rw [Finset.mem_erase, and_comm]
    have hbef : before ρ (labelsM cs m) x = T' := by
      ext y
      rw [mem_before, hmT']
      constructor
      · rintro ⟨y1, y2⟩
        exact ⟨hinit x hxT y y1 y2, fun e => (e ▸ y2).false⟩
      · rintro ⟨y1, y2⟩
        exact ⟨hT y1, hlt y y1 y2⟩
    have last : ∀ {G : Type} [Monoid G] (w : (B →₀ ℝ) × ℕ → G) {S S' : Finset ((B →₀ ℝ) × ℕ)}, S ⊆ T →
        (∀ y, y ∈ S ↔ y = x ∨ y ∈ S') → x ∉ S' → wd w ρ S = wd w ρ S' * w x := by
      intro G _ w S S' hS hm hx'
      rw [wd_append (S₁ := S') (S₂ := {x}) (hinjT.mono fun y hy => Finset.mem_coe.mpr (hS (Finset.mem_coe.mp hy)))
        (fun y => by rw [hm, Finset.mem_singleton, or_comm]) fun a ha b hb => ?_, wd_single fun y => Finset.mem_singleton]
      rw [Finset.mem_singleton] at hb
      rw [hb]
      exact hlt a (hS ((hm a).mpr (Or.inr ha))) fun e => hx' (e ▸ ha)
    have eT : wd (fun a => cs.simple (ι a)) ρ T = wd (fun a => cs.simple (ι a)) ρ T' * cs.simple (ι x) :=
      last _ Finset.Subset.rfl (fun y => by
        rw [hmT']
        by_cases h : y = x
        · simp [h, hxT]
        · simp [h]) fun h => ((hmT' x).mp h).2 rfl
    have hinit' : ∀ y ∈ T', ∀ z ∈ labelsM cs m, ρ z < ρ y → z ∈ T' := by
      intro y hy z hz hzy
      obtain ⟨y1, y2⟩ := (hmT' y).mp hy
      refine (hmT' z).mpr ⟨hinit y y1 z hz hzy, fun e => ?_⟩
      have := hlt y y1 y2
      rw [e] at hzy
      omega
    have hcard : T'.card = n := by
      change (T.erase x).card = n
      rw [Finset.card_erase_of_mem hxT, hn]
      rfl
    have hT'l : T' ⊆ labelsM cs m := fun y hy => hT ((hmT' y).mp hy).1
    by_cases hxC : x ∈ C
    · have hrec := ih (T := T') (T₁ := T₁) (T₂ := T₂.erase x) hcard hT'l hinit'
        (fun y => by
          rw [h1, hmT']
          exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun e => b (e ▸ hxC)⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
        (fun y => by
          rw [Finset.mem_erase, h2, hmT']
          exact ⟨fun ⟨a, b, c⟩ => ⟨⟨b, a⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨b, a, c⟩⟩)
      have e2 : wd (P1MC.inv cs m ρ ι) ρ T₂ = wd (P1MC.inv cs m ρ ι) ρ (T₂.erase x) * P1MC.inv cs m ρ ι x :=
        last _ (fun y hy => ((h2 y).mp hy).1) (fun y => by
          rw [Finset.mem_erase, h2]
          by_cases h : y = x
          · simp [h, hxT, hxC]
          · simp [h]) (Finset.notMem_erase x T₂)
      have hinvx : P1MC.inv cs m ρ ι x = wd (fun a => cs.simple (ι a)) ρ T' * cs.simple (ι x) *
          (wd (fun a => cs.simple (ι a)) ρ T')⁻¹ := by
        unfold P1MC.inv
        rw [hbef]
      rw [hrec, e2, hinvx, eT]
      have hs : cs.simple (ι x) * cs.simple (ι x) = 1 := cs.simple_mul_simple_self _
      set X := wd (fun a => cs.simple (ι a)) ρ T'
      set I := wd (P1MC.inv cs m ρ ι) ρ (T₂.erase x)
      calc I * X = I * X * (cs.simple (ι x) * cs.simple (ι x)) := by rw [hs, mul_one]
        _ = _ := by group
    · have hrec := ih (T := T') (T₁ := T₁.erase x) (T₂ := T₂) hcard hT'l hinit'
        (fun y => by
          rw [Finset.mem_erase, h1, hmT']
          exact ⟨fun ⟨a, b, c⟩ => ⟨⟨b, a⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨b, a, c⟩⟩)
        (fun y => by
          rw [h2, hmT']
          exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun e => hxC (e ▸ b)⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
      have e1 : wd (fun a => cs.simple (ι a)) ρ T₁ = wd (fun a => cs.simple (ι a)) ρ (T₁.erase x) * cs.simple (ι x) :=
        last _ (fun y hy => ((h1 y).mp hy).1) (fun y => by
          rw [Finset.mem_erase, h1]
          by_cases h : y = x
          · simp [h, hxT, hxC]
          · simp [h]) (Finset.notMem_erase x T₁)
      rw [e1, hrec, eT, mul_assoc]

/-- **Lemma 6.8, the reflection in the root configuration.** -/
theorem rootConf_refl (χ : Bicolouring cs) {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs χ m ρ) {ι : (B →₀ ℝ) × ℕ → B}
    (h5 : ∀ p ∈ labelsM cs m, P1MC.inv cs m ρ ι p = χ.prod false * rootRefl cs p.1 * χ.prod false)
    {C : Finset ((B →₀ ℝ) × ℕ)} (hC : C ⊆ labelsM cs m) {p : (B →₀ ℝ) × ℕ} (hp : p ∈ labelsM cs m) :
    rootRefl cs (rootConf cs m ρ ι C p) = χ.prod false * thC cs ρ C p * χ.prod false := by
  classical
  have hK := HXP1SEC2Aux.prod_sq χ false
  have hinvK : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_left hK
  have hom := omit_word (cs := cs) hρ.1 ι C (before ρ (labelsM cs m) p).card (T := before ρ (labelsM cs m) p)
    (T₁ := before ρ (labelsM cs m \ C) p) (T₂ := before ρ C p) rfl (fun y hy => (mem_before.mp hy).1)
    (fun y hy z hz hzy => mem_before.mpr ⟨hz, hzy.trans (mem_before.mp hy).2⟩)
    (fun y => by
      rw [mem_before, mem_before, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩)
    (fun y => by
      rw [mem_before, mem_before]
      exact ⟨fun ⟨a, b⟩ => ⟨⟨hC a, b⟩, a⟩, fun ⟨⟨_, b⟩, c⟩ => ⟨c, b⟩⟩)
  have hU : wd (P1MC.inv cs m ρ ι) ρ (before ρ C p) = χ.prod false * P1L61.uf cs ρ (before ρ C p) * χ.prod false := by
    rw [wd_congr (w' := fun a => χ.prod false * rootRefl cs a.1 * χ.prod false) fun a ha => h5 a (hC (mem_before.mp ha).1), wd_conj hK]
    rfl
  have hinvp := h5 p hp
  unfold P1MC.inv at hinvp
  have hconf : rootConf cs m ρ ι C p =
      σ (wd (fun a => cs.simple (ι a)) ρ (before ρ (labelsM cs m \ C) p)) (simpleRoot (ι p)) := by
    unfold rootConf
    refine congrArg (fun T => σ (wd (fun a => cs.simple (ι a)) ρ T) (simpleRoot (ι p))) ?_
    ext y
    rw [mem_before, mem_before]
    refine and_congr_left fun _ => ?_
    constructor
    · exact fun h => Finset.mem_sdiff.mpr (mem_sd.mp h)
    · exact fun h => mem_sd.mpr (Finset.mem_sdiff.mp h)
  rw [hconf, F48.RootApi.rootRefl_conj cs (F16.Glue.simpleRoot_mem_roots cs (ι p)), F48.RootApi.rootRefl_simpleRoot, hom, hU]
  unfold thC
  set X := wd (fun a => cs.simple (ι a)) ρ (before ρ (labelsM cs m) p)
  set u := P1L61.uf cs ρ (before ρ C p)
  set k := χ.prod false
  calc k * u * k * X * cs.simple (ι p) * (k * u * k * X)⁻¹ = k * u * k * (X * cs.simple (ι p) * X⁻¹) * k⁻¹ * u⁻¹ * k⁻¹ := by group
    _ = k * u * (k * k) * rootRefl cs p.1 * (k * k) * u⁻¹ * k := by rw [hinvp, hinvK]; group
    _ = _ := by rw [hK]; group

theorem rootConf_root {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} {ι : (B →₀ ℝ) × ℕ → B} {C : Finset ((B →₀ ℝ) × ℕ)} (p : (B →₀ ℝ) × ℕ) :
    rootConf cs m ρ ι C p ∈ roots cs := ⟨_, ι p, rfl⟩

end Lab

theorem lemmas : LEMMAS := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ
  have h67 : ∀ C, IsCl χ m C → ∀ a ∈ C, ∀ F : Finset ((B →₀ ℝ) × ℕ),
      (∀ p, p ∈ F ↔ p ∈ labelsM cs m ∧ ρ p < ρ a ∧ p ∉ C ∧ thC cs ρ C p = thC cs ρ C a) → P1T64.col χ m ρ C a = F.card :=
    fun C hC a ha F hF => col_theta hirr χ hm hρ hC ha hF
  refine ⟨fun S hS hn => cluster_iff hirr χ hm hρ hS hn, fun C hC a ha p hp hpC => ?_, fun C hC a ha => ?_, ?_⟩
  · refine exchange hirr χ hm hρ hC ha hp hpC fun y => ?_
    rw [Finset.mem_insert, Finset.mem_erase, and_comm (a := y ≠ a)]
  · exact h67 C hC a ha _ fun p => by rw [Finset.mem_filter]
  · obtain ⟨ι, hι, h5⟩ := letters hirr χ hm hρ
    have hK := HXP1SEC2Aux.prod_sq χ false
    have hJ := HXP1SEC2Aux.prod_sq χ true
    have hinvK : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_left hK
    have hinvJ : (χ.prod true)⁻¹ = χ.prod true := inv_eq_of_mul_eq_one_left hJ
    refine ⟨ι, hι, h5, fun S hS hn => ?_, fun C hC => ⟨fun p hp => rootConf_refl χ hρ h5 (face_sub hC.1) hp, fun p hp => ?_⟩⟩
    · have e : wd (P1MC.inv cs m ρ ι) ρ S = χ.prod false * P1L61.uf cs ρ S * χ.prod false := by
        rw [wd_congr (w' := fun a => χ.prod false * rootRefl cs a.1 * χ.prod false) fun a ha => h5 a (hS ha), wd_conj hK]
        rfl
      have hg : (P1L61.gam χ)⁻¹ = χ.prod false * P1L61.gam χ * χ.prod false := by
        unfold P1L61.gam
        rw [mul_inv_rev, hinvK, hinvJ]
        rw [← mul_assoc, hK, one_mul]
      unfold IsAssoFacet
      rw [e, hg]
      constructor
      · intro h
        exact ⟨hS, hn, by rw [h]⟩
      · rintro ⟨-, -, h⟩
        exact mul_left_cancel (mul_right_cancel h)
    · refine (h67 C hC p hp _ fun j => ?_).symm
      rw [Finset.mem_filter]
      refine and_congr_right fun hj => and_congr_right fun _ => and_congr_right fun _ => ?_
      have r1 := rootConf_refl χ hρ h5 (face_sub hC.1) hj
      have r2 := rootConf_refl χ hρ h5 (face_sub hC.1) (face_sub hC.1 hp)
      constructor
      · intro h
        have h3 : rootRefl cs (rootConf cs m ρ ι C j) = rootRefl cs (rootConf cs m ρ ι C p) := by
          rcases h with h | h
          · rw [h]
          · rw [h, F48.RootApi.rootRefl_neg cs (rootConf_root p)]
        rw [r1, r2] at h3
        exact mul_left_cancel (mul_right_cancel h3)
      · intro h
        exact F48.RootApi.rootRefl_inj cs (rootConf_root j) (rootConf_root p) (by rw [r1, r2, h])

end HXP1MCAux

/-- Lemmas 6.5 to 6.8 of the earlier paper on shellings. -/
theorem P1MC.unitProof_P1MC : P1MC.UNIT_P1MC := HXP1MCAux.lemmas
