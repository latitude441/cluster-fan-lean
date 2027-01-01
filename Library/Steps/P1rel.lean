/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1hom

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1REL

open F1 F16 FUSS P1OF P1HOM

/-- A face of `Σ_i` for `C = C_i`: a subset of a facet `[C', z]` with `C'` in the family and `C' = C` or `C'` before `C` in LEX. -/
def InSig {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (κ : Bicolouring cs)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (C : Finset ((B →₀ ℝ) × ℕ))
    (T : Finset (FussVtx B)) : Prop :=
  ∃ (C' : Finset ((B →₀ ℝ) × ℕ)) (z : W), Fam C' ∧ (C' = C ∨ lexLt ρ C' C) ∧ T ⊆ pf κ C' z

/-- A face of `Σ_{i-1}` for `C = C_i`: -/
def InPrev {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (κ : Bicolouring cs)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (C : Finset ((B →₀ ℝ) × ℕ))
    (T : Finset (FussVtx B)) : Prop :=
  ∃ S ∈ facBefore κ ρ Fam C, T ⊆ S

/-- A face of `Σ`: a subset of a facet `[C', z]` with `C'` in the family. -/
def InAll {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (κ : Bicolouring cs)
    (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (T : Finset (FussVtx B)) : Prop :=
  ∃ (C' : Finset ((B →₀ ℝ) × ℕ)) (z : W), Fam C' ∧ T ⊆ pf κ C' z

/-- An integral chain: -/
def IsIntCh {B : Type} (c : Finset (FussVtx B) → ℚ) : Prop :=
  ∀ S, ∃ n : ℤ, c S = n

/-- An integral relative `k`-chain of `(Σ_i, Σ_{i-1})`: supported on faces of `Σ_i` outside `Σ_{i-1}` with `k + 1` vertices
(the empty face in degree `-1`). -/
def IsRelCh {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (κ : Bicolouring cs)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (C : Finset ((B →₀ ℝ) × ℕ)) (k : ℤ)
    (c : Finset (FussVtx B) → ℚ) : Prop :=
  IsIntCh c ∧ ∀ S, c S ≠ 0 → InSig κ ρ Fam C S ∧ ¬ InPrev κ ρ Fam C S ∧ (S.card : ℤ) = k + 1

open Classical in
/-- The relative boundary: -/
noncomputable def relBdy {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (C : Finset ((B →₀ ℝ) × ℕ)) (c : Finset (FussVtx B) → ℚ) : Finset (FussVtx B) → ℚ :=
  fun T => if InPrev κ ρ Fam C T then 0 else bdCh cs κ m ρ c T

open Classical in
/-- The restriction of a chain to the faces outside `Σ_{i-1}`. -/
noncomputable def restrOut {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (κ : Bicolouring cs)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (C : Finset ((B →₀ ℝ) × ℕ))
    (c : Finset (FussVtx B) → ℚ) : Finset (FussVtx B) → ℚ :=
  fun T => if InPrev κ ρ Fam C T then 0 else c T

/-- An integral `k`-chain of `Σ`. -/
def IsSigCh {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (κ : Bicolouring cs)
    (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (k : ℤ) (c : Finset (FussVtx B) → ℚ) : Prop :=
  IsIntCh c ∧ ∀ S, c S ≠ 0 → InAll κ Fam S ∧ (S.card : ℤ) = k + 1

/-- An integral top cycle of `Σ_i` (`C = C_i`): an integral `(n-1)`-chain supported on faces of `Σ_i`, with boundary `0`
(`H̃_{n-1}(Σ_i; ℤ)`, as `Σ_i` has no `n`-faces). -/
def IsCycI {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (C : Finset ((B →₀ ℝ) × ℕ)) (c : Finset (FussVtx B) → ℚ) : Prop :=
  IsIntCh c ∧ (∀ S, c S ≠ 0 → InSig κ ρ Fam C S ∧ S.card = Fintype.card B) ∧ bdCh cs κ m ρ c = 0

/-- **Proposition 7.1 (1)**, its first clause, for one family: -/
def FAC711 {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∀ C : Finset ((B →₀ ℝ) × ℕ), Fam C → ∀ T : Finset (FussVtx B),
    (InSig κ ρ Fam C T ∧ ¬ InPrev κ ρ Fam C T) ↔ ∃ u : W, T ∈ P1BLK.parkBlock cs κ (Dset κ m ρ C) C u

/-- **Proposition 7.1 (3)** for one family: the integral relative homology vanishes outside degree `n - 1`; -/
def REL713 {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∀ C : Finset ((B →₀ ℝ) × ℕ), Fam C →
    -- vanishing outside degree n - 1
    (∀ k : ℤ, k ≠ (Fintype.card B : ℤ) - 1 → ∀ c, IsRelCh κ ρ Fam C k c → relBdy cs κ m ρ Fam C c = 0 →
      ∃ d, IsRelCh κ ρ Fam C (k + 1) d ∧ relBdy cs κ m ρ Fam C d = c) ∧
    -- each a_B is an integral relative (n-1)-cycle
    (∀ u : W, IsRelCh κ ρ Fam C ((Fintype.card B : ℤ) - 1) (aB cs κ m ρ C u) ∧
      relBdy cs κ m ρ Fam C (aB cs κ m ρ C u) = 0) ∧
    -- a_B depends exactly on the block B(C, uG), G = W_{D(C)}
    (∀ u u' : W, aB cs κ m ρ C u = aB cs κ m ρ C u' ↔ u⁻¹ * u' ∈ P1C53B.WF cs κ (Dset κ m ρ C)) ∧
    -- independence over pairwise distinct blocks
    (∀ (s : Finset W) (x : W → ℤ), (∀ u ∈ s, ∀ u' ∈ s, u ≠ u' → u⁻¹ * u' ∉ P1C53B.WF cs κ (Dset κ m ρ C)) →
      ∑ u ∈ s, (x u : ℚ) • aB cs κ m ρ C u = 0 → ∀ u ∈ s, x u = 0) ∧
    -- spanning: every integral relative (n-1)-cycle is an integral combination of the a_B
    (∀ c, IsRelCh κ ρ Fam C ((Fintype.card B : ℤ) - 1) c → relBdy cs κ m ρ Fam C c = 0 →
      ∃ (s : Finset W) (x : W → ℤ), c = ∑ u ∈ s, (x u : ℚ) • aB cs κ m ρ C u)

/-- **Proposition 7.1 (4)** for one family: `H̃_k(Σ; ℤ) = 0` for `k < n - 1`, and the `W`-submodules `H̃_{n-1}(Σ_i; ℤ)` filter
`H̃_{n-1}(Σ; ℤ)` with subquotients the relative groups of item (3) (restriction to the faces outside `Σ_{i-1}` maps the top
cycles of `Σ_i` onto the relative top cycles; its kernel is the top cycles of `Σ_{i-1}` by definition). -/
def RED714 {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  -- vanishing below the top degree
  (∀ k : ℤ, k < (Fintype.card B : ℤ) - 1 → ∀ c, IsSigCh κ Fam k c → bdCh cs κ m ρ c = 0 →
    ∃ d, IsSigCh κ Fam (k + 1) d ∧ bdCh cs κ m ρ d = c) ∧
  ∀ C : Finset ((B →₀ ℝ) × ℕ), Fam C →
    -- the top cycles of Σ_i form a W-submodule
    (∀ (w : W) c, IsCycI cs κ m ρ Fam C c → IsCycI cs κ m ρ Fam C (actCh cs w c)) ∧
    -- restriction maps them onto the relative top cycles of (Σ_i, Σ_{i-1})
    (∀ c, IsRelCh κ ρ Fam C ((Fintype.card B : ℤ) - 1) c → relBdy cs κ m ρ Fam C c = 0 →
      ∃ z, IsCycI cs κ m ρ Fam C z ∧ restrOut κ ρ Fam C z = c)

def PROP71R : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      (FAC711 cs χ m ρ (IsCl χ m) ∧ REL713 cs χ m ρ (IsCl χ m) ∧ RED714 cs χ m ρ (IsCl χ m)) ∧
      (FAC711 cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) ∧ REL713 cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) ∧
        RED714 cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m))

/-- Proposition 7.1 (1) first clause, (3) and (4). -/
def UNIT_P1REL : Prop := PROP71R

end P1REL

namespace HXP1RELAux

open F1 F16 F16.Glue FUSS P1OF P1HOM P1REL
open scoped BigOperators

open private Admissible full_admissible positive_admissible pf_le pf_mem wf_one wf_mul wf_inv
  D_subset aB_support aB_sum aB_on_facet coset coset_mem from Library.Steps.P1hom
open private boundary boundary_square incidence boundary_incidence incidence_witness incidence_erase
  sign_sq lex_self lex_trans bd_act move move_pf move_inv act_apply relative_coefficients
  from Library.Steps.P1hom
open private memBlock firstOfD from Library.Steps.P1blk
open private least_coordinates smaller_coordinate from Library.Steps.P1c43

noncomputable section
open Classical
attribute [local instance] FUSS.FussVtx.linearOrder
set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
variable {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {κ : Bicolouring cs}
variable {m : ℕ}

local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ
local notation "ε" => fun w : W => (-1 : ℚ) ^ cs.length w

variable {ρ : (B →₀ ℝ) × ℕ → ℕ} {family : Finset ((B →₀ ℝ) × ℕ) → Prop}

private theorem prev_iff {C : Finset Λ} {T : Face} :
    InPrev κ ρ family C T ↔ ∃ A : Finset Λ, ∃ z : W, family A ∧ lexLt ρ A C ∧ T ⊆ pf κ A z := by
  constructor
  · rintro ⟨_, ⟨A, z, hA, hAC, rfl⟩, hT⟩
    exact ⟨A, z, hA, hAC, hT⟩
  · rintro ⟨A, z, hA, hAC, hT⟩
    exact ⟨pf κ A z, ⟨A, z, hA, hAC, rfl⟩, hT⟩

private theorem first_in_family (hfamily : Admissible (κ := κ) (m := m) ρ family)
    {C f : Finset Λ} (hC : family C) (hf : f ⊆ C) (z : W)
    (hprev : ¬ InPrev κ ρ family C (pf κ f z)) : IsFirst κ m ρ C f := by
  obtain ⟨A, hA, hfirst⟩ := hfamily.2 C f hC hf
  have hEq : C = A := by
    by_contra hn
    apply hprev
    exact prev_iff.mpr ⟨A, z, hA, hfirst.2.2 C (hfamily.1 C hC) hf hn,
      (P1FCP.pf_sub_iff κ f A z).2 hfirst.2.1⟩
  exact hEq.symm ▸ hfirst

theorem faces_outside (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hfamily : Admissible (κ := κ) (m := m) ρ family) : FAC711 cs κ m ρ family := by
  intro C hC T
  constructor
  · rintro ⟨⟨A, z, hA, rfl | hlt, hT⟩, hn⟩
    · obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf κ _ _ T hT
      have hfirst := first_in_family hfamily hA hf z hn
      have hD := P1F3R.D_of_first κ m ρ _ _ hf hfirst
      exact ⟨z, (memBlock κ).2 ⟨f, 1, hD, hf, wf_one _, by simp⟩⟩
    · exact (hn (prev_iff.mpr ⟨A, z, hA, hlt, hT⟩)).elim
  · rintro ⟨u, hu⟩
    obtain ⟨f, v, hD, hf, _, rfl⟩ := (memBlock κ).1 hu
    have hfirst := firstOfD κ hirr hm hρ (hfamily.1 C hC) hD hf
    refine ⟨⟨C, u * v, hC, Or.inl rfl, (P1FCP.pf_sub_iff κ f C _).2 hf⟩, ?_⟩
    intro hp
    obtain ⟨A, z, hA, hAC, hsub⟩ := prev_iff.mp hp
    have he : A ≠ C := fun e => lex_self ρ C (e ▸ hAC)
    have hCA := hfirst.2.2 A (hfamily.1 A hA) (pf_le.mp hsub).1 he
    exact HXP1T51BAux.P1MIN3.lexLt_asymm ρ A C hAC hCA

private theorem facet_outside (hfamily : Admissible (κ := κ) (m := m) ρ family)
    {C : Finset Λ} (hC : family C) (z : W) : ¬ InPrev κ ρ family C (pf κ C z) := by
  intro h
  obtain ⟨A, v, hA, hAC, hle⟩ := prev_iff.mp h
  have hCA := (pf_le.mp hle).1
  have he : C = A := Finset.eq_of_subset_of_card_le hCA (by rw [(hfamily.1 _ hC).2, (hfamily.1 _ hA).2])
  subst A
  exact lex_self ρ C hAC

private theorem int_sum {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ n : ℤ, f i = n) : ∃ n : ℤ, (∑ i ∈ s, f i) = n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := hf a (Finset.mem_insert_self _ _)
    obtain ⟨y, hy⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨x + y, by rw [Finset.sum_insert ha, hx, hy, Int.cast_add]⟩

private theorem int_mul {a b : ℚ} (ha : ∃ n : ℤ, a = n) (hb : ∃ n : ℤ, b = n) :
    ∃ n : ℤ, a * b = n := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x * y, (Int.cast_mul x y).symm⟩

private theorem int_sign (k : ℕ) : ∃ n : ℤ, (-1 : ℚ) ^ k = n :=
  ⟨(-1) ^ k, by push_cast; rfl⟩

private theorem block_cycle (hfamily : Admissible (κ := κ) (m := m) ρ family)
    (h712 : REL712 cs κ m ρ family) {C : Finset Λ} (hC : family C) (u : W) :
    IsRelCh κ ρ family C ((Fintype.card B : ℤ) - 1) (aB cs κ m ρ C u) ∧
      relBdy cs κ m ρ family C (aB cs κ m ρ C u) = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro S
    unfold aB
    apply int_sum
    intro z _
    split_ifs
    · exact int_sign (cs.length z)
    · exact ⟨0, by simp⟩
  · intro S hS
    obtain ⟨z, _, rfl⟩ := aB_support hS
    refine ⟨⟨C, z, hC, Or.inl rfl, Finset.Subset.rfl⟩, facet_outside hfamily hC z, ?_⟩
    rw [P1FCP.pf_card, (hfamily.1 C hC).2]
    ring
  · funext T
    unfold relBdy
    split_ifs with h
    · rfl
    · exact not_ne_iff.mp (mt ((h712 C u hC).1 T) h)

private theorem block_value (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    {C : Finset Λ} (hC : IsCl κ m C) (u z : W) :
    aB cs κ m ρ C u (pf κ C z) =
      if u⁻¹ * z ∈ P1C53B.WF cs κ (Dset κ m ρ C) then ε z else 0 :=
  aB_on_facet hirr hm hρ hC u z

private theorem int_sub {a b : ℚ} (ha : ∃ n : ℤ, a = n) (hb : ∃ n : ℤ, b = n) :
    ∃ n : ℤ, a - b = n := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x - y, (Int.cast_sub x y).symm⟩

private theorem int_add {a b : ℚ} (ha : ∃ n : ℤ, a = n) (hb : ∃ n : ℤ, b = n) :
    ∃ n : ℤ, a + b = n := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x + y, (Int.cast_add x y).symm⟩

private theorem boundary_integral {c : Chain} (h : IsIntCh c) : IsIntCh (bdCh cs κ m ρ c) := by
  intro T
  unfold bdCh
  refine int_sum _ _ fun S _ => int_sum _ _ fun x _ => ?_
  split_ifs
  · exact int_mul (int_sign _) (h S)
  · exact ⟨0, by simp⟩

private theorem boundary_face {c : Chain} {T : Face} (h : bdCh cs κ m ρ c T ≠ 0) :
    ∃ S, c S ≠ 0 ∧ T ⊆ S ∧ T.card + 1 = S.card := by
  rw [boundary_incidence] at h
  obtain ⟨S, _, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨x, hx, rfl⟩ := incidence_witness ρ (left_ne_zero_of_mul hS)
  exact ⟨S, right_ne_zero_of_mul hS, Finset.erase_subset _ _, Finset.card_erase_add_one hx⟩

private theorem boundary_at_insert {c : Chain} {T : Face} {x : FussVtx B}
    (hx : x ∉ T) (hU : insert x T ∈ cpfL cs κ m)
    (hc : ∀ S, c S ≠ 0 → T ⊆ S → x ∈ S) :
    bdCh cs κ m ρ c T = sgnV ρ (insert x T) x * c (insert x T) := by
  rw [boundary_incidence, Finset.sum_eq_single_of_mem _ hU]
  · have h := incidence_erase ρ (Finset.mem_insert_self x T)
    rw [Finset.erase_insert hx] at h
    rw [h]
  · intro S _ hn
    by_contra hz
    obtain ⟨y, hy, he⟩ := incidence_witness ρ (left_ne_zero_of_mul hz)
    have hxS := hc S (right_ne_zero_of_mul hz) (he ▸ Finset.erase_subset _ _)
    have hxy : x = y := by
      by_contra hxy
      exact hx (he ▸ Finset.mem_erase.mpr ⟨hxy, hxS⟩)
    subst y
    exact hn (he ▸ (Finset.insert_erase hy).symm)

/-- Attach shelling facets in order. At an interval `[R,F]`, cone its faces from a vertex of
    `F \ R`. A singleton interval has no effect in lower degrees. -/
private theorem fill_facets (hρ : IsLabOrd cs κ m ρ) {N n : ℕ} (F R : ℕ → Face)
    (hF : ∀ i < N, F i ∈ cpfL cs κ m) (hcard : ∀ i < N, (F i).card = n)
    (hrows : ∀ i < N, ∀ S, S ⊆ F i →
      ((∀ j < i, ¬ S ⊆ F j) ↔ R i ⊆ S))
    (q : ℤ) (hq : q < n) :
    ∀ j ≤ N, ∀ c : Chain, IsIntCh c →
      (∀ S, c S ≠ 0 → (S.card : ℤ) = q ∧ ∃ i < j, S ⊆ F i) →
      bdCh cs κ m ρ c = 0 →
      ∃ d : Chain, IsIntCh d ∧
        (∀ S, d S ≠ 0 → (S.card : ℤ) = q + 1 ∧ ∃ i < j, S ⊆ F i) ∧
        bdCh cs κ m ρ d = c := by
  classical
  let D := boundary (κ := κ) (m := m) ρ
  intro j
  induction j with
  | zero =>
    intro _ c _ hc _
    have hzero : c = 0 := funext fun S => by
      by_contra hn
      obtain ⟨_, i, hi, _⟩ := hc S (by simpa using hn)
      omega
    exact ⟨0, fun _ => ⟨0, by simp⟩, by simp, D.map_zero.trans hzero.symm⟩
  | succ j ih =>
    intro hj c hcI hc hdc
    have hjN : j < N := by omega
    by_cases hnew : ∃ x ∈ F j, x ∉ R j
    · obtain ⟨x, hx, hxR⟩ := hnew
      let v : Chain := fun S =>
        if S ⊆ F j ∧ R j ⊆ S ∧ x ∈ S then sgnV ρ S x * c (S.erase x) else 0
      have hvI : IsIntCh v := by
        intro S
        dsimp [v]
        split_ifs
        · exact int_mul (int_sign _) (hcI _)
        · exact ⟨0, by simp⟩
      have hv (S : Face) (hS : v S ≠ 0) :
          S ⊆ F j ∧ R j ⊆ S ∧ x ∈ S ∧ (S.card : ℤ) = q + 1 := by
        have hh : S ⊆ F j ∧ R j ⊆ S ∧ x ∈ S := by
          by_contra hh
          exact hS (ite_eq_right hh)
        have hval : v S = sgnV ρ S x * c (S.erase x) := ite_eq_left hh
        have hcardS := (hc _ (right_ne_zero_of_mul (hval ▸ hS))).1
        refine ⟨hh.1, hh.2.1, hh.2.2, ?_⟩
        have h := Finset.card_erase_add_one hh.2.2
        omega
      let e := c - D v
      have heI : IsIntCh e := fun S => int_sub (hcI S) (boundary_integral (cs := cs)
        (κ := κ) (m := m) (ρ := ρ) hvI S)
      have hde : D e = 0 := by
        change D (c - D v) = 0
        rw [map_sub, show D c = 0 from hdc, show D (D v) = 0 from boundary_square hρ v, sub_zero]
      have he (S : Face) (hS : e S ≠ 0) : (S.card : ℤ) = q ∧ ∃ i < j + 1, S ⊆ F i := by
        by_cases hcS : c S = 0
        · have hn : bdCh cs κ m ρ v S ≠ 0 := fun hb => hS (by
            change c S - bdCh cs κ m ρ v S = 0
            rw [hcS, hb, sub_zero])
          obtain ⟨U, hU, hs, hcardU⟩ := boundary_face hn
          exact ⟨by have hu := (hv U hU).2.2.2; omega, j, by omega, hs.trans (hv U hU).1⟩
        · exact hc S hcS
      have e_without (T : Face) (hT : T ⊆ F j) (hRT : R j ⊆ T) (hxT : x ∉ T) : e T = 0 := by
        have hU : insert x T ⊆ F j := Finset.insert_subset_iff.mpr ⟨hx, hT⟩
        have hRT' : R j ⊆ insert x T := hRT.trans (Finset.subset_insert _ _)
        have hmem := (P1FCP.cpfL_isComplex cs κ m).2 _ (hF j hjN) _ hU
        have hb := boundary_at_insert (ρ := ρ) hxT hmem (fun S hS _ => (hv S hS).2.2.1)
        have hv' : v (insert x T) = sgnV ρ (insert x T) x * c T := by
          dsimp [v]
          rw [ite_eq_left ⟨hU, hRT', Finset.mem_insert_self _ _⟩, Finset.erase_insert hxT]
        change c T - bdCh cs κ m ρ v T = 0
        rw [hb, hv', ← mul_assoc, show sgnV ρ (insert x T) x * sgnV ρ (insert x T) x = 1
          from sign_sq _, one_mul, sub_self]
      have e_new (S : Face) (hS : S ⊆ F j) (hRS : R j ⊆ S) : e S = 0 := by
        by_cases hxS : x ∈ S
        · let T := S.erase x
          have hTS : T ⊆ S := Finset.erase_subset _ _
          have hRT : R j ⊆ T := fun y hy => Finset.mem_erase.mpr
            ⟨fun e => hxR (e ▸ hy), hRS hy⟩
          have hn := (hrows j hjN T (hTS.trans hS)).2 hRT
          have hmem : insert x T ∈ cpfL cs κ m := by
            rw [show insert x T = S from Finset.insert_erase hxS]
            exact (P1FCP.cpfL_isComplex cs κ m).2 _ (hF j hjN) _ hS
          have hb := boundary_at_insert (Finset.notMem_erase x S) hmem (c := e) (ρ := ρ) (by
            intro U hU hTU
            obtain ⟨_, i, hi, hUF⟩ := he U hU
            have hei : i = j := by
              by_contra hij
              exact hn i (by omega) (hTU.trans hUF)
            subst i
            by_contra hxU
            exact hU (e_without U hUF (hRT.trans hTU) hxU))
          rw [show insert x T = S from Finset.insert_erase hxS] at hb
          exact (mul_eq_zero.mp (hb.symm.trans (congrFun hde T))).resolve_left (pow_ne_zero _ (by norm_num))
        · exact e_without S hS hRS hxS
      obtain ⟨d, hdI, hd, hdD⟩ := ih (by omega) e heI (by
        intro S hS
        obtain ⟨hS', i, hi, hSF⟩ := he S hS
        refine ⟨hS', ?_⟩
        by_cases hi' : i < j
        · exact ⟨i, hi', hSF⟩
        · have hei : i = j := by omega
          subst i
          by_contra! hnone
          exact hS (e_new S hSF ((hrows j hjN S hSF).1 hnone))) hde
      refine ⟨d + v, fun S => int_add (hdI S) (hvI S), ?_, ?_⟩
      · intro S hS
        by_cases hz : v S = 0
        · obtain ⟨hsize, i, hi, hSF⟩ := hd S (by simpa [Pi.add_apply, hz] using hS)
          exact ⟨hsize, i, by omega, hSF⟩
        · exact ⟨(hv S hz).2.2.2, j, by omega, (hv S hz).1⟩
      · change D (d + v) = c
        rw [map_add, show D d = e from hdD, sub_add_cancel]
    · obtain ⟨d, hdI, hd, hbd⟩ := ih (by omega) c hcI (by
        intro S hS
        obtain ⟨hsize, i, hi, hSF⟩ := hc S hS
        refine ⟨hsize, ?_⟩
        by_cases hi' : i < j
        · exact ⟨i, hi', hSF⟩
        · have hi' : i = j := by omega
          subst i
          by_contra! hnone
          have hRS := (hrows j hjN S hSF).1 hnone
          have hFS : F j ⊆ S := by
            intro x hx
            by_contra hn
            exact hnew ⟨x, hx, fun hxR => hn (hRS hxR)⟩
          have h := Finset.card_le_card hFS
          have hjc := hcard j hjN
          omega) hdc
      exact ⟨d, hdI, fun S hS => by
        obtain ⟨hsize, i, hi, hSF⟩ := hd S hS
        exact ⟨hsize, i, by omega, hSF⟩, hbd⟩

private theorem family_intervals (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hfamily : Admissible (κ := κ) (m := m) ρ family) (K : Finset Face)
    (memK : ∀ S, S ∈ K ↔ InAll κ family S) :
    SHL.IvShell K (Fintype.card B) := by
  classical
  by_cases hnon : ∃ A, family A
  · let Γ := (gammaP κ m).filter family
    have memΓ (A : Finset Λ) : A ∈ Γ ↔ family A := by
      simp only [Γ, Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨(hfamily.1 A h).1, h⟩⟩
    let _ : Fintype W := Fintype.ofFinite W
    let I := (↥Γ) × W
    let F (p : I) := pf κ p.1.1 p.2
    let R (p : I) := pf κ (Tset cs κ m ρ p.1.1 p.2) p.2
    let key (p : I) : List ℕ ×ₗ ℕ := toLex ((p.1.1.image ρ).sort (· ≤ ·), cs.length p.2)
    have inK (S : Face) : S ∈ K ↔ ∃ p : I, S ⊆ F p := by
      rw [memK]
      constructor
      · rintro ⟨A, z, hA, hS⟩
        exact ⟨(⟨A, (memΓ A).2 hA⟩, z), hS⟩
      · rintro ⟨p, hp⟩
        exact ⟨p.1.1, p.2, (memΓ _).1 p.1.2, hp⟩
    have complex : IsComplex K := by
      obtain ⟨A, hA⟩ := hnon
      exact ⟨(memK ∅).2 ⟨A, 1, hA, Finset.empty_subset _⟩, fun S hS T hTS => by
        obtain ⟨p, hp⟩ := (inK S).1 hS
        exact (inK T).2 ⟨p, hTS.trans hp⟩⟩
    have cl (p : I) : IsCl κ m p.1.1 := hfamily.1 _ ((memΓ _).1 p.1.2)
    have lex_key {p q : I} (h : lexLt ρ p.1.1 q.1.1) : key p < key q :=
      Prod.Lex.toLex_lt_toLex.2 (Or.inl (List.lex_lt.1 h))
    have len_key {p q : I} (hC : p.1.1 = q.1.1) (h : cs.length p.2 < cs.length q.2) :
        key p < key q :=
      Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [hC], h⟩)
    apply P1MK.shell_of_key K complex _ F R key
    · exact fun p => (P1FCP.pf_card κ _ _).trans (cl p).2
    · exact fun p => (inK _).2 ⟨p, Finset.Subset.rfl⟩
    · exact fun p => (P1FCP.pf_sub_iff κ _ _ _).2 (P1FCP.Tset_sub cs κ m ρ _ _)
    · exact fun S => (inK S).1
    · intro p S hS hR
      obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf κ _ _ S hS
      obtain ⟨A, hA, hfirst⟩ := hfamily.2 _ f ((memΓ _).1 p.1.2) hf
      rcases smaller_coordinate κ hirr hm hρ (cl p) hf hfirst p.2
          (fun h => hR ((P1FCP.pf_sub_iff κ _ _ _).2 h)) with hlt | ⟨u, hu, hsub⟩
      · let a : I := (⟨A, (memΓ A).2 hA⟩, p.2)
        exact ⟨a, lex_key hlt, (P1FCP.pf_sub_iff κ _ _ _).2 hfirst.2.1⟩
      · let a : I := (p.1, u)
        exact ⟨a, len_key rfl hu, hsub⟩
    · intro p S hS hR a ha
      obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf κ _ _ S hS
      obtain ⟨hC | hC, hz | hz⟩ := least_coordinates κ hirr hm hρ (cl p) (cl a) hf
        ((P1FCP.pf_sub_iff κ _ _ _).1 hR) ha
      · exact Or.inl (Prod.ext (Subtype.ext hC.symm) hz)
      · exact Or.inr (len_key hC hz)
      · exact Or.inr (lex_key hC)
      · exact Or.inr (lex_key hC)
  · refine ⟨0, fun _ => ∅, fun _ => ∅, by simp, ?_⟩
    intro S hS
    obtain ⟨A, _, hA, _⟩ := (memK S).1 hS
    exact (hnon ⟨A, hA⟩).elim

private theorem family_fill (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hfamily : Admissible (κ := κ) (m := m) ρ family) {q : ℤ} (hq : q < Fintype.card B)
    {c : Chain} (hcI : IsIntCh c)
    (hc : ∀ S, c S ≠ 0 → InAll κ family S ∧ (S.card : ℤ) = q)
    (hbc : bdCh cs κ m ρ c = 0) :
    ∃ d : Chain, IsIntCh d ∧ (∀ S, d S ≠ 0 → InAll κ family S ∧ (S.card : ℤ) = q + 1) ∧
      bdCh cs κ m ρ d = c := by
  let K := (cpfL cs κ m).filter (InAll κ family)
  have memK (S : Face) : S ∈ K ↔ InAll κ family S := by
    simp only [K, Finset.mem_filter]
    refine ⟨And.right, ?_⟩
    rintro ⟨A, z, hA, hS⟩
    exact ⟨(P1FCP.cpfL_isComplex cs κ m).2 _ (pf_mem (hfamily.1 A hA).1 z) _ hS, A, z, hA, hS⟩
  obtain ⟨N, F, R, rows, cover⟩ := family_intervals hirr hm hρ hfamily K memK
  have fK (i : ℕ) (hi : i < N) : F i ∈ K :=
    (((rows i hi).2.2 _ (Finset.Subset.refl _)).2 (rows i hi).2.1).1
  have subK (i : ℕ) (hi : i < N) (S : Face) (hS : S ⊆ F i) : S ∈ K := by
    obtain ⟨A, z, hA, hF⟩ := (memK _).1 (fK i hi)
    exact (memK _).2 ⟨A, z, hA, hS.trans hF⟩
  obtain ⟨d, hdI, hd, hb⟩ := fill_facets hρ F R
    (fun i hi => (Finset.mem_filter.mp (fK i hi)).1)
    (fun i hi => (rows i hi).1)
    (fun i hi S hS => by simpa only [subK i hi S hS, true_and] using (rows i hi).2.2 S hS)
    q hq N le_rfl c hcI (fun S hS => ⟨(hc S hS).2, cover _ ((memK _).2 (hc S hS).1)⟩) hbc
  refine ⟨d, hdI, ?_, hb⟩
  intro S hS
  obtain ⟨hcard, i, hi, hSF⟩ := hd S hS
  exact ⟨(memK _).1 (subK i hi S hSF), hcard⟩

private theorem admissible_cut (hfamily : Admissible (κ := κ) (m := m) ρ family)
    (p : Finset Λ → Prop) (hp : ∀ A C, p C → lexLt ρ A C → p A) :
    Admissible (κ := κ) (m := m) ρ (fun A => family A ∧ p A) := by
  refine ⟨fun A hA => hfamily.1 A hA.1, ?_⟩
  intro C f hC hf
  obtain ⟨A, hA, hfirst⟩ := hfamily.2 C f hC.1 hf
  by_cases he : C = A
  · exact ⟨A, ⟨hA, he ▸ hC.2⟩, hfirst⟩
  · exact ⟨A, ⟨hA, hp A C hC.2 (hfirst.2.2 C (hfamily.1 C hC.1) hf he)⟩, hfirst⟩

private theorem inSig_iff {C : Finset Λ} {S : Face} :
    InSig κ ρ family C S ↔ InAll κ (fun A => family A ∧ (A = C ∨ lexLt ρ A C)) S := by
  constructor
  · rintro ⟨A, u, hA, hAC, hS⟩
    exact ⟨A, u, ⟨hA, hAC⟩, hS⟩
  · rintro ⟨A, u, ⟨hA, hAC⟩, hS⟩
    exact ⟨A, u, hA, hAC, hS⟩

private theorem inPrev_iff {C : Finset Λ} {S : Face} :
    InPrev κ ρ family C S ↔ InAll κ (fun A => family A ∧ lexLt ρ A C) S := by
  rw [prev_iff]
  constructor
  · rintro ⟨A, u, hA, hAC, hS⟩
    exact ⟨A, u, ⟨hA, hAC⟩, hS⟩
  · rintro ⟨A, u, ⟨hA, hAC⟩, hS⟩
    exact ⟨A, u, hA, hAC, hS⟩

private theorem inPrev_sub {C : Finset Λ} {S T : Face}
    (hS : InPrev κ ρ family C S) (hTS : T ⊆ S) : InPrev κ ρ family C T := by
  obtain ⟨U, hU, hS⟩ := hS
  exact ⟨U, hU, hTS.trans hS⟩

private theorem prev_in_sig {C : Finset Λ} {S : Face}
    (hS : InPrev κ ρ family C S) : InSig κ ρ family C S := by
  obtain ⟨A, u, hA, hAC, hS⟩ := prev_iff.mp hS
  exact ⟨A, u, hA, Or.inr hAC, hS⟩

private theorem restr_boundary (C : Finset Λ) (c : Chain) :
    relBdy cs κ m ρ family C (restrOut κ ρ family C c) =
      restrOut κ ρ family C (bdCh cs κ m ρ c) := by
  funext T
  by_cases hp : InPrev κ ρ family C T
  · simp only [relBdy, restrOut, ite_eq_left hp]
  · simp only [relBdy, restrOut, ite_eq_right hp, boundary_incidence]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : InPrev κ ρ family C S
    · have hzero : incidence ρ S T = 0 := by
        by_contra h
        obtain ⟨x, hx, rfl⟩ := incidence_witness ρ h
        exact hp (inPrev_sub hS (Finset.erase_subset x S))
      simp [hzero]
    · rw [ite_eq_right hS]

private theorem restr_rel {C : Finset Λ} {k : ℤ} {c : Chain} (hcI : IsIntCh c)
    (hc : ∀ S, c S ≠ 0 → InSig κ ρ family C S ∧ (S.card : ℤ) = k + 1) :
    IsRelCh κ ρ family C k (restrOut κ ρ family C c) := by
  refine ⟨?_, ?_⟩
  · intro S
    unfold restrOut
    split_ifs
    · exact ⟨0, by simp⟩
    · exact hcI S
  · intro S hS
    unfold restrOut at hS
    split_ifs at hS with hp
    · exact (hS rfl).elim
    · exact ⟨(hc S hS).1, hp, (hc S hS).2⟩

private theorem restrict_rel_self {C : Finset Λ} {k : ℤ} {c : Chain}
    (hc : IsRelCh κ ρ family C k c) : restrOut κ ρ family C c = c := by
  funext S
  unfold restrOut
  split_ifs with hp
  · exact (not_ne_iff.mp (fun hn => (hc.2 S hn).2.1 hp)).symm
  · rfl

private theorem lift_relative (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hfamily : Admissible (κ := κ) (m := m) ρ family) {C : Finset Λ} {k : ℤ}
    (hk : k ≤ (Fintype.card B : ℤ) - 1) {c : Chain} (hc : IsRelCh κ ρ family C k c)
    (hbc : relBdy cs κ m ρ family C c = 0) :
    ∃ z : Chain, IsIntCh z ∧ (∀ S, z S ≠ 0 → InSig κ ρ family C S ∧ (S.card : ℤ) = k + 1) ∧
      bdCh cs κ m ρ z = 0 ∧ restrOut κ ρ family C z = c := by
  have hadm := admissible_cut hfamily (fun A => lexLt ρ A C) fun _ _ h₁ h₂ => lex_trans h₂ h₁
  obtain ⟨d, hdI, hd, hbd⟩ := family_fill hirr hm hρ hadm (q := k) (by omega)
    (boundary_integral hc.1) (by
      intro S hS
      refine ⟨inPrev_iff.mp ?_, ?_⟩
      · by_contra hp
        have hb := congrFun hbc S
        simp only [relBdy, ite_eq_right hp, Pi.zero_apply] at hb
        exact hS hb
      · obtain ⟨U, hU, _, hsize⟩ := boundary_face hS
        have hh := (hc.2 U hU).2.2
        omega) (boundary_square hρ c)
  let D := boundary (κ := κ) (m := m) ρ
  refine ⟨c - d, fun S => int_sub (hc.1 S) (hdI S), ?_, ?_, ?_⟩
  · intro S hS
    by_cases h : c S = 0
    · have hh := hd S (by simpa [Pi.sub_apply, h] using hS)
      exact ⟨prev_in_sig (inPrev_iff.mpr hh.1), hh.2⟩
    · exact ⟨(hc.2 S h).1, (hc.2 S h).2.2⟩
  · change D (c - d) = 0
    rw [map_sub, show D d = D c from hbd, sub_self]
  · funext S
    by_cases hp : InPrev κ ρ family C S
    · have hcS : c S = 0 := not_ne_iff.mp (fun hn => (hc.2 S hn).2.1 hp)
      simp only [restrOut, ite_eq_left hp, hcS]
    · have hdS : d S = 0 := not_ne_iff.mp (fun hn => hp (inPrev_iff.mpr (hd S hn).1))
      simp only [restrOut, ite_eq_right hp, Pi.sub_apply, hdS, sub_zero]

private theorem relative_exact (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hfamily : Admissible (κ := κ) (m := m) ρ family) (C : Finset Λ)
    (k : ℤ) (hk : k ≠ (Fintype.card B : ℤ) - 1) (c : Chain)
    (hc : IsRelCh κ ρ family C k c) (hbc : relBdy cs κ m ρ family C c = 0) :
    ∃ d, IsRelCh κ ρ family C (k + 1) d ∧ relBdy cs κ m ρ family C d = c := by
  by_cases hl : k < (Fintype.card B : ℤ) - 1
  · obtain ⟨z, hzI, hz, hbz, hrest⟩ :=
      lift_relative hirr hm hρ hfamily (by omega) hc hbc
    have hadm := admissible_cut hfamily (fun A => A = C ∨ lexLt ρ A C) (by
      intro A C' hC' hAC'
      rcases hC' with rfl | hC'
      · exact Or.inr hAC'
      · exact Or.inr (lex_trans hAC' hC'))
    obtain ⟨d, hdI, hd, hbd⟩ := family_fill hirr hm hρ hadm (q := k + 1) (by omega)
      hzI (fun S hS => ⟨inSig_iff.mp (hz S hS).1, (hz S hS).2⟩) hbz
    refine ⟨restrOut κ ρ family C d, restr_rel hdI (fun S hS => ⟨inSig_iff.mpr (hd S hS).1, (hd S hS).2⟩), ?_⟩
    rw [restr_boundary, hbd, hrest]
  · have hzero : c = 0 := funext fun S => by
      by_contra hn
      obtain ⟨⟨A, u, hA, _, hS⟩, _, hcard⟩ := hc.2 S (by simpa using hn)
      have hle := Finset.card_le_card hS
      rw [P1FCP.pf_card, (hfamily.1 A hA).2] at hle
      omega
    refine ⟨0, ⟨fun _ => ⟨0, by simp⟩, by simp⟩, ?_⟩
    have hb0 : bdCh cs κ m ρ (0 : Chain) = 0 := (boundary (κ := κ) (m := m) ρ).map_zero
    rw [hzero]
    funext S
    simp [relBdy, hb0]

theorem absolute_cycles (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hfamily : Admissible (κ := κ) (m := m) ρ family) : RED714 cs κ m ρ family := by
  refine ⟨?_, ?_⟩
  · intro k hk c hc hbc
    obtain ⟨d, hdI, hd, hbd⟩ := family_fill hirr hm hρ hfamily (q := k + 1) (by omega) hc.1 hc.2 hbc
    exact ⟨d, ⟨hdI, hd⟩, hbd⟩
  · intro C hC
    refine ⟨?_, ?_⟩
    · intro w c hc
      refine ⟨fun S => hc.1 _, ?_, ?_⟩
      · intro S hS
        rw [act_apply] at hS
        obtain ⟨⟨A, u, hA, hAC, hsub⟩, hcard⟩ := hc.2.1 _ hS
        change move (cs := cs) w⁻¹ S ⊆ pf κ A u at hsub
        have hsub' := Finset.image_subset_image (f := P1FCP.tk cs w) hsub
        change move (cs := cs) w (move (cs := cs) w⁻¹ S) ⊆ move (cs := cs) w (pf κ A u) at hsub'
        have e : move (cs := cs) w (move (cs := cs) w⁻¹ S) = S := by
          simpa only [inv_inv] using move_inv (cs := cs) w⁻¹ S
        rw [e, move_pf] at hsub'
        exact ⟨⟨A, w * u, hA, hAC, hsub'⟩, by
          rw [Finset.card_image_of_injective _ (P1FCP.tk_inj cs w⁻¹)] at hcard
          exact hcard⟩
      · rw [bd_act, hc.2.2]
        rfl
    · intro c hc hbc
      obtain ⟨z, hzI, hz, hbz, hrest⟩ := lift_relative hirr hm hρ hfamily le_rfl hc hbc
      exact ⟨z, ⟨hzI, fun S hS => ⟨(hz S hS).1, by have hh := (hz S hS).2; omega⟩, hbz⟩, hrest⟩

private theorem top_facet (hfamily : Admissible (κ := κ) (m := m) ρ family)
    {C : Finset Λ} {S : Face} (hS : InSig κ ρ family C S) (hcard : S.card = Fintype.card B) :
    ∃ A u, family A ∧ (A = C ∨ lexLt ρ A C) ∧ S = pf κ A u := by
  obtain ⟨A, u, hA, hAC, hsub⟩ := hS
  refine ⟨A, u, hA, hAC, Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [P1FCP.pf_card, (hfamily.1 A hA).2, hcard]

private theorem same_coset_test {D : Finset Λ} {u v : W}
    (h : u⁻¹ * v ∈ P1C53B.WF cs κ D) (z : W) :
    u⁻¹ * z ∈ P1C53B.WF cs κ D ↔ v⁻¹ * z ∈ P1C53B.WF cs κ D := by
  constructor
  · intro hz
    simpa [mul_inv_rev, mul_assoc] using wf_mul (wf_inv h) hz
  · intro hz
    simpa [mul_assoc] using wf_mul h hz

private theorem block_equal (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    {C : Finset Λ} (hC : IsCl κ m C) (u v : W) :
    aB cs κ m ρ C u = aB cs κ m ρ C v ↔ u⁻¹ * v ∈ P1C53B.WF cs κ (Dset κ m ρ C) := by
  constructor
  · intro h
    have hv := congrFun h (pf κ C v)
    have hvv : v⁻¹ * v ∈ P1C53B.WF cs κ (Dset κ m ρ C) := by
      simpa using wf_one (κ := κ) (Dset κ m ρ C)
    rw [block_value hirr hm hρ hC u v, block_value hirr hm hρ hC v v, ite_eq_left hvv] at hv
    by_contra hn
    rw [ite_eq_right hn] at hv
    exact (pow_ne_zero _ (by norm_num) : ε v ≠ 0) hv.symm
  · intro h
    have he : coset (κ := κ) (Dset κ m ρ C) u = coset (κ := κ) (Dset κ m ρ C) v := by
      ext z
      simp only [coset_mem]
      exact same_coset_test h z
    funext S
    rw [aB_sum, aB_sum, he]

private theorem block_independent (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    {C : Finset Λ} (hC : IsCl κ m C) (s : Finset W) (x : W → ℤ)
    (hdist : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → u⁻¹ * v ∉ P1C53B.WF cs κ (Dset κ m ρ C))
    (h : ∑ u ∈ s, (x u : ℚ) • aB cs κ m ρ C u = 0) :
    ∀ u ∈ s, x u = 0 := by
  intro u hu
  have he := congrFun h (pf κ C u)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  rw [Finset.sum_eq_single_of_mem u hu] at he
  · rw [block_value hirr hm hρ hC, ite_eq_left (by simpa using wf_one (κ := κ) (Dset κ m ρ C))] at he
    have hx := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (by norm_num))
    exact_mod_cast hx
  · intro v hv hne
    rw [block_value hirr hm hρ hC, ite_eq_right (hdist v hv u hu hne), mul_zero]

private theorem block_spanning (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hfamily : Admissible (κ := κ) (m := m) ρ family) {C : Finset Λ} (hC : family C) (c : Chain)
    (hc : IsRelCh κ ρ family C ((Fintype.card B : ℤ) - 1) c)
    (hbc : relBdy cs κ m ρ family C c = 0) :
    ∃ (s : Finset W) (x : W → ℤ), c = ∑ u ∈ s, (x u : ℚ) • aB cs κ m ρ C u := by
  let _ : Fintype W := Fintype.ofFinite W
  have cl := hfamily.1 C hC
  obtain ⟨b, _, hb, hbb, hrest⟩ := lift_relative hirr hm hρ hfamily le_rfl hc hbc
  obtain ⟨a, ha⟩ := relative_coefficients hirr hm hρ hfamily hC b (by
    intro S hS
    obtain ⟨hSig, hsize⟩ := hb S hS
    obtain ⟨A, u, hA, hAC, e⟩ := top_facet hfamily hSig (by omega)
    refine ⟨A, u, hA, ?_, e⟩
    rcases hAC with rfl | hlt
    · exact lex_self ρ _
    · exact fun hh => HXP1T51BAux.P1MIN3.lexLt_asymm ρ A C hlt hh) hbb
  have values (z : W) : c (pf κ C z) = ∑ u : W, a u * aB cs κ m ρ C u (pf κ C z) := by
    have he := congrFun hrest (pf κ C z)
    simp only [restrOut, ite_eq_right (facet_outside hfamily hC z)] at he
    exact he.symm.trans (ha z)
  let G := P1C53B.WF cs κ (Dset κ m ρ C)
  let H : Subgroup W := P1BLK.stdPar cs κ C (C \ Dset κ m ρ C)
  have hH : (G : Set W) = (H : Set W) :=
    HXP1BLKAux.cor32g B W M cs hirr κ m hm ρ hρ C _ cl (Finset.Subset.refl _) D_subset
  let π : W → W ⧸ H := fun u => (u : W ⧸ H)
  let rep (z : W) : W := (π z).out
  have rep_eq (z : W) : π (rep z) = π z := Quotient.out_eq _
  have coset_eq (u z : W) : π u = π z ↔ u⁻¹ * z ∈ G := by
    rw [show π u = π z ↔ u⁻¹ * z ∈ H from QuotientGroup.eq]
    change u⁻¹ * z ∈ (H : Set W) ↔ u⁻¹ * z ∈ (G : Set W)
    rw [hH]
  let s : Finset W := Finset.univ.filter (fun u => rep u = u)
  have rep_mem (z : W) : rep z ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg (fun q : W ⧸ H => q.out) (rep_eq z)⟩
  let x : W → ℤ := fun u => (-1 : ℤ) ^ cs.length u * Classical.choose (hc.1 (pf κ C u))
  have cast_x (z : W) : (x z : ℚ) = ε z * c (pf κ C z) := by
    dsimp [x]
    push_cast
    rw [← Classical.choose_spec (hc.1 (pf κ C z))]
  have signed (z : W) : ε z * c (pf κ C z) = ∑ u : W, if u⁻¹ * z ∈ G then a u else 0 := by
    rw [values z, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [block_value hirr hm hρ cl]
    change ε z * (a u * (if u⁻¹ * z ∈ G then ε z else 0)) =
      if u⁻¹ * z ∈ G then a u else 0
    by_cases h : u⁻¹ * z ∈ G
    · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, mul_comm (ε z) (a u),
        mul_assoc, sign_sq, mul_one]
    · simp only [ite_eq_right h, mul_zero]
  have coeff (z : W) : ε z * c (pf κ C z) = (x (rep z) : ℚ) := by
    rw [signed z, cast_x, signed (rep z)]
    apply Finset.sum_congr rfl
    intro u _
    simp only [← coset_eq, rep_eq]
  refine ⟨s, x, ?_⟩
  funext S
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hS : ∃ z, S = pf κ C z
  · obtain ⟨z, rfl⟩ := hS
    rw [Finset.sum_eq_single_of_mem (rep z) (rep_mem z)]
    · have hz : (rep z)⁻¹ * z ∈ G := (coset_eq _ _).mp (rep_eq z)
      rw [block_value hirr hm hρ cl, ite_eq_left hz, ← coeff z, mul_right_comm, sign_sq, one_mul]
    · intro u hu hne
      have hn : u⁻¹ * z ∉ G := by
        intro hh
        have he := congrArg (fun q : W ⧸ H => q.out) ((coset_eq _ _).mpr hh)
        exact hne ((Finset.mem_filter.mp hu).2.symm.trans he)
      rw [block_value hirr hm hρ cl, ite_eq_right hn, mul_zero]
  · have hcS : c S = 0 := by
      by_contra hn
      obtain ⟨A, z, hA, hAC, e⟩ := top_facet hfamily (hc.2 S hn).1 (by have hh := (hc.2 S hn).2.2; omega)
      rcases hAC with rfl | hlt
      · exact hS ⟨z, e⟩
      · exact (hc.2 S hn).2.1 (prev_iff.mpr ⟨A, z, hA, hlt, e.le⟩)
    rw [hcS]
    symm
    apply Finset.sum_eq_zero
    intro u _
    have hzero : aB cs κ m ρ C u S = 0 := by
      by_contra hn
      obtain ⟨z, _, e⟩ := aB_support hn
      exact hS ⟨z, e⟩
    rw [hzero, mul_zero]

theorem relative_homology (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hfamily : Admissible (κ := κ) (m := m) ρ family) : REL713 cs κ m ρ family := by
  intro C hC
  refine ⟨relative_exact hirr hm hρ hfamily C, ?_, ?_, ?_, block_spanning hirr hm hρ hfamily hC⟩
  · exact block_cycle hfamily (HXP1HOMAux.relative_boundary hirr hm hρ hfamily) hC
  · exact block_equal hirr hm hρ (hfamily.1 C hC)
  · exact block_independent hirr hm hρ (hfamily.1 C hC)

private theorem full_case (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ) :
    FAC711 cs κ m ρ (IsCl κ m) ∧ REL713 cs κ m ρ (IsCl κ m) ∧ RED714 cs κ m ρ (IsCl κ m) := by
  have h := full_admissible hirr hm hρ
  exact ⟨faces_outside hirr hm hρ h, relative_homology hirr hm hρ h, absolute_cycles hirr hm hρ h⟩

private theorem positive_case (hirr : IsIrreducible M) (hm : 1 ≤ m)
    (hρ : IsLabOrd cs (P1T51B.swapC κ) m ρ) :
    FAC711 cs (P1T51B.swapC κ) m ρ (Fam κ m) ∧ REL713 cs (P1T51B.swapC κ) m ρ (Fam κ m) ∧
      RED714 cs (P1T51B.swapC κ) m ρ (Fam κ m) := by
  have h := positive_admissible hirr hm hρ
  exact ⟨faces_outside hirr hm hρ h, relative_homology hirr hm hρ h, absolute_cycles hirr hm hρ h⟩

end

end HXP1RELAux

theorem P1REL.unitProof_P1REL : P1REL.UNIT_P1REL := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  exact ⟨HXP1RELAux.full_case hirr hm hρ, HXP1RELAux.positive_case hirr hm hρ'⟩
