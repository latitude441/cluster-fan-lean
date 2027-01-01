/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1rel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1I72

open F1 F16 FUSS P1OF P1HOM P1REL

/-- The action `g * c = det(g) g c` on chains, `det(g) = (-1)^length(g)`. -/
noncomputable def astCh {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (g : W)
    (c : Finset (FussVtx B) → ℚ) : Finset (FussVtx B) → ℚ :=
  (-1 : ℚ) ^ cs.length g • actCh cs g c

/-- Two pairs `(C, u)`, `(C', u')` are the same block `B(C, uG)`: `C = C'` and `u⁻¹ u' ∈ W_{D(C)}`. -/
def BlkEq {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (p q : Finset ((B →₀ ℝ) × ℕ) × W) : Prop :=
  p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ P1C53B.WF cs κ (Dset κ m ρ p.1)

open Classical in
/-- The specification of the recursive construction of the printed statement, for the data `d0`, `d`, `x`, `β`. -/
def SpecZ {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (d0 d : Finset ((B →₀ ℝ) × ℕ) → Finset (FussVtx B) → ℚ)
    (x : Finset ((B →₀ ℝ) × ℕ) → W → Finset ((B →₀ ℝ) × ℕ) → W → ℤ)
    (β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ) : Prop :=
  ∀ C : Finset ((B →₀ ℝ) × ℕ), Fam C →
    -- d^0_i: an integral (n-1)-chain of Σ_{i-1} with ∂ d^0_i = -∂ a_{B_i}, B_i = B(C, G) (u = 1)
    (IsIntCh (d0 C) ∧ (∀ S, d0 C S ≠ 0 → S ∈ facBefore κ ρ Fam C) ∧
      bdCh cs κ m ρ (d0 C) = fun T => -(bdCh cs κ m ρ (aB cs κ m ρ C 1) T)) ∧
    -- x_B(g) depends only on the block
    (∀ (g : W) (C' : Finset ((B →₀ ℝ) × ℕ)) (u' u'' : W), Fam C' → lexLt ρ C' C →
      u'⁻¹ * u'' ∈ P1C53B.WF cs κ (Dset κ m ρ C') → x C g C' u' = x C g C' u'') ∧
    -- g * d^0_i - d^0_i = Σ_B x_B(g) β_B (g ∈ G_i) over a finite set of earlier blocks, and d_i = d^0_i + Σ_B (min_g x_B(g)) β_B
    ∃ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (mn : Finset ((B →₀ ℝ) × ℕ) × W → ℤ),
      (∀ p ∈ s, Fam p.1 ∧ lexLt ρ p.1 C) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ BlkEq cs κ m ρ p q) ∧
      (∀ (g : W) (C' : Finset ((B →₀ ℝ) × ℕ)) (u' : W), g ∈ P1C53B.WF cs κ (Dset κ m ρ C) → Fam C' → lexLt ρ C' C →
        (∀ q ∈ s, ¬ BlkEq cs κ m ρ (C', u') q) → x C g C' u' = 0) ∧
      (∀ g ∈ P1C53B.WF cs κ (Dset κ m ρ C),
        (fun S => astCh cs g (d0 C) S - d0 C S) = ∑ p ∈ s, (x C g p.1 p.2 : ℚ) • β p.1 p.2) ∧
      (∀ p ∈ s, (∀ g ∈ P1C53B.WF cs κ (Dset κ m ρ C), mn p ≤ x C g p.1 p.2) ∧
        ∃ g ∈ P1C53B.WF cs κ (Dset κ m ρ C), mn p = x C g p.1 p.2) ∧
      d C = d0 C + ∑ p ∈ s, (mn p : ℚ) • β p.1 p.2 ∧
    -- β_{uB_i} = u * (a_{B_i} + d_i)
    (∀ u : W, β C u = astCh cs u (aB cs κ m ρ C 1 + d C))

/-- The printed conclusions for the data `d`, `β`. -/
def ConclZ {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (d : Finset ((B →₀ ℝ) × ℕ) → Finset (FussVtx B) → ℚ)
    (β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ) : Prop :=
  (∀ C : Finset ((B →₀ ℝ) × ℕ), Fam C →
    -- g * d_i = d_i for g in G_i
    (∀ g ∈ P1C53B.WF cs κ (Dset κ m ρ C), astCh cs g (d C) = d C) ∧
    -- β_{uB_i} is well defined
    (∀ u u' : W, u⁻¹ * u' ∈ P1C53B.WF cs κ (Dset κ m ρ C) → β C u = β C u') ∧
    -- β_B - a_B is a chain of Σ_{i-1}
    (∀ (u : W) (S : Finset (FussVtx B)), β C u S - aB cs κ m ρ C u S ≠ 0 → S ∈ facBefore κ ρ Fam C) ∧
    -- each β_B is an integral top cycle, and w β_B = det(w) β_{wB}
    (∀ u : W, IsIntCh (β C u) ∧ IsTopCyc cs κ m ρ Fam (β C u)) ∧
    (∀ (u w : W), actCh cs w (β C u) = (-1 : ℚ) ^ cs.length w • β C (w * u))) ∧
  -- the β_B, B ∈ 𝓑, are a basis of H~_{n-1}(Σ; Z): independent over Z, and spanning the integral top cycles
  (∀ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (y : Finset ((B →₀ ℝ) × ℕ) × W → ℤ),
      (∀ p ∈ s, Fam p.1) → (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ BlkEq cs κ m ρ p q) →
      ∑ p ∈ s, (y p : ℚ) • β p.1 p.2 = 0 → ∀ p ∈ s, y p = 0) ∧
  (∀ z : Finset (FussVtx B) → ℚ, IsIntCh z → IsTopCyc cs κ m ρ Fam z →
      ∃ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (y : Finset ((B →₀ ℝ) × ℕ) × W → ℤ),
        (∀ p ∈ s, Fam p.1) ∧ z = ∑ p ∈ s, (y p : ℚ) • β p.1 p.2)

/-- **Proposition 7.2** for one family `(κ, ρ, Fam)`: the construction can be carried out, and any such data satisfies the printed conclusions. -/
def PROP72F {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  (∃ (d0 d : Finset ((B →₀ ℝ) × ℕ) → Finset (FussVtx B) → ℚ)
      (x : Finset ((B →₀ ℝ) × ℕ) → W → Finset ((B →₀ ℝ) × ℕ) → W → ℤ)
      (β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ), SpecZ cs κ m ρ Fam d0 d x β) ∧
  ∀ (d0 d : Finset ((B →₀ ℝ) × ℕ) → Finset (FussVtx B) → ℚ)
      (x : Finset ((B →₀ ℝ) × ℕ) → W → Finset ((B →₀ ℝ) × ℕ) → W → ℤ)
      (β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ),
    SpecZ cs κ m ρ Fam d0 d x β → ConclZ cs κ m ρ Fam d β

def PROP72 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      PROP72F cs χ m ρ (IsCl χ m) ∧ PROP72F cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

/-- Proposition 7.2, both complexes. -/
def UNIT_P1I72 : Prop := PROP72

end P1I72

namespace HXP1I72Aux

open F1 F16 F16.Glue FUSS P1OF P1HOM P1REL P1I72
open scoped BigOperators
open Classical

open private Admissible full_admissible positive_admissible wf_one wf_mul wf_inv
  aB_support aB_on_facet aB_other_cluster later_facet_zero cycle_sum twist_corr
  boundary act_apply move det_mul sign_sq lex_self lex_trans lexKey lexKey_iff
  from Library.Steps.P1hom
open private int_sum int_mul int_sign int_add int_sub top_facet
  restr_rel restr_boundary facet_outside from Library.Steps.P1rel

noncomputable section

attribute [local instance] FUSS.FussVtx.linearOrder
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {κ : Bicolouring cs} {m : ℕ}

local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Cl" => Finset Λ
local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ
local notation "Pair" => Cl × W
local notation "ε" => fun w : W => (-1 : ℚ) ^ cs.length w

variable {ρ : (B →₀ ℝ) × ℕ → ℕ} {family : Finset ((B →₀ ℝ) × ℕ) → Prop}

local notation "A" => aB cs κ m ρ
local notation "∂" => boundary (cs := cs) (κ := κ) (m := m) ρ
local notation "G" => fun C : Cl => P1C53B.WF cs κ (Dset κ m ρ C)

private def twist (w : W) : Chain →ₗ[ℚ] Chain where
  toFun := astCh cs w
  map_add' c d := by
    funext S
    simp only [astCh, actCh, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
  map_smul' q c := by
    funext S
    simp only [astCh, actCh, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem twist_mul (h g : W) (c : Chain) :
    twist (cs := cs) h (twist (cs := cs) g c) = twist (cs := cs) (h * g) c := by
  have e (S : Face) : move (cs := cs) g⁻¹ (move (cs := cs) h⁻¹ S) = move (cs := cs) (h * g)⁻¹ S := by
    unfold move
    rw [Finset.image_image, mul_inv_rev]
    apply Finset.image_congr
    intro v _
    simp only [Function.comp_apply, P1FCP.tk, geometricRepresentation_mul_apply]
  funext S
  change astCh cs h (astCh cs g c) S = astCh cs (h * g) c S
  simp only [astCh, Pi.smul_apply, smul_eq_mul, act_apply, det_mul, ← mul_assoc]
  change ε h * ε g * c (move (cs := cs) g⁻¹ (move (cs := cs) h⁻¹ S)) =
    ε h * ε g * c (move (cs := cs) (h * g)⁻¹ S)
  rw [e]

private theorem twist_int (w : W) {c : Chain} (hc : IsIntCh c) : IsIntCh (twist (cs := cs) w c) := by
  intro S
  change ∃ n : ℤ, ε w * actCh cs w c S = n
  rw [act_apply]
  exact int_mul (int_sign _) (hc _)

private theorem twist_block (h712 : REL712 cs κ m ρ family) {C : Cl} (hC : family C) (w u : W) :
    twist (cs := cs) w (A C u) = A C (w * u) := by
  change ε w • actCh cs w (A C u) = A C (w * u)
  rw [(h712 C u hC).2 w, smul_smul, sign_sq, one_smul]

private theorem twist_fixed_block (h712 : REL712 cs κ m ρ family) (h713 : REL713 cs κ m ρ family)
    {C : Cl} (hC : family C) {g : W} (hg : g ∈ G C) :
    twist (cs := cs) g (A C 1) = A C 1 := by
  rw [twist_block h712 hC, mul_one]
  exact ((h713 C hC).2.2.1 1 g).mpr (by simpa using hg) |>.symm

private theorem sum_integral {ι : Type} (s : Finset ι) (y : ι → ℤ) (v : ι → Chain)
    (hv : ∀ i ∈ s, IsIntCh (v i)) : IsIntCh (∑ i ∈ s, (y i : ℚ) • v i) := by
  intro S
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact int_sum _ _ fun i hi => int_mul ⟨y i, rfl⟩ (hv i hi S)

private theorem sum_support {ι : Type} (s : Finset ι) (y : ι → ℤ) (v : ι → Chain) {S : Face}
    (h : (∑ i ∈ s, (y i : ℚ) • v i) S ≠ 0) : ∃ i ∈ s, v i S ≠ 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  obtain ⟨i, hi, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, hi, right_ne_zero_of_mul hv⟩

private theorem sum_cycle {ι : Type} (s : Finset ι) (y : ι → ℤ) (v : ι → Chain)
    (hv : ∀ i ∈ s, ∂ (v i) = 0) : ∂ (∑ i ∈ s, (y i : ℚ) • v i) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_smul, hv i hi, smul_zero]

private theorem initial_correction (h713 : REL713 cs κ m ρ family) (h714 : RED714 cs κ m ρ family)
    (hadm : Admissible (κ := κ) (m := m) ρ family) {C : Cl} (hC : family C) :
    ∃ d0 : Chain, IsIntCh d0 ∧ IsCorr cs κ m ρ family C 1 d0 := by
  have ha := (h713 C hC).2.1 1
  obtain ⟨z, hz, hout⟩ := (h714.2 C hC).2 _ ha.1 ha.2
  refine ⟨z - A C 1, fun S => int_sub (hz.1 S) (ha.1.1 S), ?_, ?_⟩
  · intro S hS
    have hp : InPrev κ ρ family C S := by
      by_contra hp
      have e := congrFun hout S
      simp only [restrOut, ite_eq_right hp] at e
      exact hS (sub_eq_zero.mpr e)
    have hzS : z S ≠ 0 := by
      have hzero : A C 1 S = 0 := not_ne_iff.mp fun h => (ha.1.2 S h).2.1 hp
      simpa [Pi.sub_apply, hzero] using hS
    obtain ⟨D, v, hD, hDC, rfl⟩ := top_facet hadm (hz.2.1 S hzS).1 (hz.2.1 S hzS).2
    rcases hDC with rfl | hlt
    · exact (facet_outside hadm hC v hp).elim
    · exact ⟨D, v, hD, hlt, rfl⟩
  · change ∂ (z - A C 1) = -∂ (A C 1)
    rw [map_sub, show ∂ z = 0 from hz.2.2, zero_sub]

private theorem difference_cycle (h713 : REL713 cs κ m ρ family) {C : Cl} (hC : family C)
    {d0 : Chain} (hd0 : IsIntCh d0) (hc : IsCorr cs κ m ρ family C 1 d0) {g : W} (hg : g ∈ G C) :
    IsIntCh (twist (cs := cs) g d0 - d0) ∧
      IsTopCyc cs κ m ρ (fun D => family D ∧ lexLt ρ D C) (twist (cs := cs) g d0 - d0) := by
  have ht : IsCorr cs κ m ρ family C 1 (twist (cs := cs) g d0) := by
    have h := twist_corr g hc
    rw [mul_one] at h
    refine ⟨h.1, h.2.trans ?_⟩
    rw [((h713 C hC).2.2.1 1 g).mpr (by simpa using hg)]
  refine ⟨fun S => int_sub (twist_int g hd0 S) (hd0 S), ?_, ?_⟩
  · intro S hS
    have hs : S ∈ facBefore κ ρ family C := by
      by_cases e : d0 S = 0
      · exact ht.1 S (by simpa [Pi.sub_apply, e] using hS)
      · exact hc.1 S e
    obtain ⟨D, v, hD, hlt, he⟩ := hs
    exact ⟨D, v, ⟨hD, hlt⟩, he⟩
  · change ∂ (twist (cs := cs) g d0 - d0) = 0
    rw [map_sub, show ∂ (twist (cs := cs) g d0) = ∂ d0 from ht.2.trans hc.2.symm, sub_self]

private structure StageProperties (C : Cl) (d : Chain) (b : W → Chain) : Prop where
  fixed : ∀ g ∈ G C, twist (cs := cs) g d = d
  coset : ∀ u v : W, u⁻¹ * v ∈ G C → b u = b v
  corr : ∀ u, IsCorr cs κ m ρ family C u (b u - A C u)
  integral : ∀ u, IsIntCh (b u)
  equivariant : ∀ u w, twist (cs := cs) w (b u) = b (w * u)

private theorem good_of_correction (h712 : REL712 cs κ m ρ family) (h713 : REL713 cs κ m ρ family)
    {C : Cl} (hC : family C) {d : Chain} (hd : IsIntCh d) (hc : IsCorr cs κ m ρ family C 1 d)
    (hf : ∀ g ∈ G C, twist (cs := cs) g d = d) {b : W → Chain}
    (hb : ∀ u, b u = twist (cs := cs) u (A C 1 + d)) :
    StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C d b := by
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have h : twist (cs := cs) (u⁻¹ * v) (A C 1 + d) = A C 1 + d := by
      rw [map_add, twist_fixed_block h712 h713 hC huv, hf _ huv]
    rw [hb u, hb v, ← mul_inv_cancel_left u v, ← twist_mul, h]
  · intro u
    have h := twist_corr u hc
    rw [mul_one] at h
    rwa [hb u, map_add, twist_block h712 hC, mul_one, add_sub_cancel_left]
  · intro u
    rw [hb u]
    exact twist_int u (fun S => int_add (((h713 C hC).2.1 1).1.1 S) (hd S))
  · intro u w
    rw [hb u, hb (w * u), twist_mul]

private theorem good_cycle {C : Cl} {d : Chain} {b : W → Chain}
    (h : StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C d b) (u : W) : ∂ (b u) = 0 := by
  have e : A C u + (b u - A C u) = b u := by abel
  change bdCh cs κ m ρ (b u) = 0
  simpa only [e] using cycle_sum (h.corr u)

private theorem good_support {C : Cl} {d : Chain} {b : W → Chain}
    (h : StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C d b)
    (u : W) {S : Face} (hS : b u S ≠ 0) :
    ∃ D v, (D = C ∨ (family D ∧ lexLt ρ D C)) ∧ S = pf κ D v := by
  by_cases hA : A C u S = 0
  · obtain ⟨D, v, hD, hlt, he⟩ := (h.corr u).1 S (by simpa [Pi.sub_apply, hA] using hS)
    exact ⟨D, v, Or.inr ⟨hD, hlt⟩, he⟩
  · obtain ⟨v, _, e⟩ := aB_support hA
    exact ⟨C, v, Or.inl rfl, e⟩

/-- A facet at a maximal cluster detects the coefficient of its own block. -/
private theorem independent_of_triangular [DecidableEq B] (hirr : IsIrreducible M) (hm : 1 ≤ m)
    (hρ : IsLabOrd cs κ m ρ) (hcl : ∀ C, family C → IsCl κ m C)
    {b : Cl → W → Chain} (s : Finset Pair) (y : Pair → ℤ)
    (hs : ∀ p ∈ s, family p.1) (hd : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ BlkEq cs κ m ρ p q)
    (hc : ∀ p ∈ s, ∀ S, b p.1 p.2 S - A p.1 p.2 S ≠ 0 → S ∈ facBefore κ ρ family p.1)
    (hz : ∑ p ∈ s, (y p : ℚ) • b p.1 p.2 = 0) : ∀ p ∈ s, y p = 0 := by
  intro p hp
  by_contra hn
  let t := s.filter fun q => y q ≠ 0
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image t (fun q => lexKey ρ q.1)
    ⟨p, Finset.mem_filter.mpr ⟨hp, hn⟩⟩
  obtain ⟨hqs, hqy⟩ := Finset.mem_filter.mp hq
  have at_q (r : Pair) (hr : r ∈ s) (hqr : ¬ lexLt ρ q.1 r.1) :
      b r.1 r.2 (pf κ q.1 q.2) = A r.1 r.2 (pf κ q.1 q.2) := by
    apply sub_eq_zero.mp
    exact later_facet_zero (c := b r.1 r.2 - A r.1 r.2) (hc r hr) q.2 hqr
  have e := congrFun hz (pf κ q.1 q.2)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
  rw [Finset.sum_eq_single_of_mem q hqs] at e
  · rw [at_q q hqs (lex_self ρ _), aB_on_facet hirr hm hρ (hcl _ (hs q hqs)),
      inv_mul_cancel, ite_eq_left (wf_one _)] at e
    have ey := (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (by norm_num))
    exact hqy (by exact_mod_cast ey)
  · intro r hr hrq
    by_cases h : y r = 0
    · simp [h]
    have hqr : ¬ lexLt ρ q.1 r.1 := fun hh =>
      (not_lt_of_ge (hmax r (Finset.mem_filter.mpr ⟨hr, h⟩))) (lexKey_iff.mp hh)
    rw [at_q r hr hqr]
    by_cases he : r.1 = q.1
    · have hne := fun hmem => hd r hr q hqs hrq ⟨he, hmem⟩
      rw [he] at hne ⊢
      rw [aB_on_facet hirr hm hρ (hcl _ (hs q hqs)), ite_eq_right hne, mul_zero]
    · rw [aB_other_cluster (Ne.symm he), mul_zero]

/-- Subtract the integral relative expansion at a maximal cluster, then continue on the earlier clusters. -/
private theorem spanning_of_triangular (hρ : IsLabOrd cs κ m ρ) (h713 : REL713 cs κ m ρ family)
    (hadm : Admissible (κ := κ) (m := m) ρ family) {P : Cl → Prop}
    (hP : ∀ C, P C → family C)
    (hclosed : ∀ D C, family D → P C → lexLt ρ D C → P D)
    {d : Cl → Chain} {b : Cl → W → Chain}
    (hb : ∀ C, P C → StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C (d C) (b C))
    (z : Chain) (hzI : IsIntCh z) (hz : IsTopCyc cs κ m ρ P z) :
    ∃ s : Finset Pair, ∃ y : Pair → ℤ, (∀ p ∈ s, P p.1) ∧ z = ∑ p ∈ s, (y p : ℚ) • b p.1 p.2 := by
  have run (Γ : Finset Cl) : ∀ c : Chain, IsIntCh c → ∂ c = 0 →
      (∀ C ∈ Γ, P C) →
      (∀ C ∈ Γ, ∀ D, P D → lexLt ρ D C → D ∈ Γ) →
      (∀ S, c S ≠ 0 → ∃ C ∈ Γ, ∃ u : W, S = pf κ C u) →
      ∃ s : Finset Pair, ∃ y : Pair → ℤ,
        (∀ p ∈ s, p.1 ∈ Γ) ∧ c = ∑ p ∈ s, (y p : ℚ) • b p.1 p.2 := by
    induction Γ using Finset.strongInduction with
    | H Γ ih =>
      intro c hcI hc hΓ hinit hsupp
      by_cases hn : Γ.Nonempty
      · obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image Γ (lexKey ρ) hn
        have hpC := hΓ C hC
        have hfC := hP C hpC
        have bound (D : Cl) (hD : D ∈ Γ) : ¬ lexLt ρ C D :=
          fun hh => (not_lt_of_ge (hmax D hD)) (lexKey_iff.mp hh)
        have leC (D : Cl) (hD : D ∈ Γ) : D = C ∨ lexLt ρ D C := by
          by_cases e : D = C
          · exact Or.inl e
          · exact Or.inr ((HXP1T51BAux.P1MIN3.lexLt_total hρ
              (HXP1T51BAux.P1MIN3.cl_sub_labels (hadm.1 D (hP D (hΓ D hD))))
              (HXP1T51BAux.P1MIN3.cl_sub_labels (hadm.1 C hfC)) e).resolve_right (bound D hD))
        have hrest : IsRelCh κ ρ family C ((Fintype.card B : ℤ) - 1) (restrOut κ ρ family C c) := by
          apply restr_rel hcI
          intro S hS
          obtain ⟨D, hD, u, rfl⟩ := hsupp S hS
          have hf := hP D (hΓ D hD)
          refine ⟨⟨D, u, hf, leC D hD, Finset.Subset.rfl⟩, ?_⟩
          rw [P1FCP.pf_card, (hadm.1 D hf).2]
          ring
        have hrestCycle : relBdy cs κ m ρ family C (restrOut κ ρ family C c) = 0 := by
          rw [restr_boundary, show bdCh cs κ m ρ c = 0 from hc]
          funext S
          simp [restrOut]
        obtain ⟨s, x, hx⟩ := (h713 C hfC).2.2.2.2 _ hrest hrestCycle
        let Y : Chain := ∑ u ∈ s, (x u : ℚ) • b C u
        have hYI := sum_integral s x (b C) fun u _ => (hb C hpC).integral u
        have hYcycle := sum_cycle (cs := cs) (κ := κ) (m := m) (ρ := ρ) s x (b C)
          fun u _ => good_cycle (hb C hpC) u
        have heq (v : W) : c (pf κ C v) = Y (pf κ C v) := by
          have hv := congrFun hx (pf κ C v)
          simp only [restrOut, ite_eq_right (facet_outside hadm hfC v), Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] at hv
          simp only [Y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [hv]
          apply Finset.sum_congr rfl
          intro u _
          have hu : b C u (pf κ C v) - A C u (pf κ C v) = 0 :=
            later_facet_zero (c := b C u - A C u) ((hb C hpC).corr u).1 v (lex_self ρ C)
          rw [sub_eq_zero.mp hu]
        have hYsupp (S : Face) (hS : Y S ≠ 0) : ∃ D ∈ Γ, ∃ v : W, S = pf κ D v := by
          obtain ⟨u, _, hu⟩ := sum_support s x (b C) hS
          obtain ⟨D, v, hD, e⟩ := good_support (hb C hpC) u hu
          rcases hD with hDC | ⟨hD, hlt⟩
          · subst D
            exact ⟨C, hC, v, e⟩
          · exact ⟨D, hinit C hC D (hclosed D C hD hpC hlt) hlt, v, e⟩
        have hrem (S : Face) (hS : (c - Y) S ≠ 0) : ∃ D ∈ Γ.erase C, ∃ v : W, S = pf κ D v := by
          have h : ∃ D ∈ Γ, ∃ v : W, S = pf κ D v := by
            by_cases e : c S = 0
            · exact hYsupp S (by simpa [Pi.sub_apply, e] using hS)
            · exact hsupp S e
          obtain ⟨D, hD, v, rfl⟩ := h
          refine ⟨D, Finset.mem_erase.mpr ⟨?_, hD⟩, v, rfl⟩
          rintro rfl
          exact hS (sub_eq_zero.mpr (heq v))
        obtain ⟨t, y, ht, hy⟩ := ih (Γ.erase C) (Finset.erase_ssubset hC) (c - Y)
          (fun S => int_sub (hcI S) (hYI S)) (by rw [map_sub, hc, hYcycle, sub_self])
          (fun D hD => hΓ D (Finset.mem_of_mem_erase hD))
          (fun D hD E hE hlt => Finset.mem_erase.mpr
            ⟨fun e => bound D (Finset.mem_of_mem_erase hD) (e ▸ hlt),
              hinit D (Finset.mem_of_mem_erase hD) E hE hlt⟩) hrem
        let emb : W ↪ Pair := ⟨fun u => (C, u), fun _ _ e => congrArg Prod.snd e⟩
        let v : Pair → ℤ := fun p => if p.1 = C then x p.2 else y p
        have hdisj : Disjoint t (s.map emb) := by
          refine Finset.disjoint_left.mpr fun p hp hps => ?_
          obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hps
          exact (Finset.mem_erase.mp (ht _ hp)).1 rfl
        refine ⟨t ∪ s.map emb, v, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_union.mp hp with hp | hp
          · exact Finset.mem_of_mem_erase (ht p hp)
          · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hp
            exact hC
        · rw [Finset.sum_union hdisj, Finset.sum_map]
          have ht' : ∑ p ∈ t, (v p : ℚ) • b p.1 p.2 = ∑ p ∈ t, (y p : ℚ) • b p.1 p.2 :=
            Finset.sum_congr rfl fun p hp => by simp [v, (Finset.mem_erase.mp (ht p hp)).1]
          have hY : ∑ u ∈ s, (v (emb u) : ℚ) • b (emb u).1 (emb u).2 = Y := by
            apply Finset.sum_congr rfl
            intro u _
            change ((if C = C then x u else y (C, u) : ℤ) : ℚ) • b C u = (x u : ℚ) • b C u
            rw [ite_eq_left rfl]
          rw [ht', ← hy, hY, sub_add_cancel]
      · refine ⟨∅, 0, by simp, ?_⟩
        simp only [Finset.sum_empty]
        funext S
        by_contra hS
        obtain ⟨C, hC, _, _⟩ := hsupp S hS
        exact hn ⟨C, hC⟩
  let Γ := (gammaP κ m).filter P
  have memΓ (C : Cl) : C ∈ Γ ↔ P C := by
    simp only [Γ, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨(hadm.1 C (hP C h)).1, h⟩⟩
  obtain ⟨s, y, hs, hz⟩ := run Γ z hzI hz.2 (fun C hC => (memΓ C).1 hC)
    (fun _ _ D hD _ => (memΓ D).2 hD) fun S hS => by
      obtain ⟨C, u, hC, he⟩ := hz.1 S hS
      exact ⟨C, (memΓ C).2 hC, u, he⟩
  exact ⟨s, y, fun p hp => (memΓ _).1 (hs p hp), hz⟩

private def blockSetoid : Setoid Pair where
  r := BlkEq cs κ m ρ
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨rfl, by simpa using wf_one (κ := κ) (Dset κ m ρ p.1)⟩
    · rintro ⟨C, u⟩ ⟨D, v⟩ ⟨h, hv⟩
      change C = D at h
      subst D
      exact ⟨rfl, by simpa [mul_inv_rev] using wf_inv (κ := κ) hv⟩
    · rintro ⟨C, u⟩ ⟨D, v⟩ ⟨E, w⟩ ⟨h, hv⟩ ⟨h', hw⟩
      change C = D at h
      change D = E at h'
      subst E
      subst D
      exact ⟨rfl, by simpa [mul_assoc] using wf_mul (κ := κ) hv hw⟩

local notation "R" => blockSetoid (cs := cs) (κ := κ) (m := m) (ρ := ρ)
local notation "Block" => Quotient R
local notation "key" => Quotient.mk R

private def blockCluster : Block → Cl := Quotient.lift Prod.fst fun _ _ h => h.1

local notation "clOf" => blockCluster (cs := cs) (κ := κ) (m := m) (ρ := ρ)

private theorem cluster_out (i : Block) : i.out.1 = clOf i := congrArg clOf (Quotient.out_eq i)

private theorem same_out (i : Block) {p : Pair} (h : key p = i) : BlkEq cs κ m ρ i.out p :=
  Quotient.exact ((Quotient.out_eq i).trans h.symm)

private def moveBlock (w : W) : Block → Block :=
  Quotient.lift (fun p : Pair => key (p.1, w * p.2)) (by
    intro p q hpq
    apply Quotient.sound
    change BlkEq cs κ m ρ p q at hpq
    exact ⟨hpq.1, by simpa [mul_inv_rev, mul_assoc] using hpq.2⟩)

private theorem cluster_move (w : W) (i : Block) : clOf (moveBlock w i) = clOf i := by
  induction i using Quotient.inductionOn with
  | _ p => rfl

private theorem block_move_inv (w : W) (i : Block) : moveBlock w⁻¹ (moveBlock w i) = i := by
  induction i using Quotient.inductionOn with
  | _ p =>
    change key (p.1, w⁻¹ * (w * p.2)) = key p
    simp

local notation:max "Idx" P:max => {i : Block // P (clOf i)}

private def blockPerm (P : Cl → Prop) (w : W) : Idx P ≃ Idx P where
  toFun i := ⟨moveBlock w i.val, (cluster_move w i.val).symm ▸ i.property⟩
  invFun i := ⟨moveBlock w⁻¹ i.val, (cluster_move w⁻¹ i.val).symm ▸ i.property⟩
  left_inv i := Subtype.ext (block_move_inv w i.val)
  right_inv i := Subtype.ext (by simpa only [inv_inv] using block_move_inv w⁻¹ i.val)

private theorem finite_indices {P : Cl → Prop} (hP : ∀ C, P C → IsCl κ m C) : Finite (Idx P) := by
  let f (i : Idx P) : ↥(gammaP κ m) × W :=
    (⟨i.val.out.1, (hP _ ((cluster_out i.val).symm ▸ i.property)).1⟩, i.val.out.2)
  refine Finite.of_injective f fun i j e => ?_
  have ep : i.val.out = j.val.out := Prod.ext (congrArg (fun p => p.1.val) e)
    (congrArg (fun p : ↥(gammaP κ m) × W => p.2) e)
  exact Subtype.ext ((Quotient.out_eq i.val).symm.trans ((congrArg key ep).trans (Quotient.out_eq j.val)))

private def repEmbedding (P : Cl → Prop) : Idx P ↪ Pair where
  toFun i := i.val.out
  inj' i j e := Subtype.ext ((Quotient.out_eq i.val).symm.trans
    ((congrArg key e).trans (Quotient.out_eq j.val)))

private def extendCoeff {P : Cl → Prop} (x : Idx P → ℤ) (p : Pair) : ℤ :=
  if hp : P p.1 then x ⟨key p, hp⟩ else 0

private theorem extend_out {P : Cl → Prop} (x : Idx P → ℤ) (i : Idx P) : extendCoeff x i.val.out = x i := by
  have hi : P i.val.out.1 := (cluster_out i.val).symm ▸ i.property
  rw [extendCoeff, dite_eq_left hi]
  exact congrArg x (Subtype.ext (Quotient.out_eq i.val))

private def combine {ι : Type} [Fintype ι] (v : ι → Chain) (x : ι → ℤ) : Chain :=
  ∑ i, (x i : ℚ) • v i

private theorem combine_sub {ι : Type} [Fintype ι] (v : ι → Chain) (x y : ι → ℤ) :
    combine v (x - y) = combine v x - combine v y := by
  simp only [combine, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]

private theorem combine_add {ι : Type} [Fintype ι] (v : ι → Chain) (x y : ι → ℤ) :
    combine v (x + y) = combine v x + combine v y := by
  simp only [combine, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

private theorem sum_representatives {P : Cl → Prop} [Fintype (Idx P)] (v : Pair → Chain) (x : Idx P → ℤ) :
    ∑ p ∈ (Finset.univ : Finset (Idx P)).map (repEmbedding P), (extendCoeff x p : ℚ) • v p =
      combine (fun i : Idx P => v i.val.out) x := by
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  change (extendCoeff x i.val.out : ℚ) • v i.val.out = (x i : ℚ) • v i.val.out
  rw [extend_out]

/-- Add the coefficients of all representatives of each block. -/
private def compress {P : Cl → Prop} (s : Finset Pair) (y : Pair → ℤ) (i : Idx P) : ℤ :=
  ∑ p ∈ s, if key p = i.val then y p else 0

private theorem compress_sum {P : Cl → Prop} [Fintype (Idx P)] (s : Finset Pair) (y : Pair → ℤ)
    (hs : ∀ p ∈ s, P p.1) (v : Pair → Chain)
    (hv : ∀ p q, P p.1 → BlkEq cs κ m ρ p q → v p = v q) :
    combine (fun i : Idx P => v i.val.out) (compress s y) = ∑ p ∈ s, (y p : ℚ) • v p := by
  unfold combine
  calc
    _ = ∑ i : Idx P, ∑ p ∈ s, (if key p = i.val then (y p : ℚ) • v i.val.out else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [compress, Int.cast_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : key p = i.val <;> simp [h]
    _ = ∑ p ∈ s, ∑ i : Idx P, (if key p = i.val then (y p : ℚ) • v i.val.out else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      let i : Idx P := ⟨key p, hs p hp⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · have hPi : P i.val.out.1 := (cluster_out i.val).symm ▸ i.property
        rw [ite_eq_left (rfl : key p = i.val), hv i.val.out p hPi (same_out i.val rfl)]
      · intro j _ hj
        exact ite_eq_right fun e => hj (Subtype.ext e.symm)

private theorem compress_at {P : Cl → Prop} {s : Finset Pair} (y : Pair → ℤ) (i : Idx P)
    (hd : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ BlkEq cs κ m ρ p q) {p : Pair}
    (hp : p ∈ s) (he : key p = i.val) : compress s y i = y p := by
  rw [compress, Finset.sum_eq_single_of_mem p hp, ite_eq_left he]
  intro q hq hne
  exact ite_eq_right fun e => hd q hq p hp hne (Quotient.exact (e.trans he.symm))

private theorem compress_zero {P : Cl → Prop} {s : Finset Pair} (y : Pair → ℤ) (i : Idx P)
    (hn : ∀ p ∈ s, key p ≠ i.val) : compress s y i = 0 :=
  Finset.sum_eq_zero fun p hp => ite_eq_right (hn p hp)

private theorem combine_injective [DecidableEq B] (hirr : IsIrreducible M) (hm : 1 ≤ m)
    (hρ : IsLabOrd cs κ m ρ) (hcl : ∀ C, family C → IsCl κ m C)
    {P : Cl → Prop} [Fintype (Idx P)] (hP : ∀ C, P C → family C) {b : Cl → W → Chain}
    (hb : ∀ C, P C → ∀ u, IsCorr cs κ m ρ family C u (b C u - A C u)) :
    Function.Injective (combine (fun i : Idx P => b i.val.out.1 i.val.out.2)) := by
  intro x y e
  let s : Finset Pair := (Finset.univ : Finset (Idx P)).map (repEmbedding P)
  have hs (p : Pair) (hp : p ∈ s) : P p.1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    exact (cluster_out i.val).symm ▸ i.property
  have hd (p : Pair) (hp : p ∈ s) (q : Pair) (hq : q ∈ s) (hn : p ≠ q) : ¬ BlkEq cs κ m ρ p q := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    intro h
    apply hn
    have he : key i.val.out = key j.val.out := Quotient.sound h
    have hij : i = j := Subtype.ext ((Quotient.out_eq i.val).symm.trans (he.trans (Quotient.out_eq j.val)))
    rw [hij]
  have hz : ∑ p ∈ s, (extendCoeff (x - y) p : ℚ) • b p.1 p.2 = 0 := by
    rw [sum_representatives, combine_sub, e, sub_self]
  have hzero := independent_of_triangular hirr hm hρ hcl s (extendCoeff (x - y))
    (fun p hp => hP _ (hs p hp)) hd (fun p hp => (hb _ (hs p hp) p.2).1) hz
  funext i
  have hi := hzero i.val.out (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  rw [extend_out] at hi
  exact sub_eq_zero.mp hi

private def stabilizer (C : Cl) : Subgroup W where
  carrier := {g | g ∈ G C}
  one_mem' := wf_one _
  mul_mem' := fun hg hh => wf_mul hg hh
  inv_mem' := fun hg => wf_inv hg

private theorem good_respects {P : Cl → Prop} {d : Cl → Chain} {b : Cl → W → Chain}
    (h : ∀ C, P C → StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C (d C) (b C))
    (p q : Pair) (hP : P p.1) (e : BlkEq cs κ m ρ p q) : b p.1 p.2 = b q.1 q.2 := by
  obtain ⟨C, u⟩ := p
  obtain ⟨D, v⟩ := q
  obtain ⟨hCD, e⟩ := e
  change C = D at hCD
  subst D
  exact (h C hP).coset u v e

private theorem permutes_basis {P : Cl → Prop} {d : Cl → Chain} {b : Cl → W → Chain}
    (h : ∀ C, P C → StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C (d C) (b C))
    (w : W) (i : Idx P) :
    twist (cs := cs) w (b i.val.out.1 i.val.out.2) =
      b (blockPerm P w i).val.out.1 (blockPerm P w i).val.out.2 := by
  let j := blockPerm P w i
  let p : Pair := (i.val.out.1, w * i.val.out.2)
  have eqkey : key p = j.val := congrArg (moveBlock w) (Quotient.out_eq i.val)
  have hi : P i.val.out.1 := (cluster_out i.val).symm ▸ i.property
  have hj : P j.val.out.1 := (cluster_out j.val).symm ▸ j.property
  exact ((h _ hi).equivariant _ w).trans (good_respects h j.val.out p hj (same_out j.val eqkey)).symm

/-- The attained coordinate minima of a cocycle give the required fixed correction. -/
private theorem minimum_correction_fixed {ι : Type} [Fintype ι] (H : Subgroup W)
    (π : W → ι ≃ ι) (v : ι → Chain)
    (hπ : ∀ w i, twist (cs := cs) w (v i) = v (π w i)) (hinj : Function.Injective (combine v))
    (d0 : Chain) (x : H → ι → ℤ)
    (hx : ∀ g : H, twist (cs := cs) g.val d0 - d0 = combine v (x g))
    (mn : ι → ℤ) (hmn : ∀ i, (∀ g : H, mn i ≤ x g i) ∧ ∃ g : H, mn i = x g i) (g : H) :
    twist (cs := cs) g.val (d0 + combine v mn) = d0 + combine v mn := by
  have heval (w : W) (y : ι → ℤ) :
      twist (cs := cs) w (combine v y) = combine v (fun i => y ((π w).symm i)) := by
    unfold combine
    rw [map_sum]
    apply Fintype.sum_equiv (π w)
    intro i
    rw [map_smul, hπ]
    simp only [Equiv.symm_apply_apply]
  have cocycle (g h : H) : x (g * h) = x g + fun i => x h ((π g.val).symm i) := by
    apply hinj
    rw [combine_add, ← hx (g * h), ← hx g, ← heval, ← hx h, map_sub]
    change twist (cs := cs) (g.val * h.val) d0 - d0 =
      twist (cs := cs) g.val d0 - d0 + (twist (cs := cs) g.val (twist (cs := cs) h.val d0) - twist (cs := cs) g.val d0)
    rw [twist_mul]
    abel
  have hvec : (fun i => mn ((π g.val).symm i)) = mn - x g := by
    funext i
    obtain ⟨h, hh⟩ := (hmn ((π g.val).symm i)).2
    obtain ⟨k, hk⟩ := (hmn i).2
    have hl := (hmn i).1 (g * h)
    have hu := (hmn ((π g.val).symm i)).1 (g⁻¹ * k)
    have e₁ := congrFun (cocycle g h) i
    have e₂ := congrFun (cocycle g (g⁻¹ * k)) i
    simp only [Pi.add_apply, mul_inv_cancel_left] at e₁ e₂
    change mn ((π g.val).symm i) = mn i - x g i
    omega
  rw [map_add, heval, hvec, combine_sub, ← hx g]
  abel

private theorem add_previous_cycles {C : Cl} {d0 : Chain} (hd0 : IsIntCh d0)
    (hc : IsCorr cs κ m ρ family C 1 d0) {d : Cl → Chain} {b : Cl → W → Chain}
    (hb : ∀ D, family D ∧ lexLt ρ D C → StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ)
      (family := family) D (d D) (b D)) (s : Finset Pair) (hs : ∀ p ∈ s, family p.1 ∧ lexLt ρ p.1 C)
    (y : Pair → ℤ) :
    IsIntCh (d0 + ∑ p ∈ s, (y p : ℚ) • b p.1 p.2) ∧
    IsCorr cs κ m ρ family C 1 (d0 + ∑ p ∈ s, (y p : ℚ) • b p.1 p.2) := by
  let Y : Chain := ∑ p ∈ s, (y p : ℚ) • b p.1 p.2
  have hYI : IsIntCh Y := sum_integral _ _ _ fun p hp => (hb p.1 (hs p hp)).integral p.2
  have hYb : ∂ Y = 0 := sum_cycle _ _ _ fun p hp => good_cycle (hb p.1 (hs p hp)) p.2
  refine ⟨fun S => int_add (hd0 S) (hYI S), ?_, ?_⟩
  · intro S hS
    by_cases hdS : d0 S = 0
    · change (d0 + Y) S ≠ 0 at hS
      have hyS : Y S ≠ 0 := by simpa only [Pi.add_apply, hdS, zero_add] using hS
      obtain ⟨p, hp, hne⟩ := sum_support s y (fun p => b p.1 p.2) hyS
      obtain ⟨D, u, hD, e⟩ := good_support (hb p.1 (hs p hp)) p.2 hne
      rcases hD with hDp | ⟨hD, hlt⟩
      · exact ⟨D, u, hDp.symm ▸ (hs p hp).1, hDp.symm ▸ (hs p hp).2, e⟩
      · exact ⟨D, u, hD, lex_trans hlt (hs p hp).2, e⟩
    · exact hc.1 S hdS
  · change ∂ (d0 + Y) = fun T => -(bdCh cs κ m ρ (A C 1) T)
    rw [map_add, hYb, add_zero]
    exact hc.2

private structure StageData (B W : Type) where
  initial : Finset (FussVtx B) → ℚ
  corrected : Finset (FussVtx B) → ℚ
  coeff : W → Finset ((B →₀ ℝ) × ℕ) → W → ℤ
  basis : W → Finset (FussVtx B) → ℚ

/-- The clause of `SpecZ` at a single cluster. -/
private def stageSpec (C : Cl) (r : StageData B W) (b : Cl → W → Chain) : Prop :=
  (IsIntCh r.initial ∧ IsCorr cs κ m ρ family C 1 r.initial) ∧
  (∀ (g : W) (D : Cl) (u v : W), family D → lexLt ρ D C → u⁻¹ * v ∈ G D →
    r.coeff g D u = r.coeff g D v) ∧
  ∃ (s : Finset Pair) (mn : Pair → ℤ),
    (∀ p ∈ s, family p.1 ∧ lexLt ρ p.1 C) ∧
    (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ BlkEq cs κ m ρ p q) ∧
    (∀ (g : W) (D : Cl) (u : W), g ∈ G C → family D → lexLt ρ D C →
      (∀ p ∈ s, ¬ BlkEq cs κ m ρ (D, u) p) → r.coeff g D u = 0) ∧
    (∀ g ∈ G C, twist (cs := cs) g r.initial - r.initial = ∑ p ∈ s, (r.coeff g p.1 p.2 : ℚ) • b p.1 p.2) ∧
    (∀ p ∈ s, (∀ g ∈ G C, mn p ≤ r.coeff g p.1 p.2) ∧ ∃ g ∈ G C, mn p = r.coeff g p.1 p.2) ∧
    r.corrected = r.initial + ∑ p ∈ s, (mn p : ℚ) • b p.1 p.2 ∧
    ∀ u : W, r.basis u = twist (cs := cs) u (A C 1 + r.corrected)

private theorem stage_congr {C : Cl} {r : StageData B W} {b b' : Cl → W → Chain}
    (h : stageSpec (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C r b)
    (e : ∀ D, family D → lexLt ρ D C → b D = b' D) :
    stageSpec (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C r b' := by
  obtain ⟨h₀, hx₀, s, mn, hs, hd, hx₁, hx, hm, hsum, hb⟩ := h
  refine ⟨h₀, hx₀, s, mn, hs, hd, hx₁, ?_, hm, ?_, hb⟩
  · intro g hg
    rw [hx g hg]
    exact Finset.sum_congr rfl fun p hp => by rw [e p.1 (hs p hp).1 (hs p hp).2]
  · rw [hsum]
    congr 1
    exact Finset.sum_congr rfl fun p hp => by rw [e p.1 (hs p hp).1 (hs p hp).2]

private theorem stage_good [DecidableEq B] (hirr : IsIrreducible M) (hm : 1 ≤ m)
    (hρ : IsLabOrd cs κ m ρ) (hadm : Admissible (κ := κ) (m := m) ρ family)
    (h712 : REL712 cs κ m ρ family) (h713 : REL713 cs κ m ρ family) {C : Cl} (hC : family C)
    {r : StageData B W} {d : Cl → Chain} {b : Cl → W → Chain}
    (hb : ∀ D, family D ∧ lexLt ρ D C → StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ)
      (family := family) D (d D) (b D))
    (hr : stageSpec (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C r b) :
    StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C r.corrected r.basis := by
  let P : Cl → Prop := fun D => family D ∧ lexLt ρ D C
  let : Finite (Idx P) := finite_indices fun D hD => hadm.1 D hD.1
  let : Fintype (Idx P) := Fintype.ofFinite _
  let H := stabilizer (cs := cs) (κ := κ) (m := m) (ρ := ρ) C
  let v (i : Idx P) : Chain := b i.val.out.1 i.val.out.2
  obtain ⟨⟨hI, hcorr⟩, _, s, mn, hs, hdis, _, hx, hmn, hd, hdef⟩ := hr
  let x (g : H) : Idx P → ℤ := compress s fun p => r.coeff g.val p.1 p.2
  let mn' : Idx P → ℤ := compress s mn
  have respect := good_respects hb
  have hx' (g : H) : twist (cs := cs) g.val r.initial - r.initial = combine v (x g) :=
    (hx g.val g.property).trans (compress_sum s _ hs (fun p => b p.1 p.2) respect).symm
  have hm' (i : Idx P) : (∀ g : H, mn' i ≤ x g i) ∧ ∃ g : H, mn' i = x g i := by
    by_cases hi : ∃ p ∈ s, key p = i.val
    · obtain ⟨p, hp, e⟩ := hi
      have em : mn' i = mn p := compress_at mn i hdis hp e
      have ex (g : H) : x g i = r.coeff g.val p.1 p.2 := compress_at _ i hdis hp e
      obtain ⟨g, hg, hval⟩ := (hmn p hp).2
      exact ⟨fun g => by rw [em, ex]; exact (hmn p hp).1 g.val g.property,
        ⟨⟨g, hg⟩, by rw [em, ex]; exact hval⟩⟩
    · have hn (p : Pair) (hp : p ∈ s) : key p ≠ i.val := fun e => hi ⟨p, hp, e⟩
      have em : mn' i = 0 := compress_zero mn i hn
      have ex (g : H) : x g i = 0 := compress_zero _ i hn
      exact ⟨fun g => by rw [em, ex], ⟨1, by rw [em, ex]⟩⟩
  have hinj : Function.Injective (combine v) := combine_injective hirr hm hρ hadm.1
    (P := P) (fun _ h => h.1) fun D hD => (hb D hD).corr
  have hf (g : W) (hg : g ∈ G C) : twist (cs := cs) g r.corrected = r.corrected := by
    have hf := minimum_correction_fixed H (blockPerm P) v (permutes_basis hb) hinj r.initial x hx' mn' hm' ⟨g, hg⟩
    have he : combine v mn' = ∑ p ∈ s, (mn p : ℚ) • b p.1 p.2 :=
      compress_sum (P := P) s mn hs (fun p => b p.1 p.2) respect
    rw [he, ← hd] at hf
    exact hf
  have hgood := add_previous_cycles hI hcorr hb s hs mn
  rw [← hd] at hgood
  exact good_of_correction h712 h713 hC hgood.1 hgood.2 hf hdef

private theorem construct_stage (hρ : IsLabOrd cs κ m ρ) (hadm : Admissible (κ := κ) (m := m) ρ family)
    (h713 : REL713 cs κ m ρ family) (h714 : RED714 cs κ m ρ family) {C : Cl} (hC : family C)
    {d : Cl → Chain} {b : Cl → W → Chain}
    (hb : ∀ D, family D ∧ lexLt ρ D C → StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ)
      (family := family) D (d D) (b D)) :
    ∃ r : StageData B W, stageSpec (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C r b := by
  let P : Cl → Prop := fun D => family D ∧ lexLt ρ D C
  let : Finite (Idx P) := finite_indices fun D hD => hadm.1 D hD.1
  let : Fintype (Idx P) := Fintype.ofFinite _
  let H := stabilizer (cs := cs) (κ := κ) (m := m) (ρ := ρ) C
  let : Fintype H := Fintype.ofFinite _
  let v (i : Idx P) : Chain := b i.val.out.1 i.val.out.2
  obtain ⟨d0, hd0I, hd0⟩ := initial_correction h713 h714 hadm hC
  have hex (g : H) : ∃ y : Idx P → ℤ, twist (cs := cs) g.val d0 - d0 = combine v y := by
    obtain ⟨hI, hcycle⟩ := difference_cycle h713 hC hd0I hd0 g.property
    obtain ⟨s, y, hs, hy⟩ := spanning_of_triangular hρ h713 hadm (P := P) (fun _ h => h.1)
      (fun D E hD hE hlt => ⟨hD, lex_trans hlt hE.2⟩) hb _ hI hcycle
    exact ⟨compress s y, hy.trans (compress_sum s y hs (fun p => b p.1 p.2) (good_respects hb)).symm⟩
  choose x hx using hex
  have hmin (i : Idx P) : ∃ a : ℤ, (∀ g : H, a ≤ x g i) ∧ ∃ g : H, a = x g i := by
    obtain ⟨g, _, hle⟩ := Finset.exists_min_image (Finset.univ : Finset H) (fun g => x g i)
      ⟨1, Finset.mem_univ 1⟩
    exact ⟨x g i, fun k => hle k (Finset.mem_univ k), g, rfl⟩
  choose mn hmn using hmin
  let s : Finset Pair := (Finset.univ : Finset (Idx P)).map (repEmbedding P)
  let y (g : W) (p : Pair) : ℤ := if hg : g ∈ G C then extendCoeff (x (⟨g, hg⟩ : H)) p else 0
  let d₁ : Chain := d0 + ∑ p ∈ s, (extendCoeff mn p : ℚ) • b p.1 p.2
  refine ⟨⟨d0, d₁, fun g D u => y g (D, u), fun u => twist (cs := cs) u (A C 1 + d₁)⟩,
    ⟨hd0I, hd0⟩, ?_, s, extendCoeff mn, ?_, ?_, ?_, ?_, ?_, rfl, fun _ => rfl⟩
  · intro g D u u' hD hlt he
    change y g (D, u) = y g (D, u')
    by_cases hg : g ∈ G C
    · have hP : P D := ⟨hD, hlt⟩
      simp only [y, dite_eq_left hg, extendCoeff, dite_eq_left hP]
      exact congrArg (x ⟨g, hg⟩) (Subtype.ext (Quotient.sound ⟨rfl, he⟩))
    · simp [y, hg]
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    exact (cluster_out i.val).symm ▸ i.property
  · intro p hp q hq hn h
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    apply hn
    have e : key i.val.out = key j.val.out := Quotient.sound h
    have e' : i = j := Subtype.ext ((Quotient.out_eq i.val).symm.trans (e.trans (Quotient.out_eq j.val)))
    rw [e']
  · intro g D u _ hD hlt hn
    let i : Idx P := ⟨key (D, u), ⟨hD, hlt⟩⟩
    have hs : i.val.out ∈ s := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact (hn _ hs (Quotient.exact (Quotient.out_eq i.val).symm)).elim
  · intro g hg
    change twist (cs := cs) g d0 - d0 = ∑ p ∈ s, (y g p : ℚ) • b p.1 p.2
    simp only [y, dite_eq_left hg]
    exact (hx (⟨g, hg⟩ : H)).trans (sum_representatives (fun p => b p.1 p.2) _).symm
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    change (∀ g ∈ G C, extendCoeff mn i.val.out ≤ y g i.val.out) ∧
      ∃ g ∈ G C, extendCoeff mn i.val.out = y g i.val.out
    obtain ⟨g, hg⟩ := (hmn i).2
    refine ⟨fun k hk => ?_, g.val, g.property, ?_⟩
    · simpa only [y, dite_eq_left hk, extend_out] using (hmn i).1 (⟨k, hk⟩ : H)
    · simpa only [y, dite_eq_left (show g.val ∈ G C from g.property), extend_out] using hg

private def clusterRank (C : Cl) : ℕ := ((gammaP κ m).filter fun D => lexLt ρ D C).card

local notation "rankOf" => clusterRank (κ := κ) (m := m) (ρ := ρ)

private theorem clusterRank_lt {D C : Cl} (hD : IsCl κ m D) (h : lexLt ρ D C) : rankOf D < rankOf C := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro E hE
    obtain ⟨hE, hED⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_filter.mpr ⟨hE, lex_trans hED h⟩
  · intro e
    have hd : D ∈ (gammaP κ m).filter (fun E => lexLt ρ E C) := Finset.mem_filter.mpr ⟨hD.1, h⟩
    rw [← e] at hd
    exact lex_self ρ D (Finset.mem_filter.mp hd).2

private theorem spec_exists [DecidableEq B] (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hadm : Admissible (κ := κ) (m := m) ρ family)
    (h712 : REL712 cs κ m ρ family) (h713 : REL713 cs κ m ρ family) (h714 : RED714 cs κ m ρ family) :
    ∃ (d0 d : Cl → Chain) (x : Cl → W → Cl → W → ℤ) (b : Cl → W → Chain), SpecZ cs κ m ρ family d0 d x b := by
  -- Each stage uses only data from clusters with strictly smaller rank.
  have build (n : ℕ) : ∃ rows : Cl → StageData B W, ∀ C, family C → rankOf C < n →
      stageSpec (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C (rows C) (fun D => (rows D).basis) ∧
      StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C (rows C).corrected (rows C).basis := by
    induction n with
    | zero => exact ⟨fun _ => ⟨0, 0, 0, 0⟩, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨rows, hrows⟩ := ih
      have next (C : Cl) (hC : family C) (hCn : rankOf C = n) :
          ∃ r : StageData B W,
            stageSpec (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C r (fun D => (rows D).basis) ∧
            StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C r.corrected r.basis := by
        have prev (D : Cl) (hD : family D ∧ lexLt ρ D C) :
            StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) D (rows D).corrected (rows D).basis :=
          (hrows D hD.1 ((clusterRank_lt (hadm.1 D hD.1) hD.2).trans_le hCn.le)).2
        obtain ⟨r, hr⟩ := construct_stage hρ hadm h713 h714 hC prev
        exact ⟨r, hr, stage_good hirr hm hρ hadm h712 h713 hC prev hr⟩
      let rows' (C : Cl) : StageData B W :=
        if h : family C ∧ rankOf C = n then Classical.choose (next C h.1 h.2) else rows C
      have unchanged (D : Cl) (h : rankOf D < n) : rows' D = rows D := by
        exact dite_eq_right fun hd : family D ∧ rankOf D = n => (ne_of_lt h) hd.2
      refine ⟨rows', ?_⟩
      intro C hC hn
      have earlier (D : Cl) (hD : family D) (hlt : lexLt ρ D C) : (rows D).basis = (rows' D).basis := by
        have hDn := (clusterRank_lt (hadm.1 D hD) hlt).trans_le (Nat.le_of_lt_succ hn)
        rw [unchanged D hDn]
      by_cases he : rankOf C = n
      · have eq : rows' C = Classical.choose (next C hC he) := dite_eq_left ⟨hC, he⟩
        rw [eq]
        have hnew := Classical.choose_spec (next C hC he)
        exact ⟨stage_congr hnew.1 earlier, hnew.2⟩
      · have hn' : rankOf C < n := by omega
        rw [unchanged C hn']
        exact ⟨stage_congr (hrows C hC hn').1 earlier, (hrows C hC hn').2⟩
  obtain ⟨rows, hrows⟩ := build ((gammaP κ m).card + 1)
  refine ⟨fun C => (rows C).initial, fun C => (rows C).corrected, fun C => (rows C).coeff,
    fun C => (rows C).basis, ?_⟩
  intro C hC
  have hbound : rankOf C < (gammaP κ m).card + 1 :=
    Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
  exact (hrows C hC hbound).1

private theorem conclusions [DecidableEq B] (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hadm : Admissible (κ := κ) (m := m) ρ family) (h712 : REL712 cs κ m ρ family) (h713 : REL713 cs κ m ρ family)
    {d0 d : Cl → Chain} {x : Cl → W → Cl → W → ℤ} {b : Cl → W → Chain}
    (hs : SpecZ cs κ m ρ family d0 d x b) : ConclZ cs κ m ρ family d b := by
  have hgood (C : Cl) : family C → StageProperties (cs := cs) (κ := κ) (m := m) (ρ := ρ)
      (family := family) C (d C) (b C) := by
    induction C using (measure rankOf).wf.induction with
    | h C ih =>
      intro hC
      have hr : stageSpec (cs := cs) (κ := κ) (m := m) (ρ := ρ) (family := family) C
          ⟨d0 C, d C, x C, b C⟩ b := hs C hC
      exact stage_good hirr hm hρ hadm h712 h713 hC
        (fun D hD => ih D (clusterRank_lt (hadm.1 D hD.1) hD.2) hD.1) hr
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    have h := hgood C hC
    refine ⟨h.fixed, h.coset, fun u => (h.corr u).1, ?_, ?_⟩
    · intro u
      refine ⟨h.integral u, ?_, good_cycle h u⟩
      intro S hS
      obtain ⟨D, v, hD, he⟩ := good_support h u hS
      refine ⟨D, v, ?_, he⟩
      rcases hD with rfl | ⟨hf, _⟩
      · exact hC
      · exact hf
    · intro u w
      have he := congrArg (fun z : Chain => ε w • z) (h.equivariant u w)
      change ε w • (ε w • actCh cs w (b C u)) = ε w • b C (w * u) at he
      simpa only [smul_smul, sign_sq, one_smul] using he
  · intro s y hf hdist hz
    exact independent_of_triangular hirr hm hρ hadm.1 s y hf hdist
      (fun p hp => ((hgood _ (hf p hp)).corr p.2).1) hz
  · exact spanning_of_triangular hρ h713 hadm (fun _ h => h) (fun _ _ h _ _ => h) hgood

private theorem one_family [DecidableEq B] (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hadm : Admissible (κ := κ) (m := m) ρ family) (h712 : REL712 cs κ m ρ family)
    (h713 : REL713 cs κ m ρ family) (h714 : RED714 cs κ m ρ family) : PROP72F cs κ m ρ family :=
  ⟨spec_exists hirr hm hρ hadm h712 h713 h714, fun _ _ _ _ => conclusions hirr hm hρ hadm h712 h713⟩

theorem proposition : P1I72.PROP72 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  have h712 : P1HOM.PROP712 := P1HOM.unitProof_P1HOM.2
  obtain ⟨hf, hp⟩ := h712 B W M cs hirr χ m hm ρ hρ ρ' hρ'
  have hrel : P1REL.PROP71R := P1REL.unitProof_P1REL
  obtain ⟨⟨_, hf₁, hf₂⟩, _, hp₁, hp₂⟩ := hrel B W M cs hirr χ m hm ρ hρ ρ' hρ'
  exact ⟨one_family hirr hm hρ (full_admissible hirr hm hρ) hf hf₁ hf₂,
    one_family hirr hm hρ' (positive_admissible hirr hm hρ') hp hp₁ hp₂⟩

end

end HXP1I72Aux

theorem P1I72.unitProof_P1I72 : P1I72.UNIT_P1I72 := by
  exact HXP1I72Aux.proposition
