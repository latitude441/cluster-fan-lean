/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1hom

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP33

open F1 F16 FUSS P1OF

open Classical in
/-- The number of blocks `B(C, uW_D)` of the family whose base flat `u X_D = span{u λ(a) : a ∈ D}` lies in `Fix(w)`. -/
noncomputable def fixBlk {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (w : W) : ℕ :=
  {p : Finset ((B →₀ ℝ) × ℕ) × Finset W | ∃ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), Fam C ∧
      p = (C, (P1C53B.WF cs κ (Dset κ m ρ C)).image (fun v => u * v)) ∧
      ∀ x ∈ Submodule.span ℝ ((fun a => CoxeterSystem.geometricRepresentation cs u (lamL κ a)) ''
          (↑(Dset κ m ρ C) : Set ((B →₀ ℝ) × ℕ))),
        CoxeterSystem.geometricRepresentation cs w x = x}.ncard

/-- Corollary 3.3 for one family `(κ, ρ, Fam)` and one `w`: in every basis of the top cycles, the matrix of `w` has trace
`det(w)` times the number of blocks whose base flat lies in `Fix(w)`. -/
def CHARB {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (w : W) : Prop :=
  ∀ (k : ℕ) (β : Fin k → Finset (FussVtx B) → ℚ),
    (∀ i, P1HOM.IsTopCyc cs κ m ρ Fam (β i)) → LinearIndependent ℚ β →
    (∀ z, P1HOM.IsTopCyc cs κ m ρ Fam z → z ∈ Submodule.span ℚ (Set.range β)) →
    ∀ A : Matrix (Fin k) (Fin k) ℚ, (∀ j, P1HOM.actCh cs w (β j) = ∑ i, A i j • β i) →
      A.trace = (-1 : ℚ) ^ cs.length w * (fixBlk cs κ m ρ Fam w : ℚ)

/-- **Corollary 3.3** (the character, block form), both parking complexes. -/
def UNIT_CAP33 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' → ∀ w : W,
      CHARB cs χ m ρ (IsCl χ m) w ∧ CHARB cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) w

end CAP33

namespace HXCAP33Aux

open Classical F1 F16 F16.Glue FUSS P1OF P1HOM
open scoped BigOperators

private theorem trace_of_block_action {E I J : Type} [AddCommGroup E] [Module ℚ E] [Fintype I]
    (v : I → E) (g : J → E) (hv : LinearIndependent ℚ v) (hg : LinearIndependent ℚ g)
    (hspan : Submodule.span ℚ (Set.range g) = Submodule.span ℚ (Set.range v))
    (L : E →ₗ[ℚ] E) (move : J → J) (d : ℚ) (hmove : ∀ j, L (g j) = d • g (move j))
    (A : Matrix I I ℚ) (hA : ∀ i, L (v i) = ∑ j, A j i • v j) :
    A.trace = d * (Nat.card {j : J // move j = j} : ℚ) := by
  classical
  let V := Submodule.span ℚ (Set.range v)
  let b : Module.Basis I ℚ V := Module.Basis.span hv
  let c : Module.Basis J ℚ V := (Module.Basis.span hg).map (LinearEquiv.ofEq _ _ hspan)
  have hb (i : I) : ((b i : V) : E) = v i := Module.Basis.coe_span_apply hv i
  have hc (j : J) : ((c j : V) : E) = g j := Module.Basis.coe_span_apply hg j
  let : Module.Finite ℚ V := Module.Finite.of_basis b
  let : Finite J := Module.Finite.finite_basis c
  let : Fintype J := Fintype.ofFinite J
  have hInvariant (x : E) (hx : x ∈ V) : L x ∈ V := by
    refine Submodule.span_induction (p := fun y _ => L y ∈ V) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      rw [hA]
      exact Submodule.sum_mem V fun j _ =>
        Submodule.smul_mem V _ (Submodule.subset_span (Set.mem_range_self j))
    · rw [map_zero]
      exact Submodule.zero_mem V
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem V hx hy
    · intro a x _ hx
      rw [map_smul]
      exact Submodule.smul_mem V a hx
  let T : V →ₗ[ℚ] V := L.restrict hInvariant
  have hcolumn (j : I) : T (b j) = ∑ i, A i j • b i := by
    apply Subtype.ext
    change L ((b j : V) : E) = V.subtype (∑ i, A i j • b i)
    simpa only [map_sum, map_smul, Submodule.subtype_apply, hb] using hA j
  have hmatrix : LinearMap.toMatrix b b T = A := by
    ext i j
    rw [LinearMap.toMatrix_apply, hcolumn]
    change b.coord i (∑ k, A k j • b k) = A i j
    rw [map_sum, Finset.sum_eq_single i]
    · simp [Module.Basis.coord_apply]
    · intro k _ hk
      simp [Module.Basis.coord_apply, hk]
    · simp
  have hT (j : J) : T (c j) = d • c (move j) := by
    apply Subtype.ext
    change L ((c j : V) : E) = d • ((c (move j) : V) : E)
    simpa only [hc] using hmove j
  have hdiag (j : J) : LinearMap.toMatrix c c T j j = if move j = j then d else 0 := by
    rw [LinearMap.toMatrix_apply, hT]
    change c.coord j (d • c (move j)) = _
    by_cases h : move j = j <;> simp [Module.Basis.coord_apply, h]
  calc
    A.trace = LinearMap.trace ℚ V T := by rw [LinearMap.trace_eq_matrix_trace ℚ b, hmatrix]
    _ = ∑ j : J, if move j = j then d else 0 := by
      rw [LinearMap.trace_eq_matrix_trace ℚ c, Matrix.trace]
      exact Finset.sum_congr rfl fun j _ => hdiag j
    _ = ∑ _j ∈ Finset.univ.filter (fun j : J => move j = j), d := by rw [Finset.sum_filter]
    _ = d * (Nat.card {j : J // move j = j} : ℚ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_const, nsmul_eq_mul, mul_comm]

section Blocks

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (κ : Bicolouring cs)

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Chain" => Finset (FussVtx B) → ℚ
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "coset" => (fun (f : Finset Label) (u : W) =>
  Finset.image (fun v => u * v) (P1C53B.WF cs κ f))
local notation "BlockKey" => Finset Label × Finset W

private theorem mem_coset_agrees {f : Finset Label} {u v : W} :
    v ∈ coset f u ↔ ∀ a ∈ f, σ v (lamL κ a) = σ u (lamL κ a) := by
  classical
  have hWF (z : W) : z ∈ P1C53B.WF cs κ f ↔ ∀ a ∈ f, σ z (lamL κ a) = lamL κ a := by
    simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]
  rw [P1FCP.mem_image_any]
  constructor
  · rintro ⟨z, hz, rfl⟩
    intro a ha
    rw [geometricRepresentation_mul_apply, (hWF z).mp hz a ha]
  · intro h
    refine ⟨u⁻¹ * v, (hWF _).mpr ?_, by simp⟩
    intro a ha
    rw [geometricRepresentation_mul_apply, h a ha, geometricRepresentation_inv_apply_apply]

private noncomputable def blockKey (m : ℕ) (ρ : Label → ℕ) (C : Finset Label) (u : W) : BlockKey :=
  (C, coset (Dset κ m ρ C) u)

private theorem blockKey_eq_iff (m : ℕ) (ρ : Label → ℕ) {C C' : Finset Label} {u v : W} :
    blockKey cs κ m ρ C u = blockKey cs κ m ρ C' v ↔
      C = C' ∧ ∀ a ∈ Dset κ m ρ C, σ u (lamL κ a) = σ v (lamL κ a) := by
  constructor
  · intro h
    have hC : C = C' := congrArg Prod.fst h
    subst C'
    refine ⟨rfl, (mem_coset_agrees cs κ).mp ?_⟩
    have hU : coset (Dset κ m ρ C) u = coset (Dset κ m ρ C) v := congrArg Prod.snd h
    rw [← hU]
    exact (mem_coset_agrees cs κ).mpr fun _ _ => rfl
  · rintro ⟨rfl, h⟩
    apply congrArg (Prod.mk C)
    apply Finset.ext
    intro z
    simp only [mem_coset_agrees]
    exact ⟨fun h' a ha => (h' a ha).trans (h a ha),
      fun h' a ha => (h' a ha).trans (h a ha).symm⟩

local notation "flatOf" => (fun (f : Finset Label) (u : W) =>
  Submodule.span ℝ (Set.image (fun a => σ u (lamL κ a)) (f : Set Label)))

omit [Fintype B] [Finite W] in
private theorem fixes_span_iff (f : Finset Label) (u w : W) :
    (∀ x ∈ flatOf f u, σ w x = x) ↔ ∀ a ∈ f, σ w (σ u (lamL κ a)) = σ u (lamL κ a) := by
  constructor
  · intro h a ha
    exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro h x hx
    refine Submodule.span_induction (p := fun y _ => σ w y = y) ?_ (map_zero _) ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩
      exact h a ha
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro t x _ hx
      rw [map_smul, hx]

set_option maxHeartbeats 2000000 in
private theorem charb_of_block_basis (m : ℕ) (ρ : Label → ℕ) (family : Finset Label → Prop) (w : W)
    (hBasis : P1HOM.BAS73 cs κ m ρ family) : CAP33.CHARB cs κ m ρ family w := by
  classical
  intro k β hβ hβind hβspan A hA
  obtain ⟨hexists, _, hproperties⟩ := hBasis
  have hchoice (C : Finset Label) (u : W) : ∃ c : Chain,
      family C → IsMinCorr cs κ m ρ family C u c := by
    by_cases hC : family C
    · obtain ⟨c, hc, _⟩ := hexists C u hC
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun hc => (hC hc).elim⟩
  choose correction hCorrection using hchoice
  obtain ⟨hboundary, haction, hind, hspanning⟩ := hproperties correction hCorrection
  let cycle (C : Finset Label) (u : W) := aB cs κ m ρ C u + correction C u
  have cycle_top (C : Finset Label) (u : W) (hC : family C) :
      IsTopCyc cs κ m ρ family (cycle C u) := by
    refine ⟨?_, hboundary C u hC⟩
    intro S hS
    by_cases ha : aB cs κ m ρ C u S = 0
    · have hc : correction C u S ≠ 0 := by
        simpa only [cycle, Pi.add_apply, ha, zero_add] using hS
      obtain ⟨C', v, hC', _, hS'⟩ := (hCorrection C u hC).1.1 S hc
      exact ⟨C', v, hC', hS'⟩
    · by_contra! hn
      apply ha
      unfold aB
      exact Finset.sum_eq_zero fun v _ => ite_eq_right (hn C v hC)
  have cycle_eq {C C' : Finset Label} {u v : W} (hC : family C)
      (h : blockKey cs κ m ρ C u = blockKey cs κ m ρ C' v) : cycle C u = cycle C' v := by
    have hCeq : C = C' := congrArg Prod.fst h
    subst C'
    have hcoset : coset (Dset κ m ρ C) u = coset (Dset κ m ρ C) v := congrArg Prod.snd h
    have ha : aB cs κ m ρ C u = aB cs κ m ρ C v := by
      funext S
      unfold aB
      exact Finset.sum_congr hcoset (fun _ _ => rfl)
    have hu : IsMinCorr cs κ m ρ family C v (correction C u) := by
      have hmin := hCorrection C u hC
      unfold IsMinCorr IsCorr at hmin ⊢
      rw [← ha]
      exact hmin
    obtain ⟨c, _, unique⟩ := hexists C v hC
    have hc := (unique _ hu).trans (unique _ (hCorrection C v hC)).symm
    simp only [cycle, ha, hc]
  let blocks : Set BlockKey := {p | ∃ C u, family C ∧ p = blockKey cs κ m ρ C u}
  let J := ↥blocks
  let block (C : Finset Label) (u : W) (hC : family C) : J :=
    ⟨blockKey cs κ m ρ C u, ⟨C, u, hC, rfl⟩⟩
  have hrepr (j : J) : ∃ C u, ∃ hC : family C, block C u hC = j := by
    obtain ⟨C, u, hC, he⟩ := j.property
    exact ⟨C, u, hC, Subtype.ext he.symm⟩
  choose C u hFam hrep using hrepr
  have hkey (j : J) : blockKey cs κ m ρ (C j) (u j) = j.val :=
    congrArg Subtype.val (hrep j)
  let γ (j : J) := cycle (C j) (u j)
  have cycle_at (D : Finset Label) (v : W) (hD : family D) : γ (block D v hD) = cycle D v :=
    cycle_eq (hFam _) (hkey (block D v hD))
  let move (j : J) : J := block (C j) (w * u j) (hFam j)
  have hmove (j : J) : actCh cs w (γ j) = (-1 : ℚ) ^ cs.length w • γ (move j) := by
    change actCh cs w (cycle (C j) (u j)) = _ • γ (block (C j) (w * u j) (hFam j))
    rw [cycle_at _ _ (hFam j)]
    exact haction (C j) (u j) w (hFam j)
  have hγind : LinearIndependent ℚ γ := by
    rw [linearIndependent_iff']
    intro s x hz i hi
    let rep (j : J) : Finset Label × W := (C j, u j)
    have hRepInj : Function.Injective rep := by
      intro i j h
      apply Subtype.ext
      exact (hkey i).symm.trans ((congrArg (fun p : Finset Label × W =>
        blockKey cs κ m ρ p.1 p.2) h).trans (hkey j))
    let e : J ↪ Finset Label × W := ⟨rep, hRepInj⟩
    let coeff (p : Finset Label × W) : ℚ := if h : family p.1 then x (block p.1 p.2 h) else 0
    have hcoeff (j : J) : coeff (rep j) = x j := by
      change (if h : family (C j) then x (block (C j) (u j) h) else 0) = x j
      rw [dite_eq_left (hFam j), hrep j]
    have hF : ∀ p ∈ s.map e, family p.1 := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hp
      exact hFam j
    have hDistinct : ∀ p ∈ s.map e, ∀ q ∈ s.map e, p ≠ q →
        ¬ (p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ P1C53B.WF cs κ (Dset κ m ρ p.1)) := by
      intro p hp q hq hpq hsame
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨hC, hW⟩ := hsame
      apply hpq
      apply congrArg e
      apply Subtype.ext
      rw [← hkey j, ← hkey l]
      apply (blockKey_eq_iff cs κ m ρ).mpr
      refine ⟨hC, ?_⟩
      have hm : u l ∈ coset (Dset κ m ρ (C j)) (u j) :=
        P1FCP.mem_image_any.mpr ⟨(u j)⁻¹ * u l, hW, by simp⟩
      exact fun a ha => ((mem_coset_agrees cs κ).mp hm a ha).symm
    have hz' : ∑ p ∈ s.map e, coeff p • cycle p.1 p.2 = 0 := by
      rw [Finset.sum_map]
      change (∑ j ∈ s, coeff (rep j) • γ j) = 0
      simpa only [hcoeff] using hz
    exact (hcoeff i).symm.trans
      (hind _ coeff hF hDistinct hz' _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
  have hspan : Submodule.span ℚ (Set.range γ) = Submodule.span ℚ (Set.range β) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hβspan _ (cycle_top (C j) (u j) (hFam j))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨s, x, hs, hz⟩ := hspanning (β i) (hβ i)
      rw [hz]
      refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
      change cycle p.1 p.2 ∈ Submodule.span ℚ (Set.range γ)
      rw [← cycle_at p.1 p.2 (hs p hp)]
      exact Submodule.subset_span (Set.mem_range_self _)
  let fixed : Set BlockKey := {p | ∃ D v, family D ∧ p = blockKey cs κ m ρ D v ∧
    ∀ x ∈ flatOf (Dset κ m ρ D) v, σ w x = x}
  have hfixed (j : J) : move j = j ↔ j.val ∈ fixed := by
    have he : move j = j ↔ blockKey cs κ m ρ (C j) (w * u j) = blockKey cs κ m ρ (C j) (u j) :=
      ⟨fun h => (congrArg Subtype.val h).trans (hkey j).symm,
        fun h => Subtype.ext (h.trans (hkey j))⟩
    rw [he, blockKey_eq_iff]
    simp only [true_and, geometricRepresentation_mul_apply]
    constructor
    · intro h
      exact ⟨C j, u j, hFam j, (hkey j).symm, (fixes_span_iff cs κ _ _ w).mpr h⟩
    · rintro ⟨D, v, _, hEq, h⟩
      obtain ⟨hD, hpoints⟩ := (blockKey_eq_iff cs κ m ρ).mp ((hkey j).trans hEq)
      intro a ha
      rw [hpoints a ha]
      exact (fixes_span_iff cs κ _ _ w).mp h a (hD ▸ ha)
  have hsubset : fixed ⊆ blocks := by
    rintro p ⟨D, v, hD, he, _⟩
    exact ⟨D, v, hD, he⟩
  let fixedEquiv : {j : J // move j = j} ≃ fixed :=
    { toFun := fun j => ⟨j.val.val, (hfixed j.val).mp j.property⟩
      invFun := fun p => ⟨⟨p.val, hsubset p.property⟩, (hfixed _).mpr p.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hcard : Nat.card {j : J // move j = j} = CAP33.fixBlk cs κ m ρ family w :=
    (Nat.card_congr fixedEquiv).trans (Nat.card_coe_set_eq fixed)
  let L : Chain →ₗ[ℚ] Chain :=
    { toFun := actCh cs w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← hcard]
  exact trace_of_block_action β γ hβind hγind hspan L move ((-1 : ℚ) ^ cs.length w) hmove A hA

end Blocks

end HXCAP33Aux

theorem CAP33.unitProof_CAP33 : CAP33.UNIT_CAP33 := by
  intro B W hB hDec M hGrp hFin cs hirr χ m hm ρ hρ ρ' hρ' w
  have basis : P1HOM.THM73 := P1HOM.unitProof_P1HOM.1
  obtain ⟨full, positive⟩ := @basis B W hB hDec M hGrp hFin cs hirr χ m hm ρ hρ ρ' hρ'
  exact ⟨HXCAP33Aux.charb_of_block_basis cs χ m ρ _ w full,
    HXCAP33Aux.charb_of_block_basis cs (P1T51B.swapC χ) m ρ' _ w positive⟩
