/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1blk
public import Library.Steps.P1flm
public import Library.StepsTwo.P2wfr

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1K57

open F1 F16 FUSS P1OF

open Classical in
/-- `Q(X)`: the number of m-clusters `C` with `X_{D(C)} = span λ(D(C))` in the `W`-orbit of `X`. -/
noncomputable def QF {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (X : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  {C : Finset ((B →₀ ℝ) × ℕ) | IsCl χ m C ∧
    P2L2.SameType cs X (Submodule.span ℝ (((Dset χ m ρ C).image (lamL χ) : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)))}.ncard

open Classical in
/-- `Q⁺(X)`: the number of positive m-clusters `C` with `X'_{D'(HC)}` (exchanged colouring) in the `W`-orbit of `X`. -/
noncomputable def QP {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (X : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  {C : Finset ((B →₀ ℝ) × ℕ) | (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
    P2L2.SameType cs X (Submodule.span ℝ (((Dset (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m))).image
      (lamL (P1T51B.swapC χ)) : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)))}.ncard

open Classical in
/-- **Corollary 5.7, the index identities**: `b_X |W_X| = |N(X)| Q(X)` (full complex) and `b_X |W_X| = |N(X)| Q⁺(X)` (positive
complex), `b_X` the number of blocks with base flat `X`. -/
def BIDX : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
    ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
      ({S | ∃ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), IsCl χ m C ∧ S = P1BLK.parkBlock cs χ (Dset χ m ρ C) C u ∧
          Submodule.span ℝ (((pf χ (Dset χ m ρ C) u).image FussVtx.pt : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) = X}.ncard : ℤ) *
        P2T1.cardWX cs X = P2T1.cardN cs X * (QF cs χ m ρ X : ℤ) ∧
      ({S | ∃ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
          S = P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u ∧
          Submodule.span ℝ (((pf χ (P1BLK.Dpos χ m ρ' C) u).image FussVtx.pt : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) = X}.ncard : ℤ) *
        P2T1.cardWX cs X = P2T1.cardN cs X * (QP cs χ m ρ' X : ℤ)

/-- **Corollary 5.7, `Q(X) = κ(W, X, m)`**. -/
def QKAP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X → (QF cs χ m ρ X : ℤ) = P2T1.Kpos cs χ X m

/-- Corollary 5.7 without its `κ⁺` clause; -/
def UNIT_P1K57 : Prop := BIDX ∧ (P1FLM.HKZ → QKAP)

end P1K57

namespace P1K57A

/-- Corollary 5.7, the index identities b_X |W_X| = |N(X)| Q(X) (full) and b_X |W_X| = |N(X)| Q+(X) (positive): -/
def UNIT_P1K57A : Prop := P1K57.BIDX

end P1K57A

namespace HXP1K57AAux

open F1 F16 FUSS P1OF

private theorem count_representatives {A T G : Type} [Group G]
    (ok : A → G → Prop) (value : A → G → T) (K : Set G)
    (shift : ∀ {a u v}, ok a u → v ∈ K → ok a (v * u))
    (same : ∀ {a b u v}, ok a u → ok b v →
      (value a u = value b v ↔ a = b ∧ u * v⁻¹ ∈ K)) :
    {t | ∃ a u, ok a u ∧ t = value a u}.ncard * K.ncard =
      {p : A × G | ok p.1 p.2}.ncard := by
  classical
  let targets : Set T := {t | ∃ a u, ok a u ∧ t = value a u}
  have hex (t : targets) : ∃ p : A × G, ok p.1 p.2 ∧ value p.1 p.2 = t.val := by
    obtain ⟨a, u, h, e⟩ := t.property
    exact ⟨(a, u), h, e.symm⟩
  choose rep hrep hvalue using hex
  have shifted_value (t : targets) (v : G) (hv : v ∈ K) :
      value (rep t).1 (v * (rep t).2) = t.val := by
    apply Eq.trans _ (hvalue t)
    apply (same (shift (hrep t) hv) (hrep t)).2
    exact ⟨rfl, by simpa [mul_assoc] using hv⟩
  change targets.ncard * K.ncard = _
  rw [← Set.ncard_prod]
  refine Set.ncard_congr (fun p hp => ((rep ⟨p.1, hp.1⟩).1, p.2 * (rep ⟨p.1, hp.1⟩).2)) ?_ ?_ ?_
  · intro p hp
    exact shift (hrep ⟨p.1, hp.1⟩) hp.2
  · intro p q hp hq h
    have h₁ : p.1 = q.1 := by
      calc
        p.1 = value (rep ⟨p.1, hp.1⟩).1 (p.2 * (rep ⟨p.1, hp.1⟩).2) :=
          (shifted_value ⟨p.1, hp.1⟩ p.2 hp.2).symm
        _ = value (rep ⟨q.1, hq.1⟩).1 (q.2 * (rep ⟨q.1, hq.1⟩).2) :=
          congrArg (fun r : A × G => value r.1 r.2) h
        _ = q.1 := shifted_value ⟨q.1, hq.1⟩ q.2 hq.2
    have e : (⟨p.1, hp.1⟩ : targets) = ⟨q.1, hq.1⟩ := Subtype.ext h₁
    have h₂ := congrArg Prod.snd h
    change p.2 * (rep ⟨p.1, hp.1⟩).2 = q.2 * (rep ⟨q.1, hq.1⟩).2 at h₂
    rw [e] at h₂
    exact Prod.ext h₁ (mul_right_cancel h₂)
  · intro p hp
    let t : targets := ⟨value p.1 p.2, p.1, p.2, hp, rfl⟩
    have h := (same hp (hrep t)).1 (hvalue t).symm
    refine ⟨(t.val, p.2 * (rep t).2⁻¹), ⟨t.property, h.2⟩, ?_⟩
    exact Prod.ext h.1.symm (by simp [mul_assoc])

variable {B W : Type} [Fintype B] [Group W] [Finite W]
variable {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "V" => B →₀ ℝ
local notation "Labels" => Finset (V × ℕ)
local notation "σ" => CoxeterSystem.geometricRepresentation cs

omit [Fintype B] [Finite W] in
private theorem map_group_mul (Y : Submodule ℝ V) (u v : W) :
    (Y.map (σ u)).map (σ v) = Y.map (σ (v * u)) := by
  rw [← Submodule.map_comp, map_mul, Module.End.mul_eq_comp]

omit [Fintype B] [Finite W] in
private theorem map_group_one (Y : Submodule ℝ V) : Y.map (σ (1 : W)) = Y := by
  rw [map_one, Module.End.one_eq_id, Submodule.map_id]

omit [Fintype B] [Finite W] in
private theorem same_type_iff (X Y : Submodule ℝ V) :
    P2L2.SameType cs X Y ↔ ∃ u : W, Y.map (σ u) = X := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    rw [hu, map_group_mul, inv_mul_cancel, map_group_one]
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    rw [← hu, map_group_mul, inv_mul_cancel, map_group_one]

omit [Fintype B] [Finite W] in
private theorem fixes_span (g : W) (s : Set V) :
    (∀ x ∈ Submodule.span ℝ s, σ g x = x) ↔ ∀ x ∈ s, σ g x = x := by
  constructor
  · intro h x hx
    exact h x (Submodule.subset_span hx)
  · intro h x hx
    have hle : Submodule.span ℝ s ≤ LinearMap.ker (σ g - LinearMap.id) := by
      apply Submodule.span_le.mpr
      intro y hy
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h y hy))
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hx))

section BlockCount

variable [DecidableEq B]

private theorem fixes_translated_span (χ : Bicolouring cs) (D : Labels) (u v : W) :
    u⁻¹ * v ∈ P1C53B.WF cs χ D ↔
      ∀ x ∈ (Submodule.span ℝ ((D.image (lamL χ) : Finset V) : Set V)).map (σ u),
        σ (v * u⁻¹) x = x := by
  classical
  unfold P1C53B.WF
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Submodule.map_span, fixes_span]
  simp only [Finset.coe_image, Set.image_image, Set.forall_mem_image]
  refine forall₂_congr fun a _ => ?_
  have h : σ (v * u⁻¹) (σ u (lamL χ a)) = σ v (lamL χ a) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [h, map_mul, Module.End.mul_apply]
  constructor
  · intro h'
    have e := congrArg (σ u) h'
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
  · intro h'
    rw [h', ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

open Classical in
private theorem index_from_representatives {T : Type} (χ : Bicolouring cs) (P : Labels → Prop)
    (D : Labels → Labels) (block : Labels → W → T)
    (X : Submodule ℝ V)
    (different : ∀ C C' u v, P C → P C' →
      block C u = block C' v → C = C')
    (coset : ∀ C u v, P C →
      (block C u = block C v ↔ u⁻¹ * v ∈ P1C53B.WF cs χ (D C)))
    (base : ∀ C u, P C →
      Submodule.span ℝ (((pf χ (D C) u).image FussVtx.pt : Finset V) : Set V) =
        (Submodule.span ℝ ((D C).image (lamL χ) : Set V)).map (σ u)) :
    ({S | ∃ C u, P C ∧ S = block C u ∧
      Submodule.span ℝ (((pf χ (D C) u).image FussVtx.pt : Finset V) : Set V) = X}.ncard : ℤ) *
      P2T1.cardWX cs X = P2T1.cardN cs X *
        ({C | P C ∧ P2L2.SameType cs X (Submodule.span ℝ ((D C).image (lamL χ) : Set V))}.ncard : ℤ) := by
  let Y (C : Labels) : Submodule ℝ V := Submodule.span ℝ ((D C).image (lamL χ) : Set V)
  let ok (C : Labels) (u : W) : Prop := P C ∧ (Y C).map (σ u) = X
  let K : Set W := {v | ∀ x ∈ X, σ v x = x}
  let N : Set W := {v | X.map (σ v) = X}
  have shift {C u v} (h : ok C u) (hv : v ∈ N) : ok C (v * u) := by
    refine ⟨h.1, ?_⟩
    rw [← map_group_mul, h.2]
    exact hv
  have hKN : K ⊆ N := by
    intro v hv
    change X.map (σ v) = X
    apply le_antisymm
    · rintro x ⟨z, hz, rfl⟩
      rwa [hv z hz]
    · intro x hx
      exact ⟨x, hx, hv x hx⟩
  have same_block {C C' u v} (h : ok C u) (h' : ok C' v) :
      block C u = block C' v ↔ C = C' ∧ u * v⁻¹ ∈ K := by
    constructor
    · intro he
      have e := different C C' u v h.1 h'.1 he
      subst C'
      refine ⟨rfl, ?_⟩
      have hw := (fixes_translated_span cs χ (D C) v u).1 ((coset C v u h.1).1 he.symm)
      change ∀ x ∈ (Y C).map (σ v), σ (u * v⁻¹) x = x at hw
      change ∀ x ∈ X, σ (u * v⁻¹) x = x
      rwa [h'.2] at hw
    · rintro ⟨rfl, hv⟩
      apply Eq.symm
      apply (coset C v u h.1).2
      apply (fixes_translated_span cs χ (D C) v u).2
      change ∀ x ∈ (Y C).map (σ v), σ (u * v⁻¹) x = x
      rw [h'.2]
      exact hv
  have same_cluster {C C' u v} (h : ok C u) (h' : ok C' v) :
      C = C' ↔ C = C' ∧ u * v⁻¹ ∈ N := by
    refine ⟨?_, And.left⟩
    rintro rfl
    refine ⟨rfl, ?_⟩
    change X.map (σ (u * v⁻¹)) = X
    calc
      _ = ((Y C).map (σ v)).map (σ (u * v⁻¹)) :=
        congrArg (fun Z : Submodule ℝ V => Z.map (σ (u * v⁻¹))) h'.2.symm
      _ = X := by rw [map_group_mul, mul_assoc, inv_mul_cancel, mul_one, h.2]
  have hb := count_representatives ok block K (fun h hv => shift h (hKN hv)) same_block
  have hc := count_representatives ok (fun C _ => C) N shift same_cluster
  have eBlock : {S | ∃ C u, P C ∧ S = block C u ∧
      Submodule.span ℝ (((pf χ (D C) u).image FussVtx.pt : Finset V) : Set V) = X} =
      {S | ∃ C u, ok C u ∧ S = block C u} := by
    ext S
    constructor
    · rintro ⟨C, u, hC, e, hs⟩
      exact ⟨C, u, ⟨hC, (base C u hC).symm.trans hs⟩, e⟩
    · rintro ⟨C, u, h, e⟩
      exact ⟨C, u, h.1, e, (base C u h.1).trans h.2⟩
  have eCluster : {C | P C ∧ P2L2.SameType cs X (Y C)} =
      {a | ∃ C u, ok C u ∧ a = C} := by
    ext a
    constructor
    · rintro ⟨hC, h⟩
      obtain ⟨u, hu⟩ := (same_type_iff cs X (Y a)).1 h
      exact ⟨a, u, ⟨hC, hu⟩, rfl⟩
    · rintro ⟨C, u, h, rfl⟩
      exact ⟨h.1, (same_type_iff cs X (Y a)).2 ⟨u, h.2⟩⟩
  change (_ : ℤ) * (K.ncard : ℤ) = (N.ncard : ℤ) * (_ : ℤ)
  rw [eBlock, eCluster]
  exact_mod_cast (hb.trans hc.symm).trans (Nat.mul_comm _ _)

end BlockCount

open Classical in
private theorem positive_span (χ : Bicolouring cs) (m : ℕ) (ρ : V × ℕ → ℕ) (C : Labels)
    (hC : ∀ a ∈ C, a.1 ∈ positiveRoots cs) :
    Submodule.span ℝ ((Dset (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m))).image
        (lamL (P1T51B.swapC χ)) : Set V) =
      (Submodule.span ℝ ((P1BLK.Dpos χ m ρ C).image (lamL χ) : Set V)).map (σ (χ.prod false)) := by
  let E := Dset (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m))
  have hE : (P1BLK.Dpos χ m ρ C).image (P1T51B.H χ m) = E := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp ha
      exact (P1FCP.mem_filter_any.mp hb).2
    · intro ha
      have hm : a ∈ C.image (P1T51B.H χ m) := (P1FCP.mem_filter_any.mp ha).1
      obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp hm
      exact P1FCP.mem_image_any.mpr ⟨b, P1FCP.mem_filter_any.mpr ⟨hb, ha⟩, rfl⟩
  change Submodule.span ℝ (E.image (lamL (P1T51B.swapC χ)) : Set V) = _
  rw [← hE, Submodule.map_span]
  simp only [Finset.coe_image, Set.image_image]
  have signs (a) (ha : a ∈ P1BLK.Dpos χ m ρ C) :=
    HXP1T51BAux.positive_halfStep χ (m := m) (hC a (P1FCP.mem_filter_any.mp ha).1)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hm := Submodule.subset_span (R := ℝ) (Set.mem_image_of_mem (σ (χ.prod false) ∘ lamL χ) ha)
    rcases signs a ha with he | he
    · simpa only [Function.comp_apply, he] using hm
    · change lamL (P1T51B.swapC χ) (P1T51B.H χ m a) ∈ _
      rw [he]
      exact Submodule.neg_mem _ hm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hm := Submodule.subset_span (R := ℝ)
      (Set.mem_image_of_mem (lamL (P1T51B.swapC χ) ∘ P1T51B.H χ m) ha)
    rcases signs a ha with he | he
    · simpa only [Function.comp_apply, he] using hm
    · change σ (χ.prod false) (lamL χ a) ∈ _
      rw [show σ (χ.prod false) (lamL χ a) = -lamL (P1T51B.swapC χ) (P1T51B.H χ m a) by rw [he, neg_neg]]
      exact Submodule.neg_mem _ hm

omit [Fintype B] [Finite W] in
private theorem same_type_map (X Y : Submodule ℝ V) (v : W) :
    P2L2.SameType cs X (Y.map (σ v)) ↔ P2L2.SameType cs X Y := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨v⁻¹ * u, ?_⟩
    rw [← map_group_mul, ← hu, map_group_mul, inv_mul_cancel, map_group_one]
  · rintro ⟨u, hu⟩
    exact ⟨v * u, by rw [hu, map_group_mul]⟩

section FullComplex

variable [DecidableEq B]

variable (χ : Bicolouring cs) (m : ℕ)

open Classical in
private theorem full_index (labelOrder : (B →₀ ℝ) × ℕ → ℕ) (hirr : F16.IsIrreducible M)
    (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m labelOrder)
    (X : Submodule ℝ V) :
    ({S | ∃ (C : Labels) (u : W),
      IsCl χ m C ∧ S = P1BLK.parkBlock cs χ (Dset χ m labelOrder C) C u ∧
        Submodule.span ℝ (((pf χ (Dset χ m labelOrder C) u).image FussVtx.pt : Finset V) : Set V) = X}.ncard : ℤ) *
      P2T1.cardWX cs X =
      P2T1.cardN cs X * (P1K57.QF cs χ m labelOrder X : ℤ) := by
  obtain ⟨_, _, disjoint, coset, _, least, _, base, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hirr χ m hm labelOrder hρ
  have h := index_from_representatives cs χ (IsCl χ m) (Dset χ m labelOrder)
    (fun C u => P1BLK.parkBlock cs χ (Dset χ m labelOrder C) C u) X
    (fun C C' u v hC hC' e => (disjoint C C' u v _ hC hC'
      (least C u hC).1 (e ▸ (least C u hC).1)).1) coset base
  simpa only [P1K57.QF, Finset.coe_image] using h

end FullComplex

theorem bidx : P1K57.BIDX := by
  classical
  intro B W _ _ M _ _ _ cs hirr χ m hm ρ hρ ρ' hρ' X _
  obtain ⟨_, _, _, _, disjointP, cosetP, _, leastP, _, baseP, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm ρ' hρ'
  constructor
  · exact full_index cs χ m ρ hirr hm hρ X
  · let Pos := fun C : Finset (((B →₀ ℝ) × ℕ)) => IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs
    have h := index_from_representatives cs χ Pos (P1BLK.Dpos χ m ρ')
      (fun C u => P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u) X
      (fun C C' u v hC hC' e => (disjointP C C' u v _ hC hC'
        (leastP C u hC).1 (e ▸ (leastP C u hC).1)).1) cosetP baseP
    have he : {C | Pos C ∧ P2L2.SameType cs X
        (Submodule.span ℝ ((P1BLK.Dpos χ m ρ' C).image (lamL χ) : Set (B →₀ ℝ)))}.ncard =
        P1K57.QP cs χ m ρ' X := by
      unfold P1K57.QP
      congr 1
      ext C
      constructor
      · rintro ⟨hC, ht⟩
        refine ⟨hC, ?_⟩
        rw [positive_span cs χ m ρ' C hC.2, same_type_map]
        simpa only [Finset.coe_image] using ht
      · rintro ⟨hC, ht⟩
        refine ⟨hC, ?_⟩
        rw [positive_span cs χ m ρ' C hC.2, same_type_map] at ht
        simpa only [Finset.coe_image] using ht
    rw [he] at h
    simpa only [Finset.coe_image] using h

end HXP1K57AAux

theorem P1K57A.unitProof_P1K57A : P1K57A.UNIT_P1K57A := by
  exact HXP1K57AAux.bidx

namespace P1K57B

def UNIT_P1K57B : Prop := P1FLM.HKZ → P1K57.QKAP

end P1K57B

namespace HXP1K57BAux

open F1 F16 FUSS P1OF

section BlockRegions

open F16.Glue P1BLK

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => B →₀ ℝ
local notation "Space" => Submodule ℝ V
local notation "Λ" => V × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face
local notation "σ" => CoxeterSystem.geometricRepresentation cs

open Classical in
private noncomputable def faceSpan {B : Type} (S : Finset (FussVtx B)) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ ((S.image FussVtx.pt : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))

private theorem spanPF (f : Finset Λ) (u : W) :
    faceSpan (pf χ f u) = Submodule.span ℝ (Set.range fun a : f => σ u (lamL χ a.1)) := by
  classical
  unfold faceSpan
  apply congrArg (Submodule.span ℝ)
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hv
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact Finset.mem_coe.2 (P1FCP.mem_image_any.2 ⟨_, P1FCP.mem_image_any.2 ⟨a, a.property, rfl⟩, rfl⟩)

private theorem finrankPF (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {f : Finset Λ} (hf : f ∈ gammaP χ m) (u : W) :
    Module.finrank ℝ (faceSpan (pf χ f u)) = f.card := by
  have hf' := (P1L44S.unitProof_P1L44S B W M cs hir χ m hm).1 f hf
  have h : LinearIndependent ℝ (fun a : f => σ u (lamL χ a.1)) :=
    hf'.map' (σ u) (LinearMap.ker_eq_bot.mpr (geometricRepresentation_apply_injective cs u))
  rw [spanPF, finrank_span_eq_card h]
  simp

private theorem memFix (w : W) (x : V) : x ∈ PRINTBR.fixSp cs w ↔ σ w x = x := by
  change x ∈ LinearMap.ker (σ w - LinearMap.id) ↔ _
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

private theorem spanPF_flat (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {C f : Finset Λ} (hC : IsCl χ m C) (hf : f ⊆ C) (u : W) :
    P2T1.IsFlat cs (faceSpan (pf χ f u)) := by
  classical
  let r (a : Λ) := σ u (wallR cs (lamL χ) C a)
  let refl (a : Λ) := rootRefl cs (r a)
  let p (a : Λ) := σ u (lamL χ a)
  let form := F16.CoxeterMatrix.geometricForm M
  have walls (a) (ha : a ∈ C) := P1MIN2.l44_proved B W M cs hir χ m hm C hC a ha
  have hr (a) (ha : a ∈ C) : r a ∈ roots cs :=
    geometricRepresentation_mem_roots cs u (walls a ha).1.1
  have pair (a b : Λ) : form (r a) (p b) = form (wallR cs (lamL χ) C a) (lamL χ b) :=
    geometricForm_geometricRepresentation cs u _ _
  let A := (C \ f).image refl
  refine ⟨A, ?_, ?_⟩
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hw
    exact F73.RootApi.isReflection_rootRefl cs (hr a (Finset.mem_sdiff.1 ha).1)
  have hli : LinearIndependent ℝ (fun a : C => p a.1) :=
    ((P1L44S.unitProof_P1L44S B W M cs hir χ m hm).1 C hC.1).map' (σ u)
      (LinearMap.ker_eq_bot.mpr (geometricRepresentation_apply_injective cs u))
  have ht : Submodule.span ℝ (Set.range fun a : C => p a.1) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, Module.finrank_finsupp_self, finrank_span_eq_card hli, Fintype.card_coe, hC.2]
  let basis := Module.Basis.mk hli ht.ge
  have hb (a : C) : basis a = p a.1 := Module.Basis.mk_apply _ _ a
  have orth (x : V) : x ∈ (⨅ w ∈ A, PRINTBR.fixSp cs w) ↔ ∀ a ∈ C \ f, form (r a) x = 0 := by
    simp only [Submodule.mem_iInf]
    constructor
    · intro h a ha
      exact (F73.RootApi.rootRefl_fix_iff cs (hr a (Finset.mem_sdiff.1 ha).1) x).1
        ((memFix cs _ _).1 (h _ (P1FCP.mem_image_any.2 ⟨a, ha, rfl⟩)))
    · intro h w hw
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hw
      exact (memFix cs _ _).2 ((F73.RootApi.rootRefl_fix_iff cs (hr a (Finset.mem_sdiff.1 ha).1) x).2 (h a ha))
  rw [spanPF]
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro a
    apply (orth _).2
    intro b hbf
    obtain ⟨hbC, hbn⟩ := Finset.mem_sdiff.1 hbf
    rw [pair]
    exact (walls b hbC).2.1 a (hf a.property) (fun e => hbn (e ▸ a.property))
  · intro x hx
    have he : ∑ a : C, basis.repr x a • p a.1 = x := by
      simpa only [hb] using basis.sum_repr x
    have hz (a : C) (ha : a.1 ∉ f) : basis.repr x a = 0 := by
      have h0 := (orth x).1 hx a (Finset.mem_sdiff.2 ⟨a.property, ha⟩)
      rw [← he, map_sum, Finset.sum_eq_single a] at h0
      · rw [map_smul, smul_eq_mul, pair] at h0
        exact (mul_eq_zero.mp h0).resolve_right (walls a a.property).2.2
      · intro b _ hba
        rw [map_smul, pair, (walls a a.property).2.1 b b.property (fun h => hba (Subtype.ext h)), smul_zero]
      · simp
    have hxsum : ∑ a : C, basis.repr x a • p a.1 ∈ Submodule.span ℝ (Set.range fun a : f => p a.1) := by
      apply Submodule.sum_mem
      intro a _
      by_cases ha : a.1 ∈ f
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
      · simp [hz a ha]
    exact he ▸ hxsum

private noncomputable def flatsBelow (Y : Space) : Finset Space := by
  classical
  exact (HXP1FLMAux.flats_finite cs).toFinset.filter (fun X => X ≤ Y)

private theorem memFlatsBelow (X Y : Space) : X ∈ flatsBelow cs Y ↔ P2T1.IsFlat cs X ∧ X ≤ Y := by
  classical
  simp [flatsBelow]

private noncomputable def commonFace (S : Block) : Face := by
  classical
  exact (S.biUnion id).filter (fun a => ∀ f ∈ S, a ∈ f)

private theorem commonFace_eq {S : Block} {L : Face} (hL : L ∈ S) (hmin : ∀ f ∈ S, L ⊆ f) :
    commonFace S = L := by
  classical
  ext a
  simp only [commonFace, Finset.mem_filter, Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨_, ha⟩ => ha L hL, fun ha => ⟨⟨L, hL, ha⟩, fun f hf => hmin f hf ha⟩⟩

private noncomputable def facesBySpan (Δ : Finset Face) (Y : Space) : ℤ := by
  classical
  exact ((Δ.filter fun S => faceSpan S = Y).card : ℤ)

private theorem faceSpan_mono {S T : Face} (h : S ⊆ T) : faceSpan S ≤ faceSpan T := by
  classical
  unfold faceSpan
  apply Submodule.span_mono
  intro x hx
  obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
  exact Finset.mem_coe.2 (P1FCP.mem_image_any.2 ⟨v, h hv, rfl⟩)

open Classical in
private theorem regionAtBase (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {C D : Finset Λ}
    (hC : IsCl χ m C) (hD : D ⊆ C) (u : W)
    (least : pf χ D u ∈ parkBlock cs χ D C u ∧ ∀ S ∈ parkBlock cs χ D C u, pf χ D u ⊆ S) :
    ((parkBlock cs χ D C u).filter fun S => faceSpan S = faceSpan (pf χ D u)).card =
      P1FLM.rXY cs (faceSpan (pf χ D u)) (faceSpan (pf χ D u)) := by
  rw [HXP1FLMAux.rXY_self]
  have hf : ((parkBlock cs χ D C u).filter fun S => faceSpan S = faceSpan (pf χ D u)) = {pf χ D u} := by
    ext S
    rw [Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨hmem, he⟩ := P1FCP.mem_filter_any.1 h
      have hsub := least.2 S hmem
      obtain ⟨⟨f, v⟩, hf, rfl⟩ := P1FCP.mem_image_any.1 hmem
      have hfc := Finset.mem_powerset.1 (P1FCP.mem_filter_any.1 (Finset.mem_product.1 hf).1).1
      have e := congrArg (fun X : Space => Module.finrank ℝ X) he
      have hr : f.card = D.card := (finrankPF cs χ hir hm (P1FCP.gammaP_sub χ m hC.1 hfc) (u * v)).symm.trans
        (e.trans (finrankPF cs χ hir hm (P1FCP.gammaP_sub χ m hC.1 hD) u))
      apply (Finset.eq_of_subset_of_card_le hsub _).symm
      rw [P1FCP.pf_card, P1FCP.pf_card]
      exact hr.le
    · rintro rfl
      exact P1FCP.mem_filter_any.2 ⟨least.1, rfl⟩
  rw [hf, Finset.card_singleton]

private theorem triangular_of_regions (Δ : Finset Face) (Q : Finset Λ → Prop)
    (D : Finset Λ → Finset Λ)
    (included : ∀ C u, Q C → parkBlock cs χ (D C) C u ⊆ Δ)
    (cover : ∀ S ∈ Δ, ∃ C u, Q C ∧ S ∈ parkBlock cs χ (D C) C u)
    (unique : ∀ C C' u u' S, Q C → Q C' → S ∈ parkBlock cs χ (D C) C u →
      S ∈ parkBlock cs χ (D C') C' u' → C = C' ∧ parkBlock cs χ (D C) C u = parkBlock cs χ (D C') C' u')
    (least : ∀ C u, Q C → pf χ (D C) u ∈ parkBlock cs χ (D C) C u ∧
      ∀ S ∈ parkBlock cs χ (D C) C u, pf χ (D C) u ⊆ S)
    (flat : ∀ C u, Q C → P2T1.IsFlat cs (faceSpan (pf χ (D C) u)))
    (regions : ∀ C u, Q C → ∀ Y, faceSpan (pf χ (D C) u) ≤ Y → P2T1.IsFlat cs Y →
      ((parkBlock cs χ (D C) C u).filter fun S => faceSpan S = Y).card = P1FLM.rXY cs (faceSpan (pf χ (D C) u)) Y) :
    P1FLM.HTRI cs (fun X => (({S : Block | ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u ∧
      faceSpan (pf χ (D C) u) = X}).ncard : ℤ)) (facesBySpan Δ) := by
  classical
  intro Y hY
  let I := Δ.powerset.filter (fun S => ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u)
  let key (S : Block) := faceSpan (commonFace S)
  let slice (S : Block) := S.filter (fun T => faceSpan T = Y)
  have memI (S : Block) : S ∈ I ↔ ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u := by
    rw [Finset.mem_filter]
    refine ⟨And.right, ?_⟩
    rintro ⟨C, u, hC, rfl⟩
    exact ⟨Finset.mem_powerset.2 (included C u hC), C, u, hC, rfl⟩
  have hkey (C u) (hC : Q C) : key (parkBlock cs χ (D C) C u) = faceSpan (pf χ (D C) u) := by
    unfold key
    rw [commonFace_eq (least C u hC).1 (least C u hC).2]
  have disj : (↑I : Set Block).PairwiseDisjoint slice := by
    intro S hS T hT ne
    obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hS
    obtain ⟨C', u', hC', rfl⟩ := (memI T).1 hT
    apply Finset.disjoint_left.2
    intro s hs ht
    exact ne (unique C C' u u' s hC hC' (P1FCP.mem_filter_any.1 hs).1 (P1FCP.mem_filter_any.1 ht).1).2
  have covered : Δ.filter (fun T => faceSpan T = Y) = I.biUnion slice := by
    ext T
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hT, ht⟩
      obtain ⟨C, u, hC, hmem⟩ := cover T hT
      exact ⟨_, (memI _).2 ⟨C, u, hC, rfl⟩, P1FCP.mem_filter_any.2 ⟨hmem, ht⟩⟩
    · rintro ⟨S, hS, hT⟩
      obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hS
      exact ⟨included C u hC (P1FCP.mem_filter_any.1 hT).1, (P1FCP.mem_filter_any.1 hT).2⟩
  let J := I.filter (fun S => key S ≤ Y)
  have each (S : Block) (hS : S ∈ I) : (slice S).card = if key S ≤ Y then P1FLM.rXY cs (key S) Y else 0 := by
    obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hS
    rw [hkey C u hC]
    split_ifs with hy
    · exact regions C u hC Y hy hY
    · apply Finset.card_eq_zero.2
      apply Finset.eq_empty_iff_forall_notMem.2
      intro T ht
      obtain ⟨ht, he⟩ := P1FCP.mem_filter_any.1 ht
      exact hy (he ▸ faceSpan_mono ((least C u hC).2 T ht))
  have maps (S : Block) (hS : S ∈ J) : key S ∈ flatsBelow cs Y := by
    obtain ⟨hI, hle⟩ := Finset.mem_filter.1 hS
    obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hI
    exact (memFlatsBelow cs _ _).2 ⟨(hkey C u hC).symm ▸ flat C u hC, hle⟩
  have fiber (X : Space) (hX : X ∈ flatsBelow cs Y) : (↑(J.filter (fun S => key S = X)) : Set Block) =
      {S | ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u ∧ faceSpan (pf χ (D C) u) = X} := by
    ext S
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, memI, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨C, u, hC, rfl⟩, _⟩, hx⟩
      exact ⟨C, u, hC, rfl, (hkey C u hC).symm.trans hx⟩
    · rintro ⟨C, u, hC, rfl, hx⟩
      have h := (hkey C u hC).trans hx
      exact ⟨⟨⟨C, u, hC, rfl⟩, h.symm ▸ ((memFlatsBelow cs _ _).1 hX).2⟩, h⟩
  rw [facesBySpan, covered, Finset.card_biUnion disj]
  have hsum : (∑ S ∈ I, (slice S).card) = ∑ S ∈ J, P1FLM.rXY cs (key S) Y := by
    change _ = ∑ S ∈ I.filter (fun S => key S ≤ Y), P1FLM.rXY cs (key S) Y
    conv_rhs => rw [Finset.sum_filter]
    exact Finset.sum_congr rfl each
  rw [hsum, Nat.cast_sum, finsum_cond_eq_sum_of_cond_iff _ (fun {X} _ => (memFlatsBelow cs X Y).symm),
    ← Finset.sum_fiberwise_of_maps_to maps (fun S => (P1FLM.rXY cs (key S) Y : ℤ))]
  apply Finset.sum_congr rfl
  intro X hX
  dsimp only
  rw [← fiber X hX, Set.ncard_coe_finset]
  calc
    _ = ∑ _ ∈ J.filter (fun S => key S = X), (P1FLM.rXY cs X Y : ℤ) := by
      exact Finset.sum_congr rfl fun S hs => by rw [(Finset.mem_filter.1 hs).2]
    _ = _ := by simp [nsmul_eq_mul]

open Classical in
/-- The chambers of the arrangement of roots perpendicular to the base of a block
are indexed by the sheets that fix its descent labels. -/
private theorem top_regions (hir : IsIrreducible M) (D : Finset Λ) (u : W) :
    P1FLM.rXY cs (faceSpan (pf χ D u)) ⊤ = (P1C53B.WF cs χ D).card := by
  let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hir⟩
  let q : V := HXFUSS.v0 Q
  let b := F16.CoxeterMatrix.geometricForm M
  let G := P1C53B.WF cs χ D
  let X := faceSpan (pf χ D u)
  let cut := P1FLM.CutsXY cs X ⊤
  let pt (v : W) := σ (u * v) q
  let code (v : W) (a : V) : SignType := if cut a then SignType.sign (b a (pt v)) else 0
  have mem (v : W) : v ∈ G ↔ ∀ a ∈ D, σ v (lamL χ a) = lamL χ a := by
    simp only [G, P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]
  have seed (a : V) (ha : a ∈ positiveRoots cs) : 0 < b a q := HXFUSS.v0_pos Q ha
  have pos_iff (a : V) (ha : a ∈ roots cs) : 0 < b a q ↔ a ∈ positiveRoots cs := by
    refine ⟨fun h => ?_, seed a⟩
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs ha with hp | hn
    · exact hp
    · have hneg := seed (-a) hn
      simp only [map_neg, LinearMap.neg_apply] at hneg
      linarith
  have nonzero (a : V) (ha : a ∈ roots cs) : b a q ≠ 0 := by
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs ha with hp | hn
    · exact (seed a hp).ne'
    · have h := seed (-a) hn
      simp only [map_neg, LinearMap.neg_apply] at h
      linarith
  have pull (w : W) (a x : V) : b a (σ w x) = b (σ w⁻¹ a) x := by
    have h := geometricForm_geometricRepresentation cs w (σ w⁻¹ a) x
    rwa [geometricRepresentation_apply_inv_apply] at h
  have orth (v : W) (hv : v ∈ G) (r : V) :
      (∀ x ∈ X, b (σ (u * v) r) x = 0) ↔ ∀ a ∈ D, b r (lamL χ a) = 0 := by
    have ep (a : D) : b (σ (u * v) r) (σ u (lamL χ a.1)) = b r (lamL χ a.1) := by
      have fix : σ (u * v) (lamL χ a.1) = σ u (lamL χ a.1) := by
        rw [geometricRepresentation_mul_apply, (mem v).1 hv a a.property]
      rw [← fix]
      exact geometricForm_geometricRepresentation cs _ _ _
    change (∀ x ∈ faceSpan (pf χ D u), _) ↔ _
    rw [spanPF]
    constructor
    · intro h a ha
      exact (ep ⟨a,ha⟩).symm.trans (h _ (Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩))
    · intro h x hx
      have le : Submodule.span ℝ (Set.range fun a : D => σ u (lamL χ a.1)) ≤
          LinearMap.ker (b (σ (u * v) r)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a, rfl⟩
        exact (ep a).trans (h a a.property)
      exact le hx
  have iscut (v : W) (hv : v ∈ G) (r : V) (hr : r ∈ PhiP cs χ D) : cut (σ (u * v) r) := by
    have root := geometricRepresentation_mem_roots cs (u*v) hr.1.1
    refine ⟨root, (orth v hv r).2 hr.2, fun h => ?_⟩
    exact nonzero _ root (h q Submodule.mem_top)
  have regular (v : W) (a : V) (ha : cut a) : b a (pt v) ≠ 0 := by
    change b a (σ (u*v) q) ≠ 0
    rw [pull]
    exact nonzero _ (geometricRepresentation_mem_roots cs _ ha.1)
  have inregion (v : W) : code v ∈ P1FLM.regionSignsXY cs X ⊤ :=
    ⟨pt v, Submodule.mem_top, regular v, fun _ => rfl⟩
  have positive_side (v : W) (hv : v ∈ G) (r : V) (hr : r ∈ PhiP cs χ D) :
      code v (σ (u*v) r) = 1 := by
    rw [show code v (σ (u*v) r) = _ from ite_eq_left (iscut v hv r hr)]
    apply sign_eq_one_iff.mpr
    change 0 < b (σ (u*v) r) (σ (u*v) q)
    simpa only [b, geometricForm_geometricRepresentation] using seed r hr.1
  have inj : Set.InjOn code (↑G : Set W) := by
    intro v hv w hw he
    let g := w⁻¹ * v
    have gfix : g ∈ G := by
      apply (mem _).2
      intro a ha
      change σ (w⁻¹ * v) _ = _
      rw [geometricRepresentation_mul_apply, (mem v).1 hv a ha]
      conv_lhs => arg 2; rw [← (mem w).1 hw a ha]
      exact geometricRepresentation_inv_apply_apply cs w _
    have gp (r : V) (hr : r ∈ PhiP cs χ D) : σ g r ∈ positiveRoots cs := by
      have h := positive_side v hv r hr
      rw [he] at h
      change (if cut (σ (u*v) r) then SignType.sign (b (σ (u*v) r) (σ (u*w) q)) else 0) = 1 at h
      rw [ite_eq_left (iscut v hv r hr), sign_eq_one_iff, pull] at h
      have e : (u*w)⁻¹ * (u*v) = g := by dsimp [g]; group
      rw [← geometricRepresentation_mul_apply, e] at h
      exact (pos_iff _ (geometricRepresentation_mem_roots cs _ hr.1.1)).1 h
    have hmin := HXFUSS.coset_min Q (lamL χ '' (D : Set Λ)) g
      (fun r hr hp => gp r ⟨hp, fun a ha => hr.2 _ ⟨a,ha,rfl⟩⟩) 1
      (by
        rintro _ ⟨a,ha,rfl⟩
        change σ (1 : W) _ = σ g _
        rw [geometricRepresentation_one_apply, (mem g).1 gfix a ha])
    have eg : g = 1 := by
      rcases hmin with h | h
      · exact h.symm
      · simpa using h
    exact (inv_mul_eq_one.mp eg).symm
  have onto (s : V → SignType) (hs : s ∈ P1FLM.regionSignsXY cs X ⊤) : ∃ v ∈ G, code v = s := by
    obtain ⟨y, _, hy, hs⟩ := hs
    have gy (a : V) (ha : cut a) : b y a ≠ 0 := by
      rw [show b y a = b a y from geometricForm_comm _ _]
      exact hy a ha
    obtain ⟨v, hv, best⟩ := Finset.exists_max_image G (fun v => b y (pt v))
      ⟨1, (mem 1).2 (fun a _ => geometricRepresentation_one_apply cs _)⟩
    have pos (r : V) (hr : r ∈ PhiP cs χ D) : 0 < b y (σ (u*v) r) := by
      let t := rootRefl cs r
      have ht : v*t ∈ G := by
        apply (mem _).2
        intro a ha
        rw [geometricRepresentation_mul_apply]
        have hh := (F73.RootApi.rootRefl_fix_iff cs hr.1.1 (lamL χ a)).2 (hr.2 a ha)
        rw [show σ t (lamL χ a) = _ from hh, (mem v).1 hv a ha]
      have h := best (v*t) ht
      change b y (σ (u*(v*t)) q) ≤ b y (σ (u*v) q) at h
      rw [← mul_assoc, geometricRepresentation_mul_apply, F48.RootApi.rootRefl_apply cs hr.1.1,
        map_sub, map_smul, map_sub, map_smul, smul_eq_mul] at h
      have hcoeff := seed r hr.1
      have hne := gy _ (iscut v hv r hr)
      change 0 < F16.CoxeterMatrix.geometricForm M r q at hcoeff
      have hprod : 0 ≤ (2 * F16.CoxeterMatrix.geometricForm M r q) * b y (σ (u*v) r) :=
        by linarith only [h]
      by_contra! hnonpos
      exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hcoeff)
        (lt_of_le_of_ne hnonpos hne))
    refine ⟨v, hv, funext fun a => ?_⟩
    rw [hs a]
    change (if cut a then SignType.sign (b a (pt v)) else 0) =
      (if cut a then SignType.sign (b a y) else 0)
    by_cases ha : cut a
    · rw [ite_eq_left ha, ite_eq_left ha]
      let r := σ (u*v)⁻¹ a
      have er : σ (u*v) r = a := geometricRepresentation_apply_inv_apply cs _ _
      have hr : r ∈ roots cs := geometricRepresentation_mem_roots cs _ ha.1
      have ho : ∀ a ∈ D, b r (lamL χ a) = 0 := (orth v hv r).1 (er.symm ▸ ha.2.1)
      have val : b a (pt v) = b r q := pull _ _ _
      rw [val]
      rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hr with rp | rn
      · have h := pos r ⟨rp, ho⟩
        rw [er, show b y a = b a y from geometricForm_comm _ _] at h
        rw [sign_eq_one_iff.mpr (seed r rp), sign_eq_one_iff.mpr h]
      · have pp := pos (-r) ⟨rn, fun d hd => by simp [b, ho d hd]⟩
        have qq := seed (-r) rn
        rw [map_neg, er, map_neg, show b y a = b a y from geometricForm_comm _ _] at pp
        simp only [map_neg, LinearMap.neg_apply] at qq
        rw [sign_eq_neg_one_iff.mpr (by linarith : b r q < 0),
          sign_eq_neg_one_iff.mpr (by linarith : b a y < 0)]
    · rw [ite_eq_right ha, ite_eq_right ha]
  change (P1FLM.regionSignsXY cs X ⊤).ncard = G.card
  rw [← Set.ncard_coe_finset G]
  exact (Set.ncard_congr (fun x _ => code x) (fun x _ => inregion x)
    (fun x y hx hy h => inj hx hy h) (fun s hs => by
      obtain ⟨v, hv, he⟩ := onto s hs
      exact ⟨v, hv, he⟩)).symm

open Classical in
private theorem regionAtTop (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ) {C : Finset Λ} (hC : IsCl χ m C) (u : W) :
    ((parkBlock cs χ (Dset χ m ρ C) C u).filter fun S => faceSpan S = ⊤).card =
      P1FLM.rXY cs (faceSpan (pf χ (Dset χ m ρ C) u)) ⊤ := by
  let D := Dset χ m ρ C
  let G := P1C53B.WF cs χ D
  let lift (v : W) := pf χ C (u * v)
  have hD : D ⊆ C := P1F3R.Dset_sub' χ m ρ C
  have he : ((parkBlock cs χ D C u).filter fun S => faceSpan S = ⊤) = G.image lift := by
    ext S
    constructor
    · intro h
      obtain ⟨hS, hs⟩ := P1FCP.mem_filter_any.1 h
      obtain ⟨⟨f,v⟩, hv, rfl⟩ := P1FCP.mem_image_any.1 hS
      obtain ⟨hf, hG⟩ := Finset.mem_product.1 hv
      have sub := Finset.mem_powerset.1 (P1FCP.mem_filter_any.1 hf).1
      have eq : f = C := by
        apply Finset.eq_of_subset_of_card_le sub
        have dim := finrankPF cs χ hir hm (P1FCP.gammaP_sub χ m hC.1 sub) (u*v)
        rw [hs, finrank_top, Module.finrank_finsupp_self] at dim
        rw [hC.2, dim]
      subst f
      exact P1FCP.mem_image_any.2 ⟨v, hG, rfl⟩
    · intro h
      obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.1 h
      apply P1FCP.mem_filter_any.2
      refine ⟨P1FCP.mem_image_any.2 ⟨(C,v), Finset.mem_product.2
        ⟨P1FCP.mem_filter_any.2 ⟨Finset.mem_powerset.2 le_rfl, hD⟩, hv⟩, rfl⟩, ?_⟩
      apply Submodule.eq_of_le_of_finrank_le le_top
      rw [finrank_top, Module.finrank_finsupp_self, finrankPF cs χ hir hm hC.1, hC.2]
  obtain ⟨_, _, _, _, _, _, _, _, _, disjoint⟩ := P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ
  have hinj : Set.InjOn lift (↑G : Set W) := by
    intro v hv w hw e
    exact disjoint C u v w C C hC hv hw (P1FCP.Tset_sub cs χ m ρ C _) le_rfl
      (P1FCP.Tset_sub cs χ m ρ C _) le_rfl e
  change ((parkBlock cs χ D C u).filter fun S => faceSpan S = ⊤).card = _
  rw [he, Finset.card_image_of_injOn hinj, top_regions cs χ hir]

private theorem matching_count {A E : Type} (I : Set A) (J : Set E) (R : A → E → Prop)
    (left : ∀ a ∈ I, ∃ b ∈ J, R a b)
    (right : ∀ b ∈ J, ∃ a ∈ I, R a b)
    (lu : ∀ a ∈ I, ∀ b ∈ J, ∀ d ∈ J, R a b → R a d → b = d)
    (ru : ∀ b ∈ J, ∀ a ∈ I, ∀ c ∈ I, R a b → R c b → a = c) :
    I.ncard = J.ncard := by
  choose e he hr using left
  refine Set.ncard_congr e he ?_ ?_
  · intro a c ha hc h
    exact ru _ (he a ha) _ ha _ hc (hr a ha) (h.symm ▸ hr c hc)
  · intro b hb
    obtain ⟨a, ha, h⟩ := right b hb
    exact ⟨a, ha, lu a ha _ (he a ha) _ hb (hr a ha) h⟩

private theorem sheet_mem (D : Finset Λ) (w : W) :
    w ∈ P1C53B.WF cs χ D ↔ ∀ a ∈ D, σ w (lamL χ a) = lamL χ a := by
  simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]

open Classical in
private def chamberAt (D : Finset Λ) (w : W) (y : V) : Prop :=
  ∀ r ∈ PhiP cs χ D, 0 ≤ F16.CoxeterMatrix.geometricForm M (σ w r) y ∧
    (F16.CoxeterMatrix.geometricForm M (σ w r) y = 0 → σ w r ∈ positiveRoots cs)

private theorem choose_chamber (hir : IsIrreducible M) (D : Finset Λ) (u : W) (y : V) :
    ∃ v ∈ P1C53B.WF cs χ D, chamberAt cs χ D (u*v) y := by
  classical
  let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hir⟩
  let q := HXFUSS.v0 Q
  let b := F16.CoxeterMatrix.geometricForm M
  let G := P1C53B.WF cs χ D
  let value (v : W) := b y (σ (u*v) q)
  obtain ⟨v₀, hv₀, best⟩ := Finset.exists_max_image G value
    ⟨1, (sheet_mem cs χ D 1).2 (fun a _ => geometricRepresentation_one_apply cs _)⟩
  let J := G.filter (fun v => value v = value v₀)
  obtain ⟨v, hv, shortest⟩ := Finset.exists_min_image J (fun v => cs.length (u*v))
    ⟨v₀, Finset.mem_filter.mpr ⟨hv₀,rfl⟩⟩
  obtain ⟨hv, ev⟩ := Finset.mem_filter.mp hv
  refine ⟨v, hv, fun r hr => ?_⟩
  let t := rootRefl cs r
  have hm : v*t ∈ G := by
    apply (sheet_mem cs χ D _).2
    intro a ha
    rw [geometricRepresentation_mul_apply, show σ t (lamL χ a) = lamL χ a from
      (F73.RootApi.rootRefl_fix_iff cs hr.1.1 _).2 (hr.2 a ha), (sheet_mem cs χ D v).1 hv a ha]
  have move : value (v*t) = value v - (2 * b r q) * b (σ (u*v) r) y := by
    dsimp only [value]
    rw [← mul_assoc, geometricRepresentation_mul_apply, F48.RootApi.rootRefl_apply cs hr.1.1,
      map_sub, map_smul, map_sub, map_smul, smul_eq_mul, show b y (σ (u*v) r) = _ from geometricForm_comm _ _]
  have hb := best _ hm
  rw [← ev, move] at hb
  have coeff : 0 < b r q := HXFUSS.v0_pos Q hr.1
  have prod : 0 ≤ (2*b r q)* b (σ (u*v) r) y := by linarith only [hb]
  refine ⟨?_, ?_⟩
  · by_contra! hn
    exact (not_lt_of_ge prod) (mul_neg_of_pos_of_neg (mul_pos (by norm_num) coeff) hn)
  · intro hz
    by_contra hn
    have hj : v*t ∈ J := Finset.mem_filter.mpr ⟨hm, by rw [move, hz, mul_zero, sub_zero, ev]⟩
    have lt := HXFUSS.shorter Q (u*v) hr.1 hn
    exact (not_lt_of_ge (shortest _ hj)) (by simpa only [mul_assoc, t] using lt)

private theorem orthogonal_transport (D : Finset Λ) (u v : W) (hv : v ∈ P1C53B.WF cs χ D) (r : V) :
    (∀ x ∈ faceSpan (pf χ D u), F16.CoxeterMatrix.geometricForm M (σ (u*v) r) x = 0) ↔
      ∀ a ∈ D, F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 := by
  let b := F16.CoxeterMatrix.geometricForm M
  have ep (a : D) : b (σ (u*v) r) (σ u (lamL χ a.1)) = b r (lamL χ a.1) := by
    have eq : σ (u*v) (lamL χ a.1) = σ u (lamL χ a.1) := by
      rw [geometricRepresentation_mul_apply, (sheet_mem cs χ D _).1 hv a a.property]
    rw [← eq]
    exact geometricForm_geometricRepresentation cs _ _ _
  rw [spanPF]
  constructor
  · intro h a ha
    exact (ep ⟨a,ha⟩).symm.trans (h _ (Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩))
  · intro h x hx
    have le : Submodule.span ℝ (Set.range fun a : D => σ u (lamL χ a.1)) ≤ LinearMap.ker (b (σ (u*v) r)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact (ep a).trans (h a a.property)
    exact le hx

open Classical in
private def regionPoint (X Y : Space) (s : V → SignType) (y : V) : Prop :=
  y ∈ Y ∧ (∀ a, P1FLM.CutsXY cs X Y a → F16.CoxeterMatrix.geometricForm M a y ≠ 0) ∧
    ∀ a, s a = if P1FLM.CutsXY cs X Y a then SignType.sign (F16.CoxeterMatrix.geometricForm M a y) else 0

open Classical in
private theorem region_sheets (hir : IsIrreducible M) (D : Finset Λ) (u : W) (Y : Space) :
    P1FLM.rXY cs (faceSpan (pf χ D u)) Y =
      ({v : W | v ∈ P1C53B.WF cs χ D ∧ ∃ s y, regionPoint cs (faceSpan (pf χ D u)) Y s y ∧
          chamberAt cs χ D (u*v) y}).ncard := by
  let b := F16.CoxeterMatrix.geometricForm M
  let G := P1C53B.WF cs χ D
  let X := faceSpan (pf χ D u)
  let R (s : V → SignType) (v : W) := ∃ y, regionPoint cs X Y s y ∧ chamberAt cs χ D (u*v) y
  apply matching_count _ _ R
  · intro s hs
    obtain ⟨y,hy⟩ := hs
    obtain ⟨v,hv,hd⟩ := choose_chamber cs χ hir D u y
    exact ⟨v, ⟨hv, s, y, hy, hd⟩, y, hy, hd⟩
  · rintro v ⟨_,s,y,hy,hd⟩
    exact ⟨s, ⟨y, hy⟩, y, hy, hd⟩
  · rintro s _ v ⟨hv,_⟩ w ⟨hw,_⟩ ⟨p,hp,dp⟩ ⟨q,hq,dq⟩
    let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hir⟩
    let g := w⁻¹*v
    have gfix : g ∈ G := by
      apply (sheet_mem cs χ D _).2
      intro a ha
      change σ (w⁻¹*v) _ = _
      rw [geometricRepresentation_mul_apply, (sheet_mem cs χ D _).1 hv a ha]
      conv_lhs => arg 2; rw [← (sheet_mem cs χ D _).1 hw a ha]
      exact geometricRepresentation_inv_apply_apply cs w _
    have gp (r) (hr : r ∈ PhiP cs χ D) : σ g r ∈ positiveRoots cs := by
      rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs (geometricRepresentation_mem_roots cs g hr.1.1) with h | h
      · exact h
      exfalso
      have ortho : ∀ a ∈ D, b (-(σ g r)) (lamL χ a) = 0 := by
        intro a ha
        rw [map_neg, LinearMap.neg_apply, ← (sheet_mem cs χ D _).1 gfix a ha]
        change -(F16.CoxeterMatrix.geometricForm M (σ g r) (σ g (lamL χ a))) = 0
        rw [geometricForm_geometricRepresentation, hr.2 a ha, neg_zero]
      have neg := dq _ ⟨h,ortho⟩
      have pos := dp r hr
      have eg : (u*w)*g = u*v := by dsimp [g]; group
      rw [map_neg, ← geometricRepresentation_mul_apply, eg, map_neg, LinearMap.neg_apply] at neg
      let a := σ (u*v) r
      have same : SignType.sign (b a p) = SignType.sign (b a q) := by
        by_cases cut : P1FLM.CutsXY cs X Y a
        · exact ((ite_eq_left cut).symm.trans ((hp.2.2 a).symm.trans (hq.2.2 a))).trans (ite_eq_left cut)
        · have no := (orthogonal_transport cs χ D u v hv r).2 hr.2
          have allzero : ∀ y ∈ Y, b a y = 0 := by
            by_contra nh
            exact cut ⟨geometricRepresentation_mem_roots cs _ hr.1.1, no, nh⟩
          rw [allzero p hp.1, allzero q hq.1]
      have zp : b a p = 0 := by
        by_contra ne
        have hpos : 0 < b a p := lt_of_le_of_ne pos.1 (fun e => ne e.symm)
        have h1 : SignType.sign (b a q) = 1 := same.symm.trans (sign_eq_one_iff.mpr hpos)
        exact (not_lt_of_ge (neg_nonneg.mp neg.1)) (sign_eq_one_iff.mp h1)
      have zq : b a q = 0 := by simpa [zp] using same.symm
      exact HXFUSS.not_both Q (pos.2 zp) (neg.2 (by rw [show F16.CoxeterMatrix.geometricForm M (σ (u*v) r) q = _ from zq, neg_zero]))
    have hmin := HXFUSS.coset_min Q (lamL χ '' (D : Set Λ)) g
      (fun r hr hp => gp r ⟨hp, fun a ha => hr.2 _ ⟨a,ha,rfl⟩⟩) 1 (by
        rintro _ ⟨a,ha,rfl⟩
        change σ (1 : W) _ = σ g _
        rw [geometricRepresentation_one_apply, (sheet_mem cs χ D _).1 gfix a ha])
    have eg : g = 1 := hmin.elim Eq.symm (by simp)
    exact (inv_mul_eq_one.mp eg).symm
  · rintro v ⟨hv,_⟩ s _ t _ ⟨p,hp,dp⟩ ⟨q,hq,dq⟩
    funext a
    rw [hp.2.2, hq.2.2]
    by_cases ha : P1FLM.CutsXY cs X Y a
    · rw [ite_eq_left ha, ite_eq_left ha]
      let r := σ (u*v)⁻¹ a
      have er : σ (u*v) r = a := geometricRepresentation_apply_inv_apply cs _ _
      have ortho := (orthogonal_transport cs χ D u v hv r).1 (er.symm ▸ ha.2.1)
      have hr : r ∈ roots cs := geometricRepresentation_mem_roots cs _ ha.1
      rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hr with pos | neg
      · have hp' := (dp _ ⟨pos,ortho⟩).1
        have hq' := (dq _ ⟨pos,ortho⟩).1
        rw [er] at hp' hq'
        rw [sign_eq_one_iff.mpr (lt_of_le_of_ne hp' (hp.2.1 a ha).symm),
          sign_eq_one_iff.mpr (lt_of_le_of_ne hq' (hq.2.1 a ha).symm)]
      · have hn : -r ∈ PhiP cs χ D := ⟨neg, fun k hk => by simp [ortho k hk]⟩
        have hp' := (dp _ hn).1
        have hq' := (dq _ hn).1
        rw [map_neg, er, map_neg, LinearMap.neg_apply] at hp' hq'
        rw [sign_eq_neg_one_iff.mpr (lt_of_le_of_ne (neg_nonneg.mp hp') (hp.2.1 a ha)),
          sign_eq_neg_one_iff.mpr (lt_of_le_of_ne (neg_nonneg.mp hq') (hq.2.1 a ha))]
    · rw [ite_eq_right ha, ite_eq_right ha]

open Classical in
private def carries (D C : Finset Λ) (Y : Space) (w : W) : Prop :=
  ∃ f : Finset Λ, D ⊆ f ∧ f ⊆ C ∧ faceSpan (pf χ f w) = Y ∧
    ∀ r ∈ PhiP cs χ f, σ w r ∈ positiveRoots cs

private theorem span_orth (f : Finset Λ) (w : W) (r : V) :
    (∀ x ∈ faceSpan (pf χ f w), F16.CoxeterMatrix.geometricForm M (σ w r) x = 0) ↔
      ∀ a ∈ f, F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 := by
  have h := orthogonal_transport cs χ f w 1
    ((sheet_mem cs χ f 1).2 (fun a _ => geometricRepresentation_one_apply cs _)) r
  simpa using h

open Classical in
private theorem block_sheets (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {C : Finset Λ} (hC : IsCl χ m C) (D : Finset Λ) (u : W) (Y : Space) :
    ((parkBlock cs χ D C u).filter fun S => faceSpan S = Y).card =
      {v : W | v ∈ P1C53B.WF cs χ D ∧ carries cs χ D C Y (u*v)}.ncard := by
  let Q : F18.CoxFactor := ⟨B,M,W,cs,χ,hir⟩
  let I := (parkBlock cs χ D C u).filter fun S => faceSpan S = Y
  let J : Set W := {v | v ∈ P1C53B.WF cs χ D ∧ carries cs χ D C Y (u*v)}
  let R (S : Face) (v : W) := ∃ f : Finset Λ, D ⊆ f ∧ f ⊆ C ∧ S = pf χ f (u*v) ∧
    ∀ r ∈ PhiP cs χ f, σ (u*v) r ∈ positiveRoots cs
  change I.card = J.ncard
  rw [← Set.ncard_coe_finset I]
  apply matching_count _ _ R
  · intro S hS
    obtain ⟨hblock, hs⟩ := P1FCP.mem_filter_any.1 hS
    obtain ⟨⟨f,v⟩, h, rfl⟩ := P1FCP.mem_image_any.1 hblock
    obtain ⟨hf,hv⟩ := Finset.mem_product.1 h
    obtain ⟨hf,hD⟩ := P1FCP.mem_filter_any.1 hf
    have hfC := Finset.mem_powerset.1 hf
    obtain ⟨t,ht,shortest⟩ := Finset.exists_min_image (P1C53B.WF cs χ f) (fun t => cs.length ((u*v)*t))
      ⟨1, (sheet_mem cs χ f _).2 (fun a _ => geometricRepresentation_one_apply cs _)⟩
    have transfer (a : Λ) (ha : a ∈ f) : σ (u*(v*t)) (lamL χ a) = σ (u*v) (lamL χ a) := by
      rw [← mul_assoc, geometricRepresentation_mul_apply, (sheet_mem cs χ f _).1 ht a ha]
    have e : pf χ f (u*v) = pf χ f (u*(v*t)) := by
      apply Finset.Subset.antisymm
      · exact (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f _ _).2 ⟨le_rfl,transfer⟩
      · exact (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f _ _).2 ⟨le_rfl,fun a ha => (transfer a ha).symm⟩
    have gt : v*t ∈ P1C53B.WF cs χ D := by
      apply (sheet_mem cs χ D _).2
      intro a ha
      rw [geometricRepresentation_mul_apply, (sheet_mem cs χ f _).1 ht a (hD ha), (sheet_mem cs χ D _).1 hv a ha]
    have pos (r) (hr : r ∈ PhiP cs χ f) : σ (u*(v*t)) r ∈ positiveRoots cs := by
      by_contra hn
      have hfix : t * rootRefl cs r ∈ P1C53B.WF cs χ f := by
        apply (sheet_mem cs χ f _).2
        intro a ha
        rw [geometricRepresentation_mul_apply, (F73.RootApi.rootRefl_fix_iff cs hr.1.1 _).2 (hr.2 a ha),
          (sheet_mem cs χ f _).1 ht a ha]
      exact (not_lt_of_ge (shortest _ hfix)) (by simpa only [mul_assoc] using HXFUSS.shorter Q _ hr.1 hn)
    exact ⟨v*t, ⟨gt, f,hD,hfC,e ▸ hs,pos⟩, f,hD,hfC,e,pos⟩
  · rintro v ⟨hv,f,hD,hf,ey,hpos⟩
    refine ⟨pf χ f (u*v), P1FCP.mem_filter_any.2 ⟨?_,ey⟩, f,hD,hf,rfl,hpos⟩
    exact P1FCP.mem_image_any.2 ⟨(f,v),Finset.mem_product.2
      ⟨P1FCP.mem_filter_any.2 ⟨Finset.mem_powerset.2 hf,hD⟩,hv⟩,rfl⟩
  · rintro S _ v _ w _ ⟨f,_,_,ef,pv⟩ ⟨g,_,_,eg,pw⟩
    have e := ef.symm.trans eg
    have h := (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f g _ _).1 e.le
    have h' := (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ g f _ _).1 e.ge
    have eq := Finset.Subset.antisymm h.1 h'.1
    subst g
    have minimal (x z : W) (pos : ∀ r ∈ PhiP cs χ f, σ x r ∈ positiveRoots cs)
        (same : ∀ a ∈ f, σ z (lamL χ a) = σ x (lamL χ a)) :
        z = x ∨ cs.length x < cs.length z :=
      HXFUSS.coset_min Q (lamL χ '' (f : Set Λ)) x
        (fun r hr hp => pos r ⟨hp,fun a ha => hr.2 _ ⟨a,ha,rfl⟩⟩) z
        (by rintro _ ⟨a,ha,rfl⟩; exact same a ha)
    rcases minimal _ _ pv h.2 with eq | lt
    · exact mul_left_cancel eq.symm
    rcases minimal _ _ pw h'.2 with eq | lt'
    · exact mul_left_cancel eq
    · exact (lt_asymm lt lt').elim
  · rintro v _ S hS T hT ⟨f,_,hf,rfl,_⟩ ⟨g,_,hg,rfl,_⟩
    have e := (P1FCP.mem_filter_any.1 hS).2.trans (P1FCP.mem_filter_any.1 hT).2.symm
    have sub {a₁ a₂ : Finset Λ} (h₁ : a₁ ⊆ C) (h₂ : a₂ ⊆ C)
        (eq : faceSpan (pf χ a₁ (u*v)) = faceSpan (pf χ a₂ (u*v))) : a₁ ⊆ a₂ := by
      intro a ha
      by_contra hn
      let r := wallR cs (lamL χ) C a
      have wall := P1MIN2.l44_proved B W M cs hir χ m hm C hC a (h₁ ha)
      have ortho := (span_orth cs χ a₂ (u*v) r).2
        (fun d hd => wall.2.1 d (h₂ hd) (fun ed => hn (ed ▸ hd)))
      rw [← eq] at ortho
      exact wall.2.2 ((span_orth cs χ a₁ (u*v) r).1 ortho a ha)
    exact congrArg (fun h => pf χ h (u*v)) (Finset.Subset.antisymm (sub hf hg e) (sub hg hf e.symm))

private theorem flat_from_roots {U Y : Space} (hY : P2T1.IsFlat cs Y)
    (h : ∀ r ∈ roots cs, (∀ y ∈ Y, F16.CoxeterMatrix.geometricForm M r y = 0) →
      ∀ x ∈ U, F16.CoxeterMatrix.geometricForm M r x = 0) : U ≤ Y := by
  obtain ⟨A,hA,rfl⟩ := hY
  intro x hx
  simp only [Submodule.mem_iInf]
  intro t ht
  obtain ⟨r,hr,er⟩ := F48.RootApi.exists_root_of_isReflection cs (hA t ht)
  have fixed (z : V) : z ∈ PRINTBR.fixSp cs t ↔ F16.CoxeterMatrix.geometricForm M r z = 0 := by
    rw [memFix, ← er]
    exact F73.RootApi.rootRefl_fix_iff cs hr z
  exact (fixed x).2 (h r hr (fun z hz => (fixed z).1 ((by simpa only [Submodule.mem_iInf] using hz :
    ∀ t ∈ A, z ∈ PRINTBR.fixSp cs t) t ht)) x hx)

open Classical in
private theorem carrier_criterion (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ) {C : Finset Λ} (hC : IsCl χ m C) (u v : W)
    (hv : v ∈ P1C53B.WF cs χ (Dset χ m ρ C)) (Y : Space) (hY : P2T1.IsFlat cs Y)
    (hXY : faceSpan (pf χ (Dset χ m ρ C) u) ≤ Y) :
    carries cs χ (Dset χ m ρ C) C Y (u*v) ↔ ∃ s y,
      regionPoint cs (faceSpan (pf χ (Dset χ m ρ C) u)) Y s y ∧ chamberAt cs χ (Dset χ m ρ C) (u*v) y := by
  let D := Dset χ m ρ C
  let X := faceSpan (pf χ D u)
  let w := u*v
  let b := F16.CoxeterMatrix.geometricForm M
  let L := lamL χ
  let g := wallR cs L C
  have hd : D ⊆ C := P1F3R.Dset_sub' χ m ρ C
  have walls (a) (ha : a ∈ C) := P1MIN2.l44_proved B W M cs hir χ m hm C hC a ha
  have data := HXP1T51BAux.P1MIN5.minimal_cluster_data hir χ hm hρ hC hd
    (P1F3R.minimal_of_D χ m ρ hρ C D hC le_rfl)
  let orth (r : V) (S : Space) := ∀ z ∈ S, b r z = 0
  have root_cases (a : V) (ha : a ∈ roots cs) (ho : orth a X) :
      ∃ r ∈ PhiP cs χ D, a = σ w r ∨ a = -(σ w r) := by
    let r := σ w⁻¹ a
    have er : σ w r = a := geometricRepresentation_apply_inv_apply cs _ _
    have horth := (orthogonal_transport cs χ D u v hv r).1 (er.symm ▸ ho)
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs (geometricRepresentation_mem_roots cs w⁻¹ ha) with hr | hr
    · exact ⟨r, ⟨hr,horth⟩, Or.inl er.symm⟩
    · exact ⟨-r, ⟨hr,fun d h => by simp [horth d h]⟩, Or.inr (by rw [map_neg,neg_neg,er])⟩
  -- In the basis dual to the cluster walls, a positive subsystem root has
  -- nonnegative coefficients. Its value vanishes exactly on the indicated subface.
  have cone (f : Finset Λ) (hfD : D ⊆ f) (hfC : f ⊆ C) (y : V)
      (nonneg : ∀ k ∈ C \ D, 0 ≤ b (σ w (g k)) y)
      (active : ∀ k ∈ C \ D, b (σ w (g k)) y ≠ 0 ↔ k ∈ f)
      (r : V) (hr : r ∈ PhiP cs χ D) :
      0 ≤ b (σ w r) y ∧ (b (σ w r) y = 0 ↔ orth (σ w r) (faceSpan (pf χ f w))) := by
    obtain ⟨c,hc,repr⟩ := data.2.2.2 r hr
    let A := C \ D
    have ev (x : V) : b r x = ∑ k ∈ A, c k * b (g k) x := by
      rw [repr]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rfl
    have evy : b (σ w r) y = ∑ k ∈ A, c k * b (σ w (g k)) y := by
      rw [repr]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rfl
    have single (a : Λ) (ha : a ∈ A) : b r (L a) = c a * b (g a) (L a) := by
      rw [ev, Finset.sum_eq_single a]
      · intro k hk ne
        rw [(walls k (Finset.mem_sdiff.mp hk).1).2.1 a (Finset.mem_sdiff.mp ha).1 ne.symm, mul_zero]
      · exact fun hn => (hn ha).elim
    have hn (k) (hk : k ∈ A) : 0 ≤ c k * b (σ w (g k)) y := mul_nonneg (hc k hk) (nonneg k hk)
    refine ⟨evy.symm ▸ Finset.sum_nonneg hn, ?_⟩
    rw [show orth (σ w r) (faceSpan (pf χ f w)) ↔ _ from span_orth cs χ f w r, evy]
    constructor
    · intro hz a haf
      by_cases haD : a ∈ D
      · exact hr.2 a haD
      · have ha : a ∈ A := Finset.mem_sdiff.mpr ⟨hfC haf,haD⟩
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hn).1 hz a ha
        have ce := (mul_eq_zero.mp hzero).resolve_right ((active a ha).2 haf)
        change b r (L a) = 0
        rw [single a ha, ce, zero_mul]
    · intro ho
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hfk : k ∈ f
      · have e : b r (L k) = 0 := ho k hfk
        rw [single k hk] at e
        rw [(mul_eq_zero.mp e).resolve_right (walls k (Finset.mem_sdiff.mp hk).1).2.2, zero_mul]
      · have e : b (σ w (g k)) y = 0 := Classical.not_not.mp (fun ne => hfk ((active k hk).1 ne))
        rw [e, mul_zero]
  constructor
  · rintro ⟨f,hDf,hfC,eqY,canonical⟩
    let weight (a : Λ) := (b (g a) (L a))⁻¹ • σ w (L a)
    let y := ∑ a ∈ f, weight a
    have coord (k : Λ) (hk : k ∈ C) : b (σ w (g k)) y = if k ∈ f then 1 else 0 := by
      dsimp only [y]
      rw [map_sum]
      have term (a : Λ) (ha : a ∈ f) : b (σ w (g k)) (weight a) = if a = k then 1 else 0 := by
        dsimp only [weight]
        rw [map_smul, smul_eq_mul, show b (σ w (g k)) (σ w (L a)) = _ from geometricForm_geometricRepresentation cs w _ _]
        by_cases e : a = k
        · subst a
          simp [(walls k hk).2.2, g,L,b]
        · rw [ite_eq_right e, (walls k hk).2.1 a (hfC ha) e, mul_zero]
      rw [Finset.sum_congr rfl term]
      simp
    have hy : y ∈ Y := by
      rw [← eqY, spanPF]
      apply Submodule.sum_mem
      intro a ha
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩)
    have hh := cone f hDf hfC y
      (fun k hk => by rw [coord k (Finset.mem_sdiff.mp hk).1]; split <;> norm_num)
      (fun k hk => by rw [coord k (Finset.mem_sdiff.mp hk).1]; by_cases h : k ∈ f <;> simp [h])
    have regular (a) (ha : P1FLM.CutsXY cs X Y a) : b a y ≠ 0 := by
      obtain ⟨r,hr,e|e⟩ := root_cases a ha.1 ha.2.1
      · subst a
        intro hz
        exact ha.2.2 (eqY ▸ ((hh r hr).2.1 hz))
      · subst a
        intro hz
        have hv' : b (σ w r) y = 0 := by simpa only [map_neg, LinearMap.neg_apply, neg_eq_zero] using hz
        have ho := (hh r hr).2.1 hv'
        apply ha.2.2
        intro z hz
        simpa only [map_neg,LinearMap.neg_apply,neg_eq_zero] using ho z (eqY.symm ▸ hz)
    refine ⟨_, y, ⟨hy,regular,fun _ => rfl⟩, fun r hr => ⟨(hh r hr).1, fun h0 => ?_⟩⟩
    exact canonical r ⟨hr.1,(span_orth cs χ f w r).1 ((hh r hr).2.1 h0)⟩
  · rintro ⟨s,y,hp,dom⟩
    let f := C.filter (fun k => k ∈ D ∨ b (σ w (g k)) y ≠ 0)
    have hfC : f ⊆ C := Finset.filter_subset _ _
    have hDf : D ⊆ f := fun k hk => Finset.mem_filter.mpr ⟨hd hk,Or.inl hk⟩
    have active (k : Λ) (hk : k ∈ C \ D) : b (σ w (g k)) y ≠ 0 ↔ k ∈ f := by
      have ⟨hCk,hDk⟩ := Finset.mem_sdiff.mp hk
      simp [f,hCk,hDk]
    have hh := cone f hDf hfC y (fun k hk => (dom (g k) (data.2.2.1 k hk)).1) active
    let T := faceSpan (pf χ f w)
    have hXT : X ≤ T := by
      apply faceSpan_mono
      apply (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ D f u w).2
      refine ⟨hDf,fun a ha => ?_⟩
      change σ (u*v) (lamL χ a) = _
      rw [geometricRepresentation_mul_apply, (sheet_mem cs χ D v).1 hv a ha]
    have agree (a) (ha : a ∈ roots cs) : orth a Y ↔ orth a T := by
      by_cases ho : orth a X
      · have yr : orth a Y ↔ b a y = 0 := by
          refine ⟨fun h => h y hp.1, fun e => ?_⟩
          by_contra h
          exact hp.2.1 a ⟨ha,ho,h⟩ e
        rw [yr]
        obtain ⟨r,hr,e|e⟩ := root_cases a ha ho
        · subst a
          exact (hh r hr).2
        · subst a
          simpa only [orth, map_neg,LinearMap.neg_apply,neg_eq_zero] using (hh r hr).2
      · exact ⟨fun h => (ho (fun x hx => h x (hXY hx))).elim, fun h => (ho (fun x hx => h x (hXT hx))).elim⟩
    have flat := spanPF_flat cs χ hir hm hC hfC w
    have eq : T = Y := le_antisymm (flat_from_roots cs hY (fun r hr => (agree r hr).1))
      (flat_from_roots cs flat (fun r hr => (agree r hr).2))
    refine ⟨f,hDf,hfC,eq,fun r hr => ?_⟩
    have hroot : r ∈ PhiP cs χ D := ⟨hr.1,fun a ha => hr.2 a (hDf ha)⟩
    exact (dom r hroot).2 ((hh r hroot).2.2 ((span_orth cs χ f w r).2 hr.2))

end BlockRegions

private theorem count_representatives {A T G : Type} [Group G]
    (ok : A → G → Prop) (value : A → G → T) (K : Set G)
    (shift : ∀ {a u v}, ok a u → v ∈ K → ok a (v * u))
    (same : ∀ {a b u v}, ok a u → ok b v →
      (value a u = value b v ↔ a = b ∧ u * v⁻¹ ∈ K)) :
    {t | ∃ a u, ok a u ∧ t = value a u}.ncard * K.ncard =
      {p : A × G | ok p.1 p.2}.ncard := by
  classical
  let targets : Set T := {t | ∃ a u, ok a u ∧ t = value a u}
  have hex (t : targets) : ∃ p : A × G, ok p.1 p.2 ∧ value p.1 p.2 = t.val := by
    obtain ⟨a, u, h, e⟩ := t.property
    exact ⟨(a, u), h, e.symm⟩
  choose rep hrep hvalue using hex
  have shifted_value (t : targets) (v : G) (hv : v ∈ K) :
      value (rep t).1 (v * (rep t).2) = t.val := by
    apply Eq.trans _ (hvalue t)
    apply (same (shift (hrep t) hv) (hrep t)).2
    exact ⟨rfl, by simpa [mul_assoc] using hv⟩
  change targets.ncard * K.ncard = _
  rw [← Set.ncard_prod]
  refine Set.ncard_congr (fun p hp => ((rep ⟨p.1, hp.1⟩).1, p.2 * (rep ⟨p.1, hp.1⟩).2)) ?_ ?_ ?_
  · intro p hp
    exact shift (hrep ⟨p.1, hp.1⟩) hp.2
  · intro p q hp hq h
    have h₁ : p.1 = q.1 := by
      calc
        p.1 = value (rep ⟨p.1, hp.1⟩).1 (p.2 * (rep ⟨p.1, hp.1⟩).2) :=
          (shifted_value ⟨p.1, hp.1⟩ p.2 hp.2).symm
        _ = value (rep ⟨q.1, hq.1⟩).1 (q.2 * (rep ⟨q.1, hq.1⟩).2) :=
          congrArg (fun r : A × G => value r.1 r.2) h
        _ = q.1 := shifted_value ⟨q.1, hq.1⟩ q.2 hq.2
    have e : (⟨p.1, hp.1⟩ : targets) = ⟨q.1, hq.1⟩ := Subtype.ext h₁
    have h₂ := congrArg Prod.snd h
    change p.2 * (rep ⟨p.1, hp.1⟩).2 = q.2 * (rep ⟨q.1, hq.1⟩).2 at h₂
    rw [e] at h₂
    exact Prod.ext h₁ (mul_right_cancel h₂)
  · intro p hp
    let t : targets := ⟨value p.1 p.2, p.1, p.2, hp, rfl⟩
    have h := (same hp (hrep t)).1 (hvalue t).symm
    refine ⟨(t.val, p.2 * (rep t).2⁻¹), ⟨t.property, h.2⟩, ?_⟩
    exact Prod.ext h.1.symm (by simp [mul_assoc])

variable {B W : Type} [Fintype B] [Group W] [Finite W]
variable {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "V" => B →₀ ℝ
local notation "Labels" => Finset (V × ℕ)
local notation "σ" => CoxeterSystem.geometricRepresentation cs

omit [Fintype B] [Finite W] in
private theorem map_group_mul (Y : Submodule ℝ V) (u v : W) :
    (Y.map (σ u)).map (σ v) = Y.map (σ (v * u)) := by
  rw [← Submodule.map_comp, map_mul, Module.End.mul_eq_comp]

omit [Fintype B] [Finite W] in
private theorem map_group_one (Y : Submodule ℝ V) : Y.map (σ (1 : W)) = Y := by
  rw [map_one, Module.End.one_eq_id, Submodule.map_id]

omit [Fintype B] [Finite W] in
private theorem same_type_iff (X Y : Submodule ℝ V) :
    P2L2.SameType cs X Y ↔ ∃ u : W, Y.map (σ u) = X := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    rw [hu, map_group_mul, inv_mul_cancel, map_group_one]
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    rw [← hu, map_group_mul, inv_mul_cancel, map_group_one]

omit [Fintype B] [Finite W] in
private theorem fixes_span (g : W) (s : Set V) :
    (∀ x ∈ Submodule.span ℝ s, σ g x = x) ↔ ∀ x ∈ s, σ g x = x := by
  constructor
  · intro h x hx
    exact h x (Submodule.subset_span hx)
  · intro h x hx
    have hle : Submodule.span ℝ s ≤ LinearMap.ker (σ g - LinearMap.id) := by
      apply Submodule.span_le.mpr
      intro y hy
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h y hy))
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hx))

section BlockCount

variable [DecidableEq B]

private theorem fixes_translated_span (χ : Bicolouring cs) (D : Labels) (u v : W) :
    u⁻¹ * v ∈ P1C53B.WF cs χ D ↔
      ∀ x ∈ (Submodule.span ℝ ((D.image (lamL χ) : Finset V) : Set V)).map (σ u),
        σ (v * u⁻¹) x = x := by
  classical
  unfold P1C53B.WF
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Submodule.map_span, fixes_span]
  simp only [Finset.coe_image, Set.image_image, Set.forall_mem_image]
  refine forall₂_congr fun a _ => ?_
  have h : σ (v * u⁻¹) (σ u (lamL χ a)) = σ v (lamL χ a) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [h, map_mul, Module.End.mul_apply]
  constructor
  · intro h'
    have e := congrArg (σ u) h'
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
  · intro h'
    rw [h', ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

open Classical in
private theorem index_from_representatives {T : Type} (χ : Bicolouring cs) (P : Labels → Prop)
    (D : Labels → Labels) (block : Labels → W → T)
    (X : Submodule ℝ V)
    (different : ∀ C C' u v, P C → P C' →
      block C u = block C' v → C = C')
    (coset : ∀ C u v, P C →
      (block C u = block C v ↔ u⁻¹ * v ∈ P1C53B.WF cs χ (D C)))
    (base : ∀ C u, P C →
      Submodule.span ℝ (((pf χ (D C) u).image FussVtx.pt : Finset V) : Set V) =
        (Submodule.span ℝ ((D C).image (lamL χ) : Set V)).map (σ u)) :
    ({S | ∃ C u, P C ∧ S = block C u ∧
      Submodule.span ℝ (((pf χ (D C) u).image FussVtx.pt : Finset V) : Set V) = X}.ncard : ℤ) *
      P2T1.cardWX cs X = P2T1.cardN cs X *
        ({C | P C ∧ P2L2.SameType cs X (Submodule.span ℝ ((D C).image (lamL χ) : Set V))}.ncard : ℤ) := by
  let Y (C : Labels) : Submodule ℝ V := Submodule.span ℝ ((D C).image (lamL χ) : Set V)
  let ok (C : Labels) (u : W) : Prop := P C ∧ (Y C).map (σ u) = X
  let K : Set W := {v | ∀ x ∈ X, σ v x = x}
  let N : Set W := {v | X.map (σ v) = X}
  have shift {C u v} (h : ok C u) (hv : v ∈ N) : ok C (v * u) := by
    refine ⟨h.1, ?_⟩
    rw [← map_group_mul, h.2]
    exact hv
  have hKN : K ⊆ N := by
    intro v hv
    change X.map (σ v) = X
    apply le_antisymm
    · rintro x ⟨z, hz, rfl⟩
      rwa [hv z hz]
    · intro x hx
      exact ⟨x, hx, hv x hx⟩
  have same_block {C C' u v} (h : ok C u) (h' : ok C' v) :
      block C u = block C' v ↔ C = C' ∧ u * v⁻¹ ∈ K := by
    constructor
    · intro he
      have e := different C C' u v h.1 h'.1 he
      subst C'
      refine ⟨rfl, ?_⟩
      have hw := (fixes_translated_span cs χ (D C) v u).1 ((coset C v u h.1).1 he.symm)
      change ∀ x ∈ (Y C).map (σ v), σ (u * v⁻¹) x = x at hw
      change ∀ x ∈ X, σ (u * v⁻¹) x = x
      rwa [h'.2] at hw
    · rintro ⟨rfl, hv⟩
      apply Eq.symm
      apply (coset C v u h.1).2
      apply (fixes_translated_span cs χ (D C) v u).2
      change ∀ x ∈ (Y C).map (σ v), σ (u * v⁻¹) x = x
      rw [h'.2]
      exact hv
  have same_cluster {C C' u v} (h : ok C u) (h' : ok C' v) :
      C = C' ↔ C = C' ∧ u * v⁻¹ ∈ N := by
    refine ⟨?_, And.left⟩
    rintro rfl
    refine ⟨rfl, ?_⟩
    change X.map (σ (u * v⁻¹)) = X
    calc
      _ = ((Y C).map (σ v)).map (σ (u * v⁻¹)) :=
        congrArg (fun Z : Submodule ℝ V => Z.map (σ (u * v⁻¹))) h'.2.symm
      _ = X := by rw [map_group_mul, mul_assoc, inv_mul_cancel, mul_one, h.2]
  have hb := count_representatives ok block K (fun h hv => shift h (hKN hv)) same_block
  have hc := count_representatives ok (fun C _ => C) N shift same_cluster
  have eBlock : {S | ∃ C u, P C ∧ S = block C u ∧
      Submodule.span ℝ (((pf χ (D C) u).image FussVtx.pt : Finset V) : Set V) = X} =
      {S | ∃ C u, ok C u ∧ S = block C u} := by
    ext S
    constructor
    · rintro ⟨C, u, hC, e, hs⟩
      exact ⟨C, u, ⟨hC, (base C u hC).symm.trans hs⟩, e⟩
    · rintro ⟨C, u, h, e⟩
      exact ⟨C, u, h.1, e, (base C u h.1).trans h.2⟩
  have eCluster : {C | P C ∧ P2L2.SameType cs X (Y C)} =
      {a | ∃ C u, ok C u ∧ a = C} := by
    ext a
    constructor
    · rintro ⟨hC, h⟩
      obtain ⟨u, hu⟩ := (same_type_iff cs X (Y a)).1 h
      exact ⟨a, u, ⟨hC, hu⟩, rfl⟩
    · rintro ⟨C, u, h, rfl⟩
      exact ⟨h.1, (same_type_iff cs X (Y a)).2 ⟨u, h.2⟩⟩
  change (_ : ℤ) * (K.ncard : ℤ) = (N.ncard : ℤ) * (_ : ℤ)
  rw [eBlock, eCluster]
  exact_mod_cast (hb.trans hc.symm).trans (Nat.mul_comm _ _)

end BlockCount

omit [Fintype B] [Finite W] in
private theorem same_type_map (X Y : Submodule ℝ V) (v : W) :
    P2L2.SameType cs X (Y.map (σ v)) ↔ P2L2.SameType cs X Y := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨v⁻¹ * u, ?_⟩
    rw [← map_group_mul, ← hu, map_group_mul, inv_mul_cancel, map_group_one]
  · rintro ⟨u, hu⟩
    exact ⟨v * u, by rw [hu, map_group_mul]⟩

section FullComplex

variable [DecidableEq B]

open Classical in
private noncomputable def fullBlockCount (χ : Bicolouring cs) (m : ℕ) (ρ : V × ℕ → ℕ)
    (X : Submodule ℝ V) : ℤ :=
  ({S | ∃ (C : Labels) (u : W), IsCl χ m C ∧ S = P1BLK.parkBlock cs χ (Dset χ m ρ C) C u ∧
    Submodule.span ℝ (((pf χ (Dset χ m ρ C) u).image FussVtx.pt : Finset V) : Set V) = X}.ncard : ℤ)

variable (χ : Bicolouring cs) (m : ℕ)

open Classical in
private theorem full_index (labelOrder : (B →₀ ℝ) × ℕ → ℕ) (hirr : F16.IsIrreducible M)
    (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m labelOrder)
    (X : Submodule ℝ V) :
    fullBlockCount cs χ m labelOrder X * P2T1.cardWX cs X =
      P2T1.cardN cs X * (P1K57.QF cs χ m labelOrder X : ℤ) := by
  obtain ⟨_, _, disjoint, coset, _, least, _, base, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hirr χ m hm labelOrder hρ
  have h := index_from_representatives cs χ (IsCl χ m) (Dset χ m labelOrder)
    (fun C u => P1BLK.parkBlock cs χ (Dset χ m labelOrder C) C u) X
    (fun C C' u v hC hC' e => (disjoint C C' u v _ hC hC'
      (least C u hC).1 (e ▸ (least C u hC).1)).1) coset base
  simpa only [fullBlockCount, P1K57.QF, Finset.coe_image] using h

open Classical in
private theorem parking_face_index (X : Submodule ℝ V) :
    ({S : Finset (FussVtx B) | S ∈ cpfL cs χ m ∧
      Submodule.span ℝ ((S.image FussVtx.pt : Finset V) : Set V) = X}.ncard : ℤ) * P2T1.cardWX cs X =
      P2T1.cardN cs X * ({f : Labels | f ∈ gammaP χ m ∧
        P2L2.SameType cs X (Submodule.span ℝ ((f.image (lamL χ) : Finset V) : Set V))}.ncard : ℤ) := by
  have labels (f g : Labels) (u v : W) (e : pf χ f u = pf χ g v) : f = g :=
    Finset.Subset.antisymm ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f g u v).1 e.le).1
      ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ g f v u).1 e.ge).1
  have coset (f : Labels) (u v : W) : pf χ f u = pf χ f v ↔ u⁻¹ * v ∈ P1C53B.WF cs χ f := by
    have hfix : u⁻¹ * v ∈ P1C53B.WF cs χ f ↔ ∀ a ∈ f, σ v (lamL χ a) = σ u (lamL χ a) := by
      simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]
      refine forall₂_congr fun a _ => ?_
      rw [map_mul, Module.End.mul_apply]
      constructor
      · intro e
        have he := congrArg (σ u) e
        rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at he
      · intro e
        rw [e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hfix]
    refine ⟨fun e => ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f u v).1 e.le).2, ?_⟩
    intro h
    apply Finset.Subset.antisymm
    · exact (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f u v).2 ⟨le_rfl, h⟩
    · exact (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f v u).2 ⟨le_rfl, fun a ha => (h a ha).symm⟩
  have base (f : Labels) (u : W) :
      Submodule.span ℝ (((pf χ f u).image FussVtx.pt : Finset V) : Set V) =
        (Submodule.span ℝ ((f.image (lamL χ) : Finset V) : Set V)).map (σ u) := by
    rw [Submodule.map_span]
    simp only [pf, Finset.image_image, Finset.coe_image, Set.image_image]
    rfl
  have h := index_from_representatives cs χ (fun f => f ∈ gammaP χ m) id (pf χ) X
    (fun f g u v _ _ => labels f g u v) (fun f u v _ => coset f u v) (fun f u _ => base f u)
  have e : {S | ∃ f u, f ∈ gammaP χ m ∧ S = pf χ f u ∧
      Submodule.span ℝ (((pf χ f u).image FussVtx.pt : Finset V) : Set V) = X} =
      {S | S ∈ cpfL cs χ m ∧ Submodule.span ℝ ((S.image FussVtx.pt : Finset V) : Set V) = X} := by
    ext S
    simp only [Set.mem_ofPred_eq, cpfL, P1FCP.mem_image_any, Finset.mem_product,
      P1FCP.mem_univ_any, and_true]
    constructor
    · rintro ⟨f, u, hf, rfl, hX⟩
      exact ⟨⟨(f, u), hf, rfl⟩, hX⟩
    · rintro ⟨⟨⟨f, u⟩, hf, rfl⟩, hX⟩
      exact ⟨f, u, hf, rfl, hX⟩
  rw [← e]
  exact h

variable [Fintype W] [DecidableEq W]

omit [Finite W] in
private theorem exists_mobius : ∃ μ, P2T1.IsMobius cs μ := by
  classical
  let flats : Set (Submodule ℝ V) := {X | P2T1.IsFlat cs X}
  let _ : Fintype flats := (HXP1FLMAux.flats_finite cs).fintype
  let _ : LocallyFiniteOrder flats := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  let μ (X Y : Submodule ℝ V) := if hX : X ∈ flats then
    if hY : Y ∈ flats then IncidenceAlgebra.mu ℤ (⟨Y, hY⟩ : flats) (⟨X, hX⟩ : flats) else 0 else 0
  have eval (x y : flats) : μ x.val y.val = IncidenceAlgebra.mu ℤ y x := by
    simp [μ, x.property, y.property]
  refine ⟨μ, fun X hX => (eval ⟨X, hX⟩ ⟨X, hX⟩).trans (IncidenceAlgebra.mu_self _), ?_⟩
  intro X Y hX hY _ hne
  let x : flats := ⟨X, hX⟩
  let y : flats := ⟨Y, hY⟩
  have memInterval (Z : Submodule ℝ V) :
      P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ X ↔ Z ∈ (Finset.Icc y x).image Subtype.val := by
    constructor
    · rintro ⟨hZ, hYZ, hZX⟩
      exact Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_Icc.mpr ⟨hYZ, hZX⟩, rfl⟩
    · intro h
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      have hz' : y ≤ z ∧ z ≤ x := Finset.mem_Icc.mp hz
      exact ⟨z.property, hz'⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => memInterval Z), Finset.sum_image Subtype.val_injective.injOn]
  change (∑ z ∈ Finset.Icc y x, μ x.val z.val) = 0
  simp only [eval, IncidenceAlgebra.sum_Icc_mu_left,
    ite_eq_right (show y ≠ x from fun e => hne (congrArg Subtype.val e))]

open Classical in
private theorem kappa_of_word_face_count (labelOrder : (B →₀ ℝ) × ℕ → ℕ)
    (hKZ : P1FLM.HKZ) (hirr : F16.IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m labelOrder)
    (hcount : ∀ Y : Submodule ℝ V, P2T1.IsFlat cs Y →
      (∑ᶠ (Z : Submodule ℝ V) (_ : P2T1.IsFlat cs Z ∧ Z ≤ Y),
        fullBlockCount cs χ m labelOrder Z * (P1FLM.rXY cs Z Y : ℤ)) *
        P2T1.cardWX cs Y = (P2L3.Fall cs χ Y m : ℤ) * P2T1.cardN cs Y)
    (X : Submodule ℝ V) (hX : P2T1.IsFlat cs X) :
    (P1K57.QF cs χ m labelOrder X : ℤ) = P2T1.Kpos cs χ X m := by
  obtain ⟨μ, hμ⟩ := exists_mobius cs
  let t : ℤ := (m : ℤ) * (P2L2.hC χ : ℤ) + 1
  have hT (Y : Submodule ℝ V) (hY : P2T1.IsFlat cs Y) :=
    P2T1.unitProof_P2T1 B W M cs χ hirr μ hμ Y hY m hm
  have hb : fullBlockCount cs χ m labelOrder X = P2T1.chiX cs μ X t := by
    refine HXP1FLMAux.inv cs (fun Z Y => (P1FLM.rXY cs Z Y : ℤ)) (fullBlockCount cs χ m labelOrder)
      (fun Y => P2T1.chiX cs μ Y t) ?_ ?_ X hX
    · intro Y _
      simp only [HXP1FLMAux.rXY_self, Nat.cast_one]
    · intro Y hY
      apply mul_right_cancel₀ (HXP1FLMAux.cardWX_ne_zero cs Y)
      have hnegative : -t = -((m : ℤ) * (P2L2.hC χ : ℤ)) - 1 := by dsimp [t]; ring
      rw [← hKZ B W M cs μ hμ Y hY t, hnegative, ← (hT Y hY).2.1]
      exact hcount Y hY
  have hN : P2T1.cardN cs X ≠ 0 := by
    unfold P2T1.cardN
    exact_mod_cast Set.ncard_ne_zero_of_mem (a := (1 : W)) (map_group_one cs X)
  apply mul_right_cancel₀ hN
  calc
    _ = P2T1.cardN cs X * (P1K57.QF cs χ m labelOrder X : ℤ) := mul_comm _ _
    _ = fullBlockCount cs χ m labelOrder X * P2T1.cardWX cs X :=
      (full_index cs χ m labelOrder hirr hm hρ X).symm
    _ = P2T1.chiX cs μ X t * P2T1.cardWX cs X := congrArg (fun n : ℤ => n * P2T1.cardWX cs X) hb
    _ = _ := (hT X hX).1.symm

private theorem span_of_word (r : Fin (P2L2.word χ m).length → V)
    (hr : ∀ i, r i ∈ roots cs)
    (href : ∀ i, rootRefl cs (r i) = ((P2L2.word χ m).get i).2)
    (f : Finset (Fin (P2L2.word χ m).length)) (hf : P2L2.IsFace χ m f) :
    Submodule.span ℝ ((fun i => F16.xv χ (r i)) '' (f : Set _)) =
      PRINTBR.fixSp cs ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ) := by
  classical
  let ks := (List.finRange (P2L2.word χ m).length).filter (fun i => decide (i ∈ f))
  let rs := ks.map r
  have memks (i) : i ∈ ks ↔ i ∈ f := by simp [ks]
  have size : rs.length = f.card := by
    have eqf : ks.toFinset = f := by ext i; simpa using memks i
    rw [← eqf, List.toFinset_card_of_nodup ((List.pairwise_lt_finRange _).filter _ |>.imp fun h => h.ne)]
    exact List.length_map _
  have product : (rs.map (rootRefl cs)).prod = P2L2.prodL χ m f := by
    change ((ks.map _).map _).prod = (ks.map _).prod
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => href i
  have roots' : ∀ a ∈ rs, a ∈ roots cs := by
    rintro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact hr i
  have pairing := (HXP2WFRAux.reduced_prefix_iff_ordered_pairings cs χ rs roots').1
    (by rw [product, size]; exact hf)
  let S := Submodule.span ℝ ((fun i => F16.xv χ (r i)) '' (f : Set _))
  let T := PRINTBR.fixSp cs ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ)
  change S = T
  have incl : S ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have h := F48.Bw39.fix_xv cs χ rs roots' pairing (r i) (List.mem_map.mpr ⟨i, (memks i).2 hi, rfl⟩)
    rw [product] at h
    change σ (P2L2.prodL χ m f) (F16.xv χ (r i)) = σ (PRINTBR.coxC χ) (F16.xv χ (r i)) at h
    change _ ∈ LinearMap.ker (_ - LinearMap.id)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      F16.Glue.geometricRepresentation_mul_apply, ← h]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs _ _
  have range_le : Submodule.span ℝ (Set.range fun i : Fin rs.length => F16.xv χ rs[i]) ≤ S := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj, e⟩ := List.mem_map.mp (show rs[i] ∈ ks.map r from List.getElem_mem i.isLt)
    exact ⟨j, (memks j).1 hj, congrArg (F16.xv χ) e⟩
  have dim : Module.finrank ℝ T = f.card := by
    have hc : F48.reflLength cs (PRINTBR.coxC χ) = Fintype.card B := F48.Ncc.reflLength_cox cs χ
    have ht := F48.RlApi.reflLength_add_finrank_ker cs ((P2L2.prodL χ m f)⁻¹ * PRINTBR.coxC χ)
    change F48.reflLength cs _ + Module.finrank ℝ T = Fintype.card B at ht
    have ha := hf.2
    change F48.reflLength cs (P2L2.prodL χ m f) + F48.reflLength cs _ = F48.reflLength cs (PRINTBR.coxC χ) at ha
    have hp : F48.reflLength cs (P2L2.prodL χ m f) = f.card := hf.1
    omega
  apply Submodule.eq_of_le_of_finrank_le incl
  have bound := Submodule.finrank_mono range_le
  rwa [finrank_span_eq_card (F48.Bw39.linearIndependent_xv cs χ rs roots' pairing), Fintype.card_fin,
    size, ← dim] at bound

private theorem swapped_label (x : V) :
    TWU.lamV χ x = -(σ ((P1T51B.swapC χ).prod false) (F16.xv (P1T51B.swapC χ) x)) := by
  classical
  rw [← LD1Aux.lam_eq_cw_xv cs (P1T51B.swapC χ) x]
  have expand (ψ : Bicolouring cs) : TWU.lamV ψ x = ∑ i, (x i * TWU.epsCol ψ i) • TWM.fundW M i := by
    unfold TWU.lamV
    exact Finsupp.sum_fintype _ _ (by simp)
  rw [expand, expand, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : χ.colour i <;> simp [TWU.epsCol, P1T51B.swapC, h]

open Classical in
private theorem typed_faces (hir : IsIrreducible M) (hm : 1 ≤ m)
    (Y : Submodule ℝ V) (hY : P2T1.IsFlat cs Y) :
    {f : Labels | f ∈ gammaP χ m ∧ P2L2.SameType cs Y
      (Submodule.span ℝ ((f.image (lamL χ) : Finset V) : Set V))}.ncard = P2L3.Fall cs χ Y m := by
  let ψ := P1T51B.swapC χ
  let Q : F18.CoxFactor := ⟨B, M, W, cs, ψ, hir⟩
  obtain ⟨c, hc, ci, onto⟩ := HXP2WFRAux.word_vertex_codes Q m
  let e (k : Fin (P2L2.word ψ m).length) := HXFUSS.icode Q m (c k)
  have code (k) : HXFUSS.Cod Q m (e k) (c k) := HXFUSS.icode_cod Q m (hc k).1
  have decode (k) := HXFUSS.cod_code Q m (code k)
  have ei : Function.Injective e := by
    intro i j hij
    exact ci (by rw [← decode i, ← decode j, hij])
  have em (k) : e k ∈ labelsM cs m := by
    apply (HXFUSS.mem_labels Q m hm).2
    rw [decode]
    exact code k
  have esurj (a) (ha : a ∈ labelsM cs m) : ∃ k, e k = a := by
    have h := (HXFUSS.mem_labels Q m hm).1 ha
    obtain ⟨k, hk⟩ := onto _ (HXFUSS.cod_lab Q m h)
    exact ⟨k, (congrArg (HXFUSS.icode Q m) hk).trans (HXFUSS.cod_icode Q m h)⟩
  have face (f : Finset (Fin (P2L2.word ψ m).length)) :
      P2L2.IsFace ψ m f ↔ f.image e ∈ gammaP χ m := by
    rw [HXP1L44SAux.P1MKB.gammaP_eq_gammaM_swap]
    change P2L2.IsFace Q.chi m f ↔ f.image e ∈ gammaM Q.chi m
    rw [HXP2WFRAux.word_face_iff_related Q m c hc ci f, HXFUSS.mem_gammaM]
    constructor
    · intro h
      constructor
      · intro a ha
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
        exact em k
      · intro a ha b hb hne
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact (HXFUSS.compat_rel Q m hm (code i) (code j) hne).2
          (h i hi j hj fun he => hne (congrArg e he))
    · intro h i hi j hj hij
      exact (HXFUSS.compat_rel Q m hm (code i) (code j) (ei.ne hij)).1
        (h.2 _ (Finset.mem_image_of_mem e hi) _ (Finset.mem_image_of_mem e hj) (ei.ne hij))
  let point (k : Fin (P2L2.word ψ m).length) := σ (ψ.prod false) (F16.xv ψ (c k).1)
  have sign (k) : lamL χ (e k) = point k ∨ lamL χ (e k) = -point k := by
    by_cases h : 1 ≤ (c k).2 ∧ (c k).2 ≤ m
    · right
      change TWU.lamV χ (HXFUSS.icode Q m (c k)).1 = _
      rw [HXFUSS.icode, ite_eq_left h]
      exact swapped_label cs χ _
    · left
      change TWU.lamV χ (HXFUSS.icode Q m (c k)).1 = _
      rw [HXFUSS.icode, ite_eq_right h]
      simpa [point, ψ, F48.XApi.xv_neg cs] using swapped_label cs χ (-(c k).1)
  have type_iff (f : Finset (Fin (P2L2.word ψ m).length)) (hf : P2L2.IsFace ψ m f) :
      P2L2.SameType cs Y (Submodule.span ℝ ((((f.image e).image (lamL χ)) : Finset V) : Set V)) ↔
        P2L2.SameType cs Y (PRINTBR.fixSp cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ)) := by
    have s := span_of_word cs ψ m (fun k => (c k).1) (fun k => (HXFUSS.lab_pos Q m (hc k).1).1)
      (fun k => congrArg Prod.snd (hc k).2) f hf
    have eqspan : Submodule.span ℝ ((((f.image e).image (lamL χ)) : Finset V) : Set V) =
        (PRINTBR.fixSp cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ)).map (σ (ψ.prod false)) := by
      rw [← s, Submodule.map_span]
      simp only [Finset.coe_image, Set.image_image]
      change Submodule.span ℝ ((lamL χ ∘ e) '' (f : Set _)) = Submodule.span ℝ (point '' (f : Set _))
      apply le_antisymm <;> apply Submodule.span_le.mpr
      · rintro _ ⟨k, hk, rfl⟩
        have h := Submodule.subset_span (R := ℝ) (Set.mem_image_of_mem point hk)
        change lamL χ (e k) ∈ Submodule.span ℝ (point '' (f : Set _))
        rcases sign k with h' | h' <;> rw [h']
        · exact h
        · exact Submodule.neg_mem _ h
      · rintro _ ⟨k, hk, rfl⟩
        have h := Submodule.subset_span (R := ℝ) (Set.mem_image_of_mem (lamL χ ∘ e) hk)
        change lamL χ (e k) ∈ Submodule.span ℝ ((lamL χ ∘ e) '' (f : Set _)) at h
        rcases sign k with h' | h'
        · rwa [h'] at h
        · rw [h'] at h
          exact (Submodule.neg_mem_iff _).1 h
    rw [eqspan, same_type_map]
  have counts : P2L3.Fall cs ψ Y m =
      {f : Labels | f ∈ gammaP χ m ∧ P2L2.SameType cs Y
        (Submodule.span ℝ ((f.image (lamL χ) : Finset V) : Set V))}.ncard := by
    unfold P2L3.Fall
    refine Set.ncard_congr (fun f _ => f.image e) ?_ ?_ ?_
    · intro f hf
      exact ⟨(face f).1 hf.1, (type_iff f hf.1).2 hf.2⟩
    · intro f g _ _ h
      exact Finset.image_injective ei h
    · intro g hg
      let f := Finset.univ.filter (fun i => e i ∈ g)
      have eg : f.image e = g := by
        ext a
        constructor
        · intro h
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
          exact (Finset.mem_filter.mp hi).2
        · intro ha
          have hlabels : g ⊆ labelsM cs m :=
            Finset.mem_powerset.mp (P1FCP.mem_filter_any.mp hg.1).1
          obtain ⟨i, rfl⟩ := esurj a (hlabels ha)
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      have hf := (face f).2 (eg.symm ▸ hg.1)
      exact ⟨f, ⟨hf, (type_iff f hf).1 (eg.symm ▸ hg.2)⟩, eg⟩
  rw [← counts]
  obtain ⟨μ, hμ⟩ := exists_mobius cs
  have hswap := (P2T1.unitProof_P2T1 B W M cs ψ hir μ hμ Y hY m hm).2.1
  have hmain := (P2T1.unitProof_P2T1 B W M cs χ hir μ hμ Y hY m hm).2.1
  have orderEq : P2L2.hC ψ = P2L2.hC χ := by
    change orderOf ((P1T51B.swapC χ).prod true * (P1T51B.swapC χ).prod false) = orderOf (χ.prod true * χ.prod false)
    rw [HXP1T51BAux.Half.swap_prod, HXP1T51BAux.Half.swap_prod]
    exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
  rw [orderEq] at hswap
  have hN : P2T1.cardN cs Y ≠ 0 := by
    unfold P2T1.cardN
    exact_mod_cast Set.ncard_ne_zero_of_mem (a := (1 : W)) (map_group_one cs Y)
  exact_mod_cast mul_right_cancel₀ hN (hswap.trans hmain.symm)

open Classical in
private theorem word_face_count (labelOrder : (B →₀ ℝ) × ℕ → ℕ) (hirr : F16.IsIrreducible M)
    (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m labelOrder)
    (Y : Submodule ℝ V) (hY : P2T1.IsFlat cs Y) :
    (∑ᶠ (Z : Submodule ℝ V) (_ : P2T1.IsFlat cs Z ∧ Z ≤ Y),
      fullBlockCount cs χ m labelOrder Z * (P1FLM.rXY cs Z Y : ℤ)) *
      P2T1.cardWX cs Y = (P2L3.Fall cs χ Y m : ℤ) * P2T1.cardN cs Y := by
  let F : Submodule ℝ V → ℤ := fun Z =>
    ({S : Finset (FussVtx B) | S ∈ cpfL cs χ m ∧
      Submodule.span ℝ ((S.image FussVtx.pt : Finset V) : Set V) = Z}.ncard : ℤ)
  obtain ⟨included, cover, disjoint, _, _, least, _, _, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hirr χ m hm labelOrder hρ
  have regions (C : Labels) (u : W) (hC : IsCl χ m C) (Z : Submodule ℝ V)
      (hle : faceSpan (pf χ (Dset χ m labelOrder C) u) ≤ Z) (hZ : P2T1.IsFlat cs Z) :
      ((P1BLK.parkBlock cs χ (Dset χ m labelOrder C) C u).filter fun S => faceSpan S = Z).card =
        P1FLM.rXY cs (faceSpan (pf χ (Dset χ m labelOrder C) u)) Z := by
    rcases eq_or_lt_of_le hle with e | strict
    · subst Z
      exact regionAtBase cs χ hirr hm hC (P1F3R.Dset_sub' χ m labelOrder C) u (least C u hC)
    · by_cases htop : Z = ⊤
      · subst Z
        exact regionAtTop cs χ hirr hm hρ hC u
      rw [block_sheets cs χ hirr hm hC, region_sheets cs χ hirr]
      apply congrArg Set.ncard
      ext v
      exact and_congr_right fun hv => carrier_criterion cs χ hirr hm hρ hC u v hv Z hZ strict.le
  have block_triangular : P1FLM.HTRI cs (fullBlockCount cs χ m labelOrder)
      (facesBySpan (cpfL cs χ m)) := by
    have tri := triangular_of_regions cs χ _ (IsCl χ m) (Dset χ m labelOrder)
      included cover disjoint least (fun C u hC =>
        spanPF_flat cs χ hirr hm hC (P1F3R.Dset_sub' χ m labelOrder C) u) regions
    intro Z hZ
    simpa only [fullBlockCount, faceSpan, Finset.coe_image] using tri Z hZ
  have atY : F Y = facesBySpan (cpfL cs χ m) Y := by
    classical
    let s := (cpfL cs χ m).filter (fun S => faceSpan S = Y)
    have he : (↑s : Set (Finset (FussVtx B))) = {S | S ∈ cpfL cs χ m ∧ faceSpan S = Y} := by
      ext S
      exact Finset.mem_filter
    have h := congrArg Set.ncard he.symm
    rw [Set.ncard_coe_finset] at h
    simpa only [F, facesBySpan, s, faceSpan, Finset.coe_image] using congrArg (Nat.cast : ℕ → ℤ) h
  have hface := (parking_face_index cs χ m Y).trans (mul_comm _ _)
  rw [typed_faces cs χ m hirr hm Y hY] at hface
  exact (congrArg (fun n : ℤ => n * P2T1.cardWX cs Y) ((block_triangular Y hY).symm.trans atY.symm)).trans hface

end FullComplex

theorem qkap (hKZ : P1FLM.HKZ) : P1K57.QKAP := by
  intro B W _ _ M _ _ _ cs hirr χ m hm ρ hρ X hX
  exact kappa_of_word_face_count cs χ m ρ hKZ hirr hm hρ (word_face_count cs χ m ρ hirr hm hρ) X hX

end HXP1K57BAux

theorem P1K57B.unitProof_P1K57B : P1K57B.UNIT_P1K57B := by
  exact HXP1K57BAux.qkap

theorem P1K57.unitProof_P1K57 : P1K57.UNIT_P1K57 := by
  have hA : P1K57.BIDX := P1K57A.unitProof_P1K57A
  have hB : P1FLM.HKZ → P1K57.QKAP := P1K57B.unitProof_P1K57B
  unfold P1K57.UNIT_P1K57
  exact ⟨hA, hB⟩
