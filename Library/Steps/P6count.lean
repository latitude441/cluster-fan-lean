/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6lkgen
public import Library.Steps.P6thmb
public import Library.Steps.P6tr2
public import Library.Steps.P4t22h
public import Library.Steps.P4top

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6COUNT

open F1 F16 F18 P6V Classical

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Lemma 5.12. -/
def LastFacetsNegative (χ : Bicolouring cs) : Prop :=
  ∀ θ η rk, P6LKGEN.OrderData χ θ η rk → ∀ (C0 : Finset (B →₀ ℝ)) (z0 : W), P6LF.IsLead χ θ η rk C0 z0 →
    ∀ D ∈ clusters χ, ∀ r k : B →₀ ℝ, IsWall χ C0 D r → k ∈ C0 → k ∉ D → 0 < F16.CoxeterMatrix.geometricForm M r (lpt χ k) →
      F16.CoxeterMatrix.geometricForm M r (CoxeterSystem.geometricRepresentation cs z0⁻¹ θ) < 0

def LastOfSomeLink (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (θ η : B →₀ ℝ) (rk : Finset (B →₀ ℝ) → ℕ)
    (p : Finset (B →₀ ℝ) × W) : Prop :=
  p.1 ∈ clusters χ ∧ ∃ D ∈ clusters χ, ∃ z : W, P6LKGEN.LastOfLink χ o θ η rk p.1 p.2 D z

/-- The number `N` of distinct last facets of link cycles is `(h + 1)^n`; they are the last facets of the non-zero top
cycles. -/
def LastFacetCount (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) : Prop :=
  ∀ θ η rk, P6LKGEN.OrderData χ θ η rk →
    (∀ (C0 : Finset (B →₀ ℝ)) (z0 : W), P6LF.IsLead χ θ η rk C0 z0 ↔ LastOfSomeLink χ o θ η rk (C0, z0)) ∧
    Finite {p : Finset (B →₀ ℝ) × W // LastOfSomeLink χ o θ η rk p} ∧
    Nat.card {p : Finset (B →₀ ℝ) × W // LastOfSomeLink χ o θ η rk p} = (χ.order + 1) ^ Fintype.card B

end Defs

/-- Corollary 6.1 (character identity) for every finite irreducible Coxeter system of rank `n ≥ 2` and either colouring: `u S`
and `u SR` are permutations `g`, `g'` of the vertices of `X`, and for their induced maps on `H = H~_(n-1)(X; ℚ)`,
`tr(u S | H) = (-1)^n tr(u SR | H)`. -/
def CharacterIdentity : Prop :=
  ∀ (Q : CoxFactor) (u : Q.G), 2 ≤ Fintype.card Q.B →
    ((∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi Refl.S u v) ∧
      ∃ g' : Equiv.Perm (LTJ.Vt Q), ∀ v, (g' v : CPFVtx Q.B) = Tmap Q.chi Refl.SR u v) ∧
    ∀ g g' : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi Refl.S u v) →
      (∀ v, (g' v : CPFVtx Q.B) = Tmap Q.chi Refl.SR u v) →
      (∃ φ, LTJ.Induced Q g φ) ∧ (∃ φ', LTJ.Induced Q g' φ') ∧
      ∀ φ φ', LTJ.Induced Q g φ → LTJ.Induced Q g' φ' →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
          (-1 : ℚ) ^ Fintype.card Q.B * LinearMap.trace ℚ _ (φ' (Fintype.card Q.B))

/-- the three statements, for every finite irreducible type of rank at least two, `H_3`, `H_4` and `I_2(m)`
included. -/
def UNIT_P6COUNT : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
      LastFacetsNegative χ ∧ ∀ o : Finset (B →₀ ℝ) → ℤ, IsTopCycle χ o → (∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) →
        LastFacetCount χ o) ∧
  CharacterIdentity

end P6COUNT

namespace HXP6COUNTAux

open F1 F16 F18 P6V Classical P6COUNT
open private lastFacet_wall_pairing_neg from Library.Steps.P6lfh34a

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section N

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem negative : LastFacetsNegative χ := by
  intro θ η rk hord C0 z0 hlead D hD r k hw hk hkD hpos
  obtain ⟨_, hη, _, _, hflip⟩ := hord
  obtain ⟨hC0, c, hc, hlast⟩ := hlead
  refine lastFacet_wall_pairing_neg hη c hc hC0 hD hlast hw (hflip C0 hC0 D hD ⟨r, hw, fun x hx => ?_⟩)
  have h1 := Finset.card_sdiff_add_card_inter C0 D
  have h2 := hw.2.1
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (C0 \ D).card = 1 by omega)
  have hx' : x = y := by rw [hy] at hx; exact Finset.mem_singleton.mp hx
  have hk' : k = y := by
    have : k ∈ C0 \ D := Finset.mem_sdiff.mpr ⟨hk, hkD⟩
    rw [hy] at this; exact Finset.mem_singleton.mp this
  rw [hx', ← hk']; exact hpos

end N

section A

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs}

theorem count (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (o : Finset (B →₀ ℝ) → ℤ) (ho : IsTopCycle χ o)
    (hpm : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) : LastFacetCount χ o := by
  intro θ η rk hord
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨⟨hcyc, _, _⟩, hall, _⟩ := (P6LKGEN.unitProof_P6LKGEN B W M cs hirr hn χ).2.2.2 o ho hpm
  obtain ⟨hlead, hbasis⟩ := hall θ η rk hord
  have e2 : (Fintype.card B : ℤ) - 1 - 1 = (Fintype.card B : ℤ) - 2 := by ring
  have hiff : ∀ (C0 : Finset (B →₀ ℝ)) (z0 : W), P6LF.IsLead χ θ η rk C0 z0 ↔ LastOfSomeLink χ o θ η rk (C0, z0) := by
    intro C0 z0
    constructor
    · intro h; exact ⟨h.1, hlead C0 z0 h⟩
    · rintro ⟨h1, D, hD, z, _, hl⟩
      refine ⟨h1, LKc χ o D z, ?_, hl⟩
      have := hcyc D hD z
      rw [← e2]; exact this
  let L := {p : Finset (B →₀ ℝ) × W // LastOfSomeLink χ o θ η rk p}
  haveI hfin : Finite L := by
    refine Finite.of_injective (β := (clusters χ) × W) (fun p => (⟨p.1.1, p.2.1⟩, p.1.2)) ?_
    intro p q h
    have h1 := congrArg (fun r : (clusters χ) × W => r.1.1) h
    have h2 := congrArg (fun r : (clusters χ) × W => r.2) h
    exact Subtype.ext (Prod.ext h1 h2)
  letI : Fintype L := Fintype.ofFinite L
  refine ⟨hiff, hfin, ?_⟩
  -- a choice of link cycles
  have hch : ∀ (C0 : Finset (B →₀ ℝ)) (z0 : W), ∃ p : Finset (B →₀ ℝ) × W, P6LF.IsLead χ θ η rk C0 z0 →
      p.1 ∈ clusters χ ∧ P6LKGEN.LastOfLink χ o θ η rk C0 z0 p.1 p.2 := by
    intro C0 z0
    by_cases h : P6LF.IsLead χ θ η rk C0 z0
    · obtain ⟨D, hD, z, hl⟩ := hlead C0 z0 h
      exact ⟨(D, z), fun _ => ⟨hD, hl⟩⟩
    · exact ⟨(∅, 1), fun h' => absurd h' h⟩
  choose Dz hDz using hch
  have hex := hbasis Dz hDz
  let d : ℤ := (Fintype.card B : ℤ) - 1
  let X := cpf cs χ
  -- the linear map from the families on the last facets
  let v : L → F1.Chains X d := fun p => P6LKGEN.linkChain χ o (Dz p.1.1 p.1.2).1 (Dz p.1.1 p.1.2).2
  have hv : ∀ p, F1.bd X d (d - 1) (v p) = 0 := fun p =>
    hcyc _ (hDz _ _ ((hiff _ _).mpr p.2)).1 _
  -- sums over the clusters and `W` of families supported on the last facets
  have hsum : ∀ (k : Finset (B →₀ ℝ) → W → ℤ), (∀ C0 z0, ¬ P6LF.IsLead χ θ η rk C0 z0 → k C0 z0 = 0) →
      ∀ s : F1.faces X d, ∑ C0 ∈ clusters χ, ∑ z0 : W, k C0 z0 * LKc χ o (Dz C0 z0).1 (Dz C0 z0).2 s.1 =
        ∑ p : L, k p.1.1 p.1.2 * v p s := by
    intro k hk s
    rw [← Finset.sum_product']
    have h1 : ∀ q : Finset (B →₀ ℝ) × W, q ∈ (clusters χ ×ˢ (Finset.univ : Finset W)).filter (fun q => LastOfSomeLink χ o θ η rk q) ↔
        LastOfSomeLink χ o θ η rk q := by
      intro q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun q => LastOfSomeLink χ o θ η rk q)]
    rw [Finset.sum_eq_zero (s := (clusters χ ×ˢ (Finset.univ : Finset W)).filter fun q => ¬ LastOfSomeLink χ o θ η rk q), add_zero]
    · exact Finset.sum_subtype _ h1 (fun q => k q.1 q.2 * LKc χ o (Dz q.1 q.2).1 (Dz q.1 q.2).2 s.1)
    · intro q hq
      have h2 := (Finset.mem_filter.mp hq).2
      rw [hk q.1 q.2 fun h => h2 ((hiff _ _).mp h), zero_mul]
  let ext0 : (L → ℤ) → Finset (B →₀ ℝ) → W → ℤ := fun k C0 z0 =>
    if h : LastOfSomeLink χ o θ η rk (C0, z0) then k ⟨(C0, z0), h⟩ else 0
  have hext0 : ∀ k C0 z0, ¬ P6LF.IsLead χ θ η rk C0 z0 → ext0 k C0 z0 = 0 := fun k C0 z0 h =>
    dif_neg fun h' => h ((hiff _ _).mpr h')
  have hext1 : ∀ k (p : L), ext0 k p.1.1 p.1.2 = k p := fun k p => dif_pos p.2
  let T : (L → ℤ) →ₗ[ℤ] LinearMap.ker (F1.bd X d (d - 1)) :=
    { toFun := fun k => ⟨∑ p, k p • v p, by
        rw [LinearMap.mem_ker, map_sum]
        exact Finset.sum_eq_zero fun p _ => by rw [map_smul, hv, smul_zero]⟩
      map_add' := fun a b => Subtype.ext (by
        show ∑ p, (a p + b p) • v p = ∑ p, a p • v p + ∑ p, b p • v p
        simp only [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c a => Subtype.ext (by
        show ∑ p, (c * a p) • v p = c • ∑ p, a p • v p
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => mul_smul _ _ _) }
  have hTval : ∀ k s, (T k).1 s = ∑ p : L, k p * v p s := by
    intro k s
    show (∑ p, k p • v p) s = _
    rw [Finset.sum_apply]
    rfl
  -- a cycle as a function on finite sets
  let fn : F1.Chains X d → Finset (CPFVtx B) → ℤ := fun c s => if h : s ∈ F1.faces X d then c ⟨s, h⟩ else 0
  have hfn : ∀ c (s : F1.faces X d), fn c s.1 = c s := fun c s => dif_pos s.2
  have hfncyc : ∀ c : F1.Chains X d, F1.bd X d (d - 1) c = 0 →
      F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => fn c s.1) = 0 := by
    intro c hc
    rw [show (fun s : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) => fn c s.1) = c from funext fun s => hfn c s, ← e2]
    exact hc
  have hbij : Function.Bijective T := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro k hk
      have hz : ∀ s, ∑ p : L, k p * v p s = 0 := fun s => by
        rw [← hTval, LinearMap.mem_ker.mp hk]; rfl
      obtain ⟨k0, _, huni⟩ := hex (fun _ => 0) (by
        exact map_zero (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)))
      have h1 := huni (ext0 k) ⟨hext0 k, fun s hs => by
        rw [hsum (ext0 k) (hext0 k) ⟨s, hs⟩]
        simp only [hext1]
        exact (hz ⟨s, hs⟩).symm⟩
      have h2 := huni (fun _ _ => 0) ⟨fun _ _ _ => rfl, fun s _ => by simp⟩
      funext p
      rw [← hext1 k p, h1, ← h2]; rfl
    · intro c
      obtain ⟨k, ⟨hk0, hk⟩, _⟩ := hex (fn c.1) (hfncyc c.1 c.2)
      refine ⟨fun p => k p.1.1 p.1.2, Subtype.ext (funext fun s => ?_)⟩
      rw [hTval, ← hsum k hk0 s, ← hk s.1 s.2, hfn]
  have hrank : Module.finrank ℤ (LinearMap.ker (F1.bd X d (d - 1))) = Nat.card L := by
    rw [← (LinearEquiv.ofBijective T hbij).finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  -- the rank of the homology
  let Q : CoxFactor := { B := B, G := W, M := M, cs := cs, chi := χ, irr := hirr }
  obtain ⟨_, hdim, _, _, hfr⟩ := P4T22H.unitProof_P4T22H Q
  obtain ⟨_, _, _, _, _, toH, _⟩ := (TopParkingHomology.topParkingHomology Q hn).2 Refl.S 1
  have h1 : Module.finrank ℤ (LinearMap.ker (F1.bd X d (d - 1))) = Module.finrank ℤ (F1.homology X d) := toH.finrank_eq
  have h2 : F1.dim X = d := hdim
  have h3 : Module.finrank ℤ (F1.homology X d) = (χ.order + 1) ^ Fintype.card B := by
    rw [← h2]; exact hfr
  rw [← hrank, h1, h3]

end A

theorem character : CharacterIdentity := by
  intro Q u hn
  obtain ⟨hS1, hS⟩ := P6TR2.unitProof_P6TR2 Q Refl.S u hn
  obtain ⟨hR1, hR⟩ := P6TR2.unitProof_P6TR2 Q Refl.SR u hn
  refine ⟨⟨hS1, hR1⟩, fun g g' hg hg' => ⟨(hS g hg).1, (hR g' hg').1, fun φ φ' hφ hφ' => ?_⟩⟩
  have h1 := (hS g hg).2 φ hφ
  have h2 := (hR g' hg').2 φ' hφ'
  have h3 := (P6THMB.unitProof_P6THMB Q u).1
  have h4 : ((LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) : ℤ) : ℚ) =
      (-1 : ℚ) ^ Fintype.card Q.B * ((LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) : ℤ) : ℚ) := by
    rw [h3]; push_cast; ring
  rw [h1, h2] at h4
  have hsg : LTJ.sg ((Fintype.card Q.B : ℤ) - 1) ≠ 0 := by
    unfold LTJ.sg
    exact_mod_cast Units.ne_zero _
  apply mul_left_cancel₀ hsg
  rw [h4]; ring

end HXP6COUNTAux

theorem P6COUNT.unitProof_P6COUNT : P6COUNT.UNIT_P6COUNT := by
  refine ⟨?_, HXP6COUNTAux.character⟩
  intro B W _ _ M _ _ cs hirr hn χ
  exact ⟨HXP6COUNTAux.negative, fun o ho hpm => HXP6COUNTAux.count hirr hn o ho hpm⟩
