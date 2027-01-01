/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussroot
public import Library.Steps.Fussplace
public import Library.Steps.P2l7w
public import Library.Base073.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ## Part 1: the linked pairs of facets, by the first time from which they come -/

namespace CONECOUNT
open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN FUSSROOT Finset

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Geo
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "gg" => SGINST.cox cs χ

variable (hM : IsIrreducible M)
local notation "GG" => SGINST.gal cs χ hM
local notation "FF" => frm cs χ hM

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : Mdl cs χ m vt)

theorem finrankV : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = Fintype.card B := by rw [finrank_top, Module.finrank_finsupp_self]

theorem sh_inj (k : ℤ) : Function.Injective (sh cs χ m k) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rw [sh_fst, sh_fst] at h1
  unfold sh at h2
  dsimp only at h2
  have h3 : (((-1 : ℝ) ^ m) ^ k) ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ (by norm_num))
  have h4 := smul_right_injective _ h3 h2
  refine Prod.ext (by omega) ?_
  have := congrArg (ρ cs (gg ^ k)⁻¹) h4
  rwa [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at this

/-- a (c1) set in a window with `n` elements spans `V` -/
theorem sp_top {p q : ℤ} {C : Finset (ℤ × V)} (h1 : C ⊆ (FF).Pls p q) (h2 : (FF).Ex C) (h3 : C.card = Fintype.card B) : Frames.sp C = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Frames.card_eq h2 (nz cs χ hM h1), h3, Module.finrank_finsupp_self]

theorem card_top {p q : ℤ} {C : Finset (ℤ × V)} (h1 : C ⊆ (FF).Pls p q) (h2 : (FF).Ex C) (h3 : Frames.sp C = ⊤) : C.card = Fintype.card B := by
  rw [Frames.card_eq h2 (nz cs χ hM h1), h3, finrankV]

include hV in
/-- the pair comes from the window at `s` if it comes from the window at `s + L` -/
theorem rep_back {s : ℤ} {A A' : Finset (FUSS.FussVtx B)} (h : Rep cs χ hM m vt (s + per χ m) A A') : Rep cs χ hM m vt s A A' := by
  classical
  obtain ⟨g, ⟨C, D⟩, hz, e1, e2⟩ := h
  obtain ⟨hg, hs⟩ := Frames.mem_Lin.1 hz
  dsimp only at hg hs e1 e2
  let S : ℤ × V → ℤ × V := sh cs χ m (-1)
  have hS : ∀ x, S x = sh cs χ m (-1) x := fun _ => rfl
  have hSi : Function.Injective S := sh_inj cs χ (-1)
  have hS1 : ∀ x, (S x).1 = x.1 - per χ m := fun x => by rw [hS, sh_fst]; ring
  have hE : ∀ x y : ℤ × V, (FF).E (S x).2 (S y).2 = 0 ↔ (FF).E x.2 y.2 = 0 := fun x y => by
    rw [E_iff, E_iff, hS, hS, E_sh2 cs χ hM]
  have sub : ∀ X : Finset (ℤ × V), X ⊆ (FF).Pls (s + per χ m) (s + per χ m + per χ m) → X.image S ⊆ (FF).Pls s (s + per χ m) := by
    intro X hX y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have h1 := (mem_pl cs χ hM).1 (hX hx)
    have h2 := hS1 x
    exact (mem_pl cs χ hM).2 ⟨⟨by omega, by omega⟩, sh_pl cs χ hM h1.2 (-1)⟩
  have ex : ∀ X : Finset (ℤ × V), (FF).Ex X → (FF).Ex (X.image S) := by
    intro X hX a ha b hb hne hle
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    rw [hS1, hS1] at hle
    exact (hE x y).2 (hX x hx y hy (fun e => hne (by rw [e])) (by omega))
  have fc : ∀ X : Finset (ℤ × V), X ⊆ (FF).Pls (s + per χ m) (s + per χ m + per χ m) → fac cs χ vt g X = fac cs χ vt (g * (gg ^ (-1 : ℤ))⁻¹) (X.image S) := by
    intro X hX
    unfold fac
    rw [image_image]
    refine image_congr fun x hx => ?_
    have h1 := (mem_pl cs χ hM).1 (hX hx)
    exact vt_sh cs χ hM hV h1.2 g _ (-1) (by rw [rmul, rinv])
  have cC := card_top cs χ hM hg.subC hg.exC hs
  have cD := card_top cs χ hM hg.subD hg.exD (hg.span ▸ hs)
  have tC := sp_top cs χ hM (sub C hg.subC) (ex C hg.exC) (by rw [card_image_of_injective _ hSi, cC])
  have tD := sp_top cs χ hM (sub D hg.subD) (ex D hg.exD) (by rw [card_image_of_injective _ hSi, cD])
  refine ⟨g * (gg ^ (-1 : ℤ))⁻¹, (C.image S, D.image S), Frames.mem_Lin.2 ⟨⟨sub C hg.subC, sub D hg.subD, ex C hg.exC, ex D hg.exD, ?_, tC.trans tD.symm⟩, tC⟩, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    have h1 := hg.lk x hx y hy
    rw [hS1, hS1]
    exact ⟨fun h => (hE y x).2 (h1.1 (by omega)), fun h => (hE x y).2 (h1.2 (by omega))⟩
  · rw [e1]; exact fc C hg.subC
  · rw [e2]; exact fc D hg.subD

open Classical in
/-- the linear pairs of the window `[p, p + L)` that are cut at none of `L, ..., L + p - 1` -/
noncomputable def FC (m : ℕ) (p : ℤ) : Finset (Finset (ℤ × V) × Finset (ℤ × V)) :=
  ((FF).Lin ⊤ p (p + per χ m)).filter fun z => ∀ j, 0 ≤ j → j < p → ¬ (FF).Cut (j + per χ m) z.1 z.2

include hV in
/-- **The count by the first cut.** For `m ≥ n` the number of the linked pairs of facets is `#W` times the number of the pairs (`p`, linear pair of the window `[p, p + L)` that is cut at none of `L, ..., L + p - 1`), `0 ≤ p < L`. -/
theorem first_count (hm : Fintype.card B ≤ m) : FUSSJ.numLinked cs χ m vt = Nat.card W * ∑ p ∈ Ico (0 : ℤ) (per χ m), (FC cs χ hM m p).card := by
  classical
  let _ := Fintype.ofFinite W
  have hp0 := per_pos cs χ m
  have e1 : Nat.card W * ∑ p ∈ Ico (0 : ℤ) (per χ m), (FC cs χ hM m p).card = ((Ico (0 : ℤ) (per χ m)).sigma fun p => (univ : Finset W) ×ˢ FC cs χ hM m p).card := by
    rw [card_sigma, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [card_product, card_univ, Nat.card_eq_fintype_card]
  have e0 : FUSSJ.numLinked cs χ m vt = (PP cs χ m vt).card := by
    unfold FUSSJ.numLinked PP; congr
  rw [e1, e0]
  symm
  have key : ∀ y ∈ (Ico (0 : ℤ) (per χ m)).sigma fun p => (univ : Finset W) ×ˢ FC cs χ hM m p,
      (0 ≤ y.1 ∧ y.1 < per χ m) ∧ y.2.2 ∈ (FF).Lin ⊤ y.1 (y.1 + per χ m) ∧ ∀ j, 0 ≤ j → j < y.1 → ¬ (FF).Cut (j + per χ m) y.2.2.1 y.2.2.2 := by
    rintro ⟨s, g, z⟩ hy
    rw [mem_sigma, mem_product, mem_Ico] at hy
    have h3 := mem_filter.1 hy.2.2
    exact ⟨hy.1, h3.1, h3.2⟩
  refine card_bij (fun y _ => (fac cs χ vt y.2.1 y.2.2.1, fac cs χ vt y.2.1 y.2.2.2)) ?_ ?_ ?_
  · intro y hy
    exact (mem_PP cs χ).2 (pr_of cs χ hM hV y.2.1 (key y hy).2.1)
  · have lt : ∀ y ∈ (Ico (0 : ℤ) (per χ m)).sigma fun p => (univ : Finset W) ×ˢ FC cs χ hM m p, ∀ y' ∈ (Ico (0 : ℤ) (per χ m)).sigma fun p => (univ : Finset W) ×ˢ FC cs χ hM m p,
        (fac cs χ vt y.2.1 y.2.2.1, fac cs χ vt y.2.1 y.2.2.2) = (fac cs χ vt y'.2.1 y'.2.2.1, fac cs χ vt y'.2.1 y'.2.2.2) → ¬ y.1 < y'.1 := by
      intro y hy y' hy' h hlt
      obtain ⟨a1, a2, a3⟩ := key y hy
      obtain ⟨b1, b2, b3⟩ := key y' hy'
      have hup : Rep cs χ hM m vt (y.1 + per χ m) (fac cs χ vt y.2.1 y.2.2.1) (fac cs χ vt y.2.1 y.2.2.2) := by
        refine slide cs χ hM hV (by omega) le_rfl a2 (fun a ha b hb h1 h2 => ?_) y.2.1
        have := ((mem_pl cs χ hM).1 ((Frames.mem_Lin.1 a2).1.subD hb)).1.2
        omega
      have q1 : fac cs χ vt y.2.1 y.2.2.1 = fac cs χ vt y'.2.1 y'.2.2.1 := congrArg Prod.fst h
      have q2 : fac cs χ vt y.2.1 y.2.2.2 = fac cs χ vt y'.2.1 y'.2.2.2 := congrArg Prod.snd h
      rw [q1, q2] at hup
      exact b3 y.1 a1.1 hlt (cut_of cs χ hM hV (by omega) (by omega) b2 hup)
    intro y hy y' hy' h
    have hs : y.1 = y'.1 := le_antisymm (not_lt.1 (lt y' hy' y hy h.symm)) (not_lt.1 (lt y hy y' hy' h))
    obtain ⟨-, a2, -⟩ := key y hy
    obtain ⟨-, b2, -⟩ := key y' hy'
    obtain ⟨s, g, C, D⟩ := y
    obtain ⟨s', g', C', D'⟩ := y'
    dsimp only at hs a2 b2 h
    subst hs
    have a := Frames.mem_Lin.1 a2; have b := Frames.mem_Lin.1 b2
    obtain ⟨rfl, rfl⟩ := fac_inj cs χ hM hV a.1.subC b.1.subC a.2 (congrArg Prod.fst h)
    obtain ⟨rfl, -⟩ := fac_inj cs χ hM hV a.1.subD b.1.subD (a.1.span ▸ a.2) (congrArg Prod.snd h)
    rfl
  · rintro ⟨A, A'⟩ hp
    have hp' := (mem_PP cs χ).1 hp
    have hnh : (Fintype.card B * χ.order : ℤ) < per χ m := by
      unfold per
      have : (Fintype.card B : ℤ) * χ.order ≤ (m : ℤ) * χ.order := by exact_mod_cast Nat.mul_le_mul_right _ hm
      linarith
    obtain ⟨s1, h2, h3, h4⟩ := ex_rep cs χ hM hV hp' (s0 := 0) le_rfl (by rw [zero_add]; exact hnh)
    have hne : ((Ico (0 : ℤ) (per χ m)).filter fun s => Rep cs χ hM m vt s A A').Nonempty := ⟨s1, mem_filter.2 ⟨mem_Ico.2 ⟨h2, by linarith⟩, h4⟩⟩
    obtain ⟨s, hs, hmin⟩ := exists_min_image _ (fun s : ℤ => s) hne
    obtain ⟨hs1, g, z, hz, rfl, rfl⟩ := mem_filter.1 hs
    rw [mem_Ico] at hs1
    refine ⟨⟨s, g, z⟩, ?_, rfl⟩
    rw [mem_sigma, mem_product]
    refine ⟨mem_Ico.2 hs1, mem_univ _, mem_filter.2 ⟨hz, fun j h5 h6 hc => ?_⟩⟩
    have h6' : j < s := h6
    have h7 := rep_back cs χ hM hV (slide cs χ hM hV (by omega) (by omega) hz hc g)
    have h8 := hmin j (mem_filter.2 ⟨mem_Ico.2 ⟨h5, by omega⟩, h7⟩)
    omega

end Geo
end CONECOUNT

namespace CONECOUNT
open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED FUSSFAN FUSSROOT Finset

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Geo
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)
local notation "ρ" => CoxeterSystem.geometricRepresentation
local notation "gg" => SGINST.cox cs χ

variable (hM : IsIrreducible M)
local notation "GG" => SGINST.gal cs χ hM
local notation "FF" => frm cs χ hM

/-- The length of a Coxeter element is the rank. -/
theorem len_cox {c : W} (hc : ∀ x, ρ cs c x = x → x = 0) : PRINTBR.reflLen cs c = Fintype.card B := by
  have h := JALL.carter_dim cs c
  have h0 : PRINTBR.fixSp cs c = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact hc x ((JALL.mem_fixSp' cs c x).mp hx)
  rw [h0, finrank_bot, add_zero] at h
  exact h

variable {c : W} (P : JALL.PlaceSys cs c) (f : {x : ℤ × B // FANPLACE.Pl χ x} ≃ P.X)

/-- The place `(t, F_t α_i)` of the Fuss complex that belongs to the place `(t, i)`. -/
noncomputable def th (x : P.X) : ℤ × V := ((f.symm x).1.1, SGINST.rt cs χ (f.symm x).1.1 (f.symm x).1.2)

theorem th_inj : Function.Injective (th cs χ P f) := by
  intro x y h
  have a1 : (f.symm x).1.1 = (f.symm y).1.1 := congrArg (fun z : ℤ × V => z.1) h
  have a2 : SGINST.rt cs χ (f.symm x).1.1 (f.symm x).1.2 = SGINST.rt cs χ (f.symm y).1.1 (f.symm y).1.2 := congrArg (fun z : ℤ × V => z.2) h
  have h1 : (f.symm x).1 = (f.symm y).1 := FANPLACE.place_eq cs χ a1 a2
  exact f.symm.injective (Subtype.ext h1)

theorem th_pl (x : P.X) : IsPl cs χ (th cs χ P f x) := ⟨(f.symm x).1.2, (f.symm x).2, rfl⟩

theorem th_surj {y : ℤ × V} (hy : IsPl cs χ y) : ∃ x, th cs χ P f x = y := by
  obtain ⟨i, h1, h2⟩ := hy
  refine ⟨f ⟨(y.1, i), h1⟩, ?_⟩
  unfold th
  rw [f.symm_apply_apply]
  exact Prod.ext rfl h2.symm

variable (hcc : c = χ.prod true * χ.prod false) (hc : ∀ x, ρ cs c x = x → x = 0)
variable (htm : ∀ x, P.tm (f x) = x.1.1) (hrt : ∀ x, P.rt (f x) = FANPLACE.dd χ x.1)

include htm in
theorem th_tm (x : P.X) : (th cs χ P f x).1 = P.tm x := by
  have := htm (f.symm x)
  rw [f.apply_symm_apply] at this
  exact this.symm

include hrt in
theorem th_rt (x : P.X) : P.rt x = ρ cs (χ.prod false) (th cs χ P f x).2 := by
  have := hrt (f.symm x)
  rw [f.apply_symm_apply, FANPLACE.dd_rt] at this
  exact this

include hcc hc hrt in
/-- **The two forms agree up to the factor 2.** -/
theorem E_bridge (x y : P.X) : (FF).E (th cs χ P f x).2 (th cs χ P f y).2 = 2 * P.E x y := by
  set a := (th cs χ P f x).2
  set b := (th cs χ P f y).2
  rw [frm_E]
  congr 1
  show M.geometricForm a (xv χ b) = M.geometricForm (JALL.kin cs c (P.rt x)) (P.rt y)
  have h1 := (JALL.kin_spec cs hc).1 (P.rt x)
  rw [th_rt cs χ P f hrt x, th_rt cs χ P f hrt y]
  rw [th_rt cs χ P f hrt x] at h1
  change JALL.kin cs c (ρ cs (χ.prod false) a) - ρ cs c (JALL.kin cs c (ρ cs (χ.prod false) a)) = ρ cs (χ.prod false) a at h1
  set k := JALL.kin cs c (ρ cs (χ.prod false) a)
  have hX : xv χ b - ρ cs c (xv χ b) = b := by rw [hcc]; exact (GG).X_sub b
  have h00 : χ.prod false * χ.prod false = 1 := HXT190.colour_prod_sq cs χ false
  have h11 : χ.prod true * χ.prod true = 1 := HXT190.colour_prod_sq cs χ true
  have hinv : c⁻¹ * χ.prod false = χ.prod false * c := by
    rw [hcc, mul_inv_rev, inv_eq_of_mul_eq_one_left h00, inv_eq_of_mul_eq_one_left h11, mul_assoc]
  have h2 : ρ cs c⁻¹ (ρ cs (χ.prod false) (xv χ b)) = ρ cs (χ.prod false) (ρ cs c (xv χ b)) := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, hinv]
  rw [← F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) a (xv χ b), ← h1, map_sub, LinearMap.sub_apply]
  have h3 : M.geometricForm (ρ cs c k) (ρ cs (χ.prod false) (xv χ b)) = M.geometricForm k (ρ cs c⁻¹ (ρ cs (χ.prod false) (xv χ b))) := by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs c⁻¹ (ρ cs c k), F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [h3, h2, ← map_sub, ← map_sub, hX]

include hcc hc hrt in
theorem E0 (x y : P.X) : (FF).E (th cs χ P f x).2 (th cs χ P f y).2 = 0 ↔ P.E x y = 0 := by
  rw [E_bridge cs χ hM P f hcc hc hrt]
  constructor <;> intro h <;> linarith

variable (hh : P.h = χ.order) (hsl : ∀ p : ℤ, P.IsSl {x | P.tm x < p})

include hcc hc htm hrt hh in
open Classical in
/-- **The number of the first-cut pairs at `p` is the count `Kg` of the cut system.** -/
theorem FC_card (m p : ℕ) : ((FC cs χ hM m p).card : ℝ) = (P.cutSys hc).Kg (P.slice hsl) (m * χ.order + 2) p (P.slice hsl p) c := by
  set L : ℕ := m * χ.order + 2 with hL
  have hper : per χ m = (L : ℤ) := by unfold per; rw [hL]; push_cast; ring
  let Θ : P.X → ℤ × V := th cs χ P f
  have hΘ : Function.Injective Θ := th_inj cs χ P f
  have hΘ1 : ∀ x, (Θ x).1 = P.tm x := th_tm cs χ P f htm
  have hΘE : ∀ x y, (FF).E (Θ x).2 (Θ y).2 = 0 ↔ P.E x y = 0 := E0 cs χ hM P f hcc hc hrt
  let Φ : Finset P.X × Finset P.X → Finset (ℤ × V) × Finset (ℤ × V) := fun z => (z.1.image Θ, z.2.image Θ)
  have hΦ : Function.Injective Φ := fun z w h => Prod.ext (Finset.image_injective hΘ (congrArg Prod.fst h)) (Finset.image_injective hΘ (congrArg Prod.snd h))
  have hn : PRINTBR.reflLen cs c = Fintype.card B := len_cox cs hc
  have hPe : ∀ y, JALL.Pe cs c y := fun y x hx => by rw [hc x hx, map_zero]
  have hLe : JALL.Le cs c c := by show PRINTBR.reflLen cs c + PRINTBR.reflLen cs (c⁻¹ * c) = _; rw [inv_mul_cancel, (JALL.isLen cs).one, add_zero]
  have sub : ∀ X : Finset P.X, X.image Θ ⊆ (FF).Pls (p : ℤ) (p + per χ m) ↔ ∀ x ∈ X, P.tm x < ((p + L : ℕ) : ℤ) ∧ ¬ P.tm x < (p : ℤ) := by
    intro X
    constructor
    · intro h x hx
      have h1 := ((mem_pl cs χ hM).1 (h (mem_image_of_mem Θ hx))).1
      rw [hΘ1, hper] at h1
      push_cast; exact ⟨h1.2, not_lt.2 h1.1⟩
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      have h1 := h x hx
      refine (mem_pl cs χ hM).2 ⟨?_, th_pl cs χ P f x⟩
      rw [hΘ1, hper]; push_cast at h1; exact ⟨not_lt.1 h1.2, h1.1⟩
  have ex : ∀ X : Finset P.X, (FF).Ex (X.image Θ) ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → P.tm x ≤ P.tm y → P.E x y = 0 := by
    intro X
    constructor
    · intro h x hx y hy hne hle
      exact (hΘE x y).1 (h _ (mem_image_of_mem Θ hx) _ (mem_image_of_mem Θ hy) (hΘ.ne hne) (by rw [hΘ1, hΘ1]; exact hle))
    · intro h a ha b hb hne hle
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      rw [hΘ1, hΘ1] at hle
      exact (hΘE x y).2 (h x hx y hy (fun e => hne (by rw [e])) hle)
  have cut : ∀ (z : Finset P.X × Finset P.X) (q : ℕ), (FF).Cut (q : ℤ) (Φ z).1 (Φ z).2 ↔ P.cutP (P.slice hsl q) z := by
    intro z q
    constructor
    · intro h a ha b hb h1 h2
      have h1' : P.tm a < (q : ℤ) := h1
      have h2' : ¬ P.tm b < (q : ℤ) := h2
      exact (hΘE a b).1 (h _ (mem_image_of_mem Θ ha) _ (mem_image_of_mem Θ hb) (by rw [hΘ1]; exact h1') (by rw [hΘ1]; exact not_lt.1 h2'))
    · intro h a ha b hb h1 h2
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      rw [hΘ1] at h1 h2
      exact (hΘE x y).2 (h x hx y hy h1 (not_lt.2 h2))
  have lin : ∀ z : Finset P.X × Finset P.X, Φ z ∈ (FF).Lin ⊤ (p : ℤ) (p + per χ m) ↔ z ∈ P.LinP (P.slice hsl p) (P.slice hsl (p + L)) c := by
    rintro ⟨C, D⟩
    rw [Frames.mem_Lin]
    constructor
    · rintro ⟨hg, hs⟩
      have c1 := card_top cs χ hM hg.subC hg.exC hs
      have c2 := card_top cs χ hM hg.subD hg.exD (hg.span ▸ hs)
      dsimp only [Φ] at c1 c2
      rw [card_image_of_injective _ hΘ] at c1 c2
      refine ⟨hLe, by rw [hn]; exact c1, by rw [hn]; exact c2, fun x hx => ?_, fun x hx => ?_, (ex C).1 hg.exC, (ex D).1 hg.exD, fun a ha b hb => ?_⟩
      · have := (sub C).1 hg.subC x hx; exact ⟨this.1, this.2, hPe _⟩
      · have := (sub D).1 hg.subD x hx; exact ⟨this.1, this.2, hPe _⟩
      · have := hg.lk _ (mem_image_of_mem Θ ha) _ (mem_image_of_mem Θ hb)
        rw [hΘ1, hΘ1, hΘE, hΘE, frm_h] at this
        rw [hh]; exact this
    · rintro ⟨-, c1, c2, s1, s2, e1, e2, lk⟩
      have sC : C.image Θ ⊆ (FF).Pls (p : ℤ) (p + per χ m) := (sub C).2 fun x hx => ⟨(s1 x hx).1, (s1 x hx).2.1⟩
      have sD : D.image Θ ⊆ (FF).Pls (p : ℤ) (p + per χ m) := (sub D).2 fun x hx => ⟨(s2 x hx).1, (s2 x hx).2.1⟩
      have tC := sp_top cs χ hM sC ((ex C).2 e1) (by rw [card_image_of_injective _ hΘ]; exact c1.trans hn)
      have tD := sp_top cs χ hM sD ((ex D).2 e2) (by rw [card_image_of_injective _ hΘ]; exact c2.trans hn)
      refine ⟨⟨sC, sD, (ex C).2 e1, (ex D).2 e2, ?_, tC.trans tD.symm⟩, tC⟩
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      have := lk x hx y hy
      rw [hh] at this
      rw [hΘ1, hΘ1, hΘE, hΘE, frm_h]; exact this
  have main : ((FC cs χ hM m p : Finset _) : Set (Finset (ℤ × V) × Finset (ℤ × V))) =
      Φ '' {z | z ∈ P.LinP (P.slice hsl p) (P.slice hsl (p + L)) c ∧ ∀ t ∈ (fun j => P.slice hsl (j + L)) '' Set.Iio p, ¬ P.cutP t z} := by
    ext w
    rw [mem_coe]
    unfold FC
    rw [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have hg := (Frames.mem_Lin.1 h1).1
      have lift : ∀ X : Finset (ℤ × V), X ⊆ (FF).Pls (p : ℤ) (p + per χ m) → ∃ Y : Finset P.X, Y.image Θ = X := by
        intro X hX
        refine ⟨X.preimage Θ hΘ.injOn, ?_⟩
        rw [image_preimage, filter_eq_self]
        intro y hy
        exact th_surj cs χ P f ((mem_pl cs χ hM).1 (hX hy)).2
      obtain ⟨C, hC⟩ := lift w.1 hg.subC
      obtain ⟨D, hD⟩ := lift w.2 hg.subD
      have hw : Φ (C, D) = w := Prod.ext hC hD
      refine ⟨(C, D), ⟨(lin _).1 (by rw [hw]; exact h1), ?_⟩, hw⟩
      rintro _ ⟨j, hj, rfl⟩ hcut
      refine h2 j (Int.natCast_nonneg _) (by exact_mod_cast hj) ?_
      have := (cut (C, D) (j + L)).2 hcut
      rw [hw] at this
      rw [hper]; push_cast at this; exact this
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      refine ⟨(lin z).2 h1, fun j hj1 hj2 hcut => ?_⟩
      lift j to ℕ using hj1
      refine h2 _ ⟨j, by exact_mod_cast hj2, rfl⟩ ((cut z (j + L)).1 ?_)
      rw [hper] at hcut; push_cast; exact hcut
  have := congrArg Set.ncard main
  rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _ hΦ] at this
  rw [this]
  rfl

end Geo

/-- **The number of the linked pairs of facets, from Proposition 15 at the one slice `s_0`.** -/
theorem count_of_lam (lam : JALL.TypeFn) (hlam : JALL.IsMult lam) : ∃ α ω : JALL.TypeFn, JALL.IsMult α ∧ JALL.IsMult ω ∧
    ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (_ : IsIrreducible M) (χ : Bicolouring cs),
      ∃ (l : List B) (hn : l.Nodup) (hmem : ∀ i, i ∈ l) (P : JALL.PlaceSys cs (cs.wordProd l)) (hsl : ∀ p : ℤ, P.IsSl {x | P.tm x < p}) (f : {x : ℤ × B // FANPLACE.Pl χ x} ≃ P.X),
        (cs.wordProd l = χ.prod true * χ.prod false ∧ P.h = χ.order ∧ (∀ x, P.tm (f x) = x.1.1) ∧ (∀ x, P.rt (f x) = FANPLACE.dd χ x.1)) ∧
        ((∀ u, PRINTBR.reflLen cs u + PRINTBR.reflLen cs (u⁻¹ * cs.wordProd l) = PRINTBR.reflLen cs (cs.wordProd l) →
          (P.cutSys (JALL.cox_fix cs ⟨hn, hmem⟩)).U (P.slice hsl 0) (P.shS (P.slice hsl 0)) u = JALL.onW cs lam u) →
        ∀ (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B), Fintype.card B ≤ m → Mdl cs χ m vt →
          (FUSSJ.numLinked cs χ m vt : ℝ) = Nat.card W * JALL.rpow (PRINTBR.reflLen cs) (JALL.onW cs lam) (m + 2 / (χ.order : ℝ)) (χ.prod true * χ.prod false) ∧
          (FUSSJ.numLinked cs χ m vt : ℝ) = Nat.card W * JALL.conv (PRINTBR.reflLen cs) (JALL.onW cs α) (JALL.npow (PRINTBR.reflLen cs) (JALL.onW cs ω) m) (χ.prod true * χ.prod false)) := by
  obtain ⟨α, ω, hα, hω, hmain⟩ := JALL.fan_count lam hlam
  refine ⟨α, ω, hα, hω, ?_⟩
  intro B W i1 i0 i2 i3 i4 M cs hM χ
  obtain ⟨l, hn, hmem, P, hsl, f, ⟨hcc, hh, htm, hrt⟩, hmain⟩ := hmain B W M cs hM χ
  refine ⟨l, hn, hmem, P, hsl, f, ⟨hcc, hh, htm, hrt⟩, fun hLam m vt hm hV => ?_⟩
  obtain ⟨h1, h2⟩ := hmain hLam m hm
  have hN : (FUSSJ.numLinked cs χ m vt : ℝ) = Nat.card W * ∑ p ∈ Finset.range (m * χ.order + 2),
      (P.cutSys (JALL.cox_fix cs ⟨hn, hmem⟩)).Kg (P.slice hsl) (m * χ.order + 2) p (P.slice hsl p) (cs.wordProd l) := by
    rw [first_count cs χ hM hV hm]
    push_cast
    congr 1
    have hper : per χ m = ((m * χ.order + 2 : ℕ) : ℤ) := by unfold per; push_cast; ring
    rw [hper]
    have hr : Ico (0 : ℤ) ((m * χ.order + 2 : ℕ) : ℤ) = (Finset.range (m * χ.order + 2)).map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩ := by
      ext x
      rw [mem_Ico, mem_map]
      constructor
      · rintro ⟨h3, h4⟩
        lift x to ℕ using h3
        exact ⟨x, mem_range.2 (by exact_mod_cast h4), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have := mem_range.1 hy
        exact ⟨Int.natCast_nonneg y, Int.ofNat_lt.2 this⟩
    rw [hr, sum_map]
    exact sum_congr rfl fun p _ => FC_card cs χ hM P f hcc (JALL.cox_fix cs ⟨hn, hmem⟩) htm hrt hh hsl m p
  rw [← hcc, hN]
  exact ⟨by rw [h1], by rw [h2]⟩

end CONECOUNT

/-! ## Part 3: the counts of pairs of sets of levelled vectors -/

namespace CONECOUNT
open Finset

section ZA
variable {V : Type*} (E : V → V → ℝ)

/-- The relation (12.1) of the source on the pairs (vector, level): `E(b, b') ≠ 0`, and the first level is smaller, or the levels are equal and `E(b, b') < 0`. -/
def RR (x y : V × ℕ) : Prop := E x.1 y.1 ≠ 0 ∧ (x.2 < y.2 ∨ x.2 = y.2 ∧ E x.1 y.1 < 0)

/-- No two members are related. -/
def NR (C : Finset (V × ℕ)) : Prop := ∀ x ∈ C, ∀ y ∈ C, ¬ RR E x y

/-- The pairs `(C, D)` of subsets of `A × {0, ..., k-1}` with `d` elements each and with no relation in `C × C`, `D × D`, `D × C` and `C[1] × D`; `(b, i)[1] = (b, i + 1)`. -/
def ZA (A : Set V) (k d : ℕ) : Set (Finset (V × ℕ) × Finset (V × ℕ)) :=
  {p | (p.1.card = d ∧ ∀ x ∈ p.1, x.1 ∈ A ∧ x.2 < k) ∧ (p.2.card = d ∧ ∀ x ∈ p.2, x.1 ∈ A ∧ x.2 < k) ∧ NR E p.1 ∧ NR E p.2 ∧
    ∀ a ∈ p.1, ∀ b ∈ p.2, ¬ RR E b a ∧ ¬ RR E (a.1, a.2 + 1) b}

/-- Their number. -/
noncomputable def za (A : Set V) (k d : ℕ) : ℝ := ((ZA E A k d).ncard : ℝ)

theorem ZA_fin {A : Set V} (hA : A.Finite) (k d : ℕ) : (ZA E A k d).Finite := by
  classical
  have h1 : (A ×ˢ (Set.Iio k)).Finite := hA.prod (Set.finite_Iio k)
  have h2 : {C : Finset (V × ℕ) | (C : Set (V × ℕ)) ⊆ A ×ˢ (Set.Iio k)}.Finite := by
    have := (h1.toFinset.powerset).finite_toSet
    refine this.subset fun C hC => ?_
    rw [mem_coe, mem_powerset]
    intro x hx
    exact h1.mem_toFinset.2 (hC hx)
  exact (h2.prod h2).subset fun p hp => ⟨fun x hx => hp.1.2 x hx, fun x hx => hp.2.1.2 x hx⟩

theorem za_zero (A : Set V) (k : ℕ) : za E A k 0 = 1 := by
  have : ZA E A k 0 = {(∅, ∅)} := by
    ext ⟨C, D⟩
    constructor
    · intro h
      exact Set.mem_singleton_iff.2 (Prod.ext (card_eq_zero.1 h.1.1) (card_eq_zero.1 h.2.1.1))
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h)
      simp [ZA, NR]
  unfold za
  rw [this, Set.ncard_singleton, Nat.cast_one]

variable {E}
variable {V' : Type*} {E' : V' → V' → ℝ}

open Classical in
theorem za_le {A : Set V} {A' : Set V'} (hA' : A'.Finite) (θ : V → V') (ψ : V' → V) (h1 : ∀ a ∈ A, θ a ∈ A') (h2 : ∀ a ∈ A, ψ (θ a) = a)
    (hE : ∀ a ∈ A, ∀ b ∈ A, E' (θ a) (θ b) = E a b) (k d : ℕ) : (ZA E A k d).ncard ≤ (ZA E' A' k d).ncard := by
  let f : V × ℕ → V' × ℕ := fun x => (θ x.1, x.2)
  let g : V' × ℕ → V × ℕ := fun x => (ψ x.1, x.2)
  have hgf : ∀ C : Finset (V × ℕ), (∀ x ∈ C, x.1 ∈ A ∧ x.2 < k) → (C.image f).image g = C := by
    intro C hC
    rw [image_image]
    calc C.image (g ∘ f) = C.image id := image_congr fun x hx => Prod.ext (h2 x.1 (hC x hx).1) rfl
      _ = C := image_id
  have hin : ∀ C : Finset (V × ℕ), (∀ x ∈ C, x.1 ∈ A ∧ x.2 < k) → Set.InjOn f C := by
    intro C hC x hx y hy hxy
    have e1 : θ x.1 = θ y.1 := congrArg (fun z : V' × ℕ => z.1) hxy
    have e2 : x.2 = y.2 := congrArg (fun z : V' × ℕ => z.2) hxy
    exact Prod.ext (by rw [← h2 x.1 (hC x hx).1, e1, h2 y.1 (hC y hy).1]) e2
  have hR : ∀ x y : V × ℕ, x.1 ∈ A → y.1 ∈ A → (RR E' (f x) (f y) ↔ RR E x y) := by
    intro x y hx hy
    show (E' (θ x.1) (θ y.1) ≠ 0 ∧ (x.2 < y.2 ∨ x.2 = y.2 ∧ E' (θ x.1) (θ y.1) < 0)) ↔ _
    rw [hE _ hx _ hy]; rfl
  refine Set.ncard_le_ncard_of_injOn (fun p => (p.1.image f, p.2.image f)) ?_ ?_ (ZA_fin E' hA' k d)
  · rintro ⟨C, D⟩ ⟨⟨c1, c2⟩, ⟨d1, d2⟩, nC, nD, l⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (card_image_of_injOn (hin C c2)).trans c1
    · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact ⟨h1 _ (c2 x hx).1, (c2 x hx).2⟩
    · exact (card_image_of_injOn (hin D d2)).trans d1
    · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact ⟨h1 _ (d2 x hx).1, (d2 x hx).2⟩
    · intro a ha b hb; obtain ⟨x, hx, rfl⟩ := mem_image.1 ha; obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      rw [hR x y (c2 x hx).1 (c2 y hy).1]; exact nC x hx y hy
    · intro a ha b hb; obtain ⟨x, hx, rfl⟩ := mem_image.1 ha; obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      rw [hR x y (d2 x hx).1 (d2 y hy).1]; exact nD x hx y hy
    · intro a ha b hb; obtain ⟨x, hx, rfl⟩ := mem_image.1 ha; obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      have := l x hx y hy
      rw [hR y x (d2 y hy).1 (c2 x hx).1]
      refine ⟨this.1, ?_⟩
      have h3 := hR (x.1, x.2 + 1) y (c2 x hx).1 (d2 y hy).1
      exact fun h => this.2 (h3.1 h)
  · rintro ⟨C, D⟩ hp ⟨C', D'⟩ hp' h
    have e1 : C.image f = C'.image f := congrArg Prod.fst h
    have e2 : D.image f = D'.image f := congrArg Prod.snd h
    have a1 := hgf C hp.1.2; have a2 := hgf C' hp'.1.2
    have a3 := hgf D hp.2.1.2; have a4 := hgf D' hp'.2.1.2
    rw [e1, a2] at a1; rw [e2, a4] at a3
    exact Prod.ext a1.symm a3.symm

/-- **Transport of the counts** along a bijection of the vectors that keeps `E`. -/
theorem za_congr {A : Set V} {A' : Set V'} (hA : A.Finite) (θ : V → V') (hi : Set.InjOn θ A) (him : θ '' A = A')
    (hE : ∀ a ∈ A, ∀ b ∈ A, E' (θ a) (θ b) = E a b) (k d : ℕ) : za E A k d = za E' A' k d := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have hA' : A' = ∅ := by rw [← him, Set.image_empty]
    subst hA'
    unfold za
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have := (za_zero E ∅ k).trans (za_zero E' ∅ k).symm
      exact this
    · have e1 : ZA E (∅ : Set V) k d = ∅ := Set.eq_empty_of_forall_notMem fun p hp => by
        obtain ⟨x, hx⟩ := card_pos.1 (by rw [hp.1.1]; exact hd)
        exact (hp.1.2 x hx).1
      have e2 : ZA E' (∅ : Set V') k d = ∅ := Set.eq_empty_of_forall_notMem fun p hp => by
        obtain ⟨x, hx⟩ := card_pos.1 (by rw [hp.1.1]; exact hd)
        exact (hp.1.2 x hx).1
      rw [e1, e2, Set.ncard_empty, Set.ncard_empty]
  have : Nonempty V := ⟨hne.some⟩
  have hA' : A'.Finite := him ▸ hA.image θ
  let ψ := Function.invFunOn θ A
  have h2 : ∀ a ∈ A, ψ (θ a) = a := fun a ha => hi.leftInvOn_invFunOn ha
  have h3 : ∀ b ∈ A', ψ b ∈ A ∧ θ (ψ b) = b := by
    rintro b hb
    rw [← him] at hb
    exact ⟨Function.invFunOn_mem hb, Function.invFunOn_eq hb⟩
  unfold za
  exact_mod_cast le_antisymm (za_le hA' θ ψ (fun a ha => him ▸ ⟨a, ha, rfl⟩) h2 hE k d)
    (za_le hA ψ θ (fun b hb => (h3 b hb).1) (fun b hb => (h3 b hb).2) (fun a ha b hb => by
      rw [← hE _ (h3 a ha).1 _ (h3 b hb).1, (h3 a ha).2, (h3 b hb).2]) k d)

open Classical in
/-- **The counts of an orthogonal union** multiply, if a set without relations in the part `i` has at most `d_i` elements. -/
theorem za_union {A1 A2 : Set V} (hdis : ∀ a ∈ A1, a ∉ A2) (h12 : ∀ a ∈ A1, ∀ b ∈ A2, E a b = 0 ∧ E b a = 0) {d1 d2 k : ℕ}
    (b1 : ∀ C : Finset (V × ℕ), (∀ x ∈ C, x.1 ∈ A1) → NR E C → C.card ≤ d1) (b2 : ∀ C : Finset (V × ℕ), (∀ x ∈ C, x.1 ∈ A2) → NR E C → C.card ≤ d2) :
    za E (A1 ∪ A2) k (d1 + d2) = za E A1 k d1 * za E A2 k d2 := by
  let U : (Finset (V × ℕ) × Finset (V × ℕ)) × (Finset (V × ℕ) × Finset (V × ℕ)) → Finset (V × ℕ) × Finset (V × ℕ) := fun q => (q.1.1 ∪ q.2.1, q.1.2 ∪ q.2.2)
  have nr12 : ∀ x y : V × ℕ, x.1 ∈ A1 → y.1 ∈ A2 → ¬ RR E x y ∧ ¬ RR E y x := fun x y hx hy =>
    ⟨fun h => h.1 (h12 _ hx _ hy).1, fun h => h.1 (h12 _ hx _ hy).2⟩
  have fil : ∀ C D : Finset (V × ℕ), (∀ x ∈ C, x.1 ∈ A1) → (∀ x ∈ D, x.1 ∈ A2) → (C ∪ D).filter (fun x => x.1 ∈ A1) = C ∧ (C ∪ D).filter (fun x => x.1 ∉ A1) = D := by
    intro C D hC hD
    constructor
    · ext x; rw [mem_filter, mem_union]
      exact ⟨fun h => h.1.resolve_right fun h' => hdis _ h.2 (hD x h'), fun h => ⟨Or.inl h, hC x h⟩⟩
    · ext x; rw [mem_filter, mem_union]
      exact ⟨fun h => h.1.resolve_left fun h' => h.2 (hC x h'), fun h => ⟨Or.inr h, fun h' => hdis _ h' (hD x h)⟩⟩
  have hinj : Set.InjOn U (ZA E A1 k d1 ×ˢ ZA E A2 k d2) := by
    rintro ⟨⟨C1, D1⟩, ⟨C2, D2⟩⟩ ⟨h1, h2⟩ ⟨⟨C1', D1'⟩, ⟨C2', D2'⟩⟩ ⟨h1', h2'⟩ h
    have e1 : C1 ∪ C2 = C1' ∪ C2' := congrArg Prod.fst h
    have e2 : D1 ∪ D2 = D1' ∪ D2' := congrArg Prod.snd h
    obtain ⟨a1, a2⟩ := fil C1 C2 (fun x hx => (h1.1.2 x hx).1) (fun x hx => (h2.1.2 x hx).1)
    obtain ⟨a3, a4⟩ := fil C1' C2' (fun x hx => (h1'.1.2 x hx).1) (fun x hx => (h2'.1.2 x hx).1)
    obtain ⟨a5, a6⟩ := fil D1 D2 (fun x hx => (h1.2.1.2 x hx).1) (fun x hx => (h2.2.1.2 x hx).1)
    obtain ⟨a7, a8⟩ := fil D1' D2' (fun x hx => (h1'.2.1.2 x hx).1) (fun x hx => (h2'.2.1.2 x hx).1)
    rw [e1, a3] at a1; rw [e1, a4] at a2; rw [e2, a7] at a5; rw [e2, a8] at a6
    subst a1; subst a2; subst a5; subst a6; rfl
  have himg : U '' (ZA E A1 k d1 ×ˢ ZA E A2 k d2) = ZA E (A1 ∪ A2) k (d1 + d2) := by
    ext ⟨C, D⟩
    constructor
    · rintro ⟨⟨⟨C1, D1⟩, ⟨C2, D2⟩⟩, ⟨h1, h2⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have dj : ∀ X Y : Finset (V × ℕ), (∀ x ∈ X, x.1 ∈ A1 ∧ x.2 < k) → (∀ x ∈ Y, x.1 ∈ A2 ∧ x.2 < k) → Disjoint X Y := fun X Y hX hY =>
        disjoint_left.2 fun x hx hy => hdis _ (hX x hx).1 (hY x hy).1
      have nr : ∀ X Y : Finset (V × ℕ), (∀ x ∈ X, x.1 ∈ A1 ∧ x.2 < k) → (∀ x ∈ Y, x.1 ∈ A2 ∧ x.2 < k) → NR E X → NR E Y → NR E (X ∪ Y) := by
        intro X Y hX hY nX nY x hx y hy
        rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
        · exact nX x hx y hy
        · exact (nr12 x y (hX x hx).1 (hY y hy).1).1
        · exact (nr12 y x (hX y hy).1 (hY x hx).1).2
        · exact nY x hx y hy
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, nr _ _ h1.1.2 h2.1.2 h1.2.2.1 h2.2.2.1, nr _ _ h1.2.1.2 h2.2.1.2 h1.2.2.2.1 h2.2.2.2.1, ?_⟩
      · exact (card_union_of_disjoint (dj _ _ h1.1.2 h2.1.2)).trans (by rw [show C1.card = d1 from h1.1.1, show C2.card = d2 from h2.1.1])
      · intro x hx
        rcases mem_union.1 hx with hx | hx
        · exact ⟨Or.inl (h1.1.2 x hx).1, (h1.1.2 x hx).2⟩
        · exact ⟨Or.inr (h2.1.2 x hx).1, (h2.1.2 x hx).2⟩
      · exact (card_union_of_disjoint (dj _ _ h1.2.1.2 h2.2.1.2)).trans (by rw [show D1.card = d1 from h1.2.1.1, show D2.card = d2 from h2.2.1.1])
      · intro x hx
        rcases mem_union.1 hx with hx | hx
        · exact ⟨Or.inl (h1.2.1.2 x hx).1, (h1.2.1.2 x hx).2⟩
        · exact ⟨Or.inr (h2.2.1.2 x hx).1, (h2.2.1.2 x hx).2⟩
      · intro a ha b hb
        rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
        · exact h1.2.2.2.2 a ha b hb
        · exact ⟨(nr12 a b (h1.1.2 a ha).1 (h2.2.1.2 b hb).1).2, (nr12 (a.1, a.2 + 1) b (h1.1.2 a ha).1 (h2.2.1.2 b hb).1).1⟩
        · exact ⟨(nr12 b a (h1.2.1.2 b hb).1 (h2.1.2 a ha).1).1, (nr12 b (a.1, a.2 + 1) (h1.2.1.2 b hb).1 (h2.1.2 a ha).1).2⟩
        · exact h2.2.2.2.2 a ha b hb
    · rintro ⟨⟨c1, c2⟩, ⟨d1', d2'⟩, nC, nD, l⟩
      have sub : ∀ (X : Finset (V × ℕ)) (q : V × ℕ → Prop) [DecidablePred q], NR E X → NR E (X.filter q) := fun X q _ h x hx y hy => h x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
      have crd : ∀ X : Finset (V × ℕ), X.card = d1 + d2 → (∀ x ∈ X, x.1 ∈ A1 ∪ A2 ∧ x.2 < k) → NR E X →
          (X.filter fun x => x.1 ∈ A1).card = d1 ∧ (X.filter fun x => x.1 ∉ A1).card = d2 := by
        intro X hX hX2 hn
        have h1 := b1 (X.filter fun x => x.1 ∈ A1) (fun x hx => (mem_filter.1 hx).2) (sub X _ hn)
        have h2 := b2 (X.filter fun x => x.1 ∉ A1) (fun x hx => ((hX2 x (mem_filter.1 hx).1).1).resolve_left (mem_filter.1 hx).2) (sub X _ hn)
        have h3 := card_filter_add_card_filter_not (s := X) (fun x : V × ℕ => x.1 ∈ A1)
        omega
      dsimp only at c1 c2 d1' d2' nC nD l
      obtain ⟨k1, k2⟩ := crd C c1 c2 nC
      obtain ⟨k3, k4⟩ := crd D d1' d2' nD
      refine ⟨((C.filter fun x => x.1 ∈ A1, D.filter fun x => x.1 ∈ A1), (C.filter fun x => x.1 ∉ A1, D.filter fun x => x.1 ∉ A1)), ⟨?_, ?_⟩, ?_⟩
      · exact ⟨⟨k1, fun x hx => ⟨(mem_filter.1 hx).2, (c2 x (mem_filter.1 hx).1).2⟩⟩, ⟨k3, fun x hx => ⟨(mem_filter.1 hx).2, (d2' x (mem_filter.1 hx).1).2⟩⟩,
          sub C _ nC, sub D _ nD, fun a ha b hb => l a (mem_filter.1 ha).1 b (mem_filter.1 hb).1⟩
      · exact ⟨⟨k2, fun x hx => ⟨((c2 x (mem_filter.1 hx).1).1).resolve_left (mem_filter.1 hx).2, (c2 x (mem_filter.1 hx).1).2⟩⟩,
          ⟨k4, fun x hx => ⟨((d2' x (mem_filter.1 hx).1).1).resolve_left (mem_filter.1 hx).2, (d2' x (mem_filter.1 hx).1).2⟩⟩,
          sub C _ nC, sub D _ nD, fun a ha b hb => l a (mem_filter.1 ha).1 b (mem_filter.1 hb).1⟩
      · exact Prod.ext (filter_union_filter_not_eq _ C) (filter_union_filter_not_eq _ D)
  unfold za
  rw [← himg, hinj.ncard_image, Set.ncard_prod, Nat.cast_mul]

end ZA
end CONECOUNT

/-! ## Part 4: the form `E_c` on the root space, the counts `zc`, and their transport along embeddings -/

namespace CONECOUNT
open JALL PRINTBR

section EF
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "ℓ" => PRINTBR.reflLen cs

/-- `c` has no fixed vector but `0`. -/
abbrev NF (c : W) : Prop := ∀ x, F16.CoxeterSystem.geometricRepresentation cs c x = x → x = 0

/-- The form `E_c(x, y) = ((1 - c)⁻¹ x, y)`. -/
noncomputable def Ec (c : W) (x y : B →₀ ℝ) : ℝ := Ek M (kin cs c) x y

variable {cs}

theorem Ec_add {c : W} (hc : NF cs c) (x y : B →₀ ℝ) : Ec cs c x y + Ec cs c y x = Bf x y := by
  have hz := (kin_spec cs hc).1 x
  have hz' := (kin_spec cs hc).1 y
  unfold Ec Ek
  set z := kin cs c x
  set z' := kin cs c y
  have h1 := F16.Glue.geometricForm_geometricRepresentation cs c z z'
  have h2 := form_symm (M := M) z' z
  have h3 := form_symm (M := M) z' (σ c z)
  rw [← hz, ← hz']
  simp only [map_sub, LinearMap.sub_apply]
  rw [h1, h2, h3]; ring

theorem Ec_self {c : W} (hc : NF cs c) {b : B →₀ ℝ} (hb : b ∈ F16.roots cs) : Ec cs c b b = 1 / 2 := by
  have := Ec_add hc b b
  rw [root_norm cs hb] at this; linarith

theorem Ec_conj {c : W} (hc : NF cs c) (w : W) (x y : B →₀ ℝ) : Ec cs (w * c * w⁻¹) (σ w x) (σ w y) = Ec cs c x y := by
  have hc' : NF cs (w * c * w⁻¹) := fun x hx => by
    have h1 : σ c (σ w⁻¹ x) = σ w⁻¹ x := by
      have := congrArg (σ w⁻¹) hx
      rw [← F16.Glue.geometricRepresentation_mul_apply] at this ⊢
      rwa [show w⁻¹ * (w * c * w⁻¹) = c * w⁻¹ by group] at this
    have h2 := hc _ h1
    have := congrArg (σ w) h2
    rwa [F16.Glue.geometricRepresentation_apply_inv_apply, map_zero] at this
  have hz := (kin_spec cs hc).1 x
  have h1 := (kin_spec cs hc').2 (σ w (kin cs c x))
  unfold Ec Ek
  have h2 : σ (w * c * w⁻¹) (σ w (kin cs c x)) = σ w (σ c (kin cs c x)) := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]; congr 2; group
  rw [h2, ← map_sub, hz] at h1
  rw [h1, F16.Glue.geometricForm_geometricRepresentation]

theorem NF_conj {c : W} (hc : NF cs c) (w : W) : NF cs (w * c * w⁻¹) := fun x hx => by
  have h1 : σ c (σ w⁻¹ x) = σ w⁻¹ x := by
    have := congrArg (σ w⁻¹) hx
    rw [← F16.Glue.geometricRepresentation_mul_apply] at this ⊢
    rwa [show w⁻¹ * (w * c * w⁻¹) = c * w⁻¹ by group] at this
  have h2 := hc _ h1
  have := congrArg (σ w) h2
  rwa [F16.Glue.geometricRepresentation_apply_inv_apply, map_zero] at this

theorem Pe_mono {u z : W} (h : Le cs u z) {y : B →₀ ℝ} (hy : Pe cs u y) : Pe cs z y := fun x hx => hy x ((le_fix cs h x).1 hx).1

theorem Pe_top {c : W} (hc : NF cs c) (y : B →₀ ℝ) : Pe cs c y := fun x hx => by rw [hc x hx, map_zero]

theorem Pe_conj (w u : W) (y : B →₀ ℝ) : Pe cs (w * u * w⁻¹) (σ w y) ↔ Pe cs u y := by
  constructor
  · intro h x hx
    rw [← F16.Glue.geometricForm_geometricRepresentation cs w]
    refine h _ ?_
    rw [← F16.Glue.geometricRepresentation_mul_apply, show w * u * w⁻¹ * w = w * u by group, F16.Glue.geometricRepresentation_mul_apply, hx]
  · intro h x hx
    have h1 : σ u (σ w⁻¹ x) = σ w⁻¹ x := by
      have := congrArg (σ w⁻¹) hx
      rw [← F16.Glue.geometricRepresentation_mul_apply] at this ⊢
      rwa [show w⁻¹ * (w * u * w⁻¹) = u * w⁻¹ by group] at this
    have h2 := h _ h1
    rwa [← F16.Glue.geometricForm_geometricRepresentation cs w, F16.Glue.geometricRepresentation_apply_inv_apply] at h2

theorem Le_conj (w : W) {u z : W} : Le cs (w * u * w⁻¹) (w * z * w⁻¹) ↔ Le cs u z := by
  unfold Le
  rw [show (w * u * w⁻¹)⁻¹ * (w * z * w⁻¹) = w * (u⁻¹ * z) * w⁻¹ by group, lenCls cs, lenCls cs, lenCls cs]

variable (cs)

/-- The positive roots in `V_u`. -/
def Ap (u : W) : Set (B →₀ ℝ) := {b | b ∈ F16.positiveRoots cs ∧ Pe cs u b}

/-- `z_k(u)`: the number of the pairs of `k` levels over `u`, for the form of `c` and the positive roots of the system. -/
noncomputable def zc (c : W) (k : ℕ) (u : W) : ℝ := za (Ec cs c) (Ap cs u) k (ℓ u)

theorem Ap_fin (u : W) : (Ap cs u).Finite := (roots_fin cs).subset fun _ h => h.1.1

theorem zc_one (c : W) (k : ℕ) : zc cs c k 1 = 1 := by
  unfold zc
  rw [(isLen cs).one, za_zero]

section Tr
variable {cs}
variable {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'} {ι : B' → B} {φ : W' →* W} (E : CEmb cs' cs ι φ)
include E

theorem Ec_emb {c' : W'} {t c : W} (hc : NF cs c) (hc' : NF cs' c') (hu : Le cs (t * φ c' * t⁻¹) c) (a b : B' →₀ ℝ) :
    Ec cs c (σ t (lm ι a)) (σ t (lm ι b)) = Ec cs' c' a b := by
  set u := t * φ c' * t⁻¹ with hudef
  have key : ∀ a : B' →₀ ℝ, σ t (lm ι a) = σ t (lm ι (kin cs' c' a)) - σ u (σ t (lm ι (kin cs' c' a))) := by
    intro a
    have h1 : σ u (σ t (lm ι (kin cs' c' a))) = σ t (lm ι (F16.CoxeterSystem.geometricRepresentation cs' c' (kin cs' c' a))) := by
      rw [← E.act, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]
      congr 2; rw [hudef]; group
    rw [h1, ← map_sub, ← map_sub, (kin_spec cs' hc').1 a]
  have hP : ∀ a : B' →₀ ℝ, Pe cs u (σ t (lm ι a)) := fun a => by rw [key a]; exact Pe_sub cs u _
  unfold Ec Ek
  set x := σ t (lm ι a)
  set y := σ t (lm ι (kin cs' c' a)) with hy
  set g := kin cs c x
  have hg := (kin_spec cs hc).1 x
  have h2 := k_fix cs (kin cs c) (kin_spec cs hc).1 hu (hP a)
  have h3 : σ c g = σ u g := by
    conv_lhs => rw [show c = u * (u⁻¹ * c) by group, F16.Glue.geometricRepresentation_mul_apply, h2]
  change g - σ c g = x at hg
  have ka : x = y - σ u y := key a
  rw [h3, ka] at hg
  have h4 : σ u (g - y) = g - y := by
    rw [map_sub]
    have : g - σ u g = y - σ u y := hg
    exact (sub_eq_sub_iff_sub_eq_sub.1 this).symm
  have h5 := hP b _ h4
  rw [map_sub, form_symm, form_symm (M := M) _ y, sub_eq_zero] at h5
  show Bf g _ = _
  rw [h5, hy, F16.Glue.geometricForm_geometricRepresentation, E.form]

/-- **Transport of the counts**: `u = t φ(c') t⁻¹ ≤ c`, and `t⁻¹` keeps the signs of the roots in `V_u`. -/
theorem zc_emb {c' : W'} {t c : W} (hc : NF cs c) (hc' : NF cs' c') (hu : Le cs (t * φ c' * t⁻¹) c)
    (hs : ∀ β ∈ F16.roots cs, Pe cs (t * φ c' * t⁻¹) β → (β ∈ F16.positiveRoots cs ↔ σ t⁻¹ β ∈ F16.positiveRoots cs)) {v' : W'} (hv : Le cs' v' c') :
    Set.InjOn (fun b => σ t (lm ι b)) (Ap cs' v') ∧ (fun b => σ t (lm ι b)) '' Ap cs' v' = Ap cs (t * φ v' * t⁻¹) := by
  classical
  have hinj : Function.Injective fun b : B' →₀ ℝ => σ t (lm ι b) := fun a b h => E.lm_inj (F16.Glue.geometricRepresentation_apply_injective cs t h)
  refine ⟨hinj.injOn, ?_⟩
  have hvc : Le cs (t * φ v' * t⁻¹) (t * φ c' * t⁻¹) := by
    rw [Le_conj]; unfold Le; rw [← map_inv, ← map_mul, E.len, E.len, E.len]; exact hv
  have nn : ∀ b : B' →₀ ℝ, F16.IsNonneg (lm ι b) ↔ F16.IsNonneg b := by
    intro b
    unfold lm
    constructor
    · intro h i
      have := h (ι i)
      rwa [Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply_of_injective E.inj] at this
    · intro h i
      rw [Finsupp.lmapDomain_apply]
      by_cases hi : i ∈ Set.range ι
      · obtain ⟨j, rfl⟩ := hi
        rw [Finsupp.mapDomain_apply_of_injective E.inj]; exact h j
      · rw [Finsupp.mapDomain_notin_range _ _ hi]
  ext β
  constructor
  · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩
    have r1 : lm ι b ∈ F16.roots cs := E.root ⟨b, hb1.1⟩
    have r2 : σ t (lm ι b) ∈ F16.roots cs := F16.Glue.geometricRepresentation_mem_roots cs t r1
    have h1 : Pe cs (φ v') (lm ι b) := (mem_Ph cs (b := E.rt ⟨b, hb1.1⟩)).1 ((E.mem_rt v' ⟨b, hb1.1⟩).2 ((mem_Ph cs').2 hb2))
    have h2 : Pe cs (t * φ v' * t⁻¹) (σ t (lm ι b)) := (Pe_conj t _ _).2 h1
    refine ⟨(hs _ r2 (Pe_mono hvc h2)).2 ?_, h2⟩
    rw [F16.Glue.geometricRepresentation_inv_apply_apply]
    exact ⟨r1, (nn b).2 hb1.2⟩
  · rintro ⟨h1, h2⟩
    have h3 := (hs β h1.1 (Pe_mono hvc h2)).1 h1
    have h4 : Pe cs (φ v') (σ t⁻¹ β) := by
      rw [← Pe_conj t, F16.Glue.geometricRepresentation_apply_inv_apply]; exact h2
    have h5 : (⟨σ t⁻¹ β, h3.1⟩ : Rt cs) ∈ Ph cs (φ v') := (mem_Ph cs).2 h4
    rw [E.Ph_img, Finset.mem_image] at h5
    obtain ⟨b, hb, hb'⟩ := h5
    have h6 : lm ι b.1 = σ t⁻¹ β := congrArg Subtype.val hb'
    refine ⟨b.1, ⟨⟨b.2, (nn b.1).1 (h6 ▸ h3.2)⟩, (mem_Ph cs').1 hb⟩, ?_⟩
    show σ t (lm ι b.1) = β
    rw [h6, F16.Glue.geometricRepresentation_apply_inv_apply]

theorem zc_tr {c' : W'} {t c : W} (hc : NF cs c) (hc' : NF cs' c') (hu : Le cs (t * φ c' * t⁻¹) c)
    (hs : ∀ β ∈ F16.roots cs, Pe cs (t * φ c' * t⁻¹) β → (β ∈ F16.positiveRoots cs ↔ σ t⁻¹ β ∈ F16.positiveRoots cs)) {v' : W'} (hv : Le cs' v' c') (k : ℕ) :
    zc cs c k (t * φ v' * t⁻¹) = zc cs' c' k v' := by
  obtain ⟨h1, h2⟩ := zc_emb E hc hc' hu hs hv
  unfold zc
  rw [lenCls cs, E.len]
  exact (za_congr (Ap_fin cs' v') _ h1 h2 (fun a _ b _ => Ec_emb E hc hc' hu a b) k _).symm

end Tr

/-- **The bound** at `u`: a set of levelled positive roots in `V_u` without relations has at most `ℓ(u)` elements. -/
def Ib (c u : W) : Prop := ∀ C : Finset ((B →₀ ℝ) × ℕ), (∀ x ∈ C, x.1 ∈ Ap cs u) → NR (Ec cs c) C → C.card ≤ ℓ u

/-- **The recursion** at `u`: `z_(k+1)(u) = (z_k * Λ)(u)` for `k ≥ ℓ(u)`, with `Λ(v) = lam(type of v)`. -/
def Tb [Fintype W] [DecidableEq W] (lam : TypeFn) (c u : W) : Prop := ∀ k, ℓ u ≤ k → zc cs c (k + 1) u = conv ℓ (zc cs c k) (onW cs lam) u

section Tr2
variable {cs}
variable {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'} {ι : B' → B} {φ : W' →* W} (E : CEmb cs' cs ι φ)
include E

theorem Ib_tr {c' : W'} {t c : W} (hc : NF cs c) (hc' : NF cs' c') (hu : Le cs (t * φ c' * t⁻¹) c)
    (hs : ∀ β ∈ F16.roots cs, Pe cs (t * φ c' * t⁻¹) β → (β ∈ F16.positiveRoots cs ↔ σ t⁻¹ β ∈ F16.positiveRoots cs)) (h : Ib cs' c' c') :
    Ib cs c (t * φ c' * t⁻¹) := by
  classical
  intro C hC hn
  have hle : Le cs' c' c' := one_NC cs' c'
  obtain ⟨h1, h2⟩ := zc_emb E hc hc' hu hs hle
  let f : (B' →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ := fun x => (σ t (lm ι x.1), x.2)
  have hf : Function.Injective f := fun x y h => Prod.ext (E.lm_inj (F16.Glue.geometricRepresentation_apply_injective cs t (congrArg (fun z : (B →₀ ℝ) × ℕ => z.1) h)))
    (congrArg (fun z : (B →₀ ℝ) × ℕ => z.2) h)
  have hCf : (C.preimage f hf.injOn).image f = C := by
    rw [Finset.image_preimage, Finset.filter_eq_self]
    intro x hx
    have := hC x hx
    rw [← h2] at this
    obtain ⟨b, -, hb⟩ := this
    exact ⟨(b, x.2), Prod.ext hb rfl⟩
  have hcard : (C.preimage f hf.injOn).card = C.card := by
    conv_rhs => rw [← hCf, Finset.card_image_of_injective _ hf]
  rw [← hcard, lenCls cs, E.len]
  refine h _ (fun x hx => ?_) fun x hx y hy hR => ?_
  · have := hC _ (Finset.mem_preimage.1 hx)
    rw [← h2] at this
    obtain ⟨b, hb, hb'⟩ := this
    have : b = x.1 := E.lm_inj (F16.Glue.geometricRepresentation_apply_injective cs t hb')
    exact this ▸ hb
  · refine hn _ (Finset.mem_preimage.1 hx) _ (Finset.mem_preimage.1 hy) ?_
    unfold RR at hR ⊢
    show Ec cs c (σ t (lm ι x.1)) (σ t (lm ι y.1)) ≠ 0 ∧ (x.2 < y.2 ∨ x.2 = y.2 ∧ Ec cs c (σ t (lm ι x.1)) (σ t (lm ι y.1)) < 0)
    rw [Ec_emb E hc hc' hu]; exact hR

theorem Tb_tr [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] {lam : TypeFn} (hlam : IsMult lam) {c' : W'} {t c : W} (hc : NF cs c) (hc' : NF cs' c')
    (hu : Le cs (t * φ c' * t⁻¹) c)
    (hs : ∀ β ∈ F16.roots cs, Pe cs (t * φ c' * t⁻¹) β → (β ∈ F16.positiveRoots cs ↔ σ t⁻¹ β ∈ F16.positiveRoots cs)) (h : Tb cs' lam c' c') :
    Tb cs lam c (t * φ c' * t⁻¹) := by
  intro k hk
  rw [lenCls cs, E.len] at hk
  have hle : Le cs' c' c' := one_NC cs' c'
  rw [zc_tr E hc hc' hu hs hle, h k hk]
  have h1 : conv ℓ (zc cs c k) (onW cs lam) (t * φ c' * t⁻¹) = conv ℓ (tauF t (zc cs c k)) (tauF t (onW cs lam)) (φ c') := (congrFun (tau_conv (lenCls cs) t _ _) (φ c')).symm
  rw [h1]
  symm
  refine (E.emb0 c').conv (fun x hx => ?_) (fun x hx => ?_) hle
  · exact zc_tr E hc hc' hu hs hx k
  · show onW cs lam (t * φ x * t⁻¹) = _
    rw [onW_cls cs hlam, onW_nat hlam E]

end Tr2
end EF
end CONECOUNT

/-! ## Part 5: the counts over a slice of a place system -/

namespace CONECOUNT
open JALL PRINTBR

/-- **The sign rule** of a place system: `E` at places of equal times, and its sign inside one period. -/
structure SR {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {c : W} (P : PlaceSys cs c) : Prop where
  s1 : ∀ x y, P.tm x = P.tm y → x ≠ y → P.E x y = 0
  s2 : ∀ x y, P.tm y ≤ P.tm x → P.tm x - P.tm y ≤ P.h - 1 → 0 ≤ P.E x y
  s3 : ∀ x y, P.tm x < P.tm y → P.tm y - P.tm x ≤ P.h + 1 → P.E x y ≤ 0

section WI
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {c : W} (hc : NF cs c) (P : PlaceSys cs c)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "ℓ" => PRINTBR.reflLen cs

/-- The window `r[1] - r` of a slice. -/
def Wn (r : Set P.X) : Set P.X := {x | x ∈ P.sh '' r ∧ x ∉ r}

include hc in
theorem E_self (x : P.X) : P.E x x = 1 / 2 := Ec_self hc (P.root x)

include hc in
theorem E_shl (x y : P.X) : P.E (P.sh x) y = -P.E x y := by
  unfold PlaceSys.E Ek
  rw [P.rt_sh]
  have : kin cs c (-P.rt x) = -kin cs c (P.rt x) := by
    have h1 := (kin_spec cs hc).2 (-kin cs c (P.rt x))
    rw [map_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, (kin_spec cs hc).1] at h1
    exact h1
  rw [this, map_neg, LinearMap.neg_apply]

theorem E_shr (x y : P.X) : P.E x (P.sh y) = -P.E x y := by
  unfold PlaceSys.E Ek
  rw [P.rt_sh, map_neg]

include hc in
theorem E_it0 (i j : ℕ) (x y : P.X) : P.E (P.sh^[i] x) (P.sh^[j] y) ≠ 0 ↔ P.E x y ≠ 0 := by
  have h1 : ∀ i y, P.E (P.sh^[i] x) y ≠ 0 ↔ P.E x y ≠ 0 := by
    intro i y
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', E_shl hc, neg_ne_zero, ih]
  have h2 : ∀ j x, P.E x (P.sh^[j] y) ≠ 0 ↔ P.E x y ≠ 0 := by
    intro j x
    induction j with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', E_shr, neg_ne_zero, ih]
  rw [h1, h2]

theorem tm_it (i : ℕ) (x : P.X) : P.tm (P.sh^[i] x) = P.tm x + i * P.h := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', P.tm_sh, ih]; push_cast; ring

variable {P} {r : Set P.X} (hr : P.IsSl r)
include hr

theorem mem_dn (n : ℕ) {x : P.X} (h : P.sh^[n] x ∈ r) : x ∈ r := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨y, hy, e⟩ := P.sl_le r hr h
    exact ih (P.sh.injective e ▸ hy)

theorem im_mono {i j : ℕ} (h : i ≤ j) : P.sh^[i] '' r ⊆ P.sh^[j] '' r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rintro _ ⟨x, hx, rfl⟩
  have : ∃ y ∈ r, P.sh^[n] y = x := by
    clear h
    induction n generalizing x with
    | zero => exact ⟨x, hx, rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, e⟩ := P.sl_le r hr hx
      obtain ⟨z, hz, e'⟩ := ih y hy
      exact ⟨z, hz, by rw [Function.iterate_succ_apply', e', e]⟩
  obtain ⟨y, hy, rfl⟩ := this
  exact ⟨y, hy, by rw [Function.iterate_add_apply]⟩

theorem mem_it {x : P.X} (hx : x ∈ Wn P r) (i j : ℕ) : P.sh^[i] x ∈ P.sh^[j] '' r ↔ i < j := by
  constructor
  · rintro ⟨y, hy, e⟩
    by_contra h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [Function.iterate_add_apply] at e
    have := (P.sh.injective.iterate j) e
    exact hx.2 (mem_dn hr n (this ▸ hy))
  · intro h
    refine im_mono hr (Nat.succ_le_of_lt h) ?_
    obtain ⟨y, hy, e⟩ := hx.1
    exact ⟨y, hy, by rw [Function.iterate_succ_apply, e]⟩

theorem ex_it (k : ℕ) {x : P.X} (h1 : x ∈ P.sh^[k] '' r) (h2 : x ∉ r) : ∃ y ∈ Wn P r, ∃ i < k, P.sh^[i] y = x := by
  induction k with
  | zero => obtain ⟨y, hy, rfl⟩ := h1; exact absurd hy h2
  | succ k ih =>
    by_cases h : x ∈ P.sh^[k] '' r
    · obtain ⟨y, hy, i, hi, e⟩ := ih h
      exact ⟨y, hy, i, by omega, e⟩
    · obtain ⟨z, hz, rfl⟩ := h1
      refine ⟨P.sh z, ⟨⟨z, hz, rfl⟩, fun h' => h ⟨P.sh z, h', rfl⟩⟩, k, by omega, rfl⟩

include hc in
theorem win_tm {x y : P.X} (hx : x ∈ Wn P r) (hy : y ∈ Wn P r) (h : P.E x y ≠ 0) : P.tm x - P.tm y ≤ P.h - 1 ∧ P.tm y - P.tm x ≤ P.h - 1 := by
  obtain ⟨⟨x', hx', rfl⟩, hx2⟩ := hx
  obtain ⟨⟨y', hy', rfl⟩, hy2⟩ := hy
  have h1 := P.lem9 r hr x' hx' _ hy2 (Or.inl (by rw [E_shl hc] at h; exact neg_ne_zero.1 h))
  have h2 := P.lem9 r hr y' hy' _ hx2 (Or.inr (by rw [E_shr] at h; exact neg_ne_zero.1 h))
  rw [P.tm_sh] at h1 h2 ⊢
  rw [P.tm_sh]
  omega

variable (S : SR P)
include S hc

theorem win_inj : Set.InjOn P.rt (Wn P r) := by
  intro x hx y hy h
  by_contra hne
  have e1 : P.E x y = 1 / 2 := by rw [← E_self hc P x]; unfold PlaceSys.E; rw [h]
  have e2 : P.E y x = 1 / 2 := by rw [← E_self hc P x]; unfold PlaceSys.E; rw [h]
  have t1 := win_tm hc hr hx hy (by rw [e1]; norm_num)
  rcases lt_trichotomy (P.tm x) (P.tm y) with h1 | h1 | h1
  · have := S.s3 x y h1 (by omega); rw [e1] at this; norm_num at this
  · have := S.s1 x y h1 hne; rw [e1] at this; norm_num at this
  · have := S.s3 y x h1 (by omega); rw [e2] at this; norm_num at this

/-- The relation `RR` is the order of the times on the pairs with `E ≠ 0`. -/
theorem RR_iff {x y : P.X} (hx : x ∈ Wn P r) (hy : y ∈ Wn P r) (i j : ℕ) :
    RR (Ec cs c) (P.rt x, i) (P.rt y, j) ↔ P.tm (P.sh^[i] x) < P.tm (P.sh^[j] y) ∧ P.E (P.sh^[i] x) (P.sh^[j] y) ≠ 0 := by
  rw [E_it0 hc]
  show P.E x y ≠ 0 ∧ (i < j ∨ i = j ∧ P.E x y < 0) ↔ _
  rw [tm_it, tm_it]
  have hr' : ∀ n, P.IsSl (P.sh^[n] '' r) := by
    intro n
    induction n with
    | zero => simpa using hr
    | succ n ih => rw [Function.iterate_succ', Set.image_comp, P.sl_sh]; exact ih
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rcases h2 with h2 | ⟨rfl, h2⟩
    · have := P.lem9 _ (hr' j) _ ((mem_it hr hx i j).2 h2) (P.sh^[j] y) (fun h => lt_irrefl _ ((mem_it hr hy j j).1 h)) (Or.inl ((E_it0 hc P i j x y).2 h1))
      rwa [tm_it, tm_it] at this
    · by_contra h
      have := S.s2 x y (by linarith) (win_tm hc hr hx hy h1).1
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inl h
    · refine Or.inr ⟨rfl, lt_of_le_of_ne (S.s3 x y (by linarith) ?_) h2⟩
      have := (win_tm hc hr hx hy h2).2; omega
    · exfalso
      have := P.lem9 _ (hr' i) _ ((mem_it hr hy j i).2 h) (P.sh^[i] x) (fun h => lt_irrefl _ ((mem_it hr hx i i).1 h)) (Or.inr ((E_it0 hc P i j x y).2 h2))
      rw [tm_it, tm_it] at this
      omega

/-- **The counts over a slice** in the intrinsic form. -/
theorem zform [Nonempty P.X] (k : ℕ) {u : W} (hu : Le cs u c) :
    (((P.LinP ⟨r, hr⟩ (P.shS^[k] ⟨r, hr⟩) u).ncard : ℕ) : ℝ) = za (Ec cs c) {b | b ∈ P.rt '' Wn P r ∧ Pe cs u b} k (ℓ u) := by
  classical
  have hsk : (P.shS^[k] ⟨r, hr⟩).1 = P.sh^[k] '' r := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ', Set.image_comp, ← ih]; rfl
  let pl := Function.invFunOn P.rt (Wn P r)
  have pl1 : ∀ y ∈ Wn P r, pl (P.rt y) = y := fun y hy => (win_inj hc hr S).leftInvOn_invFunOn hy
  let G : (B →₀ ℝ) × ℕ → P.X := fun x => P.sh^[x.2] (pl x.1)
  have hG : ∀ y ∈ Wn P r, ∀ i, G (P.rt y, i) = P.sh^[i] y := fun y hy i => by show P.sh^[i] (pl (P.rt y)) = _; rw [pl1 y hy]
  let A : Set (B →₀ ℝ) := {b | b ∈ P.rt '' Wn P r ∧ Pe cs u b}
  have rti : ∀ i x, Pe cs u (P.rt (P.sh^[i] x)) ↔ Pe cs u (P.rt x) := by
    intro i x
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', P.rt_sh, ← ih]
      unfold Pe
      refine forall_congr' fun v => imp_congr_right fun _ => ?_
      rw [map_neg, LinearMap.neg_apply, neg_eq_zero]
  have hinj : Set.InjOn G {x | x.1 ∈ A} := by
    rintro ⟨b, i⟩ ⟨⟨y, hy, rfl⟩, -⟩ ⟨b', j⟩ ⟨⟨y', hy', rfl⟩, -⟩ h
    rw [hG y hy, hG y' hy'] at h
    have hij : i = j := by
      have h1 := (mem_it hr hy i (j + 1)).1 (h ▸ (mem_it hr hy' j (j + 1)).2 (by omega))
      have h2 := (mem_it hr hy' j (i + 1)).1 (h ▸ (mem_it hr hy i (i + 1)).2 (by omega))
      omega
    subst hij
    rw [P.sh.injective.iterate i h]
  have himg : G '' {x | x.1 ∈ A ∧ x.2 < k} = {x | x ∈ P.sh^[k] '' r ∧ x ∉ r ∧ Pe cs u (P.rt x)} := by
    ext x
    constructor
    · rintro ⟨⟨b, i⟩, ⟨⟨⟨y, hy, rfl⟩, h2⟩, h3⟩, rfl⟩
      rw [hG y hy]
      exact ⟨(mem_it hr hy i k).2 h3, fun h => hy.2 (mem_dn hr i h), (rti i y).2 h2⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨y, hy, i, hi, rfl⟩ := ex_it hr k h1 h2
      exact ⟨(P.rt y, i), ⟨⟨⟨y, hy, rfl⟩, (rti i y).1 h3⟩, hi⟩, hG y hy i⟩
  have hRR : ∀ a b : (B →₀ ℝ) × ℕ, a.1 ∈ A → b.1 ∈ A → (RR (Ec cs c) a b ↔ P.tm (G a) < P.tm (G b) ∧ P.E (G a) (G b) ≠ 0) := by
    rintro ⟨b, i⟩ ⟨b', j⟩ ⟨⟨y, hy, rfl⟩, -⟩ ⟨⟨y', hy', rfl⟩, -⟩
    rw [hG y hy, hG y' hy']; exact RR_iff hc hr S hy hy' i j
  have hG1 : ∀ a : (B →₀ ℝ) × ℕ, G (a.1, a.2 + 1) = P.sh (G a) := fun a => Function.iterate_succ_apply' _ _ _
  have hNR : ∀ C : Finset ((B →₀ ℝ) × ℕ), (∀ x ∈ C, x.1 ∈ A) → (NR (Ec cs c) C ↔ ∀ x ∈ C.image G, ∀ y ∈ C.image G, x ≠ y → P.tm x ≤ P.tm y → P.E x y = 0) := by
    intro C hC
    constructor
    · intro h x hx y hy hne hle
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      by_contra h0
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact h a ha b hb ((hRR a b (hC a ha) (hC b hb)).2 ⟨h1, h0⟩)
      · exact h0 (S.s1 _ _ h1 hne)
    · intro h a ha b hb hR
      obtain ⟨h1, h2⟩ := (hRR a b (hC a ha) (hC b hb)).1 hR
      exact h2 (h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) (fun e => by rw [e] at h1; exact lt_irrefl _ h1) h1.le)
  have hset : (fun p : Finset ((B →₀ ℝ) × ℕ) × Finset ((B →₀ ℝ) × ℕ) => (p.1.image G, p.2.image G)) '' ZA (Ec cs c) A k (ℓ u) = P.LinP ⟨r, hr⟩ (P.shS^[k] ⟨r, hr⟩) u := by
    have cardim : ∀ C : Finset ((B →₀ ℝ) × ℕ), (∀ x ∈ C, x.1 ∈ A ∧ x.2 < k) → (C.image G).card = C.card := fun C hC =>
      Finset.card_image_of_injOn (hinj.mono fun x hx => (hC x hx).1)
    have hcr : ∀ C D : Finset ((B →₀ ℝ) × ℕ), (∀ x ∈ C, x.1 ∈ A) → (∀ x ∈ D, x.1 ∈ A) →
        ((∀ a ∈ C, ∀ b ∈ D, ¬ RR (Ec cs c) b a ∧ ¬ RR (Ec cs c) (a.1, a.2 + 1) b) ↔
          ∀ a ∈ C.image G, ∀ b ∈ D.image G, (P.tm b < P.tm a → P.E b a = 0) ∧ (P.tm a + P.h < P.tm b → P.E a b = 0)) := by
      intro C D hC hD
      have key : ∀ a ∈ C, ∀ b ∈ D, (¬ RR (Ec cs c) b a ∧ ¬ RR (Ec cs c) (a.1, a.2 + 1) b) ↔
          ((P.tm (G b) < P.tm (G a) → P.E (G b) (G a) = 0) ∧ (P.tm (G a) + P.h < P.tm (G b) → P.E (G a) (G b) = 0)) := by
        intro a ha b hb
        rw [hRR b a (hD b hb) (hC a ha), hRR (a.1, a.2 + 1) b (hC a ha) (hD b hb), hG1, P.tm_sh, E_shl hc, neg_ne_zero, not_and, not_not, not_and, not_not]
      constructor
      · intro h x hx y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
        exact (key a ha b hb).1 (h a ha b hb)
      · intro h a ha b hb
        exact (key a ha b hb).2 (h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb))
    ext ⟨C', D'⟩
    constructor
    · rintro ⟨⟨C, D⟩, ⟨⟨c1, c2⟩, ⟨d1, d2⟩, nC, nD, l⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only at c1 c2 d1 d2 nC nD l
      have im : ∀ C : Finset ((B →₀ ℝ) × ℕ), (∀ x ∈ C, x.1 ∈ A ∧ x.2 < k) → ∀ x ∈ C.image G, x ∈ (P.shS^[k] ⟨r, hr⟩).1 ∧ x ∉ r ∧ Pe cs u (P.rt x) := by
        intro C hC x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        rw [hsk]
        exact himg.subset ⟨a, hC a ha, rfl⟩
      exact ⟨hu, (cardim C c2).trans c1, (cardim D d2).trans d1, im C c2, im D d2, (hNR C fun x hx => (c2 x hx).1).1 nC, (hNR D fun x hx => (d2 x hx).1).1 nD,
        (hcr C D (fun x hx => (c2 x hx).1) fun x hx => (d2 x hx).1).1 l⟩
    · rintro ⟨-, c1, d1, c2, d2, nC, nD, l⟩
      dsimp only at c1 c2 d1 d2 nC nD l
      have pre : ∀ C' : Finset P.X, (∀ x ∈ C', x ∈ (P.shS^[k] ⟨r, hr⟩).1 ∧ x ∉ r ∧ Pe cs u (P.rt x)) → ∃ C : Finset ((B →₀ ℝ) × ℕ), (∀ x ∈ C, x.1 ∈ A ∧ x.2 < k) ∧ C.image G = C' := by
        intro C' hC
        have : (C' : Set P.X) ⊆ G '' {x | x.1 ∈ A ∧ x.2 < k} := by
          rw [himg, ← hsk]; exact fun x hx => hC x hx
        obtain ⟨C, h1, h2⟩ := Finset.subset_set_image_iff.1 this
        exact ⟨C, fun x hx => h1 hx, h2⟩
      obtain ⟨C, hC, rfl⟩ := pre C' c2
      obtain ⟨D, hD, rfl⟩ := pre D' d2
      exact ⟨(C, D), ⟨⟨(cardim C hC).symm.trans c1, hC⟩, ⟨(cardim D hD).symm.trans d1, hD⟩, (hNR C fun x hx => (hC x hx).1).2 nC, (hNR D fun x hx => (hD x hx).1).2 nD,
        (hcr C D (fun x hx => (hC x hx).1) fun x hx => (hD x hx).1).2 l⟩, rfl⟩
  unfold za
  rw [← hset, Set.InjOn.ncard_image]
  rintro ⟨C, D⟩ hp ⟨C', D'⟩ hp' h
  have inj2 : ∀ C C' : Finset ((B →₀ ℝ) × ℕ), (∀ x ∈ C, x.1 ∈ A ∧ x.2 < k) → (∀ x ∈ C', x.1 ∈ A ∧ x.2 < k) → C.image G = C'.image G → C = C' := by
    intro C C' h1 h2 h
    have h3 := congrArg (fun s : Finset P.X => (s : Set P.X)) h
    simp only [Finset.coe_image] at h3
    exact_mod_cast (hinj.image_eq_image_iff (fun x hx => (h1 x hx).1) (fun x hx => (h2 x hx).1)).1 h3
  exact Prod.ext (inj2 C C' hp.1.2 hp'.1.2 (congrArg Prod.fst h)) (inj2 D D' hp.2.1.2 hp'.2.1.2 (congrArg Prod.snd h))

end WI
end CONECOUNT

/-! ## Part 6: the words of a Coxeter element, the slices of W, and the move of one place -/

namespace CONECOUNT
open JALL PRINTBR

section Conn
variable {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open private commuting_leaf move_leaf_to_back from Library.Steps.P2l7w in
/-- A function of the words that is constant under exchanges of commuting neighbours and under rotations has one value on the orders of one set. -/
theorem compare {A : Type*} (s : Finset B) : ∀ (f : List B → A)
    (_ : ∀ (p q : List B) (a b : B), Commute (cs.simple a) (cs.simple b) → f (p ++ [a, b] ++ q) = f (p ++ [b, a] ++ q))
    (_ : ∀ p q : List B, (p ++ q).Nodup → (∀ b ∈ p ++ q, b ∈ s) → f (p ++ q) = f (q ++ p))
    (r t : List B), r.Nodup → t.Nodup → (∀ b, b ∈ r ↔ b ∈ s) → (∀ b, b ∈ t ↔ b ∈ s) → f r = f t := by
  classical
  let C (i j : B) := Commute (cs.simple i) (cs.simple j)
  refine Finset.strongInductionOn s ?_
  intro s ih f swap rotate r t hr ht hrS htS
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hleaf⟩ := commuting_leaf cs s hs
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ((hrS a).mpr ha)
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ((htS a).mpr ha)
    have erase (x y : List B) (hn : (x ++ a :: y).Nodup) (hxy : ∀ b, b ∈ x ++ a :: y ↔ b ∈ s) : (x ++ y).Nodup ∧ (∀ b, b ∈ x ++ y ↔ b ∈ s.erase a) := by
      have hp : List.Perm (x ++ a :: y) (a :: (x ++ y)) := List.perm_middle
      obtain ⟨han, hn'⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hn)
      refine ⟨hn', fun b => ?_⟩
      have hh : b = a ∨ b ∈ x ++ y ↔ b ∈ s := List.mem_cons.symm.trans (hp.mem_iff.symm.trans (hxy b))
      exact ⟨fun hb => Finset.mem_erase.mpr ⟨fun he => han (he ▸ hb), hh.mp (Or.inr hb)⟩,
        fun hb => (hh.mpr (Finset.mem_of_mem_erase hb)).resolve_left (Finset.ne_of_mem_erase hb)⟩
    obtain ⟨hr', hsr⟩ := erase p q hr hrS
    obtain ⟨ht', hst⟩ := erase u v ht htS
    have swap' (x y : List B) (b c : B) (hc : C b c) : f ((x ++ [b, c] ++ y) ++ [a]) = f ((x ++ [c, b] ++ y) ++ [a]) := by
      simpa only [List.append_assoc] using swap x (y ++ [a]) b c hc
    have rotate' (x y : List B) (hn : (x ++ y).Nodup) (hsub : ∀ b ∈ x ++ y, b ∈ s.erase a) : f ((x ++ y) ++ [a]) = f ((y ++ x) ++ [a]) := by
      have han : a ∉ x ++ y := fun h => Finset.ne_of_mem_erase (hsub a h) rfl
      have hn' : (x ++ (y ++ [a])).Nodup := by
        rw [← List.append_assoc]
        exact List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨han, hn⟩)
      have hsub' : ∀ b ∈ x ++ (y ++ [a]), b ∈ s := by
        intro b hb
        rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact Finset.mem_of_mem_erase (hsub b hb)
        · exact ha
      calc
        f ((x ++ y) ++ [a]) = f ((y ++ [a]) ++ x) := by
          simpa only [List.append_assoc] using rotate x (y ++ [a]) hn' hsub'
        _ = f ((y ++ x) ++ [a]) := by
          simpa only [List.append_assoc, List.singleton_append] using
            move_leaf_to_back C f swap rotate ha hleaf y x (List.nodup_append_comm.mp hn)
              (fun b hb => hsub b (List.perm_append_comm.mem_iff.mp hb))
    calc
      f (p ++ a :: q) = f ((p ++ q) ++ [a]) :=
        move_leaf_to_back C f swap rotate ha hleaf p q hr' (fun b hb => (hsr b).mp hb)
      _ = f ((u ++ v) ++ [a]) := ih (s.erase a) (Finset.erase_ssubset ha)
        (fun x => f (x ++ [a])) swap' rotate' (p ++ q) (u ++ v) hr' ht' hsr hst
      _ = f (u ++ a :: v) :=
        (move_leaf_to_back C f swap rotate ha hleaf u v ht' (fun b hb => (hst b).mp hb)).symm
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    have hn : ∀ r : List B, (∀ b, b ∈ r ↔ b ∈ s) → r = [] := by
      intro r hr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      have hbs := (hr b).mp hb
      simp [he] at hbs
    rw [hn r hrS, hn t htS]

/-- **Connectivity**: a property of the product of a word that passes from `i l` to `l i` passes from one standard word to each other one. -/
theorem conn {G : W → Prop} (hrot : ∀ (i : B) (l : List B), P2BJVP.IsStdWord (i :: l) → G (cs.wordProd (i :: l)) → G (cs.wordProd (l ++ [i]))) {l m : List B}
    (hl : P2BJVP.IsStdWord l) (hm : P2BJVP.IsStdWord m) (h : G (cs.wordProd l)) : G (cs.wordProd m) := by
  classical
  have r1 : ∀ p q : List B, P2BJVP.IsStdWord (p ++ q) → G (cs.wordProd (p ++ q)) → G (cs.wordProd (q ++ p)) := by
    intro p
    induction p with
    | nil => intro q _ h; rwa [List.append_nil]
    | cons a p ih =>
      intro q hs h
      have h1 := hrot a (p ++ q) hs h
      have hs' : P2BJVP.IsStdWord (p ++ (q ++ [a])) := by
        have hp : List.Perm (a :: (p ++ q)) (p ++ (q ++ [a])) := by
          rw [← List.append_assoc]; exact (List.perm_append_singleton a (p ++ q)).symm
        exact ⟨hp.nodup_iff.1 hs.1, fun i => hp.mem_iff.1 (hs.2 i)⟩
      have h2 := ih (q ++ [a]) hs' (by rwa [← List.append_assoc])
      rwa [List.append_assoc, List.singleton_append] at h2
  have := compare cs l.toFinset (fun x => (∀ b, b ∈ x) → G (cs.wordProd x)) ?_ ?_ l m hl.1 hm.1 (fun _ => List.mem_toFinset.symm)
    (fun i => ⟨fun _ => List.mem_toFinset.2 (hl.2 i), fun _ => hm.2 i⟩)
  · exact (this ▸ fun _ => h : (∀ b, b ∈ m) → G (cs.wordProd m)) hm.2
  · intro p q i j hij
    have he : cs.wordProd [i, j] = cs.wordProd [j, i] := by
      simpa only [cs.wordProd_cons, cs.wordProd_nil, mul_one] using hij.eq
    have hm : ∀ b, b ∈ p ++ [i, j] ++ q ↔ b ∈ p ++ [j, i] ++ q := fun b => by simp only [List.mem_append, List.mem_cons]; tauto
    simp only [cs.wordProd_append, he, hm]
  · intro p q hn _
    refine propext ⟨fun h hb => ?_, fun h hb => ?_⟩
    · have hb' : ∀ b, b ∈ p ++ q := fun b => List.perm_append_comm.mem_iff.1 (hb b)
      exact r1 p q ⟨hn, hb'⟩ (h hb')
    · have hb' : ∀ b, b ∈ q ++ p := fun b => List.perm_append_comm.mem_iff.1 (hb b)
      exact r1 q p ⟨List.nodup_append_comm.1 hn, hb'⟩ (h hb')

end Conn

section Gen
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {c : W} (hc : NF cs c) (P : PlaceSys cs c)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "ℓ" => PRINTBR.reflLen cs

/-- **The slices**: the sets of places between two time slices that keep the order of the pairs with `E ≠ 0`. -/
def GSl (r : Set P.X) : Prop := (∃ p q : ℤ, {x | P.tm x < p} ⊆ r ∧ r ⊆ {x | P.tm x < q}) ∧
  ∀ x ∈ r, ∀ y ∉ r, (P.E x y ≠ 0 ∨ P.E y x ≠ 0) → P.tm x < P.tm y

theorem GSl_time (p : ℤ) : GSl P {x | P.tm x < p} := ⟨⟨p, p, subset_rfl, subset_rfl⟩, fun _ hx _ hy _ => lt_of_lt_of_le hx (not_lt.1 hy)⟩

/-- The place system with all the slices. -/
def genP (fin : ∀ t, {x | P.tm x = t}.Finite) : PlaceSys cs c where
  X := P.X
  tm := P.tm
  rt := P.rt
  root := P.root
  sh := P.sh
  h := P.h
  h_nonneg := P.h_nonneg
  rt_sh := P.rt_sh
  tm_sh := P.tm_sh
  IsSl := GSl P
  sl_sh r := by
    have hE : ∀ x y, (P.E (P.sh x) (P.sh y) ≠ 0 ∨ P.E (P.sh y) (P.sh x) ≠ 0) ↔ (P.E x y ≠ 0 ∨ P.E y x ≠ 0) := fun x y => by
      rw [E_shl hc, E_shr, E_shl hc, E_shr, neg_neg, neg_neg]
    constructor
    · rintro ⟨⟨p, q, h1, h2⟩, h3⟩
      refine ⟨⟨p - P.h, q - P.h, fun x hx => ?_, fun x hx => ?_⟩, fun x hx y hy h => ?_⟩
      · have hx' : P.tm x < p - P.h := hx
        obtain ⟨y, hy, e⟩ := h1 (show P.tm (P.sh x) < p by rw [P.tm_sh]; omega)
        exact P.sh.injective e ▸ hy
      · have : P.tm (P.sh x) < q := h2 ⟨x, hx, rfl⟩
        rw [P.tm_sh] at this
        show P.tm x < q - P.h; omega
      · have := h3 (P.sh x) ⟨x, hx, rfl⟩ (P.sh y) (fun ⟨z, hz, e⟩ => hy (P.sh.injective e ▸ hz)) ((hE x y).2 h)
        rw [P.tm_sh, P.tm_sh] at this; omega
    · rintro ⟨⟨p, q, h1, h2⟩, h3⟩
      refine ⟨⟨p + P.h, q + P.h, fun x hx => ?_, ?_⟩, ?_⟩
      · have hx' : P.tm x < p + P.h := hx
        refine ⟨P.sh.symm x, h1 ?_, P.sh.apply_symm_apply x⟩
        have := P.tm_sh (P.sh.symm x)
        rw [P.sh.apply_symm_apply] at this
        show P.tm _ < p; omega
      · rintro _ ⟨x, hx, rfl⟩
        have : P.tm x < q := h2 hx
        show P.tm (P.sh x) < q + P.h
        rw [P.tm_sh]; omega
      · rintro _ ⟨x, hx, rfl⟩ y hy h
        obtain ⟨y, rfl⟩ := P.sh.surjective y
        have := h3 x hx y (fun h => hy ⟨y, h, rfl⟩) ((hE x y).1 h)
        rw [P.tm_sh, P.tm_sh]; omega
  sl_le r hr x hx := by
    refine ⟨P.sh.symm x, ?_, P.sh.apply_symm_apply x⟩
    by_contra h
    have h1 := P.tm_sh (P.sh.symm x)
    rw [P.sh.apply_symm_apply] at h1
    have h2 := hr.2 x hx _ h (Or.inl (by
      have := E_shl hc P (P.sh.symm x) (P.sh.symm x)
      rw [P.sh.apply_symm_apply, E_self hc] at this
      rw [this]; norm_num))
    have := P.h_nonneg
    omega
  sl_low r r' hr hr' := by
    obtain ⟨⟨p, -, h1, -⟩, -⟩ := hr
    obtain ⟨⟨p', -, h1', -⟩, -⟩ := hr'
    exact ⟨_, GSl_time P (min p p'), fun x (hx : P.tm x < min p p') => h1 (show P.tm x < p by omega), fun x (hx : P.tm x < min p p') => h1' (show P.tm x < p' by omega)⟩
  sl_fin r r' hr hr' := by
    obtain ⟨⟨p, -, h1, -⟩, -⟩ := hr
    obtain ⟨⟨-, q, -, h2⟩, -⟩ := hr'
    refine ((Set.finite_Ico p q).biUnion fun t _ => fin t).subset ?_
    rintro x ⟨h3, h4⟩
    exact Set.mem_biUnion (show P.tm x ∈ Set.Ico p q from ⟨not_lt.1 fun h => h4 (h1 h), h2 h3⟩) rfl
  lem9 r hr := hr.2

variable {P} {r : Set P.X} (hr : GSl P r)

include hc in
theorem h_pos [Nonempty P.X] (S : SR P) : 0 < P.h := by
  obtain ⟨x⟩ := ‹Nonempty P.X›
  rcases P.h_nonneg.lt_or_eq with h | h
  · exact h
  · exfalso
    have h1 : P.tm x = P.tm (P.sh x) := by rw [P.tm_sh, ← h, add_zero]
    have h2 : P.E x (P.sh x) = -(1 / 2) := by rw [E_shr, E_self hc]
    have h3 := S.s1 x (P.sh x) h1 (fun e => by rw [← e, E_self hc] at h2; norm_num at h2)
    rw [h2] at h3; norm_num at h3

include hc hr in
/-- **The move**: a last place `x` of the window `r[1] - r` gives the slice `r - {x[-1]}`, with the window `(r[1] - r - {x}) ∪ {x[-1]}`. -/
theorem move (hsl : P.IsSl r → True) (S : SR P) {x : P.X} (hx : P.sh x ∈ Wn P r) (hl : ∀ y ∈ Wn P r, y ≠ P.sh x → P.tm (P.sh x) ≤ P.tm y → P.E (P.sh x) y = 0 ∧ P.E y (P.sh x) = 0) :
    GSl P (r \ {x}) ∧ Wn P (r \ {x}) = (Wn P r \ {P.sh x}) ∪ {x} := by
  have : Nonempty P.X := ⟨x⟩
  have hp := h_pos hc S
  have hxr : x ∈ r := by obtain ⟨y, hy, e⟩ := hx.1; exact P.sh.injective e ▸ hy
  have hne : x ≠ P.sh x := fun e => by have := P.tm_sh x; rw [← e] at this; omega
  constructor
  · obtain ⟨⟨p, q, h1, h2⟩, h3⟩ := hr
    refine ⟨⟨min p (P.tm x), q, fun y (hy : P.tm y < min p (P.tm x)) => ⟨h1 (show P.tm y < p by omega), fun e => ?_⟩, fun y hy => h2 hy.1⟩, ?_⟩
    · have hy' : P.tm y < min p (P.tm x) := hy
      rw [Set.mem_singleton_iff.1 e] at hy'
      exact absurd (lt_of_lt_of_le hy' (min_le_right _ _)) (lt_irrefl _)
    · rintro a ⟨ha, hax⟩ b hb h
      by_cases hbr : b ∈ r
      · have hbx : b = x := by_contra fun e => hb ⟨hbr, e⟩
        subst hbx
        have h' : P.E (P.sh a) (P.sh b) ≠ 0 ∨ P.E (P.sh b) (P.sh a) ≠ 0 := by
          rw [E_shl hc, E_shr, E_shl hc, E_shr, neg_neg, neg_neg]; exact h
        by_cases ha1 : P.sh a ∈ r
        · have := h3 _ ha1 _ hx.2 h'
          rw [P.tm_sh, P.tm_sh] at this; omega
        · by_contra hlt
          have h4 := hl (P.sh a) ⟨⟨a, ha, rfl⟩, ha1⟩ (fun e => hax (P.sh.injective e)) (by rw [P.tm_sh, P.tm_sh]; omega)
          exact h'.elim (fun h => h h4.2) (fun h => h h4.1)
      · exact h3 a ha b hbr h
  · ext y
    constructor
    · rintro ⟨⟨z, ⟨hz, hzx⟩, rfl⟩, h2⟩
      by_cases h : P.sh z ∈ r
      · exact Or.inr (by_contra fun e => h2 ⟨h, e⟩)
      · exact Or.inl ⟨⟨⟨z, hz, rfl⟩, h⟩, fun e => hzx (P.sh.injective e)⟩
    · rintro (⟨⟨⟨z, hz, rfl⟩, h2⟩, h3⟩ | h)
      · exact ⟨⟨z, ⟨hz, fun e => h3 (by rw [Set.mem_singleton_iff.1 e]; rfl)⟩, rfl⟩, fun h => h2 h.1⟩
      · rw [Set.mem_singleton_iff.1 h]
        refine ⟨?_, fun h => h.2 rfl⟩
        obtain ⟨⟨p, q, h1, -⟩, h3⟩ := hr
        have hx' : P.sh.symm x ∈ r := by
          by_contra h
          have h1 := P.tm_sh (P.sh.symm x)
          rw [P.sh.apply_symm_apply] at h1
          have h2 := h3 x hxr _ h (Or.inl (by
            have := E_shl hc P (P.sh.symm x) (P.sh.symm x)
            rw [P.sh.apply_symm_apply, E_self hc] at this
            rw [this]; norm_num))
          omega
        refine ⟨P.sh.symm x, ⟨hx', fun e => ?_⟩, P.sh.apply_symm_apply x⟩
        have := P.sh.apply_symm_apply x
        rw [Set.mem_singleton_iff.1 e] at this
        exact hne this.symm

end Gen

section Word
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "ℓ" => PRINTBR.reflLen cs

/-- `E_c(α_i, b)` is half the coefficient of `α_i` in `b`, if `s_i` is the first letter of `c`. -/
theorem Ec_first {i : B} {l : List B} (hl : P2BJVP.IsStdWord (i :: l)) (b : B →₀ ℝ) : Ec cs (cs.wordProd (i :: l)) (F16.simpleRoot i) b = b i / 2 := by
  classical
  obtain ⟨ω, hω⟩ := F73.Bridge.exists_fundamentalWeights cs
  have h0 : ∀ m : List B, i ∉ m → σ (cs.wordProd m) (ω i) = ω i := by
    intro m
    induction m with
    | nil => intro _; rw [cs.wordProd_nil, F16.Glue.geometricRepresentation_one_apply]
    | cons a m ih =>
      intro h
      rw [cs.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply, ih (fun h' => h (List.mem_cons_of_mem _ h')),
        F16.Glue.geometricRepresentation_simple_apply, hω, if_neg (fun e : a = i => h (by rw [e]; exact List.mem_cons_self)), mul_zero, zero_smul, sub_zero]
  have h1 : σ (cs.wordProd (i :: l)) (ω i) = ω i - (2 : ℝ) • F16.simpleRoot i := by
    rw [cs.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply, h0 l (List.nodup_cons.1 hl.1).1, F16.Glue.geometricRepresentation_simple_apply, hω, if_pos rfl, mul_one]
  have h2 := (kin_spec cs (cox_fix cs hl)).2 ((1 / 2 : ℝ) • ω i)
  rw [map_smul, h1, smul_sub, sub_sub_cancel, smul_smul] at h2
  norm_num at h2
  unfold Ec Ek
  rw [h2]
  have h3 : b = ∑ j, b j • (F16.simpleRoot j : B →₀ ℝ) := by
    ext k; simp [F16.simpleRoot, Finsupp.single_apply]
  conv_lhs => rw [h3]
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, map_smul, LinearMap.smul_apply, form_symm, hω, if_pos rfl, smul_eq_mul, smul_eq_mul]; ring
  · intro j _ hj
    rw [map_smul, map_smul, LinearMap.smul_apply, form_symm, hω, if_neg hj, smul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem form_npos {i : B} {b : B →₀ ℝ} (hb : b ∈ F16.positiveRoots cs) (h : b i = 0) : Bf b (F16.simpleRoot i) ≤ 0 := by
  have h3 : b = ∑ j, b j • (F16.simpleRoot j : B →₀ ℝ) := by
    ext k; simp [F16.simpleRoot, Finsupp.single_apply]
  rw [form_symm, h3, map_sum]
  refine Finset.sum_nonpos fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases hj : i = j
  · rw [← hj, h, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (hb.2 j) (F73.RootApi.form_simpleRoot_nonpos i j hj)

theorem simple_pos (i : B) : (F16.simpleRoot i : B →₀ ℝ) ∈ F16.positiveRoots cs := by
  classical
  refine ⟨⟨1, i, by rw [F16.Glue.geometricRepresentation_one_apply]⟩, fun j => ?_⟩
  unfold F16.simpleRoot
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

variable {cs} {c : W} (hc : NF cs c) {P : PlaceSys cs c} (S : SR P) (hPG : ∀ r, P.IsSl r ↔ GSl P r)
include hc S hPG

/-- **The rotation move**: from the word `i l` at the slice `r` to the word `l i` at a smaller slice. -/
theorem rot_move {i : B} {l : List B} (hl : P2BJVP.IsStdWord (i :: l)) {r : Set P.X} (hr : GSl P r) {w : W} (h1 : P.rt '' Wn P r = σ w '' F16.positiveRoots cs)
    (h2 : w * cs.wordProd (i :: l) * w⁻¹ = c) : ∃ r' ⊆ r, GSl P r' ∧ ∃ w' : W, P.rt '' Wn P r' = σ w' '' F16.positiveRoots cs ∧ w' * cs.wordProd (l ++ [i]) * w'⁻¹ = c := by
  have hrs := (hPG r).2 hr
  have hcl := cox_fix cs hl
  obtain ⟨x1, hx1, hxi⟩ : σ w (F16.simpleRoot i) ∈ P.rt '' Wn P r := h1 ▸ ⟨_, simple_pos cs i, rfl⟩
  obtain ⟨x, rfl⟩ := P.sh.surjective x1
  have hEc : ∀ a b, Ec cs c (σ w a) (σ w b) = Ec cs (cs.wordProd (i :: l)) a b := fun a b => by rw [← h2, Ec_conj hcl]
  have hlast : ∀ y ∈ Wn P r, y ≠ P.sh x → P.tm (P.sh x) ≤ P.tm y → P.E (P.sh x) y = 0 ∧ P.E y (P.sh x) = 0 := by
    intro y hy hne hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨b, hb, hby⟩ : P.rt y ∈ σ w '' F16.positiveRoots cs := h1 ▸ ⟨y, hy, rfl⟩
      have e1 : P.E (P.sh x) y = b i / 2 := by
        show Ec cs c (P.rt (P.sh x)) (P.rt y) = _
        rw [hxi, ← hby, hEc, Ec_first cs hl]
      have e2 : P.E y (P.sh x) = Bf b (F16.simpleRoot i) - b i / 2 := by
        show Ec cs c (P.rt y) (P.rt (P.sh x)) = _
        rw [hxi, ← hby, hEc, ← Ec_first cs hl b, ← Ec_add hcl b]; ring
      have z1 : P.E (P.sh x) y = 0 := by
        by_contra h
        have h3 := win_tm hc hrs hx1 hy h
        have h4 := S.s3 _ _ hlt (by omega)
        have h5 : 0 ≤ b i := hb.2 i
        rw [e1] at h4 h
        exact h (le_antisymm h4 (by linarith))
      refine ⟨z1, ?_⟩
      by_contra h
      have h3 := win_tm hc hrs hy hx1 h
      have h4 := S.s2 _ _ hlt.le h3.1
      have h5 : b i = 0 := by rw [e1] at z1; linarith
      have h6 := form_npos cs hb h5
      rw [e2, h5] at h4 h
      exact h (le_antisymm (by linarith) h4)
    · exact ⟨S.s1 _ _ heq hne.symm, S.s1 _ _ heq.symm hne⟩
  obtain ⟨m1, m2⟩ := move hc hr (fun _ => trivial) S hx1 hlast
  have hrx : P.rt x = σ w (-F16.simpleRoot i) := by
    rw [map_neg, ← hxi, P.rt_sh, neg_neg]
  have hsi : ∀ b, σ (w * cs.simple i) b = σ w (σ (cs.simple i) b) := fun b => F16.Glue.geometricRepresentation_mul_apply cs _ _ b
  have hss : ∀ b, σ (cs.simple i) (σ (cs.simple i) b) = b := fun b => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]
  refine ⟨r \ {x}, Set.diff_subset, m1, w * cs.simple i, ?_, ?_⟩
  · rw [m2]
    ext v
    constructor
    · rintro ⟨y, (⟨hy, hyx⟩ | hy), rfl⟩
      · obtain ⟨b, hb, hby⟩ : P.rt y ∈ σ w '' F16.positiveRoots cs := h1 ▸ ⟨y, hy, rfl⟩
        have hbi : b ≠ F16.simpleRoot i := by
          rintro rfl
          exact hyx (win_inj hc hrs S hy hx1 (hby.symm.trans hxi.symm))
        exact ⟨_, F73.RootApi.simple_apply_mem_positiveRoots cs hb i hbi, by rw [hsi, hss, hby]⟩
      · rw [Set.mem_singleton_iff.1 hy, hrx]
        exact ⟨_, simple_pos cs i, by rw [hsi, F16.Glue.geometricRepresentation_simple_simpleRoot]⟩
    · rintro ⟨b, hb, rfl⟩
      rw [hsi]
      by_cases hbi : b = F16.simpleRoot i
      · refine ⟨x, Or.inr rfl, ?_⟩
        rw [hbi, F16.Glue.geometricRepresentation_simple_simpleRoot, hrx]
      · have hb' := F73.RootApi.simple_apply_mem_positiveRoots cs hb i hbi
        obtain ⟨y, hy, hyb⟩ : σ w (σ (cs.simple i) b) ∈ P.rt '' Wn P r := h1 ▸ ⟨_, hb', rfl⟩
        refine ⟨y, Or.inl ⟨hy, fun e => ?_⟩, hyb⟩
        rw [Set.mem_singleton_iff.1 e, hxi] at hyb
        have h3 := F16.Glue.geometricRepresentation_apply_injective cs w hyb
        have h4 : b = -F16.simpleRoot i := by rw [← hss b, ← h3, F16.Glue.geometricRepresentation_simple_simpleRoot]
        have h5 := (neg_iff cs (simple_pos cs i).1).2 (h4 ▸ hb)
        exact h5 (simple_pos cs i)
  · rw [← h2, cs.wordProd_append, cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_nil, mul_inv_rev, cs.inv_simple]
    simp only [mul_one, mul_assoc, cs.simple_mul_simple_cancel_left]

/-- **Every word has its slice**, below a given one. -/
theorem all_words {l0 l : List B} (h0 : P2BJVP.IsStdWord l0) (hl : P2BJVP.IsStdWord l) {r0 : Set P.X} (hr : GSl P r0) (h1 : P.rt '' Wn P r0 = F16.positiveRoots cs)
    (h2 : cs.wordProd l0 = c) : ∃ r ⊆ r0, GSl P r ∧ ∃ w : W, P.rt '' Wn P r = σ w '' F16.positiveRoots cs ∧ w * cs.wordProd l * w⁻¹ = c := by
  refine conn cs (G := fun g => ∃ r ⊆ r0, GSl P r ∧ ∃ w : W, P.rt '' Wn P r = σ w '' F16.positiveRoots cs ∧ w * g * w⁻¹ = c) ?_ h0 hl
    ⟨r0, subset_rfl, hr, 1, ?_, by rw [h2]; group⟩
  · rintro i l hs ⟨r, hsub, hr, w, h3, h4⟩
    obtain ⟨r', hsub', hr', w', h5, h6⟩ := rot_move hc S hPG hs hr h3 h4
    exact ⟨r', hsub'.trans hsub, hr', w', h5, h6⟩
  · rw [h1]
    ext v
    constructor
    · intro hv; exact ⟨v, hv, F16.Glue.geometricRepresentation_one_apply cs v⟩
    · rintro ⟨b, hb, rfl⟩; rwa [F16.Glue.geometricRepresentation_one_apply]

end Word
end CONECOUNT

/-! ## Part 7: an irreducible group: the transfer element does not depend on the word -/

namespace CONECOUNT
open JALL PRINTBR

section Val
variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local notation "ℓ" => PRINTBR.reflLen cs

/-- `x` is the value at `c` of the function `F` with `z_(n+1) = z_n * F` below `c`, `n` the rank. -/
def IsVal (c : W) (x : ℝ) : Prop :=
  ∃ F : W → ℝ, (∀ v, Le cs v c → zc cs c (Fintype.card B + 1) v = conv ℓ (zc cs c (Fintype.card B)) F v) ∧ F c = x

variable {cs}

theorem len_lt {v c : W} (h : Le cs v c) (hne : v ≠ c) : ℓ v < ℓ c := by
  have h' : ℓ v + ℓ (v⁻¹ * c) = ℓ c := h
  have : ℓ (v⁻¹ * c) ≠ 0 := fun h0 => hne (inv_mul_eq_one.1 ((isLen cs).eq_one _ h0))
  omega

/-- Cancellation below `c`. -/
theorem canc {c : W} {k j : ℕ} {F H : W → ℝ} (h : ∀ v, Le cs v c → ℓ v < j → conv ℓ (zc cs c k) F v = conv ℓ (zc cs c k) H v) :
    ∀ v, Le cs v c → ℓ v < j → F v = H v := by
  intro v hv hj
  have := van_cancel (isLen cs) (down cs c) (F := zc cs c k) (X := F) (Y := H) (j := j) (zc_one cs c k) (fun u hu hj => by
    show conv ℓ (zc cs c k) F u - conv ℓ (zc cs c k) H u = 0
    rw [h u hu hj, sub_self]) v hv hj
  linarith

theorem IsVal.uniq {c : W} {x y : ℝ} (h : IsVal cs c x) (h' : IsVal cs c y) : x = y := by
  obtain ⟨F, h1, rfl⟩ := h
  obtain ⟨H, h2, rfl⟩ := h'
  exact canc (cs := cs) (c := c) (k := Fintype.card B) (j := ℓ c + 1) (fun v hv _ => (h1 v hv).symm.trans (h2 v hv)) c (one_NC cs c) (Nat.lt_succ_self _)

/-- Values are carried back along an embedding of a group of the same rank. -/
theorem IsVal.tr {B' W' : Type} [Fintype B'] [Group W'] [Fintype W'] [DecidableEq W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'} {ι : B' → B} {φ : W' →* W}
    (E : CEmb cs' cs ι φ) (hB : Fintype.card B' = Fintype.card B) {c' : W'} (hc : NF cs (φ c')) (hc' : NF cs' c') {x : ℝ} (h : IsVal cs (φ c') x) : IsVal cs' c' x := by
  obtain ⟨F, h1, h2⟩ := h
  have key : ∀ k, ∀ v, Le cs' v c' → zc cs (φ c') k (φ v) = zc cs' c' k v := by
    intro k v hv
    have hu : (1 : W) * φ c' * 1⁻¹ = φ c' := by group
    have := zc_tr E (t := 1) hc hc' (by rw [hu]; exact one_NC cs _) (fun β _ _ => by rw [inv_one, F16.Glue.geometricRepresentation_one_apply]) hv k
    rwa [show (1 : W) * φ v * 1⁻¹ = φ v by group] at this
  refine ⟨F ∘ φ, fun v hv => ?_, h2⟩
  have hv' : Le cs (φ v) (φ c') := by unfold Le; rw [← map_inv, ← map_mul, E.len, E.len, E.len]; exact hv
  have := h1 _ hv'
  rw [key _ v hv, ← hB] at this
  rw [this]
  exact (E.emb0 c').conv (fun x hx => key _ x hx) (fun _ _ => rfl) hv

theorem conv_R {c : W} {A F H : W → ℝ} (h1 : A 1 = 1) (h : ∀ v, Le cs v c → v ≠ c → F v = H v) : conv ℓ A F c = conv ℓ A H c + (F c - H c) := by
  rw [← sub_eq_iff_eq_add']
  unfold conv
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
  · have h0 : ℓ (1 : W) + ℓ ((1 : W)⁻¹ * c) = ℓ c := by rw [(isLen cs).one, inv_one, one_mul, zero_add]
    rw [if_pos h0, if_pos h0, h1, inv_one, one_mul, one_mul, one_mul]
  · intro u _ hu
    split_ifs with hl
    · rw [h _ (down cs c c (one_NC cs c) u hl).2 (fun e => hu (by simpa using e)), sub_self]
    · rw [sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem conv_L {c : W} {A F H : W → ℝ} (h1 : A 1 = 1) (h : ∀ v, Le cs v c → v ≠ c → F v = H v) : conv ℓ F A c = conv ℓ H A c + (F c - H c) := by
  rw [← sub_eq_iff_eq_add']
  unfold conv
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · have h0 : ℓ c + ℓ (c⁻¹ * c) = ℓ c := by rw [inv_mul_cancel, (isLen cs).one, add_zero]
    rw [if_pos h0, if_pos h0, inv_mul_cancel, h1, mul_one, mul_one]
  · intro u _ hu
    split_ifs with hl
    · rw [h _ hl hu, sub_self]
    · rw [sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

end Val

end CONECOUNT

/-! ## Part 8: an irreducible group: the transfer element does not depend on the word -/

namespace CONECOUNT
open JALL PRINTBR

section Irr
variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {c : W} (hc : NF cs c) {P : PlaceSys cs c}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "ℓ" => PRINTBR.reflLen cs
local notation "QQ" => PlaceSys.cutSys P hc

theorem Z_eq (r r' : P.Sl) (u : W) : (QQ).Z r r' u = (((P.LinP r r' u).ncard : ℕ) : ℝ) := rfl

theorem U_shift {r r' : P.Sl} (h : r ≤ r') {u : W} (hu : Le cs u c) : (QQ).U (P.shS r) (P.shS r') u = (QQ).U r r' u := by
  have := (QQ).U_equiv (isLen cs) (lenCls cs) (down cs c) P.shS (fun _ => rfl) 1 (fun u hu => by rw [one_mul, inv_one, mul_one]; exact hu) (fun r r' _ => by
    funext u
    rw [P.Z_symm hc P.sh P.h P.tm_sh 1 (by rw [mul_one, one_mul]) (-1) (by norm_num) (fun x => by
      rw [P.rt_sh, F16.Glue.geometricRepresentation_one_apply, neg_one_smul]) (r := r) (r' := r') rfl rfl u]
    simp [tauF]) h u hu
  rw [this]; simp [tauF]

omit [Fintype W] [DecidableEq W] in
theorem sh_mono [Finite W] (r : P.Sl) {i j : ℕ} (h : i ≤ j) : P.shS^[i] r ≤ P.shS^[j] r := by
  have : Monotone fun k => P.shS^[k] r := monotone_nat_of_le_succ fun k => by rw [Function.iterate_succ_apply']; exact P.sl_le _ (P.shS^[k] r).2
  exact this h

theorem Z_rec (r : P.Sl) {u : W} (hu : Le cs u c) {k : ℕ} (hk : ℓ u ≤ k) :
    (QQ).Z r (P.shS^[k + 1] r) u = conv ℓ ((QQ).Z r (P.shS^[k] r)) ((QQ).U r (P.shS r)) u := by
  have hU : ∀ j : ℕ, ∀ v, Le cs v c → (QQ).U (P.shS^[j] r) (P.shS^[j + 1] r) v = (QQ).U r (P.shS r) v := by
    intro j
    induction j with
    | zero => intro v _; rfl
    | succ j ih =>
      intro v hv
      have h := U_shift hc (sh_mono r (Nat.le_succ j)) hv
      rw [← Function.iterate_succ_apply' P.shS j r, ← Function.iterate_succ_apply' P.shS (j + 1) r] at h
      exact h.trans (ih v hv)
  rw [(QQ).U_spec (isLen cs) (down cs c) (sh_mono r (Nat.le_succ k)) hu (sh_mono r hk)]
  exact conv_congr fun v hv => ⟨rfl, hU k _ (down cs c u hu v hv).2⟩

variable [Nonempty P.X]

theorem zc_sl (S : SR P) {r : Set P.X} (hr : P.IsSl r) {w c' : W} (hc' : NF cs c') (h1 : P.rt '' Wn P r = σ w '' F16.positiveRoots cs)
    (h2 : w * c' * w⁻¹ = c) (k : ℕ) {v : W} (hv : Le cs v c') : zc cs c' k v = (QQ).Z ⟨r, hr⟩ (P.shS^[k] ⟨r, hr⟩) (w * v * w⁻¹) := by
  have hu : Le cs (w * v * w⁻¹) c := h2 ▸ (Le_conj w).2 hv
  rw [Z_eq hc, zform hc hr S k hu, lenCls cs]
  unfold zc
  refine za_congr (Ap_fin cs v) (fun b => σ w b) (F16.Glue.geometricRepresentation_apply_injective cs w).injOn ?_ (fun a _ b _ => by rw [← h2]; exact Ec_conj hc' w a b) k _
  ext b
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
    exact ⟨h1 ▸ ⟨a, ha1, rfl⟩, (Pe_conj w v a).2 ha2⟩
  · rintro ⟨hb1, hb2⟩
    rw [h1] at hb1
    obtain ⟨a, ha, rfl⟩ := hb1
    exact ⟨a, ⟨ha, (Pe_conj w v a).1 hb2⟩, rfl⟩

theorem zc_rec (S : SR P) {r : Set P.X} (hr : P.IsSl r) {w c' : W} (hc' : NF cs c') (h1 : P.rt '' Wn P r = σ w '' F16.positiveRoots cs)
    (h2 : w * c' * w⁻¹ = c) {k : ℕ} {v : W} (hv : Le cs v c') (hk : ℓ v ≤ k) :
    zc cs c' (k + 1) v = conv ℓ (zc cs c' k) (tauF w ((QQ).U ⟨r, hr⟩ (P.shS ⟨r, hr⟩))) v := by
  have hu : Le cs (w * v * w⁻¹) c := h2 ▸ (Le_conj w).2 hv
  rw [zc_sl hc S hr hc' h1 h2 (k + 1) hv, Z_rec hc ⟨r, hr⟩ hu (by rw [lenCls cs]; exact hk)]
  have e := congrFun (tau_conv (lenCls cs) w ((QQ).Z ⟨r, hr⟩ (P.shS^[k] ⟨r, hr⟩)) ((QQ).U ⟨r, hr⟩ (P.shS ⟨r, hr⟩))) v
  refine Eq.trans e.symm (conv_congr fun x hx => ⟨?_, rfl⟩)
  exact (zc_sl hc S hr hc' h1 h2 k (down cs c' v hv x hx).1).symm

theorem U_low (S : SR P) {r : Set P.X} (hr : P.IsSl r) {w c' : W} (hc' : NF cs c') (h1 : P.rt '' Wn P r = σ w '' F16.positiveRoots cs)
    (h2 : w * c' * w⁻¹ = c) {lam : TypeFn} (IH : ∀ v, Le cs v c' → v ≠ c' → Tb cs lam c' v) {v : W} (hv : Le cs v c') (hne : v ≠ c') :
    tauF w ((QQ).U ⟨r, hr⟩ (P.shS ⟨r, hr⟩)) v = onW cs lam v := by
  refine canc (cs := cs) (c := c') (k := ℓ c') (j := ℓ c') (fun u hu hj => ?_) v hv (len_lt hv hne)
  rw [← zc_rec hc S hr hc' h1 h2 hu hj.le]
  exact IH u hu (fun e => by rw [e] at hj; exact lt_irrefl _ hj) _ hj.le

omit [Nonempty P.X] in
/-- **The value at the top does not depend on the slice.** -/
theorem U_cmp {lam : TypeFn} (hlam : IsMult lam) {r r' : P.Sl} (h : r ≤ r') (e1 : ∀ u, Le cs u c → u ≠ c → (QQ).U r (P.shS r) u = onW cs lam u)
    (e2 : ∀ u, Le cs u c → u ≠ c → (QQ).U r' (P.shS r') u = onW cs lam u) : (QQ).U r (P.shS r) c = (QQ).U r' (P.shS r') c := by
  have hcc : Le cs c c := one_NC cs c
  have a1 := (QQ).U_mul (isLen cs) (down cs c) h ((QQ).le_shift r') c hcc
  have a2 := (QQ).U_mul (isLen cs) (down cs c) ((QQ).le_shift r) (P.shS.monotone h) c hcc
  have a3 : conv ℓ ((QQ).U r (P.shS r)) ((QQ).U (P.shS r) (P.shS r')) c = conv ℓ ((QQ).U r (P.shS r)) ((QQ).U r r') c :=
    conv_congr fun v hv => ⟨rfl, U_shift hc h (down cs c c hcc v hv).2⟩
  have hA : (QQ).U r r' 1 = 1 := (QQ).U_one (isLen cs) h
  rw [a3, conv_L hA e1] at a2
  rw [conv_R hA e2, conv_comm (lenCls cs) _ _ (onW_cls cs hlam)] at a1
  linarith

include hc in
/-- **The value of an irreducible group**: one number `x` for all standard words, and the recursion at the top if `lam` has the value `x`. -/
theorem irr_val (S : SR P) (hPG : ∀ r, P.IsSl r ↔ GSl P r) {lam : TypeFn} (hlam : IsMult lam) {l0 : List B} (h0 : P2BJVP.IsStdWord l0) (h2 : cs.wordProd l0 = c)
    {r0 : Set P.X} (hr0 : GSl P r0) (h1 : P.rt '' Wn P r0 = F16.positiveRoots cs)
    (IH : ∀ l, P2BJVP.IsStdWord l → ∀ v, Le cs v (cs.wordProd l) → v ≠ cs.wordProd l → Tb cs lam (cs.wordProd l) v) :
    ∃ x : ℝ, ∀ l, P2BJVP.IsStdWord l → IsVal cs (cs.wordProd l) x ∧ (onW cs lam (cs.wordProd l) = x → Tb cs lam (cs.wordProd l) (cs.wordProd l)) := by
  have hs0 := (hPG r0).2 hr0
  have low : ∀ {r : Set P.X} (hr : P.IsSl r) {l : List B} (_ : P2BJVP.IsStdWord l) {w : W} (_ : P.rt '' Wn P r = σ w '' F16.positiveRoots cs)
      (_ : w * cs.wordProd l * w⁻¹ = c) (u : W), Le cs u c → u ≠ c → (QQ).U ⟨r, hr⟩ (P.shS ⟨r, hr⟩) u = onW cs lam u := by
    intro r hr l hl w h3 h4 u hu hne
    have e : w * (w⁻¹ * u * w) * w⁻¹ = u := by group
    have h5 : Le cs (w⁻¹ * u * w) (cs.wordProd l) := by rw [← Le_conj w, h4, e]; exact hu
    have := U_low hc S hr (cox_fix cs hl) h3 h4 (IH l hl) h5 (fun h => hne (by rw [← e, h, h4]))
    unfold tauF at this
    rw [e] at this
    rw [this, ← onW_cls cs hlam w, e]
  have h1' : P.rt '' Wn P r0 = σ (1 : W) '' F16.positiveRoots cs := by
    rw [h1]; ext v
    constructor
    · intro hv; exact ⟨v, hv, F16.Glue.geometricRepresentation_one_apply cs v⟩
    · rintro ⟨b, hb, rfl⟩; rwa [F16.Glue.geometricRepresentation_one_apply]
  refine ⟨(QQ).U ⟨r0, hs0⟩ (P.shS ⟨r0, hs0⟩) c, fun l hl => ?_⟩
  have hcl := cox_fix cs hl
  obtain ⟨r, hsub, hr, w, h3, h4⟩ := all_words hc S hPG h0 hl hr0 h1 h2
  have hs := (hPG r).2 hr
  have hx := U_cmp hc hlam (r := ⟨r, hs⟩) (r' := ⟨r0, hs0⟩) hsub (low hs hl h3 h4) (low hs0 h0 h1' (by rw [h2]; group))
  have htop : tauF w ((QQ).U ⟨r, hs⟩ (P.shS ⟨r, hs⟩)) (cs.wordProd l) = (QQ).U ⟨r0, hs0⟩ (P.shS ⟨r0, hs0⟩) c := by
    unfold tauF; rw [h4, hx]
  classical
  have hlen : ℓ (cs.wordProd l) = Fintype.card B := len_cox cs hcl
  refine ⟨⟨_, fun v hv => zc_rec hc S hs hcl h3 h4 hv ?_, htop⟩, fun hval k hk => ?_⟩
  · have hv' : ℓ v + ℓ (v⁻¹ * cs.wordProd l) = ℓ (cs.wordProd l) := hv
    omega
  · rw [zc_rec hc S hs hcl h3 h4 (one_NC cs _) hk]
    refine conv_congr fun v hv => ⟨rfl, ?_⟩
    have hv' := (down cs _ _ (one_NC cs _) v hv).2
    by_cases hne : v⁻¹ * cs.wordProd l = cs.wordProd l
    · rw [hne, htop, hval]
    · exact U_low hc S hs hcl h3 h4 (IH l hl) hv' hne

include hc in
/-- **The bound at the top** for an irreducible group. -/
theorem irr_bd (S : SR P) {r : Set P.X} (hr : P.IsSl r) {w c' : W} (hc' : NF cs c') (h1 : P.rt '' Wn P r = σ w '' F16.positiveRoots cs)
    (h2 : w * c' * w⁻¹ = c) : Ib cs c' c' := by
  classical
  intro C hC hn
  have h3 : ∀ b ∈ F16.positiveRoots cs, ∃ y, y ∈ Wn P r ∧ P.rt y = σ w b := fun b hb => by
    obtain ⟨y, hy, e⟩ : σ w b ∈ P.rt '' Wn P r := h1 ▸ ⟨b, hb, rfl⟩
    exact ⟨y, hy, e⟩
  choose! pl hp1 hp2 using h3
  let g : (B →₀ ℝ) × ℕ → P.X := fun x => P.sh^[x.2] (pl x.1)
  have hinj : Set.InjOn g C := by
    rintro ⟨b, i⟩ hb ⟨b', j⟩ hb' h
    have m1 := hp1 b (hC _ hb).1
    have m2 := hp1 b' (hC _ hb').1
    have h' : P.sh^[i] (pl b) = P.sh^[j] (pl b') := h
    have hij : i = j := by
      have a1 := (mem_it hr m1 i (j + 1)).1 (h' ▸ (mem_it hr m2 j (j + 1)).2 (by omega))
      have a2 := (mem_it hr m2 j (i + 1)).1 (h' ▸ (mem_it hr m1 i (i + 1)).2 (by omega))
      omega
    subst hij
    have h4 := congrArg P.rt (P.sh.injective.iterate i h')
    rw [hp2 b (hC _ hb).1, hp2 b' (hC _ hb').1] at h4
    rw [F16.Glue.geometricRepresentation_apply_injective cs w h4]
  have h5 := (P.card_le hc (one_NC cs c) (C := C.image g) (fun x _ => Pe_top hc _) ?_).1
  · rw [Finset.card_image_of_injOn hinj, ← h2, lenCls cs] at h5
    exact h5
  · intro x hx y hy hne hle
    obtain ⟨⟨b, i⟩, hb, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨⟨b', j⟩, hb', rfl⟩ := Finset.mem_image.1 hy
    have m1 := hp1 b (hC _ hb).1
    have m2 := hp1 b' (hC _ hb').1
    by_contra h0
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := (RR_iff hc hr S m1 m2 i j).2 ⟨hlt, h0⟩
      rw [hp2 b (hC _ hb).1, hp2 b' (hC _ hb').1] at this
      refine hn _ hb _ hb' ?_
      unfold RR at this ⊢
      simpa only [← h2, Ec_conj hc'] using this
    · exact h0 (S.s1 _ _ heq hne)

end Irr
end CONECOUNT

/-! ## Part 9: products of groups -/

namespace CONECOUNT
open JALL PRINTBR

/-- A matrix that is not irreducible splits. -/
theorem split_ex {B : Type} (M : CoxeterMatrix B) (hB : Nonempty B) (h : ¬ F16.IsIrreducible M) : ∃ K : Set B, K.Nonempty ∧ Kᶜ.Nonempty ∧ ∀ i ∈ K, ∀ j ∉ K, M i j = 2 := by
  have ⟨b0⟩ := hB
  refine ⟨{b | (F16.coxeterGraph M).Reachable b0 b}, ⟨b0, SimpleGraph.Reachable.refl _⟩, ?_, ?_⟩
  · by_contra hn
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hn
    have hr : ∀ b, (F16.coxeterGraph M).Reachable b0 b := fun b => (Set.eq_univ_iff_forall.1 hn b : _)
    exact h ⟨hB, ⟨fun a b => (hr a).symm.trans (hr b)⟩⟩
  · intro i hi j hj
    by_contra h2
    exact hj (SimpleGraph.Reachable.trans hi (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hj (e ▸ hi), Or.inl h2⟩)))

section Pr
variable {B1 B2 B W1 W2 W : Type} [Group W1] [Group W2] [Group W] {M1 : CoxeterMatrix B1} {M2 : CoxeterMatrix B2} {M : CoxeterMatrix B} {cs1 : CoxeterSystem M1 W1}
  {cs2 : CoxeterSystem M2 W2} {cs : CoxeterSystem M W} {ι1 : B1 → B} {φ1 : W1 →* W} {ι2 : B2 → B} {φ2 : W2 →* W}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "ℓ" => PRINTBR.reflLen cs

/-- A root of a product is a root of one factor. -/
theorem root_side (S : Sp cs1 cs2 cs ι1 φ1 ι2 φ2) {b : B →₀ ℝ} (hb : b ∈ F16.roots cs) :
    (∃ s : W1, cs1.IsReflection s ∧ F16.IsRootReflection cs b (φ1 s)) ∨ ∃ s : W2, cs2.IsReflection s ∧ F16.IsRootReflection cs b (φ2 s) := by
  obtain ⟨g, i, rfl⟩ := hb
  obtain ⟨x, y, rfl⟩ := S.surj g
  rcases S.cover i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · refine Or.inl ⟨x * cs1.simple j * x⁻¹, ⟨x, j, rfl⟩, φ1 x, ι1 j, ?_, by rw [map_mul, map_mul, map_inv, S.e1.simple]⟩
    show _ = σ (φ1 x * φ2 y) (F16.simpleRoot (ι1 j))
    rw [F16.Glue.geometricRepresentation_mul_apply, ← lm_simple ι1, S.a2]
  · refine Or.inr ⟨y * cs2.simple j * y⁻¹, ⟨y, j, rfl⟩, φ2 y, ι2 j, ?_, by rw [map_mul, map_mul, map_inv, S.e2.simple]⟩
    show _ = σ (φ1 x * φ2 y) (F16.simpleRoot (ι2 j))
    rw [S.comm, F16.Glue.geometricRepresentation_mul_apply, ← lm_simple ι2, S.a1]

variable [Fintype B] [Fintype W] [DecidableEq W] [Finite W1] [Finite W2] [Fintype B1] [Fintype B2]

theorem Pe_refl {b : B →₀ ℝ} (hb : b ∈ F16.roots cs) {s u : W} (hs : cs.IsReflection s) (h : F16.IsRootReflection cs b s) : Pe cs u b ↔ ℓ (s * u) + 1 = ℓ u := by
  rw [← mem_Ph_iff cs (u := u) (⟨b, hb⟩ : Rt cs) hs h]
  exact (mem_Ph cs (z := u) (b := (⟨b, hb⟩ : Rt cs))).symm

/-- The positive roots of a product. -/
theorem Ap_prod (S : Sp cs1 cs2 cs ι1 φ1 ι2 φ2) (x : W1) (y : W2) : Ap cs (φ1 x * φ2 y) = Ap cs (φ1 x) ∪ Ap cs (φ2 y) := by
  have l1 : ∀ s, ℓ (φ1 s * (φ1 x * φ2 y)) = ℓ (φ1 s * φ1 x) + ℓ (φ2 y) := fun s => by rw [← mul_assoc, ← map_mul φ1, S.len]
  have l2 : ∀ s, ℓ (φ2 s * (φ1 x * φ2 y)) = ℓ (φ1 x) + ℓ (φ2 s * φ2 y) := fun s => by
    rw [← mul_assoc, ← S.comm, mul_assoc, ← map_mul φ2, S.len]
  have hl := S.len x y
  ext b
  constructor
  · rintro ⟨h1, h2⟩
    rcases root_side S h1.1 with ⟨s, hs, hb⟩ | ⟨s, hs, hb⟩
    · refine Or.inl ⟨h1, (Pe_refl h1.1 (S.e1.refl hs) hb).2 ?_⟩
      have := (Pe_refl h1.1 (S.e1.refl hs) hb).1 h2
      rw [l1] at this; omega
    · refine Or.inr ⟨h1, (Pe_refl h1.1 (S.e2.refl hs) hb).2 ?_⟩
      have := (Pe_refl h1.1 (S.e2.refl hs) hb).1 h2
      rw [l2] at this; omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, fun v hv => h2 v ((S.fix x y v).1 hv).1⟩
    · exact ⟨h1, fun v hv => h2 v ((S.fix x y v).1 hv).2⟩

/-- **The product step**: the bound and the recursion at `c = c_1 c_2` from those at the smaller elements. -/
theorem prod_case (S : Sp cs1 cs2 cs ι1 φ1 ι2 φ2) {lam : TypeFn} (hlam : IsMult lam) {c1 : W1} {c2 : W2} (hc : NF cs (φ1 c1 * φ2 c2))
    (p1 : 0 < ℓ (φ1 c1)) (p2 : 0 < ℓ (φ2 c2)) (H1 : ∀ u, Le cs u (φ1 c1 * φ2 c2) → u ≠ φ1 c1 * φ2 c2 → Ib cs (φ1 c1 * φ2 c2) u)
    (H2 : ∀ u, Le cs u (φ1 c1 * φ2 c2) → u ≠ φ1 c1 * φ2 c2 → Tb cs lam (φ1 c1 * φ2 c2) u) :
    Ib cs (φ1 c1 * φ2 c2) (φ1 c1 * φ2 c2) ∧ Tb cs lam (φ1 c1 * φ2 c2) (φ1 c1 * φ2 c2) := by
  classical
  have := Fintype.ofFinite W1
  have := Fintype.ofFinite W2
  set c := φ1 c1 * φ2 c2 with hcdef
  have hlc : ℓ c = ℓ (φ1 c1) + ℓ (φ2 c2) := S.len c1 c2
  have o1 : ℓ (φ1 (1 : W1)) = 0 := by rw [map_one]; exact (isLen cs).one
  have o2 : ℓ (φ2 (1 : W2)) = 0 := by rw [map_one]; exact (isLen cs).one
  have le12 : ∀ x y, Le cs (φ1 x * φ2 y) c ↔ Le cs (φ1 x) (φ1 c1) ∧ Le cs (φ2 y) (φ2 c2) := by
    intro x y
    have := S.prod2.red (isLen cs) x c1 y c2
    unfold Le
    rw [map_mul, map_mul, map_inv, map_inv] at this
    exact this
  have le1 : ∀ x, Le cs (φ1 x) c ↔ Le cs (φ1 x) (φ1 c1) := by
    intro x
    have := le12 x 1
    rw [map_one, mul_one] at this
    rw [this]
    exact and_iff_left (by unfold Le; rw [(isLen cs).one, inv_one, one_mul, zero_add])
  have le2 : ∀ y, Le cs (φ2 y) c ↔ Le cs (φ2 y) (φ2 c2) := by
    intro y
    have := le12 1 y
    rw [map_one, one_mul] at this
    rw [this]
    exact and_iff_right (by unfold Le; rw [(isLen cs).one, inv_one, one_mul, zero_add])
  have ne1 : ∀ x, Le cs (φ1 x) (φ1 c1) → φ1 x ≠ c := fun x h e => by
    have h' : ℓ (φ1 x) + ℓ ((φ1 x)⁻¹ * φ1 c1) = ℓ (φ1 c1) := h
    rw [e] at h'; omega
  have ne2 : ∀ y, Le cs (φ2 y) (φ2 c2) → φ2 y ≠ c := fun x h e => by
    have h' : ℓ (φ2 x) + ℓ ((φ2 x)⁻¹ * φ2 c2) = ℓ (φ2 c2) := h
    rw [e] at h'; omega
  have top1 : Le cs (φ1 c1) (φ1 c1) := one_NC cs _
  have top2 : Le cs (φ2 c2) (φ2 c2) := one_NC cs _
  have hE : ∀ a b, Pe cs (φ1 c1) a → Pe cs (φ2 c2) b → Ec cs c a b = 0 ∧ Ec cs c b a = 0 := by
    intro a b ha hb
    constructor
    · refine Ek_zero cs _ (kin_spec cs hc).1 ((le1 c1).2 top1) ha ?_
      rwa [hcdef, inv_mul_cancel_left]
    · refine Ek_zero cs _ (kin_spec cs hc).1 ((le2 c2).2 top2) hb ?_
      rwa [hcdef, S.comm, inv_mul_cancel_left]
  have hdis : ∀ x y, Le cs (φ1 x) (φ1 c1) → Le cs (φ2 y) (φ2 c2) → ∀ a ∈ Ap cs (φ1 x), a ∉ Ap cs (φ2 y) := by
    intro x y hx hy a ha hb
    have h1 := (hE a a (Pe_mono hx ha.2) (Pe_mono hy hb.2)).1
    rw [Ec_self hc ha.1.1] at h1; norm_num at h1
  have zm : ∀ k x y, Le cs (φ1 x) (φ1 c1) → Le cs (φ2 y) (φ2 c2) → zc cs c k (φ1 x * φ2 y) = zc cs c k (φ1 x) * zc cs c k (φ2 y) := by
    intro k x y hx hy
    unfold zc
    rw [Ap_prod S, S.len]
    exact za_union (E := Ec cs c) (hdis x y hx hy) (fun a ha b hb => hE a b (Pe_mono hx ha.2) (Pe_mono hy hb.2)) (H1 _ ((le1 x).2 hx) (ne1 x hx)) (H1 _ ((le2 y).2 hy) (ne2 y hy))
  constructor
  · intro C hC hn
    have h1 := H1 _ ((le1 c1).2 top1) (ne1 c1 top1) (C.filter fun x => x.1 ∈ Ap cs (φ1 c1)) (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun x hx y hy => hn x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1)
    have h2 := H1 _ ((le2 c2).2 top2) (ne2 c2 top2) (C.filter fun x => x.1 ∉ Ap cs (φ1 c1)) (fun x hx => by
        have := hC x (Finset.mem_filter.1 hx).1
        rw [hcdef, Ap_prod S] at this
        exact this.resolve_left (Finset.mem_filter.1 hx).2)
      (fun x hx y hy => hn x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1)
    have h3 := Finset.card_filter_add_card_filter_not (s := C) (fun x => x.1 ∈ Ap cs (φ1 c1))
    omega
  · intro k hk
    let F : W → ℝ := fun g => if Le cs g c then zc cs c k g else 0
    have hF : ∀ x y, F (φ1 x * φ2 y) = F (φ1 x) * F (φ2 y) := by
      intro x y
      show (if Le cs (φ1 x * φ2 y) c then _ else _) = (if Le cs (φ1 x) c then _ else _) * (if Le cs (φ2 y) c then _ else _)
      by_cases hx : Le cs (φ1 x) (φ1 c1)
      · by_cases hy : Le cs (φ2 y) (φ2 c2)
        · rw [if_pos ((le12 x y).2 ⟨hx, hy⟩), if_pos ((le1 x).2 hx), if_pos ((le2 y).2 hy), zm k x y hx hy]
        · rw [if_neg (fun h => hy ((le12 x y).1 h).2), if_neg (fun h => hy ((le2 y).1 h)), mul_zero]
      · rw [if_neg (fun h => hx ((le12 x y).1 h).1), if_neg (fun h => hx ((le1 x).1 h)), zero_mul]
    have hFz : ∀ v, Le cs v c → conv ℓ F (onW cs lam) v = conv ℓ (zc cs c k) (onW cs lam) v := by
      intro v hv
      refine conv_congr fun u hu => ⟨?_, rfl⟩
      exact if_pos (down cs c v hv u hu).1
    have t1 := H2 _ ((le1 c1).2 top1) (ne1 c1 top1) k (by omega)
    have t2 := H2 _ ((le2 c2).2 top2) (ne2 c2 top2) k (by omega)
    rw [← hFz c (one_NC cs c), hcdef, S.prod2.conv (isLen cs) hF (fun x y => S.onW hlam x y), hFz _ ((le1 c1).2 top1), hFz _ ((le2 c2).2 top2), ← t1, ← t2]
    exact zm (k + 1) c1 c2 top1 top2

end Pr

/-- The two parts of a word of a product. -/
theorem word_split {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (K : Set B) (h : ∀ i ∈ K, ∀ j ∉ K, M i j = 2) {l : List B} (hl : P2BJVP.IsStdWord l) :
    ∃ (l1 : List K) (l2 : List ↥Kᶜ), P2BJVP.IsStdWord l1 ∧ P2BJVP.IsStdWord l2 ∧
      cs.wordProd l = F13.Para.psi cs K ((F13.restrictMatrix M K).toCoxeterSystem.wordProd l1) * F13.Para.psi cs Kᶜ ((F13.restrictMatrix M Kᶜ).toCoxeterSystem.wordProd l2) := by
  classical
  have S := sp_of_split cs K h
  have key : ∀ l : List B, ∃ (l1 : List K) (l2 : List ↥Kᶜ), l1.map Subtype.val = l.filter (fun i => i ∈ K) ∧ l2.map Subtype.val = l.filter (fun i => i ∉ K) ∧
      cs.wordProd l = F13.Para.psi cs K ((F13.restrictMatrix M K).toCoxeterSystem.wordProd l1) * F13.Para.psi cs Kᶜ ((F13.restrictMatrix M Kᶜ).toCoxeterSystem.wordProd l2) := by
    intro l
    induction l with
    | nil => exact ⟨[], [], rfl, rfl, by simp⟩
    | cons i l ih =>
      obtain ⟨l1, l2, h1, h2, h3⟩ := ih
      by_cases hi : i ∈ K
      · refine ⟨⟨i, hi⟩ :: l1, l2, ?_, ?_, ?_⟩
        · rw [List.map_cons, h1, List.filter_cons_of_pos (by simpa using hi)]
        · rw [h2, List.filter_cons_of_neg (by simpa using hi)]
        · rw [cs.wordProd_cons, h3, CoxeterSystem.wordProd_cons, map_mul, S.e1.simple, mul_assoc]
      · refine ⟨l1, ⟨i, hi⟩ :: l2, ?_, ?_, ?_⟩
        · rw [h1, List.filter_cons_of_neg (by simpa using hi)]
        · rw [List.map_cons, h2, List.filter_cons_of_pos (by simpa using hi)]
        · rw [cs.wordProd_cons, h3, CoxeterSystem.wordProd_cons, map_mul, ← mul_assoc, ← mul_assoc, S.comm, S.e2.simple]
  obtain ⟨l1, l2, h1, h2, h3⟩ := key l
  refine ⟨l1, l2, ⟨List.Nodup.of_map Subtype.val (by rw [h1]; exact hl.1.filter _), fun i => ?_⟩, ⟨List.Nodup.of_map Subtype.val (by rw [h2]; exact hl.1.filter _), fun i => ?_⟩, h3⟩
  · have : i.1 ∈ l1.map Subtype.val := by rw [h1, List.mem_filter]; exact ⟨hl.2 _, decide_eq_true i.2⟩
    obtain ⟨j, hj, e⟩ := List.mem_map.1 this
    rwa [← Subtype.ext e]
  · have : i.1 ∈ l2.map Subtype.val := by rw [h2, List.mem_filter]; exact ⟨hl.2 _, decide_eq_true (show (i.1 : B) ∉ K from i.2)⟩
    obtain ⟨j, hj, e⟩ := List.mem_map.1 this
    rwa [← Subtype.ext e]

end CONECOUNT

/-! ## Part 10: the places of an irreducible group -/

namespace CONECOUNT
open JALL PRINTBR F16

section Pla
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
  {c : W} (P : PlaceSys cs c) (f : {x : ℤ × B // FANPLACE.Pl χ x} ≃ P.X)
  (hcc : c = χ.prod true * χ.prod false) (hc : NF cs c) (htm : ∀ x, P.tm (f x) = x.1.1) (hrt : ∀ x, P.rt (f x) = FANPLACE.dd χ x.1) (hh : P.h = χ.order)

local notation "GG" => SGINST.gal cs χ hM

include hM hcc hc htm hrt hh in
/-- The places of an irreducible group satisfy the sign rule. -/
theorem sr_places : SR P := by
  have hE : ∀ x y, 2 * P.E x y = (GG).B ((GG).X (th cs χ P f y).2) (th cs χ P f x).2 := fun x y => by
    rw [← E_bridge cs χ hM P f hcc hc hrt x y, (GG).symm]; rfl
  have hm : ∀ x, (th cs χ P f x).2 ∈ (GG).Fr (P.tm x) := fun x => by
    rw [← th_tm cs χ P f htm x]
    exact FANPLACE.mem_fr cs χ hM (x := (f.symm x).1) (f.symm x).2
  have hh' : (((GG).h : ℕ) : ℤ) = P.h := by rw [hh, SGINST.gal_h]
  refine ⟨fun x y h hne => ?_, fun x y h1 h2 => ?_, fun x y h1 h2 => ?_⟩
  · have := (GG).wt_orth (hm y) (h ▸ hm x) (fun e => hne (th_inj cs χ P f (Prod.ext (by rw [th_tm cs χ P f htm, th_tm cs χ P f htm, h]) e.symm)))
    rw [← hE] at this; linarith
  · have := (GG).wt_pos (hm y) h1 (by rw [hh']; omega) (hm x)
    rw [← hE] at this; linarith
  · have := (GG).wt_nonpos (hm y) (by rw [hh']; omega) h1 (hm x)
    rw [← hE] at this; linarith

include hM htm hrt hh in
/-- The window of the slice `{t < 0}` is the positive system. -/
theorem win_zero : P.rt '' Wn P {x | P.tm x < 0} = positiveRoots cs := by
  obtain ⟨ω, hω⟩ := F73.Bridge.exists_fundamentalWeights cs
  have hF := (FANPLACE.frame B W M cs hM χ ω hω 0).2.2.1
  ext v
  have h0 : (∃ b ∈ positiveRoots cs, v = F16.CoxeterSystem.geometricRepresentation cs (FANPLACE.Fs χ 0) b) ↔ v ∈ positiveRoots cs := by
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [FANPLACE.Fs_zero, F16.Glue.geometricRepresentation_one_apply]; exact hb
    · intro hv
      exact ⟨v, hv, by rw [FANPLACE.Fs_zero, F16.Glue.geometricRepresentation_one_apply]⟩
  rw [← h0, hF v]
  constructor
  · rintro ⟨x, ⟨⟨y, hy, rfl⟩, h2⟩, rfl⟩
    have hy' : P.tm y < 0 := hy
    have h2' : ¬ P.tm (P.sh y) < 0 := h2
    have e1 := htm (f.symm (P.sh y))
    have e2 := hrt (f.symm (P.sh y))
    rw [f.apply_symm_apply] at e1 e2
    have h3 := P.tm_sh y
    exact ⟨(f.symm (P.sh y)).1, (f.symm (P.sh y)).2, by omega, by omega, e2⟩
  · rintro ⟨x, hx, h1, h2, rfl⟩
    refine ⟨f ⟨x, hx⟩, ⟨⟨P.sh.symm (f ⟨x, hx⟩), ?_, P.sh.apply_symm_apply _⟩, ?_⟩, hrt _⟩
    · have h3 := P.tm_sh (P.sh.symm (f ⟨x, hx⟩))
      rw [P.sh.apply_symm_apply, htm] at h3
      have h4 : x.1 = P.tm (P.sh.symm (f ⟨x, hx⟩)) + P.h := h3
      show P.tm _ < 0
      omega
    · show ¬ P.tm (f ⟨x, hx⟩) < 0
      rw [htm]; exact not_lt.2 h1

end Pla

theorem fin_time {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {c : W} (P : PlaceSys cs c) (hsl : ∀ p : ℤ, P.IsSl {x | P.tm x < p}) (t : ℤ) :
    {x | P.tm x = t}.Finite := by
  refine (P.sl_fin _ _ (hsl t) (hsl (t + 1))).subset fun x hx => ?_
  have hx' : P.tm x = t := hx
  exact ⟨show P.tm x < t + 1 by omega, show ¬ P.tm x < t by omega⟩

/-- **An irreducible group**: the bound at the top, one value for all standard words, and the recursion at the top for a `lam` with this value. -/
theorem irr_all {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) {lam : TypeFn} (hlam : IsMult lam)
    (IH : ∀ l, P2BJVP.IsStdWord l → ∀ v, Le cs v (cs.wordProd l) → v ≠ cs.wordProd l → Tb cs lam (cs.wordProd l) v) :
    (∃ x : ℝ, ∀ l, P2BJVP.IsStdWord l → IsVal cs (cs.wordProd l) x ∧ (onW cs lam (cs.wordProd l) = x → Tb cs lam (cs.wordProd l) (cs.wordProd l))) ∧
      ∀ l, P2BJVP.IsStdWord l → Ib cs (cs.wordProd l) (cs.wordProd l) := by
  classical
  obtain ⟨χ⟩ := exists_col cs
  obtain ⟨l0, hn, hmem, P, sg, f, ⟨hcc, htm, hrt⟩, hsl, hh, -⟩ := exists_places cs hM χ
  have h0 : P2BJVP.IsStdWord l0 := ⟨hn, hmem⟩
  have hc := cox_fix cs h0
  have hh' : P.h = χ.order := by rw [hh, hcc]; rfl
  have S := sr_places cs χ hM P f hcc hc htm hrt hh'
  have hw := win_zero cs χ hM P f htm hrt hh'
  let Q : PlaceSys cs (cs.wordProd l0) := genP hc P (fin_time P hsl)
  have SQ : SR Q := ⟨S.s1, S.s2, S.s3⟩
  have hPG : ∀ r, Q.IsSl r ↔ GSl Q r := fun r => Iff.rfl
  have hr0 : GSl Q {x | Q.tm x < 0} := GSl_time Q 0
  have hw' : Q.rt '' Wn Q {x | Q.tm x < 0} = positiveRoots cs := hw
  have hne : Nonempty Q.X := by
    obtain ⟨i⟩ := hM.1
    obtain ⟨x, -⟩ : simpleRoot i ∈ Q.rt '' Wn Q {x | Q.tm x < 0} := hw' ▸ simple_pos cs i
    exact ⟨x⟩
  refine ⟨irr_val hc SQ hPG hlam h0 rfl hr0 hw' IH, fun l hl => ?_⟩
  obtain ⟨r, -, hr, w, h3, h4⟩ := all_words hc SQ hPG h0 hl hr0 hw' rfl
  exact irr_bd hc SQ ((hPG r).2 hr) (cox_fix cs hl) h3 h4

end CONECOUNT

/-! ## Part 11: the function `Λ` on the types, the induction on the rank, the integrality -/

namespace CONECOUNT
open JALL PRINTBR F16

/-- `x` is the value of the Coxeter group of the matrix `M` at each standard word. -/
def GV (B : Type) (M : CoxeterMatrix B) (x : ℝ) : Prop :=
  ∀ [Fintype B] [Fintype M.Group] [DecidableEq M.Group] (l : List B), P2BJVP.IsStdWord l → IsVal M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) x

/-- The value of an irreducible type. -/
noncomputable def gv : TypeFn := fun B M => Classical.epsilon (GV B M)

theorem GV_tr {B B' : Type} (e : B ≃ B') (M : CoxeterMatrix B) (M' : CoxeterMatrix B') (h : ∀ i j, M' (e i) (e j) = M i j) {x : ℝ} (hx : GV B M x) : GV B' M' x := by
  classical
  intro i1 i2 i3 l' hl'
  obtain ⟨φ, E⟩ := exists_emb M'.toCoxeterSystem M.toCoxeterSystem e.symm e.symm.injective fun i j => by
    have := h (e.symm i) (e.symm j); simpa using this.symm
  obtain ⟨ψ, E'⟩ := exists_emb M.toCoxeterSystem M'.toCoxeterSystem e e.injective h
  have f1 : Finite M.Group := Finite.of_injective _ E'.hom_inj
  let : Fintype M.Group := Fintype.ofFinite _
  let : Fintype B := Fintype.ofEquiv B' e.symm
  have hl : P2BJVP.IsStdWord (l'.map e.symm) := ⟨hl'.1.map e.symm.injective, fun i => List.mem_map.2 ⟨e i, hl'.2 _, e.symm_apply_apply i⟩⟩
  have h1 := hx _ hl
  have h2 := cox_fix M.toCoxeterSystem hl
  rw [← E.word] at h1 h2
  exact h1.tr E (Fintype.card_congr e.symm) h2 (cox_fix _ hl')

theorem gv_iso {B B' : Type} (e : B ≃ B') (M : CoxeterMatrix B) (M' : CoxeterMatrix B') (h : ∀ i j, M' (e i) (e j) = M i j) : gv B' M' = gv B M := by
  have : GV B' M' = GV B M := funext fun x => propext ⟨GV_tr e.symm M' M fun i j => by
    have := h (e.symm i) (e.symm j); simpa using this.symm, GV_tr e M M' h⟩
  unfold gv; rw [this]

/-- The value of a type function at a Coxeter element. -/
theorem onW_top {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {lam : TypeFn} (hlam : IsMult lam) {l : List B} (hl : P2BJVP.IsStdWord l) :
    onW cs lam (cs.wordProd l) = lam B M := by
  classical
  have h := (IsT_word cs hl.1 1).typeOf
  rw [one_mul, inv_one, mul_one] at h
  rw [onW_eq cs hlam h]
  exact (hlam.iso (Equiv.subtypeUnivEquiv (p := fun i => i ∈ l) hl.2) (F13.restrictMatrix M {i | i ∈ l}) M (finK cs _) fun _ _ => rfl).symm

/-- The two statements for all groups of rank less than `n`. -/
def Hyp (lam : TypeFn) (n : ℕ) : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), Fintype.card B < n → ∀ l, P2BJVP.IsStdWord l →
    Ib cs (cs.wordProd l) (cs.wordProd l) ∧ Tb cs lam (cs.wordProd l) (cs.wordProd l)

/-- **Lemma 2 of the source at work**: below `c` the statements come from the groups of smaller rank. -/
theorem below {lam : TypeFn} (hlam : IsMult lam) {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (ih : Hyp lam (Fintype.card B))
    {l : List B} (hl : P2BJVP.IsStdWord l) {u : W} (hu : Le cs u (cs.wordProd l)) (hne : u ≠ cs.wordProd l) : Ib cs (cs.wordProd l) u ∧ Tb cs lam (cs.wordProd l) u := by
  classical
  obtain ⟨t, r, hr, rfl, hs⟩ := frameNC cs hl hu
  set K : Set B := {i | i ∈ r} with hK
  have := finK cs K
  let : Fintype (F13.restrictMatrix M K).Group := Fintype.ofFinite _
  obtain ⟨r', hr'⟩ := F13.Para.exists_lift_list K r fun i hi => hi
  have hstd : P2BJVP.IsStdWord r' := by
    refine ⟨List.Nodup.of_map Subtype.val (by rw [hr']; exact hr), fun i => ?_⟩
    have h1 : i.1 ∈ r'.map Subtype.val := by rw [hr']; exact i.2
    obtain ⟨j, hj, h2⟩ := List.mem_map.mp h1
    rwa [← Subtype.ext h2]
  have E := kEmb cs K
  have hw : F13.Para.psi cs K ((F13.restrictMatrix M K).toCoxeterSystem.wordProd r') = cs.wordProd r := by rw [E.word, hr']
  have hcard : Fintype.card K < Fintype.card B := by
    have := len_lt hu hne
    rwa [lenCls cs, ← hw, E.len, len_cox _ (cox_fix _ hstd), len_cox cs (cox_fix cs hl)] at this
  obtain ⟨i1, i2⟩ := ih K _ _ (F13.restrictMatrix M K).toCoxeterSystem hcard r' hstd
  rw [← hw] at hu hs ⊢
  exact ⟨Ib_tr E (cox_fix cs hl) (cox_fix _ hstd) hu hs i1, Tb_tr E hlam (cox_fix cs hl) (cox_fix _ hstd) hu hs i2⟩

/-- **The induction on the rank.** -/
theorem main_ind {lam : TypeFn} (hlam : IsMult lam) (hv : ∀ (B : Type) (M : CoxeterMatrix B), IsIrreducible M → lam B M = gv B M) : ∀ n, Hyp lam n := by
  intro n
  induction n with
  | zero => intro B W _ _ _ _ M cs h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro B W i1 i2 i3 i4 M cs hn l hl
  have ihB : Hyp lam (Fintype.card B) := fun B' W' _ _ _ _ M' cs' h => ih B' W' M' cs' (by omega)
  have hc := cox_fix cs hl
  rcases isEmpty_or_nonempty B with hB | hB
  · have hl0 : l = [] := by
      cases l with
      | nil => rfl
      | cons a _ => exact hB.elim a
    subst hl0
    rw [cs.wordProd_nil]
    refine ⟨fun C hC _ => ?_, fun k _ => ?_⟩
    · have : C = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨g, i, -⟩ := (hC x hx).1.1
        exact hB.elim i
      rw [this]; exact Nat.zero_le _
    · rw [conv_one (isLen cs), zc_one, zc_one, onW_one hlam cs, one_mul]
  · by_cases hirr : IsIrreducible M
    · obtain ⟨⟨x, hx⟩, hb⟩ := irr_all cs hirr hlam fun l hl v hv hne => (below hlam cs ihB hl hv hne).2
      refine ⟨hb l hl, (hx l hl).2 ?_⟩
      rw [onW_top cs hlam hl, hv B M hirr]
      have hG : GV B M x := by
        intro j1 j2 j3 l' hl'
        obtain ⟨φ, E⟩ := exists_emb M.toCoxeterSystem cs id Function.injective_id fun _ _ => rfl
        have h1 := (hx l' hl').1
        have h2 := cox_fix cs hl'
        have h3 : φ (M.toCoxeterSystem.wordProd l') = cs.wordProd l' := by rw [E.word, List.map_id]
        rw [← h3] at h1 h2
        have e : j1 = i1 := Subsingleton.elim _ _
        subst e
        exact h1.tr E rfl h2 (cox_fix _ hl')
      have hex : ∃ y, GV B M y := by refine ⟨x, ?_⟩; exact @hG
      have hG' : GV B M (gv B M) := by exact @Classical.epsilon_spec ℝ (GV B M) hex
      classical
      have := fin_grp cs
      let : Fintype M.Group := Fintype.ofFinite _
      exact (hG' l hl).uniq (hG l hl)
    · classical
      obtain ⟨K, hK1, hK2, hK⟩ := split_ex M hB hirr
      have S := sp_of_split cs K hK
      obtain ⟨l1, l2, h1, h2, h3⟩ := word_split cs K hK hl
      have := finK cs K
      have := finK cs Kᶜ
      have H := fun u hu hne => below hlam cs ihB hl (u := u) hu hne
      rw [h3] at hc H ⊢
      have : Nonempty K := hK1.to_subtype
      have : Nonempty ↥Kᶜ := hK2.to_subtype
      refine prod_case S hlam hc ?_ ?_ (fun u hu hne => (H u hu hne).1) (fun u hu hne => (H u hu hne).2)
      · rw [S.e1.len, len_cox _ (cox_fix _ h1)]; exact Fintype.card_pos
      · rw [S.e2.len, len_cox _ (cox_fix _ h2)]; exact Fintype.card_pos

/-- **Proposition 15 in the intrinsic form**: the recursion at each `u ≤ c`. -/
theorem all_Tb {lam : TypeFn} (hlam : IsMult lam) (hv : ∀ (B : Type) (M : CoxeterMatrix B), IsIrreducible M → lam B M = gv B M) {B W : Type} [Fintype B] [Group W] [Fintype W]
    [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {l : List B} (hl : P2BJVP.IsStdWord l) {u : W} (hu : Le cs u (cs.wordProd l)) : Tb cs lam (cs.wordProd l) u := by
  by_cases hne : u = cs.wordProd l
  · rw [hne]; exact (main_ind hlam hv _ B W M cs (Nat.lt_succ_self _) l hl).2
  · exact (below hlam cs (main_ind hlam hv _) hl hu hne).2

/-- The integers in the reals. -/
noncomputable abbrev ZZ : Subring ℝ := (Int.castRingHom ℝ).range

/-- **Integrality** of a function `F` with `z' = z * F` below `c`, for integral `z`, `z'` with `z(1) = 1`. -/
theorem int_F {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {c : W} {z z' F : W → ℝ} (h1 : z 1 = 1) (hz : ∀ v, z v ∈ ZZ)
    (hz' : ∀ v, z' v ∈ ZZ) (h : ∀ v, Le cs v c → z' v = conv (PRINTBR.reflLen cs) z F v) : ∀ (n : ℕ) (v : W), Le cs v c → PRINTBR.reflLen cs v = n → F v ∈ ZZ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv hn
    have e := h v hv
    unfold conv at e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : W)), if_pos (by rw [(isLen cs).one, inv_one, one_mul, zero_add]), h1, inv_one, one_mul, one_mul] at e
    rw [← sub_eq_iff_eq_add] at e
    rw [← e]
    refine ZZ.sub_mem (hz' v) (ZZ.sum_mem fun u hu => ?_)
    split_ifs with hl
    · refine ZZ.mul_mem (hz u) (ih _ ?_ _ (down cs c v hv u hl).2 rfl)
      have : PRINTBR.reflLen cs u ≠ 0 := fun h0 => (Finset.mem_erase.1 hu).1 ((isLen cs).eq_one _ h0)
      omega
    · exact ZZ.zero_mem

theorem lam_int {lam : TypeFn} (hlam : IsMult lam) (hv : ∀ (B : Type) (M : CoxeterMatrix B), IsIrreducible M → lam B M = gv B M) (B : Type) (M : CoxeterMatrix B) (hf : Finite M.Group) :
    ∃ a : ℤ, lam B M = a := by
  classical
  have hB := fin_ix hf
  let := Fintype.ofFinite B
  let := Fintype.ofFinite M.Group
  obtain ⟨l, hl⟩ := exists_std B
  have hz : ∀ k v, zc M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) k v ∈ ZZ := fun k v => by
    refine RingHom.mem_range.2 ⟨((ZA (Ec M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) (Ap M.toCoxeterSystem v) k (PRINTBR.reflLen M.toCoxeterSystem v)).ncard : ℤ), ?_⟩
    unfold zc za
    simp
  have hle : ∀ v, Le M.toCoxeterSystem v (M.toCoxeterSystem.wordProd l) → PRINTBR.reflLen M.toCoxeterSystem v ≤ PRINTBR.reflLen M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) := fun v h => by
    unfold Le at h; omega
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 <| int_F M.toCoxeterSystem (zc_one _ _ _) (hz _) (hz _) (fun v hv' => all_Tb hlam hv M.toCoxeterSystem hl hv' _ (hle v hv')) _ _ (one_NC _ _) rfl
  rw [onW_top _ hlam hl] at ha
  exact ⟨a, by simpa using ha.symm⟩

/-- **Proposition 15 of the source at the slice `s_0`** of a place system of the places of W: the premise `hLam` of `count_of_lam`. -/
theorem hLam_true {lam : TypeFn} (hlam : IsMult lam) (hv : ∀ (B : Type) (M : CoxeterMatrix B), IsIrreducible M → lam B M = gv B M) {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {l : List B} (hn : l.Nodup) (hmem : ∀ i, i ∈ l)
    (P : PlaceSys cs (cs.wordProd l)) (hsl : ∀ p : ℤ, P.IsSl {x | P.tm x < p}) (f : {x : ℤ × B // FANPLACE.Pl χ x} ≃ P.X) (hcc : cs.wordProd l = χ.prod true * χ.prod false)
    (hh : P.h = χ.order) (htm : ∀ x, P.tm (f x) = x.1.1) (hrt : ∀ x, P.rt (f x) = FANPLACE.dd χ x.1) {u : W} (hu : Le cs u (cs.wordProd l)) :
    (P.cutSys (cox_fix cs ⟨hn, hmem⟩)).U (P.slice hsl 0) (P.shS (P.slice hsl 0)) u = onW cs lam u := by
  have hc : NF cs (cs.wordProd l) := cox_fix cs ⟨hn, hmem⟩
  have S := sr_places cs χ hM P f hcc hc htm hrt hh
  have hs : (P.slice hsl 0).1 = {x | P.tm x < 0} := by
    show {x | P.tm x < ((0 : ℕ) : ℤ)} = _
    rw [Nat.cast_zero]
  have hw : P.rt '' Wn P (P.slice hsl 0).1 = F16.CoxeterSystem.geometricRepresentation cs (1 : W) '' positiveRoots cs := by
    rw [hs, win_zero cs χ hM P f htm hrt hh]
    ext v
    constructor
    · intro hv; exact ⟨v, hv, F16.Glue.geometricRepresentation_one_apply cs v⟩
    · rintro ⟨b, hb, rfl⟩; rwa [F16.Glue.geometricRepresentation_one_apply]
  have hne : Nonempty P.X := by
    obtain ⟨i⟩ := hM.1
    obtain ⟨x, -⟩ : simpleRoot i ∈ P.rt '' Wn P {x | P.tm x < 0} := win_zero cs χ hM P f htm hrt hh ▸ simple_pos cs i
    exact ⟨x⟩
  have key := canc (cs := cs) (c := cs.wordProd l) (k := PRINTBR.reflLen cs (cs.wordProd l)) (j := PRINTBR.reflLen cs (cs.wordProd l) + 1)
    (F := tauF 1 ((P.cutSys hc).U (P.slice hsl 0) (P.shS (P.slice hsl 0)))) (H := onW cs lam) (fun v hv' hj => by
      rw [← all_Tb hlam hv cs ⟨hn, hmem⟩ hv' _ (Nat.lt_succ_iff.1 hj)]
      exact (zc_rec hc S (P.slice hsl 0).2 hc hw (by group) hv' (Nat.lt_succ_iff.1 hj)).symm) u hu (by
      have h : PRINTBR.reflLen cs u + PRINTBR.reflLen cs (u⁻¹ * cs.wordProd l) = PRINTBR.reflLen cs (cs.wordProd l) := hu
      omega)
  rw [← key]
  unfold tauF
  rw [one_mul, inv_one, mul_one]

def UNIT_FUSSCONE : Prop :=
  ∃ lam α ω : TypeFn, IsMult lam ∧ IsMult α ∧ IsMult ω ∧ (∀ (B : Type) (M : CoxeterMatrix B), Finite M.Group → ∃ a : ℤ, lam B M = a) ∧
    ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ∀ (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B), Fintype.card B ≤ m → FUSSFAN.Mdl cs χ m vt →
        (FUSSJ.numLinked cs χ m vt : ℝ) = Nat.card W * rpow (PRINTBR.reflLen cs) (onW cs lam) (m + 2 / (χ.order : ℝ)) (χ.prod true * χ.prod false) ∧
        (FUSSJ.numLinked cs χ m vt : ℝ) = Nat.card W * conv (PRINTBR.reflLen cs) (onW cs α) (npow (PRINTBR.reflLen cs) (onW cs ω) m) (χ.prod true * χ.prod false)

theorem unitProof_FUSSCONE : UNIT_FUSSCONE := by
  obtain ⟨lam, hlam, hv⟩ := exists_mult gv fun e M M' h => gv_iso e M M' h
  obtain ⟨α, ω, hα, hω, H⟩ := count_of_lam lam hlam
  refine ⟨lam, α, ω, hlam, hα, hω, lam_int hlam hv, ?_⟩
  intro B W _ _ _ _ _ M cs hM χ m vt hm hV
  obtain ⟨l, hn, hmem, P, hsl, f, ⟨hcc, hh, htm, hrt⟩, hmain⟩ := H B W M cs hM χ
  exact hmain (fun u hu => hLam_true hlam hv cs hM χ hn hmem P hsl f hcc hh htm hrt hu) m vt hm hV

end CONECOUNT
