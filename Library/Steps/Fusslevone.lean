/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Smallrows
public import Library.Steps.Fussflag
public import Library.Steps.Fusscone
public import Library.Steps.Fanlink
public import Library.Steps.Fanone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-! ## The statements -/

namespace FUSSLEVONE

open F1 F16 F74 FUSSPL VIII11M SMALLROWS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

def LkPairs (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Set (Set (Set ((ℤ × B) × (B →₀ ℝ))) × Set (Set ((ℤ × B) × (B →₀ ℝ)))) :=
  {p | p.1 ∈ Fcs χ st m ∧ p.2 ∈ Fcs χ st m ∧ Linked χ st m p.1 p.2}

def DblMax [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
  {K | ∃ c ∈ facets (Xi cs χ ω k), K = F74.coneOf (xiRay χ k) c}

def DblAll [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
  {K | ∃ c ∈ Xi cs χ ω k, K = F74.coneOf (xiRay χ k) c}

end Defs

def SAMEOBJ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ st : B → B, STAR cs χ st → ∀ (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B), 1 ≤ m → FUSSFAN.Mdl cs χ m vt → NW χ st m = FUSSJ.numLinked cs χ m vt) ∧
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B, FUSSFAN.Mdl cs χ 1 vt →
      ∀ v ∈ verts (cpf cs χ), ∀ v' ∈ verts (cpf cs χ), (mixedAdj cs χ ω k v v' ↔ FUSSFAN.LK cs χ 1 vt ⟨v.root, 1, v.pt⟩ ⟨v'.root, 1, v'.pt⟩)

/-- For each finite irreducible `W` with either two-colouring:
(a) `Fan_1` (all cones `τ(A, A')` of the linked pairs of facets of `CPF^(1)(W)`, and their faces) is a complete simplicial fan in the space `V × V` of dimension `2n`; its maximal cones are the
cones `τ(A, A')`, and each of them is simplicial of dimension `2n`;
(b) the vectors of the vertices in the two copies are not zero, and different vertices (or copies) span different rays;
(d) `N(W, 1) = #W Cat(W)^2`. -/
def LEVELONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (st : B → B), STAR cs χ st →
    (Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 * Fintype.card B ∧ VIII11J.IsCSFan (Fanm χ st 1) ∧ VIII11J.maxC (Fanm χ st 1) = Cns χ st 1 ∧
      ∀ T ∈ Cns χ st 1, IsSimp T (2 * Fintype.card B)) ∧
    (∀ (b : Bool), ∀ A ∈ Fcs χ st 1, ∀ v ∈ A, rv χ 1 b v ≠ 0 ∧ ∀ (b' : Bool), ∀ A' ∈ Fcs χ st 1, ∀ v' ∈ A',
      VIII11J.cone {rv χ 1 b v} = VIII11J.cone {rv χ 1 b' v'} → b = b' ∧ v = v') ∧
    ((∃ ω k, IsFundamentalWeights M ω ∧ IsDecoration cs χ k) ∧ ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      Set.BijOn (fun p => (tau χ 1 p.1 p.2 : Set ((B →₀ ℝ) × (B →₀ ℝ)))) (LkPairs χ st 1) (DblMax cs χ ω k) ∧ Fanm χ st 1 = DblAll cs χ ω k) ∧
    NW χ st 1 = Nat.card W * FANCOUNT.Cat χ ^ 2

def LINKSONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (st : B → B), STAR cs χ st →
    (∀ m : ℕ, 1 ≤ m → LKSPH χ st m) ∧ (∀ m : ℕ, 1 ≤ m → TOTAL χ st m) ∧
    ∃ Φ : ℕ → Polynomial ℚ, (∀ j m : ℕ, 1 ≤ m → j ≤ m → (FW χ st m j : ℚ) = (Φ j).eval (m : ℚ)) ∧
      ∀ m : ℕ, 1 ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * ((Φ (Fintype.card B)).eval (m : ℚ) +
        ∑ j ∈ Finset.Ioc m (Fintype.card B / 2), (cnum (Fintype.card B) j : ℚ) * ((FW χ st m j : ℚ) - (Φ j).eval (m : ℚ)))

/-- there is exactly one polynomial `R` with `N(W,m) = #W R(m)` for all `m ≥ max(1, n/2)`; and for `n ≤ 3` its value at `1` is `Cat(W)^2`. -/
def HALFRANGE : Prop :=
  ∃ lam : JALL.TypeFn, JALL.IsMult lam ∧ (∀ (B : Type) (M : CoxeterMatrix B), Finite M.Group → ∃ a : ℤ, lam B M = a) ∧
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W), IsIrreducible M →
      ∀ (χ : Bicolouring cs) (st : B → B), STAR cs χ st →
        ∃ R : Polynomial ℚ, (∀ m : ℕ, max 1 (Fintype.card B / 2) ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * R.eval (m : ℚ)) ∧
          (∀ R' : Polynomial ℚ, (∀ m : ℕ, max 1 (Fintype.card B / 2) ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * R'.eval (m : ℚ)) → R' = R) ∧
          (∀ x : ℝ, (R.map (algebraMap ℚ ℝ)).eval x = JALL.rpow (PRINTBR.reflLen cs) (JALL.onW cs lam) (x + 2 / (χ.order : ℝ)) (χ.prod true * χ.prod false)) ∧
          (Fintype.card B ≤ 3 → R.eval 1 = (FANCOUNT.Cat χ : ℚ) ^ 2)

/-- (1) the level `m = 1`; (2) the link statements for every `m ≥ 1`; (3) one polynomial for all `m ≥ max(1, n/2)`. No premise. -/
def UNIT_FUSSLEVONE : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, ∃! st, STAR cs χ st) ∧
    SAMEOBJ ∧ LEVELONE ∧ LINKSONE ∧ HALFRANGE

end FUSSLEVONE

namespace FUSSLEVONE

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE VIII11C

section Pairs
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 1 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "SH" => FUSSPL.shk χ st m
local notation "LL" => per χ m
local notation "sg" => FUSSPL.sgv
local notation "c0" => χ.prod false
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "Vx" => FUSS.FussVtx B

variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt)

include hV hM hω hst hm in
theorem fct_fa {C : Set (ℤ × B)} (hC : MCl χ ω st m C) (g : W) (s : ℤ) : ∃ A0, FUSSFAN.Fa cs χ m A0 ∧ Co cs χ ω st m vt (Fct χ ω st m C g s) A0 := by
  obtain ⟨z, hz, rfl⟩ := mcl_lst cs χ hM hω hst (by omega) hC
  have hp := per_pos (m := m) cs χ
  choose x hx hxz using of_list cs χ hM hz
  choose k k1 k2 using fun i => shk_win (st := st) (m := m) cs χ s (x i)
  have hu : ∀ i, SH (k i) (x i) ∈ Of cs χ hM m z := fun i => (hC.1.1 _ (hx i)).2 _
  have hpl : ∀ i, Pl χ (SH (k i) (x i)) := fun i => (hC.1.1 _ (hu i)).1
  have hfa := FUSSFAN.win_fa cs χ hV (z := fun i => pr cs χ (SH (k i) (x i))) (s := s) (g := g * c0) (fun i => ⟨pr_pl cs χ (hpl i), k1 i, k2 i⟩) fun i j hne hle => by
    have := hC.1.2 _ (hu j) _ (hu i) (fun e => hne (by rw [e])) (by have : (SH (k i) (x i)).1 ≤ (SH (k j) (x j)).1 := hle; omega) (by have := k1 i; have := k2 j; omega)
    rw [pr_gf cs χ hM hω (hpl j)] at this
    linarith
  have hinj : Function.Injective fun i => vt (pr cs χ (SH (k i) (x i))) (ρ (g * c0) (FUSSP1.lw χ (pr cs χ (SH (k i) (x i))))) := fun i j h => by
    obtain ⟨n, h1, -⟩ := (hV.eqv _ _ (pr_pl cs χ (hpl i)) (pr_pl cs χ (hpl j)) _ _).1 h
    dsimp only at h1
    rw [← pr_shk cs χ hM hω hst, shk_shk cs χ hst] at h1
    have h2 := congrArg (SH (-k j)) (pr_inj cs χ h1)
    rw [shk_shk cs χ hst, shk_shk cs χ hst, neg_add_cancel, shk_zero] at h2
    have h3 := congrArg (pr cs χ) h2
    rw [pr_shk cs χ hM hω hst, hxz, hxz] at h3
    exact (hz.inj (FUSSP1.same_lbl cs χ m (hz.lbl i) (hz.lbl j) h3).2).symm
  refine ⟨_, ⟨hfa, by rw [Finset.card_image_of_injective _ hinj]; rfl⟩, fct_isV cs χ hC g s, fun w => ?_⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨_, ⟨_, hu i, k1 i, by have := k2 i; omega, rfl⟩, by rw [Ps_cls cs χ hM hω hst hV (hpl i), ll_lw cs χ hω (hpl i)]⟩
  · rintro ⟨_, ⟨a, ha, a1, a2, rfl⟩, rfl⟩
    obtain ⟨n, n1, n2⟩ := shk_win (st := st) (m := m) cs χ 0 a
    obtain ⟨i, hi⟩ := of_win cs χ hM hz ((hC.1.1 _ ha).2 n) n1 (by linarith)
    have e1 : x i = SH n a := pr_inj cs χ ((hxz i).trans hi.symm)
    have e2 : SH (k i) (x i) = SH (k i + n) a := by rw [e1, shk_shk cs χ hst]
    have e3 : k i + n = 0 := by
      have b1 := k1 i; have b2 := k2 i
      rw [e2, shk_fst] at b1 b2
      have b3 : (k i + n) * LL < 1 * LL := by omega
      have b4 : -1 * LL < (k i + n) * LL := by omega
      have := lt_of_mul_lt_mul_right b3 hp.le
      have := lt_of_mul_lt_mul_right b4 hp.le
      omega
    rw [e3, shk_zero] at e2
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have hap := (hC.1.1 _ ha).1
    rw [Ps_cls cs χ hM hω hst hV hap, ll_lw cs χ hω hap, e2]

include hV hM hω hst hm in
theorem fa_fct {A0 : Finset Vx} (h : FUSSFAN.Fa cs χ m A0) : ∃ C g, MCl χ ω st m C ∧ Co cs χ ω st m vt (Fct χ ω st m C g 0) A0 := by
  obtain ⟨z, u, hz, rfl⟩ := (hV.full A0).1 h
  have hC := of_mcl cs χ hM hω hst hz
  have e : ∀ {x : ℤ × B}, Pl χ x → ρ u (FUSSP1.lw χ (pr cs χ x)) = ρ (u * c0) (ll χ ω x) := fun hx => by
    rw [ll_lw cs χ hω hx, mul_assoc, HXT190.colour_prod_sq, mul_one]
  refine ⟨_, u * c0, hC, fct_isV cs χ hC _ 0, fun w => ?_⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    obtain ⟨x, hx, hxz⟩ := of_list cs χ hM hz i
    have h1 := (hz.lbl i).2
    rw [← hxz] at h1 ⊢
    have h2 : x.1 < per χ m := h1.2
    exact ⟨_, ⟨x, hx, h1.1, by omega, rfl⟩, by rw [Ps_cls cs χ hM hω hst hV hx.1, e hx.1]⟩
  · rintro ⟨_, ⟨a, ha, a1, a2, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := of_win cs χ hM hz ha a1 (by omega)
    exact ⟨i, Finset.mem_univ _, by rw [Ps_cls cs χ hM hω hst hV ha.1, ← e ha.1, hi]⟩

include hV hM hω hst hm in
theorem lkp_pr {C D : Set (ℤ × B)} {A A' : Set Cl} (h : LkP χ ω st m C D A A') : ∃ A0 A0', FUSSFAN.Pr cs χ m vt A0 A0' ∧ Co cs χ ω st m vt A A0 ∧ Co cs χ ω st m vt A' A0' := by
  obtain ⟨hC, hD, ⟨g, s, rfl⟩, ⟨g', s', rfl⟩, hl⟩ := h
  obtain ⟨A0, h1, h2⟩ := fct_fa cs χ hM hω hst hm hV hC g s
  obtain ⟨A0', h3, h4⟩ := fct_fa cs χ hM hω hst hm hV hD g' s'
  refine ⟨A0, A0', ⟨h1, h3, fun v hv v' hv' => ?_⟩, h2, h4⟩
  obtain ⟨a, ha, rfl⟩ := (h2.2 v).1 hv
  obtain ⟨a', ha', rfl⟩ := (h4.2 v').1 hv'
  exact (lkd_iff cs χ hM hω hst hV (h2.1 a ha) (h4.1 a' ha')).1 (hl a ha a' ha')

include hV hM hω hst hm in
theorem pr_lkp {A0 A0' : Finset Vx} (h : FUSSFAN.Pr cs χ m vt A0 A0') : ∃ C D A A', LkP χ ω st m C D A A' ∧ Co cs χ ω st m vt A A0 ∧ Co cs χ ω st m vt A' A0' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨C, g, hC, c1⟩ := fa_fct cs χ hM hω hst hm hV h1
  obtain ⟨D, g', hD, c2⟩ := fa_fct cs χ hM hω hst hm hV h2
  refine ⟨C, D, _, _, ⟨hC, hD, ⟨g, 0, rfl⟩, ⟨g', 0, rfl⟩, fun v hv v' hv' => ?_⟩, c1, c2⟩
  exact (lkd_iff cs χ hM hω hst hV (c1.1 v hv) (c2.1 v' hv')).2 (h3 _ ((c1.2 _).2 ⟨v, hv, rfl⟩) _ ((c2.2 _).2 ⟨v', hv', rfl⟩))

end Pairs

end FUSSLEVONE

namespace FUSSLEVONE

open F1 F16 F74 FUSSPL VIII11M SMALLROWS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Lk2
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
set_option quotPrecheck false in
local notation "RR" => fun a : FUSSRED.Cop Bool (FUSS.FussVtx B) => FUSSRAY.ray χ m a.cp a.vx

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt)
  (hF : F75.IsCompleteFan ⊤ (fun a : FUSSRED.Cop Bool (FUSS.FussVtx B) => FUSSRAY.ray χ m a.cp a.vx) (FUSSFAN.Xi cs χ m vt))

attribute [local instance] ordCl in
include hM hm hst hV hF in
theorem lksph_fan {A : Set Cl} (hA : A ∈ Fcs χ st m) :
    (∃ Φ : Finset (Finset Cl), (∀ F : Finset Cl, F ∈ Φ ↔ LkF χ st m A (F : Set Cl)) ∧
      F75.IsCompleteFan (⊤ : Submodule ℝ ((V × V) ⧸ Submodule.span ℝ (rv χ m false '' A))) (fun v => (Submodule.span ℝ (rv χ m false '' A)).mkQ (rv χ m true v)) Φ) ∧
    Module.finrank ℝ ((V × V) ⧸ Submodule.span ℝ (rv χ m false '' A)) = Fintype.card B := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hω : IsFundamentalWeights M (VIII11J.om M) := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst

  obtain ⟨A0, hA0, kA⟩ : ∃ A0, FUSSFAN.Fa cs χ m A0 ∧ VIII11C.Co cs χ (VIII11J.om M) st m vt A A0 := by
    obtain ⟨C, g, h1, rfl⟩ := hA
    rw [← VIII11J.fct_fac]
    exact FUSSLEVONE.fct_fa cs χ hM hω hst' hm hV ((VIII11J.mcl_cl hM χ hst hm1 C).2 h1) g 0
  have hu : ∀ {A1 : Set Cl} {c c' : Finset (FUSS.FussVtx B)}, VIII11C.Co cs χ (VIII11J.om M) st m vt A1 c → VIII11C.Co cs χ (VIII11J.om M) st m vt A1 c' → c = c' := fun h h' => by
    ext w; rw [h.2, h'.2]
  have hu' : ∀ {A1 A2 : Set Cl} {c : Finset (FUSS.FussVtx B)}, VIII11C.Co cs χ (VIII11J.om M) st m vt A1 c → VIII11C.Co cs χ (VIII11J.om M) st m vt A2 c → A1 ⊆ A2 := fun h h' v hv => by
    obtain ⟨v', h1, h2⟩ := (h'.2 _).1 ((h.2 _).2 ⟨v, hv, rfl⟩)
    rwa [VIII11C.Ps_inj cs χ hM hω hst' hV (h'.1 v' h1) (h.1 v hv) h2] at h1
  let Af : Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)) := A0.image (FUSSRED.Cop.mk false)
  have hAf : Af ∈ FUSSFAN.Xi cs χ m vt := (FUSSFAN.halves cs χ hM hV hm1 false A0).2 hA0.1
  obtain ⟨g1, g2⟩ := REM8.linkfan (V × V) _ RR (FUSSFAN.Xi cs χ m vt) hF Af hAf
  have hN : Submodule.span ℝ (RR '' (Af : Set (FUSSRED.Cop Bool (FUSS.FussVtx B)))) = Submodule.span ℝ (rv χ m false '' A) := by
    congr 1
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
      obtain ⟨v, hv, rfl⟩ := (kA.2 x).1 hx
      exact ⟨v, hv, by rw [← VIII11J.rv_rv]; exact VIII11C.rv_Ps cs χ hM hω hst' hV (kA.1 v hv) false⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((kA.2 _).2 ⟨v, hv, rfl⟩)), by rw [← VIII11J.rv_rv]; exact (VIII11C.rv_Ps cs χ hM hω hst' hV (kA.1 v hv) false).symm⟩
  rw [hN] at g1 g2
  have hAc : Af.card = Fintype.card B := by
    rw [← hA0.2]; exact Finset.card_image_of_injective _ fun a b h => (FUSSRED.Cop.mk.inj h).2
  refine ⟨?_, ?_⟩
  swap
  · have h3 : Module.finrank ℝ (V × V) = 2 * Fintype.card B := by rw [Module.finrank_prod, Module.finrank_finsupp_self, two_mul]
    rw [h3, hAc] at g1; omega
  -- the faces of the link of `A × {1}` are the faces of `Lk(A)` in the second copy
  have hlk : ∀ c, c ∈ link (FUSSFAN.Xi cs χ m vt) Af ↔ ∃ A' A1, A' ∈ Fcs χ st m ∧ Linked χ st m A A' ∧ VIII11C.Co cs χ (VIII11J.om M) st m vt A' A1 ∧ c ⊆ A1.image (FUSSRED.Cop.mk true) := by
    intro c
    unfold link
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      obtain ⟨A1, A1', hP, h3⟩ := (FUSSFAN.mem_Xi cs χ).1 h2
      have h4 : A0 ⊆ A1 := fun v hv => by
        rcases FUSSFAN.mem_cc.1 (h3 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))) with h | h
        · exact h.2
        · exact absurd h.1 (by simp)
      obtain rfl := Finset.eq_of_subset_of_card_le h4 (by rw [hA0.2, hP.1.2])
      obtain ⟨C, D, E, E', k1, k2, k3⟩ := FUSSLEVONE.pr_lkp cs χ hM hω hst' hm hV hP
      obtain ⟨k4, k5, k6⟩ := (VIII11J.lkp_iff hM χ hst hm1 E E').1 ⟨C, D, k1⟩
      obtain rfl : E = A := Set.Subset.antisymm (hu' k2 kA) (hu' kA k2)
      refine ⟨E', A1', k5, k6, k3, fun w hw => ?_⟩
      rcases FUSSFAN.mem_cc.1 (h3 (Finset.mem_union_left _ hw)) with h | h
      · refine absurd ?_ (Finset.disjoint_left.1 h1 hw)
        exact Finset.mem_image.2 ⟨w.vx, h.2, by rw [← h.1]⟩
      · exact Finset.mem_image.2 ⟨w.vx, h.2, by rw [← h.1]⟩
    · rintro ⟨A', A1, h1, h2, h3, h4⟩
      obtain ⟨C, D, k1⟩ := (VIII11J.lkp_iff hM χ hst hm1 A A').2 ⟨hA, h1, h2⟩
      obtain ⟨E, E', hP, k2, k3⟩ := FUSSLEVONE.lkp_pr cs χ hM hω hst' hm hV k1
      obtain rfl := hu k2 kA
      obtain rfl := hu k3 h3
      have h5 : c ∪ Af ∈ FUSSFAN.Xi cs χ m vt := (FUSSFAN.mem_Xi cs χ).2 ⟨_, _, hP, Finset.union_subset (h4.trans Finset.subset_union_right) Finset.subset_union_left⟩
      refine ⟨hF.1.2 _ h5 _ Finset.subset_union_left, Finset.disjoint_left.2 fun w hw hw' => ?_, h5⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (h4 hw)
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hw'
      exact absurd (FUSSRED.Cop.mk.inj hy).1 (by simp)
  have : Nonempty Cl := ⟨∅⟩
  have hφ : Set.InjOn (fun v : Cl => FUSSRED.Cop.mk true (VIII11C.Ps cs χ vt v)) {v | VIII11C.IsV cs χ (VIII11J.om M) st m v} := fun v hv v' hv' e =>
    VIII11C.Ps_inj cs χ hM hω hst' hV hv hv' (FUSSRED.Cop.mk.inj e).2
  obtain ⟨Φ, h1, h2⟩ := fan_tr g2 (fun v : Cl => FUSSRED.Cop.mk true (VIII11C.Ps cs χ vt v)) (fun v => (Submodule.span ℝ (rv χ m false '' A)).mkQ (rv χ m true v))
    {v | VIII11C.IsV cs χ (VIII11J.om M) st m v} hφ (fun v hv => by
      dsimp only
      rw [← VIII11J.rv_rv, VIII11C.rv_Ps cs χ hM hω hst' hV hv true]) (fun c hc w hw => by
      obtain ⟨A', A1, -, -, k1, k2⟩ := (hlk c).1 hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (k2 hw)
      obtain ⟨v, hv, rfl⟩ := (k1.2 x).1 hx
      exact ⟨v, k1.1 v hv, rfl⟩)
  refine ⟨Φ, fun F => ?_, h2⟩
  rw [h1, hlk]
  constructor
  · rintro ⟨h3, A', A1, k1, k2, k3, k4⟩
    refine ⟨A', k1, k2, fun v hv => ?_⟩
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (k4 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hv)))
    obtain ⟨v', hv', rfl⟩ := (k3.2 x).1 hx
    rwa [VIII11C.Ps_inj cs χ hM hω hst' hV (k3.1 v' hv') (h3 hv) (FUSSRED.Cop.mk.inj e).2] at hv'
  · rintro ⟨A', k1, k2, k3⟩
    obtain ⟨C, D, k4⟩ := (VIII11J.lkp_iff hM χ hst hm1 A A').2 ⟨hA, k1, k2⟩
    obtain ⟨E, E', hP, k5, k6⟩ := FUSSLEVONE.lkp_pr cs χ hM hω hst' hm hV k4
    refine ⟨fun v hv => k6.1 v (k3 hv), A', E', k1, k2, k6, fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_image_of_mem _ ((k6.2 _).2 ⟨v, k3 (Finset.mem_coe.2 hv), rfl⟩)

include hM hm hst in
/-- each facet has `n` vertices -/
theorem fcs_card {A : Set Cl} (hA : A ∈ Fcs χ st m) : A.ncard = Fintype.card B := by
  have hm1 : 1 ≤ m := by omega
  have hω : IsFundamentalWeights M (VIII11J.om M) := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm1
  obtain ⟨C, g, h1, rfl⟩ := hA
  rw [← VIII11J.fct_fac]
  obtain ⟨A0, hA0, kA⟩ := FUSSLEVONE.fct_fa cs χ hM hω hst' hm hV ((VIII11J.mcl_cl hM χ hst hm1 C).2 h1) g 0
  rw [← hA0.2, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun v _ => VIII11C.Ps cs χ vt v) (fun v hv => (kA.2 _).2 ⟨v, hv, rfl⟩) (fun v v' hv hv' e => VIII11C.Ps_inj cs χ hM hω hst' hV (kA.1 v hv) (kA.1 v' hv') e) fun w hw => ?_
  obtain ⟨v, h1, h2⟩ := (kA.2 w).1 hw
  exact ⟨v, h1, h2⟩

include hM hm hst in
/-- the facets linked with `A` are the faces of `Lk(A)` with `n` vertices -/
theorem lk_top {A : Set Cl} : {A' | A' ∈ Fcs χ st m ∧ Linked χ st m A A'} = {F | LkF χ st m A F ∧ F.ncard = Fintype.card B} := by
  ext F; constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨F, h1, h2, le_rfl⟩, fcs_card hM χ hm hst h1⟩
  · rintro ⟨⟨A', h1, h2, h3⟩, h4⟩
    obtain rfl := Set.eq_of_subset_of_ncard_le h3 (by rw [h4, fcs_card hM χ hm hst h1]) (fcs_fin hM χ (by omega) hst h1)
    exact ⟨h1, h2⟩

attribute [local instance] ordCl in
include hM hm hst hV hF in
theorem lksph : LKSPH χ st m := by
  intro A hA
  obtain ⟨⟨Φ, h1, h2⟩, h3⟩ := lksph_fan hM χ hm hst hV hF hA
  have hfin : ∀ F, LkF χ st m A F → F.Finite := fun F ⟨A', k1, k2, k3⟩ => (fcs_fin hM χ (by omega) hst k1).subset k3
  have hf : ∀ j, fnum Φ j = fLk χ st m A j := by
    intro j
    unfold fnum fLk
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Finset.coe_injective]
    congr 1
    ext F; constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
      exact ⟨(h1 c).1 k1, by rw [Set.ncard_coe_finset]; exact k2⟩
    · rintro ⟨k1, k2⟩
      have e : ((hfin F k1).toFinset : Set Cl) = F := (hfin F k1).coe_toFinset
      refine ⟨(hfin F k1).toFinset, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(h1 _).2 (by rw [e]; exact k1), ?_⟩), e⟩
      rw [← Set.ncard_coe_finset, e]; exact k2
  have hp : ∀ c ∈ Φ, ∃ σ ∈ tops (Module.finrank ℝ ((V × V) ⧸ Submodule.span ℝ (rv χ m false '' A))) Φ, c ⊆ σ := by
    intro c hc
    obtain ⟨A', k1, k2, k3⟩ := (h1 c).1 hc
    have k4 := fcs_fin hM χ (by omega) hst k1
    have e : (k4.toFinset : Set Cl) = A' := k4.coe_toFinset
    refine ⟨k4.toFinset, Finset.mem_filter.2 ⟨(h1 _).2 (by rw [e]; exact ⟨A', k1, k2, le_rfl⟩), ?_⟩, fun v hv => k4.mem_toFinset.2 (k3 hv)⟩
    rw [← Set.ncard_coe_finset, e, h3]; exact fcs_card hM χ hm hst k1
  obtain ⟨h4, h5⟩ := dehn_sommerville h2 hp
  rw [h3] at h4 h5
  have h6 : ({A' | A' ∈ Fcs χ st m ∧ Linked χ st m A A'}.ncard : ℤ) = ∑ j ∈ Finset.range (Fintype.card B / 2 + 1), cnum (Fintype.card B) j * (fLk χ st m A j : ℤ) := by
    rw [lk_top hM χ hm hst]
    change ((fLk χ st m A (Fintype.card B) : ℕ) : ℤ) = _
    rw [← hf, h5]
    exact Finset.sum_congr rfl fun j _ => by rw [hf]
  refine ⟨⟨Φ, h1, h2⟩, h3, hfin, fun i hi => ?_, h6, fun ho => ?_⟩
  · rw [← hnum_congr hf, ← hnum_congr hf]; exact h4 i hi
  · rw [← Int.even_coe_nat, h6]
    exact Finset.even_sum _ fun j _ => (cnum_even ho j).mul_right _

include hM hm hst hV hF in
theorem total : TOTAL χ st m := by
  have hm1 : 1 ≤ m := by omega
  have hC : ∀ C ∈ (cl_fin (m := m) hM χ hst).toFinset, fac χ st m C 1 0 ∈ Fcs χ st m := fun C h => fac_mem hM χ hm1 hst ((cl_fin (m := m) hM χ hst).mem_toFinset.1 h) 1 0
  refine ⟨?_, fun ho => ⟨_, ?_, NW_eq hM χ hm1 hst⟩⟩
  · rw [NW_eq hM χ hm1 hst, Nat.cast_mul]
    congr 1
    rw [Nat.cast_sum, Finset.sum_congr rfl fun C h => (lksph hM χ hm hst hV hF _ (hC C h)).2.2.2.2.1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FW_eq hM χ hm1 hst, Nat.cast_sum, Finset.mul_sum]
  · exact Finset.even_sum _ fun C h => (lksph hM χ hm hst hV hF _ (hC C h)).2.2.2.2.2 ho

end Lk2

end FUSSLEVONE

namespace FUSSLEVONE

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE VIII11C

section Bridges
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)
  {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt)

theorem fct_fa_bridge {C : Set (ℤ × B)} (hC : MCl χ ω st m C) (g : W) (s : ℤ) :
    VIII11C.fct_fa cs χ hM hω hst hm hV hC g s = FUSSLEVONE.fct_fa cs χ hM hω hst (one_le_two.trans hm) hV hC g s := rfl

theorem fa_fct_bridge {A0 : Finset (FUSS.FussVtx B)} (h : FUSSFAN.Fa cs χ m A0) :
    VIII11C.fa_fct cs χ hM hω hst hm hV h = FUSSLEVONE.fa_fct cs χ hM hω hst (one_le_two.trans hm) hV h := rfl

theorem lkp_pr_bridge {C D : Set (ℤ × B)} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} (h : LkP χ ω st m C D A A') :
    VIII11C.lkp_pr cs χ hM hω hst hm hV h = FUSSLEVONE.lkp_pr cs χ hM hω hst (one_le_two.trans hm) hV h := rfl

theorem pr_lkp_bridge {A0 A0' : Finset (FUSS.FussVtx B)} (h : FUSSFAN.Pr cs χ m vt A0 A0') :
    VIII11C.pr_lkp cs χ hM hω hst hm hV h = FUSSLEVONE.pr_lkp cs χ hM hω hst (one_le_two.trans hm) hV h := rfl

variable {cs} (hst' : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem lk_top_bridge {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} :
    @SMALLROWS.lk_top B W _ _ _ _ M cs hM χ m hm st hst' A = @FUSSLEVONE.lk_top B W _ _ _ _ M cs hM χ m (one_le_two.trans hm) st hst' A := rfl

end Bridges

end FUSSLEVONE

/-! ## Part 3. The number of linked pairs in the two models -/
namespace FUSSLEVONE

open F1 F16 F74 FUSSPL VIII11M SMALLROWS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Num
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "Vx" => FUSS.FussVtx B

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt)

include hM hm hst hV in

theorem nw_num : NW χ st m = FUSSJ.numLinked cs χ m vt := by
  classical
  have hω : IsFundamentalWeights M (VIII11J.om M) := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  have co_im : ∀ {A : Set Cl} {A0 : Finset Vx}, VIII11C.Co cs χ (VIII11J.om M) st m vt A A0 → VIII11C.Ps cs χ vt '' A = (A0 : Set Vx) := fun h => by
    ext w; exact (h.2 w).symm
  have hv : ∀ A ∈ Fcs χ st m, ∀ v ∈ A, VIII11C.IsV cs χ (VIII11J.om M) st m v := by
    rintro A ⟨C, g, h1, rfl⟩
    rw [← VIII11J.fct_fac]
    exact VIII11C.fct_isV cs χ ((VIII11J.mcl_cl hM χ hst hm C).2 h1) g 0
  have hsub : ∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m, VIII11C.Ps cs χ vt '' A = VIII11C.Ps cs χ vt '' A' → A ⊆ A' := fun A hA A' hA' e v h => by
    obtain ⟨v', h1, h2⟩ : VIII11C.Ps cs χ vt v ∈ VIII11C.Ps cs χ vt '' A' := e ▸ ⟨v, h, rfl⟩
    rwa [VIII11C.Ps_inj cs χ hM hω hst' hV (hv A' hA' v' h1) (hv A hA v h) h2] at h1
  let f : Set Cl × Set Cl → Set Vx × Set Vx := fun p => (VIII11C.Ps cs χ vt '' p.1, VIII11C.Ps cs χ vt '' p.2)
  let g : Finset Vx × Finset Vx → Set Vx × Set Vx := fun p => ((p.1 : Set Vx), (p.2 : Set Vx))
  have hf : Set.InjOn f {p | p.1 ∈ Fcs χ st m ∧ p.2 ∈ Fcs χ st m ∧ Linked χ st m p.1 p.2} := by
    rintro ⟨A, A'⟩ ⟨h1, h2, -⟩ ⟨E, E'⟩ ⟨h3, h4, -⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (Set.Subset.antisymm (hsub _ h1 _ h3 e1) (hsub _ h3 _ h1 e1.symm)) (Set.Subset.antisymm (hsub _ h2 _ h4 e2) (hsub _ h4 _ h2 e2.symm))
  have hg : Function.Injective g := by
    rintro ⟨A, A'⟩ ⟨E, E'⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (Finset.coe_injective e1) (Finset.coe_injective e2)
  have key : f '' {p | p.1 ∈ Fcs χ st m ∧ p.2 ∈ Fcs χ st m ∧ Linked χ st m p.1 p.2} =
      g '' (((P1OF.cpfL cs χ m ×ˢ P1OF.cpfL cs χ m).filter fun p => FUSSFAN.Pr cs χ m vt p.1 p.2 : Finset (Finset Vx × Finset Vx)) : Set (Finset Vx × Finset Vx)) := by
    ext q; constructor
    · rintro ⟨⟨A, A'⟩, h, rfl⟩
      obtain ⟨C, D, h'⟩ := (VIII11J.lkp_iff hM χ hst hm A A').2 h
      obtain ⟨A0, A0', hP, k1, k2⟩ := FUSSLEVONE.lkp_pr cs χ hM hω hst' hm hV h'
      refine ⟨(A0, A0'), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP.1.1, hP.2.1.1⟩, hP⟩), ?_⟩
      exact Prod.ext (co_im k1).symm (co_im k2).symm
    · rintro ⟨⟨A0, A0'⟩, h, rfl⟩
      have hP := (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
      obtain ⟨C, D, A, A', h', k1, k2⟩ := FUSSLEVONE.pr_lkp cs χ hM hω hst' hm hV hP
      exact ⟨(A, A'), (VIII11J.lkp_iff hM χ hst hm A A').1 ⟨C, D, h'⟩, Prod.ext (co_im k1) (co_im k2)⟩
  unfold NW FUSSJ.numLinked
  rw [← hf.ncard_image, key, Set.ncard_image_of_injective _ hg, Set.ncard_coe_finset]

omit [DecidableEq B] in
theorem cc_inj {A A' E E' : Finset Vx} (h : FUSSFAN.cc A A' = FUSSFAN.cc E E') : A = E ∧ A' = E' := by
  constructor
  · ext v
    have := Finset.ext_iff.1 h ⟨false, v⟩
    rw [FUSSFAN.mem_cc, FUSSFAN.mem_cc] at this
    simpa using this
  · ext v
    have := Finset.ext_iff.1 h ⟨true, v⟩
    rw [FUSSFAN.mem_cc, FUSSFAN.mem_cc] at this
    simpa using this

/-- the linked pairs are the maximal sets of the complex `Xi` -/
theorem num_fac : FUSSJ.numLinked cs χ m vt = (facets (FUSSFAN.Xi cs χ m vt)).card := by
  classical
  unfold FUSSJ.numLinked
  have e : facets (FUSSFAN.Xi cs χ m vt) = ((P1OF.cpfL cs χ m ×ˢ P1OF.cpfL cs χ m).filter fun p => FUSSFAN.Pr cs χ m vt p.1 p.2).image fun p => FUSSFAN.cc p.1 p.2 := by
    ext c
    rw [FUSSFAN.fac_iff, Finset.mem_image]
    constructor
    · rintro ⟨A, A', h, rfl⟩
      exact ⟨(A, A'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h.1.1, h.2.1.1⟩, h⟩, rfl⟩
    · rintro ⟨⟨A, A'⟩, h, rfl⟩
      exact ⟨A, A', (Finset.mem_filter.1 h).2, rfl⟩
  rw [e, Finset.card_image_of_injective _ fun p q h => Prod.ext (cc_inj h).1 (cc_inj h).2]

end Num

end FUSSLEVONE

/-! ## Part 4. The link relation at `m = 1` is the relation of the doubled cluster fan -/
namespace FUSSLEVONE

open F1 F16 F74 FUSSPL
open HXT41 (levIdx)
open FUSSP1 (lw sh per IsPl IsLbl SameV)
open FUSSRED (Cop)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

section One
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "V" => (B →₀ ℝ)
local notation "Vx" => FUSS.FussVtx B
local notation "J" => N3Mixed.jv (B := B)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "gg" => SGINST.cox cs χ

/-- the place of an almost positive root, in the window `0 ≤ t ≤ h + 1` -/
noncomputable def bp (a : V) : ℤ × V := ((levIdx χ a : ℤ), a)

theorem per_one : per χ 1 = (χ.order : ℤ) + 2 := by unfold per; push_cast; ring

include hM in
theorem bp_pl {a : V} (ha : a ∈ aPos cs) : IsPl cs χ (bp cs χ a) := by
  have h := F79.Base.spec cs hM χ ha
  refine (SGINST.mem_Frm cs χ).1 ((SGINST.mem_Frm_iff cs χ).2 ?_)
  change a ∈ HXT190.frameB cs χ (levIdx χ a : ℤ)
  rw [← HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ h.1]
  exact h.2

include hM in
theorem bp_lbl {a : V} (ha : a ∈ aPos cs) : IsLbl cs χ 1 (bp cs χ a) := by
  have h := (F79.Base.spec cs hM χ ha).1
  refine ⟨bp_pl cs χ hM ha, Int.natCast_nonneg _, ?_⟩
  rw [per_one]; change (levIdx χ a : ℤ) < _; omega

theorem time_sh (a : V) (n : ℤ) : (sh cs χ 1 n (bp cs χ a)).1 = FANLINK.time χ a n := by
  change (levIdx χ a : ℤ) + n * per χ 1 = _
  rw [per_one]; rfl

include hM in
theorem lft_sh (a : V) (n : ℤ) : lw χ (sh cs χ 1 n (bp cs χ a)) = FANLINK.lft χ n (xv χ a) := by
  rw [FUSSFAN.lw_sh cs χ hM, pow_one]; rfl

omit [DecidableEq B] in
/-- a vertex of `CPF(W)` is a pair of an almost positive root `a` and a point of the orbit of `l_a` -/
theorem vtx_spec {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : v.root ∈ aPos cs ∧ ∃ g : W, v.pt = ρ cs g (xv χ v.root) := by
  classical
  have h := (FANUNIQ.vert_iff _ v).1 hv
  unfold cpf at h
  obtain ⟨⟨C, g⟩, hC, e⟩ := Finset.mem_image.1 h
  have h1 := ((F16.CpfApi.mem_gammaC_iff χ C).1 (Finset.mem_product.1 hC).1).1
  have h2 : v ∈ C.image fun a => (⟨a, ρ cs g (xv χ a)⟩ : CPFVtx B) := by
    dsimp only at e; rw [e]; exact Finset.mem_singleton_self v
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h2
  exact ⟨h1 ha, g, rfl⟩

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ 1 vt)

include hM hk hV in
theorem vt_J {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (g : W) (hg : v.pt = ρ cs g (xv χ v.root)) : vt (bp cs χ v.root) (ρ cs g (lw χ (bp cs χ v.root))) = J v := by
  have ha := (vtx_spec cs χ hv).1
  have h1 := FANONE.vert_one cs χ hM hv
  have h2 : vt (bp cs χ v.root) (ρ cs g (lw χ (bp cs χ v.root))) ∈ verts (P1OF.cpfL cs χ 1) := (hV.vert _).2 ⟨_, g, bp_lbl cs χ hM ha, rfl⟩
  have h3 := FANONE.ray_one cs χ hM hk ⟨false, v⟩ hv
  have h4 := hV.ray _ (bp_pl cs χ hM ha) g false
  have hkv : (k v.root).val = levIdx χ v.root := by
    have hn := (F79.Base.spec cs hM χ ha).1
    rw [HXT41.eq_kDec_of_isDecoration cs hM χ hk _ ha]
    unfold HXT41.kDec
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine (Cop.mk.inj (FANONE.ray_inj cs χ hM le_rfl (a := ⟨false, vt (bp cs χ v.root) (ρ cs g (lw χ (bp cs χ v.root)))⟩) (a' := ⟨false, J v⟩) h2 h1 ?_)).2
  dsimp only
  rw [h4]
  refine Eq.trans ?_ h3.symm
  have e : lw χ (bp cs χ v.root) = xv χ v.root := rfl
  rw [e, ← hg, ROTCM.rotL_apply]
  unfold xiRay xiAngle
  dsimp only
  rw [hkv]
  have e2 : Real.pi * (((1 : ℕ) : ℝ) * ((bp cs χ v.root).1 : ℝ) + if (false : Bool) = true then 1 else 0) / (((1 : ℕ) : ℝ) * (χ.order : ℝ) + 2) =
      Real.pi * ((levIdx χ v.root : ℝ) + if (false : Bool) = true then 1 else 0) / ((χ.order : ℝ) + 2) := by
    unfold bp; push_cast; simp
  rw [e2]
  simp

include hM in
/-- places at neighbouring times are orthogonal -/
theorem orth_succ {z x : ℤ × V} (hz : IsPl cs χ z) (hx : IsPl cs χ x) (h : x.1 = z.1 + 1) : M.geometricForm z.2 (lw χ x) = 0 := by
  have hω : IsFundamentalWeights M (VIII11J.om M) := VIII11J.om_fw (cs := cs)
  obtain ⟨t, d⟩ := z
  obtain ⟨t', d'⟩ := x
  dsimp only at h
  subst h
  obtain ⟨i, hi, e⟩ := hz
  obtain ⟨j, hj, e'⟩ := hx
  dsimp only at hi e hj e'
  have hij : i ≠ j := by
    rintro rfl
    rw [SGINST.tc_succ, hi] at hj
    cases hh : SGINST.tc t <;> rw [hh] at hj <;> exact absurd hj (by decide)
  have h1 : d = -ρ cs (HXT190.gT χ (t + 1)) (simpleRoot i) := by
    have := SGINST.rt_succ cs χ t hi
    unfold SGINST.rt at this e
    rw [this, neg_neg, e]
  have h2 := SGINST.X_rt cs χ (ω := VIII11J.om M) hω (t := t + 1) (i := j) hj (simpleRoot i)
  have h3 : (simpleRoot i : V) j = 0 := by unfold simpleRoot; rw [Finsupp.single_apply, if_neg hij]
  rw [h3, SGINST.B2_apply] at h2
  change 2 * M.geometricForm (xv χ (SGINST.rt cs χ (t + 1) j)) _ = 0 at h2
  change M.geometricForm d (xv χ d') = 0
  rw [h1, e', map_neg, LinearMap.neg_apply, F16.Glue.geometricForm_comm]
  linarith

include hM in
/-- places at the time difference `h + 1` are orthogonal (`m = 1`) -/
theorem orth_top {x x' : ℤ × V} (hx : IsPl cs χ x) (hx' : IsPl cs χ x') (h : x'.1 = x.1 + χ.order + 1) : M.geometricForm x.2 (lw χ x') = 0 := by
  have hz : IsPl cs χ (sh cs χ 1 (-1) x') := FUSSFAN.sh_pl cs χ hM hx' (-1)
  have h1 : (sh cs χ 1 (-1) x').1 + 1 = x.1 := by
    change x'.1 + -1 * per χ 1 + 1 = _
    rw [per_one]; omega
  have h2 := orth_succ cs χ hM hz hx h1.symm
  have h3 := FUSSFAN.f_eu cs χ hM x.2 (sh cs χ 1 (-1) x').2
  have h4 := FUSSFAN.lw_sh cs χ hM (m := 1) (-1) x'
  change M.geometricForm x.2 (ρ cs gg (lw χ (sh cs χ 1 (-1) x'))) = -M.geometricForm (sh cs χ 1 (-1) x').2 (lw χ x) at h3
  rw [h2, h4, map_smul, map_smul, ← FANLINK.mul_ap, zpow_neg_one gg, mul_inv_cancel, map_one, Module.End.one_apply, neg_zero, pow_one, zpow_neg_one, smul_eq_mul] at h3
  have : (-1 : ℝ)⁻¹ ≠ 0 := by norm_num
  exact (mul_eq_zero.1 h3).resolve_left this

include hM hω hk hV in
/-- **the two link relations agree at `m = 1`** -/
theorem lk_iff {v v' : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hv' : v' ∈ verts (cpf cs χ)) : mixedAdj cs χ ω k v v' ↔ FUSSFAN.LK cs χ 1 vt (J v) (J v') := by
  obtain ⟨ha, g, hg⟩ := vtx_spec cs χ hv
  obtain ⟨hb, g', hg'⟩ := vtx_spec cs χ hv'
  have hJ := vt_J cs χ hM hk hV hv g hg
  have hJ' := vt_J cs χ hM hk hV hv' g' hg'
  obtain ⟨F1, F2⟩ := FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk v.root ha v'.root hb
  have F3 := F2 v.pt v'.pt ⟨g, hg⟩ ⟨g', hg'⟩
  have hvt : ∀ {w : CPFVtx B} (n : ℤ) (u q : W), w.root ∈ aPos cs → w.pt = ρ cs q (xv χ w.root) → ρ cs u (FANLINK.lft χ n (xv χ w.root)) = ((-1 : ℝ) ^ n) • w.pt →
      vt (sh cs χ 1 n (bp cs χ w.root)) (ρ cs u (lw χ (sh cs χ 1 n (bp cs χ w.root)))) = vt (bp cs χ w.root) (ρ cs q (lw χ (bp cs χ w.root))) := by
    intro w n u q hw h1 h2
    refine (FUSSFAN.vt_sh cs χ hM hV (bp_pl cs χ hM hw) q u n ?_).symm
    unfold FANLINK.lft at h2
    rw [map_smul] at h2
    have h3 := smul_right_injective _ (zpow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) h2
    change ρ cs u (ρ cs (gg ^ n) (xv χ w.root)) = ρ cs q (xv χ w.root)
    rw [← h1]; exact h3
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ : ∃ n : ℤ, 0 ≤ FANLINK.time χ v'.root n - FANLINK.time χ v.root 0 ∧ FANLINK.time χ v'.root n - FANLINK.time χ v.root 0 ≤ χ.order + 1 := by
      obtain ⟨n, h1, h2⟩ := F1 0
      rcases h1.lt_or_eq with h3 | h3
      · exact ⟨n, by omega, h2⟩
      · have : FANLINK.time χ v'.root (n + 1) = FANLINK.time χ v'.root n + (χ.order + 2) := by unfold FANLINK.time; ring
        exact ⟨n + 1, by omega, by omega⟩
    obtain ⟨u, h3, h4⟩ := (F3 0 n (by omega) h2).1 h
    rw [← time_sh, ← time_sh] at h1 h2
    have p1 := FUSSFAN.sh_pl cs χ hM (m := 1) (bp_pl cs χ hM ha) 0
    have p2 := FUSSFAN.sh_pl cs χ hM (m := 1) (bp_pl cs χ hM hb) n
    refine ⟨_, _, u, p1, p2, h1, by rw [per_one]; omega, ?_, ?_, ?_⟩
    · rcases h2.lt_or_eq with h5 | h5
      · left; omega
      · right; exact orth_top cs χ hM p1 p2 (by omega)
    · rw [hvt 0 u g ha hg h3, hJ]
    · rw [hvt n u g' hb hg' h4, hJ']
  · rintro ⟨x, x', w, p1, p2, h1, h2, -, h4, h5⟩
    rw [← hJ] at h4
    rw [← hJ'] at h5
    obtain ⟨m, e1, e2⟩ := (hV.eqv _ _ (bp_pl cs χ hM ha) p1 _ _).1 h4
    obtain ⟨n, e3, e4⟩ := (hV.eqv _ _ (bp_pl cs χ hM hb) p2 _ _).1 h5
    dsimp only at e1 e2 e3 e4
    subst e1 e3
    rw [per_one] at h2
    rw [time_sh, time_sh] at h1 h2
    refine (F3 m n (by omega) (by omega)).2 ⟨w, ?_, ?_⟩
    · rw [← lft_sh cs χ hM, e2, pow_one, hg]; rfl
    · rw [← lft_sh cs χ hM, e4, pow_one, hg']; rfl

include hM hV in
/-- a face of `CPF(W)` is a facet if and only if it has `n` vertices -/
theorem fac_card (s : Finset (CPFVtx B)) : s ∈ facets (cpf cs χ) ↔ FUSSFAN.Fa cs χ 1 (s.image J) := by
  have hc : ∀ s : Finset (CPFVtx B), (s.image J).card = s.card := fun s => Finset.card_image_of_injective _ N3Mixed.jv_inj
  have hp : ∀ s ∈ cpf cs χ, ∃ s' ∈ cpf cs χ, s ⊆ s' ∧ s'.card = Fintype.card B := by
    intro s hs
    obtain ⟨f, h1, h2, h3⟩ := hV.pure _ ((FANONE.face_one cs χ hM s).1 hs)
    obtain ⟨s', h4, rfl⟩ := (FANONE.faces_one cs χ hM f).1 h1
    exact ⟨s', h4, (Finset.image_subset_image_iff N3Mixed.jv_inj).1 h2, by rw [← hc, h3]⟩
  rw [F1.Glue.mem_facets_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s', h3, h4, h5⟩ := hp s h1
    exact ⟨(FANONE.face_one cs χ hM s).1 h1, by rw [hc, h2 s' h3 h4, h5]⟩
  · rintro ⟨h1, h2⟩
    have h3 := (FANONE.face_one cs χ hM s).2 h1
    refine ⟨h3, fun t ht hst => ?_⟩
    obtain ⟨s', h4, h5, h6⟩ := hp t ht
    exact Finset.eq_of_subset_of_card_le hst (by rw [← hc s, h2, ← h6]; exact Finset.card_le_card h5)

include hM hω hk hV in
/-- **the complex of the linked pairs at `m = 1` is the doubled cluster fan** -/
theorem xi_one : FUSSFAN.Xi cs χ 1 vt = FANONE.Ph cs χ ω k := by
  classical
  have hcc : ∀ s s' : Finset (CPFVtx B), (s.image (XiVtx.mk false) ∪ s'.image (XiVtx.mk true)).image FANONE.one = FUSSFAN.cc (s.image J) (s'.image J) := fun s s' => by
    unfold FUSSFAN.cc
    rw [Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image, Finset.image_image]; rfl
  have hver : ∀ {s : Finset (CPFVtx B)}, s ∈ facets (cpf cs χ) → ∀ v ∈ s, v ∈ verts (cpf cs χ) := fun {s} hs v hv => by
    have h1 := (F1.Glue.mem_facets_iff.1 hs).1
    exact (FANUNIQ.vert_iff _ v).2 ((F16.CpfApi.cpf_isComplex cs χ).2 _ h1 _ (Finset.singleton_subset_iff.2 hv))
  have hpr : ∀ s s' : Finset (CPFVtx B), (s ∈ facets (cpf cs χ) ∧ s' ∈ facets (cpf cs χ) ∧ ∀ v ∈ s, ∀ w ∈ s', mixedAdj cs χ ω k v w) ↔ FUSSFAN.Pr cs χ 1 vt (s.image J) (s'.image J) := by
    intro s s'
    unfold FUSSFAN.Pr
    rw [← fac_card cs χ hM hV, ← fac_card cs χ hM hV]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    constructor
    · intro h x hx x' hx'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hx'
      exact (lk_iff cs χ hM hω hk hV (hver h1 v hv) (hver h2 v' hv')).1 (h v hv v' hv')
    · intro h v hv v' hv'
      exact (lk_iff cs χ hM hω hk hV (hver h1 v hv) (hver h2 v' hv')).2 (h _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hv'))
  have hX : ∀ d : Finset (XiVtx B), d ∈ F74.Xi cs χ ω k ↔ ∃ s s' : Finset (CPFVtx B), FUSSFAN.Pr cs χ 1 vt (s.image J) (s'.image J) ∧ d ⊆ s.image (XiVtx.mk false) ∪ s'.image (XiVtx.mk true) := by
    intro d
    unfold F74.Xi xiFacets
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨f, hf, hd⟩
      obtain ⟨⟨s, s'⟩, h, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
      exact ⟨s, s', (hpr s s').1 ⟨h3, h4, h2⟩, Finset.mem_powerset.1 hd⟩
    · rintro ⟨s, s', h, hd⟩
      obtain ⟨h3, h4, h2⟩ := (hpr s s').2 h
      exact ⟨_, Finset.mem_image.2 ⟨(s, s'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h3, h4⟩, h2⟩, rfl⟩, Finset.mem_powerset.2 hd⟩
  ext c
  rw [FUSSFAN.mem_Xi, FANONE.Ph, Finset.mem_image]
  constructor
  · rintro ⟨A, A', hP, hc⟩
    obtain ⟨s, -, rfl⟩ := (FANONE.faces_one cs χ hM A).1 hP.1.1
    obtain ⟨s', -, rfl⟩ := (FANONE.faces_one cs χ hM A').1 hP.2.1.1
    rw [← hcc] at hc
    obtain ⟨d, h1, rfl⟩ := Finset.subset_image_iff.1 hc
    exact ⟨d, (hX d).2 ⟨s, s', hP, Finset.coe_subset.1 h1⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨s, s', hP, h⟩ := (hX d).1 hd
    exact ⟨_, _, hP, by rw [← hcc]; exact Finset.image_subset_image h⟩

end One

end FUSSLEVONE

/-! ## Part 5. The cones of the linked pairs, for `m ≥ 1` -/
namespace FUSSLEVONE

open F1 F16 F74 FUSSPL VIII11J

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Cones
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
set_option quotPrecheck false in
local notation "RR" => fun a : FUSSRED.Cop Bool (FUSS.FussVtx B) => FUSSRAY.ray χ m a.cp a.vx

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

include hM hst in
theorem Cns_fac (hm : 1 ≤ m) (hV : FUSSFAN.Mdl cs χ m vt) : VIII11M.Cns χ st m = {σ | ∃ c ∈ facets (FUSSFAN.Xi cs χ m vt), σ = F75.coneOf RR c} := by
  have hm1 : 1 ≤ m := by omega
  have hω : IsFundamentalWeights M (om M) := om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [lon_Fw hM χ]; exact hst
  have key : ∀ {A A' : Set Cl} {A0 A0' : Finset (FUSS.FussVtx B)}, VIII11C.Co cs χ (om M) st m vt A A0 → VIII11C.Co cs χ (om M) st m vt A' A0' →
      (VIII11M.tau χ m A A' : Set (V × V)) = F75.coneOf RR (FUSSFAN.cc A0 A0') := fun k1 k2 => by
    rw [tau_cone, (k1.cw k2).im hM hω hst' hV, coneOf_cone]
  ext σ; constructor
  · rintro ⟨A, hA, A', hA', hl, rfl⟩
    obtain ⟨C, D, h⟩ := (lkp_iff hM χ hst hm1 A A').2 ⟨hA, hA', hl⟩
    obtain ⟨A0, A0', hP, k1, k2⟩ := FUSSLEVONE.lkp_pr cs χ hM hω hst' hm hV h
    exact ⟨_, (FUSSFAN.fac_iff cs χ).2 ⟨A0, A0', hP, rfl⟩, key k1 k2⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨A0, A0', hP, rfl⟩ := (FUSSFAN.fac_iff cs χ).1 hc
    obtain ⟨C, D, A, A', h, k1, k2⟩ := FUSSLEVONE.pr_lkp cs χ hM hω hst' hm hV hP
    obtain ⟨hA, hA', hl⟩ := (lkp_iff hM χ hst hm1 A A').1 ⟨C, D, h⟩
    exact ⟨A, hA, A', hA', hl, (key k1 k2).symm⟩

include hM hst in

theorem Fanm_pts (hm : 1 ≤ m) (hV : FUSSFAN.Mdl cs χ m vt) (hF : F75.IsCompleteFan ⊤ RR (FUSSFAN.Xi cs χ m vt)) : VIII11M.Fanm χ st m = pts RR (FUSSFAN.Xi cs χ m vt) := by
  unfold VIII11M.Fanm
  rw [Cns_fac hM χ hst hm hV]
  have mf : ∀ {c}, c ∈ facets (FUSSFAN.Xi cs χ m vt) → c ∈ FUSSFAN.Xi cs χ m vt := fun h => by unfold facets at h; exact (Finset.mem_filter.1 h).1
  ext σ; constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    obtain ⟨c', h1, rfl⟩ := (face_iff hF (mf hc) σ).1 h
    exact ⟨c', down hF (mf hc) h1, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨A, A', hP, h1⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
    have h2 := (FUSSFAN.fac_iff cs χ).2 ⟨A, A', hP, rfl⟩
    exact ⟨_, ⟨_, h2, rfl⟩, (face_iff hF (mf h2) _).2 ⟨c, h1, rfl⟩⟩

end Cones

end FUSSLEVONE

/-! ## Part 6. The fan at `m = 1` -/
namespace FUSSLEVONE

open F1 F16 F74 FUSSPL VIII11M SMALLROWS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

theorem fac_im {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {e : ι → κ} (he : Function.Injective e) (Φ : Finset (Finset ι)) :
    facets (Φ.image fun c => c.image e) = (facets Φ).image fun c => c.image e := by
  ext d
  rw [F1.Glue.mem_facets_iff, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, h⟩
    refine ⟨c, F1.Glue.mem_facets_iff.2 ⟨hc, fun t ht hct => ?_⟩, rfl⟩
    exact Finset.image_injective he (h _ (Finset.mem_image_of_mem _ ht) (Finset.image_subset_image hct))
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h1, h2⟩ := F1.Glue.mem_facets_iff.1 hc
    refine ⟨⟨c, h1, rfl⟩, fun t ht hct => ?_⟩
    obtain ⟨c', h3, rfl⟩ := Finset.mem_image.1 ht
    rw [h2 c' h3 ((Finset.image_subset_image_iff he).1 hct)]

section Fan1
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM in
theorem wk_ex : ∃ ω k, IsFundamentalWeights M ω ∧ IsDecoration cs χ k := (FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).1

include hM in
/-- the complex of the linked pairs is a complete simplicial fan, for every `m ≥ 1` -/
theorem fan_all {m : ℕ} (hm : 1 ≤ m) {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) :
    F75.IsCompleteFan ⊤ (fun a : FUSSRED.Cop Bool (FUSS.FussVtx B) => FUSSRAY.ray χ m a.cp a.vx) (FUSSFAN.Xi cs χ m vt) := by
  rcases hm.lt_or_eq with h | rfl
  · obtain ⟨hcert⟩ := FUSSFAN.cert cs χ hM hV h
    exact F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hcert
  · obtain ⟨ω, k, hω, hk⟩ := wk_ex hM χ
    rw [xi_one cs χ hM hω hk hV]
    exact (FANONE.ph_fan cs χ hM hω hk).1

include hM hst in
/-- **Corollary 15**: -/
theorem lksph_all {m : ℕ} (hm : 1 ≤ m) : LKSPH χ st m := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm
  exact lksph hM χ hm hst hV (fan_all hM χ hm hV)

include hM hst in
/-- **Corollary 15**: -/
theorem total_all {m : ℕ} (hm : 1 ≤ m) : TOTAL χ st m := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm
  exact total hM χ hm hst hV (fan_all hM χ hm hV)

include hM hst in
/-- **Proposition 14, the number** -/
theorem nw_one : NW χ st 1 = Nat.card W * FANCOUNT.Cat χ ^ 2 := by
  classical
  obtain ⟨ω, k, hω, hk⟩ := wk_ex hM χ
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := 1) le_rfl
  rw [nw_num hM χ le_rfl hst hV, num_fac, xi_one cs χ hM hω hk hV]
  unfold FANONE.Ph
  rw [fac_im FANONE.one_inj, Finset.card_image_of_injective _ (Finset.image_injective FANONE.one_inj)]
  exact ((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).2.1.2

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hk in
theorem cone_dbl {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) :
    F75.coneOf (fun a : FUSSRED.Cop Bool (FUSS.FussVtx B) => FUSSRAY.ray χ 1 a.cp a.vx) (c.image FANONE.one) = F74.coneOf (xiRay χ k) c :=
  FANONE.cone_im FANONE.one_inj fun a ha => FANONE.ray_one cs χ hM hk a (FANONE.xi_v cs χ hc ha)

include hM hst hω hk in
theorem cns_one : Cns χ st 1 = DblMax cs χ ω k := by
  classical
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := 1) le_rfl
  rw [FUSSLEVONE.Cns_fac hM χ hst le_rfl hV, xi_one cs χ hM hω hk hV]
  unfold FANONE.Ph
  rw [fac_im FANONE.one_inj]
  ext K; constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
    exact ⟨c, hc, cone_dbl hM χ hk (F1.Glue.mem_facets_iff.1 hc).1⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ hc, (cone_dbl hM χ hk (F1.Glue.mem_facets_iff.1 hc).1).symm⟩

include hM hst hω hk in
theorem fanm_one : Fanm χ st 1 = DblAll cs χ ω k := by
  classical
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := 1) le_rfl
  rw [FUSSLEVONE.Fanm_pts hM χ hst le_rfl hV (fan_all hM χ le_rfl hV), xi_one cs χ hM hω hk hV]
  unfold FANONE.Ph
  ext K; constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
    exact ⟨c, hc, cone_dbl hM χ hk hc⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ hc, (cone_dbl hM χ hk hc).symm⟩

include hM hst hω hk in
theorem pairs_bij : Set.BijOn (fun p => (tau χ 1 p.1 p.2 : Set ((B →₀ ℝ) × (B →₀ ℝ)))) (LkPairs χ st 1) (DblMax cs χ ω k) := by
  have him : (fun p => (tau χ 1 p.1 p.2 : Set ((B →₀ ℝ) × (B →₀ ℝ)))) '' LkPairs χ st 1 = DblMax cs χ ω k := by
    rw [← cns_one hM χ hst hω hk]
    ext T; constructor
    · rintro ⟨⟨A, A'⟩, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨A, h1, A', h2, h3, rfl⟩
    · rintro ⟨A, h1, A', h2, h3, rfl⟩; exact ⟨(A, A'), ⟨h1, h2, h3⟩, rfl⟩
  have hfin : (LkPairs χ st 1).Finite := by
    refine ((fcs_finite (m := 1) hM χ hst).prod (fcs_finite (m := 1) hM χ hst)).subset ?_
    rintro p ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  refine ⟨fun p hp => him ▸ ⟨p, hp, rfl⟩, Set.injOn_of_ncard_image_eq ?_ hfin, fun K hK => by rwa [← him] at hK⟩
  rw [him]
  exact (((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).2.2.1.2).trans (nw_one hM χ hst).symm

include hM hst in
/-- the vectors of the vertices span pairwise different rays, for every `m ≥ 1` -/
theorem rays_ne {m : ℕ} (hm : 1 ≤ m) (b : Bool) {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} (hA : A ∈ Fcs χ st m) {v : Set ((ℤ × B) × (B →₀ ℝ))} (hv : v ∈ A) :
    rv χ m b v ≠ 0 ∧ ∀ (b' : Bool), ∀ A' ∈ Fcs χ st m, ∀ v' ∈ A', VIII11J.cone {rv χ m b v} = VIII11J.cone {rv χ m b' v'} → b = b' ∧ v = v' := by
  have hω : IsFundamentalWeights M (VIII11J.om M) := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm
  have hr := (FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).2.1
  have key : ∀ A ∈ Fcs χ st m, ∀ v ∈ A, VIII11C.IsV cs χ (VIII11J.om M) st m v ∧ VIII11C.Ps cs χ vt v ∈ verts (P1OF.cpfL cs χ m) := by
    rintro A ⟨C, g, h1, rfl⟩ v hv
    rw [← VIII11J.fct_fac] at hv
    obtain ⟨A0, h2, h3⟩ := FUSSLEVONE.fct_fa cs χ hM hω hst' hm hV ((VIII11J.mcl_cl hM χ hst hm C).2 h1) g 0
    exact ⟨h3.1 v hv, FANUNIQ.sub_vert (FUSSFAN.cpx cs χ hM hV hm) h2.1 ((h3.2 _).2 ⟨v, hv, rfl⟩)⟩
  obtain ⟨h1, h2⟩ := key A hA v hv
  have e : ∀ (b : Bool) {v}, VIII11C.IsV cs χ (VIII11J.om M) st m v → rv χ m b v = FUSSRAY.ray χ m b (VIII11C.Ps cs χ vt v) := fun b v h => by
    rw [← VIII11J.rv_rv]; exact VIII11C.rv_Ps cs χ hM hω hst' hV h b
  refine ⟨by rw [e b h1]; exact (hr _ h2 b).1, fun b' A' hA' v' hv' h => ?_⟩
  obtain ⟨h3, h4⟩ := key A' hA' v' hv'
  rw [e b h1, e b' h3] at h
  obtain ⟨c, hc, h5⟩ := VIII11J.cone_ray (hr _ h2 b).1 h
  obtain ⟨h6, h7⟩ := (hr _ h2 b).2 _ h4 b' c hc h5
  exact ⟨h6, VIII11C.Ps_inj cs χ hM hω hst' hV h1 h3 h7⟩

include hM hst in
theorem fan_one : Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 * Fintype.card B ∧ VIII11J.IsCSFan (Fanm χ st 1) ∧ VIII11J.maxC (Fanm χ st 1) = Cns χ st 1 ∧
    ∀ T ∈ Cns χ st 1, IsSimp T (2 * Fintype.card B) := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := 1) le_rfl
  have hF := fan_all hM χ le_rfl hV
  have h1 := FUSSLEVONE.Fanm_pts hM χ hst le_rfl hV hF
  have h2 := FUSSLEVONE.Cns_fac hM χ hst le_rfl hV
  refine ⟨by rw [Module.finrank_prod, Module.finrank_finsupp_self, two_mul], h1 ▸ VIII11J.csfan hF, ?_, fun T hT => ?_⟩
  · rw [h1, h2]; ext σ; exact VIII11J.max_iff hF σ
  · rw [h2] at hT
    obtain ⟨c, hc, rfl⟩ := hT
    obtain ⟨A, A', hP, rfl⟩ := (FUSSFAN.fac_iff cs χ).1 hc
    exact (VIII11J.simp_iff hF (F1.Glue.mem_facets_iff.1 hc).1 _).2 (VIII11C.pr_card cs χ hP)

end Fan1

theorem sameobj : SAMEOBJ := fun _ _ _ _ _ _ _ cs hM χ =>
  ⟨fun _ hst _ _ hm hV => nw_num hM χ hm hst hV, fun _ hω _ hk _ hV _ hv _ hv' => lk_iff cs χ hM hω hk hV hv hv'⟩

theorem levelone : LEVELONE := by
  intro B W _ _ M _ _ cs hM χ st hst
  refine ⟨fan_one hM χ hst, fun b A hA v hv => rays_ne hM χ hst le_rfl b hA hv, ⟨wk_ex hM χ, fun ω hω k hk => ⟨pairs_bij hM χ hst hω hk, fanm_one hM χ hst hω hk⟩⟩, nw_one hM χ hst⟩

end FUSSLEVONE

/-! ## Part 7. The polynomials -/
namespace FUSSLEVONE

open F1 F16 F74 FUSSPL VIII11M SMALLROWS

section Pol
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in

theorem flagw_all {m : ℕ} (hm : 1 ≤ m) : SMALLROWS.FLAGW χ st m := ((FUSSFLAG.unitProof_FUSSFLAG cs hM χ m hm).2 st hst).2.2.2.2

theorem poly_ext {R R' : Polynomial ℚ} (a : ℕ) (h : ∀ m : ℕ, a ≤ m → R.eval (m : ℚ) = R'.eval (m : ℚ)) : R = R' := by
  refine Polynomial.eq_of_infinite_eval_eq R R' (Set.Infinite.mono (s := (fun m : ℕ => (m : ℚ)) '' Set.Ici a) ?_ ((Set.Ici_infinite a).image Nat.cast_injective.injOn))
  rintro _ ⟨m, hm, rfl⟩
  exact h m hm

include hM hst in
/-- **the correction formula for every `m ≥ 1`, with no premise** -/
theorem corr_all : ∃ Φ : ℕ → Polynomial ℚ, (∀ j m : ℕ, 1 ≤ m → j ≤ m → (FW χ st m j : ℚ) = (Φ j).eval (m : ℚ)) ∧
    ∀ m : ℕ, 1 ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * ((Φ (Fintype.card B)).eval (m : ℚ) +
      ∑ j ∈ Finset.Ioc m (Fintype.card B / 2), (cnum (Fintype.card B) j : ℚ) * ((FW χ st m j : ℚ) - (Φ j).eval (m : ℚ))) := by
  obtain ⟨Φ, h1, -, h3, -⟩ := ((SMALLROWS.unitProof_SMALLROWS.2 B W M cs hM χ).2 st hst).2.2.2.2.2.1
  have hf : ∀ j m : ℕ, 1 ≤ m → j ≤ m → (FW χ st m j : ℚ) = (Φ j).eval (m : ℚ) := fun j m hm hj => h1 j m hm hj (flagw_all hM χ hst hm)
  refine ⟨Φ, hf, fun m hm => ?_⟩
  set n := Fintype.card B with hn
  have hW : (Nat.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hT : ∀ m : ℕ, 1 ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * ∑ j ∈ Finset.range (n / 2 + 1), (cnum n j : ℚ) * (FW χ st m j : ℚ) := fun m hm => by
    have := congrArg (fun z : ℤ => (z : ℚ)) (total_all hM χ hst hm).1
    push_cast at this
    exact this
  let P : Polynomial ℚ := ∑ j ∈ Finset.range (n / 2 + 1), Polynomial.C (cnum n j : ℚ) * Φ j
  have hPe : ∀ x : ℚ, P.eval x = ∑ j ∈ Finset.range (n / 2 + 1), (cnum n j : ℚ) * (Φ j).eval x := fun x => by
    rw [show P.eval x = ∑ j ∈ Finset.range (n / 2 + 1), (Polynomial.C (cnum n j : ℚ) * Φ j).eval x from map_sum (Polynomial.evalRingHom x) _ _]
    exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hP : Φ n = P := poly_ext (max 1 n) fun m hm => by
    have a1 : 1 ≤ m := (le_max_left _ _).trans hm
    have a2 : n ≤ m := (le_max_right _ _).trans hm
    have h4 := h3 m a1
    have h5 := hT m a1
    rw [h4, Nat.cast_mul] at h5
    rw [← hf n m a1 a2, mul_left_cancel₀ hW h5, hPe]
    exact Finset.sum_congr rfl fun j hj => by rw [hf j m a1 (by have := Finset.mem_range.1 hj; omega)]
  rw [hT m hm, hP, hPe]
  congr 1
  have hsub : Finset.Ioc m (n / 2) ⊆ Finset.range (n / 2 + 1) := fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Ioc.1 hj).2)
  have h6 : ∑ j ∈ Finset.Ioc m (n / 2), (cnum n j : ℚ) * ((FW χ st m j : ℚ) - (Φ j).eval (m : ℚ)) = ∑ j ∈ Finset.range (n / 2 + 1), (cnum n j : ℚ) * ((FW χ st m j : ℚ) - (Φ j).eval (m : ℚ)) := by
    refine Finset.sum_subset hsub fun j h7 h8 => ?_
    rw [hf j m hm, sub_self, mul_zero]
    by_contra h9
    exact h8 (Finset.mem_Ioc.2 ⟨not_le.1 h9, Nat.lt_succ_iff.1 (Finset.mem_range.1 h7)⟩)
  rw [h6, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

include hM hst in
/-- **one polynomial for all `m ≥ max(1, n/2)`**, for a finite group without other instances -/
theorem half_ex : ∃ R : Polynomial ℚ, (∀ m : ℕ, max 1 (Fintype.card B / 2) ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * R.eval (m : ℚ)) ∧
    ∀ (a : ℕ) (R' : Polynomial ℚ), (∀ m : ℕ, a ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * R'.eval (m : ℚ)) → R' = R := by
  obtain ⟨Φ, -, h⟩ := corr_all hM χ hst
  have hW : (Nat.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ∀ m : ℕ, max 1 (Fintype.card B / 2) ≤ m → (NW χ st m : ℚ) = (Nat.card W : ℚ) * (Φ (Fintype.card B)).eval (m : ℚ) := fun m hm => by
    rw [h m ((le_max_left _ _).trans hm), Finset.Ioc_eq_empty (not_lt.2 ((le_max_right _ _).trans hm)), Finset.sum_empty, add_zero]
  refine ⟨_, h1, fun a R' hR' => poly_ext (max a (max 1 (Fintype.card B / 2))) fun m hm => ?_⟩
  exact mul_left_cancel₀ hW ((hR' m ((le_max_left _ _).trans hm)).symm.trans (h1 m ((le_max_right _ _).trans hm)))

end Pol

theorem linksone : LINKSONE := fun _ _ _ _ _ _ _ _ hM χ _ hst =>
  ⟨fun _ hm => lksph_all hM χ hst hm, fun _ hm => total_all hM χ hst hm, corr_all hM χ hst⟩

theorem halfrange : HALFRANGE := by
  obtain ⟨lam, α, ω, h1, -, -, h2, H⟩ := CONECOUNT.unitProof_FUSSCONE
  refine ⟨lam, h1, h2, ?_⟩
  intro B W _ _ M _ _ _ cs hM χ st hst
  obtain ⟨R, hR, hu⟩ := half_ex hM χ hst
  have hW : (Nat.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hW' : (Nat.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨R, hR, fun R' h => hu _ R' h, ?_, fun hn => ?_⟩
  · obtain ⟨p, hp⟩ := JALL.rpow_poly (ℓ := PRINTBR.reflLen cs) (JALL.onW cs lam) (χ.prod true * χ.prod false)
    have e : R.map (algebraMap ℚ ℝ) = p.comp (Polynomial.X + Polynomial.C (2 / (χ.order : ℝ))) := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := (fun m : ℕ => (m : ℝ)) '' Set.Ici (max 1 (Fintype.card B))) ?_ ((Set.Ici_infinite _).image Nat.cast_injective.injOn))
      rintro _ ⟨m, hm, rfl⟩
      have hm' : max 1 (Fintype.card B) ≤ m := hm
      have a1 : 1 ≤ m := (le_max_left _ _).trans hm'
      have a2 : Fintype.card B ≤ m := (le_max_right _ _).trans hm'
      obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) a1
      have h3 := (H B W M cs hM χ m vt a2 hV).1
      rw [← nw_num hM χ a1 hst hV] at h3
      have h4 := congrArg (fun q : ℚ => (q : ℝ)) (hR m (max_le a1 ((Nat.div_le_self _ _).trans a2)))
      push_cast at h4
      have h5 : (R.map (algebraMap ℚ ℝ)).eval (m : ℝ) = ((R.eval (m : ℚ) : ℚ) : ℝ) := by
        have := Polynomial.eval_map_algebraMap R (m : ℝ)
        rw [this]
        have := Polynomial.aeval_algebraMap_apply ℝ (m : ℚ) R
        simpa using this
      change (R.map (algebraMap ℚ ℝ)).eval (m : ℝ) = (p.comp (Polynomial.X + Polynomial.C (2 / (χ.order : ℝ)))).eval (m : ℝ)
      rw [h5, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hp]
      exact mul_left_cancel₀ hW (h4.symm.trans h3)
    intro x
    rw [e, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hp]
  · have h3 := hR 1 (max_le le_rfl (by omega))
    rw [nw_one hM χ hst] at h3
    push_cast at h3
    exact (mul_left_cancel₀ hW' h3).symm

theorem unitProof_FUSSLEVONE : UNIT_FUSSLEVONE :=
  ⟨fun B W _ _ M _ _ cs hM χ => (SMALLROWS.unitProof_SMALLROWS.2 B W M cs hM χ).1, sameobj, levelone, linksone, halfrange⟩

end FUSSLEVONE
