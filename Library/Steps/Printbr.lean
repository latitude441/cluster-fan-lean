/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Tdim
public import Library.StepsL3s.Shend

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FUSS

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

/-- A vertex `(β, k, y)` of the Fuss complex: a coloured label `(β, k)` (`β` an almost positive root, `k` its colour) and a point `y`. -/
structure FussVtx (B : Type) where
  /-- The almost positive root. -/
  root : B →₀ ℝ
  /-- The colour. -/
  colour : ℕ
  /-- The point. -/
  pt : B →₀ ℝ

/-- A linear order on the vertices; -/
@[instance_reducible]
noncomputable def FussVtx.linearOrder (B : Type) : LinearOrder (FussVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `(β, k)` with `β` a positive root and `1 ≤ k ≤ m`, and `(-α_i, 1)` with `α_i` a simple root: a negative simple root has the one colour `1`. -/
noncomputable def labelsM [Fintype B] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) : Finset ((B →₀ ℝ) × ℕ) :=
  (aPos cs ×ˢ Finset.Icc 1 m).filter fun a => a.1 ∈ positiveRoots cs ∨ a.2 = 1

open Classical in
/-- `(β, k) ↦ (β, k + 1)` for a positive root `β` and a colour `k < m`; -/
noncomputable def rotM [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
  if a.1 ∈ positiveRoots cs ∧ a.2 < m then (a.1, a.2 + 1) else (Rphi χ a.1, 1)

/-- `-α_i` and `(β, k)` are compatible iff `β` has `α_i`-coefficient `0`, and the relation is invariant under `R_m`. for some
`n` and `i`, `R_m^n a = (-α_i, 1)` and the root of `R_m^n b` has `α_i`-coefficient `0`. -/
def CompatM [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a b : (B →₀ ℝ) × ℕ) : Prop :=
  ∃ (n : ℕ) (i : B), (rotM χ m)^[n] a = (-simpleRoot i, 1) ∧ ((rotM χ m)^[n] b).1 i = 0

open Classical in
/-- the sets of pairwise compatible coloured labels. -/
noncomputable def gammaM [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : Finset (Finset ((B →₀ ℝ) × ℕ)) :=
  (labelsM cs m).powerset.filter fun f => ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatM χ m a b

open Classical in
/-- the faces `{(β, k, σ(u) x_β) : (β, k) ∈ f}`, `f` a face of the `m`-cluster complex, `u ∈ W`. The point depends on the root
alone, not on the colour. -/
noncomputable def cpfM [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Finset (Finset (FussVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  ((gammaM χ m) ×ˢ (Finset.univ : Finset W)).image fun p =>
    p.1.image fun a => (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs p.2 (xv χ a.1)⟩ : FussVtx B)

open Classical in
/-- the faces whose label set has positive roots only (no label `-α_i`). -/
noncomputable def cpfMPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Finset (Finset (FussVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  (((gammaM χ m).filter fun f => ∀ a ∈ f, a.1 ∈ positiveRoots cs) ×ˢ (Finset.univ : Finset W)).image fun p =>
    p.1.image fun a => (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs p.2 (xv χ a.1)⟩ : FussVtx B)

end Defs

/-- for every finite irreducible Coxeter system, every colouring `χ` of its nodes by two classes of pairwise commuting simple reflections and every `m ≥ 1`, the Fuss
complex `CPF^(m)(W)` is pure and shellable, and its facets have as many vertices as there are nodes. -/
def FUSS_A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → SHL.Shellable (cpfM cs χ m) ∧ dim (cpfM cs χ m) + 1 = (Fintype.card B : ℤ)

/-- the same for the positive part of `CPF^(m)(W)`. -/
def FUSS_B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → SHL.Shellable (cpfMPos cs χ m) ∧ dim (cpfMPos cs χ m) + 1 = (Fintype.card B : ℤ)

open Classical in

def FUSS_ONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    gammaM χ 1 = (gammaC χ).image (fun f => f.image fun a => (a, 1)) ∧
      cpfM cs χ 1 = (cpf cs χ).image fun s => s.image fun v => (⟨v.root, 1, v.pt⟩ : FussVtx B)

/-- all three, without any hypothesis. -/
def UNIT_FUSS : Prop := FUSS_A ∧ FUSS_B ∧ FUSS_ONE

end FUSS

namespace PRINTBR

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def fixSp (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)

noncomputable def movSp (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)

/-- the least `k` such that `w` is a product of `k` reflections, a reflection being a
conjugate `u s_i u⁻¹` of a simple reflection (Section 2.2). -/
noncomputable def reflLen (cs : CoxeterSystem M W) (w : W) : ℕ :=
  sInf {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w}

/-- `c_•` is the product of the simple reflections of colour
`true` (the class `Π_•`), `c_◦` that of colour `false` (the class `Π_◦`). -/
noncomputable def coxC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : W :=
  χ.prod true * χ.prod false

/-- this is `u ≥ v` in the convention of Section 2.2 of
arXiv 2402.03052 (where `c` is the minimum), and `u ≼ v` in Athanasiadis and Tzanaki, Section 2.3. -/
def absOrd (cs : CoxeterSystem M W) (u v : W) : Prop :=
  reflLen cs u + reflLen cs (u⁻¹ * v) = reflLen cs v

/-- π ≥ c}` for the absolute order of Section 2.2
(`v ≥ w ⇔ ℓ(v) + ℓ(v⁻¹ w) = ℓ(w)`), i.e. `ℓ(π) + ℓ(π⁻¹ c) = ℓ(c)`. -/
def NC [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Set W :=
  {π | absOrd cs π (coxC χ)}

noncomputable def kreweras [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (π : W) : W :=
  χ.prod true * π * χ.prod false

/-- V^π ⊆ V^w}` (Section 2.2), as a set. -/
def ncPar (cs : CoxeterSystem M W) (π : W) : Set W :=
  {w | fixSp cs π ≤ fixSp cs w}

/-- The left coset `w S := {w y : y ∈ S}`. -/
def coset (w : W) (S : Set W) : Set W :=
  {x | ∃ y ∈ S, x = w * y}

/-- for an indexing `f = {α_1^{i_1}, …, α_k^{i_k}}` of the
face `f` (a list `l` without repetition whose set is `f`), the product `t_{α_1} ⋯ t_{α_k}` of the reflections of the
roots (the colour is forgotten; `t_α` is the reflection of the root `α`, so `t_{-α} = t_α`), when it lies in `NC` and is
a reduced factorization (`ℓ = k = #f`). -/
def prodF [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) : Set W :=
  {p | ∃ (l : List ((B →₀ ℝ) × ℕ)) (ts : List W), l.Nodup ∧ l.toFinset = f ∧
      List.Forall₂ (fun a t => IsRootReflection cs a.1 t) l ts ∧ p = ts.prod ∧ p ∈ NC cs χ ∧
      reflLen cs p = f.card}

def cpfP [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) :
    Set (Set W × Finset ((B →₀ ℝ) × ℕ)) :=
  {x | ∃ f ∈ gammaM χ m, ∃ p ∈ prodF cs χ f, ∃ w : W, x = (coset w (ncPar cs (kreweras χ p)), f)}

/-- the pairs `(w W_{f̄}, f)` with `f ∈ Δ^(m),+`, i.e. every
label of `f` has a positive root. -/
def cpfPPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) :
    Set (Set W × Finset ((B →₀ ℝ) × ℕ)) :=
  {x | ∃ f ∈ gammaM χ m, (∀ a ∈ f, a.1 ∈ positiveRoots cs) ∧ ∃ p ∈ prodF cs χ f, ∃ w : W,
      x = (coset w (ncPar cs (kreweras χ p)), f)}

/-- the product order of `PF` (reverse inclusion of cosets, Definition 2.3)
and of `Δ^(m)` (inclusion of faces). -/
def LeP {B W : Type} (x y : Set W × Finset ((B →₀ ℝ) × ℕ)) : Prop :=
  y.1 ⊆ x.1 ∧ x.2 ⊆ y.2

/-- left multiplication on the coset. -/
def actP {B W : Type} [Group W] (u : W) (x : Set W × Finset ((B →₀ ℝ) × ℕ)) : Set W × Finset ((B →₀ ℝ) × ℕ) :=
  (coset u x.1, x.2)

/-- `σ(u)` on the point. -/
noncomputable def actV (cs : CoxeterSystem M W) (u : W) (v : FussVtx B) : FussVtx B :=
  ⟨v.root, v.colour, CoxeterSystem.geometricRepresentation cs u v.pt⟩

end Defs

/-- Amer. Math. Soc.
202 (2009), no. 949, Theorem 2.4.7 (1), resting on Carter's Lemma 2.4.5 = Carter, Compositio Math. 25 (1972),
Lemma 2): for every element `π` of a finite real reflection group, `ℓ_T(π) = dim Mov(π)`. Here `W` is a finite
Coxeter group in its geometric representation. -/
def CARTER : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (w : W),
    reflLen cs w = Module.finrank ℝ (movSp cs w)

/-- Math. 167 (2008), Theorem 2.3, the direction "only if", with the order of the factors
forgotten: `Φ` irreducible, `Π_+ ⊎ Π_-` a splitting into pairwise orthogonal classes, `γ` the product of the
reflections of `Π_+` followed by those of `Π_-`; every face `σ` of `Δ^m(Φ)` has an indexing whose product `w_σ` of
reflections satisfies `w_σ ≼ γ` and `ℓ_T(w_σ) = |σ|`. In their convention the rotation sends `-α` to `α` for
`α ∈ Π_-`, so `Π_-` is the class of colour `true` here and `γ = c_◦ c_•`. -/
def AT23 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ f ∈ gammaM χ m,
      ∃ (l : List ((B →₀ ℝ) × ℕ)) (ts : List W), l.Nodup ∧ l.toFinset = f ∧
        List.Forall₂ (fun a t => IsRootReflection cs a.1 t) l ts ∧
        absOrd cs ts.prod (χ.prod false * χ.prod true) ∧ reflLen cs ts.prod = f.card

def BRIDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∃ Φ : Set W × Finset ((B →₀ ℝ) × ℕ) → Finset (FussVtx B),
      Set.BijOn Φ (cpfP cs χ m) (↑(cpfM cs χ m) : Set (Finset (FussVtx B))) ∧
      Set.BijOn Φ (cpfPPos cs χ m) (↑(cpfMPos cs χ m) : Set (Finset (FussVtx B))) ∧
      (∀ x ∈ cpfP cs χ m, ∀ y ∈ cpfP cs χ m, (Φ x ⊆ Φ y ↔ LeP x y)) ∧
      (∀ (u : W), ∀ x ∈ cpfP cs χ m, actP u x ∈ cpfP cs χ m ∧ Φ (actP u x) = (Φ x).image (actV cs u))

/-- the bridge, relative to the two cited theorems. -/
def UNIT_PRINTBR : Prop := CARTER → AT23 → BRIDGE

end PRINTBR

namespace HXPRINTBR

open F1 F16 FUSS PRINTBR

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FussVtx.linearOrder

section Lin

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable abbrev sg (cs : CoxeterSystem M W) (w : W) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  CoxeterSystem.geometricRepresentation cs w

theorem sg_mul (cs : CoxeterSystem M W) (a b : W) (v : B →₀ ℝ) : sg cs (a * b) v = sg cs a (sg cs b v) := by
  show CoxeterSystem.geometricRepresentation cs (a * b) v = _
  rw [map_mul]; rfl

theorem sg_one (cs : CoxeterSystem M W) (v : B →₀ ℝ) : sg cs 1 v = v := by
  simp [sg]

theorem sg_inv_sg (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) : sg cs a⁻¹ (sg cs a v) = v := by
  rw [← sg_mul, inv_mul_cancel, sg_one]

theorem sg_sg_inv (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) : sg cs a (sg cs a⁻¹ v) = v := by
  rw [← sg_mul, mul_inv_cancel, sg_one]

theorem mem_fix {cs : CoxeterSystem M W} {w : W} {v : B →₀ ℝ} : v ∈ fixSp cs w ↔ sg cs w v = v := by
  simp [fixSp, LinearMap.mem_ker, sub_eq_zero]

theorem sub_mem_mov (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) : sg cs w v - v ∈ movSp cs w :=
  ⟨v, by simp [sg]⟩

theorem fix_one (cs : CoxeterSystem M W) (v : B →₀ ℝ) : v ∈ fixSp cs 1 := mem_fix.2 (sg_one cs v)

theorem fin_mov [Fintype B] (cs : CoxeterSystem M W) (w : W) :
    Module.finrank ℝ (movSp cs w) + Module.finrank ℝ (fixSp cs w) = Fintype.card B := by
  have h := LinearMap.finrank_range_add_finrank_ker (sg cs w - LinearMap.id)
  rw [Module.finrank_finsupp_self] at h
  exact h

theorem carter' (hC : CARTER) [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    reflLen cs w + Module.finrank ℝ (fixSp cs w) = Fintype.card B := by
  rw [hC B W M cs w]; exact fin_mov cs w

theorem mov_mul (cs : CoxeterSystem M W) (a b : W) : movSp cs (a * b) ≤ movSp cs a ⊔ movSp cs b := by
  rintro _ ⟨v, rfl⟩
  have h : (sg cs (a * b) - LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) v = (sg cs a (sg cs b v) - sg cs b v) + (sg cs b v - v) := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, sg_mul]; abel
  rw [h]
  exact Submodule.add_mem_sup (sub_mem_mov cs a _) (sub_mem_mov cs b v)

theorem mov_one (cs : CoxeterSystem M W) : movSp cs (1 : W) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨v, rfl⟩
  simp [sg_one]

theorem simple_mov (cs : CoxeterSystem M W) (i : B) (u : B →₀ ℝ) :
    sg cs (cs.simple i) u - u ∈ Submodule.span ℝ {simpleRoot i} := by
  have h : sg cs (cs.simple i) = CoxeterMatrix.geometricReflection M i := by
    simp [sg, CoxeterSystem.geometricRepresentation, CoxeterSystem.lift_apply_simple]
  rw [h]
  simp only [CoxeterMatrix.geometricReflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply]
  rw [sub_sub_cancel_left]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem root_mov (cs : CoxeterSystem M W) {β : B →₀ ℝ} {t : W} (h : IsRootReflection cs β t) :
    movSp cs t ≤ Submodule.span ℝ {β} := by
  obtain ⟨w, i, hβ, rfl⟩ := h
  rintro _ ⟨v, rfl⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (simple_mov cs i (sg cs w⁻¹ v))
  have : (sg cs (w * cs.simple i * w⁻¹) - LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) v = sg cs w (sg cs (cs.simple i) (sg cs w⁻¹ v) - sg cs w⁻¹ v) := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, sg_mul, sg_mul, map_sub, sg_sg_inv]
  rw [this, ← hr, map_smul, hβ]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem list_mov (cs : CoxeterSystem M W) {l : List ((B →₀ ℝ) × ℕ)} {ts : List W}
    (h : List.Forall₂ (fun a t => IsRootReflection cs a.1 t) l ts) :
    movSp cs ts.prod ≤ Submodule.span ℝ {v | ∃ a ∈ l, v = a.1} := by
  induction h with
  | nil => simp [mov_one]
  | @cons a t l ts hat _ ih =>
    rw [List.prod_cons]
    refine (mov_mul cs t ts.prod).trans (sup_le ((root_mov cs hat).trans (Submodule.span_mono ?_))
      (ih.trans (Submodule.span_mono ?_)))
    · intro v hv; rw [Set.mem_singleton_iff] at hv; exact ⟨a, List.mem_cons_self .., hv⟩
    · rintro v ⟨b, hb, rfl⟩; exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩

end Lin

section Key

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem invol [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    sg cs (χ.prod b) (sg cs (χ.prod b) v) = v := by
  have h : χ.prod b * χ.prod b = 1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) b
  rw [← sg_mul, h, sg_one]

theorem xv_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - sg cs (coxC χ) (xv χ a) = a :=
  (F16.one_sub_cox_bijective cs χ).2 a

theorem fix_c_bot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : fixSp cs (coxC χ) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have h0 : ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - sg cs (coxC χ)) v = ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - sg cs (coxC χ)) 0 := by
    simp [mem_fix.1 hv]
  exact (Submodule.mem_bot ℝ).2 ((F16.one_sub_cox_bijective cs χ).1.1 h0)

/-- The key fact: for `p` a product of Proposition 2.17, the fixed space of `p⁻¹ c` is spanned by the points `x_a`,
`a ∈ f`. -/
theorem keyfix (hC : CARTER) [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f : Finset ((B →₀ ℝ) × ℕ)} {p : W} (hp : p ∈ prodF cs χ f) :
    fixSp cs (p⁻¹ * coxC χ) = Submodule.span ℝ ((fun a => xv χ a.1) '' (f : Set ((B →₀ ℝ) × ℕ))) := by
  classical
  obtain ⟨l, ts, -, hlf, hfa, rfl, hnc, hlen⟩ := hp
  set p := ts.prod with hpdef
  set c := coxC χ with hcdef
  set q := p⁻¹ * c with hqdef
  have hcq : c = p * q := by rw [hqdef, mul_inv_cancel_left]
  have Cc := carter' hC cs c
  have Cp := carter' hC cs p
  have Cq := carter' hC cs q
  have Mc := fin_mov cs c
  have Mp := fin_mov cs p
  have Mq := fin_mov cs q
  have hfc : Module.finrank ℝ (fixSp cs c) = 0 := by rw [hcdef, fix_c_bot]; simp
  have hnc' : reflLen cs p + reflLen cs q = reflLen cs c := hnc
  -- the span of the roots of `f`
  set S : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ ((f.image Prod.fst : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) with hS
  have hSl : Submodule.span ℝ {v | ∃ a ∈ l, v = a.1} = S := by
    rw [hS]; congr 1; ext v
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, ← hlf, List.mem_toFinset]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  have hpS : movSp cs p ≤ S := hSl ▸ list_mov cs hfa
  have hSle : Module.finrank ℝ S ≤ f.card :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  have hpeq : movSp cs p = S := Submodule.eq_of_le_of_finrank_le hpS (by omega)
  -- `mov c = ⊤ ≤ mov p ⊔ mov q`, so `mov p ⊓ mov q = ⊥`
  have hsup : movSp cs p ⊔ movSp cs q = ⊤ := by
    rw [eq_top_iff]
    have htop : movSp cs c = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_finsupp_self]; omega
    rw [← htop, hcq]; exact mov_mul cs p q
  have hinf : movSp cs p ⊓ movSp cs q = ⊥ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (movSp cs p) (movSp cs q)
    rw [hsup, finrank_top, Module.finrank_finsupp_self] at h
    apply Submodule.finrank_eq_zero.1
    omega
  -- every `x_a`, `a ∈ f`, is fixed by `q`
  have hfixq : ∀ a ∈ f, sg cs q (xv χ a.1) = xv χ a.1 := by
    intro a ha
    set y := xv χ a.1
    set d := sg cs q y - y with hd
    have hy : y - sg cs p (sg cs q y) = a.1 := by
      have := xv_eq cs χ a.1; rw [← hcdef, hcq, sg_mul] at this; exact this
    have hdq : d ∈ movSp cs q := sub_mem_mov cs q y
    have haS : a.1 ∈ movSp cs p := by
      rw [hpeq]; exact Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨a, ha, rfl⟩)
    have hdp : d ∈ movSp cs p := by
      have hq' : sg cs q y = y + d := by rw [hd]; abel
      have : d = -a.1 - (sg cs p y - y) - (sg cs p d - d) := by
        rw [← hy, hq', map_add]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ haS) (sub_mem_mov cs p y))
        (sub_mem_mov cs p d)
    have : d ∈ movSp cs p ⊓ movSp cs q := ⟨hdp, hdq⟩
    rw [hinf, Submodule.mem_bot] at this
    rw [hd] at this; exact sub_eq_zero.1 this
  have hle : Submodule.span ℝ ((fun a => xv χ a.1) '' (f : Set ((B →₀ ℝ) × ℕ))) ≤ fixSp cs q := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact mem_fix.2 (hfixq a ha)
  -- dimensions
  set φ : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id - sg cs c with hφ
  have hφinj : Function.Injective φ := (F16.one_sub_cox_bijective cs χ).1.1
  have hmap : (Submodule.span ℝ ((fun a => xv χ a.1) '' (f : Set ((B →₀ ℝ) × ℕ)))).map φ = S := by
    rw [Submodule.map_span, hS, Finset.coe_image, Set.image_image]
    congr 1
    apply Set.image_congr
    intro a _
    simp only [hφ, LinearMap.sub_apply, LinearMap.id_apply]
    exact xv_eq cs χ a.1
  have hX : Module.finrank ℝ (Submodule.span ℝ ((fun a => xv χ a.1) '' (f : Set ((B →₀ ℝ) × ℕ)))) = f.card := by
    rw [(Submodule.equivMapOfInjective φ hφinj _).finrank_eq, hmap, ← hpeq]
    omega
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

theorem fix_kre [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : W) (v : B →₀ ℝ) :
    v ∈ fixSp cs (kreweras χ p) ↔ sg cs (χ.prod false) v ∈ fixSp cs (p⁻¹ * coxC χ) := by
  rw [mem_fix, mem_fix]
  simp only [kreweras, coxC, sg_mul]
  have hu : sg cs (χ.prod false) (sg cs (χ.prod false) v) = v := invol cs χ false v
  rw [hu]
  constructor
  · intro h
    conv_lhs => rw [← h]
    rw [invol, sg_inv_sg]
  · intro h
    conv_lhs => rw [← h]
    rw [sg_sg_inv, invol]

theorem ncPar_iff (hC : CARTER) [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f : Finset ((B →₀ ℝ) × ℕ)} {p : W} (hp : p ∈ prodF cs χ f) (u : W) :
    u ∈ ncPar cs (kreweras χ p) ↔
      ∀ a ∈ f, sg cs u (sg cs (χ.prod false) (xv χ a.1)) = sg cs (χ.prod false) (xv χ a.1) := by
  have hk := keyfix hC cs χ hp
  constructor
  · intro hu a ha
    apply mem_fix.1
    apply hu
    rw [fix_kre, invol, hk]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  · intro h v hv
    rw [fix_kre, hk] at hv
    have hsp : Submodule.span ℝ ((fun a => xv χ a.1) '' (f : Set ((B →₀ ℝ) × ℕ))) ≤
        (fixSp cs u).comap (sg cs (χ.prod false)) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      exact mem_fix.2 (h a ha)
    have := hsp hv
    rw [Submodule.mem_comap, invol] at this
    exact this

theorem isRefl_inv (cs : CoxeterSystem M W) {t : W} (h : cs.IsReflection t) : cs.IsReflection t⁻¹ := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨w, i, by simp [mul_assoc, CoxeterSystem.inv_simple]⟩

theorem isRefl_conj (cs : CoxeterSystem M W) (g : W) {t : W} (h : cs.IsReflection t) : cs.IsReflection (g * t * g⁻¹) := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨g * w, i, by group⟩

theorem len_inv_le (cs : CoxeterSystem M W) {w : W} {k : ℕ}
    (h : k ∈ {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w}) :
    k ∈ {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w⁻¹} := by
  obtain ⟨l, hl, hr, hp⟩ := h
  refine ⟨(l.map fun x => x⁻¹).reverse, by simp [hl], ?_, by rw [← List.prod_inv_reverse, hp]⟩
  intro t ht
  rw [List.mem_reverse, List.mem_map] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  exact isRefl_inv cs (hr x hx)

theorem reflLen_inv (cs : CoxeterSystem M W) (w : W) : reflLen cs w⁻¹ = reflLen cs w := by
  unfold reflLen
  congr 1
  ext k
  constructor
  · intro h; have := len_inv_le cs h; rwa [inv_inv] at this
  · exact len_inv_le cs

theorem len_conj_le (cs : CoxeterSystem M W) (g : W) {w : W} {k : ℕ}
    (h : k ∈ {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w}) :
    k ∈ {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = g * w * g⁻¹} := by
  obtain ⟨l, hl, hr, hp⟩ := h
  refine ⟨l.map (MulAut.conj g), by simp [hl], ?_, ?_⟩
  · intro t ht
    rw [List.mem_map] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    rw [MulAut.conj_apply]
    exact isRefl_conj cs g (hr x hx)
  · rw [← map_list_prod, hp, MulAut.conj_apply]

theorem reflLen_conj (cs : CoxeterSystem M W) (g w : W) : reflLen cs (g * w * g⁻¹) = reflLen cs w := by
  unfold reflLen
  congr 1
  ext k
  constructor
  · intro h; have := len_conj_le cs g⁻¹ h; rwa [show g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w by group] at this
  · exact len_conj_le cs g

theorem rootRefl_inv (cs : CoxeterSystem M W) {β : B →₀ ℝ} {t : W} (h : IsRootReflection cs β t) : t⁻¹ = t := by
  obtain ⟨w, i, -, rfl⟩ := h
  simp [mul_assoc, CoxeterSystem.inv_simple]

theorem prod_reverse (cs : CoxeterSystem M W) {l : List ((B →₀ ℝ) × ℕ)} {ts : List W}
    (h : List.Forall₂ (fun a t => IsRootReflection cs a.1 t) l ts) : ts.reverse.prod = ts.prod⁻¹ := by
  induction h with
  | nil => simp
  | @cons a t l ts hat _ ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, ih, List.prod_cons, mul_inv_rev, rootRefl_inv cs hat]

theorem prod_inv_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) : (χ.prod b)⁻¹ = χ.prod b :=
  inv_eq_of_mul_eq_one_right (F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) b)

/-- The cited theorem of Athanasiadis and Tzanaki (for `γ = c_◦ c_•`) gives a product of Proposition 2.17 (for
`c = c_• c_◦`): reverse the indexing. -/
theorem prodF_of_AT [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {f : Finset ((B →₀ ℝ) × ℕ)}
    (h : ∃ (l : List ((B →₀ ℝ) × ℕ)) (ts : List W), l.Nodup ∧ l.toFinset = f ∧
        List.Forall₂ (fun a t => IsRootReflection cs a.1 t) l ts ∧
        absOrd cs ts.prod (χ.prod false * χ.prod true) ∧ reflLen cs ts.prod = f.card) :
    (prodF cs χ f).Nonempty := by
  obtain ⟨l, ts, hnd, hlf, hfa, hord, hlen⟩ := h
  have hrev := prod_reverse cs hfa
  set u := ts.prod
  refine ⟨ts.reverse.prod, l.reverse, ts.reverse, List.nodup_reverse.2 hnd,
    by ext x; rw [← hlf]; simp only [List.mem_toFinset, List.mem_reverse],
    List.forall₂_reverse_iff.2 hfa, rfl, ?_, by rw [hrev, reflLen_inv, hlen]⟩
  rw [hrev]
  unfold NC absOrd coxC
  unfold absOrd at hord
  have e1 : reflLen cs (χ.prod true * χ.prod false) = reflLen cs (χ.prod false * χ.prod true) := by
    rw [← reflLen_inv, mul_inv_rev, prod_inv_self, prod_inv_self]
  have e2 : reflLen cs (u⁻¹⁻¹ * (χ.prod true * χ.prod false)) = reflLen cs (u⁻¹ * (χ.prod false * χ.prod true)) := by
    rw [← reflLen_inv, inv_inv, mul_inv_rev, mul_inv_rev, prod_inv_self, prod_inv_self,
      ← reflLen_conj cs u⁻¹ (χ.prod false * χ.prod true * u⁻¹)]
    congr 1; group
  show reflLen cs u⁻¹ + reflLen cs (u⁻¹⁻¹ * (χ.prod true * χ.prod false)) = reflLen cs (χ.prod true * χ.prod false)
  rw [e1, e2, reflLen_inv]
  exact hord

end Key

section Poset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A chosen element of a set of `W`. -/
noncomputable def rep (C : Set W) : W := @Classical.epsilon W ⟨1⟩ (· ∈ C)

/-- the labels of `f` with the points `σ(z) x_a`. -/
noncomputable def face [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    Finset (FussVtx B) :=
  f.image fun a => (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (xv χ a.1)⟩ : FussVtx B)

/-- The bridge map: `(C, f) ↦` the face of `f` at `rep C · c_◦`. -/
noncomputable def Phi [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (x : Set W × Finset ((B →₀ ℝ) × ℕ)) :
    Finset (FussVtx B) :=
  face cs χ x.2 (rep x.1 * χ.prod false)

theorem one_mem_ncPar (cs : CoxeterSystem M W) (π : W) : (1 : W) ∈ ncPar cs π := fun v _ => fix_one cs v

theorem self_mem_coset (w : W) {S : Set W} (h : (1 : W) ∈ S) : w ∈ coset w S := ⟨1, h, (mul_one w).symm⟩

theorem pt_eq (hC : CARTER) [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f : Finset ((B →₀ ℝ) × ℕ)} {p : W} (hp : p ∈ prodF cs χ f) {w z : W}
    (hz : z ∈ coset w (ncPar cs (kreweras χ p))) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ f) :
    sg cs (z * χ.prod false) (xv χ a.1) = sg cs (w * χ.prod false) (xv χ a.1) := by
  obtain ⟨y, hy, rfl⟩ := hz
  rw [sg_mul, sg_mul, sg_mul, (ncPar_iff hC cs χ hp y).1 hy a ha]

theorem Phi_eq (hC : CARTER) [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f : Finset ((B →₀ ℝ) × ℕ)} {p : W} (hp : p ∈ prodF cs χ f) (w : W) :
    Phi cs χ (coset w (ncPar cs (kreweras χ p)), f) = face cs χ f (w * χ.prod false) := by
  have hrep : rep (coset w (ncPar cs (kreweras χ p))) ∈ coset w (ncPar cs (kreweras χ p)) :=
    @Classical.epsilon_spec W (· ∈ coset w (ncPar cs (kreweras χ p))) ⟨w, self_mem_coset w (one_mem_ncPar cs _)⟩
  unfold Phi face
  apply Finset.image_congr
  intro a ha
  simp only
  rw [show CoxeterSystem.geometricRepresentation cs (rep (coset w (ncPar cs (kreweras χ p))) * χ.prod false) (xv χ a.1)
      = sg cs (rep (coset w (ncPar cs (kreweras χ p))) * χ.prod false) (xv χ a.1) from rfl,
    pt_eq hC cs χ hp hrep ha]

theorem face_sub_iff [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f f' : Finset ((B →₀ ℝ) × ℕ)) (z z' : W) :
    face cs χ f z ⊆ face cs χ f' z' ↔ f ⊆ f' ∧ ∀ a ∈ f, sg cs z' (xv χ a.1) = sg cs z (xv χ a.1) := by
  unfold face
  constructor
  · intro h
    have key : ∀ a ∈ f, a ∈ f' ∧ sg cs z' (xv χ a.1) = sg cs z (xv χ a.1) := by
      intro a ha
      have hm := h (Finset.mem_image_of_mem _ ha)
      obtain ⟨a', ha', he⟩ := Finset.mem_image.1 hm
      simp only [FussVtx.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      have : a' = a := Prod.ext h1 h2
      subst this
      exact ⟨ha', h3⟩
    exact ⟨fun a ha => (key a ha).1, fun a ha => (key a ha).2⟩
  · rintro ⟨hs, hp⟩ v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    refine Finset.mem_image.2 ⟨a, hs ha, ?_⟩
    simp only [FussVtx.mk.injEq, true_and]
    exact hp a ha

theorem LeP_iff (hC : CARTER) [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f f' : Finset ((B →₀ ℝ) × ℕ)} {p p' : W} (hp : p ∈ prodF cs χ f) (hp' : p' ∈ prodF cs χ f') (w w' : W) :
    LeP (coset w (ncPar cs (kreweras χ p)), f) (coset w' (ncPar cs (kreweras χ p')), f') ↔
      f ⊆ f' ∧ ∀ a ∈ f, sg cs (w' * χ.prod false) (xv χ a.1) = sg cs (w * χ.prod false) (xv χ a.1) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun a ha => ?_⟩
    exact pt_eq hC cs χ hp (h1 (self_mem_coset w' (one_mem_ncPar cs _))) ha
  · rintro ⟨h2, h3⟩
    refine ⟨?_, h2⟩
    rintro z ⟨y', hy', rfl⟩
    refine ⟨w⁻¹ * (w' * y'), ?_, by group⟩
    rw [ncPar_iff hC cs χ hp]
    intro a ha
    have e1 := (ncPar_iff hC cs χ hp' y').1 hy' a (h2 ha)
    have e2 := h3 a ha
    rw [sg_mul, sg_mul] at e2
    rw [sg_mul, sg_mul, e1, e2, sg_inv_sg]

end Poset

section Main

theorem bridge (hC : CARTER) (hA : AT23) : BRIDGE := by
  intro B W _ _ M _ _ cs hirr χ m hm
  classical
  have mem_cpfM : ∀ (f : Finset ((B →₀ ℝ) × ℕ)) (z : W), f ∈ gammaM χ m → face cs χ f z ∈ cpfM cs χ m := by
    intro f z hf
    unfold cpfM
    exact Finset.mem_image.2 ⟨(f, z), Finset.mem_product.2 ⟨hf, @Finset.mem_univ W (Fintype.ofFinite W) _⟩, rfl⟩
  have mem_cpfMPos : ∀ (f : Finset ((B →₀ ℝ) × ℕ)) (z : W), f ∈ gammaM χ m → (∀ a ∈ f, a.1 ∈ positiveRoots cs) →
      face cs χ f z ∈ cpfMPos cs χ m := by
    intro f z hf hpos
    unfold cpfMPos
    exact Finset.mem_image.2 ⟨(f, z), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hf, hpos⟩, @Finset.mem_univ W (Fintype.ofFinite W) _⟩, rfl⟩
  -- order, both ways, on printed elements
  have hord : ∀ x ∈ cpfP cs χ m, ∀ y ∈ cpfP cs χ m, (Phi cs χ x ⊆ Phi cs χ y ↔ LeP x y) := by
    rintro _ ⟨f, -, p, hp, w, rfl⟩ _ ⟨f', -, p', hp', w', rfl⟩
    rw [Phi_eq hC cs χ hp, Phi_eq hC cs χ hp', face_sub_iff, LeP_iff hC cs χ hp hp']
  have hinj : ∀ x ∈ cpfP cs χ m, ∀ y ∈ cpfP cs χ m, Phi cs χ x = Phi cs χ y → x = y := by
    intro x hx y hy he
    have h1 := (hord x hx y hy).1 he.le
    have h2 := (hord y hy x hx).1 he.ge
    exact Prod.ext (Set.Subset.antisymm h2.1 h1.1) (Finset.Subset.antisymm h1.2 h2.2)
  have pos_sub : cpfPPos cs χ m ⊆ cpfP cs χ m := by
    rintro _ ⟨f, hf, -, p, hp, w, rfl⟩; exact ⟨f, hf, p, hp, w, rfl⟩
  refine ⟨Phi cs χ, ⟨?_, hinj, ?_⟩, ⟨?_, fun x hx y hy => hinj x (pos_sub hx) y (pos_sub hy), ?_⟩, hord, ?_⟩
  · rintro _ ⟨f, hf, p, hp, w, rfl⟩
    rw [Phi_eq hC cs χ hp]; exact mem_cpfM f _ hf
  · intro s hs
    have hs' : s ∈ cpfM cs χ m := hs
    unfold cpfM at hs'
    obtain ⟨⟨f, z⟩, hfz, rfl⟩ := Finset.mem_image.1 hs'
    have hf : f ∈ gammaM χ m := (Finset.mem_product.1 hfz).1
    obtain ⟨p, hp⟩ := prodF_of_AT cs χ (hA B W M cs hirr χ m hm f hf)
    refine ⟨(coset (z * (χ.prod false)⁻¹) (ncPar cs (kreweras χ p)), f), ⟨f, hf, p, hp, _, rfl⟩, ?_⟩
    rw [Phi_eq hC cs χ hp, inv_mul_cancel_right]
    rfl
  · rintro _ ⟨f, hf, hpos, p, hp, w, rfl⟩
    rw [Phi_eq hC cs χ hp]; exact mem_cpfMPos f _ hf hpos
  · intro s hs
    have hs' : s ∈ cpfMPos cs χ m := hs
    unfold cpfMPos at hs'
    obtain ⟨⟨f, z⟩, hfz, rfl⟩ := Finset.mem_image.1 hs'
    have hf2 := Finset.mem_filter.1 (Finset.mem_product.1 hfz).1
    obtain ⟨p, hp⟩ := prodF_of_AT cs χ (hA B W M cs hirr χ m hm f hf2.1)
    refine ⟨(coset (z * (χ.prod false)⁻¹) (ncPar cs (kreweras χ p)), f), ⟨f, hf2.1, hf2.2, p, hp, _, rfl⟩, ?_⟩
    rw [Phi_eq hC cs χ hp, inv_mul_cancel_right]
    rfl
  · rintro u _ ⟨f, hf, p, hp, w, rfl⟩
    have hco : actP u (coset w (ncPar cs (kreweras χ p)), f) = (coset (u * w) (ncPar cs (kreweras χ p)), f) := by
      unfold actP
      congr 1
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by group⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨w * y, ⟨y, hy, rfl⟩, by group⟩
    rw [hco]
    refine ⟨⟨f, hf, p, hp, u * w, rfl⟩, ?_⟩
    rw [Phi_eq hC cs χ hp, Phi_eq hC cs χ hp]
    unfold face
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _
    simp only [Function.comp, actV, FussVtx.mk.injEq, true_and]
    rw [mul_assoc]
    exact sg_mul cs u (w * χ.prod false) (xv χ a.1)

theorem unitProof_PRINTBR : UNIT_PRINTBR := bridge

end Main

end HXPRINTBR
