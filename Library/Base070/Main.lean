/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base070.Basic
public import Library.Base070.Ncp
public import Library.Base070.Para
public import Library.Base070.Sheet
public import Library.Base070.Top
public import Library.Base070.Line
public import Library.Base070.Cryst
public import Library.Base070.Conj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F70

open F1 F16

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for finite `W` and every vector `x`, the
stabiliser `Stab_W(x)` acts simply transitively on the positive systems `{β ∈ Φ_x : B(β, y) > 0}` of `Φ_x = {β ∈ Φ : B(β, x) = 0}`
(`y` regular on `Φ_x`): for two such `y`, `y'` exactly one `g` fixes `x` and maps the first onto the second. -/
theorem stab_posSys_simply_transitive [Fintype B] [Finite W] (cs : CoxeterSystem M W) (x y y' : B →₀ ℝ)
    (hy : ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 →
      F16.CoxeterMatrix.geometricForm M β y ≠ 0)
    (hy' : ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 →
      F16.CoxeterMatrix.geometricForm M β y' ≠ 0) :
    ∃! g : W, F16.CoxeterSystem.geometricRepresentation cs g x = x ∧
      ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 →
        (0 < F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs g β) y' ↔
          0 < F16.CoxeterMatrix.geometricForm M β y) := by
  exact F70.Para.stab_posSys_simply_transitive cs x y y' hy hy'

/-- for pairwise commuting `s_k`, `k ∈ T`,
and `c_T = Π_{k ∈ T} s_k`, a positive root `β` has `σ(c_T) β ≤ 0` (all coefficients) iff `β = α_k` for some `k ∈ T`. -/
theorem neg_of_commuting_simples [Fintype B] [Finite W] (cs : CoxeterSystem M W) (T : Finset B)
    (hT : ∀ i ∈ T, ∀ j ∈ T, Commute (cs.simple i) (cs.simple j))
    (β : B →₀ ℝ) (hβ : β ∈ F16.positiveRoots cs) :
    (∀ i, (F16.CoxeterSystem.geometricRepresentation cs
        (T.noncommProd cs.simple (fun i hi j hj _ => hT i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj))) β) i ≤ 0) ↔
      ∃ k ∈ T, β = F16.simpleRoot k := by
  exact F70.Para.neg_of_commuting_simples' cs T _ β hβ

/-- c_w x = N(a) := a_b^om -
a_w^om"; the factor
`1/2`: `c_w x_a = (1/2) (Σ_{i black} a_i ω_i - Σ_{i white} a_i ω_i)`. -/
theorem nf0 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : F59.IsFundWt M ω) (a : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) =
      (1 / 2 : ℝ) • ((Finset.univ.filter fun i => χ.colour i = true).sum (fun i => a i • ω i) -
        (Finset.univ.filter fun i => χ.colour i = false).sum (fun i => a i • ω i)) := by
  exact F70.Sheet.nf0 cs χ ω hω a

/-- no
`-1`, no irreducibility; let `w` have the
`(-1)`-eigenspace `ℝ q`, `q ≠ 0`.  Then for some `a ∈ W`, `i` and `c > 0`: -/
theorem minus_line [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (ω : B → B →₀ ℝ) (hω : F59.IsFundWt M ω) (w : W) (q : B →₀ ℝ) (hq : q ≠ 0)
    (hline : ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs w x = -x ↔ ∃ t : ℝ, x = t • q) :
    ∃ (a : W) (i : B) (c : ℝ), 0 < c ∧
      ((F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (ω i) = -ω i ∧
          F16.CoxeterSystem.geometricRepresentation cs a q = c • ω i) ∨
        ∃ i' : B, i' ≠ i ∧
          F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (ω i) = -ω i' ∧
          F16.CoxeterSystem.geometricRepresentation cs a q = c • (ω i + ω i') ∧
          F16.CoxeterSystem.geometricRepresentation cs (a * w * a⁻¹) (ω i - ω i') = ω i - ω i') := by
  exact F70.Line.minus_line cs ω hω w q hq hline

/-- if some element of `W` acts as `-1` and `e-(w) = 1`, then `Fix(-w)` is the line of a Coxeter ray:
`{x : σ(w) x = -x} = ℝ σ(a) ω_i` for some `a ∈ W` and some `i`. -/
theorem eMinus_one_coxeterLine [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (ω : B → B →₀ ℝ) (hω : F59.IsFundWt M ω) (w : W)
    (hneg : ∃ z : W, ∀ y : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs z y = -y)
    (hem : Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1)) = 1) :
    ∃ (a : W) (i : B), ∀ x : B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation cs w x = -x ↔
        ∃ t : ℝ, x = t • F16.CoxeterSystem.geometricRepresentation cs a (ω i) := by
  exact F70.Line.eMinus_one_coxeterLine cs ω hω w hneg hem

/-- PR in the crystallographic scope": `4 B(a, b)^2` is an integer for all roots `a`, `b`; the
record's predicate form is `top_pivot_single_node_crys`.  A root `u` moved by the product `c` of the simple reflections of the
colour `b` with `0 < B(u, c u)` is non-orthogonal to exactly ONE simple root `α_n` of that colour, and `4 B(u, α_n)^2 = 1`. -/
theorem top_pivot_single_node [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (hcrys : ∀ x ∈ F16.roots cs, ∀ y ∈ F16.roots cs,
      ∃ k : ℤ, 4 * (F16.CoxeterMatrix.geometricForm M x y) ^ 2 = (k : ℝ))
    (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hmove : F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) u ≠ u)
    (htop : 0 < F16.CoxeterMatrix.geometricForm M u (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) u)) :
    ∃ n : B, χ.colour n = b ∧ 4 * (F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot n)) ^ 2 = 1 ∧
      ∀ m : B, χ.colour m = b → m ≠ n → F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot m) = 0 := by
  exact F70.Top.top_pivot_single_node cs χ b hcrys u hu hmove htop

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the products of the
simple reflections of the nodes of `supp(u)` of colour `b`, `!b`. -/
theorem cap_conj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hcap : F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) =
      F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j)) :
    ∃ h : W, F16.CoxeterSystem.geometricRepresentation cs h
        ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) =
        (Finset.univ.filter fun j => χ.colour j = !b).sum (fun j => u j • F16.simpleRoot j) ∧
      F16.rootRefl cs u *
          (Finset.univ.filter fun j => χ.colour j = b ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)) *
          F16.rootRefl cs u =
        h * (Finset.univ.filter fun j => χ.colour j = !b ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)) * h⁻¹ := by
  exact F70.Conj.cap_conj cs χ b u hu hcap

/-- a root `u` of a finite Coxeter system with a bicolouring `χ` whose black part and white part have the same
pairing with `u` (the cap condition) has as many black as white nodes in its support. -/
theorem cap_pivot_balanced [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hcap : F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = true).sum fun j => u j • F16.simpleRoot j) =
      F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = false).sum fun j => u j • F16.simpleRoot j)) :
    (Finset.univ.filter fun j => χ.colour j = true ∧ u j ≠ 0).card =
      (Finset.univ.filter fun j => χ.colour j = false ∧ u j ≠ 0).card := by
  exact F70.Conj.cap_pivot_balanced cs χ u hu hcap

theorem crys_root_pairing [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hcr : F14.IsCrystallographic M) :
    ∀ x ∈ F16.roots cs, ∀ y ∈ F16.roots cs,
      ∃ k : ℤ, 4 * (F16.CoxeterMatrix.geometricForm M x y) ^ 2 = (k : ℝ) := by
  exact F70.Cryst.crys_root_pairing cs hcr

/-- = `top_pivot_single_node`
with `hcrys` supplied by `crys_root_pairing`. -/
theorem top_pivot_single_node_crys [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (hcr : F14.IsCrystallographic M) (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hmove : F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) u ≠ u)
    (htop : 0 < F16.CoxeterMatrix.geometricForm M u (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) u)) :
    ∃ n : B, χ.colour n = b ∧ 4 * (F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot n)) ^ 2 = 1 ∧
      ∀ m : B, χ.colour m = b → m ≠ n → F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot m) = 0 := by
  exact top_pivot_single_node cs χ b (crys_root_pairing cs hcr) u hu hmove htop

end CORE2

end F70
