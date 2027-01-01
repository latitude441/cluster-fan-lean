/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Printbr
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2INTC

/-- Bessis, The dual braid monoid, Lemma 1.4.3 with Definitions 1.3.2 and 1.4.1, for
finite W, every simple system being W-conjugate to the standard one): every element below the Coxeter element is a
parabolic Coxeter element, `v = g (s_(i_1) ... s_(i_j)) g⁻¹` with `i_1, ..., i_j` pairwise distinct. -/
def HBESSIS {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) : Prop :=
  ∀ v ∈ PRINTBR.NC cs χ, ∃ (g : W) (l : List B), l.Nodup ∧ v = g * cs.wordProd l * g⁻¹

end P2INTC

namespace P2BJV

/-- `Π(P) = Π ∩ P` (source 2.2.2): the positive roots of `W` whose reflection lies in `P`. -/
def posRootsIn {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (P : Set W) :
    Set (B →₀ ℝ) :=
  {β | β ∈ F16.positiveRoots cs ∧ ∃ t ∈ P, F16.IsRootReflection cs β t}

/-- `D = Δ(P)` (source 2.2.2): `D` is the simple system of `Π(P)`: `D ⊆ Π(P)`, `D` is linearly independent, and every
root of `Π(P)` is a nonnegative combination of `D`. -/
def IsSimpleSysOf {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (P : Set W)
    (D : Finset (B →₀ ℝ)) : Prop :=
  (↑D ⊆ posRootsIn cs P) ∧ LinearIndependent ℝ (fun d : D => (d : B →₀ ℝ)) ∧
    ∀ β ∈ posRootsIn cs P, ∃ c : (B →₀ ℝ) → ℝ, (∀ d ∈ D, 0 ≤ c d) ∧ β = ∑ d ∈ D, c d • d

/-- Biane and Josuat-Vergès, arXiv 1801.06078, Proposition 3.1 = journal Proposition 3.3,
printed statement: for `w ∈ NC(W, c)` there is an indexing `s_1, ..., s_k` of the simple generators `S(Γ(w))` of
`Γ(w) = {v : Fix(w) ⊆ Fix(v)}` with `w = s_1 ⋯ s_k`; the simple generators are the reflections of the simple roots `Δ(Γ(w))`
of `Π(Γ(w))`, enumerated without repetition by the list `l`. -/
def HBJV {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) : Prop :=
  ∀ w ∈ PRINTBR.NC cs χ, ∃ (D : Finset (B →₀ ℝ)) (l : List (B →₀ ℝ)) (ts : List W),
    IsSimpleSysOf cs (PRINTBR.ncPar cs w) D ∧ l.Nodup ∧ l.toFinset = D ∧
      List.Forall₂ (fun β t => F16.IsRootReflection cs β t) l ts ∧ w = ts.prod

/-- the source's 2.2.1 with Steinberg 1964): `Γ(w)` is a parabolic subgroup, a conjugate
`g W_J g⁻¹` of a standard parabolic subgroup. -/
def HPARAB {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Prop :=
  ∀ w : W, ∃ (g : W) (J : Set B), ∀ u : W, u ∈ PRINTBR.ncPar cs w ↔ g⁻¹ * u * g ∈ F16.parabolic cs J

/-- Humphreys, Reflection Groups and Coxeter Groups 1.8: a finite reflection group acts
simply transitively on the simple systems of its root system, for the parabolic subgroup `P = g W_J g⁻¹`, whose root
system has the simple system `g(Δ_J)`: the simple system `D` of `Π(P)` is `p(g(Δ_J))` for some `p ∈ P`. -/
def HSIMPTR {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Prop :=
  ∀ (g : W) (J : Set B) (P : Set W), (∀ u : W, u ∈ P ↔ g⁻¹ * u * g ∈ F16.parabolic cs J) →
    ∀ D : Finset (B →₀ ℝ), IsSimpleSysOf cs P D →
      ∃ p ∈ P, ∀ β : B →₀ ℝ,
        β ∈ D ↔ ∃ j ∈ J, F16.CoxeterSystem.geometricRepresentation cs (p * g) (F16.simpleRoot j) = β

def UNIT_P2BJV : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs), HBJV cs χ → HPARAB cs → HSIMPTR cs → P2INTC.HBESSIS cs χ

end P2BJV

namespace P2BJVAux

open P2BJV

/-- A list of root reflections whose roots are `x`-images of simple roots: the list of indices, and the product is the
`x`-conjugate of the word product of the indices. -/
theorem conj_list {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x : W) :
    ∀ (l : List (B →₀ ℝ)) (ts : List W), List.Forall₂ (fun β t => F16.IsRootReflection cs β t) l ts →
      (∀ β ∈ l, ∃ j : B, F16.CoxeterSystem.geometricRepresentation cs x (F16.simpleRoot j) = β) →
      ∃ js : List B, l = js.map (fun j => F16.CoxeterSystem.geometricRepresentation cs x (F16.simpleRoot j)) ∧
        ts.prod = x * cs.wordProd js * x⁻¹ := by
  intro l ts h
  induction h with
  | nil => intro _; exact ⟨[], rfl, by simp [CoxeterSystem.wordProd_nil]⟩
  | @cons β t l ts hβt _ ih =>
    intro hl
    obtain ⟨js, hjs, hprod⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    obtain ⟨j, hj⟩ := hl β (by simp)
    obtain ⟨w, i, hwi, rfl⟩ := hβt
    have hc := F16.Glue.conj_eq_of_root_eq cs (hwi.trans hj.symm)
    refine ⟨j :: js, by simp [hjs, hj], ?_⟩
    rw [List.prod_cons, hprod, hc, cs.wordProd_cons]
    group

end P2BJVAux

open P2BJV in
theorem P2BJV.unitProof_P2BJV : P2BJV.UNIT_P2BJV := by
  intro B W _ _ _ _ M cs χ hB hP hS v hv
  obtain ⟨g, J, hgJ⟩ := hP v
  obtain ⟨D, l, ts, hD, hnd, hlD, hF, hvt⟩ := hB v hv
  obtain ⟨p, -, hp⟩ := hS g J _ hgJ D hD
  have hl : ∀ β ∈ l, ∃ j : B,
      F16.CoxeterSystem.geometricRepresentation cs (p * g) (F16.simpleRoot j) = β := by
    intro β hβ
    have hβD : β ∈ D := by subst hlD; convert List.mem_toFinset.mpr hβ
    obtain ⟨j, -, hj⟩ := (hp β).1 hβD
    exact ⟨j, hj⟩
  obtain ⟨js, hjs, hprod⟩ := P2BJVAux.conj_list cs (p * g) l ts hF hl
  refine ⟨p * g, js, ?_, ?_⟩
  · rw [hjs] at hnd; exact List.Nodup.of_map _ hnd
  · rw [hvt, hprod]
