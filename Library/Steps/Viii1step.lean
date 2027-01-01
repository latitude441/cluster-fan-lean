/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanbru
public import Library.Steps.Fanrest
public import Library.Steps.Fanrs
public import Library.Steps.Ftcox
public import Library.Steps.Rotcm
public import Library.Steps.Fanperm
public import Library.Steps.Brg
public import Library.Steps.Ftdih
public import Library.Steps.Fancount
public import Library.Steps.Clmono

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open F16 F1 F74 TensorProduct

set_option linter.all false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

namespace VIII1STEP

section SPlaces

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The place `x = (t, i)` is a lift of the label `b`: for some `m`, `x` has the time of the lift number `m` of `b` and `c_0 d_x = (-c_1 c_0)^m b`. -/
def IsLift (χ : Bicolouring cs) (b : B →₀ ℝ) (x : ℤ × B) : Prop :=
  FANPLACE.Pl χ x ∧ ∃ m : ℤ, x.1 = FANCHAR.time χ b m ∧
    FANPLACE.dd χ x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (FANCHAR.lft χ m b)

/-- `y^s_C(b)` for the expansion `d_b = ∑_{a ∈ Z} G_a d_a`: the sum of `G_a l_a` over `t_a ≥ s` and of `G_a γ l_a` over `t_a < s`. -/
noncomputable def yS (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (Z : Finset (ℤ × B)) (G : ℤ × B → ℝ) : B →₀ ℝ :=
  (∑ a ∈ Z.filter (fun a => s ≤ a.1), G a • FANPLACE.ll χ ω a) +
    ∑ a ∈ Z.filter (fun a => a.1 < s), G a • F16.CoxeterSystem.geometricRepresentation cs (FANPLACE.gam χ) (FANPLACE.ll χ ω a)

/-- The expansion of `d_b` in the lifts of the cluster `C` (listed by `a`) in `[t_b - h, t_b + 1]`. -/
def IsExp (χ : Bicolouring cs) (a : B → B →₀ ℝ) (b : ℤ × B) (Z : Finset (ℤ × B)) (G : ℤ × B → ℝ) : Prop :=
  (∀ x ∈ Z, FANCONE.Lif χ a x ∧ b.1 - χ.order ≤ x.1 ∧ x.1 ≤ b.1 + 1) ∧ FANPLACE.dd χ b = ∑ x ∈ Z, G x • FANPLACE.dd χ x

/-- The shift `sh (t, i) = (t + h + 2, i*)`. -/
noncomputable def shP (χ : Bicolouring cs) (x : ℤ × B) : ℤ × B := (x.1 + (χ.order + 2), F16.opp cs Set.univ x.2)

/-- `v` is the element `~b` of the free vector space on the lifts of the cluster `C` (listed by `a`):
`v = ∑ G_a ~a`, where `d_b = ∑ G_a d_a` over the lifts `a` of `C` in `[t_b - h, t_b + 1]`. -/
def IsTl (χ : Bicolouring cs) (a : B → B →₀ ℝ) (b : ℤ × B) (v : (ℤ × B) →₀ ℝ) : Prop :=
  (∀ x ∈ v.support, FANCONE.Lif χ a x ∧ b.1 - χ.order ≤ x.1 ∧ x.1 ≤ b.1 + 1) ∧ FANPLACE.dd χ b = v.sum fun x r => r • FANPLACE.dd χ x

/-- `d_y = ∑ v_z d_z` over `z = x` and over the lifts `z` of the labels `b e`, `e ≠ i`, with `t_x ≤ t_z ≤ t_y`. -/
def IsFlipExp (χ : Bicolouring cs) (b : B → B →₀ ℝ) (i : B) (x y : ℤ × B) (v : (ℤ × B) →₀ ℝ) : Prop :=
  (∀ z ∈ v.support, z = x ∨ (∃ e, e ≠ i ∧ IsLift χ (b e) z) ∧ x.1 ≤ z.1 ∧ z.1 ≤ y.1) ∧ FANPLACE.dd χ y = v.sum fun z r => r • FANPLACE.dd χ z

/-- The class `[x; y]` as a vertex of the library: with `t_x = t_0 + m (h + 2)`, `0 ≤ t_0 ≤ h + 1`, it is the root of the place `sh^{-m} x`
(in the frame `c_0`) and the point `(-1)^m y`. -/
noncomputable def clP (χ : Bicolouring cs) (x : ℤ × B) (y : B →₀ ℝ) : CPFVtx B :=
  ⟨FANCHAR.lft χ (-(x.1 / (χ.order + 2))) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (FANPLACE.dd χ x)), (-1 : ℝ) ^ (x.1 / ((χ.order : ℤ) + 2)) • y⟩

/-- `y` is in the orbit `W l_x`. -/
def InOrb (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (x : ℤ × B) (y : B →₀ ℝ) : Prop := ∃ g : W, y = F16.CoxeterSystem.geometricRepresentation cs g (FANPLACE.ll χ ω x)

/-- Lemma 5.8. The pairs `(x; y)`, `x` a place and `y ∈ W l_x`, have the classes `[x; y]`; they are the vertices of `CPF(W)`, and two pairs have the same class exactly
if they differ by a power of the shift. The three maps are given by the printed formulas, with the same node; they are automorphisms of the complex, commute with `W`, and satisfy the relations. -/
def L58 (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  (∀ v, v ∈ verts (cpf cs χ) ↔ ∃ x y, FANPLACE.Pl χ x ∧ InOrb χ ω x y ∧ v = clP χ x y) ∧
  (∀ x x' y y', FANPLACE.Pl χ x → FANPLACE.Pl χ x' → InOrb χ ω x y → InOrb χ ω x' y' →
    (clP χ x y = clP χ x' y' ↔ ∃ k : ℤ, x' = FTCOX.sg cs χ.order k x ∧ y' = (-1 : ℝ) ^ k • y)) ∧
  (∀ (t : ℤ) (i : B) (y : B →₀ ℝ), FANPLACE.Pl χ (t, i) → InOrb χ ω (t, i) y →
    (FANPLACE.Pl χ (t + 2, i) ∧ InOrb χ ω (t + 2, i) y ∧ Rx χ (clP χ (t, i) y) = clP χ (t + 2, i) y) ∧
    (FANPLACE.Pl χ (-t, i) ∧ InOrb χ ω (-t, i) y ∧ Sx χ (clP χ (t, i) y) = clP χ (-t, i) y) ∧
    (FANPLACE.Pl χ (-t - 2, i) ∧ InOrb χ ω (-t - 2, i) y ∧ SRx χ (clP χ (t, i) y) = clP χ (-t - 2, i) y)) ∧
  (FANRS.IsAut (cpf cs χ) (Rx χ) ∧ FANRS.IsAut (cpf cs χ) (Sx χ) ∧ FANRS.IsAut (cpf cs χ) (SRx χ)) ∧
  (∀ (w : W), ∀ v ∈ verts (cpf cs χ), Rx χ (act cs w v) = act cs w (Rx χ v) ∧ Sx χ (act cs w v) = act cs w (Sx χ v) ∧ SRx χ (act cs w v) = act cs w (SRx χ v)) ∧
  ∀ v ∈ verts (cpf cs χ), Sx χ (Sx χ v) = v ∧ SRx χ (SRx χ v) = v ∧ Rx χ (SRx χ v) = Sx χ v ∧ Rx χ (Sx χ (Rx χ (Sx χ v))) = v ∧ (Rx χ)^[χ.order + 2] v = v

end SPlaces

section SPlacesE

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- `C (s + n - 1) ... C (s + 1) C s`. -/
def walkW (C : ℤ → W) (s : ℤ) : ℕ → W
  | 0 => 1
  | n + 1 => C (s + n) * walkW C s n

/-- `C` is the family of the products `C_s` of the reflections in the roots `d_a`, for the lifts `a ∈ C` with `t_a = s`, in any order. -/
def IsCs (χ : Bicolouring cs) (a : B → B →₀ ℝ) (C : ℤ → W) : Prop :=
  ∀ (s : ℤ) (L : List (ℤ × B)), L.Nodup → (∀ x, x ∈ L ↔ FANCONE.Lif χ a x ∧ x.1 = s) → C s = (L.map fun x => rootRefl cs (FANPLACE.dd χ x)).prod

/-- Lemma 3.1 with `C_s` as the product of the reflections in the roots `d_a`, `a ∈ C`, `t_a = s`. -/
def L31 (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  ∀ a : B → B →₀ ℝ, FANCHAR.Lists χ a →
    (∀ x y, FANCONE.Lif χ a x → FANCONE.Lif χ a y → x.1 = y.1 → x ≠ y → FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.dd χ y) = 0) ∧
    (∀ s : ℤ, {x | FANCONE.Lif χ a x ∧ x.1 = s}.Finite) ∧
    (∃! C : ℤ → W, IsCs cs χ a C) ∧
    ∀ C : ℤ → W, IsCs cs χ a C → (∀ s, C s * C s = 1) ∧
      (∀ (s : ℤ) (n : ℕ) (x : ℤ × B), (n : ℤ) ≤ χ.order + 2 → FANCONE.Lif χ a x → s ≤ x.1 → x.1 ≤ s + χ.order + 1 →
        F16.CoxeterSystem.geometricRepresentation cs (walkW C s n) (FANPLACE.ll χ ω x) =
          if s + n ≤ x.1 then FANPLACE.ll χ ω x else F16.CoxeterSystem.geometricRepresentation cs (FANPLACE.gam χ) (FANPLACE.ll χ ω x)) ∧
      ∀ s : ℤ, walkW C s (χ.order + 2) = FANPLACE.gam χ

/-- Lemma 3.5 for two compatible labels or one label: `C` is any cluster (listed by `a`), `b` and `b'` are places in `[s, s + h + 1]`, lifts of the labels `β` and `β'`. -/
def L35 (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  ∀ a : B → B →₀ ℝ, FANCHAR.Lists χ a →
    (∀ b, FANPLACE.Pl χ b → ∃ (Z : Finset (ℤ × B)) (G : ℤ × B → ℝ), IsExp χ a b Z G) ∧
    ∀ β ∈ aPos cs, ∀ β' ∈ aPos cs, (β = β' ∨ Compat χ β β') → ∀ (s : ℤ) (b b' : ℤ × B), IsLift χ β b → IsLift χ β' b' →
      s ≤ b.1 → b.1 ≤ s + χ.order + 1 → s ≤ b'.1 → b'.1 ≤ s + χ.order + 1 →
      ∀ (Z Z' : Finset (ℤ × B)) (G G' : ℤ × B → ℝ), IsExp χ a b Z G → IsExp χ a b' Z' G' →
        FANPLACE.ip M (yS χ ω s Z G) (yS χ ω s Z' G') = FANPLACE.ip M (FANPLACE.ll χ ω b) (FANPLACE.ll χ ω b')

/-- Proposition 3.13 with Lemma 3.12: the expansions are unique, their first coefficients are negative, and one of the two equations holds in the free vector space on the lifts of `C`. -/
def L313 (χ : Bicolouring cs) : Prop :=
  (∀ a : B → B →₀ ℝ, FANCHAR.Lists χ a → ∀ b, FANPLACE.Pl χ b → ∃! v, IsTl χ a b v) ∧
  ∀ (b b' : B → B →₀ ℝ) (i : B), FANCHAR.Lists χ b → FANCHAR.Lists χ b' → (∀ e, e ≠ i → b e = b' e) → b i ≠ b' i →
    ∀ x x' : ℤ × B, IsLift χ (b i) x → IsLift χ (b' i) x' → x.1 ≤ x'.1 → x'.1 < x.1 + (χ.order + 2) →
      (2 ≤ x'.1 - x.1 ∧ x'.1 - x.1 ≤ χ.order) ∧ IsLift χ (b i) (shP χ x) ∧
      (∃! m, IsFlipExp χ b i x x' m) ∧ (∃! m', IsFlipExp χ b' i x' (shP χ x) m') ∧
      ∀ m m' : (ℤ × B) →₀ ℝ, IsFlipExp χ b i x x' m → IsFlipExp χ b' i x' (shP χ x) m' → m x < 0 ∧ m' x' < 0 ∧
        ∀ a : B → B →₀ ℝ, FANCHAR.Lists χ a → ∀ T : ℤ × B → ((ℤ × B) →₀ ℝ), (∀ y, FANCONE.Lif χ b y ∨ FANCONE.Lif χ b' y → IsTl χ a y (T y)) →
          (T x' = m.sum fun y r => r • T y) ∨ T (shP χ x) = m'.sum fun y r => r • T y

end SPlacesE

section SOrbits

variable {V : Type} [LinearOrder V]

/-- The vertices of a complex, as a type. -/
abbrev VS (Δ : Finset (Finset V)) : Type := {v : V // v ∈ verts Δ}

/-- `θ` is an automorphism of the complex `Δ`: a set of vertices is a face if and only if its image is a face. -/
def IsAutP (Δ : Finset (Finset V)) (θ : Equiv.Perm (VS Δ)) : Prop :=
  ∀ s : Finset (VS Δ), s.image Subtype.val ∈ Δ ↔ s.image (fun v => (θ v).1) ∈ Δ

open Classical in
/-- The orbit complex of a group `Θ` of permutations of the vertices of `Δ`: its vertices are the orbits of `Θ` on the vertices of `Δ` that are faces of `Δ`,
and a set of such orbits is a face if and only if its union is a face of `Δ`. -/
noncomputable def OrbG (Δ : Finset (Finset V)) (Θ : Subgroup (Equiv.Perm (VS Δ))) : Finset (Finset (AtomOf V)) :=
  ((Δ.filter fun O => ∃ v : VS Δ, ∀ u, u ∈ O ↔ ∃ θ ∈ Θ, ((θ v : VS Δ) : V) = u).map (AtomOf.emb V)).powerset.filter fun A => A.biUnion AtomOf.val ∈ Δ

open Classical in
/-- The permutation of the vertices of `Δ` that a vertex map `f` induces (the identity if `f` is not a bijection of the vertex set). -/
noncomputable def permOf (Δ : Finset (Finset V)) (f : V → V) : Equiv.Perm (VS Δ) :=
  if h : Set.BijOn f (verts Δ : Set V) (verts Δ : Set V) then h.equiv f else 1

end SOrbits

section SRot

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `R^j ∘ w` on the vertices of `CPF(W)`, for an integer `j` -/
noncomputable def rwP (χ : Bicolouring cs) (p : ℤ × W) : Equiv.Perm (VS (cpf cs χ)) :=
  permOf (cpf cs χ) (Rx χ) ^ p.1 * permOf (cpf cs χ) (act cs p.2)

/-- `θ` is the restriction of `R^j ∘ w` to `CPF(W)_Y` -/
def IsRes (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (p : ℤ × W) (θ : Equiv.Perm (VS (ROTCM.cpfOn cs χ Y))) : Prop :=
  ∀ (v : VS (ROTCM.cpfOn cs χ Y)) (u : VS (cpf cs χ)), u.1 = v.1 → (θ v).1 = (rwP χ p u).1

/-- `Θ_H`: the group generated by the restrictions of the `R^j ∘ w`, `(j, w) ∈ H` -/
def ThetaH (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) : Subgroup (Equiv.Perm (VS (ROTCM.cpfOn cs χ Y))) :=
  Subgroup.closure {θ | ∃ p ∈ H, IsRes χ Y p θ}

/-- `{z ∈ Y ⊗ ℂ : w z = exp(-2πij/(h+2)) z for all (j, w) ∈ H}` -/
noncomputable def eigE (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) : Submodule ℂ (ℂ ⊗[ℝ] (B →₀ ℝ)) :=
  Y.baseChange ℂ ⊓ ⨅ p ∈ H, Module.End.eigenspace ((F16.CoxeterSystem.geometricRepresentation cs p.2).baseChange ℂ) (Complex.exp (-(2 * Real.pi * Complex.I * (p.1 : ℂ)) / ((χ.order : ℂ) + 2)))

/-- Theorem 7.1 -/
def L71 (χ : Bicolouring cs) : Prop :=
  ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)), (∀ t ∈ D, cs.IsReflection t) → Y = ROTCM.fixSet cs D →
    ∀ H : Set (ℤ × W), (∀ p ∈ H, Y.map (F16.CoxeterSystem.geometricRepresentation cs p.2) = Y) →
      (∀ p ∈ H, ∃! θ, IsRes χ Y p θ) ∧ (∀ θ ∈ ThetaH χ Y H, IsAutP (ROTCM.cpfOn cs χ Y) θ) ∧
      IsPure (OrbG (ROTCM.cpfOn cs χ Y) (ThetaH χ Y H)) ∧
      dim (OrbG (ROTCM.cpfOn cs χ Y) (ThetaH χ Y H)) = (Module.finrank ℂ (eigE χ Y H) : ℤ) - 1 ∧
      IsCM (OrbG (ROTCM.cpfOn cs χ Y) (ThetaH χ Y H))

/-- Theorem D: the multiplicity is the multiplicity as a root of the characteristic polynomial, and it is also the dimension of the eigenspace -/
def LD (χ : Bicolouring cs) : Prop :=
  ∀ (w : W) (j : ℤ), IsAutP (cpf cs χ) (rwP χ (j, w)) ∧
    ∀ s : ℕ, s = (LinearMap.charpoly ((F16.CoxeterSystem.geometricRepresentation cs w).baseChange ℂ)).rootMultiplicity (Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ)) / ((χ.order : ℂ) + 2))) →
      s = Module.finrank ℂ (Module.End.eigenspace ((F16.CoxeterSystem.geometricRepresentation cs w).baseChange ℂ) (Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ)) / ((χ.order : ℂ) + 2)))) ∧
      IsPure (OrbG (cpf cs χ) (Subgroup.zpowers (rwP χ (j, w)))) ∧ dim (OrbG (cpf cs χ) (Subgroup.zpowers (rwP χ (j, w)))) = (s : ℤ) - 1 ∧
      IsCM (OrbG (cpf cs χ) (Subgroup.zpowers (rwP χ (j, w))))

end SRot

section SComps

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The irreducible components: the connected components of the Coxeter graph. -/
abbrev Comp (M : CoxeterMatrix B) : Type := (coxeterGraph M).ConnectedComponent

/-- the node `b` belongs to the component `k` -/
def InC (M : CoxeterMatrix B) (k : Comp M) (b : B) : Prop := (coxeterGraph M).connectedComponentMk b = k

noncomputable instance decC (M : CoxeterMatrix B) (k : Comp M) : DecidablePred (InC M k) := Classical.decPred _

noncomputable instance finComp (M : CoxeterMatrix B) : Fintype (Comp M) := Fintype.ofFinite _

noncomputable instance decComp (M : CoxeterMatrix B) : DecidableEq (Comp M) := Classical.decEq _

theorem splitC (k : Comp M) : HXBRGAux.Split (M := M) (p := InC M k) := by
  intro b b' hb hb'
  by_contra h
  have hne : b ≠ b' := fun e => hb' (e ▸ hb)
  have : (coxeterGraph M).Adj b b' := (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl h⟩
  exact hb' ((SimpleGraph.ConnectedComponent.sound this.reachable.symm).trans hb)

theorem irrC (k : Comp M) : F16.IsIrreducible (HXBRGAux.restr M (InC M k)) := by
  have h := k.connected_toSimpleGraph
  have e : coxeterGraph (HXBRGAux.restr M (InC M k)) = k.toSimpleGraph := by
    ext x y
    have a1 : (coxeterGraph M).Adj x.1 y.1 ↔ x.1 ≠ y.1 ∧ (M x.1 y.1 ≠ 2 ∨ M y.1 x.1 ≠ 2) := SimpleGraph.fromRel_adj _ _ _
    have a2 : (coxeterGraph (HXBRGAux.restr M (InC M k))).Adj x y ↔ x ≠ y ∧ (M x.1 y.1 ≠ 2 ∨ M y.1 x.1 ≠ 2) := SimpleGraph.fromRel_adj _ _ _
    have a3 : k.toSimpleGraph.Adj x y ↔ (coxeterGraph M).Adj x.1 y.1 := Iff.rfl
    rw [a3, a1, a2]
    exact and_congr_left fun _ => not_congr Subtype.ext_iff
  refine ⟨h.nonempty, ?_⟩
  rw [e]; exact h

/-- The irreducible factor `W_k` with its colouring: the Coxeter system on the nodes of the component `k`, with the restricted matrix and the restricted colouring. -/
noncomputable def facC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : Comp M) : F18.CoxFactor :=
  @F18.CoxFactor.mk {b // InC M k b} inferInstance inferInstance (HXBRGAux.restr M (InC M k)) (HXBRGAux.restr M (InC M k)).Group inferInstance
    (HXBRGAux.finite_restr cs (splitC k)) (HXBRGAux.restr M (InC M k)).toCoxeterSystem (HXBRGAux.chiR cs (splitC k) χ) (irrC k)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The inclusion of the vertices of `CPF(W_k)` in the vertices of `CPF(W)`: the coordinates at the nodes of the other components are zero. -/
noncomputable def embC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : Comp M) (v : CPFVtx (facC cs χ k).B) : CPFVtx B :=
  ⟨Finsupp.mapDomain (Subtype.val : {b // InC M k b} → B) v.root, Finsupp.mapDomain (Subtype.val : {b // InC M k b} → B) v.pt⟩

/-- the group `⟨R, S_1⟩` of automorphisms of `CPF(Q)` -/
noncomputable def dihG (Q : F18.CoxFactor) : Subgroup (Equiv.Perm (VS (cpf Q.cs Q.chi))) :=
  Subgroup.closure {permOf (cpf Q.cs Q.chi) (Rx Q.chi), permOf (cpf Q.cs Q.chi) (Sx Q.chi)}

/-- Theorem 7.3, with the components from the group. (1) `W` is the product of the groups `W_k` over the connected components `k` of the Coxeter graph. (2) `CPF(W)` is the join of the
complexes `CPF(W_k)`: its vertices are the vertices of the `CPF(W_k)`, each once, and a set of vertices is a face if and only if its part in each `CPF(W_k)` is a face. (3) The theorem. -/
def L73 (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∃ e : W ≃* (∀ k : Comp M, (facC cs χ k).G), ∀ (k : Comp M) (b : {b // InC M k b}), e (cs.simple b.1) = Pi.mulSingle k ((facC cs χ k).cs.simple b)) ∧
  ((∀ v, v ∈ verts (cpf cs χ) ↔ ∃ k, ∃ x ∈ verts (cpf (facC cs χ k).cs (facC cs χ k).chi), embC cs χ k x = v) ∧
    (∀ k, ∀ x ∈ verts (cpf (facC cs χ k).cs (facC cs χ k).chi), ∀ k', ∀ x' ∈ verts (cpf (facC cs χ k').cs (facC cs χ k').chi), embC cs χ k x = embC cs χ k' x' →
      (⟨k, x⟩ : Σ k, CPFVtx (facC cs χ k).B) = ⟨k', x'⟩) ∧
    ∀ (s : Finset (CPFVtx B)) (t : ∀ k, Finset (CPFVtx (facC cs χ k).B)), (∀ k, t k ⊆ verts (cpf (facC cs χ k).cs (facC cs χ k).chi)) →
      (∀ v, v ∈ s ↔ ∃ k, ∃ x ∈ t k, embC cs χ k x = v) → (s ∈ cpf cs χ ↔ ∀ k, t k ∈ cpf (facC cs χ k).cs (facC cs χ k).chi)) ∧
  ∀ (T : Equiv.Perm (VS (cpf cs χ))) (π : Equiv.Perm (Comp M)), IsAutP (cpf cs χ) T →
    (∀ k, {v | ∃ u : VS (cpf cs χ), (∃ x ∈ verts (cpf (facC cs χ k).cs (facC cs χ k).chi), u.1 = embC cs χ k x) ∧ (T u).1 = v} =
      {v | ∃ x ∈ verts (cpf (facC cs χ (π k)).cs (facC cs χ (π k)).chi), v = embC cs χ (π k) x}) →
    (∀ k₀, ∃ k, π.SameCycle k₀ k ∧ ∃ F ∈ dihG (facC cs χ k), ∃ g : (facC cs χ k).G,
      ∀ (x : VS (cpf (facC cs χ k).cs (facC cs χ k).chi)) (u : VS (cpf cs χ)), u.1 = embC cs χ k x.1 →
        ((T ^ Function.minimalPeriod π k) u).1 = embC cs χ k (F (permOf (cpf (facC cs χ k).cs (facC cs χ k).chi) (act (facC cs χ k).cs g) x)).1) →
    IsPure (OrbG (cpf cs χ) (Subgroup.zpowers T)) ∧ IsCM (OrbG (cpf cs χ) (Subgroup.zpowers T))

end SComps

section SFaces

variable {U : Type} [AddCommGroup U] [Module ℝ U]

/-- A face of the convex set `P`: the set of the points of `P` where a linear form takes a value that is its maximum on `P`; the empty set is allowed. -/
def IsFaceP (P F : Set U) : Prop := ∃ (L : U →ₗ[ℝ] ℝ) (c : ℝ), (∀ p ∈ P, L p ≤ c) ∧ F = {p | p ∈ P ∧ L p = c}

/-- The cone over a set `F`: `0` and all `t p`, `t ≥ 0`, `p ∈ F`. -/
def coneOver (F : Set U) : Set U := {z | z = 0 ∨ ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ F, z = t • p}

/-- A face of the cone `K`: the zero set in `K` of a linear form that is not negative on `K`. -/
def IsFaceC (K F : Set U) : Prop := ∃ L : U →ₗ[ℝ] ℝ, (∀ z ∈ K, 0 ≤ L z) ∧ F = {z | z ∈ K ∧ L z = 0}

end SFaces

section SFans

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The vectors `ρ_1(v)`, `ρ_2(v)` of all vertices `v` of `CPF(W)`; the first Boolean gives the copy. -/
def raysP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ (b : Bool) (v : CPFVtx B), v ∈ verts (cpf cs χ) ∧ z = xiRay χ k ⟨b, v⟩}

/-- Proposition 9.2 for a colouring, the weights and a decoration (the times modulo `2(h+2)`). -/
def L92 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (∃ f, FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f ∧ (∀ z ∈ raysP cs χ k, f z = 1) ∧ convexHull ℝ (raysP cs χ k) = {z | f z ≤ 1}) ∧
  FANZETA.cones cs χ ω k = {K | ∃ F, IsFaceP (convexHull ℝ (raysP cs χ k)) F ∧ F ≠ convexHull ℝ (raysP cs χ k) ∧ K = coneOver F} ∧
  (convexHull ℝ (raysP cs χ k)).extremePoints ℝ = raysP cs χ k ∧
  ∃ r : ℝ, 0 < r ∧ ∀ z ∈ raysP cs χ k, F16.CoxeterMatrix.geometricForm M z.1 z.1 + F16.CoxeterMatrix.geometricForm M z.2 z.2 = r

/-- The doubled fan of a system of places (`c`, `w`, `P`): the maximal cones and all their faces. -/
def FanAll (cs : CoxeterSystem M W) (c : W) (w : ℤ × B → B →₀ ℝ) (P : ℤ × B → Prop) (n : ℕ) (s : ℤ) : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
  {F | ∃ K ∈ FTACY.FanW cs c w P n s, IsFaceC K F}

/-- The map `(t, i) ↦ (t + δ, i)`. -/
def mv (δ : ℤ) (x : ℤ × B) : ℤ × B := (x.1 + δ, x.2)

/-- Theorem 9.6. -/
def L96 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ l : List B, (∀ i, i ∈ l) → l.Nodup → (∃ ξ, FTACY.HeightOf M l ξ) ∧ ∀ ξ : B → ℤ, FTACY.HeightOf M l ξ →
    ∀ (c : W) (w : ℤ × B → B →₀ ℝ), c = (l.map cs.simple).prod → w = FTACY.wO cs c ξ ω →
    ∃ (g : W) (δ : ℤ), (δ = 0 ∨ δ = 1) ∧ c = g * FANPLACE.gam χ * g⁻¹ ∧
      Set.BijOn (mv δ) {x | FTACY.PO ξ x} {x | FANPLACE.Pl χ x} ∧
      (∀ x, FTACY.PO ξ x → w x = F16.CoxeterSystem.geometricRepresentation cs g (FANPLACE.ll χ ω (mv δ x)) ∧
        FTACY.rt cs c w x = F16.CoxeterSystem.geometricRepresentation cs g (FANPLACE.dd χ (mv δ x))) ∧
      (∀ x, FTACY.PO ξ x → FTACY.PO ξ (FTCOX.sig cs χ.order x) ∧ mv δ (FTCOX.sig cs χ.order x) = FTCOX.sig cs χ.order (mv δ x)) ∧
      (∀ x y, FTACY.PO ξ x → FTACY.PO ξ y → (FTCOX.Cmp cs c w χ.order x y ↔ FTCOX.Cmp cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) χ.order (mv δ x) (mv δ y))) ∧
      (∀ a : B → ℤ × B, (∀ i, FTACY.PO ξ (a i)) →
        (FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a ↔ FTCOX.IsLst cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) (FANPLACE.Pl χ) χ.order fun i => mv δ (a i)) ∧
        ∀ a' : B → B →₀ ℝ, (∀ i, a' i ∈ aPos cs ∧ IsLift χ (a' i) (mv δ (a i))) → (FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a ↔ FANCHAR.Lists χ a')) ∧
      (∀ a b : B → ℤ × B, FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a → FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order b →
        (∀ i j m, ((b j).1 - χ.order ≤ (FTCOX.sg cs χ.order m (a i)).1 ∧ (FTCOX.sg cs χ.order m (a i)).1 ≤ (b j).1 + 1) ↔ m = FTCOX.kp χ.order a b i j) ∧
        (∀ i j, FTCOX.Ew cs χ.order a b i j = FTCOX.Ew cs χ.order (fun i => mv δ (a i)) (fun j => mv δ (b j)) i j) ∧
        (∃! G : Matrix B B ℝ, FTCOX.IsWin cs c w χ.order a b G) ∧
        ∀ G : Matrix B B ℝ, FTCOX.IsWin cs c w χ.order a b G →
          FTCOX.IsWin cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) χ.order (fun i => mv δ (a i)) (fun j => mv δ (b j)) G ∧
          G.det ≠ 0 ∧ ∀ θ : ℝ, 0 < θ → θ < Real.pi / ((χ.order : ℝ) + 1) →
            (Matrix.of fun i j => Real.sin (θ * (FTCOX.Ew cs χ.order a b i j : ℝ)) * G i j).det ≠ 0 ∧
            SignType.sign (Matrix.of fun i j => Real.sin (θ * (FTCOX.Ew cs χ.order a b i j : ℝ)) * G i j).det = SignType.sign G.det) ∧
      (∃ (a b : B → ℤ × B) (G : Matrix B B ℝ), FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a ∧ FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order b ∧ FTCOX.IsWin cs c w χ.order a b G ∧
        (Matrix.of fun i j => Real.sin (Real.pi / ((χ.order : ℝ) + 1) * (FTCOX.Ew cs χ.order a b i j : ℝ)) * G i j).det = 0) ∧
      ∀ s : ℤ, FanAll cs c w (FTACY.PO ξ) χ.order s = FANZETA.cones cs χ ω k

end SFans

section SSheets

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `φ ∈ 𝒯`: a function `φ ≥ 0` on the labels whose support consists of pairwise compatible labels. -/
def IsT (χ : Bicolouring cs) (φ : (B →₀ ℝ) →₀ ℝ) : Prop :=
  (∀ b, 0 ≤ φ b) ∧ φ.support ⊆ aPos cs ∧ ∀ b ∈ φ.support, ∀ b' ∈ φ.support, b ≠ b' → Compat χ b b'

/-- `φ ∈ 𝒯_C` for the cluster `C` that `a` lists. -/
def IsTC (χ : Bicolouring cs) (a : B → B →₀ ℝ) (φ : (B →₀ ℝ) →₀ ℝ) : Prop := IsT χ φ ∧ ∀ b ∈ φ.support, ∃ i, a i = b

/-- `x` is the lift of the label `b` with a time in `[0, h+1]`. -/
def Is0 (χ : Bicolouring cs) (b : B →₀ ℝ) (x : ℤ × B) : Prop := IsLift χ b x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1

/-- The numbers `G_ab` of the lift `y` of `b`: `e i` is the lift of the label `a i` in the window `[T - h, T + 1]`, `T` the time of `y`, and `d_y = ∑ g_i d_(e i)`. -/
def IsG (χ : Bicolouring cs) (a : B → B →₀ ℝ) (y : ℤ × B) (e : B → ℤ × B) (g : B → ℝ) : Prop :=
  (∀ i, IsLift χ (a i) (e i) ∧ y.1 - χ.order ≤ (e i).1 ∧ (e i).1 ≤ y.1 + 1) ∧ FANPLACE.dd χ y = ∑ i, g i • FANPLACE.dd χ (e i)

/-- `y^0_C(b)`: the sum of `G_ab l_a` over the lifts with `t_a ≥ 0` and of `G_ab γ l_a` over those with `t_a < 0`. -/
noncomputable def y0 (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (e : B → ℤ × B) (g : B → ℝ) : B →₀ ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => 0 ≤ (e i).1), g i • FANPLACE.ll χ ω (e i)) +
    ∑ i ∈ Finset.univ.filter (fun i => (e i).1 < 0), g i • F16.CoxeterSystem.geometricRepresentation cs (FANPLACE.gam χ) (FANPLACE.ll χ ω (e i))

/-- `ζ^t v` in `V ⊕ iV`, `ζ = exp(iπ/(h+2))`. -/
noncomputable def zt (χ : Bicolouring cs) (t : ℤ) (v : B →₀ ℝ) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (Real.cos (t * (Real.pi / ((χ.order : ℝ) + 2))) • v, Real.sin (t * (Real.pi / ((χ.order : ℝ) + 2))) • v)

/-- `σ_C(φ, ψ) = ∑_a ψ(a) ζ^(t_a) l_a + ∑_b φ(b) ζ^(t_b + 1) y^0_C(b)`, with the lifts `x i` of the labels `a i`, the lifts `y b` of the labels `b`, and the numbers `g b` with their lifts `e b`. -/
noncomputable def sgm (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a : B → B →₀ ℝ) (x : B → ℤ × B) (y : (B →₀ ℝ) → ℤ × B) (e : (B →₀ ℝ) → B → ℤ × B) (g : (B →₀ ℝ) → B → ℝ)
    (φ ψ : (B →₀ ℝ) →₀ ℝ) : (B →₀ ℝ) × (B →₀ ℝ) :=
  ∑ i, ψ (a i) • zt χ (x i).1 (FANPLACE.ll χ ω (x i)) + ∑ b ∈ φ.support, φ b • zt χ ((y b).1 + 1) (y0 χ ω (e b) (g b))

/-- The action of `t` on `V ⊕ iV`. -/
noncomputable def act2 (cs : CoxeterSystem M W) (t : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (F16.CoxeterSystem.geometricRepresentation cs t z.1, F16.CoxeterSystem.geometricRepresentation cs t z.2)

/-- `t` is the orthogonal reflection in the subspace `H`. -/
def IsReflIn (cs : CoxeterSystem M W) (H : Submodule ℝ (B →₀ ℝ)) (t : W) : Prop :=
  (∀ v ∈ H, F16.CoxeterSystem.geometricRepresentation cs t v = v) ∧ ∀ v, (∀ u ∈ H, FANPLACE.ip M u v = 0) → F16.CoxeterSystem.geometricRepresentation cs t v = -v

/-- Proposition 10.7. -/
def L107 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  (∀ b ∈ aPos cs, ∃! x, Is0 χ b x) ∧ (∀ a, FANCHAR.Lists χ a → ∀ b ∈ aPos cs, ∀ y, Is0 χ b y → ∃ e g, IsG χ a y e g) ∧
  ∀ (a a' : B → B →₀ ℝ) (m : B), FANCHAR.Lists χ a → FANCHAR.Lists χ a' → (∀ i, i ≠ m → a' i = a i) → a' m ≠ a m →
    ∀ x x' : B → ℤ × B, (∀ i, Is0 χ (a i) (x i)) → (∀ i, Is0 χ (a' i) (x' i)) →
      (x m).1 ≠ (x' m).1 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : {i // i ≠ m} => FANPLACE.ll χ ω (x i))) + 1 = Fintype.card B ∧
      (∃! t : W, IsReflIn cs (Submodule.span ℝ (Set.range fun i : {i // i ≠ m} => FANPLACE.ll χ ω (x i))) t) ∧
      ∀ t : W, IsReflIn cs (Submodule.span ℝ (Set.range fun i : {i // i ≠ m} => FANPLACE.ll χ ω (x i))) t →
        cs.IsReflection t ∧
        (∀ (φ ψ : (B →₀ ℝ) →₀ ℝ) (y : (B →₀ ℝ) → ℤ × B) (e e' : (B →₀ ℝ) → B → ℤ × B) (g g' : (B →₀ ℝ) → B → ℝ), IsT χ φ → IsTC χ a ψ → IsTC χ a' ψ →
          (∀ b ∈ φ.support, Is0 χ b (y b) ∧ IsG χ a (y b) (e b) (g b) ∧ IsG χ a' (y b) (e' b) (g' b)) →
          ∀ ε : ℝ, ε = (if (x m).1 < (x' m).1 then 1 else -1) →
            (0 < ε * ∑ b ∈ φ.support, g b m * φ b → sgm χ ω a' x' y e' g' φ ψ = act2 cs t (sgm χ ω a x y e g φ ψ)) ∧
            (ε * ∑ b ∈ φ.support, g b m * φ b < 0 → sgm χ ω a' x' y e' g' φ ψ = sgm χ ω a x y e g φ ψ)) ∧
        ((∀ i, a i = -simpleRoot i) → t = cs.simple m)

end SSheets

/-- (I) For every irreducible finite `W`, every colouring and the fundamental weights: Lemma 3.1, Lemma 3.5, Lemma 3.12 with Proposition 3.13, Lemma 5.8, Theorem 7.1,
Theorem D and Proposition 10.7; there is a decoration `k` (the times modulo `2 (h + 2)`), and for each decoration Theorem 9.6 and, in rank two, Proposition 9.2. (II) For every finite `W`: Theorem 7.3. -/
def UNIT_VIII1STEP : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, F74.IsFundamentalWeights M ω →
      L31 cs χ ω ∧ L35 cs χ ω ∧ L313 cs χ ∧ L58 χ ω ∧ L71 χ ∧ LD χ ∧ L107 cs χ ω ∧
      (∃ k, IsDecoration cs χ k) ∧ ∀ k, IsDecoration cs χ k → L96 cs χ ω k ∧ (Fintype.card B = 2 → L92 cs χ ω k)) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs), L73 cs χ

end VIII1STEP

namespace VIII1STEP

/-! Proof part 1 of 9 -/

section Places

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem lif_iff {χ : Bicolouring cs} {a : B → B →₀ ℝ} {x : ℤ × B} : FANCONE.Lif χ a x ↔ ∃ i, IsLift χ (a i) x := by
  unfold FANCONE.Lif IsLift
  constructor
  · rintro ⟨h, i, m, h1, h2⟩; exact ⟨i, h, m, h1, h2⟩
  · rintro ⟨i, h, m, h1, h2⟩; exact ⟨h, i, m, h1, h2⟩

variable (cs) (χ : Bicolouring cs) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F74.IsFundamentalWeights M ω)

include hM in
theorem lift_exists {b : B →₀ ℝ} (hb : b ∈ aPos cs) (m : ℤ) : ∃ x : ℤ × B, FANPLACE.Pl χ x ∧ x.1 = FANCHAR.time χ b m ∧ FANPLACE.dd χ x = ρ (χ.prod false) (FANCHAR.lft χ m b) := by
  have h := FANTRUNC.mem_Fr cs χ hM hb m
  obtain ⟨i, hi, h1⟩ := (SGINST.mem_Frm cs χ).1 h
  refine ⟨(FANCHAR.time χ b m, i), hi, rfl, ?_⟩
  rw [FANPLACE.dd_rt, h1]

include hω in
theorem ll_lift {x : ℤ × B} (hx : FANPLACE.Pl χ x) {b : B →₀ ℝ} {m : ℤ} (h : FANPLACE.dd χ x = ρ (χ.prod false) (FANCHAR.lft χ m b)) :
    FANPLACE.ll χ ω x = ρ (χ.prod false) (FANCHAR.lft χ m (xv χ b)) := by
  rw [FANPLACE.dd_rt] at h
  have h1 : SGINST.rt cs χ x.1 x.2 = FANCHAR.lft χ m b := by
    have := congrArg (ρ (χ.prod false)) h
    rwa [FANPLACE.c0c0, FANPLACE.c0c0] at this
  rw [FANPLACE.ll_xv cs χ hω hx, h1]
  congr 1
  exact FANTRUNC.X_lft cs χ m b

include hM in
theorem place_ext {x y : ℤ × B} (h : x.1 = y.1) (h' : FANPLACE.dd χ x = FANPLACE.dd χ y) : x = y := by
  refine FANPLACE.place_eq cs χ h ?_
  rw [FANPLACE.dd_rt, FANPLACE.dd_rt] at h'
  have := congrArg (ρ (χ.prod false)) h'
  rwa [FANPLACE.c0c0, FANPLACE.c0c0] at this

theorem dd_root (x : ℤ × B) : FANPLACE.dd χ x ∈ roots cs := ⟨FANPLACE.Fs χ x.1, x.2, rfl⟩

theorem refl_ap (x : ℤ × B) (v : B →₀ ℝ) : ρ (rootRefl cs (FANPLACE.dd χ x)) v = v - FANPLACE.ip M (FANPLACE.dd χ x) v • FANPLACE.dd χ x :=
  F73.RootApi.rootRefl_apply cs (dd_root cs χ x) v

include hM hω in
theorem gam_l {x : ℤ × B} (hx : FANPLACE.Pl χ x) : FANPLACE.ll χ ω x - FANPLACE.dd χ x = ρ (FANPLACE.gam χ) (FANPLACE.ll χ ω x) := by
  rw [FANPLACE.n4a cs χ hM hω hx]; abel

/-- the product of the reflections in pairwise orthogonal roots -/
theorem prod_ap : ∀ (L : List (ℤ × B)), L.Pairwise (fun x y => FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.dd χ y) = 0) → ∀ v,
    ρ (L.map fun x => rootRefl cs (FANPLACE.dd χ x)).prod v = v - (L.map fun x => FANPLACE.ip M (FANPLACE.dd χ x) v • FANPLACE.dd χ x).sum := by
  intro L
  induction L with
  | nil => intro _ v; simp
  | cons x L ih =>
    intro h v
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply, ih h.2, refl_ap, List.map_cons, List.sum_cons]
    have h0 : FANPLACE.ip M (FANPLACE.dd χ x) (L.map fun x => FANPLACE.ip M (FANPLACE.dd χ x) v • FANPLACE.dd χ x).sum = 0 := by
      have : ∀ L' : List (ℤ × B), (∀ y ∈ L', FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.dd χ y) = 0) →
          FANPLACE.ip M (FANPLACE.dd χ x) (L'.map fun x => FANPLACE.ip M (FANPLACE.dd χ x) v • FANPLACE.dd χ x).sum = 0 := by
        intro L'
        induction L' with
        | nil => intro _; simp [FANPLACE.ip]
        | cons y L' ih' =>
          intro h'
          rw [List.map_cons, List.sum_cons, FANPLACE.ip_symm, FANPLACE.ip_add, FANPLACE.ip_smul, FANPLACE.ip_symm (FANPLACE.dd χ y) (FANPLACE.dd χ x), h' y (List.mem_cons_self ..), mul_zero, zero_add, FANPLACE.ip_symm]
          exact ih' fun z hz => h' z (List.mem_cons_of_mem _ hz)
      exact this L h.1
    rw [show FANPLACE.ip M (FANPLACE.dd χ x) (v - (L.map fun x => FANPLACE.ip M (FANPLACE.dd χ x) v • FANPLACE.dd χ x).sum) = FANPLACE.ip M (FANPLACE.dd χ x) v from by
      rw [FANPLACE.ip_symm, FANPLACE.ip_sub, FANPLACE.ip_symm _ (FANPLACE.dd χ x), FANPLACE.ip_symm _ (FANPLACE.dd χ x), h0, sub_zero]]
    abel

include hM hω in
/-- two roots of one time are orthogonal -/
theorem orth {x y : ℤ × B} (hx : FANPLACE.Pl χ x) (hy : FANPLACE.Pl χ y) (h : x.1 = y.1) (hne : x ≠ y) : FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.dd χ y) = 0 := by
  have h1 := FANPLACE.n1e cs χ hM hω hx hy h
  have h2 := FANPLACE.n4b cs χ hM hω hx hy
  have h3 := FANPLACE.n1e cs χ hM hω hy hx h.symm
  rw [ite_eq_right hne] at h1
  rw [ite_eq_right (Ne.symm hne)] at h3
  have h4 : FANPLACE.dd χ y = FANPLACE.ll χ ω y - FANPLACE.ll χ ω (y.1 + 2, y.2) := by
    rw [FANPLACE.ll_2, ← FANPLACE.n4a cs χ hM hω hy]
  rw [h4, FANPLACE.ip_symm, FANPLACE.ip_sub, FANPLACE.ip_symm _ (FANPLACE.dd χ x), FANPLACE.ip_symm _ (FANPLACE.dd χ x), h1, h2, h3]; simp

theorem list_exists (a : B → B →₀ ℝ) (s : ℤ) : ∃ L : List (ℤ × B), L.Nodup ∧ ∀ x, x ∈ L ↔ FANCONE.Lif χ a x ∧ x.1 = s := by
  classical
  refine ⟨((Finset.univ.filter fun i => FANCONE.Lif χ a (s, i)).image fun i => (s, i)).toList, Finset.nodup_toList _, fun x => ?_⟩
  rw [Finset.mem_toList, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨(Finset.mem_filter.1 hi).2, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨x.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

include hM hω in
theorem Cs_prod {a : B → B →₀ ℝ} {C : ℤ → W} (hC : IsCs cs χ a C) (s : ℤ) (v : B →₀ ℝ) : ρ (C s) v = FANBRU.Cs χ a s v := by
  classical
  let F := (Finset.univ.filter fun i => FANCONE.Lif χ a (s, i)).image fun i => (s, i)
  have hF : ∀ x, x ∈ F.toList ↔ FANCONE.Lif χ a x ∧ x.1 = s := fun x => by
    rw [Finset.mem_toList, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨(Finset.mem_filter.1 hi).2, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨x.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
  rw [hC s F.toList (Finset.nodup_toList _) hF, prod_ap]
  · unfold FANBRU.Cs
    congr 1
    rw [Finset.sum_map_toList, Finset.sum_image (fun i _ j _ h => (Prod.mk.inj h).2), Finset.sum_filter]
  · refine (Finset.nodup_toList F).imp_of_mem ?_
    intro x y hx hy hne
    exact orth cs χ hM hω ((hF x).1 hx).1.1 ((hF y).1 hy).1.1 (((hF x).1 hx).2.trans ((hF y).1 hy).2.symm) hne

include hM hω in
theorem isCs_exists (a : B → B →₀ ℝ) : ∃! C : ℤ → W, IsCs cs χ a C := by
  classical
  choose L hL using fun s => list_exists cs χ a s
  refine ⟨fun s => ((L s).map fun x => rootRefl cs (FANPLACE.dd χ x)).prod, fun s L' hn hm => ?_, fun C hC => funext fun s => hC s (L s) (hL s).1 (hL s).2⟩
  have hp : (L s).Perm L' := (List.perm_ext_iff_of_nodup (hL s).1 hn).2 fun x => ((hL s).2 x).trans (hm x).symm
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  rw [prod_ap, prod_ap, (hp.map _).sum_eq]
  · refine hn.imp_of_mem ?_
    intro x y hx hy hne
    exact orth cs χ hM hω ((hm x).1 hx).1.1 ((hm y).1 hy).1.1 (((hm x).1 hx).2.trans ((hm y).1 hy).2.symm) hne
  · refine (hL s).1.imp_of_mem ?_
    intro x y hx hy hne
    exact orth cs χ hM hω (((hL s).2 x).1 hx).1.1 (((hL s).2 y).1 hy).1.1 ((((hL s).2 x).1 hx).2.trans (((hL s).2 y).1 hy).2.symm) hne

include hM hω in
theorem Cs_low {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) {C : ℤ → W} (hC : IsCs cs χ a C) {x : ℤ × B} (hx : FANCONE.Lif χ a x) {p : ℤ} (h0 : p < x.1) (h1 : x.1 < p + (χ.order + 2)) :
    ρ (C p) (FANPLACE.ll χ ω x) = FANPLACE.ll χ ω x := by
  rw [Cs_prod cs χ hM hω hC]
  exact FANBRU.Cs_fix cs χ fun i hi => FANBRU.van cs χ hM hω ha hx hi h0 h1

include hM hω in
theorem Cs_at {a : B → B →₀ ℝ} {C : ℤ → W} (hC : IsCs cs χ a C) {x : ℤ × B} (hx : FANCONE.Lif χ a x) :
    ρ (C x.1) (FANPLACE.ll χ ω x) = ρ (FANPLACE.gam χ) (FANPLACE.ll χ ω x) := by
  classical
  rw [Cs_prod cs χ hM hω hC, ← gam_l cs χ hM hω hx.1]
  unfold FANBRU.Cs
  congr 1
  rw [Finset.sum_eq_single x.2]
  · rw [ite_eq_left (show FANCONE.Lif χ a (x.1, x.2) from hx), FANPLACE.n1e cs χ hM hω (x := (x.1, x.2)) hx.1 hx.1 rfl, ite_eq_left rfl, one_smul]
  · intro i _ hi
    split_ifs with h
    · rw [FANPLACE.n1e cs χ hM hω h.1 hx.1 rfl, ite_eq_right (fun e => hi (congrArg Prod.snd e)), zero_smul]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

include hM hω in
theorem Cs_high {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) {C : ℤ → W} (hC : IsCs cs χ a C) {x : ℤ × B} (hx : FANCONE.Lif χ a x) {p : ℤ} (h0 : x.1 < p) (h1 : p < x.1 + (χ.order + 2)) :
    ρ (C p) (ρ (FANPLACE.gam χ) (FANPLACE.ll χ ω x)) = ρ (FANPLACE.gam χ) (FANPLACE.ll χ ω x) := by
  rw [Cs_prod cs χ hM hω hC, ← FANPLACE.ll_2]
  refine FANBRU.Cs_fix cs χ fun i hi => ?_
  rw [FANPLACE.n4b cs χ hM hω hi.1 hx.1, FANBRU.van cs χ hM hω ha hi hx h0 h1, neg_zero]

include hM hω in
/-- Lemma 3.1, first part -/
theorem walk_l {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) {C : ℤ → W} (hC : IsCs cs χ a C) {x : ℤ × B} (hx : FANCONE.Lif χ a x) {s : ℤ} (h0 : s ≤ x.1) (h1 : x.1 ≤ s + χ.order + 1) :
    ∀ n : ℕ, (n : ℤ) ≤ χ.order + 2 → ρ (walkW C s n) (FANPLACE.ll χ ω x) = if s + n ≤ x.1 then FANPLACE.ll χ ω x else ρ (FANPLACE.gam χ) (FANPLACE.ll χ ω x) := by
  intro n
  induction n with
  | zero => intro _; rw [ite_eq_left (by push_cast; omega)]; exact F16.Glue.geometricRepresentation_one_apply cs _
  | succ n ih =>
    intro hn
    push_cast at hn
    rw [walkW, F16.Glue.geometricRepresentation_mul_apply, ih (by omega)]
    rcases lt_trichotomy (s + n) x.1 with h | h | h
    · rw [ite_eq_left h.le, ite_eq_left (by push_cast; omega), Cs_low cs χ hM hω ha hC hx h (by omega)]
    · rw [ite_eq_left h.le, ite_eq_right (by push_cast; omega), h, Cs_at cs χ hM hω hC hx]
    · rw [ite_eq_right (by omega), ite_eq_right (by push_cast; omega), Cs_high cs χ hM hω ha hC hx h (by omega)]

include hM hω in
/-- a vector that is orthogonal to the weights of the lifts in a window is zero -/
theorem sepW {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (s : ℤ) {v : B →₀ ℝ} (h : ∀ x, FANCONE.Lif χ a x → s ≤ x.1 → x.1 ≤ s + χ.order + 1 → FANPLACE.ip M (FANPLACE.ll χ ω x) v = 0) : v = 0 := by
  have h1 : ρ (χ.prod false) v = 0 := by
    refine FANTWO.sep cs χ hM ha s fun j m h0 h1 => ?_
    obtain ⟨x, hx, hx1, hx2⟩ := lift_exists cs χ hM (FANCHAR.mem_ap cs χ ha j) m
    have := h x (lif_iff.2 ⟨j, hx, m, hx1, hx2⟩) (by omega) (by omega)
    rw [ll_lift cs χ hω hx hx2] at this
    show FANPLACE.ip M _ _ = 0
    rw [← FANPLACE.ip_rep cs (χ.prod false), FANPLACE.c0c0]
    exact this
  rw [← FANPLACE.c0c0 cs χ v, h1, map_zero]

include hM hω in
theorem rep_ext {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (s : ℤ) {g g' : W} (h : ∀ x, FANCONE.Lif χ a x → s ≤ x.1 → x.1 ≤ s + χ.order + 1 → ρ g (FANPLACE.ll χ ω x) = ρ g' (FANPLACE.ll χ ω x)) : g = g' := by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  have h1 : ∀ v, ρ g⁻¹ v = ρ g'⁻¹ v := fun v => by
    rw [← sub_eq_zero]
    refine sepW cs χ hM hω ha s fun x hx h0 h1 => ?_
    have e : ∀ k : W, FANPLACE.ip M (FANPLACE.ll χ ω x) (ρ k⁻¹ v) = FANPLACE.ip M (ρ k (FANPLACE.ll χ ω x)) v := fun k => by
      rw [← FANPLACE.ip_rep cs k, ← FANPLACE.mulA, mul_inv_cancel]
      rw [F16.Glue.geometricRepresentation_one_apply]
    rw [FANPLACE.ip_symm, FANPLACE.ip_sub, FANPLACE.ip_symm _ (FANPLACE.ll χ ω x), FANPLACE.ip_symm _ (FANPLACE.ll χ ω x), e, e, h x hx h0 h1, sub_self]
  have h2 : g⁻¹ = g'⁻¹ := F16.Glue.geometricRepresentation_injective cs (LinearMap.ext h1)
  rw [inv_injective h2]

include hM hω in
theorem l31 : L31 cs χ ω := by
  classical
  intro a ha
  refine ⟨fun x y hx hy => orth cs χ hM hω hx.1 hy.1, fun s => ?_, isCs_exists cs χ hM hω a, fun C hC => ⟨fun s => ?_, fun s n x hn hx h0 h1 => walk_l cs χ hM hω ha hC hx h0 h1 n hn, fun s => ?_⟩⟩
  · obtain ⟨L, -, hL⟩ := list_exists cs χ a s
    exact (List.finite_toSet L).subset fun x hx => (hL x).2 hx
  · obtain ⟨L, hn, hL⟩ := list_exists cs χ a s
    have h1 := hC s L hn hL
    have hr : (L.reverse).Nodup := List.nodup_reverse.2 hn
    have h2 := hC s L.reverse hr fun x => List.mem_reverse.trans (hL x)
    have h3 : (L.reverse.map fun x => rootRefl cs (FANPLACE.dd χ x)).prod = ((L.map fun x => rootRefl cs (FANPLACE.dd χ x)).prod)⁻¹ := by
      rw [List.prod_inv_reverse, List.map_map, List.map_reverse]
      congr 2
      refine List.map_congr_left fun x _ => ?_
      exact (F48.RootApi.rootRefl_inv cs (dd_root cs χ x)).symm
    nth_rewrite 2 [h2]
    rw [h1, h3, mul_inv_cancel]
  · refine rep_ext cs χ hM hω ha s fun x hx h0 h1 => ?_
    rw [walk_l cs χ hM hω ha hC hx h0 h1 _ (by push_cast; omega), ite_eq_right (by push_cast; omega)]

end Places

/-! Proof part 2 of 9 -/

section Places2

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable (cs) (χ : Bicolouring cs) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F74.IsFundamentalWeights M ω)

include hM hω in
/-- a family of lifts in a window of length `h + 2` satisfies `Fam` -/
theorem fam_lif {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (s : ℤ) {Z : Finset (ℤ × B)} (hZ : ∀ x ∈ Z, FANCONE.Lif χ a x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1) : FANPLACE.Fam χ ω s Z := by
  refine ⟨fun x hx => ⟨(hZ x hx).1.1, (hZ x hx).2⟩, fun x hx y hy hne hle => ?_⟩
  rcases hle.lt_or_eq with h | h
  · exact FANBRU.van cs χ hM hω ha (hZ x hx).1 (hZ y hy).1 h (by have := (hZ x hx).2.2; have := (hZ y hy).2.1; omega)
  · rw [FANPLACE.n1e cs χ hM hω (hZ y hy).1.1 (hZ x hx).1.1 h, ite_eq_right (Ne.symm hne)]

include hM hω in
/-- an expansion in the lifts in one window is unique -/
theorem exp_unique {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (s : ℤ) {u v : (ℤ × B) →₀ ℝ} (hu : ∀ x ∈ u.support, FANCONE.Lif χ a x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1)
    (hv : ∀ x ∈ v.support, FANCONE.Lif χ a x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1) (h : (u.sum fun x r => r • FANPLACE.dd χ x) = v.sum fun x r => r • FANPLACE.dd χ x) : u = v := by
  classical
  have hF := fam_lif cs χ hM hω ha s (Z := u.support ∪ v.support) fun x hx => (Finset.mem_union.1 hx).elim (hu x) (hv x)
  have hi := ((FANPLACE.tri B W M cs hM χ ω hω s _ hF).2).1
  rw [Fintype.linearIndependent_iff] at hi
  have e : ∀ w : (ℤ × B) →₀ ℝ, w.support ⊆ u.support ∪ v.support → (w.sum fun x r => r • FANPLACE.dd χ x) = ∑ z : (u.support ∪ v.support : Finset (ℤ × B)), w z • FANPLACE.dd χ z := fun w hw => by
    rw [Finsupp.sum_of_support_subset w hw (fun x r => r • FANPLACE.dd χ x) (fun _ _ => zero_smul _ _), ← Finset.sum_coe_sort]
  rw [e u Finset.subset_union_left, e v Finset.subset_union_right, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  have h2 := hi (fun z => u z - v z) (by rw [← h]; exact Finset.sum_congr rfl fun z _ => sub_smul _ _ _)
  ext x
  by_cases hx : x ∈ u.support ∪ v.support
  · exact sub_eq_zero.1 (h2 ⟨x, hx⟩)
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hx
    rw [hx.1, hx.2]

include hM hω in
theorem label_exists {x : ℤ × B} (hx : FANPLACE.Pl χ x) : ∃ b ∈ aPos cs, ∃ m : ℤ, x.1 = FANCHAR.time χ b m ∧ FANPLACE.dd χ x = ρ (χ.prod false) (FANCHAR.lft χ m b) := by
  have hw : FTACY.wB cs χ ω x = ρ (χ.prod false) (FANPLACE.ll χ ω x) := by
    unfold FANPLACE.ll FANPLACE.Fs
    rw [FANPLACE.mulA, FANPLACE.c0c0, map_smul]
    rfl
  have hT : FTCOX.Tr cs χ (χ.prod true * χ.prod false) (FTACY.wB cs χ ω) (FTACY.PB cs χ) 1 0 ω :=
    ⟨by group, fun x => by simp, fun x _ => by simp [F16.Glue.geometricRepresentation_one_apply]⟩
  obtain ⟨b, m, h1, h2, h3, h4, -⟩ := FTCOX.lab_exists cs χ hω hM hT (x := x) hx
  refine ⟨b, h2, m, by simpa using h3, ?_⟩
  rw [F16.Glue.geometricRepresentation_one_apply, hw] at h4
  have h5 : FANPLACE.ll χ ω x = ρ (χ.prod false) (FANCHAR.lft χ m (xv χ b)) := by rw [← h4, FANPLACE.c0c0]
  rw [FANPLACE.n4a cs χ hM hω hx, h5, FANPLACE.gam_c0, ← map_sub]
  congr 1
  exact FTCOX.lft_xv cs χ m b

theorem opp_spec (i : B) : ρ (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (F16.opp cs Set.univ i) := F27.Glue.longest_simpleRoot cs i

include hM in
theorem sh_lift {b : B →₀ ℝ} {x : ℤ × B} (h : FANPLACE.Pl χ x) {m : ℤ} (h1 : x.1 = FANCHAR.time χ b m) (h2 : FANPLACE.dd χ x = ρ (χ.prod false) (FANCHAR.lft χ m b)) :
    FANPLACE.Pl χ (shP χ x) ∧ (shP χ x).1 = FANCHAR.time χ b (m + 1) ∧ FANPLACE.dd χ (shP χ x) = ρ (χ.prod false) (FANCHAR.lft χ (m + 1) b) := by
  have e : shP χ x = ((x.1 + 2, x.2).1 + χ.order, F16.opp cs Set.univ (x.1 + 2, x.2).2) := by unfold shP; refine Prod.ext ?_ rfl; dsimp only; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; exact FANPLACE.pl_h cs χ hM (opp_spec cs) (FANPLACE.pl_2 cs χ h)
  · show x.1 + _ = _
    rw [h1]; unfold FANCHAR.time; ring
  · rw [e, FANPLACE.dd_h cs χ hM (opp_spec cs), FANPLACE.dd_2, h2, FANPLACE.gam_c0, add_comm m 1, FTCOX.lft_add, FTCOX.lft_one, map_neg]

/-- the linear map with `d_x ↦ l_x` -/
theorem lam_exists (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F74.IsFundamentalWeights M ω) : ∃ T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ), ∀ x, FANPLACE.Pl χ x → T (FANPLACE.dd χ x) = FANPLACE.ll χ ω x := by
  refine ⟨(ρ (χ.prod false)) ∘ₗ (SGINST.gal cs χ hM).X ∘ₗ (ρ (χ.prod false)), fun x hx => ?_⟩
  rw [FANPLACE.ll_xv cs χ hω hx, FANPLACE.dd_rt, LinearMap.comp_apply, LinearMap.comp_apply, FANPLACE.c0c0]
  rfl

include hM hω in
/-- the cut vector is the image of `l_b` under the walk from `t_b - h` to `s` -/
theorem cut_walk {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) {C : ℤ → W} (hC : IsCs cs χ a C) {b : ℤ × B} (hb : FANPLACE.Pl χ b) {ι : Type} (S : Finset ι) (x : ι → ℤ × B) (g : ι → ℝ)
    (hx : ∀ i ∈ S, FANCONE.Lif χ a (x i) ∧ b.1 - χ.order ≤ (x i).1 ∧ (x i).1 ≤ b.1 + 1) (hd : FANPLACE.dd χ b = ∑ i ∈ S, g i • FANPLACE.dd χ (x i)) {s : ℤ} (h0 : s ≤ b.1 + 2) :
    ∑ i ∈ S, g i • (if s ≤ (x i).1 then FANPLACE.ll χ ω (x i) else ρ (FANPLACE.gam χ) (FANPLACE.ll χ ω (x i))) =
      ρ (walkW C (b.1 - χ.order) (s - (b.1 - χ.order)).toNat) (FANPLACE.ll χ ω b) := by
  obtain ⟨T, hT⟩ := lam_exists cs χ hM hω
  rw [← hT b hb, hd, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2, h3⟩ := hx i hi
  rw [map_smul, map_smul, hT _ h1.1, walk_l cs χ hM hω ha hC h1 h2 (by omega) _ (by omega)]
  congr 1
  by_cases h : s ≤ (x i).1
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem yS_ite (s : ℤ) (Z : Finset (ℤ × B)) (G : ℤ × B → ℝ) :
    yS χ ω s Z G = ∑ x ∈ Z, G x • (if s ≤ x.1 then FANPLACE.ll χ ω x else ρ (FANPLACE.gam χ) (FANPLACE.ll χ ω x)) := by
  unfold yS
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun x => s ≤ x.1)]
  congr 1
  · exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left (Finset.mem_filter.1 hx).2]
  · refine Finset.sum_congr (Finset.filter_congr fun x _ => not_le.symm) fun x hx => by rw [ite_eq_right (Finset.mem_filter.1 hx).2]

/-- two compatible labels, or one label, are contained in one cluster -/
theorem cluster_two {b b' : B →₀ ℝ} (hb : b ∈ aPos cs) (hb' : b' ∈ aPos cs) (h : b = b' ∨ Compat χ b b') : ∃ a : B → B →₀ ℝ, FANCHAR.Lists χ a ∧ (∃ j, a j = b) ∧ ∃ j, a j = b' := by
  have h0 : ({b, b'} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
    rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hb
      · rw [Finset.mem_singleton.1 hz]; exact hb'
    · intro x hx y hy hne
      rcases h with rfl | h
      · simp only [Finset.insert_eq_of_mem, Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hne
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact absurd (hx.trans hy.symm) hne
        · rw [hx, hy]; exact h
        · rw [hx, hy]; exact (F59.OppAux.compat_symm cs χ hb hb').1 h
        · exact absurd (hx.trans hy.symm) hne
  obtain ⟨D, hD, hmax⟩ := (gammaC χ).exists_le_maximal h0
  have hcl : F74.IsCluster χ D := ⟨hmax.1, fun E hE hDE => le_antisymm hDE (hmax.2 hE hDE)⟩
  obtain ⟨a, ha, he⟩ := FANCHAR.exists_list cs χ hcl
  refine ⟨a, ha, ?_, ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (he ▸ hD (Finset.mem_insert_self b {b'}) : b ∈ Finset.univ.image a); exact ⟨j, hj⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (he ▸ hD (Finset.mem_insert_of_mem (Finset.mem_singleton_self b')) : b' ∈ Finset.univ.image a); exact ⟨j, hj⟩

include hM hω in
/-- the expansion of `d_b` in the lifts of a cluster in the window of `b` -/
theorem tl_exists {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) {b : ℤ × B} (hb : FANPLACE.Pl χ b) : ∃! v, IsTl χ a b v := by
  classical
  obtain ⟨β, hβ, m, h1, h2⟩ := label_exists cs χ hM hω hb
  obtain ⟨a', ha', ⟨j, hj⟩, -⟩ := cluster_two cs χ hβ hβ (Or.inl rfl)
  obtain ⟨G, hG⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1.exists
  have hw := fun i => FANTWO.numwin cs χ hM ha ha' i j m
  have hex := FANTWO.expl cs χ (a := a) (a' := a') hG j m
  choose x hx hx1 hx2 using fun i => lift_exists cs χ hM (FANCHAR.mem_ap cs χ ha i) (m + FANCHAR.num χ (a i) (a' j))
  have hlif : ∀ i, FANCONE.Lif χ a (x i) := fun i => lif_iff.2 ⟨i, hx i, _, hx1 i, hx2 i⟩
  refine ⟨∑ i, Finsupp.single (x i) (G i j), ⟨fun y hy => ?_, ?_⟩, fun u hu => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
    have := Finset.mem_singleton.1 (Finsupp.support_single_subset hi)
    subst this
    rw [hx1, h1, ← hj]
    exact ⟨hlif i, hw i⟩
  · have e : (∑ i, Finsupp.single (x i) (G i j)).sum (fun x r => r • FANPLACE.dd χ x) = ∑ i, G i j • FANPLACE.dd χ (x i) := by
      rw [← Finsupp.linearCombination_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => Finsupp.linearCombination_single _ _ _
    rw [e, h2, ← hj, hex, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hx2]
  · refine exp_unique cs χ hM hω ha (b.1 - χ.order) (fun y hy => ?_) (fun y hy => ?_) ?_
    · obtain ⟨k1, k2, k3⟩ := hu.1 y hy; exact ⟨k1, k2, by omega⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
      have := Finset.mem_singleton.1 (Finsupp.support_single_subset hi)
      subst this
      have := hw i
      refine ⟨hlif i, ?_, ?_⟩ <;> rw [hx1, h1, ← hj] <;> omega
    · rw [← hu.2]
      have e : (∑ i, Finsupp.single (x i) (G i j)).sum (fun x r => r • FANPLACE.dd χ x) = ∑ i, G i j • FANPLACE.dd χ (x i) := by
        rw [← Finsupp.linearCombination_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ => Finsupp.linearCombination_single _ _ _
      rw [e, h2, ← hj, hex, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hx2]

include hM hω in

theorem yS_yG {a a' : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (ha' : FANCHAR.Lists χ a') {G : Matrix B B ℝ} (hG : FANCHAR.IsWindow χ a a' G) {s : ℤ} {b : ℤ × B} {j : B} {m : ℤ}
    (hb : FANPLACE.Pl χ b) (h1 : b.1 = FANCHAR.time χ (a' j) m) (h2 : FANPLACE.dd χ b = ρ (χ.prod false) (FANCHAR.lft χ m (a' j))) (h0 : s ≤ b.1 + 2)
    {Z : Finset (ℤ × B)} {g : ℤ × B → ℝ} (hZ : IsExp χ a b Z g) : yS χ ω s Z g = ρ (χ.prod false) (FANTWO.yG χ a a' G s j m) := by
  obtain ⟨C, hC, -⟩ := isCs_exists cs χ hM hω a
  have hw := fun i => FANTWO.numwin cs χ hM ha ha' i j m
  choose x hx hx1 hx2 using fun i => lift_exists cs χ hM (FANCHAR.mem_ap cs χ ha i) (m + FANCHAR.num χ (a i) (a' j))
  rw [yS_ite, cut_walk cs χ hM hω ha hC hb Z (fun y => y) g (fun y hy => hZ.1 y hy) hZ.2 h0,
    ← cut_walk cs χ hM hω ha hC hb Finset.univ x (fun i => G i j) (fun i _ => ⟨lif_iff.2 ⟨i, hx i, _, hx1 i, hx2 i⟩, by rw [hx1, h1]; exact hw i⟩) ?_ h0]
  · unfold FANTWO.yG FANCUTF.yv
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ll_lift cs χ hω (hx i) (hx2 i), hx1]
    congr 1
    split_ifs
    · rfl
    · exact FANPLACE.gam_c0 cs χ _
  · rw [h2, FANTWO.expl cs χ (a := a) (a' := a') hG j m, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hx2]

include hM hω in
theorem l35 : L35 cs χ ω := by
  intro a ha
  refine ⟨fun b hb => ?_, fun β hβ β' hβ' hc s b b' hb hb' h0 h1 h0' h1' Z Z' G G' hZ hZ' => ?_⟩
  · obtain ⟨v, hv, -⟩ := tl_exists cs χ hM hω ha hb
    exact ⟨v.support, v, hv.1, hv.2⟩
  · obtain ⟨a', ha', ⟨j, rfl⟩, j', rfl⟩ := cluster_two cs χ hβ hβ' hc
    obtain ⟨K, hK⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1.exists
    obtain ⟨hp, m, k1, k2⟩ := hb
    obtain ⟨hp', m', k1', k2'⟩ := hb'
    rw [yS_yG cs χ hM hω ha ha' hK hp k1 k2 (by omega) hZ, yS_yG cs χ hM hω ha ha' hK hp' k1' k2' (by omega) hZ', FANPLACE.ip_rep,
      ll_lift cs χ hω hp k2, ll_lift cs χ hω hp' k2', FANPLACE.ip_rep]
    exact (FANTWO.unitProof_FANTWO B W M cs hM χ a a' K ha ha' hK).2.1 s j j' m m' (by omega) (by omega) (by omega) (by omega)

theorem lift_label {β β' : B →₀ ℝ} (hβ : β ∈ aPos cs) (hβ' : β' ∈ aPos cs) (hM : IsIrreducible M) {y : ℤ × B} (h : IsLift χ β y) (h' : IsLift χ β' y) : β = β' := by
  obtain ⟨-, m, h1, h2⟩ := h
  obtain ⟨-, m', h1', h2'⟩ := h'
  have l1 := (F79.Base.spec cs hM χ hβ).1
  have l2 := (F79.Base.spec cs hM χ hβ').1
  have hm : m = m' := by
    unfold FANCHAR.time at h1 h1'
    have e : m * ((χ.order : ℤ) + 2) - m' * ((χ.order : ℤ) + 2) = (HXT41.levIdx χ β' : ℤ) - HXT41.levIdx χ β := by linarith
    rw [← sub_mul] at e
    have l1' : (HXT41.levIdx χ β : ℤ) ≤ χ.order + 1 := by exact_mod_cast l1
    have l2' : (HXT41.levIdx χ β' : ℤ) ≤ χ.order + 1 := by exact_mod_cast l2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (m - m') * ((χ.order : ℤ) + 2) ≤ -1 * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    · have : 1 * ((χ.order : ℤ) + 2) ≤ (m - m') * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
  subst hm
  have := congrArg (ρ (χ.prod false)) (h2.symm.trans h2')
  rw [FANPLACE.c0c0, FANPLACE.c0c0] at this
  exact FTCOX.lft_inj cs χ m this

/-- an expansion from coefficients that are indexed by the nodes -/
theorem mk_exp {b : B → B →₀ ℝ} {i : B} {x y : ℤ × B} {m : ℝ} {c : B → ℝ} {P : B → ℤ × B} (hxy : x.1 ≤ y.1) (hc0 : c i = 0) (hP : ∀ e, e ≠ i → IsLift χ (b e) (P e))
    (ht : ∀ e, c e ≠ 0 → x.1 ≤ (P e).1 ∧ (P e).1 ≤ y.1) (hd : FANPLACE.dd χ y = m • FANPLACE.dd χ x + ∑ e, c e • FANPLACE.dd χ (P e)) :
    IsFlipExp χ b i x y (Finsupp.single x m + ∑ e, Finsupp.single (P e) (c e)) := by
  classical
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hz) with h | h
    · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
    · obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
      have hz' := Finset.mem_singleton.1 (Finsupp.support_single_subset he)
      have hne : c e ≠ 0 := fun h0 => by rw [h0, Finsupp.single_zero] at he; simp at he
      subst hz'
      exact Or.inr ⟨⟨e, fun h0 => hne (h0 ▸ hc0), hP e fun h0 => hne (h0 ▸ hc0)⟩, ht e hne⟩
  · rw [hd, ← Finsupp.linearCombination_apply, map_add, map_sum, Finsupp.linearCombination_single]
    congr 1
    exact Finset.sum_congr rfl fun e _ => (Finsupp.linearCombination_single _ _ _).symm

include hM hω in
theorem flip_unique {b : B → B →₀ ℝ} (hb : FANCHAR.Lists χ b) {i : B} {x y : ℤ × B} (hx : IsLift χ (b i) x) (hy : y.1 ≤ x.1 + χ.order + 1) {u v : (ℤ × B) →₀ ℝ}
    (hu : IsFlipExp χ b i x y u) (hv : IsFlipExp χ b i x y v) : u = v := by
  have h : ∀ w, IsFlipExp χ b i x y w → ∀ z ∈ w.support, FANCONE.Lif χ b z ∧ x.1 ≤ z.1 ∧ z.1 ≤ x.1 + χ.order + 1 := fun w hw z hz => by
    rcases hw.1 z hz with rfl | ⟨⟨e, -, he⟩, h1, h2⟩
    · exact ⟨lif_iff.2 ⟨i, hx⟩, le_rfl, by omega⟩
    · exact ⟨lif_iff.2 ⟨e, he⟩, h1, by omega⟩
  exact exp_unique cs χ hM hω hb x.1 (h u hu) (h v hv) (hu.2.symm.trans hv.2)

include hM in
theorem single_coef {b : B → B →₀ ℝ} (hb : FANCHAR.Lists χ b) {i : B} {x : ℤ × B} (hx : IsLift χ (b i) x) {m : ℝ} {c : B → ℝ} {P : B → ℤ × B} (hc0 : c i = 0)
    (hP : ∀ e, e ≠ i → IsLift χ (b e) (P e)) : (Finsupp.single x m + ∑ e, Finsupp.single (P e) (c e)) x = m := by
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finsetSum_apply, Finset.sum_eq_zero, add_zero]
  intro e _
  by_cases h : e = i
  · rw [h, hc0, Finsupp.single_zero]; rfl
  · refine Finsupp.single_eq_of_ne fun h' => h (hb.1 ?_)
    exact lift_label cs χ (FANCHAR.mem_ap cs χ hb e) (FANCHAR.mem_ap cs χ hb i) hM (hP e h) (h' ▸ hx)

/-- the linear map that sends the basis vector `(j, k)` to the lift number `k` of `a j` -/
noncomputable def toH (P : B → ℤ → ℤ × B) : FANCHAR.HH B →ₗ[ℝ] ((ℤ × B) →₀ ℝ) :=
  (Finsupp.lmapDomain ℝ ℝ fun p => P p.1 p.2 : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ))

include hM in
theorem tl_val {a a' : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (ha' : FANCHAR.Lists χ a') {G : Matrix B B ℝ} (hG : FANCHAR.IsWindow χ a a' G) {P : B → ℤ → ℤ × B}
    (hP : ∀ i k, FANPLACE.Pl χ (P i k) ∧ (P i k).1 = FANCHAR.time χ (a i) k ∧ FANPLACE.dd χ (P i k) = ρ (χ.prod false) (FANCHAR.lft χ k (a i))) {y : ℤ × B} {j : B} {k : ℤ}
    (h1 : y.1 = FANCHAR.time χ (a' j) k) (h2 : FANPLACE.dd χ y = ρ (χ.prod false) (FANCHAR.lft χ k (a' j))) : IsTl χ a y (toH P (FANCHAR.eB χ a a' G (j, k))) := by
  classical
  have e0 : toH P (FANCHAR.eB χ a a' G (j, k)) = ∑ i, Finsupp.single (P i (k + FANCHAR.num χ (a i) (a' j))) (G i j) := by
    unfold FANCHAR.eB
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have : toH P (FANCHAR.eA (i, k + FANCHAR.num χ (a i) (a' j))) = Finsupp.single (P i (k + FANCHAR.num χ (a i) (a' j))) 1 := by
      show Finsupp.mapDomain (fun p : B × ℤ => P p.1 p.2) (Finsupp.single _ (1 : ℝ)) = _
      exact Finsupp.mapDomain_single
    show G i j • toH P (FANCHAR.eA (i, k + FANCHAR.num χ (a i) (a' j))) = _
    rw [this, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e0]
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hz)
    have := Finset.mem_singleton.1 (Finsupp.support_single_subset hi)
    subst this
    refine ⟨lif_iff.2 ⟨i, (hP _ _).1, _, (hP _ _).2.1, (hP _ _).2.2⟩, ?_⟩
    rw [(hP _ _).2.1, h1]
    exact FANTWO.numwin cs χ hM ha ha' i j k
  · rw [← Finsupp.linearCombination_apply, map_sum, h2, FANTWO.expl cs χ (a := a) (a' := a') hG j k, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.linearCombination_single, map_smul, (hP _ _).2.2]

include hM hω in
theorem l313 : L313 cs χ := by
  refine ⟨fun a ha b hb => tl_exists cs χ hM hω ha hb, fun b b' i hb hb' hE hne x x' hx hx' h0 h1 => ?_⟩
  obtain ⟨hp, p, k1, k2⟩ := hx
  obtain ⟨hp', q, k1', k2'⟩ := hx'
  obtain ⟨ht, m, m', c, c', n, n', hm, hm', hc0, hc0', hc, hc', e1, e2, hH⟩ := FANFLIP.unitProof_FANFLIP B W M cs hM χ b b' i hb hb' hE hne p q (by omega) (by omega)
  choose P hP using fun e k => lift_exists cs χ hM (FANCHAR.mem_ap cs χ hb e) k
  obtain ⟨s0, s1, s2⟩ := sh_lift cs χ hM hp k1 k2
  have hx : IsLift χ (b i) x := ⟨hp, p, k1, k2⟩
  have hx' : IsLift χ (b' i) x' := ⟨hp', q, k1', k2'⟩
  have hL : ∀ e k, IsLift χ (b e) (P e k) := fun e k => ⟨(hP e k).1, k, (hP e k).2⟩
  have hL' : ∀ e k, e ≠ i → IsLift χ (b' e) (P e k) := fun e k he => by rw [← hE e he]; exact hL e k
  have t1 : (shP χ x).1 = x.1 + (χ.order + 2) := rfl
  have u1 : IsFlipExp χ b i x x' (Finsupp.single x m + ∑ e, Finsupp.single (P e (n e)) (c e)) := by
    refine mk_exp cs χ h0 hc0 (fun e _ => hL e _) (fun e he => ?_) ?_
    · have := hc e he; rw [(hP e _).2.1]; omega
    · rw [k2', e1, map_add, map_sum, map_smul, k2]
      congr 1
      exact Finset.sum_congr rfl fun e _ => by rw [map_smul, (hP e _).2.2]
  have u2 : IsFlipExp χ b' i x' (shP χ x) (Finsupp.single x' m' + ∑ e, Finsupp.single (P e (n' e)) (c' e)) := by
    refine mk_exp cs χ (by omega) hc0' (fun e he => hL' e _ he) (fun e he => ?_) ?_
    · have := hc' e he; rw [(hP e _).2.1]; omega
    · rw [s2, e2, map_add, map_sum, map_smul, k2']
      congr 1
      exact Finset.sum_congr rfl fun e _ => by rw [map_smul, (hP e _).2.2]
  refine ⟨by omega, ⟨s0, p + 1, s1, s2⟩, ⟨_, u1, fun w hw => flip_unique cs χ hM hω hb hx (by omega) hw u1⟩, ⟨_, u2, fun w hw => flip_unique cs χ hM hω hb' hx' (by omega) hw u2⟩, fun v v' hv hv' => ?_⟩
  rw [flip_unique cs χ hM hω hb hx (by omega) hv u1, flip_unique cs χ hM hω hb' hx' (by omega) hv' u2, single_coef cs χ hM hb hx hc0 (fun e _ => hL e _),
    single_coef cs χ hM hb' hx' hc0' (fun e he => hL' e _ he)]
  refine ⟨hm, hm', fun a ha T hT => ?_⟩
  obtain ⟨G, hG⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a b ha hb).1.exists
  obtain ⟨G', hG'⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a b' ha hb').1.exists
  choose Q hQ using fun e k => lift_exists cs χ hM (FANCHAR.mem_ap cs χ ha e) k
  have uq : ∀ y, FANPLACE.Pl χ y → ∀ v w, IsTl χ a y v → IsTl χ a y w → v = w := fun y hy v w h h' => (tl_exists cs χ hM hω ha hy).unique h h'
  have T1 : ∀ e k y, IsLift χ (b e) y → y.1 = FANCHAR.time χ (b e) k → FANPLACE.dd χ y = ρ (χ.prod false) (FANCHAR.lft χ k (b e)) → T y = toH Q (FANCHAR.eB χ a b G (e, k)) :=
    fun e k y hy h1 h2 => uq y hy.1 _ _ (hT y (Or.inl (lif_iff.2 ⟨e, hy⟩))) (tl_val cs χ hM ha hb hG hQ h1 h2)
  have T2 : T x' = toH Q (FANCHAR.eB χ a b' G' (i, q)) := uq x' hp' _ _ (hT x' (Or.inr (lif_iff.2 ⟨i, hx'⟩))) (tl_val cs χ hM ha hb' hG' hQ k1' k2')
  rcases hH a G G' ha hG hG' with h | h
  · left
    rw [← Finsupp.linearCombination_apply, map_add, map_sum, Finsupp.linearCombination_single, T2, h, map_add, map_sum, map_smul, T1 i p x hx k1 k2]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.linearCombination_single, map_smul, T1 e (n e) _ (hL e _) (hP e _).2.1 (hP e _).2.2]
  · right
    rw [← Finsupp.linearCombination_apply, map_add, map_sum, Finsupp.linearCombination_single, T2, T1 i (p + 1) _ ⟨s0, p + 1, s1, s2⟩ s1 s2, h, map_add, map_sum, map_smul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.linearCombination_single, map_smul, T1 e (n' e) _ (hL e _) (hP e _).2.1 (hP e _).2.2]

end Places2

/-! Proof part 3 of 9 -/

section Classes

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable (cs) (χ : Bicolouring cs) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F74.IsFundamentalWeights M ω)

theorem InOrb_iff {t t' : ℤ} {i : B} {y : B →₀ ℝ} : InOrb χ ω (t, i) y → InOrb χ ω (t', i) y := by
  rintro ⟨g, rfl⟩
  refine ⟨g * FANPLACE.Fs χ t * (FANPLACE.Fs χ t')⁻¹, ?_⟩
  unfold FANPLACE.ll
  rw [← FANPLACE.mulA, ← FANPLACE.mulA, inv_mul_cancel_right]

include hω in
theorem node_unique {i j : B} {g : W} (h : ρ g ((1 / 2 : ℝ) • ω i) = (1 / 2 : ℝ) • ω j) : i = j := by
  have hd : ∀ k l, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot l) ((1 / 2 : ℝ) • ω k) := fun k l => by
    rw [map_smul, hω k l]; split_ifs <;> norm_num
  have e := F73.Bridge.eq_of_mem_closedChamber cs (x := (1 / 2 : ℝ) • ω i) (w := g) (hd i) (by rw [h]; exact hd j)
  rw [h] at e
  by_contra hne
  have h1 := congrArg (F16.CoxeterMatrix.geometricForm M (simpleRoot i)) e
  rw [map_smul, map_smul, hω j i, hω i i, ite_eq_right hne, ite_eq_left rfl] at h1
  norm_num at h1

include hω in
theorem orb_node {t t' : ℤ} {i j : B} {y : B →₀ ℝ} (h : InOrb χ ω (t, i) y) (h' : InOrb χ ω (t', j) y) : i = j := by
  obtain ⟨g, h⟩ := h
  obtain ⟨g', h'⟩ := h'
  unfold FANPLACE.ll at h h'
  rw [← FANPLACE.mulA] at h h'
  refine node_unique cs hω (g := (g' * FANPLACE.Fs χ t')⁻¹ * (g * FANPLACE.Fs χ t)) ?_
  dsimp only at h h'
  rw [FANPLACE.mulA, ← h, h', ← FANPLACE.mulA, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]

include hM in
theorem lift_num {b : B →₀ ℝ} (hb : b ∈ aPos cs) {x : ℤ × B} {m : ℤ} (h : x.1 = FANCHAR.time χ b m) : x.1 / ((χ.order : ℤ) + 2) = m := by
  have l1 := (F79.Base.spec cs hM χ hb).1
  have l1' : (HXT41.levIdx χ b : ℤ) ≤ χ.order + 1 := by exact_mod_cast l1
  rw [h]; unfold FANCHAR.time
  rw [Int.add_mul_ediv_right _ _ (by positivity), Int.ediv_eq_zero_of_lt (by positivity) (by omega), zero_add]

include hM in
theorem clP_cls {b : B →₀ ℝ} (hb : b ∈ aPos cs) {x : ℤ × B} {m : ℤ} (h : x.1 = FANCHAR.time χ b m) (h2 : FANPLACE.dd χ x = ρ (χ.prod false) (FANCHAR.lft χ m b)) (y : B →₀ ℝ) :
    clP χ x y = FANPAIRS.cls b m y := by
  unfold clP FANPAIRS.cls
  rw [lift_num cs χ hM hb h, h2, FANPLACE.c0c0, FTCOX.lft_neg]

include hM hω in
theorem orb_lift {b : B →₀ ℝ} {x : ℤ × B} (hx : FANPLACE.Pl χ x) {m : ℤ} (h2 : FANPLACE.dd χ x = ρ (χ.prod false) (FANCHAR.lft χ m b)) (y : B →₀ ℝ) :
    InOrb χ ω x y ↔ ∃ g : W, y = ρ g (FANCHAR.lft χ m (xv χ b)) := by
  unfold InOrb
  rw [ll_lift cs χ hω hx h2]
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g * χ.prod false, by rw [FANPLACE.mulA]⟩
  · rintro ⟨g, rfl⟩; exact ⟨g * χ.prod false, by rw [FANPLACE.mulA, FANPLACE.c0c0]⟩

theorem sg_lift (hM : IsIrreducible M) (k : ℤ) : ∀ {b : B →₀ ℝ} {x : ℤ × B} {m : ℤ}, FANPLACE.Pl χ x → x.1 = FANCHAR.time χ b m → FANPLACE.dd χ x = ρ (χ.prod false) (FANCHAR.lft χ m b) →
    FANPLACE.Pl χ (FTCOX.sg cs χ.order k x) ∧ (FTCOX.sg cs χ.order k x).1 = FANCHAR.time χ b (m + k) ∧ FANPLACE.dd χ (FTCOX.sg cs χ.order k x) = ρ (χ.prod false) (FANCHAR.lft χ (m + k) b) := by
  have hs : ∀ x : ℤ × B, FTCOX.sg cs χ.order 1 x = shP χ x := fun x => by rw [FTCOX.sg_one]; rfl
  induction k using Int.induction_on with
  | zero => intro b x m h0 h1 h2; rw [FTCOX.sg_zero, add_zero]; exact ⟨h0, h1, h2⟩
  | succ k ih =>
    intro b x m h0 h1 h2
    obtain ⟨a0, a1, a2⟩ := ih h0 h1 h2
    have e : FTCOX.sg cs χ.order ((k : ℤ) + 1) x = shP χ (FTCOX.sg cs χ.order k x) := by rw [FTCOX.sg_succ]; rfl
    rw [e, ← add_assoc]
    exact sh_lift cs χ hM a0 a1 a2
  | pred k ih =>
    intro b x m h0 h1 h2
    obtain ⟨a0, a1, a2⟩ := ih h0 h1 h2
    have e : FTCOX.sg cs χ.order (-(k : ℤ)) x = shP χ (FTCOX.sg cs χ.order (-(k : ℤ) - 1) x) := by
      have := FTCOX.sg_succ cs χ.order (-(k : ℤ) - 1) x
      rw [sub_add_cancel] at this; rw [this]; rfl
    set z := FTCOX.sg cs χ.order (-(k : ℤ) - 1) x
    have hst : Function.Involutive (F16.opp cs Set.univ) := (F27.Glue.opp_univ_involutive cs).1
    have e2 : z = ((shP χ z).1 - 2 - χ.order, F16.opp cs Set.univ (shP χ z).2) := by
      unfold shP; refine Prod.ext ?_ ?_
      · dsimp only; ring
      · dsimp only; exact (hst _).symm
    rw [e] at a0 a1 a2
    have hz : FANPLACE.Pl χ z := by
      have h3 : FANPLACE.Pl χ ((shP χ z).1 - 2, (shP χ z).2) := by
        have := a0; unfold FANPLACE.Pl at this ⊢; rw [this]; congr 1; dsimp only; rw [eq_iff_iff]; omega
      rw [e2]; exact FANPLACE.pl_hb cs χ hM (opp_spec cs) h3
    have t1 : z.1 = FANCHAR.time χ b (m + (-(k : ℤ) - 1)) := by
      have : z.1 + (χ.order + 2) = FANCHAR.time χ b (m + -(k : ℤ)) := a1
      unfold FANCHAR.time at this ⊢; linear_combination this
    obtain ⟨β, hβ, l, l1, l2⟩ := label_exists cs χ hM (F9.Glue.exists_isFundamentalWeights cs).choose_spec hz
    obtain ⟨-, l3, l4⟩ := sh_lift cs χ hM hz l1 l2
    refine ⟨hz, t1, ?_⟩
    have h5 : FANCHAR.lft χ (m + (-(k : ℤ) - 1)) b = FANCHAR.lft χ l β := by
      have h6 := congrArg (ρ (χ.prod false)) (a2.symm.trans l4)
      rw [FANPLACE.c0c0, FANPLACE.c0c0, show m + -(k : ℤ) = 1 + (m + (-(k : ℤ) - 1)) by ring, add_comm l 1, FTCOX.lft_add cs χ 1, FTCOX.lft_add cs χ 1] at h6
      exact FTCOX.lft_inj cs χ 1 h6
    rw [l2, h5]

include hM hω in
theorem new_place {b' : B →₀ ℝ} (hb' : b' ∈ aPos cs) {m' : ℤ} {t t' : ℤ} {i : B} {y : B →₀ ℝ} (hy : InOrb χ ω (t, i) y) (h1 : FANCHAR.time χ b' m' = t')
    (h2 : ∃ g' : W, y = ρ g' (FANCHAR.lft χ m' (xv χ b'))) : FANPLACE.Pl χ (t', i) ∧ InOrb χ ω (t', i) y ∧ clP χ (t', i) y = FANPAIRS.cls b' m' y := by
  obtain ⟨x', p0, p1, p2⟩ := lift_exists cs χ hM hb' m'
  have o' := (orb_lift cs χ hM hω p0 p2 y).2 h2
  obtain ⟨s, j⟩ := x'
  have hj : i = j := orb_node cs χ hω hy o'
  have hs : s = t' := p1.trans h1
  subst hj; subst hs
  exact ⟨p0, o', clP_cls cs χ hM hb' p1 p2 y⟩

include hM hω in
theorem l58 : L58 χ ω := by
  obtain ⟨hA, hB, hC, hD⟩ := FANRS.unitProof_FANRS B W M cs hM χ
  have hcl := (FANPAIRS.unitProof_FANPAIRS.1 B W M cs hM χ).2.1
  refine ⟨fun v => ?_, fun x x' y y' hx hx' hy hy' => ?_, fun t i y hx hy => ?_, hB, hC, hD⟩
  · rw [hcl.1]
    constructor
    · rintro ⟨b, hb, m, g, rfl⟩
      obtain ⟨x, p0, p1, p2⟩ := lift_exists cs χ hM hb m
      exact ⟨x, _, p0, (orb_lift cs χ hM hω p0 p2 _).2 ⟨g, rfl⟩, (clP_cls cs χ hM hb p1 p2 _).symm⟩
    · rintro ⟨x, y, hx, hy, rfl⟩
      obtain ⟨b, hb, m, p1, p2⟩ := label_exists cs χ hM hω hx
      obtain ⟨g, rfl⟩ := (orb_lift cs χ hM hω hx p2 _).1 hy
      exact ⟨b, hb, m, g, clP_cls cs χ hM hb p1 p2 _⟩
  · obtain ⟨b, hb, m, p1, p2⟩ := label_exists cs χ hM hω hx
    obtain ⟨b', hb', m', p1', p2'⟩ := label_exists cs χ hM hω hx'
    rw [clP_cls cs χ hM hb p1 p2, clP_cls cs χ hM hb' p1' p2', hcl.2.1]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨m' - m, ?_, h⟩
      obtain ⟨q0, q1, q2⟩ := sg_lift cs χ hM (m' - m) hx p1 p2
      refine place_ext cs χ hM (by rw [p1', q1]; congr 1; ring) (by rw [p2', q2]; congr 3; ring)
    · rintro ⟨k, rfl, h⟩
      obtain ⟨q0, q1, q2⟩ := sg_lift cs χ hM k hx p1 p2
      have e : b = b' := lift_label cs χ hb hb' hM ⟨q0, _, q1, q2⟩ ⟨hx', _, p1', p2'⟩
      subst e
      have hk : m + k = m' := by rw [← lift_num cs χ hM hb q1, lift_num cs χ hM hb p1']
      exact ⟨rfl, by rw [h, ← hk]; congr 2; ring⟩
  · obtain ⟨b, hb, m, p1, p2⟩ := label_exists cs χ hM hω hx
    obtain ⟨g, hg⟩ := (orb_lift cs χ hM hω hx p2 _).1 hy
    obtain ⟨⟨b1, hb1, m1, t1, o1, r1⟩, ⟨b2, hb2, m2, t2, o2, r2⟩, b3, hb3, m3, t3, o3, r3⟩ := hA b hb m g y hg
    rw [clP_cls cs χ hM hb p1 p2]
    rw [← p1] at t1 t2 t3
    have n1 := new_place cs χ hM hω hb1 hy t1 o1
    have n2 := new_place cs χ hM hω hb2 hy t2 o2
    have n3 := new_place cs χ hM hω hb3 hy t3 o3
    exact ⟨⟨n1.1, n1.2.1, r1.trans n1.2.2.symm⟩, ⟨n2.1, n2.2.1, r2.trans n2.2.2.symm⟩, ⟨n3.1, n3.2.1, r3.trans n3.2.2.symm⟩⟩

end Classes

/-! Proof part 4 of 9 -/

section Orbits

variable {V : Type} [LinearOrder V]

theorem mem_verts_of {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {s : Finset V} (hs : s ∈ Δ) {v : V} (hv : v ∈ s) : v ∈ verts Δ := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨s, hs, hv⟩, hΔ.2 s hs _ (Finset.singleton_subset_iff.2 hv)⟩

theorem mem_verts' {Δ : Finset (Finset V)} {v : V} (hv : v ∈ verts Δ) : ({v} : Finset V) ∈ Δ := (Finset.mem_filter.1 hv).2

theorem OrbG_eq {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (Θ : Subgroup (Equiv.Perm (VS Δ))) (𝒯 : Set (V → V))
    (h : ∀ s ∈ Δ, ROTCM.Inv 𝒯 s ↔ ∀ θ ∈ Θ, ∀ v : VS Δ, v.1 ∈ s → (θ v).1 ∈ s) : OrbG Δ Θ = ROTCM.orbitS Δ 𝒯 := by
  classical
  have key : (Δ.filter fun O => ∃ v : VS Δ, ∀ u, u ∈ O ↔ ∃ θ ∈ Θ, ((θ v : VS Δ) : V) = u) = ROTCM.atomsS Δ 𝒯 := by
    ext s
    rw [Finset.mem_filter, ROTCM.mem_atomsS]
    refine and_congr_right fun hs => ?_
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨⟨v.1, (hv _).2 ⟨1, Θ.one_mem, rfl⟩⟩, (h s hs).2 fun θ hθ u hu => ?_, fun t ht hts htn hti => ?_⟩
      · obtain ⟨η, hη, e⟩ := (hv _).1 hu
        have : u = η v := Subtype.ext e.symm
        exact (hv _).2 ⟨θ * η, Θ.mul_mem hθ hη, by rw [this]; rfl⟩
      · refine le_antisymm hts fun u hu => ?_
        obtain ⟨x, hx⟩ := htn
        obtain ⟨η, hη, e⟩ := (hv _).1 (hts hx)
        obtain ⟨θ, hθ, e'⟩ := (hv _).1 hu
        have := (h t ht).1 hti (θ * η⁻¹) (Θ.mul_mem hθ (Θ.inv_mem hη)) (η v) (by rw [e]; exact hx)
        have e1 : (θ * η⁻¹) (η v) = θ v := congrArg θ (η.symm_apply_apply v)
        rw [e1, e'] at this
        exact this
    · rintro ⟨⟨v, hv⟩, hi, hmin⟩
      let v' : VS Δ := ⟨v, mem_verts_of hΔ hs hv⟩
      let O : Finset V := s.filter fun u => ∃ θ ∈ Θ, ((θ v' : VS Δ) : V) = u
      have hO : O ∈ Δ := hΔ.2 s hs _ (Finset.filter_subset _ _)
      have hm : ∀ u, u ∈ O ↔ ∃ θ ∈ Θ, ((θ v' : VS Δ) : V) = u := fun u => by
        rw [Finset.mem_filter]
        refine ⟨fun h => h.2, fun h' => ⟨?_, h'⟩⟩
        obtain ⟨θ, hθ, rfl⟩ := h'
        exact (h s hs).1 hi θ hθ v' hv
      have e := hmin O hO (Finset.filter_subset _ _) ⟨v, (hm v).2 ⟨1, Θ.one_mem, rfl⟩⟩ ((h O hO).2 fun θ hθ u hu => by
        obtain ⟨η, hη, e⟩ := (hm _).1 hu
        have : u = η v' := Subtype.ext e.symm
        exact (hm _).2 ⟨θ * η, Θ.mul_mem hθ hη, by rw [this]; rfl⟩)
      exact ⟨v', fun u => by rw [← e]; exact hm u⟩
  unfold OrbG ROTCM.orbitS
  rw [key]

end Orbits

section Complexify

variable {U : Type} [AddCommGroup U] [Module ℝ U]

/-- `(x, y) ↦ x + i y` -/
noncomputable def cx (U : Type) [AddCommGroup U] [Module ℝ U] : (U × U) →ₗ[ℝ] (ℂ ⊗[ℝ] U) :=
  LinearMap.coprod (TensorProduct.mk ℝ ℂ U 1) (TensorProduct.mk ℝ ℂ U Complex.I)

theorem cx_apply (z : U × U) : cx U z = (1 : ℂ) ⊗ₜ[ℝ] z.1 + Complex.I ⊗ₜ[ℝ] z.2 := rfl

theorem cx_smul (θ : ℝ) (z : U × U) : cx U (Real.cos θ • z.1 - Real.sin θ • z.2, Real.sin θ • z.1 + Real.cos θ • z.2) = Complex.exp (θ * Complex.I) • cx U z := by
  rw [cx_apply, cx_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  simp only [smul_eq_mul, mul_one]
  have e : ∀ (r : ℝ) (c : ℂ) (u : U), c ⊗ₜ[ℝ] (r • u) = ((r : ℂ) * c) ⊗ₜ[ℝ] u := fun r c u => by
    rw [← TensorProduct.smul_tmul, Complex.real_smul]
  simp only [TensorProduct.tmul_sub, TensorProduct.tmul_add, e, TensorProduct.add_tmul, mul_one, add_mul]
  have e2 : (Real.sin θ : ℂ) * Complex.I * Complex.I = -(Real.sin θ : ℂ) := by rw [mul_assoc, Complex.I_mul_I]; ring
  rw [e2, TensorProduct.neg_tmul]
  abel

theorem cx_surj : Function.Surjective (cx U) := by
  intro w
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul c u =>
    refine ⟨(c.re • u, c.im • u), ?_⟩
    rw [cx_apply, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

theorem cx_inj [Module.Finite ℝ U] : Function.Injective (cx U) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 cx_surj
  rw [Module.finrank_prod, Module.finrank_tensorProduct, Complex.finrank_real_complex]; ring

theorem cx_map {U' : Type} [AddCommGroup U'] [Module ℝ U'] (g : U →ₗ[ℝ] U') (z : U × U) : (g.baseChange ℂ) (cx U z) = cx U' (g z.1, g z.2) := by
  rw [cx_apply, cx_apply, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]

theorem cx_mem [Module.Finite ℝ U] (Y : Submodule ℝ U) (z : U × U) : cx U z ∈ Y.baseChange ℂ ↔ z.1 ∈ Y ∧ z.2 ∈ Y := by
  constructor
  · intro h
    have h1 : Y.baseChange ℂ ≤ LinearMap.ker (Y.mkQ.baseChange ℂ) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.mk_apply, LinearMap.baseChange_tmul, show Y.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero Y).2 hy, TensorProduct.tmul_zero]
    have h2 := h1 h
    rw [LinearMap.mem_ker, cx_map] at h2
    have h3 := cx_inj (h2.trans (map_zero _).symm)
    rw [Prod.mk_eq_zero] at h3
    exact ⟨(Submodule.Quotient.mk_eq_zero Y).1 h3.1, (Submodule.Quotient.mk_eq_zero Y).1 h3.2⟩
  · rintro ⟨h1, h2⟩
    rw [cx_apply]
    exact add_mem (Submodule.tmul_mem_baseChange_of_mem _ h1) (Submodule.tmul_mem_baseChange_of_mem _ h2)

/-- the real dimension of the preimage is twice the complex dimension -/
theorem cx_dim [Module.Finite ℝ U] (E : Submodule ℂ (ℂ ⊗[ℝ] U)) (E' : Submodule ℝ (U × U)) (h : ∀ z, z ∈ E' ↔ cx U z ∈ E) : Module.finrank ℝ E' = 2 * Module.finrank ℂ E := by
  let e : (U × U) ≃ₗ[ℝ] (ℂ ⊗[ℝ] U) := LinearEquiv.ofBijective (cx U) ⟨cx_inj, cx_surj⟩
  have h1 : E'.map (e : (U × U) →ₗ[ℝ] (ℂ ⊗[ℝ] U)) = E.restrictScalars ℝ := by
    ext w
    rw [Submodule.mem_map, Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (h z).1 hz
    · intro hw; obtain ⟨z, rfl⟩ := cx_surj w; exact ⟨z, (h z).2 hw, rfl⟩
  rw [← LinearEquiv.finrank_map_eq e E', h1, ← Complex.finrank_real_complex]
  exact (Module.finrank_mul_finrank ℝ ℂ E).symm

end Complexify

/-! Proof part 5 of 9 -/

section Gen

variable {V : Type} [LinearOrder V]

theorem permOf_apply {Δ : Finset (Finset V)} {f : V → V} (h : Set.BijOn f (verts Δ : Set V) (verts Δ : Set V)) (v : VS Δ) : (permOf Δ f v).1 = f v.1 := by
  unfold permOf
  rw [dif_pos h]; rfl

/-- the automorphisms form a group -/
def autG (Δ : Finset (Finset V)) : Subgroup (Equiv.Perm (VS Δ)) where
  carrier := {θ | IsAutP Δ θ}
  one_mem' := fun s => Iff.rfl
  mul_mem' := by
    intro θ η h h' s
    rw [h' s]
    have := h (s.image η)
    rw [Finset.image_image, Finset.image_image] at this
    exact this
  inv_mem' := by
    intro θ h s
    have := h (s.image ⇑θ⁻¹)
    rw [Finset.image_image, Finset.image_image] at this
    refine Iff.trans ?_ this.symm
    have e : (fun v => (θ v).1) ∘ ⇑θ⁻¹ = (Subtype.val : VS Δ → V) := funext fun v => congrArg Subtype.val (θ.apply_symm_apply v)
    rw [e]

theorem isAutP_of {Δ : Finset (Finset V)} {f : V → V} (h : Set.BijOn f (verts Δ : Set V) (verts Δ : Set V) ∧ ∀ A : Finset V, A ⊆ verts Δ → (A ∈ Δ ↔ A.image f ∈ Δ)) {θ : Equiv.Perm (VS Δ)} (hθ : ∀ v, (θ v).1 = f v.1) : IsAutP Δ θ := by
  intro s
  have h1 : s.image Subtype.val ⊆ verts Δ := fun x hx => by obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx; exact u.2
  rw [h.2 _ h1, Finset.image_image]
  have e : f ∘ (Subtype.val : VS Δ → V) = fun v => (θ v).1 := funext fun v => (hθ v).symm
  rw [e]

theorem inv_gen {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {G : Set (Equiv.Perm (VS Δ))} {𝒯 : Set (V → V)} (h1 : ∀ θ ∈ G, ∃ T ∈ 𝒯, ∀ v : VS Δ, (θ v).1 = T v.1)
    (h2 : ∀ T ∈ 𝒯, ∃ θ ∈ G, ∀ v : VS Δ, (θ v).1 = T v.1) : ∀ s ∈ Δ, ROTCM.Inv 𝒯 s ↔ ∀ θ ∈ Subgroup.closure G, ∀ v : VS Δ, v.1 ∈ s → (θ v).1 ∈ s := by
  intro s hs
  constructor
  · intro hi
    have key : ∀ θ ∈ Subgroup.closure G, ∀ v : VS Δ, v.1 ∈ s ↔ (θ v).1 ∈ s := by
      intro θ hθ
      induction hθ using Subgroup.closure_induction with
      | mem θ hθ =>
        intro v
        obtain ⟨T, hT, e⟩ := h1 θ hθ
        have hT' := hi T hT
        constructor
        · intro hv; rw [e, ← hT']; exact Finset.mem_image_of_mem T hv
        · intro hv
          rw [e, ← hT'] at hv
          obtain ⟨u, hu, hu'⟩ := Finset.mem_image.1 hv
          have : θ ⟨u, mem_verts_of hΔ hs hu⟩ = θ v := Subtype.ext (by rw [e, e]; exact hu')
          rw [← θ.injective this]; exact hu
      | one => intro v; exact Iff.rfl
      | mul θ η _ _ ih ih' => intro v; rw [ih' v]; exact ih (η v)
      | inv θ _ ih =>
        intro v
        have := ih (θ⁻¹ v)
        rw [this]
        have e : θ (θ⁻¹ v) = v := θ.apply_symm_apply v
        rw [e]
    exact fun θ hθ v => (key θ hθ v).1
  · intro h T hT
    obtain ⟨θ, hθ, e⟩ := h2 T hT
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      have := h θ (Subgroup.subset_closure hθ) ⟨u, mem_verts_of hΔ hs hu⟩ hu
      rwa [e] at this
    · rw [Finset.card_image_of_injOn]
      intro u hu v hv huv
      have : θ ⟨u, mem_verts_of hΔ hs hu⟩ = θ ⟨v, mem_verts_of hΔ hs hv⟩ := Subtype.ext (by rw [e, e]; exact huv)
      exact congrArg Subtype.val (θ.injective this)

end Gen

section Rot

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable (cs) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the exponent `j mod (h + 2)` -/
noncomputable def nj (χ : Bicolouring cs) (j : ℤ) : ℕ := (j % ((χ.order : ℤ) + 2)).toNat

theorem nj_spec (j : ℤ) : (nj cs χ j : ℤ) = j % ((χ.order : ℤ) + 2) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem act_bij (w : W) : FANRS.IsAut (cpf cs χ) (act cs w) := by
  have h1 : ∀ g : W, ∀ v ∈ verts (cpf cs χ), act cs g v ∈ verts (cpf cs χ) := fun g v hv => F44.Vert.act_mem_verts cs χ g hv
  have h2 : ∀ g : W, ∀ A ∈ cpf cs χ, A.image (act cs g) ∈ cpf cs χ := fun g A hA => F16.CpfApi.act_mem_cpf cs χ A hA g
  refine FANRS.aut_of (g := act cs w⁻¹) (h1 w) (h1 w⁻¹) (fun v _ => ?_) (fun v _ => ?_) (h2 w) (h2 w⁻¹)
  · rw [F74.Def.act_mul, inv_mul_cancel, F74.Def.act_one]
  · rw [F74.Def.act_mul, mul_inv_cancel, F74.Def.act_one]

include hM in
theorem rw_val (p : ℤ × W) (v : VS (cpf cs χ)) : (rwP χ p v).1 = ROTCM.rowT χ (nj cs χ p.1, p.2) v.1 := by
  obtain ⟨hA, hB, hC, hD⟩ := FANRS.unitProof_FANRS B W M cs hM χ
  have h1 : ∀ v : VS (cpf cs χ), (permOf (cpf cs χ) (Rx χ) v).1 = Rx χ v.1 := permOf_apply hB.1.1
  have h2 : ∀ (n : ℕ) (v : VS (cpf cs χ)), ((permOf (cpf cs χ) (Rx χ) ^ n) v).1 = (Rx χ)^[n] v.1 := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [pow_succ, Function.iterate_succ_apply, Equiv.Perm.mul_apply, ih, h1]
  have h3 : permOf (cpf cs χ) (Rx χ) ^ (χ.order + 2) = 1 := Equiv.ext fun v => Subtype.ext (by rw [h2]; exact (hD v.1 v.2).2.2.2.2)
  have h4 : permOf (cpf cs χ) (Rx χ) ^ p.1 = permOf (cpf cs χ) (Rx χ) ^ nj cs χ p.1 := by
    rw [← zpow_natCast, nj_spec, Int.emod_def, zpow_sub, zpow_mul]
    have : permOf (cpf cs χ) (Rx χ) ^ ((χ.order : ℤ) + 2) = 1 := by exact_mod_cast h3
    rw [this, one_zpow, inv_one, mul_one]
  unfold rwP ROTCM.rowT
  rw [Equiv.Perm.mul_apply, h4, h2, permOf_apply (act_bij cs χ p.2).1]

include hM in
theorem R_pt (Y : Submodule ℝ (B →₀ ℝ)) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : (Rx χ v).pt ∈ Y ↔ v.pt ∈ Y := by
  obtain ⟨b, hb, m, g, rfl⟩ := ((FANPAIRS.unitProof_FANPAIRS.1 B W M cs hM χ).2.1.1 v).1 hv
  obtain ⟨⟨b1, hb1, m1, t1, o1, r1⟩, -⟩ := (FANRS.unitProof_FANRS B W M cs hM χ).1 b hb m g _ rfl
  rw [r1]
  have e : ∀ (m : ℤ) (y : B →₀ ℝ), ((-1 : ℝ) ^ m) • y ∈ Y ↔ y ∈ Y := fun m y => by
    rcases Int.even_or_odd m with h | h
    · rw [h.neg_one_zpow, one_smul]
    · rw [h.neg_one_zpow, neg_one_smul, neg_mem_iff]
  exact (e m1 _).trans (e m _).symm

theorem mem_vertsOn (Y : Submodule ℝ (B →₀ ℝ)) (v : CPFVtx B) : v ∈ verts (ROTCM.cpfOn cs χ Y) ↔ v ∈ verts (cpf cs χ) ∧ v.pt ∈ Y := by
  classical
  have hc := F16.CpfApi.cpf_isComplex cs χ
  constructor
  · intro h
    have h1 := mem_verts' h
    unfold ROTCM.cpfOn at h1
    rw [Finset.mem_filter] at h1
    exact ⟨mem_verts_of hc h1.1 (Finset.mem_singleton_self v), h1.2 v (Finset.mem_singleton_self v)⟩
  · rintro ⟨h1, h2⟩
    have h3 : ({v} : Finset (CPFVtx B)) ∈ ROTCM.cpfOn cs χ Y := by
      unfold ROTCM.cpfOn
      rw [Finset.mem_filter]
      exact ⟨mem_verts' h1, fun u hu => by rw [Finset.mem_singleton.1 hu]; exact h2⟩
    unfold verts
    rw [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨⟨_, h3, Finset.mem_singleton_self v⟩, h3⟩

theorem cpfOn_complex (Y : Submodule ℝ (B →₀ ℝ)) : IsComplex (ROTCM.cpfOn cs χ Y) := by
  classical
  have hc := F16.CpfApi.cpf_isComplex cs χ
  unfold ROTCM.cpfOn
  refine ⟨Finset.mem_filter.2 ⟨hc.1, fun v hv => absurd hv (Finset.notMem_empty v)⟩, fun s hs t hts => ?_⟩
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hc.2 s hs.1 t hts, fun v hv => hs.2 v (hts hv)⟩

include hM in
theorem rw_aut (p : ℤ × W) : IsAutP (cpf cs χ) (rwP χ p) := by
  obtain ⟨hA, hB, hC, hD⟩ := FANRS.unitProof_FANRS B W M cs hM χ
  have h1 : permOf (cpf cs χ) (Rx χ) ∈ autG (cpf cs χ) := isAutP_of hB.1 (permOf_apply hB.1.1)
  have h2 : permOf (cpf cs χ) (act cs p.2) ∈ autG (cpf cs χ) := isAutP_of (act_bij cs χ p.2) (permOf_apply (act_bij cs χ p.2).1)
  exact (autG (cpf cs χ)).mul_mem ((autG (cpf cs χ)).zpow_mem h1 _) h2

include hM in
theorem row_on {Y : Submodule ℝ (B →₀ ℝ)} {p : ℤ × W} (hp : Y.map (ρ p.2) = Y) : Set.BijOn (ROTCM.rowT χ (nj cs χ p.1, p.2)) (verts (ROTCM.cpfOn cs χ Y) : Set (CPFVtx B)) (verts (ROTCM.cpfOn cs χ Y) : Set (CPFVtx B)) := by
  have hm : ∀ v ∈ verts (ROTCM.cpfOn cs χ Y), ROTCM.rowT χ (nj cs χ p.1, p.2) v ∈ verts (ROTCM.cpfOn cs χ Y) := by
    intro v hv
    obtain ⟨h1, h2⟩ := (mem_vertsOn cs χ Y v).1 hv
    refine (mem_vertsOn cs χ Y _).2 ⟨by rw [← rw_val cs χ hM p ⟨v, h1⟩]; exact (rwP χ p ⟨v, h1⟩).2, ?_⟩
    have hR := fun v hv => (((FANRS.unitProof_FANRS B W M cs hM χ).2.1).1.1.mapsTo : Set.MapsTo _ _ _) (x := v) hv
    have h3 : ∀ (n : ℕ) (u : CPFVtx B), u ∈ verts (cpf cs χ) → u.pt ∈ Y → ((Rx χ)^[n] u).pt ∈ Y := by
      intro n
      induction n with
      | zero => intro u _ hu; exact hu
      | succ n ih => intro u hu hu'; rw [Function.iterate_succ_apply]; exact ih _ (hR u hu) ((R_pt cs χ hM Y hu).2 hu')
    refine h3 _ _ (F44.Vert.act_mem_verts cs χ p.2 h1) ?_
    rw [← hp]; exact ⟨v.pt, h2, rfl⟩
  have hi : Set.InjOn (ROTCM.rowT χ (nj cs χ p.1, p.2)) (verts (ROTCM.cpfOn cs χ Y) : Set (CPFVtx B)) := by
    intro u hu v hv huv
    have hu' := ((mem_vertsOn cs χ Y u).1 hu).1
    have hv' := ((mem_vertsOn cs χ Y v).1 hv).1
    have : rwP χ p ⟨u, hu'⟩ = rwP χ p ⟨v, hv'⟩ := Subtype.ext (by rw [rw_val cs χ hM, rw_val cs χ hM]; exact huv)
    exact congrArg Subtype.val ((rwP χ p).injective this)
  exact ⟨hm, hi, Finset.surjOn_of_injOn_of_card_le _ hm hi le_rfl⟩

include hM in
theorem isRes_iff {Y : Submodule ℝ (B →₀ ℝ)} {p : ℤ × W} {θ : Equiv.Perm (VS (ROTCM.cpfOn cs χ Y))} : IsRes χ Y p θ ↔ ∀ v, (θ v).1 = ROTCM.rowT χ (nj cs χ p.1, p.2) v.1 := by
  constructor
  · intro h v
    have h1 := ((mem_vertsOn cs χ Y v.1).1 v.2).1
    rw [h v ⟨v.1, h1⟩ rfl, rw_val cs χ hM]
  · intro h v u e
    rw [h v, rw_val cs χ hM, e]

include hM in
theorem res_exists {Y : Submodule ℝ (B →₀ ℝ)} {p : ℤ × W} (hp : Y.map (ρ p.2) = Y) : ∃! θ, IsRes χ Y p θ := by
  refine ⟨permOf _ (ROTCM.rowT χ (nj cs χ p.1, p.2)), (isRes_iff cs χ hM).2 (permOf_apply (row_on cs χ hM hp)), fun θ hθ => Equiv.ext fun v => Subtype.ext ?_⟩
  rw [(isRes_iff cs χ hM).1 hθ, permOf_apply (row_on cs χ hM hp)]

include hM in
theorem res_aut {Y : Submodule ℝ (B →₀ ℝ)} {p : ℤ × W} (hp : Y.map (ρ p.2) = Y) {θ : Equiv.Perm (VS (ROTCM.cpfOn cs χ Y))} (hθ : IsRes χ Y p θ) : IsAutP (ROTCM.cpfOn cs χ Y) θ := by
  classical
  have hb := row_on cs χ hM hp
  refine isAutP_of (f := ROTCM.rowT χ (nj cs χ p.1, p.2)) ⟨hb, fun A hA => ?_⟩ ((isRes_iff cs χ hM).1 hθ)
  have hon : ∀ A : Finset (CPFVtx B), A ⊆ verts (ROTCM.cpfOn cs χ Y) → (A ∈ ROTCM.cpfOn cs χ Y ↔ A ∈ cpf cs χ) := fun A hA => by
    unfold ROTCM.cpfOn
    rw [Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, fun v hv => ((mem_vertsOn cs χ Y v).1 (hA hv)).2⟩⟩
  have hA' : A.image (ROTCM.rowT χ (nj cs χ p.1, p.2)) ⊆ verts (ROTCM.cpfOn cs χ Y) := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx; exact hb.mapsTo (hA hu)
  rw [hon A hA, hon _ hA']
  let s : Finset (VS (cpf cs χ)) := A.attach.map ⟨fun a => ⟨a.1, ((mem_vertsOn cs χ Y a.1).1 (hA a.2)).1⟩, fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
  have h1 : s.image Subtype.val = A := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hu; exact a.2
    · intro hx; exact ⟨⟨x, ((mem_vertsOn cs χ Y x).1 (hA hx)).1⟩, Finset.mem_map.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  have h2 : s.image (fun v => (rwP χ p v).1) = A.image (ROTCM.rowT χ (nj cs χ p.1, p.2)) := by
    refine Eq.trans ?_ (congrArg (Finset.image (ROTCM.rowT χ (nj cs χ p.1, p.2))) h1)
    rw [Finset.image_image]
    congr 1
    exact funext fun v => rw_val cs χ hM p v
  have := rw_aut cs χ hM p s
  rwa [h1, h2] at this

theorem exp_nj (j : ℤ) : Complex.exp (((2 * Real.pi * (nj cs χ j : ℝ) / ((χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) * Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ)) / ((χ.order : ℂ) + 2)) = 1 := by
  have h0 : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (χ.order : ℝ) + 2).ne'
  rw [← Complex.exp_add]
  refine Complex.exp_eq_one_iff.2 ⟨-(j / ((χ.order : ℤ) + 2)), ?_⟩
  have h1 : ((nj cs χ j : ℕ) : ℂ) = (j : ℂ) - ((χ.order : ℂ) + 2) * ((j / ((χ.order : ℤ) + 2) : ℤ) : ℂ) := by
    have := nj_spec cs χ j
    rw [Int.emod_def] at this
    have h := congrArg (fun z : ℤ => (z : ℂ)) this
    push_cast at h
    exact h
  push_cast
  rw [h1]
  push_cast
  field_simp
  ring

theorem eig_iff (hM : IsIrreducible M) (p : ℤ × W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : ROTCM.rowL χ (nj cs χ p.1, p.2) z = z ↔
    cx _ z ∈ Module.End.eigenspace ((ρ p.2).baseChange ℂ) (Complex.exp (-(2 * Real.pi * Complex.I * (p.1 : ℂ)) / ((χ.order : ℂ) + 2))) := by
  have e1 : cx _ (ROTCM.rowL χ (nj cs χ p.1, p.2) z) = Complex.exp (((2 * Real.pi * (nj cs χ p.1 : ℝ) / ((χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) • ((ρ p.2).baseChange ℂ) (cx _ z) := by
    rw [cx_map, ← cx_smul]; rfl
  have e2 := exp_nj cs χ p.1
  rw [Module.End.mem_eigenspace_iff, ← cx_inj.eq_iff, e1]
  constructor
  · intro h
    have h' := congrArg (fun q => Complex.exp (-(2 * Real.pi * Complex.I * (p.1 : ℂ)) / ((χ.order : ℂ) + 2)) • q) h
    rw [smul_smul, mul_comm, e2, one_smul] at h'
    exact h'
  · intro h
    rw [h, smul_smul, e2, one_smul]

include hM in
theorem l71 : L71 χ := by
  intro D Y hD hY H hH
  let Q : F18.CoxFactor := @F18.CoxFactor.mk B _ _ M W _ _ cs χ hM
  let H' : Set (ℕ × W) := (fun p : ℤ × W => (nj cs χ p.1, p.2)) '' H
  have h1 := ROTCM.unitProof_ROTCM.2 Q D H'
  have hE : OrbG (ROTCM.cpfOn cs χ Y) (ThetaH χ Y H) = ROTCM.orbitS (ROTCM.cpfOn cs χ Y) (ROTCM.rowT χ '' H') := by
    refine OrbG_eq (cpfOn_complex cs χ Y) _ _ (inv_gen (cpfOn_complex cs χ Y) ?_ ?_)
    · rintro θ ⟨p, hp, hθ⟩
      exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, (isRes_iff cs χ hM).1 hθ⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨θ, hθ, -⟩ := res_exists cs χ hM (hH p hp)
      exact ⟨θ, ⟨p, hp, hθ⟩, (isRes_iff cs χ hM).1 hθ⟩
  have hdim := cx_dim (eigE χ Y H) (Y.prod Y ⊓ ROTCM.rowFix χ H') (fun z => by
    unfold eigE
    rw [Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_prod, cx_mem]
    refine and_congr_right fun _ => ?_
    rw [ROTCM.mem_rowFix Q H' z]
    simp only [Submodule.mem_iInf]
    constructor
    · intro h p hp; exact (eig_iff cs χ hM p z).1 (h _ ⟨p, hp, rfl⟩)
    · rintro h _ ⟨p, hp, rfl⟩; exact (eig_iff cs χ hM p z).2 (h p hp))
  refine ⟨fun p hp => res_exists cs χ hM (hH p hp), fun θ hθ => ?_, ?_⟩
  · have : ThetaH χ Y H ≤ autG (ROTCM.cpfOn cs χ Y) := (Subgroup.closure_le _).2 fun θ ⟨p, hp, hθ⟩ => res_aut cs χ hM (hH p hp) hθ
    exact this hθ
  · rw [hE]
    subst hY
    refine ⟨h1.1, ?_, h1.2.1⟩
    have h2 : 2 * (dim (ROTCM.orbitS (ROTCM.cpfOn cs χ (ROTCM.fixSet cs D)) (ROTCM.rowT χ '' H')) + 1) = (Module.finrank ℝ ↥((ROTCM.fixSet cs D).prod (ROTCM.fixSet cs D) ⊓ ROTCM.rowFix χ H') : ℤ) := h1.2.2
    rw [hdim] at h2
    push_cast at h2
    linarith

theorem semis (w : W) : Module.End.IsFinitelySemisimple ((ρ w).baseChange ℂ) := by
  have hn : orderOf w ≠ 0 := (orderOf_pos w).ne'
  refine Module.End.IsSemisimple.isFinitelySemisimple (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := (Polynomial.X ^ orderOf w - 1 : Polynomial ℂ)) ?_ ?_)
  · exact (Polynomial.X_pow_sub_one_separable_iff.2 (by exact_mod_cast hn)).squarefree
  · have h1 : ((ρ w).baseChange ℂ) ^ orderOf w = 1 := by
      have : (ρ w) ^ orderOf w = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
      have e : ∀ n : ℕ, ((ρ w).baseChange ℂ) ^ n = ((ρ w) ^ n).baseChange ℂ := fun n => by
        induction n with
        | zero => rw [pow_zero, pow_zero]; exact (LinearMap.baseChange_id).symm
        | succ n ih => rw [pow_succ, pow_succ, ih]; exact (LinearMap.baseChange_comp _ _).symm
      rw [e, this]; exact LinearMap.baseChange_id
    rw [map_sub, map_pow, Polynomial.aeval_X, h1, map_one, sub_self]

include hM in
theorem lD : LD χ := by
  intro w j
  refine ⟨rw_aut cs χ hM (j, w), fun s hs => ?_⟩
  have hs' : s = Module.finrank ℂ (Module.End.eigenspace ((ρ w).baseChange ℂ) (Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ)) / ((χ.order : ℂ) + 2)))) := by
    rw [hs, ← LinearMap.finrank_maxGenEigenspace_eq, (semis cs w).maxGenEigenspace_eq_eigenspace]
  refine ⟨hs', ?_⟩
  let Q : F18.CoxFactor := @F18.CoxFactor.mk B _ _ M W _ _ cs χ hM
  have h1 := ROTCM.unitProof_ROTCM.1 Q (nj cs χ j) w
  have hc := F16.CpfApi.cpf_isComplex cs χ
  have hE : OrbG (cpf cs χ) (Subgroup.zpowers (rwP χ (j, w))) = orbitC (cpf cs χ) (ROTCM.rowT χ (nj cs χ j, w)) := by
    rw [← ROTCM.orbitS_singleton, Subgroup.zpowers_eq_closure]
    refine OrbG_eq hc _ _ (inv_gen hc ?_ ?_)
    · rintro θ hθ
      obtain rfl := Set.mem_singleton_iff.1 hθ
      exact ⟨_, rfl, rw_val cs χ hM (j, w)⟩
    · rintro T hT
      obtain rfl := Set.mem_singleton_iff.1 hT
      exact ⟨_, rfl, rw_val cs χ hM (j, w)⟩
  have hdim := cx_dim (Module.End.eigenspace ((ρ w).baseChange ℂ) (Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ)) / ((χ.order : ℂ) + 2)))) (ROTCM.rowFix χ {(nj cs χ j, w)}) (fun z => by
    rw [ROTCM.mem_rowFix Q _ z]
    simp only [Set.mem_singleton_iff, forall_eq]
    exact eig_iff cs χ hM (j, w) z)
  rw [hE]
  refine ⟨h1.1, ?_, h1.2.1⟩
  have h2 : 2 * (dim (orbitC (cpf cs χ) (ROTCM.rowT χ (nj cs χ j, w))) + 1) = (Module.finrank ℝ (ROTCM.rowFix χ {(nj cs χ j, w)}) : ℤ) := h1.2.2
  rw [hdim, ← hs'] at h2
  push_cast at h2
  linarith

end Rot

/-! Proof part 6 of 9 -/

section Comps

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

noncomputable def blockC : L85Cyc.Blocks cs χ :=
  { A := Comp M, J := fun _ => Unit, Q := facC cs χ, e := fun a _ b => (b : {b // InC M a b}).1, mat := fun a _ i i' => rfl, col := fun a _ i => rfl,
    inj := by
      rintro a ⟨⟩ ⟨b, hb⟩ a' ⟨⟩ ⟨b', hb'⟩ (rfl : b = b')
      obtain rfl : a = a' := hb.symm.trans hb'
      rfl
    cross := by
      rintro a ⟨⟩ ⟨b, hb⟩ a' ⟨⟩ ⟨b', hb'⟩ hne
      refine splitC a b b' hb fun h => hne ?_
      obtain rfl : a' = a := hb'.symm.trans h
      rfl
    cov := fun b => ⟨(coxeterGraph M).connectedComponentMk b, (), ⟨b, rfl⟩, rfl⟩ }

theorem joinC : (∀ v, v ∈ verts (cpf cs χ) ↔ ∃ k, ∃ x ∈ verts (cpf (facC cs χ k).cs (facC cs χ k).chi), embC cs χ k x = v) ∧
    (∀ k, ∀ x ∈ verts (cpf (facC cs χ k).cs (facC cs χ k).chi), ∀ k', ∀ x' ∈ verts (cpf (facC cs χ k').cs (facC cs χ k').chi), embC cs χ k x = embC cs χ k' x' →
      (⟨k, x⟩ : Σ k, CPFVtx (facC cs χ k).B) = ⟨k', x'⟩) ∧
    ∀ (s : Finset (CPFVtx B)) (t : ∀ k, Finset (CPFVtx (facC cs χ k).B)), (∀ k, t k ⊆ verts (cpf (facC cs χ k).cs (facC cs χ k).chi)) →
      (∀ v, v ∈ s ↔ ∃ k, ∃ x ∈ t k, embC cs χ k x = v) → (s ∈ cpf cs χ ↔ ∀ k, t k ∈ cpf (facC cs χ k).cs (facC cs χ k).chi) := by
  obtain ⟨h1, h2, h3, h4⟩ := HXL85CYC.data (blockC cs χ)
  refine ⟨fun v => ⟨fun hv => ?_, ?_⟩, fun k x hx k' x' hx' h => ?_, fun s t ht hs => ?_⟩
  · obtain ⟨⟨k, ⟨⟩⟩, x, hx, h⟩ := h2 v hv
    exact ⟨k, x, hx, h⟩
  · rintro ⟨k, x, hx, rfl⟩
    exact h1 ⟨k, ()⟩ x hx
  · have h5 := h3 ⟨k, ()⟩ x hx ⟨k', ()⟩ x' hx' h
    exact congrArg (fun z : (Σ i : HXL85CYC.Cmp (blockC cs χ), CPFVtx ((blockC cs χ).Q i.1).B) => (⟨z.1.1, z.2⟩ : Σ k, CPFVtx (facC cs χ k).B)) h5
  · refine (h4 s (fun i => t i.1) (fun i => ht i.1) fun v => (hs v).trans ⟨?_, ?_⟩).trans ⟨fun h k => h ⟨k, ()⟩, fun h i => h i.1⟩
    · rintro ⟨k, x, hx, h⟩; exact ⟨⟨k, ()⟩, x, hx, h⟩
    · rintro ⟨⟨k, ⟨⟩⟩, x, hx, h⟩; exact ⟨k, x, hx, h⟩

theorem prodC : ∃ e : W ≃* (∀ k : Comp M, (facC cs χ k).G), ∀ (k : Comp M) (b : {b // InC M k b}), e (cs.simple b.1) = Pi.mulSingle k ((facC cs χ k).cs.simple b) := by
  classical
  let Ψ : W →* (∀ k : Comp M, (facC cs χ k).G) := Pi.monoidHom fun k => HXBRGAux.psi cs (splitC k)
  have hs : ∀ (k : Comp M) (b : {b // InC M k b}), Ψ (cs.simple b.1) = Pi.mulSingle k ((facC cs χ k).cs.simple b) := by
    intro k b
    funext l
    show HXBRGAux.psi cs (splitC l) (cs.simple b.1) = _
    rw [HXBRGAux.psi_simple]
    by_cases h : l = k
    · subst h
      rw [Pi.mulSingle_eq_same]
      unfold HXBRGAux.fC
      rw [dif_pos b.2]; rfl
    · rw [Pi.mulSingle_eq_of_ne h]
      unfold HXBRGAux.fC
      rw [dif_neg fun h' => h (h'.symm.trans b.2)]; rfl
  refine ⟨MulEquiv.ofBijective Ψ ⟨?_, ?_⟩, hs⟩
  · rw [injective_iff_map_eq_one]
    intro w hw
    refine F16.Glue.geometricRepresentation_injective cs ?_
    rw [map_one]
    refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
    have h1 := HXBRGAux.grep_emb cs (splitC ((coxeterGraph M).connectedComponentMk b)) w (Finsupp.single ⟨b, rfl⟩ 1)
    have h2 : HXBRGAux.psi cs (splitC ((coxeterGraph M).connectedComponentMk b)) w = 1 := congrFun hw _
    rw [h2, map_one, HXBRGAux.emb_single] at h1
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    refine h1.trans ?_
    show HXBRGAux.emb _ (Finsupp.single _ 1) = _
    rw [HXBRGAux.emb_single]; rfl
  · intro y
    have : y ∈ Ψ.range := by
      refine Subgroup.pi_mem_of_mulSingle_mem y fun k => ?_
      have e : Ψ.comp (HXBRGAux.iota cs : (HXBRGAux.restr M (InC M k)).Group →* W) = MonoidHom.mulSingle (fun k : Comp M => (facC cs χ k).G) k := by
        refine (HXBRGAux.restr M (InC M k)).toCoxeterSystem.ext_simple fun i => ?_
        rw [MonoidHom.comp_apply, CoxeterMatrix.toCoxeterSystem_simple, HXBRGAux.iota_simple, hs]; rfl
      exact ⟨HXBRGAux.iota cs (y k), DFunLike.congr_fun e (y k)⟩
    exact this

/-- an element of the group `⟨R, S_1⟩` is a composite of the vertex maps `R` and `S_1` -/
theorem dih_word (Q : F18.CoxFactor) {F : Equiv.Perm (VS (cpf Q.cs Q.chi))} (hF : F ∈ dihG Q) :
    ∃ F' ∈ Submonoid.closure ({(Rx Q.chi : Function.End (CPFVtx Q.B)), Sx Q.chi} : Set (Function.End (CPFVtx Q.B))), ∀ v, (F v).1 = F' v.1 := by
  obtain ⟨hA, hB, hC, hD⟩ := FANRS.unitProof_FANRS Q.B Q.G Q.M Q.cs Q.irr Q.chi
  have hR : ∀ v : VS (cpf Q.cs Q.chi), (permOf (cpf Q.cs Q.chi) (Rx Q.chi) v).1 = Rx Q.chi v.1 := permOf_apply hB.1.1
  have hS : ∀ v : VS (cpf Q.cs Q.chi), (permOf (cpf Q.cs Q.chi) (Sx Q.chi) v).1 = Sx Q.chi v.1 := permOf_apply hB.2.1.1
  have mR : (Rx Q.chi : Function.End (CPFVtx Q.B)) ∈ Submonoid.closure ({(Rx Q.chi : Function.End (CPFVtx Q.B)), Sx Q.chi} : Set (Function.End (CPFVtx Q.B))) := Submonoid.subset_closure (Or.inl rfl)
  have mS : (Sx Q.chi : Function.End (CPFVtx Q.B)) ∈ Submonoid.closure ({(Rx Q.chi : Function.End (CPFVtx Q.B)), Sx Q.chi} : Set (Function.End (CPFVtx Q.B))) := Submonoid.subset_closure (Or.inr rfl)
  have hpow : ∀ (n : ℕ) (v : VS (cpf Q.cs Q.chi)), ((permOf (cpf Q.cs Q.chi) (Rx Q.chi) ^ n) v).1 = (Rx Q.chi)^[n] v.1 := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [pow_succ, Function.iterate_succ_apply, Equiv.Perm.mul_apply, ih, hR]
  have mP : ∀ n : ℕ, ((Rx Q.chi)^[n] : Function.End (CPFVtx Q.B)) ∈ Submonoid.closure ({(Rx Q.chi : Function.End (CPFVtx Q.B)), Sx Q.chi} : Set (Function.End (CPFVtx Q.B))) := by
    intro n
    induction n with
    | zero => exact one_mem _
    | succ n ih => exact mul_mem ih mR
  have h1 : F ∈ (dihG Q).toSubmonoid := hF
  unfold dihG at h1
  rw [Subgroup.closure_toSubmonoid] at h1
  induction h1 using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, fun v => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', mx, ex⟩ := hx (by
      have : x ∈ (Subgroup.closure ({permOf (cpf Q.cs Q.chi) (Rx Q.chi), permOf (cpf Q.cs Q.chi) (Sx Q.chi)} : Set _)).toSubmonoid := by rw [Subgroup.closure_toSubmonoid]; assumption
      exact this)
    obtain ⟨y', my, ey⟩ := hy (by
      have : y ∈ (Subgroup.closure ({permOf (cpf Q.cs Q.chi) (Rx Q.chi), permOf (cpf Q.cs Q.chi) (Sx Q.chi)} : Set _)).toSubmonoid := by rw [Subgroup.closure_toSubmonoid]; assumption
      exact this)
    exact ⟨x' * y', mul_mem mx my, fun v => by rw [Equiv.Perm.mul_apply, ex, ey]; rfl⟩
  | mem x hx =>
    rcases hx with (rfl | hx) | hx
    · exact ⟨_, mR, hR⟩
    · obtain rfl := Set.mem_singleton_iff.1 hx
      exact ⟨_, mS, hS⟩
    · rcases hx with hx | hx
      · have hx' : x = permOf (cpf Q.cs Q.chi) (Rx Q.chi) ^ (Q.chi.order + 1) := by
          have h3 : permOf (cpf Q.cs Q.chi) (Rx Q.chi) ^ (Q.chi.order + 2) = 1 := Equiv.ext fun v => Subtype.ext (by
            rw [hpow]; exact (hD v.1 v.2).2.2.2.2)
          have : x = (permOf (cpf Q.cs Q.chi) (Rx Q.chi))⁻¹ := by rw [← hx, inv_inv]
          rw [this, inv_eq_iff_mul_eq_one, ← pow_succ']; exact h3
        exact ⟨_, mP (Q.chi.order + 1), fun v => by rw [hx', hpow]⟩
      · have hx' : x = permOf (cpf Q.cs Q.chi) (Sx Q.chi) := by
          have : x = (permOf (cpf Q.cs Q.chi) (Sx Q.chi))⁻¹ := by rw [← Set.mem_singleton_iff.1 hx, inv_inv]
          rw [this, inv_eq_iff_mul_eq_one]
          exact Equiv.ext fun v => Subtype.ext (by rw [Equiv.Perm.mul_apply, hS, hS]; exact (hD v.1 v.2).1)
        exact ⟨_, mS, fun v => by rw [hx', hS]⟩

theorem l73 : L73 cs χ := by
  classical
  refine ⟨prodC cs χ, joinC cs χ, fun T π hT hmap hrow => ?_⟩
  have hc := F16.CpfApi.cpf_isComplex cs χ
  let D := blockC cs χ
  let T0 : CPFVtx B → CPFVtx B := fun v => if h : v ∈ verts (cpf cs χ) then (T ⟨v, h⟩).1 else v
  have hT0 : ∀ v : VS (cpf cs χ), (T v).1 = T0 v.1 := fun v => by
    show _ = dite _ _ _
    rw [dif_pos v.2]
  have hT0n : ∀ (n : ℕ) (v : VS (cpf cs χ)), ((T ^ n) v).1 = T0^[n] v.1 := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [pow_succ, Function.iterate_succ_apply, Equiv.Perm.mul_apply, ih, hT0]
  let π' : Equiv.Perm (Σ a, D.J a) :=
    { toFun := fun i => ⟨π i.1, ()⟩, invFun := fun i => ⟨π.symm i.1, ()⟩, left_inv := fun ⟨a, u⟩ => by
        exact congrArg (fun z : Comp M => (⟨z, ()⟩ : Σ a, D.J a)) (π.symm_apply_apply a), right_inv := fun ⟨a, u⟩ => by
        exact congrArg (fun z : Comp M => (⟨z, ()⟩ : Σ a, D.J a)) (π.apply_symm_apply a) }
  have hπ' : ∀ (n : ℕ) (a : Comp M), (π' ^ n) ⟨a, ()⟩ = ⟨(π ^ n) a, ()⟩ := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih]; rfl
  have hper : ∀ a : Comp M, Function.minimalPeriod π' ⟨a, ()⟩ = Function.minimalPeriod π a := fun a => by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, hπ']
    constructor
    · intro h; exact congrArg Sigma.fst h
    · intro h; rw [h]
  have hE : OrbG (cpf cs χ) (Subgroup.zpowers T) = orbitC (cpf cs χ) T0 := by
    rw [← ROTCM.orbitS_singleton, Subgroup.zpowers_eq_closure]
    refine OrbG_eq hc _ _ (inv_gen hc ?_ ?_)
    · rintro θ hθ
      obtain rfl := Set.mem_singleton_iff.1 hθ
      exact ⟨_, rfl, hT0⟩
    · rintro S hS
      obtain rfl := Set.mem_singleton_iff.1 hS
      exact ⟨_, rfl, hT0⟩
  rw [hE]
  have vemb : ∀ k, ∀ x ∈ verts (cpf (facC cs χ k).cs (facC cs χ k).chi), embC cs χ k x ∈ verts (cpf cs χ) := by
    intro k x hx
    obtain ⟨j, rfl⟩ := π.surjective k
    have h1 := (Set.ext_iff.1 (hmap j) (embC cs χ (π j) x)).2 ⟨x, hx, rfl⟩
    obtain ⟨u, -, hu⟩ := h1
    rw [← hu]; exact (T u).2
  refine FANPERM.unitProof_FANPERM B W M cs χ D T0 π' ⟨fun v hv => ?_, fun v hv w hw h => ?_, fun v hv => ?_⟩ (fun s hs => ?_) (fun i v hv => ?_) fun i => ?_
  · show T0 v ∈ _
    rw [← hT0 ⟨v, hv⟩]; exact (T ⟨v, hv⟩).2
  · rw [← hT0 ⟨v, hv⟩, ← hT0 ⟨w, hw⟩] at h
    exact congrArg Subtype.val (T.injective (Subtype.ext h))
  · exact ⟨(T.symm ⟨v, hv⟩).1, (T.symm ⟨v, hv⟩).2, by rw [← hT0, T.apply_symm_apply]⟩
  · let t : Finset (VS (cpf cs χ)) := s.attach.map ⟨fun a => ⟨a.1, hs a.2⟩, fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
    have h1 : t.image Subtype.val = s := by
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩; obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hu; exact a.2
      · intro hx; exact ⟨⟨x, hs hx⟩, Finset.mem_map.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
    have h2 : t.image (fun v => (T v).1) = s.image T0 := by
      refine Eq.trans ?_ (congrArg (Finset.image T0) h1)
      rw [Finset.image_image]
      congr 1
      exact funext hT0
    have := hT t
    rwa [h1, h2] at this
  · obtain ⟨a, ⟨⟩⟩ := i
    have hv' := vemb a v hv
    have h1 := (Set.ext_iff.1 (hmap a) (T ⟨embC cs χ a v, hv'⟩).1).1 ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨x, hx, h2⟩ := h1
    rw [hT0] at h2
    exact ⟨x, hx, h2⟩
  · obtain ⟨a, ⟨⟩⟩ := i
    obtain ⟨k, hk, F, hF, g, h⟩ := hrow a
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (π ^ m) a = k := by
      obtain ⟨z, hz⟩ := hk
      refine ⟨(z % (orderOf π : ℤ)).toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (orderOf_pos π).ne')), zpow_mod_orderOf, hz]
    have e : (π' ^ m) (⟨a, ()⟩ : Σ a, D.J a) = ⟨k, ()⟩ := (hπ' m a).trans (congrArg (fun z : Comp M => (⟨z, ()⟩ : Σ a, D.J a)) hm)
    have hp : Function.minimalPeriod π k = Function.minimalPeriod π a := by
      rw [← hm, Equiv.Perm.coe_pow]
      exact Function.minimalPeriod_apply_iterate (π.injective.mem_periodicPts a) m
    let P : (Σ a, D.J a) → Prop := fun j => ∃ F ∈ Submonoid.closure ({(Rx (D.Q j.1).chi : Function.End (CPFVtx (D.Q j.1).B)), Sx (D.Q j.1).chi} : Set (Function.End (CPFVtx (D.Q j.1).B))),
      ∃ u : (D.Q j.1).G, ∀ v ∈ verts (cpf (D.Q j.1).cs (D.Q j.1).chi), T0^[Function.minimalPeriod π' ⟨a, ()⟩] (D.emb j.1 j.2 v) = D.emb j.1 j.2 (F (act (D.Q j.1).cs u v))
    obtain ⟨F', hF', hv⟩ := dih_word (facC cs χ k) hF
    have hP : P ⟨k, ()⟩ := by
      refine ⟨F', hF', g, fun v hv0 => ?_⟩
      have h1 := h ⟨v, hv0⟩ ⟨embC cs χ k v, vemb k v hv0⟩ rfl
      rw [hT0n, hv, permOf_apply (act_bij (facC cs χ k).cs (facC cs χ k).chi g).1] at h1
      have h3 : Function.minimalPeriod π' ⟨a, ()⟩ = Function.minimalPeriod π k := (hper a).trans hp.symm
      exact (congrArg (fun n => T0^[n] (embC cs χ k v)) h3).trans h1
    exact ⟨m, (congrArg P e).mpr hP⟩

end Comps

/-! Proof part 7 of 9 -/

section Fan

variable {U : Type} [AddCommGroup U] [Module ℝ U]

variable {ι : Type} [LinearOrder ι] {ρ : ι → U} {Φ : Finset (Finset ι)}

theorem coneOf_iff {z : U} {c : Finset ι} : z ∈ coneOf ρ c ↔ ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ z = ∑ a ∈ c, l a • ρ a := Iff.rfl

theorem ray_mem {c : Finset ι} {a : ι} (ha : a ∈ c) : ρ a ∈ coneOf ρ c := by
  refine ⟨fun b => if b = a then 1 else 0, fun b _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ha]

theorem vtx_of (hF : IsCompleteFan ⊤ ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {a : ι} (ha : a ∈ c) : {a} ∈ Φ := hF.1.2 c hc _ (Finset.singleton_subset_iff.2 ha)

theorem ind (hF : IsCompleteFan ⊤ ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {l l' : ι → ℝ} (h : ∑ a ∈ c, l a • ρ a = ∑ a ∈ c, l' a • ρ a) {a : ι} (ha : a ∈ c) : l a = l' a :=
  ROTCM.eq_of (hF.2.2.1 c hc) h ha

/-- a ray that lies in a cone is a ray of the cone -/
theorem ray_in (hF : IsCompleteFan ⊤ ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {a : ι} (ha : {a} ∈ Φ) (h : ρ a ∈ coneOf ρ c) : a ∈ c := by
  by_contra hac
  have h1 : ρ a ∈ coneOf ρ {a} ∩ coneOf ρ c := ⟨ray_mem (Finset.mem_singleton_self a), h⟩
  rw [hF.2.2.2.1 _ ha _ hc, Finset.singleton_inter_of_notMem hac] at h1
  obtain ⟨l, -, h2⟩ := h1
  rw [Finset.sum_empty] at h2
  have := (hF.2.2.1 _ ha).ne_zero ⟨a, Finset.mem_singleton_self a⟩
  exact this h2

variable {f : U → ℝ} (hF : IsCompleteFan ⊤ ρ Φ) (hlin : ∀ c ∈ Φ, ∃ L : U →ₗ[ℝ] ℝ, ∀ z ∈ coneOf ρ c, f z = L z) (hsub : ∀ z z', f (z + z') ≤ f z + f z')
  (hstr : ∀ z z', f (z + z') = f z + f z' → ∃ c ∈ Φ, z ∈ coneOf ρ c ∧ z' ∈ coneOf ρ c) (h1 : ∀ a, {a} ∈ Φ → f (ρ a) = 1)

include hF hlin h1 in
/-- on a cone, `f` is the sum of the coordinates -/
theorem f_sum {c : Finset ι} (hc : c ∈ Φ) {l : ι → ℝ} (hl : ∀ a ∈ c, 0 ≤ l a) : f (∑ a ∈ c, l a • ρ a) = ∑ a ∈ c, l a := by
  obtain ⟨L, hL⟩ := hlin c hc
  rw [hL _ ⟨l, hl, rfl⟩, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_smul, ← hL _ (ray_mem ha), h1 a (vtx_of hF hc ha), smul_eq_mul, mul_one]

include hF hlin h1 in
theorem f_pos (z : U) : 0 ≤ f z := by
  obtain ⟨c, hc, l, hl, rfl⟩ := hF.2.2.2.2 z trivial
  rw [f_sum hF hlin h1 hc hl]; exact Finset.sum_nonneg hl

include hF hlin h1 in
theorem f_smul (z : U) {t : ℝ} (ht : 0 ≤ t) : f (t • z) = t * f z := by
  obtain ⟨c, hc, l, hl, rfl⟩ := hF.2.2.2.2 z trivial
  rw [f_sum hF hlin h1 hc hl, Finset.smul_sum]
  simp only [smul_smul]
  rw [f_sum hF hlin h1 hc fun a ha => mul_nonneg ht (hl a ha), Finset.mul_sum]

include hF hlin hsub h1 in
/-- a linear form that is at most one on `{f ≤ 1}` is at most `f` -/
theorem le_f {L : U →ₗ[ℝ] ℝ} (hL : ∀ p, f p ≤ 1 → L p ≤ 1) (z : U) : L z ≤ f z := by
  have h0 := f_pos hF hlin h1 z
  rcases h0.lt_or_eq with h | h
  · have := hL ((f z)⁻¹ • z) (by rw [f_smul hF hlin h1 z (inv_nonneg.2 h0), inv_mul_cancel₀ h.ne'])
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ h, mul_one] at this
    exact this
  · by_contra hlt
    push Not at hlt
    have hpos : 0 < L z := by rw [← h] at hlt; exact hlt
    have := hL ((2 / L z) • z) (by rw [f_smul hF hlin h1 z (by positivity), ← h, mul_zero]; norm_num)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    norm_num at this

include hF hlin hsub hstr h1 in
/-- the rays on which a supporting form is one are the rays of a cone of the fan -/
theorem supp_face {L : U →ₗ[ℝ] ℝ} (hL : ∀ z, L z ≤ f z) {S : Finset ι} (hS : ∀ a ∈ S, {a} ∈ Φ ∧ L (ρ a) = 1) : S ∈ Φ := by
  classical
  let z := ∑ a ∈ S, ρ a
  have hsum : ∀ T : Finset ι, T ⊆ S → f (∑ a ∈ T, ρ a) ≤ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have := f_smul hF hlin h1 0 le_rfl
      rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero]
      rw [zero_mul, smul_zero] at this; exact this.le
    | insert a T ha ih =>
      intro hT
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have h2 := hsub (ρ a) (∑ a ∈ T, ρ a)
      have h3 := h1 a (hS a (hT (Finset.mem_insert_self a T))).1
      have h4 := ih fun x hx => hT (Finset.mem_insert_of_mem hx)
      push_cast; linarith
  have hLz : L z = S.card := by
    rw [map_sum, Finset.sum_congr rfl fun a ha => (hS a ha).2]; simp
  have hz : f z = S.card := le_antisymm (hsum S le_rfl) (hLz ▸ hL z)
  obtain ⟨c, hc, l, hl, e⟩ := hF.2.2.2.2 z trivial
  let c' := c.filter fun a => l a ≠ 0
  have hc' : c' ∈ Φ := hF.1.2 c hc _ (Finset.filter_subset _ _)
  have e' : z = ∑ a ∈ c', l a • ρ a := by
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : l a = 0
    · rw [h, zero_smul, ite_self]
    · rw [ite_eq_left h]
  refine hF.1.2 c' hc' _ fun a ha => ?_
  have h2 : f (∑ b ∈ S.erase a, ρ b) = S.card - 1 := by
    have h3 := hsum (S.erase a) (Finset.erase_subset _ _)
    have h4 := hsub (ρ a) (∑ b ∈ S.erase a, ρ b)
    rw [Finset.add_sum_erase S ρ ha, h1 a (hS a ha).1] at h4
    rw [Finset.card_erase_of_mem ha, Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one] at h3
    change f z ≤ _ at h4
    linarith
  obtain ⟨d, hd, k1, m, hm, k2⟩ := hstr (ρ a) (∑ b ∈ S.erase a, ρ b) (by
    rw [Finset.add_sum_erase S ρ ha, h1 a (hS a ha).1, h2]; change f z = _; linarith)
  have had := ray_in hF hd (hS a ha).1 k1
  have e2 : z = ∑ b ∈ d, (m b + if b = a then 1 else 0) • ρ b := by
    have : z = ρ a + ∑ b ∈ S.erase a, ρ b := (Finset.add_sum_erase S ρ ha).symm
    rw [this, k2]
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', had, ite_true]
    rw [add_comm]
  have hzd : z ∈ coneOf ρ c' ∩ coneOf ρ d := ⟨⟨l, fun b hb => hl b (Finset.mem_filter.1 hb).1, e'⟩, ⟨_, fun b hb => add_nonneg (hm b hb) (by split_ifs <;> norm_num), e2⟩⟩
  rw [hF.2.2.2.1 _ hc' _ hd] at hzd
  obtain ⟨p, hp, e3⟩ := hzd
  by_contra hac
  have e4 : z = ∑ b ∈ d, (if b ∈ c' then p b else 0) • ρ b := by
    rw [e3, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have := ind hF hd (e2.symm.trans e4) had
  rw [ite_eq_left rfl, ite_eq_right hac] at this
  have := hm a had
  linarith

include hF hlin hsub h1 in
/-- the cone over the face of `{f ≤ 1}` where a supporting form is one -/
theorem cone_face {L : U →ₗ[ℝ] ℝ} (hL : ∀ z, L z ≤ f z) {S : Finset ι} (hS : ∀ a, a ∈ S ↔ {a} ∈ Φ ∧ L (ρ a) = 1) (hSΦ : S ∈ Φ) :
    coneOver {p | f p ≤ 1 ∧ L p = 1} = coneOf ρ S := by
  classical
  ext z
  constructor
  · rintro (rfl | ⟨t, ht, p, ⟨hp1, hp2⟩, rfl⟩)
    · exact ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
    · obtain ⟨c, hc, l, hl, rfl⟩ := hF.2.2.2.2 p trivial
      rw [f_sum hF hlin h1 hc hl] at hp1
      rw [map_sum] at hp2
      have h2 : ∀ a ∈ c, l a * L (ρ a) ≤ l a := fun a ha => mul_le_of_le_one_right (hl a ha) ((hL _).trans (h1 a (vtx_of hF hc ha)).le)
      have h3 : ∀ a ∈ c, l a * L (ρ a) = l a := by
        have h4 : ∑ a ∈ c, (l a - l a * L (ρ a)) = 0 := by
          refine le_antisymm ?_ (Finset.sum_nonneg fun a ha => sub_nonneg.2 (h2 a ha))
          rw [Finset.sum_sub_distrib]
          have : ∑ a ∈ c, l a * L (ρ a) = 1 := by rw [← hp2]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
          rw [this]; linarith
        intro a ha
        have := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => sub_nonneg.2 (h2 a ha)).1 h4 a ha
        linarith
      refine ⟨fun a => if a ∈ c then t * l a else 0, fun a _ => by dsimp only; split_ifs with h; exacts [mul_nonneg ht (hl a h), le_rfl], ?_⟩
      rw [Finset.smul_sum]
      simp only [ite_smul, zero_smul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha => ?_
      split_ifs with h
      · rw [smul_smul]
      · have : l a = 0 := by
          by_contra h0
          refine h ((hS a).2 ⟨vtx_of hF hc ha, ?_⟩)
          have := h3 a ha
          exact mul_left_cancel₀ h0 (this.trans (mul_one _).symm)
        rw [this, zero_smul, smul_zero]
  · rintro ⟨l, hl, rfl⟩
    have h0 : 0 ≤ ∑ a ∈ S, l a := Finset.sum_nonneg hl
    rcases h0.lt_or_eq with h | h
    · right
      refine ⟨∑ a ∈ S, l a, h0, (∑ a ∈ S, l a)⁻¹ • ∑ a ∈ S, l a • ρ a, ⟨?_, ?_⟩, ?_⟩
      · rw [f_smul hF hlin h1 _ (inv_nonneg.2 h0), f_sum hF hlin h1 hSΦ hl, inv_mul_cancel₀ h.ne']
      · rw [map_smul, map_sum, Finset.sum_congr rfl fun a ha => show L (l a • ρ a) = l a by rw [map_smul, ((hS a).1 ha).2, smul_eq_mul, mul_one], smul_eq_mul, inv_mul_cancel₀ h.ne']
      · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    · left
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [(Finset.sum_eq_zero_iff_of_nonneg hl).1 h.symm a ha, zero_smul]

include hF hlin hsub hstr h1 in
/-- the cones of the fan are the cones over the proper faces of `{f ≤ 1}`, when each maximal cone has a supporting form -/
theorem face_fan (hmax : ∀ c ∈ Φ, ∃ c' ∈ Φ, c ⊆ c' ∧ ∃ L : U →ₗ[ℝ] ℝ, (∀ p, f p ≤ 1 → L p ≤ 1) ∧ coneOf ρ c' = {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ p, f p ≤ 1 ∧ L p = 1 ∧ z = t • p}) :
    {K | ∃ c ∈ Φ, K = coneOf ρ c} = {K | ∃ F, IsFaceP {z | f z ≤ 1} F ∧ F ≠ {z | f z ≤ 1} ∧ K = coneOver F} := by
  classical
  have hf0 : f 0 = 0 := by
    have := f_smul hF hlin h1 0 le_rfl
    rwa [zero_mul, smul_zero] at this
  let R : Finset ι := (Φ.biUnion id).filter fun a => {a} ∈ Φ
  have hR : ∀ a, a ∈ R ↔ {a} ∈ Φ := fun a => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨{a}, h, Finset.mem_singleton_self a⟩, h⟩⟩
  ext K
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨c', hc', hcc, L, hL, hK⟩ := hmax c hc
    have hLf := le_f hF hlin hsub h1 hL
    have hL1 : ∀ a ∈ c', L (ρ a) = 1 := by
      intro a ha
      have h2 := ray_mem (ρ := ρ) ha
      rw [hK] at h2
      obtain ⟨t, ht, p, hp1, hp2, e⟩ := h2
      have h3 := h1 a (vtx_of hF hc' ha)
      have h4 : f p = 1 := le_antisymm hp1 (hp2 ▸ hLf p)
      rw [e, f_smul hF hlin h1 p ht, h4, mul_one] at h3
      rw [e, h3, one_smul, hp2]
    have hL2 : ∀ a ∈ R, a ∉ c' → L (ρ a) < 1 := by
      intro a ha hac
      have ha' := (hR a).1 ha
      refine lt_of_le_of_ne ((hLf _).trans (h1 a ha').le) fun h => hac (ray_in hF hc' ha' ?_)
      rw [hK]; exact ⟨1, zero_le_one, ρ a, (h1 a ha').le, h, (one_smul _ _).symm⟩
    obtain ⟨N, hN⟩ : ∃ N : U →ₗ[ℝ] ℝ, ∀ a ∈ c', N (ρ a) = if a ∈ c then 0 else 1 := by
      have li := hF.2.2.1 c' hc'
      obtain ⟨N, hN⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr ℝ fun a : c' => (if (a : ι) ∈ c then (0:ℝ) else 1))
      refine ⟨N, fun a ha => ?_⟩
      have h2 := LinearMap.congr_fun hN (Module.Basis.span li ⟨a, ha⟩)
      rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h2
      exact h2
    obtain ⟨ε, hε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ R, a ∉ c' → L (ρ a) - ε * N (ρ a) < 1 := by
      have : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ a ∈ R, a ∉ c' → L (ρ a) - ε * N (ρ a) < 1 := by
        refine (Finset.eventually_all R).2 fun a ha => ?_
        by_cases hac : a ∈ c'
        · exact Filter.Eventually.of_forall fun _ h => absurd hac h
        · have hcont : Continuous fun ε : ℝ => L (ρ a) - ε * N (ρ a) := by fun_prop
          have h3 : ∀ᶠ ε : ℝ in nhds 0, L (ρ a) - ε * N (ρ a) < 1 := hcont.continuousAt.eventually_lt continuousAt_const (by rw [zero_mul, sub_zero]; exact hL2 a ha hac)
          exact (h3.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
      obtain ⟨ε, h2, h3⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨ε, h3, h2⟩
    let L' := L - ε • N
    have hL'v : ∀ a, L' (ρ a) = L (ρ a) - ε * N (ρ a) := fun a => rfl
    have hL'1 : ∀ a ∈ R, L' (ρ a) ≤ 1 ∧ (L' (ρ a) = 1 ↔ a ∈ c) := by
      intro a ha
      rw [hL'v]
      by_cases hac : a ∈ c'
      · rw [hL1 a hac, hN a hac]
        by_cases h : a ∈ c
        · rw [ite_eq_left h]; exact ⟨by linarith, fun _ => h, fun _ => by ring⟩
        · rw [ite_eq_right h]; exact ⟨by linarith, fun h' => by linarith, fun h' => absurd h' h⟩
      · have := hε1 a ha hac
        exact ⟨this.le, fun h => absurd h this.ne, fun h => absurd (hcc h) hac⟩
    have hL'f : ∀ z, L' z ≤ f z := by
      intro z
      obtain ⟨d, hd, l, hl, rfl⟩ := hF.2.2.2.2 z trivial
      rw [f_sum hF hlin h1 hd hl, map_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_le_of_le_one_right (hl a ha) (hL'1 a ((hR a).2 (vtx_of hF hd ha))).1
    refine ⟨{p | f p ≤ 1 ∧ L' p = 1}, ⟨L', 1, fun p hp => (hL'f p).trans hp, rfl⟩, fun h => ?_, ?_⟩
    · have h2 : (0 : U) ∈ {p | f p ≤ 1 ∧ L' p = 1} := by rw [h]; show f 0 ≤ 1; rw [hf0]; exact zero_le_one
      have := h2.2
      rw [map_zero] at this; exact zero_ne_one this
    · refine (cone_face hF hlin hsub h1 hL'f (fun a => ⟨fun ha => ?_, fun ha => ?_⟩) hc).symm
      · have h2 := vtx_of hF hc ha
        exact ⟨h2, (hL'1 a ((hR a).2 h2)).2.2 ha⟩
      · exact (hL'1 a ((hR a).2 ha.1)).2.1 ha.2
  · rintro ⟨F, ⟨L, c, hL, rfl⟩, hne, rfl⟩
    have hc0 : 0 ≤ c := by
      have := hL 0 (by show f 0 ≤ 1; rw [hf0]; exact zero_le_one)
      rwa [map_zero] at this
    rcases hc0.lt_or_eq with h | h
    · let L' := c⁻¹ • L
      have hL' : ∀ p, L' p = c⁻¹ * L p := fun p => rfl
      have e1 : ∀ p, L' p = 1 ↔ L p = c := fun p => by rw [hL', inv_mul_eq_iff_eq_mul₀ h.ne', mul_one]
      have hL'f := le_f hF hlin hsub h1 (L := L') fun p hp => by rw [hL', inv_mul_le_iff₀ h, mul_one]; exact hL p hp
      let S := R.filter fun a => L' (ρ a) = 1
      have hS : ∀ a, a ∈ S ↔ {a} ∈ Φ ∧ L' (ρ a) = 1 := fun a => by rw [Finset.mem_filter, hR]
      have hSΦ := supp_face hF hlin hsub hstr h1 hL'f fun a ha => (hS a).1 ha
      refine ⟨S, hSΦ, ?_⟩
      rw [← cone_face hF hlin hsub h1 hL'f hS hSΦ]
      congr 1
      ext p
      exact and_congr_right fun _ => (e1 p).symm
    · exfalso
      refine hne ?_
      subst h
      have h2 : ∀ z, L z ≤ 0 := by
        intro z
        have h0 := f_pos hF hlin h1 z
        have := hL ((f z + 1)⁻¹ • z) (by show f _ ≤ 1; rw [f_smul hF hlin h1 z (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith)
        rwa [map_smul, smul_eq_mul, inv_mul_le_iff₀ (by positivity), mul_zero] at this
      ext z
      refine ⟨fun hz => hz.1, fun hz => ⟨hz, le_antisymm (h2 z) ?_⟩⟩
      have := h2 (-z)
      rw [map_neg] at this; linarith

end Fan

section Dih

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem in_verts {V' : Type} [LinearOrder V'] {Δ : Finset (Finset V')} (hΔ : IsComplex Δ) {s : Finset V'} (hs : s ∈ Δ) {v : V'} (hv : v ∈ s) : v ∈ verts Δ := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨s, hs, hv⟩, hΔ.2 s hs _ (Finset.singleton_subset_iff.2 hv)⟩

theorem xi_vtx {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {v : XiVtx B} (h : {v} ∈ Xi cs χ ω k) :
    v.vtx ∈ verts (cpf cs χ) := by
  classical
  obtain ⟨c, hc, h2⟩ := Finset.mem_biUnion.1 h
  have hv := Finset.singleton_subset_iff.1 (Finset.mem_powerset.1 h2)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
  have hp1 := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
  rcases Finset.mem_union.1 hv with h3 | h3
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h3
    exact in_verts (F16.CpfApi.cpf_isComplex cs χ) (Finset.mem_filter.1 hp1.1).1 hw
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h3
    exact in_verts (F16.CpfApi.cpf_isComplex cs χ) (Finset.mem_filter.1 hp1.2).1 hw

theorem facet_sup {ι : Type} [LinearOrder ι] {Φ : Finset (Finset ι)} {c : Finset ι} (hc : c ∈ Φ) : ∃ c' ∈ facets Φ, c ⊆ c' := by
  obtain ⟨c', h1, h2⟩ := Finset.exists_max_image (Φ.filter fun d => c ⊆ d) Finset.card ⟨c, Finset.mem_filter.2 ⟨hc, le_rfl⟩⟩
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
  exact ⟨c', Finset.mem_filter.2 ⟨h3, fun t ht hct => Finset.eq_of_subset_of_card_le hct (h2 t (Finset.mem_filter.2 ⟨ht, h4.trans hct⟩))⟩, h4⟩

theorem l92 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) (hB : Fintype.card B = 2) {ω : B → B →₀ ℝ} (hω : F74.IsFundamentalWeights M ω)
    {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) : L92 cs χ ω k := by
  classical
  obtain ⟨hF, -, -, ⟨hV, -⟩, -⟩ := (FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk
  have hr : FTDIH.rays cs χ ω k = raysP cs χ k := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.half, v.vtx, xi_vtx hv, rfl⟩
    · rintro ⟨b, v, hv, rfl⟩; exact ⟨⟨b, v⟩, hV b v hv, rfl⟩
  obtain ⟨h1, ⟨f, f1, f2, f3, f4⟩, h3, h4⟩ := FTDIH.unitProof_FTDIH B W M cs hM hB χ ω hω k hk
  rw [hr] at h1 f3 f4 h3 h4
  refine ⟨⟨f, f1, f2, f3, f4⟩, ?_, h3, h4⟩
  rw [f4]
  refine face_fan hF (fun c hc => f1 _ ⟨c, hc, rfl⟩) f2.1 (fun z z' h => ?_) (fun a ha => f3 _ ⟨a.half, a.vtx, xi_vtx ha, rfl⟩) fun c hc => ?_
  · obtain ⟨K, ⟨c, hc, rfl⟩, h5⟩ := f2.2 z z' h
    exact ⟨c, hc, h5⟩
  · obtain ⟨c', hc', hcc⟩ := facet_sup hc
    obtain ⟨L, hL, hK⟩ := h1 c' hc'
    rw [f4] at hL hK
    refine ⟨c', (Finset.mem_filter.1 hc').1, hcc, L, hL, ?_⟩
    rw [hK]
    ext z
    constructor
    · rintro ⟨t, ht, p, hp, h5, h6⟩; exact ⟨t, ht, p, hp, h5, h6⟩
    · rintro ⟨t, ht, p, hp, h5, h6⟩; exact ⟨t, ht, p, hp, h5, h6⟩

end Dih

/-! Proof part 8 of 9 -/

section FaceC

variable {U : Type} [AddCommGroup U] [Module ℝ U]

variable {ι : Type} [LinearOrder ι] {ρ : ι → U}

theorem cone_restrict {f f' : Finset ι} (h : f' ⊆ f) {l : ι → ℝ} (hl : ∀ a ∈ f, 0 ≤ l a) (h0 : ∀ a ∈ f, a ∉ f' → l a = 0) : ∑ a ∈ f, l a • ρ a ∈ coneOf ρ f' :=
  ⟨l, fun a ha => hl a (h ha), (Finset.sum_subset h fun a ha ha' => by rw [h0 a ha ha', zero_smul]).symm⟩

/-- the faces of a simplicial cone are the cones over the subsets of its generators -/
theorem faces_cone {f : Finset ι} (li : LinearIndependent ℝ (fun a : f => ρ (a : ι))) (F : Set U) : IsFaceC (coneOf ρ f) F ↔ ∃ f' ⊆ f, F = coneOf ρ f' := by
  classical
  have key : ∀ (L : U →ₗ[ℝ] ℝ) (f' : Finset ι), f' ⊆ f → (∀ a ∈ f, 0 ≤ L (ρ a)) → (∀ a ∈ f, a ∈ f' ↔ L (ρ a) = 0) → {z | z ∈ coneOf ρ f ∧ L z = 0} = coneOf ρ f' := by
    intro L f' hf h1 h2
    ext z
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, h3⟩
      refine cone_restrict hf hl fun a ha ha' => ?_
      rw [map_sum] at h3
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => by rw [map_smul]; exact mul_nonneg (hl a ha) (h1 a ha)).1 h3 a ha
      rw [map_smul, smul_eq_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_right fun h => ha' ((h2 a ha).2 h)
    · rintro ⟨l, hl, rfl⟩
      refine ⟨⟨fun a => if a ∈ f' then l a else 0, fun a _ => by dsimp only; split_ifs with h; exacts [hl a h, le_rfl], ?_⟩, ?_⟩
      · refine (Finset.sum_subset hf fun a _ ha' => by dsimp only; rw [ite_eq_right ha', zero_smul]).symm.trans (Finset.sum_congr rfl fun a ha => by dsimp only; rw [ite_eq_left ha]) |>.symm
      · rw [map_sum]; exact Finset.sum_eq_zero fun a ha => by rw [map_smul, (h2 a (hf ha)).1 ha, smul_zero]
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact ⟨f.filter fun a => L (ρ a) = 0, Finset.filter_subset _ _, key L _ (Finset.filter_subset _ _) (fun a ha => hL _ (ray_mem ha)) fun a ha => by simp [ha]⟩
  · rintro ⟨f', hf, rfl⟩
    obtain ⟨N, hN⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr ℝ fun a : f => (if (a : ι) ∈ f' then (0:ℝ) else 1))
    have hN' : ∀ a ∈ f, N (ρ a) = if a ∈ f' then 0 else 1 := fun a ha => by
      have h2 := LinearMap.congr_fun hN (Module.Basis.span li ⟨a, ha⟩)
      rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h2
      exact h2
    have h1 : ∀ a ∈ f, 0 ≤ N (ρ a) := fun a ha => by rw [hN' a ha]; split_ifs <;> norm_num
    refine ⟨N, ?_, (key N f' hf h1 fun a ha => ?_).symm⟩
    · rintro z ⟨l, hl, rfl⟩
      rw [map_sum]; exact Finset.sum_nonneg fun a ha => by rw [map_smul]; exact mul_nonneg (hl a ha) (h1 a ha)
    · rw [hN' a ha]; by_cases h : a ∈ f' <;> simp [h]

end FaceC

section Cox

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F74.IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem ll_wB (x : ℤ × B) : FANPLACE.ll χ ω x = ρ (χ.prod false) (FTACY.wB cs χ ω x) := by
  unfold FANPLACE.ll FANPLACE.Fs FTACY.wB FTACY.Z
  rw [F16.Glue.geometricRepresentation_mul_apply, map_smul]

theorem sg_mv (n : ℕ) (δ m : ℤ) (x : ℤ × B) : FTCOX.sg cs n m (mv δ x) = mv δ (FTCOX.sg cs n m x) := by
  unfold FTCOX.sg mv; exact Prod.ext (by dsimp only; ring) rfl

theorem kp_mv (n : ℕ) (δ : ℤ) (a b : B → ℤ × B) (i j : B) : FTCOX.kp n (fun i => mv δ (a i)) (fun j => mv δ (b j)) i j = FTCOX.kp n a b i j := by
  unfold FTCOX.kp mv; congr 1; dsimp only; ring

theorem Ew_mv (n : ℕ) (δ : ℤ) (a b : B → ℤ × B) (i j : B) : FTCOX.Ew cs n (fun i => mv δ (a i)) (fun j => mv δ (b j)) i j = FTCOX.Ew cs n a b i j := by
  unfold FTCOX.Ew; rw [kp_mv, sg_mv]; unfold mv; dsimp only; ring

include hM hω in
theorem l96 {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) : L96 cs χ ω k := by
  classical
  intro l hl hnd
  refine ⟨(FTACY.unitProof_FTACY B W M cs hM χ ω hω k hk l hl hnd).1, fun ξ hξ c w hc hw => ?_⟩
  obtain ⟨g, δ, hδ, hcg, ⟨hP, hwx⟩, hsig, hCmp, ⟨hlab, -, hlst⟩, hpair, hzero, -, hfan⟩ :=
    FTCOX.unitProof_FTCOX B W M cs hM χ ω hω l hl hnd ξ hξ c (χ.prod true * χ.prod false) w hc rfl hw
  have hinv : χ.prod false * χ.prod false = 1 := HXT190.colour_prod_sq cs χ false
  have hPl : ∀ x, FTACY.PO ξ x ↔ FANPLACE.Pl χ (mv δ x) := hP
  have hw1 : ∀ x, FTACY.PO ξ x → w x = ρ (g * χ.prod false) (FANPLACE.ll χ ω (mv δ x)) := fun x hx => by
    rw [(hwx x hx).1, ll_wB, F16.Glue.geometricRepresentation_mul_apply, FANPLACE.c0c0]; rfl
  have hcg' : c = g * χ.prod false * FANPLACE.gam χ * (g * χ.prod false)⁻¹ := by
    have hi : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_left hinv
    rw [hcg, mul_inv_rev, hi]; unfold FANPLACE.gam
    calc g * (χ.prod true * χ.prod false) * g⁻¹ = g * ((χ.prod false * χ.prod false) * χ.prod true * χ.prod false) * g⁻¹ := by rw [hinv, one_mul]
      _ = _ := by group
  set g' := g * χ.prod false with hg'
  have hcw : ∀ v, ρ c (ρ g' v) = ρ g' (ρ (FANPLACE.gam χ) v) := fun v => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, hcg']; congr 2; group
  have hrt : ∀ x, FTACY.PO ξ x → FTACY.rt cs c w x = ρ g' (FTACY.rt cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) (mv δ x)) := fun x hx => by
    unfold FTACY.rt; rw [hw1 x hx, hcw, map_sub]
  have hdd : ∀ x, FANPLACE.Pl χ x → FANPLACE.dd χ x = FTACY.rt cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) x := fun x hx => FANPLACE.n4a cs χ hM hω hx
  have hsgP : ∀ m x, FTACY.PO ξ x → FTACY.PO ξ (FTCOX.sg cs χ.order m x) := by
    intro m x hx
    have hx' : (2:ℤ) ∣ x.1 - ξ x.2 := hx
    have h1 : (2:ℤ) ∣ x.1 + ((χ.order:ℤ) + 2) - ξ (F16.opp cs Set.univ x.2) := (hsig x hx).1
    unfold FTCOX.sg FTACY.PO
    dsimp only
    by_cases hm : Even m
    · rw [ite_eq_left hm]
      obtain ⟨q, rfl⟩ := hm
      obtain ⟨r, hr⟩ := hx'
      exact ⟨r + q * ((χ.order:ℤ) + 2), by linear_combination hr⟩
    · rw [ite_eq_right hm]
      obtain ⟨q, rfl⟩ := Int.not_even_iff_odd.1 hm
      obtain ⟨r, hr⟩ := h1
      exact ⟨r + q * ((χ.order:ℤ) + 2), by linear_combination hr⟩
  have hC : ∀ x y, FTACY.PO ξ x → FTACY.PO ξ y → (FTCOX.Cmp cs c w χ.order x y ↔ FTCOX.Cmp cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) χ.order (mv δ x) (mv δ y)) := by
    intro x y hx hy
    unfold FTCOX.Cmp
    refine forall_congr' fun m => ?_
    rw [sg_mv, hrt y hy, hw1 _ (hsgP m x hx), F16.Glue.geometricForm_geometricRepresentation]
    have : (mv δ (FTCOX.sg cs χ.order m x)).1 - (mv δ y).1 = (FTCOX.sg cs χ.order m x).1 - y.1 := by unfold mv; dsimp only; ring
    rw [this]
  have hLa : ∀ (x : ℤ × B) (v : B →₀ ℝ), FTACY.PO ξ x → v ∈ aPos cs → IsLift χ v (mv δ x) → ∃ m, FTCOX.Lab cs χ c w (FTACY.PO ξ) g δ x v m := by
    rintro x v hx hv ⟨h1, m, h2, h3⟩
    refine ⟨m, hx, hv, h2, ?_, ?_⟩
    · rw [hw1 x hx, ll_lift cs χ hω h1 h3, hg', F16.Glue.geometricRepresentation_mul_apply, FANPLACE.c0c0]
    · rw [hrt x hx, ← hdd _ h1, h3, hg', F16.Glue.geometricRepresentation_mul_apply, FANPLACE.c0c0]
  refine ⟨g', δ, hδ, hcg', ⟨fun x hx => (hPl x).1 hx, fun x _ y _ (h : mv δ x = mv δ y) => ?_, fun y hy => ⟨mv (-δ) y, ?_, ?_⟩⟩, fun x hx => ⟨hw1 x hx, ?_⟩, fun x hx => ⟨(hsig x hx).1, ?_⟩, hC, fun a ha => ⟨?_, fun a' ha' => ?_⟩, fun a b ha hb => ?_, hzero, fun s => ?_⟩
  · have h1 := congrArg Prod.fst h
    exact Prod.ext (add_right_cancel h1) (show (mv δ x).2 = (mv δ y).2 from congrArg Prod.snd h)
  · refine (hPl _).2 ?_
    have : mv δ (mv (-δ) y) = y := by unfold mv; exact Prod.ext (by dsimp only; ring) rfl
    rw [this]; exact hy
  · unfold mv; exact Prod.ext (by dsimp only; ring) rfl
  · rw [hrt x hx, hdd _ ((hPl x).1 hx)]
  · unfold FTCOX.sig mv; exact Prod.ext (by dsimp only; ring) rfl
  · unfold FTCOX.IsLst
    exact and_congr (forall_congr' fun i => hPl _) (forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => hC _ _ (ha i) (ha j))
  · choose μ hμ using fun i => hLa (a i) (a' i) (ha i) (ha' i).1 (ha' i).2
    exact hlst a a' μ hμ
  · choose a' μ hμ using fun i => hlab (a i) (ha.1 i)
    choose b' ν hν using fun i => hlab (b i) (hb.1 i)
    obtain ⟨h1, h2, h3⟩ := hpair a b a' b' μ ν hμ hν ((hlst a a' μ hμ).1 ha) ((hlst b b' ν hν).1 hb)
    refine ⟨h1, fun i j => (Ew_mv cs _ δ a b i j).symm, h2, fun G hG => ⟨fun j => ?_, (h3 G hG).2.2.1⟩⟩
    have h4 := hG j
    rw [hrt _ (hb.1 j)] at h4
    have h5 : ρ g' (FTACY.rt cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) (mv δ (b j))) = ρ g' (∑ i, G i j • FTACY.rt cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) (mv δ (FTCOX.sg cs χ.order (FTCOX.kp χ.order a b i j) (a i)))) := by
      rw [h4, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hrt _ (hsgP _ _ (ha.1 i)), map_smul]
    have h6 := congrArg (ρ g'⁻¹) h5
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply] at h6
    refine h6.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [kp_mv, sg_mv]
  · have hF := ((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).1
    have h1 := (hfan k hk s).2.1
    ext K
    constructor
    · rintro ⟨K', hK', hf⟩
      rw [h1] at hK'
      obtain ⟨f, hf1, rfl⟩ := hK'
      obtain ⟨f', hf', rfl⟩ := (faces_cone (hF.2.2.1 f (Finset.mem_filter.1 hf1).1) K).1 hf
      exact ⟨f', hF.1.2 f (Finset.mem_filter.1 hf1).1 _ hf', rfl⟩
    · rintro ⟨f', hf', rfl⟩
      obtain ⟨f, hf1, hff⟩ := facet_sup hf'
      exact ⟨coneOf (xiRay χ k) f, by rw [h1]; exact ⟨f, hf1, rfl⟩, (faces_cone (hF.2.2.1 f (Finset.mem_filter.1 hf1).1) _).2 ⟨f', hff, rfl⟩⟩

end Cox

/-! Proof part 9 of 9 -/

section Sheets

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable (cs) (χ : Bicolouring cs) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F74.IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem lft0 (v : B →₀ ℝ) : FANCHAR.lft χ 0 v = v := by unfold FANCHAR.lft; simp

theorem time0 (v : B →₀ ℝ) : FANCHAR.time χ v 0 = HXT41.levIdx χ v := by unfold FANCHAR.time; simp

include hM in
theorem is0_data {b : B →₀ ℝ} (hb : b ∈ aPos cs) {x : ℤ × B} (h : Is0 χ b x) : x.1 = HXT41.levIdx χ b ∧ FANPLACE.dd χ x = ρ (χ.prod false) b := by
  obtain ⟨⟨h1, k, h2, h3⟩, h4, h5⟩ := h
  have l1 := (F79.Base.spec cs hM χ hb).1
  have hk : k = 0 := by
    rw [h2] at h4 h5
    unfold FANCHAR.time at h4 h5
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : k * ((χ.order : ℤ) + 2) ≤ -1 * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      push_cast at *; omega
    · have : 1 * ((χ.order : ℤ) + 2) ≤ k * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
  subst hk
  exact ⟨h2.trans (time0 cs χ b), by rw [h3, lft0]⟩

include hM hω in
theorem is0_ll {b : B →₀ ℝ} (hb : b ∈ aPos cs) {x : ℤ × B} (h : Is0 χ b x) : FANPLACE.ll χ ω x = ρ (χ.prod false) (xv χ b) := by
  have h1 := (is0_data cs χ hM hb h).2
  rw [← lft0 cs χ b] at h1
  rw [ll_lift cs χ hω h.1.1 h1, lft0]

include hM in
theorem is0_exists {b : B →₀ ℝ} (hb : b ∈ aPos cs) : ∃! x, Is0 χ b x := by
  obtain ⟨x, h1, h2, h3⟩ := lift_exists cs χ hM hb 0
  have l1 := (F79.Base.spec cs hM χ hb).1
  refine ⟨x, ⟨⟨h1, 0, h2, h3⟩, ?_, ?_⟩, fun z hz => ?_⟩
  · rw [h2, time0]; positivity
  · rw [h2, time0]; exact_mod_cast l1
  · obtain ⟨k1, k2⟩ := is0_data cs χ hM hb hz
    exact place_ext cs χ hM (by rw [k1, h2, time0]) (by rw [k2, h3, lft0])

include hM in
theorem isG_exists {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) {b : B →₀ ℝ} (hb : b ∈ aPos cs) {y : ℤ × B} (hy : Is0 χ b y) : ∃ e g, IsG χ a y e g := by
  classical
  obtain ⟨a', ha', ⟨j, hj⟩, -⟩ := cluster_two cs χ hb hb (Or.inl rfl)
  obtain ⟨G, hG⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1.exists
  choose e h1 h2 h3 using fun i => lift_exists cs χ hM (FANCHAR.mem_ap cs χ ha i) (FANCHAR.num χ (a i) (a' j))
  obtain ⟨k1, k2⟩ := is0_data cs χ hM hb hy
  refine ⟨e, fun i => G i j, fun i => ⟨⟨h1 i, _, h2 i, h3 i⟩, ?_⟩, ?_⟩
  · have := FANTWO.numwin cs χ hM ha ha' i j 0
    rw [zero_add, time0, hj, ← k1] at this
    rw [h2 i, hj]; exact this
  · rw [k2, ← hj]
    conv_lhs => rw [hG j]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h3]

theorem y0_ite (e : B → ℤ × B) (g : B → ℝ) : y0 χ ω e g = ∑ i, g i • (if 0 ≤ (e i).1 then FANPLACE.ll χ ω (e i) else ρ (FANPLACE.gam χ) (FANPLACE.ll χ ω (e i))) := by
  unfold y0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ (e i).1)]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_filter.1 hi).2]
  · refine Finset.sum_congr (Finset.filter_congr fun i _ => not_le.symm) fun i hi => by rw [ite_eq_right (Finset.mem_filter.1 hi).2]

include hM hω in

theorem isG_win {a b : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (hb : FANCHAR.Lists χ b) {j : B} {y : ℤ × B} (hy : Is0 χ (b j) y) {e : B → ℤ × B} {g : B → ℝ} (hG : IsG χ a y e g) :
    b j = ∑ i, g i • FANCHAR.lft χ (FANCHAR.num χ (a i) (b j)) (a i) ∧ ∀ r, CLJUMP.IsTrans χ a b r → y0 χ ω e g = ρ (χ.prod false) (ρ r (xv χ (b j))) := by
  have hbj := FANCHAR.mem_ap cs χ hb j
  obtain ⟨k1, k2⟩ := is0_data cs χ hM hbj hy
  choose m h1 h2 using fun i => (hG.1 i).1.2
  have hm : ∀ i, m i = FANCHAR.num χ (a i) (b j) := fun i => by
    have w1 := FANTWO.numwin cs χ hM ha hb i j 0
    have w2 := (hG.1 i).2
    rw [zero_add, time0, ← k1] at w1
    rw [h1 i] at w2
    unfold FANCHAR.time at w1 w2
    set p := FANCHAR.num χ (a i) (b j)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (m i + 1) * ((χ.order : ℤ) + 2) ≤ p * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      rw [add_mul] at this; omega
    · have : (p + 1) * ((χ.order : ℤ) + 2) ≤ m i * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      rw [add_mul] at this; omega
  have hb1 : b j = ∑ i, g i • FANCHAR.lft χ (m i) (a i) := by
    have h3 := congrArg (ρ (χ.prod false)) hG.2
    rw [k2, FANPLACE.c0c0, map_sum] at h3
    exact h3.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, h2, FANPLACE.c0c0])
  refine ⟨hb1.trans (Finset.sum_congr rfl fun i _ => by rw [hm]), fun r hr => ?_⟩
  have h4 := hr j 0 m g (by rw [time0]; positivity) (by rw [time0]; exact_mod_cast (F79.Base.spec cs hM χ hbj).1)
    (fun i => by rw [time0, ← k1, ← h1 i]; exact (hG.1 i).2) (by rw [lft0]; exact hb1)
  rw [lft0] at h4
  rw [h4, y0_ite, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← h1 i, ll_lift cs χ hω (hG.1 i).1.1 (h2 i)]
  split_ifs
  · rfl
  · rw [FANPLACE.gam_c0]

theorem act2_add (t : W) (z z' : (B →₀ ℝ) × (B →₀ ℝ)) : act2 cs t (z + z') = act2 cs t z + act2 cs t z' := by unfold act2; ext1 <;> simp

theorem act2_sum {ι : Type} (t : W) (S : Finset ι) (c : ι → ℝ) (f : ι → (B →₀ ℝ) × (B →₀ ℝ)) : act2 cs t (∑ i ∈ S, c i • f i) = ∑ i ∈ S, c i • act2 cs t (f i) := by
  unfold act2; ext1 <;> simp [Prod.fst_sum, Prod.snd_sum]

theorem act2_zt (t : W) (s : ℤ) (v : B →₀ ℝ) : act2 cs t (zt χ s v) = zt χ s (ρ t v) := by unfold act2 zt; ext1 <;> simp

theorem ip_inv (w : W) (u v : B →₀ ℝ) : FANPLACE.ip M (ρ w u) (ρ w v) = FANPLACE.ip M u v := by unfold FANPLACE.ip; rw [F16.Glue.geometricForm_geometricRepresentation]

theorem isT_list {φ : (B →₀ ℝ) →₀ ℝ} (h : IsT χ φ) : ∃ b, FANCHAR.Lists χ b ∧ ∀ e ∈ φ.support, ∃ j, b j = e := by
  classical
  have h0 : φ.support ∈ gammaC χ := (F16.CpfApi.mem_gammaC_iff χ _).2 h.2
  obtain ⟨D, hD, hmax⟩ := (gammaC χ).exists_le_maximal h0
  have hcl : F74.IsCluster χ D := ⟨hmax.1, fun E hE hDE => le_antisymm hDE (hmax.2 hE hDE)⟩
  obtain ⟨a, ha, he⟩ := FANCHAR.exists_list cs χ hcl
  refine ⟨a, ha, fun e he' => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (he ▸ hD he' : e ∈ Finset.univ.image a); exact ⟨j, hj⟩

include hM hω in
theorem l107 : L107 cs χ ω := by
  classical
  refine ⟨fun b hb => is0_exists cs χ hM hb, fun a ha b hb y hy => isG_exists cs χ hM ha hb hy, fun a a' m ha ha' hE hne x x' hx hx' => ?_⟩
  have hap := fun i => FANCHAR.mem_ap cs χ ha i
  have hap' := fun i => FANCHAR.mem_ap cs χ ha' i
  have hf : CLJUMP.IsFlipAt χ a a' m := ⟨ha, ha', hE, hne⟩
  obtain ⟨R, hR, hRr⟩ := CLJUMP.dual_exists cs χ hM ha
  obtain ⟨R', hR', -⟩ := CLJUMP.dual_exists cs χ hM ha'
  obtain ⟨⟨hlev, -, -, -⟩, hjump⟩ := (CLJUMP.unitProof_CLJUMP B W M cs hM χ).2.2 a a' m hf R R' hR hR'
  have hl : ∀ i, FANPLACE.ll χ ω (x i) = ρ (χ.prod false) (xv χ (a i)) := fun i => is0_ll cs χ hM hω (hap i) (hx i)
  have hl' : ∀ i, FANPLACE.ll χ ω (x' i) = ρ (χ.prod false) (xv χ (a' i)) := fun i => is0_ll cs χ hM hω (hap' i) (hx' i)
  have hxx : ∀ i, i ≠ m → x' i = x i := fun i hi => (is0_exists cs χ hM (hap i)).unique (by have := hx' i; rwa [hE i hi] at this) (hx i)
  have ht1 := fun i => (is0_data cs χ hM (hap i) (hx i)).1
  have ht1' := fun i => (is0_data cs χ hM (hap' i) (hx' i)).1
  -- the dual family of the weights
  let f : B → B →₀ ℝ := fun i => ρ (χ.prod false) (R i)
  have hfl : ∀ i j, FANPLACE.ip M (f i) (FANPLACE.ll χ ω (x j)) = if i = j then 1 else 0 := fun i j => by rw [hl]; exact (ip_inv cs _ _ _).trans (hR i j)
  have hfl' : ∀ (c : B → ℝ) i, FANPLACE.ip M (f i) (∑ j, c j • FANPLACE.ll χ ω (x j)) = c i := fun c i => by
    have : ∀ v, FANPLACE.ip M (f i) v = (2 • F16.CoxeterMatrix.geometricForm M (f i)) v := fun v => by unfold FANPLACE.ip; simp
    rw [this, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, ← this, hfl, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro j _ hj; rw [map_smul, ← this, hfl, ite_eq_right (Ne.symm hj), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have li : LinearIndependent ℝ fun i => FANPLACE.ll χ ω (x i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [← hfl' c i, hc]; unfold FANPLACE.ip; simp
  have hsp : ∀ v : B →₀ ℝ, ∃ c : B → ℝ, v = ∑ i, c i • FANPLACE.ll χ ω (x i) := fun v => by
    have h1 := li.span_eq_top_of_card_eq_finrank' (by simp)
    have h2 : v ∈ Submodule.span ℝ (Set.range fun i => FANPLACE.ll χ ω (x i)) := by rw [h1]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h2
    exact ⟨c, hc.symm⟩
  set H := Submodule.span ℝ (Set.range fun i : {i // i ≠ m} => FANPLACE.ll χ ω (x i)) with hH
  have hmemH : ∀ v, v ∈ H ↔ FANPLACE.ip M (f m) v = 0 := fun v => by
    constructor
    · intro hv
      have h1 : ∀ v, FANPLACE.ip M (f m) v = (2 • F16.CoxeterMatrix.geometricForm M (f m)) v := fun v => by unfold FANPLACE.ip; simp
      have : H ≤ LinearMap.ker (2 • F16.CoxeterMatrix.geometricForm M (f m)) := by
        rw [hH, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact LinearMap.mem_ker.2 (by rw [← h1, hfl, ite_eq_right (Ne.symm i.2)])
      rw [h1]; exact LinearMap.mem_ker.1 (this hv)
    · intro hv
      obtain ⟨c, rfl⟩ := hsp v
      rw [hfl'] at hv
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : i = m
      · rw [hi, hv, zero_smul]; exact zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hcomm : ∀ u v, FANPLACE.ip M u v = FANPLACE.ip M v u := fun u v => by unfold FANPLACE.ip; rw [F16.Glue.geometricForm_comm]
  obtain ⟨w0, i0, hw0⟩ := hRr m
  have hfr : f m ∈ roots cs := ⟨χ.prod false * w0, i0, by rw [F16.Glue.geometricRepresentation_mul_apply, ← hw0]⟩
  have hff : FANPLACE.ip M (f m) (f m) = 2 := by unfold FANPLACE.ip; rw [F73.RootApi.form_root_self cs hfr, mul_one]
  let t0 := rootRefl cs (f m)
  have ht0 : ∀ v, ρ t0 v = v - FANPLACE.ip M (f m) v • f m := fun v => F73.RootApi.rootRefl_apply cs hfr v
  have hH0 : IsReflIn cs H t0 := by
    refine ⟨fun v hv => by rw [ht0, (hmemH v).1 hv, zero_smul, sub_zero], fun v hv => ?_⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, v = c • f m := by
      refine ⟨FANPLACE.ip M (f m) v / 2, ?_⟩
      set d := v - (FANPLACE.ip M (f m) v / 2) • f m with hd
      have e1 : ∀ u, FANPLACE.ip M u d = FANPLACE.ip M u v - (FANPLACE.ip M (f m) v / 2) * FANPLACE.ip M u (f m) := fun u => by
        rw [hd]; unfold FANPLACE.ip; rw [map_sub, map_smul, smul_eq_mul]; ring
      have hdH : d ∈ H := (hmemH d).2 (by rw [e1, hff]; ring)
      have h0 : ∀ i, FANPLACE.ip M (FANPLACE.ll χ ω (x i)) d = 0 := by
        intro i
        by_cases hi : i = m
        · -- `d` is orthogonal to itself
          obtain ⟨c, hc⟩ := hsp (f m)
          have h5 : FANPLACE.ip M (f m) d = 0 := by rw [e1, hff]; ring
          have h6 : ∀ u ∈ H, FANPLACE.ip M u d = 0 := fun u hu => by rw [e1, hv u hu, hcomm u, (hmemH u).1 hu]; ring
          have h7 : c m = 2 := by rw [← hfl' c m, ← hc, hff]
          have h8 : f m = c m • FANPLACE.ll χ ω (x m) + ∑ i ∈ Finset.univ.erase m, c i • FANPLACE.ll χ ω (x i) := by
            rw [Finset.add_sum_erase _ (fun i => c i • FANPLACE.ll χ ω (x i)) (Finset.mem_univ m)]; exact hc
          have h9 := h6 (∑ i ∈ Finset.univ.erase m, c i • FANPLACE.ll χ ω (x i)) (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.ne_of_mem_erase hi⟩, rfl⟩))
          rw [h8, h7] at h5
          rw [hi]
          rw [hcomm] at h5 h9 ⊢
          unfold FANPLACE.ip at h5 h9 ⊢
          rw [map_add, map_smul, smul_eq_mul] at h5
          linarith
        · rw [e1, hv _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩), hcomm _ (f m), hfl, ite_eq_right (Ne.symm hi)]; ring
      have hd0 : d = 0 := by
        have h1 : ∀ i, F16.CoxeterMatrix.geometricForm M (ρ (χ.prod false) d) (xv χ (a i)) = F16.CoxeterMatrix.geometricForm M 0 (xv χ (a i)) := fun i => by
          have h2 := h0 i
          rw [hl, hcomm, ← ip_inv cs (χ.prod false), FANPLACE.c0c0] at h2
          unfold FANPLACE.ip at h2
          rw [map_zero, LinearMap.zero_apply]; linarith
        have h3 := congrArg (ρ (χ.prod false)) (CLJUMP.ext_w cs χ ha h1)
        rwa [FANPLACE.c0c0, map_zero] at h3
      exact sub_eq_zero.1 hd0
    rw [ht0, hc]
    have : FANPLACE.ip M (f m) (c • f m) = c * 2 := by rw [← hff]; unfold FANPLACE.ip; rw [map_smul, smul_eq_mul]; ring
    rw [this]; module
  have huniq : ∀ t, IsReflIn cs H t → t = t0 := fun t ht => by
    refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
    have hperp : ∀ u ∈ H, FANPLACE.ip M u (f m) = 0 := fun u hu => by rw [hcomm]; exact (hmemH u).1 hu
    have hv : v = (v - (FANPLACE.ip M (f m) v / 2) • f m) + (FANPLACE.ip M (f m) v / 2) • f m := by abel
    have hvH : v - (FANPLACE.ip M (f m) v / 2) • f m ∈ H := (hmemH _).2 (by
      have : FANPLACE.ip M (f m) (v - (FANPLACE.ip M (f m) v / 2) • f m) = FANPLACE.ip M (f m) v - (FANPLACE.ip M (f m) v / 2) * FANPLACE.ip M (f m) (f m) := by unfold FANPLACE.ip; rw [map_sub, map_smul, smul_eq_mul]; ring
      rw [this, hff]; ring)
    rw [hv, map_add, map_add, map_smul, map_smul, ht.1 _ hvH, hH0.1 _ hvH, ht.2 _ hperp, hH0.2 _ hperp]
  refine ⟨fun h => hlev ?_, ?_, ⟨t0, hH0, huniq⟩, fun t ht => ?_⟩
  · rw [ht1, ht1'] at h; exact_mod_cast h
  · have h1 : Module.finrank ℝ H = Fintype.card {i // i ≠ m} := finrank_span_eq_card (li.comp (Subtype.val : {i // i ≠ m} → B) Subtype.val_injective)
    rw [h1, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨m⟩)
  · obtain rfl := huniq t ht
    refine ⟨?_, fun φ ψ y e e' g g' hφ hψ hψ' hd ε hε => ?_, fun ha0 => ?_⟩
    · obtain ⟨w, i, -, h2⟩ := F73.RootApi.rootRefl_spec cs hfr
      show cs.IsReflection (rootRefl cs (f m))
      rw [h2]; exact ⟨w, i, rfl⟩
    · obtain ⟨b, hb, hbs⟩ := isT_list cs χ hφ
      obtain ⟨G0, hG0⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a b ha hb).1.exists
      obtain ⟨G0', hG0'⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a' b ha' hb).1.exists
      let G : Matrix B B ℝ := fun i j => if b j ∈ φ.support then g (b j) i else G0 i j
      have hG : FANCHAR.IsWindow χ a b G := fun j => by
        by_cases h : b j ∈ φ.support
        · refine (isG_win cs χ hM hω ha hb (hd _ h).1 (hd _ h).2.1).1.trans (Finset.sum_congr rfl fun i _ => ?_)
          show _ = (if b j ∈ φ.support then g (b j) i else G0 i j) • _
          rw [ite_eq_left h]
        · refine (hG0 j).trans (Finset.sum_congr rfl fun i _ => ?_)
          show _ = (if b j ∈ φ.support then g (b j) i else G0 i j) • _
          rw [ite_eq_right h]
      obtain ⟨r, hr, -⟩ := CLJUMP.trans_exists cs χ hM ha hb
      obtain ⟨r', hr', -⟩ := CLJUMP.trans_exists cs χ hM ha' hb
      obtain ⟨-, -, hcase, -⟩ := hjump b hb G G0' hG hG0' r r' hr hr'
      have hεe : ε = CLJUMP.ep χ (a m) (a' m) := by
        rw [hε, ht1, ht1']; unfold CLJUMP.ep; simp only [Nat.cast_lt]
      have hq : ∑ b ∈ φ.support, g b m * φ b = ∑ j, G m j * φ (b j) := by
        have h1 : φ.support = (Finset.univ.filter fun j => b j ∈ φ.support).image b := by
          ext z; rw [Finset.mem_image]
          exact ⟨fun hz => by obtain ⟨j, rfl⟩ := hbs z hz; exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, rfl⟩, fun ⟨j, hj, hz⟩ => hz ▸ (Finset.mem_filter.1 hj).2⟩
        conv_lhs => rw [h1]
        rw [Finset.sum_image fun i _ j _ h => hb.1 h, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        show _ = (if b j ∈ φ.support then g (b j) m else G0 m j) * _
        split_ifs with h
        · rfl
        · rw [Finsupp.notMem_support_iff.1 h, mul_zero]
      have hψm : ψ (a m) = 0 := by
        by_contra h
        obtain ⟨j, hj⟩ := hψ'.2 _ (Finsupp.mem_support_iff.2 h)
        by_cases hjm : j = m
        · rw [hjm] at hj; exact hne hj
        · rw [hE j hjm] at hj; exact hjm (ha.1 hj)
      have hψm' : ψ (a' m) = 0 := by
        by_contra h
        obtain ⟨j, hj⟩ := hψ.2 _ (Finsupp.mem_support_iff.2 h)
        by_cases hjm : j = m
        · rw [hjm] at hj; exact hne hj.symm
        · rw [← hE j hjm] at hj; exact hjm (ha'.1 hj)
      have hfirst : ∑ i, ψ (a' i) • zt χ (x' i).1 (FANPLACE.ll χ ω (x' i)) = ∑ i, ψ (a i) • zt χ (x i).1 (FANPLACE.ll χ ω (x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = m
        · rw [hi, hψm, hψm', zero_smul, zero_smul]
        · rw [hE i hi, hxx i hi]
      have hfix : act2 cs t0 (∑ i, ψ (a i) • zt χ (x i).1 (FANPLACE.ll χ ω (x i))) = ∑ i, ψ (a i) • zt χ (x i).1 (FANPLACE.ll χ ω (x i)) := by
        rw [act2_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = m
        · rw [hi, hψm, zero_smul, zero_smul]
        · rw [act2_zt, hH0.1 _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)]
      have hy : ∀ z ∈ φ.support, y0 χ ω (e z) (g z) = ρ (χ.prod false) (ρ r (xv χ z)) ∧ y0 χ ω (e' z) (g' z) = ρ (χ.prod false) (ρ r' (xv χ z)) := fun z hz => by
        obtain ⟨h1, h2, h3⟩ := hd z hz
        obtain ⟨j, rfl⟩ := hbs z hz
        exact ⟨(isG_win cs χ hM hω ha hb h1 h2).2 r hr, (isG_win cs χ hM hω ha' hb h1 h3).2 r' hr'⟩
      rw [hq, hεe, Finset.mul_sum]
      unfold sgm
      rw [hfirst]
      constructor
      · intro hpos
        rcases hcase with ⟨-, h1⟩ | ⟨h1, -⟩
        · rw [act2_add, hfix, act2_sum]
          congr 1
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [act2_zt, (hy z hz).1, (hy z hz).2]
          have h2 : ∀ v, ρ t0 (ρ (χ.prod false) (ρ r v)) = ρ (χ.prod false) (ρ r' v) := fun v => by
            rw [h1 v, ht0]
            have : ∀ u, FANPLACE.ip M (f m) (ρ (χ.prod false) u) = 2 * F16.CoxeterMatrix.geometricForm M (R m) u := fun u => ip_inv cs _ _ _
            rw [this, map_sub, map_smul, map_sub, map_smul]
            have h3 : 2 * F16.CoxeterMatrix.geometricForm M (R m) (R m) = 2 := (ip_inv cs (χ.prod false) (R m) (R m)).symm.trans hff
            rw [smul_eq_mul, mul_sub, show 2 * (2 * F16.CoxeterMatrix.geometricForm M (R m) (ρ r' v) * F16.CoxeterMatrix.geometricForm M (R m) (R m)) =
              2 * F16.CoxeterMatrix.geometricForm M (R m) (ρ r' v) * (2 * F16.CoxeterMatrix.geometricForm M (R m) (R m)) by ring, h3]
            module
          rw [h2]
        · exact absurd hpos (not_lt.2 (Finset.sum_nonpos fun j _ => by have := mul_nonpos_of_nonpos_of_nonneg (h1 j) (hφ.1 (b j)); linarith))
      · intro hneg
        rcases hcase with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact absurd hneg (not_lt.2 (Finset.sum_nonneg fun j _ => by have := mul_nonneg (h1 j) (hφ.1 (b j)); linarith))
        · congr 1
          exact Finset.sum_congr rfl fun z hz => by rw [(hy z hz).1, (hy z hz).2, h1]
    · have hO : a = CLCHART.O := funext ha0
      subst hO
      have h1 := CLCHART.dual_first cs χ hω hM hR m
      refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
      have h2 := h1 (ρ (χ.prod false) v)
      have h3 := congrArg (ρ (χ.prod false)) h2
      have hi : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_left (HXT190.colour_prod_sq cs χ false)
      rw [hi, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, FANPLACE.c0c0, FANPLACE.c0c0, map_sub, map_smul, FANPLACE.c0c0] at h3
      rw [h3, ht0]
      have h4 : FANPLACE.ip M (f m) v = 2 * F16.CoxeterMatrix.geometricForm M (R m) (ρ (χ.prod false) v) := by
        rw [← ip_inv cs (χ.prod false)]; show FANPLACE.ip M (ρ _ (ρ _ (R m))) _ = _; rw [FANPLACE.c0c0]; rfl
      rw [h4]

end Sheets

/-- Source: in the paper on the doubled fan, Lemma 3.1, Lemma 3.5, Lemma 3.14, Proposition 3.15, Lemma
5.14, Theorem 9.1 and Theorem 12.2; in the paper on the geometry, Lemma 2.22, Lemma 2.19,
Proposition 2.20, Lemma 2.12, Proposition 5.4 and Proposition 7.4. The last clause but one (rank
two) is also what the statement says on Question 6.1.

Hand proof: L31 (Lemma 3.1). The roots of a cluster at one time are orthogonal, so their reflections
commute and C_s is well defined with C_s^2 = 1. For a lift x, C_p fixes l_x for p < t_x by
compatibility, C_p l_x = l_x - d_x = gamma l_x for p = t_x, and C_p fixes gamma l_x for t_x < p.
Induction on the length of the walk gives the values on l_x; the lifts in a window of length h+2
span V, so the full product is gamma. L35 (Lemma 3.5). Two compatible labels are in one cluster D.
By L31 the cut vector of b is the image of the vector that the transition walk gives, and the Gram
identity for the cut vectors of the members of one cluster gives the claim. L313 (Lemma 3.14 and
Proposition 3.15). For a flip at i let x and x' be lifts with t_x <= t_x' < t_x + h+2. The times of
incompatible labels differ by 2 to h. The lifts of a cluster in a window are a basis, so the
expansion of d_x' in the lifts of the first cluster is unique, and so is the one of the shifted x in
the second cluster. The flip theorem of the library (FANFLIP) gives both expansions with a negative
first coefficient, and says that one of the two equations also holds in the free vector space on the
lifts of a third cluster. The proof here moves it from labels to places. L58 (Lemma 5.14). In terms
of labels this is the theorem on the maps R, S_1, S_2. The label with its lift number is replaced by
the place (t,i), and the shift sends the class [x;y] to itself with y replaced by - y. The maps send
(t,i) to (t+2,i), (-t,i) and (-t-2,i) and keep y. L71 and LD. These are the theorems on the fixed
complex of a group of rotations and of one map, for a face group and for W, taken from the library
in this notation. L73 (Theorem 9.1). W is the product of the groups W_k of the connected components,
and CPF(W) is the join of the CPF(W_k). If T permutes the components by pi and, on one component of
each cycle, the first power of T that returns is F composed with g, with F in the dihedral group
generated by R and S_1 and g in W_k, then the theorem on permuted joins reduces the orbit complex of
T to the join of the orbit complexes of these return maps, and each of them is pure and
Cohen-Macaulay over Z. L92 (Proposition 5.4). For rank two the theorem on dihedral groups gives a
strictly convex function f with the value 1 on each ray. So P = {f <= 1} is the convex hull of the
rays, the linear form of f on a maximal cone supports P exactly in the rays of that cone, and the
cones over the proper faces of P are the cones of the fan. Each ray is a vertex, and all rays have
the same length. L96 (Theorem 12.2). For any order of the simple reflections there is a height
function, and an element g and delta in {0,1} with c = g gamma g^(-1), such that (t,i) ->
(t+delta,i) carries the places, weights and roots of c to the bipartite ones, up to g. So
compatibility, clusters, window matrices, transition elements, the sign law and the cones of the fan
are carried over. L107 (Proposition 7.4). Let a and a' differ by the flip at m, and let H be the
span of the l_e of the common labels. H has dimension n-1. The vector of the dual basis at m is, up
to a factor, a root orthogonal to H, so the orthogonal reflection t in H is in W, and it is the only
one. By the jump theorem for the two transition elements, the element for a' is t times the one for
a or equal to it, according to the sign of the coordinate q(phi)_m, and t fixes the terms of psi
because its support is in the common labels. For the cluster of the negative simple roots H is the
span of the other weights, so t = s_m.

Fidelity: The printed Lemma 3.14 has the coefficient -1 at d_x and coefficients m_e >= 0 at the
other lifts. The formal clause says only that the coefficient at d_x is negative, so it is weaker
there. For Theorem 9.1 the formal hypothesis is the printed special case in which the return map is
F composed with an element of W_k; the general hypothesis of the printed theorem is not covered. In
Proposition 5.4 the empty face is included, and the formal proof uses the theorem on dihedral
groups, not Proposition 5.3. Theorem 12.2 is stated for m = 1. For Question 6.1 only the case of
rank two is given. The orthogonality, the finiteness and the uniqueness clauses in L31 are
additional. -/
theorem unitProof_VIII1STEP : UNIT_VIII1STEP := by
  refine ⟨fun B W _ _ M _ _ cs hM χ ω hω => ⟨l31 cs χ hM hω, l35 cs χ hM hω, l313 cs χ hM hω, l58 cs χ hM hω, l71 cs χ hM, lD cs χ hM, l107 cs χ hM hω, ?_, fun k hk =>
    ⟨l96 cs χ hM hω hk, fun hB => l92 cs χ hM hB hω hk⟩⟩, fun B W _ _ M _ _ cs χ => l73 cs χ⟩
  obtain ⟨-, k, -, hk⟩ := (FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).1
  exact ⟨k, hk⟩

end VIII1STEP
