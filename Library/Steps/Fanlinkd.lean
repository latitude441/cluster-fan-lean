/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanjoin
public import Library.Steps.Sympolyeq
public import Library.Base061.VStd
public import Library.Base079.Base
public import Library.Steps.Fanrs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANLINKD

open F1 F16 F74 F18 FANPLACE FANJOIN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Defs
variable {B W : Type} [Group W]

/--
the map `e j` puts the diagram of `P_j` into the diagram of `W`, with the numbers `m` and the colours of `W`; different nodes go to different nodes; there is
no edge between two different parts (`M = 2`); and the parts cover all nodes but `i`. -/
def IsComps {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) {r : ℕ} (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B) : Prop :=
  (∀ j a a', (Q j).M a a' = M (e j a) (e j a')) ∧ (∀ j a, (Q j).chi.colour a = χ.colour (e j a)) ∧
    Function.Injective (fun p : Σ j, (Q j).B => e p.1 p.2) ∧ (∀ j j' a a', j ≠ j' → M (e j a) (e j' a') = 2) ∧ ∀ b, b ≠ i ↔ ∃ j a, e j a = b

/-- The vertices of the join of the complexes `D(P_j)`: the pairs (number `j` of a factor, vertex of `D(P_j)`). -/
abbrev DVtx {r : ℕ} (Q : Fin r → CoxFactor) : Type := Σₗ j : Fin r, XiVtx (Q j).B

/-- The complex `D(W_J)` for `W_J = P_1 × ... × P_r` with irreducible factors `P_j = Q j`: If `r = 0` (J is empty) it is `{∅}`. -/
noncomputable def DJ {r : ℕ} (Q : Fin r → CoxFactor) (ω : ∀ j, (Q j).B → (Q j).B →₀ ℝ) (k : ∀ j, ((Q j).B →₀ ℝ) → ZMod (2 * ((Q j).chi.order + 2))) :
    Finset (Finset (DVtx Q)) :=
  joinF fun j => Xi (Q j).cs (Q j).chi (ω j) (k j)

/-- `ω j` are the fundamental weights and `k j` is a decoration of the factor `P_j`, for each `j`. -/
def IsData {r : ℕ} (Q : Fin r → CoxFactor) (ω : ∀ j, (Q j).B → (Q j).B →₀ ℝ) (k : ∀ j, ((Q j).B →₀ ℝ) → ZMod (2 * ((Q j).chi.order + 2))) : Prop :=
  ∀ j, IsFundamentalWeights (Q j).M (ω j) ∧ IsDecoration (Q j).cs (Q j).chi (k j)

/-- The action of `(u_1, ..., u_r)` on the vertices of `D(W_J)`: `u_j` acts on the part `j`. -/
noncomputable def dAct {r : ℕ} (Q : Fin r → CoxFactor) (u : ∀ j, (Q j).G) (x : DVtx Q) : DVtx Q :=
  toLex ⟨(ofLex x).1, L90SPH.xiAct (Q (ofLex x).1).cs (u (ofLex x).1) (ofLex x).2⟩

/-- The two copies of a vertex `v` of `CPF(W)` in `D(W)`. -/
noncomputable def two (v : CPFVtx B) : Finset (XiVtx B) := {⟨false, v⟩, ⟨true, v⟩}

/-- `Ψ` is an isomorphism from the simplicial complex `X` onto the simplicial complex `Y`: a bijection of the vertices such that a set of vertices of `X` is a
face of `X` if and only if its image is a face of `Y`. -/
def IsIso {V V' : Type} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V)) (Y : Finset (Finset V')) (Ψ : V → V') : Prop :=
  Set.BijOn Ψ (verts X) (verts Y) ∧ ∀ s ⊆ verts X, s ∈ X ↔ s.image Ψ ∈ Y

/-- `Φ` is the boundary complex of a simplicial convex polytope (of the dimension of its space). -/
def IsPolytopal {V : Type} [LinearOrder V] (Φ : Finset (Finset V)) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : FiniteDimensional ℝ X) (φ : V → X) (P : Set X), SYMPOLY.IsBoundaryIso Φ φ P

end Defs

/-- The permutation `i ↦ i*` exists. The components of `W_J`, `J = B ∖ {i}`, exist for each node `i`, and each finite irreducible reflection group with a colouring has
fundamental weights and a decoration. -/
def DATA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∃ st, IsStar cs st) ∧ (∃ ω, IsFundamentalWeights M ω) ∧ (∃ k, IsDecoration cs χ k) ∧
      ∀ i : B, ∃ (r : ℕ) (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B), IsComps χ i Q e ∧ ∃ ω' k', IsData Q ω' k'

/-- Let `W` be a finite irreducible reflection group with a colouring, `D(W) = Xi cs χ ω k`. (1) Each vertex of `CPF(W)` is a class `[(t, i); y]`
with `y ∈ W l_(t,i)`: a vertex over the node `i`. (2) Let `v` be such a vertex over `i` and let `P_1, ..., P_r` be the components of `W_J`, `J = B ∖ {i}`.
The two copies of `v` form a face of `D(W)`. The stabiliser of `v` in `W` is a conjugate `y W_J y⁻¹`, the product of the images of the `P_j` under injective
homomorphisms `iota j` with `iota j (s_a) = y s_(e j a) y⁻¹`. And there is an isomorphism `Ψ` from `D(W_J)`, the join of the `D(P_j)`, onto the link of the two
copies of `v` in `D(W)`. `Ψ` keeps the copy (`half`), and it commutes with the group `P_1 × ... × P_r`, which acts on `D(W)` as the stabiliser of `v`.

Source: the geometry paper "Convex polytopes and cluster stability spaces from doubled cluster fans", Theorem 6.2: the
link of the two copies of a vertex.

Hand proof: The powers of R and the elements of W are automorphisms of D(W) that keep the copy. Each vertex is the
image of the standard vertex over some simple root, v_i = (-alpha_i, its weight), under R^m g. So it is enough to
treat v_i. Its stabiliser is W_J. For the vertex v = R^m g v_i it is g W_J g^(-1).

A face of D(W) is a pair of faces, one in each copy. Such a pair is a face if and only if the two parts extend to
facets s and t of CPF(W) such that for each vertex (b, y) of s and each vertex (b', y') of t the difference <y, y'> -
<l_b, l_b'> is a fixed number m(b, b'). This number depends only on the two labels.

For two labels of one component of W_J the number m(b, b') in W is the same as in the component, although the times in
W and in the component are different. For labels of different components the rule holds always, because the roots are
orthogonal. In CPF(W) the link of v_i is the join of the complexes CPF(P_j) of the components: a cluster that contains
-alpha_i is the union of -alpha_i and one cluster for each component.

So a pair of faces in the join of the CPF(P_j) satisfies the rule for W if and only if each component part satisfies
the rule for P_j. Hence the link of the two copies of v_i in D(W) is the join of the D(P_j). On the labels the map is
the inclusion of the roots, and to the points of a component it adds a vector that is orthogonal to the roots of this
component. It keeps the copy and commutes with W_J.

Fidelity: The components P_j of W_J and their inclusions are given as data; their existence is the separate statement
DATA. The complex of W_J is the join of the complexes D(P_j), as in the printed convention for reducible groups. The
isomorphism is stated for all fundamental weights and decorations of the components. In rank 1 there is no component,
and the join is {empty set}. -/
def LINK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ st : B → B, IsStar cs st →
      (∀ v ∈ verts (cpf cs χ), ∃ (t : ℤ) (i : B) (g : W), Pl χ (t, i) ∧ v = cl χ st (t, i) (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω (t, i)))) ∧
      ∀ (t : ℤ) (i : B) (g : W), Pl χ (t, i) → ∀ v, v = cl χ st (t, i) (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω (t, i))) →
        ∀ (r : ℕ) (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B), IsComps χ i Q e →
          v ∈ verts (cpf cs χ) ∧ two v ∈ Xi cs χ ω k ∧
          ∃ (y : W) (iota : ∀ j, (Q j).G →* W), IsParaPres cs χ {v} ⟨r, Q, y, e, iota⟩ ∧
            ∀ ω' k', IsData Q ω' k' → ∃ Ψ : DVtx Q → XiVtx B, IsIso (DJ Q ω' k') (link (Xi cs χ ω k) (two v)) Ψ ∧
              (∀ x ∈ verts (DJ Q ω' k'), (Ψ x).half = (ofLex x).2.half) ∧
              ∀ (u : ∀ j, (Q j).G), ∀ x ∈ verts (DJ Q ω' k'), Ψ (dAct Q u x) = L90SPH.xiAct cs (pelt ⟨r, Q, y, e, iota⟩ u) (Ψ x)

/-- Let `W` have at least two nodes. If `D(W)` is the boundary complex of a convex polytope, then `D(W_J)`, `J = B ∖ {i}`, is the
boundary complex of a convex polytope, for each node `i`; and so is `D(P_j)` for each component `P_j` of `W_J`. (For one node `J` is empty and
`D(W_J) = {∅}`.)

Source: the geometry paper "Convex polytopes and cluster stability spaces from doubled cluster fans", Corollary 6.3.

Hand proof: The link of a vertex in the boundary complex of a simplicial polytope is the boundary complex of the
vertex figure, that is, of the section of the polytope by a hyperplane near the vertex. By induction the link of each
face is the boundary complex of a polytope. Apply this to the face that consists of the two copies of a vertex over
the node i. By LINK this link is isomorphic to D(W_J), so D(W_J) is the boundary complex of a polytope. In a join of
complexes each factor is the link of a face: take a facet in each of the other factors. So the same argument gives the
claim for each component.

Fidelity: Rank at least 2. The statement is about the abstract complex: some convex polytope has a boundary complex
that is isomorphic to it. It does not say that the fan itself is the face fan of the polytope. -/
def POLY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → IsPolytopal (Xi cs χ ω k) →
      ∀ (i : B) (r : ℕ) (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B), IsComps χ i Q e → ∀ ω' k', IsData Q ω' k' →
        IsPolytopal (DJ Q ω' k') ∧ ∀ j, IsPolytopal (Xi (Q j).cs (Q j).chi (ω' j) (k' j))

def UNIT_FANLINKD : Prop := DATA ∧ LINK ∧ POLY

end FANLINKD

namespace FANLINKD

set_option linter.unusedSectionVars false

open F1 F16 F74 F18 FANPLACE FANJOIN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Pair
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open Classical in
/-- the number `m(a, b)` -/
noncomputable def mm (χ : Bicolouring cs) (a b : B →₀ ℝ) : ℝ :=
  if (∃ i, χ.colour i = false ∧ a = -simpleRoot i) ∨ (∃ i, χ.colour i = true ∧ b = -simpleRoot i) then 0
  else max (-(F16.CoxeterMatrix.geometricForm M (xv χ a) b)) 0

/-- the pair has the right inner product -/
def OK (χ : Bicolouring cs) (v w : CPFVtx B) : Prop :=
  F16.CoxeterMatrix.geometricForm M v.pt w.pt - F16.CoxeterMatrix.geometricForm M (xv χ v.root) (xv χ w.root) = mm χ v.root w.root
end Pair

section Irr
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hM hω in
/-- the sign analysis -/
theorem mm_lev {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    mm χ a b = if HXT41.levIdx χ b + 2 ≤ HXT41.levIdx χ a then -(bf (xv χ a) b) else 0 := by
  classical
  obtain ⟨st, hst⟩ := ex_st cs
  have hR := roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)
  obtain ⟨x, ⟨hx, hx0, hx1⟩, rfl⟩ := hR.1.surjOn ha
  obtain ⟨y, ⟨hy, hy0, hy1⟩, rfl⟩ := hR.1.surjOn hb
  have lx : (HXT41.levIdx χ (bt χ x) : ℤ) = x.1 := (hR.2.1 x hx hx0 hx1).1
  have ly : (HXT41.levIdx χ (bt χ y) : ℤ) = y.1 := (hR.2.1 y hy hy0 hy1).1
  have hp := lev_pos cs χ hM hω hst
  have hE : 2 * bf (xv χ (bt χ x)) (bt χ y) = ip M (dd χ y) (ll χ ω x) := by
    rw [xv_lam cs χ hM hω hst ha, ← lam_bt cs χ hM hω hx]
    unfold bt
    rw [F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_comm]; rfl
  have h1 : (∃ i, χ.colour i = false ∧ bt χ x = -simpleRoot i) ↔ x.1 = 0 := by
    constructor
    · rintro ⟨i, hi, h⟩
      have := hp.1 i hi
      simp only at this
      rw [← h, lx] at this; exact this
    · intro h
      obtain ⟨t, i⟩ := x
      simp only at h; subst h
      have hc : χ.colour i = false := by simpa [Pl] using hx
      exact ⟨i, hc, bt_zero cs χ hc⟩
  have h2 : (∃ i, χ.colour i = true ∧ bt χ y = -simpleRoot i) ↔ y.1 = χ.order + 1 := by
    constructor
    · rintro ⟨i, hi, h⟩
      have := hp.2.1 i hi
      simp only at this
      rw [← h, ly] at this; exact this
    · intro h
      obtain ⟨t, i⟩ := y
      simp only at h; subst h
      have e := bt_top cs χ hM hst i
      refine ⟨st i, ?_, e⟩
      by_contra hc
      rw [Bool.not_eq_true] at hc
      have := hp.1 (st i) hc
      simp only at this
      rw [← e, ly] at this
      simp only at this
      omega
  unfold mm
  by_cases hc : x.1 = 0 ∨ y.1 = χ.order + 1
  · rw [ite_eq_left (hc.imp h1.2 h2.2), ite_eq_right (by omega)]
  · rw [ite_eq_right fun h => hc (h.imp h1.1 h2.1)]
    have hc1 : ¬ x.1 = 0 := fun h => hc (Or.inl h)
    have hc2 : ¬ y.1 = χ.order + 1 := fun h => hc (Or.inr h)
    by_cases hl : HXT41.levIdx χ (bt χ y) + 2 ≤ HXT41.levIdx χ (bt χ x)
    · rw [ite_eq_left hl]
      have := n2 cs χ hM hω hy hx (by omega) (by omega)
      exact max_eq_left (by linarith)
    · rw [ite_eq_right hl]
      refine max_eq_right ?_
      rcases (show x.1 - y.1 = 1 ∨ 0 ≤ y.1 - x.1 by omega) with h | h
      · have := n3 cs χ hM hω hy hx (Or.inl h)
        linarith
      · have := n1 cs χ hM hω hy hx h (by omega)
        linarith

theorem xv_step (b : B →₀ ℝ) : ρ (χ.prod true * χ.prod false) (xv χ b) = xv χ b - b := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  exact ((F49.BaseApi.xv_eq_iff16 cs χ b (xv χ b)).1 rfl).symm

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hω hk in
/-- an adjacent pair has the right inner product -/
theorem ok_of_adj {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ)) (h : mixedAdj cs χ ω k v w) : OK χ v w := by
  obtain ⟨a, y⟩ := v
  obtain ⟨b, y'⟩ := w
  obtain ⟨ha, g, hg⟩ := (F44.Vert.mem_verts_cpf cs χ _).1 hv
  obtain ⟨hb, g', hg'⟩ := (F44.Vert.mem_verts_cpf cs χ _).1 hw
  simp only at ha hg hb hg'
  subst hg; subst hg'
  obtain ⟨u, h1, h2⟩ := (F79.Base.mixIff cs hM χ ω hω k hk ha hb g g').1 h
  unfold OK
  simp only
  rw [← h1, ← h2, F16.Glue.geometricForm_geometricRepresentation, mm_lev cs χ hM hω ha hb]
  by_cases hl : HXT41.levIdx χ b + 2 ≤ HXT41.levIdx χ a
  · rw [ite_eq_left hl, ite_eq_left hl, pow_one, xv_step, map_sub]; ring
  · rw [ite_eq_right hl, ite_eq_right hl, pow_zero, F16.Glue.geometricRepresentation_one_apply, sub_self]

include hM hω in
theorem facet_card {s : Finset (CPFVtx B)} : s ∈ F1.facets (cpf cs χ) ↔ s ∈ cpf cs χ ∧ s.card = Fintype.card B := by
  have hc : ∀ s ∈ F1.facets (cpf cs χ), s.card = Fintype.card B := by
    intro s hs
    obtain ⟨C, hC, u, rfl⟩ := (F74.Act.mem_facets_cpf_iff cs χ s).1 hs
    rw [Finset.card_image_of_injective _ fun a b h => congrArg CPFVtx.root h]
    exact F79.Base.clusterPure cs χ C hC
  refine ⟨fun h => ⟨(Finset.mem_filter.1 h).1, hc s h⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨t, ht, hst⟩ := F74.Act.exists_facet_cpf cs χ h1
  rwa [Finset.eq_of_subset_of_card_le hst (by rw [hc t ht, h2])]

include hM hω hk in
/-- two facets are completely adjacent if and only if all cross pairs have the right inner product -/
theorem adj_iff_ok {s t : Finset (CPFVtx B)} (hs : s ∈ F1.facets (cpf cs χ)) (ht : t ∈ F1.facets (cpf cs χ)) :
    (∀ v ∈ s, ∀ w ∈ t, mixedAdj cs χ ω k v w) ↔ ∀ v ∈ s, ∀ w ∈ t, OK χ v w := by
  have hX := F16.cpf_isComplex cs χ
  have hv : ∀ {s}, s ∈ F1.facets (cpf cs χ) → ∀ v ∈ s, v ∈ verts (cpf cs χ) := fun h v hv =>
    F18.JoinApi.face_subset_verts _ hX _ (Finset.mem_filter.1 h).1 hv
  refine ⟨fun h v h1 w h2 => ok_of_adj cs χ hM hω hk (hv hs v h1) (hv ht w h2) (h v h1 w h2), fun h => ?_⟩
  obtain ⟨C, hC, g, rfl⟩ := (F74.Act.mem_facets_cpf_iff cs χ s).1 hs
  obtain ⟨D, hD, g', rfl⟩ := (F74.Act.mem_facets_cpf_iff cs χ t).1 ht
  have hCa : ∀ a ∈ C, a ∈ aPos cs := fun a ha => ((F16.CpfApi.mem_gammaC_iff _ _).1 hC.1).1 ha
  have hDa : ∀ a ∈ D, a ∈ aPos cs := fun a ha => ((F16.CpfApi.mem_gammaC_iff _ _).1 hD.1).1 ha
  obtain ⟨r, hr⟩ := L90SPH.u1e B W M cs hM χ ω hω k hk C D hC hD
  have hadj : ∀ a ∈ C, ∀ b ∈ D, mixedAdj cs χ ω k ⟨a, ρ g (xv χ a)⟩ ⟨b, ρ (g * r) (xv χ b)⟩ := by
    intro a ha b hb
    obtain ⟨q, i, j, p1, p2, h1, h2, h3, h4⟩ := hr a ha b hb
    refine ⟨q * g⁻¹, i, j, p1, p2, h1, h2, ?_, ?_⟩
    · simp only at h3 ⊢
      rw [← mulA, inv_mul_cancel_right]; exact h3
    · simp only at h4 ⊢
      rw [← mulA, mul_assoc, inv_mul_cancel_left, mulA]; exact h4
  have hmem : ∀ {a : B →₀ ℝ} (u : W), a ∈ aPos cs → (⟨a, ρ u (xv χ a)⟩ : CPFVtx B) ∈ verts (cpf cs χ) := fun u ha =>
    (F44.Vert.mem_verts_cpf cs χ _).2 ⟨ha, u, rfl⟩
  have key : ∀ b ∈ D, ρ (g * r) (xv χ b) = ρ g' (xv χ b) := by
    intro b hb
    have e : ∀ a ∈ C, bf (xv χ a) (ρ g⁻¹ (ρ (g * r) (xv χ b) - ρ g' (xv χ b))) = 0 := by
      intro a ha
      have h1 := ok_of_adj cs χ hM hω hk (hmem g (hCa a ha)) (hmem (g * r) (hDa b hb)) (hadj a ha b hb)
      have h2 := h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      unfold OK at h1 h2
      simp only at h1 h2
      rw [← F16.Glue.geometricForm_geometricRepresentation cs g, ← mulA, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply, map_sub]
      linarith
    have hsp := F79.Base.clusterSpans cs hM χ C hC
    have hz : ∀ v, bf v (ρ g⁻¹ (ρ (g * r) (xv χ b) - ρ g' (xv χ b))) = 0 := by
      intro v
      have hv : v ∈ Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) := by rw [hsp]; trivial
      induction hv using Submodule.span_induction with
      | mem x hx => obtain ⟨a, ha, rfl⟩ := hx; exact e a ha
      | zero => simp
      | add x y _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
      | smul c x _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
    have h0 : ρ g⁻¹ (ρ (g * r) (xv χ b) - ρ g' (xv χ b)) = 0 := (F61.RankApi.form_nondeg cs).2 _ hz
    have h1 := congrArg (ρ g) h0
    rw [← mulA, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply, map_zero] at h1
    exact sub_eq_zero.1 h1
  intro v hv w hw
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
  have := hadj a ha b hb
  rwa [key b hb] at this

include hM hω hk in

theorem mem_Xi {c : Finset (XiVtx B)} : c ∈ Xi cs χ ω k ↔ ∃ s ∈ cpf cs χ, ∃ t ∈ cpf cs χ, s.card = Fintype.card B ∧ t.card = Fintype.card B ∧
    (∀ v ∈ s, ∀ w ∈ t, OK χ v w) ∧ ∀ v ∈ c, v.vtx ∈ if v.half then t else s := by
  classical
  unfold Xi xiFacets
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists, Finset.mem_powerset]
  constructor
  · rintro ⟨_, ⟨s, t, ⟨⟨hs, ht⟩, ha⟩, rfl⟩, hc⟩
    have h1 := (facet_card cs χ hM hω).1 hs
    have h2 := (facet_card cs χ hM hω).1 ht
    refine ⟨s, h1.1, t, h2.1, h1.2, h2.2, (adj_iff_ok cs χ hM hω hk hs ht).1 ha, fun v hv => ?_⟩
    rcases Finset.mem_union.1 (hc hv) with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h; exact hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h; exact hx
  · rintro ⟨s, hs, t, ht, h1, h2, ha, hc⟩
    have hs' := (facet_card cs χ hM hω).2 ⟨hs, h1⟩
    have ht' := (facet_card cs χ hM hω).2 ⟨ht, h2⟩
    refine ⟨_, ⟨s, t, ⟨⟨hs', ht'⟩, (adj_iff_ok cs χ hM hω hk hs' ht').2 ha⟩, rfl⟩, fun v hv => ?_⟩
    have := hc v hv
    obtain ⟨b, x⟩ := v
    cases b
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ this)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ this)

end Irr

end FANLINKD

namespace FANLINKD
set_option linter.unusedSectionVars false

open F1 F16 F74 F18 FANPLACE FANJOIN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Para
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-- a vector orthogonal to all `α_{e k}` is orthogonal to the image of `e` -/
theorem perp_map {B' : Type} (e : B' → B) (w : B →₀ ℝ) (hw : ∀ k, bf (simpleRoot (e k)) w = 0) (u : B' →₀ ℝ) : bf (Finsupp.mapDomain e u) w = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hf, hg, add_zero]
  | single j a =>
    have : (Finsupp.mapDomain e (Finsupp.single j a) : B →₀ ℝ) = a • simpleRoot (e j) := by
      rw [Finsupp.mapDomain_single]; unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, LinearMap.smul_apply, hw, smul_zero]

/-- the form of two vectors of the image of `e` -/
theorem form_map {B' : Type} {M' : CoxeterMatrix B'} (e : B' → B) (hM : ∀ k l, M' k l = M (e k) (e l)) (u v : B' →₀ ℝ) :
    bf (Finsupp.mapDomain e u) (Finsupp.mapDomain e v) = F16.CoxeterMatrix.geometricForm M' u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hf, hg, map_add, LinearMap.add_apply]
  | single j a =>
    have h1 : (Finsupp.mapDomain e (Finsupp.single j a) : B →₀ ℝ) = a • simpleRoot (e j) := by
      rw [Finsupp.mapDomain_single]; unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : (Finsupp.single j a : B' →₀ ℝ) = a • simpleRoot j := by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, h2, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, F49.BaseApi.form_mapDomain e hM]

/-- the number `m` and the excess rule pass to a part of the diagram; `z` moves the vectors, and the difference of the two base vectors is orthogonal to
the part -/
theorem ok_para {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs')
    (e : B' → B) (he : Function.Injective e) (hM : ∀ k l, M' k l = M (e k) (e l)) (hc : ∀ k, χ'.colour k = χ.colour (e k)) (z : W) (p q : CPFVtx B') :
    OK χ ⟨Finsupp.mapDomain e p.root, ρ z (Finsupp.mapDomain e p.pt + (xv χ (Finsupp.mapDomain e p.root) - Finsupp.mapDomain e (xv χ' p.root)))⟩
      ⟨Finsupp.mapDomain e q.root, ρ z (Finsupp.mapDomain e q.pt + (xv χ (Finsupp.mapDomain e q.root) - Finsupp.mapDomain e (xv χ' q.root)))⟩ ↔ OK χ' p q := by
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  have ho : ∀ c : B' →₀ ℝ, ∃ d : B →₀ ℝ, (∀ u : B' →₀ ℝ, bf (Finsupp.mapDomain e u) d = 0) ∧ xv χ (Finsupp.mapDomain e c) = Finsupp.mapDomain e (xv χ' c) + d :=
    fun c => ⟨xv χ (Finsupp.mapDomain e c) - Finsupp.mapDomain e (xv χ' c),
      perp_map e _ fun k => F58.XjApi.xv_decomp cs χ cs' χ' e he hM hc c k, by abel⟩
  obtain ⟨d, hd, ea⟩ := ho a
  obtain ⟨d', hd', eb⟩ := ho b
  have hs : ∀ u v, bf u v = bf v u := fun u v => F16.Glue.geometricForm_comm u v
  have hm : mm χ (Finsupp.mapDomain e a) (Finsupp.mapDomain e b) = mm χ' a b := by
    classical
    have h1 : (∃ i, χ.colour i = false ∧ Finsupp.mapDomain e a = -simpleRoot i) ↔ ∃ i, χ'.colour i = false ∧ a = -simpleRoot i := by
      constructor
      · rintro ⟨i, hi, h⟩
        obtain ⟨i', rfl, h'⟩ := (F49.ProdApiAuxBlock.mapDomain_eq_neg_simpleRoot_iff he a i).1 h
        exact ⟨i', (hc i').trans hi, h'⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨e i, (hc i).symm.trans hi, (F49.ProdApiAuxBlock.mapDomain_eq_neg_simpleRoot_iff he a _).2 ⟨i, rfl, h⟩⟩
    have h2 : (∃ i, χ.colour i = true ∧ Finsupp.mapDomain e b = -simpleRoot i) ↔ ∃ i, χ'.colour i = true ∧ b = -simpleRoot i := by
      constructor
      · rintro ⟨i, hi, h⟩
        obtain ⟨i', rfl, h'⟩ := (F49.ProdApiAuxBlock.mapDomain_eq_neg_simpleRoot_iff he b i).1 h
        exact ⟨i', (hc i').trans hi, h'⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨e i, (hc i).symm.trans hi, (F49.ProdApiAuxBlock.mapDomain_eq_neg_simpleRoot_iff he b _).2 ⟨i, rfl, h⟩⟩
    have h3 : bf (xv χ (Finsupp.mapDomain e a)) (Finsupp.mapDomain e b) = F16.CoxeterMatrix.geometricForm M' (xv χ' a) b := by
      rw [ea, map_add, LinearMap.add_apply, form_map e hM, hs d, hd, add_zero]
    unfold mm
    rw [h3]
    by_cases hx : (∃ i, χ'.colour i = false ∧ a = -simpleRoot i) ∨ ∃ i, χ'.colour i = true ∧ b = -simpleRoot i
    · rw [ite_eq_left hx, ite_eq_left (hx.imp h1.2 h2.2)]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx (h.imp h1.1 h2.1)]
  unfold OK
  simp only
  rw [hm, F16.Glue.geometricForm_geometricRepresentation, ea, eb, add_sub_cancel_left, add_sub_cancel_left]
  have h4 : ∀ u v : B' →₀ ℝ, bf (Finsupp.mapDomain e u + d) (Finsupp.mapDomain e v + d') = F16.CoxeterMatrix.geometricForm M' u v + bf d d' := by
    intro u v
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, form_map e hM, hd', hs d (Finsupp.mapDomain e v), hd]
    ring
  rw [h4, h4, add_sub_add_right_eq_sub]

/-- the block map of a component keeps the excess rule -/
theorem ok_block {pres : ParaPres B W} (h : F49.ProdApiAuxBlock.PD cs χ pres) (j : Fin pres.r) (p q : CPFVtx (pres.Q j).B) :
    OK χ (F49.ProdApi.iotaMap pres (toLex ⟨j, p⟩)) (F49.ProdApi.iotaMap pres (toLex ⟨j, q⟩)) ↔ OK (pres.Q j).chi p q := by
  have := ok_para cs χ (pres.Q j).cs (pres.Q j).chi (pres.e j) (h.e_inj j) (h.mat j) (h.col j) 1 p q
  rw [← this, F49.ProdApi.iotaMap_toLex, F49.ProdApi.iotaMap_toLex, F49.ProdApiAuxBlock.xv_block h, F49.ProdApiAuxBlock.xv_block h, sub_self, sub_self, add_zero, add_zero,
    F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]

/-- two vertices of different components always satisfy the excess rule -/
theorem ok_cross {pres : ParaPres B W} (h : F49.ProdApiAuxBlock.PD cs χ pres) {j j' : Fin pres.r} (hj : j ≠ j') (p : CPFVtx (pres.Q j).B) (q : CPFVtx (pres.Q j').B) :
    OK χ (F49.ProdApi.iotaMap pres (toLex ⟨j, p⟩)) (F49.ProdApi.iotaMap pres (toLex ⟨j', q⟩)) := by
  classical
  have h0 : ∀ u v, bf (Finsupp.mapDomain (pres.e j) u) (Finsupp.mapDomain (pres.e j') v) = 0 := fun u v =>
    perp_map _ _ (fun i => F49.ProdApiAuxBlock.form_cross h hj i v) u
  rw [F49.ProdApi.iotaMap_toLex, F49.ProdApi.iotaMap_toLex]
  unfold OK mm
  simp only
  rw [F49.ProdApiAuxBlock.xv_block h, F49.ProdApiAuxBlock.xv_block h, h0, h0, h0, sub_self, neg_zero, max_self, ite_self]

/-- the pairs with the standard vertex -/
theorem mm_neg_left (l : B) {b : B →₀ ℝ} (hb : b l = 0) : mm χ (-simpleRoot l) b = 0 := by
  classical
  unfold mm
  by_cases hx : (∃ i, χ.colour i = false ∧ -simpleRoot l = -simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ b = -simpleRoot i
  · rw [ite_eq_left hx]
  rw [ite_eq_right hx]
  have hl : χ.colour l = true := by
    by_contra hc
    rw [Bool.not_eq_true] at hc
    exact hx (Or.inl ⟨l, hc, rfl⟩)
  have hp := ((F58.SpanApi.span_perp cs χ {l} true fun i hi => by rw [Finset.mem_singleton.1 hi, hl]).1 l (Finset.mem_singleton_self l)).2.1
  simp only [ite_true, F16.Glue.geometricRepresentation_one_apply] at hp
  have : bf (xv χ (-simpleRoot l)) b = 0 := by
    rw [F16.Glue.geometricForm_comm]
    have e : b = ∑ j, b j • (simpleRoot j : B →₀ ℝ) := by
      unfold simpleRoot
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact (Finsupp.univ_sum_single b).symm
    rw [e, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    by_cases hj : j = l
    · rw [hj, hb, zero_smul]
    · rw [hp j (by rwa [Finset.mem_singleton]), smul_zero]
  rw [this, neg_zero, max_self]

theorem mm_neg_right (l : B) {a : B →₀ ℝ} (ha : a l = 0) : mm χ a (-simpleRoot l) = 0 := by
  classical
  unfold mm
  by_cases hx : (∃ i, χ.colour i = false ∧ a = -simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ -simpleRoot l = -simpleRoot i
  · rw [ite_eq_left hx]
  rw [ite_eq_right hx]
  have hl : χ.colour l = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    exact hx (Or.inr ⟨l, hc, rfl⟩)
  rw [map_neg, F16.Glue.geometricForm_comm, (F44.form_xv cs χ a).1 l hl, ha, zero_div, neg_zero, neg_zero, max_self]

theorem mm_neg_self (l : B) : mm χ (-simpleRoot l) (-simpleRoot l) = 0 := by
  classical
  unfold mm
  refine ite_eq_left ?_
  cases h : χ.colour l
  · exact Or.inl ⟨l, h, rfl⟩
  · exact Or.inr ⟨l, h, rfl⟩

end Para

section Std
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-- the standard vertex over the node `l` -/
noncomputable def v0 (l : B) : CPFVtx B := ⟨-simpleRoot l, xv χ (-simpleRoot l)⟩

theorem std (l : B) {r : ℕ} (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B) (hcomp : IsComps χ l Q e) :
    ∃ (y : W) (iota : ∀ j, (Q j).G →* W) (Φ : (Σₗ j : Fin r, CPFVtx (Q j).B) → CPFVtx B), IsParaPres cs χ {v0 cs χ l} ⟨r, Q, y, e, iota⟩ ∧
    Set.BijOn Φ (verts (joinF fun j => cpf (Q j).cs (Q j).chi)) (verts (link (cpf cs χ) {v0 cs χ l})) ∧
    (∀ t ⊆ verts (joinF fun j => cpf (Q j).cs (Q j).chi), t ∈ (joinF fun j => cpf (Q j).cs (Q j).chi) ↔ t.image Φ ∈ link (cpf cs χ) {v0 cs χ l}) ∧
    (∀ g : ∀ j, (Q j).G, ∀ (j : Fin r), ∀ p ∈ verts (cpf (Q j).cs (Q j).chi), Φ (toLex ⟨j, act (Q j).cs (g j) p⟩) = act cs (pelt ⟨r, Q, y, e, iota⟩ g) (Φ (toLex ⟨j, p⟩))) ∧
    (∀ (j : Fin r) (p q : CPFVtx (Q j).B), OK χ (Φ (toLex ⟨j, p⟩)) (Φ (toLex ⟨j, q⟩)) ↔ OK (Q j).chi p q) ∧
    (∀ (j j' : Fin r) (p : CPFVtx (Q j).B) (q : CPFVtx (Q j').B), j ≠ j' → OK χ (Φ (toLex ⟨j, p⟩)) (Φ (toLex ⟨j', q⟩))) ∧
    (∀ x ∈ verts (link (cpf cs χ) {v0 cs χ l}), OK χ (v0 cs χ l) x ∧ OK χ x (v0 cs χ l)) ∧ OK χ (v0 cs χ l) (v0 cs χ l) := by
  obtain ⟨hmatQ, hcolQ, hinjQ, hcrossQ, hcovQ⟩ := hcomp
  obtain ⟨C, hC⟩ : ∃ C : Finset B, C = Finset.univ.erase l := ⟨_, rfl⟩
  have hmemC : ∀ k, k ∈ C ↔ k ≠ l := by
    intro k
    rw [hC, Finset.mem_erase]
    exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ k⟩⟩
  obtain ⟨G, instG, MC, csC, ι, hMC, hιs, hιinj⟩ := F53.EmbApi.restrict_embed cs C
  have : Finite G := Finite.of_injective ι hιinj
  let χC : Bicolouring csC :=
    { colour := fun k => χ.colour k
      comm := fun i j h => by
        show csC.simple i * csC.simple j = csC.simple j * csC.simple i
        apply hιinj
        rw [map_mul, map_mul, hιs, hιs]
        exact (χ.comm i j h).eq }
  have hJ0 : ∀ i ∈ ({l} : Finset B), χ.colour i = χ.colour l := by
    intro i hi
    rw [Finset.mem_singleton.1 hi]
  have hrange : ∀ k, k ∉ ({l} : Finset B) ↔ ∃ k' : C, (k' : B) = k := by
    intro k
    rw [Finset.mem_singleton]
    constructor
    · intro hk
      exact ⟨⟨k, (hmemC k).2 hk⟩, rfl⟩
    · rintro ⟨k', rfl⟩
      exact (hmemC k'.1).1 k'.2
  have hσ : ({l} : Finset B).image (fun i => (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)) = {v0 cs χ l} := Finset.image_singleton _ _
  have he : Function.Injective (Subtype.val : C → B) := Subtype.val_injective
  have hiso := F58.psi_iso cs χ {l} (χ.colour l) hJ0 csC χC Subtype.val he hrange (fun k k' => hMC k k') (fun k => rfl)
  have hrec := F58.ProjApi.psi_record cs χ {l} (χ.colour l) hJ0 csC χC Subtype.val he hrange (fun k k' => hMC k k') (fun k => rfl) ι hιs
  have hfor := F58.ProjApi.act_formula cs χ {l} (χ.colour l) hJ0 csC χC Subtype.val he hrange (fun k k' => hMC k k') (fun k => rfl) ι hιs
  have hver := F58.LinkDescApi.link_verts cs χ {l} (χ.colour l) hJ0 csC χC Subtype.val he hrange (fun k k' => hMC k k') (fun k => rfl) ι hιs
  have hequiv := (F58.psi_equiv cs χ {l} (χ.colour l) hJ0 csC χC Subtype.val he hrange (fun k k' => hMC k k') (fun k => rfl) ι hιs).2
  have hstabJ0 := F49.stab_sigmaJ0 cs χ {l} (χ.colour l) hJ0
  have hsp := (F58.span_perp cs χ {l} (χ.colour l) hJ0).1 l (Finset.mem_singleton_self l)
  have hok := ok_para cs χ csC χC Subtype.val he (fun k k' => hMC k k') (fun k => rfl)
  simp only [hσ] at hiso hver hequiv hstabJ0
  obtain ⟨z, hz⟩ : ∃ z : W, z = if χ.colour l = true then 1 else (List.map cs.simple ({l} : Finset B).toList).prod := ⟨_, rfl⟩
  rw [← hz] at hsp hstabJ0
  simp only [← hz] at hrec hfor hver hequiv
  -- the explicit inverse of the projection
  let Ph : CPFVtx C → CPFVtx B := fun p =>
    ⟨Finsupp.mapDomain Subtype.val p.root, ρ z (Finsupp.mapDomain Subtype.val p.pt + (xv χ (Finsupp.mapDomain Subtype.val p.root) - Finsupp.mapDomain Subtype.val (xv χC p.root)))⟩
  have hPh : ∀ (q' : G) (b' : C →₀ ℝ), Ph ⟨b', F16.CoxeterSystem.geometricRepresentation csC q' (xv χC b')⟩ =
      ⟨Finsupp.mapDomain Subtype.val b', ρ (z * ι q' * z⁻¹) (xv χ (Finsupp.mapDomain Subtype.val b'))⟩ := fun q' b' =>
    congrArg (CPFVtx.mk _) (hfor q' b').symm
  have hvC : ∀ p : CPFVtx C, p ∈ verts (cpf csC χC) ↔ ∃ b' ∈ aPos csC, ∃ q' : G, p = ⟨b', F16.CoxeterSystem.geometricRepresentation csC q' (xv χC b')⟩ := by
    intro p
    rw [F44.Vert.mem_verts_cpf]
    constructor
    · rintro ⟨h1, u, h2⟩; exact ⟨p.root, h1, u, by obtain ⟨a, y⟩ := p; exact congrArg (CPFVtx.mk a) h2⟩
    · rintro ⟨b', h1, u, rfl⟩; exact ⟨h1, u, rfl⟩
  have hinv : ∀ p ∈ verts (cpf csC χC), F58.psiJ0 cs (Subtype.val : C → B) {l} (χ.colour l) (Ph p) = p := by
    intro p hp
    obtain ⟨b', -, q', rfl⟩ := (hvC p).1 hp
    rw [hPh, hrec]
  have hmap : ∀ p ∈ verts (cpf csC χC), Ph p ∈ verts (link (cpf cs χ) {v0 cs χ l}) := by
    intro p hp
    obtain ⟨b', hb', q', rfl⟩ := (hvC p).1 hp
    rw [hPh]
    exact (hver _).2 ⟨b', hb', q', rfl⟩
  have hbij : Set.BijOn Ph (verts (cpf csC χC)) (verts (link (cpf cs χ) {v0 cs χ l})) := by
    refine ⟨fun p hp => hmap p hp, fun p hp q hq h => ?_, fun v hv => ?_⟩
    · rw [← hinv p hp, ← hinv q hq, h]
    · obtain ⟨b', hb', q', rfl⟩ := (hver v).1 hv
      exact ⟨_, (hvC _).2 ⟨b', hb', q', rfl⟩, hPh q' b'⟩
  have hface : ∀ t ⊆ verts (cpf csC χC), t ∈ cpf csC χC ↔ t.image Ph ∈ link (cpf cs χ) {v0 cs χ l} := by
    intro t ht
    rw [hiso.2.1 (t.image Ph) (fun v hv => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv; exact hmap p (ht hp)), Finset.image_image]
    have : t.image (F58.psiJ0 cs (Subtype.val : C → B) {l} (χ.colour l) ∘ Ph) = t := by
      conv_rhs => rw [← Finset.image_id (s := t)]
      exact Finset.image_congr fun p hp => hinv p (ht hp)
    rw [this]
  -- the components
  let e1 : ∀ j, (Q j).B → C := fun j a => ⟨e j a, (hmemC _).2 ((hcovQ _).2 ⟨j, a, rfl⟩)⟩
  have hmat1 : ∀ j a a', (Q j).M a a' = MC (e1 j a) (e1 j a') := fun j a a' => by rw [hmatQ, hMC]
  have hinj1 : Function.Injective (fun p : Σ j, (Q j).B => e1 p.1 p.2) := fun p p' h => hinjQ (congrArg Subtype.val h)
  have hcross1 : ∀ j j' a a', j ≠ j' → MC (e1 j a) (e1 j' a') = 2 := fun j j' a a' h => by rw [hMC]; exact hcrossQ j j' a a' h
  have hcov1 : ∀ b : C, ∃ j a, e1 j a = b := fun b => by
    obtain ⟨j, a, h⟩ := (hcovQ b).1 ((hmemC _).1 b.2)
    exact ⟨j, a, Subtype.ext h⟩
  have hlift : ∀ j, ∃ φ : (Q j).G →* G, ∀ a, φ ((Q j).cs.simple a) = csC.simple (e1 j a) := fun j =>
    F49.BaseApi.exists_lift csC (Q j).cs (e1 j) (hmat1 j)
  choose φ hgen1 using hlift
  have hφinj : ∀ j, Function.Injective (φ j) := by
    intro j
    rw [injective_iff_map_eq_one]
    intro g hg
    have hej : Function.Injective (e1 j) := fun a a' h => by
      have := @hinj1 ⟨j, a⟩ ⟨j, a'⟩ h
      simpa using this
    apply F16.Glue.geometricRepresentation_injective (Q j).cs
    refine LinearMap.ext fun v => ?_
    have h1 := F49.BaseApi.transport_apply csC (Q j).cs (e1 j) (hmat1 j) (φ j) (hgen1 j) g v
    rw [hg, F16.Glue.geometricRepresentation_one_apply] at h1
    rw [F16.Glue.geometricRepresentation_one_apply]
    exact (Finsupp.mapDomain_injective hej h1).symm
  let pres1 : ParaPres C G := { r := r, Q := Q, y := 1, e := e1, iota := φ }
  have hPD : F49.ProdApiAuxBlock.PD csC χC pres1 := ⟨hgen1, hmat1, hcolQ, hinj1, hcross1, hcov1⟩
  have hprod := F49.prod_cpf csC χC pres1 hgen1 hmat1 hcolQ hinj1 hcross1 hcov1
  have hprod1 : Set.BijOn (F49.ProdApi.iotaMap pres1) (verts (cpfP pres1)) (verts (cpf csC χC)) := hprod.1
  have hprod2 : ∀ t ⊆ verts (cpfP pres1), t ∈ cpfP pres1 ↔ t.image (F49.ProdApi.iotaMap pres1) ∈ cpf csC χC := hprod.2.1
  have hprod3 : ∀ (g : ∀ j, (pres1.Q j).G), ∀ x ∈ verts (cpfP pres1), F49.ProdApi.iotaMap pres1 (pact pres1 g x) = act csC (pelt pres1 g) (F49.ProdApi.iotaMap pres1 x) := hprod.2.2
  let pres : ParaPres B W :=
    { r := r, Q := Q, y := z, e := e, iota := fun k => (MulAut.conj z).toMonoidHom.comp (ι.comp (φ k)) }
  have hU : (⋃ j, Set.range (e j)) = (↑({l} : Finset B) : Set B)ᶜ := by
    ext k
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton]
    exact (hcovQ k).symm
  have hpelt : ∀ g : ∀ k, (pres1.Q k).G, pelt pres g = z * ι (pelt pres1 g) * z⁻¹ := by
    intro g
    have h := (map_list_prod ((MulAut.conj z).toMonoidHom.comp ι) (List.ofFn fun j => pres1.iota j (g j))).symm
    rw [List.map_ofFn] at h
    exact h
  have hactPh : ∀ (q' : G), ∀ p ∈ verts (cpf csC χC), Ph (act csC q' p) = act cs (z * ι q' * z⁻¹) (Ph p) := by
    intro q' p hp
    obtain ⟨b', -, u, rfl⟩ := (hvC p).1 hp
    have : act csC q' ⟨b', F16.CoxeterSystem.geometricRepresentation csC u (xv χC b')⟩ = ⟨b', F16.CoxeterSystem.geometricRepresentation csC (q' * u) (xv χC b')⟩ := by
      unfold act; rw [F16.Glue.geometricRepresentation_mul_apply]
    have e : z * ι (q' * u) * z⁻¹ = z * ι q' * z⁻¹ * (z * ι u * z⁻¹) := by rw [map_mul]; group
    rw [this, hPh, hPh, e]
    unfold act
    rw [F16.Glue.geometricRepresentation_mul_apply]
  refine ⟨z, fun k => (MulAut.conj z).toMonoidHom.comp (ι.comp (φ k)), Ph ∘ F49.ProdApi.iotaMap pres1, ⟨?_, hmatQ, hcolQ, hinjQ, hcrossQ, ?_, ?_⟩, hbij.comp hprod1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a
    show (MulAut.conj z) (ι (φ j ((Q j).cs.simple a))) = z * cs.simple (e j a) * z⁻¹
    rw [hgen1 j a, hιs, MulAut.conj_apply]
  · intro j
    show Function.Injective (fun x => (MulAut.conj z) (ι (φ j x)))
    exact (MulAut.conj z).injective.comp (hιinj.comp (hφinj j))
  · show stabF cs {v0 cs χ l} = (F16.parabolic cs (⋃ j, Set.range (e j))).map (MulAut.conj z).toMonoidHom
    rw [hU]
    exact hstabJ0
  · intro t ht
    have h1 : t.image (F49.ProdApi.iotaMap pres1) ⊆ verts (cpf csC χC) := fun v hv => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv; exact hprod1.mapsTo (ht hx)
    rw [← Finset.image_image, ← hface _ h1]
    exact hprod2 t ht
  · intro g j p hp
    have hx : (toLex ⟨j, p⟩ : PVtx pres1) ∈ verts (cpfP pres1) := (F49.ProdApi.mem_verts_cpfP (pres := pres1) j p).2 hp
    show Ph (F49.ProdApi.iotaMap pres1 (pact pres1 g (toLex ⟨j, p⟩))) = act cs (pelt pres g) _
    rw [hprod3 g _ hx, hactPh _ _ (hprod1.mapsTo hx), hpelt]; rfl
  · intro j p q
    exact (hok z _ _).trans (ok_block csC χC hPD j p q)
  · intro j j' p q hj
    exact (hok z _ _).2 (ok_cross csC χC hPD hj p q)
  · intro x hx
    obtain ⟨b', hb', q', rfl⟩ := (hver x).1 hx
    have hl0 : (Finsupp.mapDomain Subtype.val b' : B →₀ ℝ) l = 0 :=
      F58.LinkDescApi.mapDomain_J0 {l} Subtype.val hrange b' l (Finset.mem_singleton_self l)
    have hfix : ρ (z * ι q' * z⁻¹) (xv χ (-simpleRoot l)) = xv χ (-simpleRoot l) := by
      have h1 : z * ι q' * z⁻¹ ∈ stabF cs {v0 cs χ l} := by
        rw [hstabJ0]
        refine ⟨ι q', ?_, MulAut.conj_apply z _⟩
        have : ∀ g : G, ι g ∈ F16.parabolic cs (↑({l} : Finset B))ᶜ := by
          intro g
          induction g using CoxeterSystem.simple_induction_left csC with
          | one => rw [map_one]; exact one_mem _
          | mul_simple_left g k ih =>
            rw [map_mul, hιs]
            refine mul_mem (Subgroup.subset_closure ⟨k, ?_, rfl⟩) ih
            simp only [Set.mem_compl_iff, Finset.mem_coe]
            exact (hrange _).2 ⟨k, rfl⟩
        exact this q'
      have h2 : ({v0 cs χ l} : Finset (CPFVtx B)).image (act cs (z * ι q' * z⁻¹)) = {v0 cs χ l} := h1
      rw [Finset.image_singleton, Finset.singleton_inj] at h2
      exact congrArg CPFVtx.pt h2
    constructor
    · unfold OK v0
      simp only
      rw [mm_neg_left cs χ l hl0]
      nth_rewrite 1 [← hfix]
      rw [F16.Glue.geometricForm_geometricRepresentation, sub_self]
    · unfold OK v0
      simp only
      rw [mm_neg_right cs χ l hl0]
      nth_rewrite 1 [← hfix]
      rw [F16.Glue.geometricForm_geometricRepresentation, sub_self]
  · unfold OK v0
    simp only
    rw [mm_neg_self, sub_self]

end Std

end FANLINKD

namespace FANLINKD
set_option linter.unusedSectionVars false

open F1 F16 F74 F18 FANPLACE FANJOIN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section JoinGen
variable {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]

theorem join_mk (S : ∀ j, Finset (V j)) : ∃ U : Finset (Σₗ j, V j), (∀ j v, toLex (⟨j, v⟩ : Σ j, V j) ∈ U ↔ v ∈ S j) ∧ U.card = ∑ j, (S j).card := by
  refine ⟨(Finset.univ.sigma S).map toLex.toEmbedding, fun j v => ?_, by rw [Finset.card_map, Finset.card_sigma]⟩
  rw [F18.JoinApi.toLex_mem_map_iff, Finset.mem_sigma]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩

theorem lex_cases (x : Σₗ j, V j) : ∃ j v, x = toLex (⟨j, v⟩ : Σ j, V j) := ⟨(ofLex x).1, (ofLex x).2, by simp⟩

theorem join_fib (U : Finset (Σₗ j, V j)) : ∃ S : ∀ j, Finset (V j), (∀ j v, toLex (⟨j, v⟩ : Σ j, V j) ∈ U ↔ v ∈ S j) ∧ U.card = ∑ j, (S j).card := by
  classical
  have hS : ∀ j, ∃ s : Finset (V j), ∀ v, toLex (⟨j, v⟩ : Σ j, V j) ∈ U ↔ v ∈ s := fun j => by
    have hfin : {v : V j | toLex (⟨j, v⟩ : Σ j, V j) ∈ U}.Finite :=
      Set.Finite.preimage (f := fun v : V j => toLex (⟨j, v⟩ : Σ j, V j)) (fun a _ b _ h => F18.JoinApi.toLex_mk_inj_same.1 h) U.finite_toSet
    exact ⟨hfin.toFinset, fun v => by rw [Set.Finite.mem_toFinset]; exact Iff.rfl⟩
  choose S hS using hS
  obtain ⟨U', h1, h2⟩ := join_mk S
  have : U = U' := by
    ext x
    obtain ⟨j, v, rfl⟩ := lex_cases x
    rw [hS, h1]
  exact ⟨S, hS, by rw [this, h2]⟩
end JoinGen

section Link
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable {r : ℕ} {Q : Fin r → CoxFactor}

/-- the join of the complexes `CPF(P_j)` -/
noncomputable abbrev CJ (Q : Fin r → CoxFactor) : Finset (Finset (Σₗ j : Fin r, CPFVtx (Q j).B)) := joinF fun j => cpf (Q j).cs (Q j).chi

theorem CJ_verts (j : Fin r) (p : CPFVtx (Q j).B) : (toLex ⟨j, p⟩ : Σₗ j : Fin r, CPFVtx (Q j).B) ∈ verts (CJ Q) ↔ p ∈ verts (cpf (Q j).cs (Q j).chi) :=
  F18.mem_verts_joinF (fun j => cpf (Q j).cs (Q j).chi) (fun j => cpf_isComplex (Q j).cs (Q j).chi) j p

/-- what the proof uses of the map of part 2 -/
structure LM (v : CPFVtx B) (Φ : (Σₗ j : Fin r, CPFVtx (Q j).B) → CPFVtx B) : Prop where
  hv : v ∈ verts (cpf cs χ)
  bij : Set.BijOn Φ (verts (CJ Q)) (verts (link (cpf cs χ) {v}))
  face : ∀ t ⊆ verts (CJ Q), t ∈ CJ Q ↔ t.image Φ ∈ link (cpf cs χ) {v}
  same : ∀ (j : Fin r) (p q : CPFVtx (Q j).B), OK χ (Φ (toLex ⟨j, p⟩)) (Φ (toLex ⟨j, q⟩)) ↔ OK (Q j).chi p q
  cross : ∀ (j j' : Fin r) (p : CPFVtx (Q j).B) (q : CPFVtx (Q j').B), j ≠ j' → OK χ (Φ (toLex ⟨j, p⟩)) (Φ (toLex ⟨j', q⟩))
  okv : ∀ x ∈ verts (link (cpf cs χ) {v}), OK χ v x ∧ OK χ x v
  okvv : OK χ v v
  card : ∑ j, Fintype.card (Q j).B + 1 = Fintype.card B

variable {cs χ} {v : CPFVtx B} {Φ : (Σₗ j : Fin r, CPFVtx (Q j).B) → CPFVtx B} (H : LM cs χ v Φ)

theorem sub_verts {V : Type} [LinearOrder V] {X : Finset (Finset V)} (hX : IsComplex X) {s : Finset V} (hs : s ∈ X) {a : V} (ha : a ∈ s) : a ∈ verts X :=
  F18.JoinApi.face_subset_verts X hX s hs ha

include H in
theorem lk_cx : IsComplex (link (cpf cs χ) {v}) :=
  F1.Sphere.isComplex_link _ _ (cpf_isComplex cs χ) ((L90SPH.mem_verts_iff _ _).1 H.hv)

include H in
theorem lk_ne {x : CPFVtx B} (hx : x ∈ verts (link (cpf cs χ) {v})) : x ≠ v := by
  rw [L90SPH.mem_verts_iff, F1.Sphere.mem_link] at hx
  intro h
  exact Finset.disjoint_left.1 hx.2.1 (Finset.mem_singleton_self x) (Finset.mem_singleton.2 h)

include H in
/-- faces of the factors with the full number of vertices give such a face of `CPF(W)` through `v` -/
theorem glue (S : ∀ j, Finset (CPFVtx (Q j).B)) (hS : ∀ j, S j ∈ cpf (Q j).cs (Q j).chi) (cS : ∀ j, (S j).card = Fintype.card (Q j).B) :
    ∃ S' ∈ cpf cs χ, S'.card = Fintype.card B ∧ ∀ x, x ∈ S' ↔ x = v ∨ ∃ j p, p ∈ S j ∧ x = Φ (toLex ⟨j, p⟩) := by
  classical
  obtain ⟨U, hU, cU⟩ := join_mk S
  have hUJ : U ∈ CJ Q := (F18.mem_joinF_iff _ _).2 fun j => ⟨S j, hS j, fun p => hU j p⟩
  have hJ : IsComplex (CJ Q) := F18.joinF_isComplex _ fun j => cpf_isComplex (Q j).cs (Q j).chi
  have hUv : U ⊆ verts (CJ Q) := fun x hx => sub_verts hJ hUJ hx
  have h1 := (F1.Sphere.mem_link _ _ _).1 ((H.face U hUv).1 hUJ)
  refine ⟨U.image Φ ∪ {v}, h1.2.2, ?_, fun x => ?_⟩
  · rw [Finset.card_union_of_disjoint h1.2.1, Finset.card_image_of_injOn (H.bij.injOn.mono fun x hx => hUv hx), cU, Finset.card_singleton, ← H.card]
    congr 1; exact Finset.sum_congr rfl fun j _ => cS j
  · rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, or_comm]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, p, rfl⟩ := lex_cases x
      exact ⟨j, p, (hU j p).1 hx, rfl⟩
    · rintro ⟨j, p, hp, rfl⟩
      exact ⟨_, (hU j p).2 hp, rfl⟩

include H in
/-- a face of `CPF(W)` through `v` with the full number of vertices gives such faces of the factors -/
theorem cut {S' : Finset (CPFVtx B)} (hS' : S' ∈ cpf cs χ) (cS' : S'.card = Fintype.card B) (hv : v ∈ S') :
    ∃ S : ∀ j, Finset (CPFVtx (Q j).B), ∀ j, S j ∈ cpf (Q j).cs (Q j).chi ∧ (S j).card = Fintype.card (Q j).B ∧
      ∀ p, p ∈ S j ↔ p ∈ verts (cpf (Q j).cs (Q j).chi) ∧ Φ (toLex ⟨j, p⟩) ∈ S' := by
  classical
  have hE : S'.erase v ∈ link (cpf cs χ) {v} := by
    rw [F1.Sphere.mem_link]
    refine ⟨(cpf_isComplex cs χ).2 _ hS' _ (Finset.erase_subset _ _), Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _), ?_⟩
    rwa [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hv]
  have hEv : ∀ x ∈ S', x ≠ v → x ∈ verts (link (cpf cs χ) {v}) := fun x hx hne => sub_verts (lk_cx H) hE (Finset.mem_erase.2 ⟨hne, hx⟩)
  let U := (verts (CJ Q)).filter fun x => Φ x ∈ S'
  have hUv : U ⊆ verts (CJ Q) := Finset.filter_subset _ _
  have hUi : U.image Φ = S'.erase v := by
    ext x
    rw [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Finset.mem_filter] at hy
      exact ⟨lk_ne H (H.bij.mapsTo hy.1), hy.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy, rfl⟩ := H.bij.surjOn (hEv x h2 h1)
      exact ⟨y, Finset.mem_filter.2 ⟨hy, h2⟩, rfl⟩
  have hUJ : U ∈ CJ Q := (H.face U hUv).2 (by rw [hUi]; exact hE)
  obtain ⟨S, hS, cS⟩ := join_fib U
  have hSf : ∀ j, S j ∈ cpf (Q j).cs (Q j).chi := by
    intro j
    obtain ⟨t, ht, h⟩ := (F18.mem_joinF_iff _ _).1 hUJ j
    have : S j = t := by ext p; rw [← hS, h]
    rwa [this]
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin r)), (S j).card ≤ Fintype.card (Q j).B := by
    intro j _
    obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights (Q j).cs
    obtain ⟨t, ht, hst⟩ := F74.Act.exists_facet_cpf (Q j).cs (Q j).chi (hSf j)
    rw [← ((facet_card (Q j).cs (Q j).chi (Q j).irr hω).1 ht).2]
    exact Finset.card_le_card hst
  have hc : ∑ j, (S j).card = ∑ j, Fintype.card (Q j).B := by
    have h1 : U.card = (S'.erase v).card := by rw [← hUi, Finset.card_image_of_injOn (H.bij.injOn.mono fun x hx => hUv hx)]
    have h2 := Finset.card_erase_add_one hv
    have h3 := H.card
    omega
  have hc' := (Finset.sum_eq_sum_iff_of_le hle).1 hc
  refine ⟨S, fun j => ⟨hSf j, hc' j (Finset.mem_univ j), fun p => ?_⟩⟩
  rw [← hS, Finset.mem_filter, CJ_verts]

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
variable {ω' : ∀ j, (Q j).B → (Q j).B →₀ ℝ} {k' : ∀ j, ((Q j).B →₀ ℝ) → ZMod (2 * ((Q j).chi.order + 2))} (hd : IsData Q ω' k')

/-- the vertex map on the two copies -/
noncomputable def Psi (Φ : (Σₗ j : Fin r, CPFVtx (Q j).B) → CPFVtx B) (x : DVtx Q) : XiVtx B := ⟨(ofLex x).2.half, Φ (toLex ⟨(ofLex x).1, (ofLex x).2.vtx⟩)⟩

theorem Psi_lex (j : Fin r) (x : XiVtx (Q j).B) : Psi Φ (toLex ⟨j, x⟩) = ⟨x.half, Φ (toLex ⟨j, x.vtx⟩)⟩ := rfl

include hM hω hk in
theorem Xi_cx : IsComplex (Xi cs χ ω k) := (SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk).1

include hd in
theorem DJ_cx : IsComplex (DJ Q ω' k') := F18.joinF_isComplex _ fun j => Xi_cx (Q j).irr (hd j).1 (hd j).2

include hd in
theorem DJ_verts (j : Fin r) (x : XiVtx (Q j).B) : (toLex ⟨j, x⟩ : DVtx Q) ∈ verts (DJ Q ω' k') ↔ x ∈ verts (Xi (Q j).cs (Q j).chi (ω' j) (k' j)) :=
  F18.mem_verts_joinF (fun j => Xi (Q j).cs (Q j).chi (ω' j) (k' j)) (fun j => Xi_cx (Q j).irr (hd j).1 (hd j).2) j x

include hM hω hk in
theorem Xi_vtx {x : XiVtx B} (hx : x ∈ verts (Xi cs χ ω k)) : x.vtx ∈ verts (cpf cs χ) := by
  obtain ⟨S, hS, T, hT, -, -, -, h⟩ := (mem_Xi cs χ hM hω hk).1 ((L90SPH.mem_verts_iff _ _).1 hx)
  have := h x (Finset.mem_singleton_self x)
  split_ifs at this
  · exact sub_verts (cpf_isComplex cs χ) hT this
  · exact sub_verts (cpf_isComplex cs χ) hS this

include H hM hω hk hd in
theorem face_up {t : Finset (DVtx Q)} (ht : t ∈ DJ Q ω' k') : t.image (Psi Φ) ∪ two v ∈ Xi cs χ ω k := by
  classical
  have h := (F18.mem_joinF_iff _ _).1 ht
  choose s hs hts using h
  have h2 := fun j => (mem_Xi (Q j).cs (Q j).chi (Q j).irr (hd j).1 (hd j).2).1 (hs j)
  choose S hS T hT cS cT hOK hmem using h2
  obtain ⟨S', hS', cS', mS⟩ := glue H S hS cS
  obtain ⟨T', hT', cT', mT⟩ := glue H T hT cT
  have hlk : ∀ j p, p ∈ verts (cpf (Q j).cs (Q j).chi) → Φ (toLex ⟨j, p⟩) ∈ verts (link (cpf cs χ) {v}) := fun j p hp => H.bij.mapsTo ((CJ_verts j p).2 hp)
  refine (mem_Xi cs χ hM hω hk).2 ⟨S', hS', T', hT', cS', cT', ?_, ?_⟩
  · intro x hx y hy
    rcases (mS x).1 hx with rfl | ⟨j, p, hp, rfl⟩ <;> rcases (mT y).1 hy with rfl | ⟨j', q, hq, rfl⟩
    · exact H.okvv
    · exact (H.okv _ (hlk j' q (sub_verts (cpf_isComplex _ _) (hT j') hq))).1
    · exact (H.okv _ (hlk j p (sub_verts (cpf_isComplex _ _) (hS j) hp))).2
    · by_cases hj : j = j'
      · subst hj; exact (H.same j p q).2 (hOK j p hp q hq)
      · exact H.cross j j' p q hj
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, y, rfl⟩ := lex_cases y
      rw [Psi_lex]
      have := hmem j y ((hts j y).1 hy)
      simp only
      split_ifs at this ⊢
      · exact (mT _).2 (Or.inr ⟨j, _, this, rfl⟩)
      · exact (mS _).2 (Or.inr ⟨j, _, this, rfl⟩)
    · unfold two at hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa using (mS v).2 (Or.inl rfl)
      · simpa using (mT v).2 (Or.inl rfl)

include H hM hω hk hd in
theorem face_down {t : Finset (DVtx Q)} (htv : t ⊆ verts (DJ Q ω' k')) (ht : t.image (Psi Φ) ∪ two v ∈ Xi cs χ ω k) : t ∈ DJ Q ω' k' := by
  classical
  obtain ⟨S', hS', T', hT', cS', cT', hOK, hmem⟩ := (mem_Xi cs χ hM hω hk).1 ht
  have v1 : v ∈ S' := by simpa using hmem ⟨false, v⟩ (Finset.mem_union_right _ (by unfold two; simp))
  have v2 : v ∈ T' := by simpa using hmem ⟨true, v⟩ (Finset.mem_union_right _ (by unfold two; simp))
  obtain ⟨S, hS⟩ := cut H hS' cS' v1
  obtain ⟨T, hT⟩ := cut H hT' cT' v2
  obtain ⟨s, hs, -⟩ := join_fib t
  refine (F18.mem_joinF_iff _ _).2 fun j => ⟨s j, ?_, fun x => hs j x⟩
  refine (mem_Xi (Q j).cs (Q j).chi (Q j).irr (hd j).1 (hd j).2).2 ⟨S j, (hS j).1, T j, (hT j).1, (hS j).2.1, (hT j).2.1, ?_, ?_⟩
  · intro p hp q hq
    exact (H.same j p q).1 (hOK _ (((hS j).2.2 p).1 hp).2 _ (((hT j).2.2 q).1 hq).2)
  · intro x hx
    have h1 := (hs j x).2 hx
    have h2 := Xi_vtx (Q j).irr (hd j).1 (hd j).2 ((DJ_verts hd j x).1 (htv h1))
    have h3 := hmem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (Psi Φ) h1))
    rw [Psi_lex] at h3
    simp only at h3
    split_ifs at h3 ⊢
    · exact ((hT j).2.2 _).2 ⟨h2, h3⟩
    · exact ((hS j).2.2 _).2 ⟨h2, h3⟩

include H hM hω hk hd in
theorem Psi_verts {x : DVtx Q} (hx : x ∈ verts (DJ Q ω' k')) : Φ (toLex ⟨(ofLex x).1, (ofLex x).2.vtx⟩) ∈ verts (link (cpf cs χ) {v}) := by
  obtain ⟨j, x, rfl⟩ := lex_cases x
  exact H.bij.mapsTo ((CJ_verts j _).2 (Xi_vtx (Q j).irr (hd j).1 (hd j).2 ((DJ_verts hd j x).1 hx)))

include H hM hω hk hd in

theorem link_iso : two v ∈ Xi cs χ ω k ∧ IsIso (DJ Q ω' k') (link (Xi cs χ ω k) (two v)) (Psi Φ) := by
  classical
  have hX := Xi_cx hM hω hk
  have key : ∀ t ⊆ verts (DJ Q ω' k'), t ∈ DJ Q ω' k' ↔ t.image (Psi Φ) ∈ link (Xi cs χ ω k) (two v) := by
    intro t ht
    rw [F1.Sphere.mem_link]
    constructor
    · intro h
      have h1 := face_up H hM hω hk hd h
      refine ⟨hX.2 _ h1 _ Finset.subset_union_left, Finset.disjoint_left.2 fun x hx hx' => ?_, h1⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have h2 := lk_ne H (Psi_verts H hM hω hk hd (ht hy))
      unfold two at hx'
      rw [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with h | h
      · exact h2 (congrArg XiVtx.vtx h)
      · exact h2 (congrArg XiVtx.vtx h)
    · rintro ⟨-, -, h⟩
      exact face_down H hM hω hk hd ht h
  have h0 : two v ∈ Xi cs χ ω k := by
    have := face_up H hM hω hk hd (DJ_cx hd).1
    rwa [Finset.image_empty, Finset.empty_union] at this
  refine ⟨h0, ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun w hw => ?_⟩, key⟩
  · have h1 := (key {x} (Finset.singleton_subset_iff.2 hx)).1 ((L90SPH.mem_verts_iff _ _).1 hx)
    rw [Finset.image_singleton] at h1
    exact (L90SPH.mem_verts_iff _ _).2 h1
  · obtain ⟨j, x, rfl⟩ := lex_cases x
    obtain ⟨j', y, rfl⟩ := lex_cases y
    rw [Psi_lex, Psi_lex] at h
    have h1 : x.half = y.half := congrArg XiVtx.half h
    have h2 := H.bij.injOn ((CJ_verts j _).2 (Xi_vtx (Q j).irr (hd j).1 (hd j).2 ((DJ_verts hd j x).1 hx)))
      ((CJ_verts j' _).2 (Xi_vtx (Q j').irr (hd j').1 (hd j').2 ((DJ_verts hd j' y).1 hy))) (congrArg XiVtx.vtx h)
    have h3 := toLex_inj.1 h2
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h3
    obtain ⟨b, x⟩ := x
    obtain ⟨b', y⟩ := y
    simp only [heq_eq_eq] at h1 h4
    rw [h1, h4]
  · have hw1 := (F1.Sphere.mem_link _ _ _).1 ((L90SPH.mem_verts_iff _ _).1 hw)
    obtain ⟨S', hS', T', hT', -, -, -, hmem⟩ := (mem_Xi cs χ hM hω hk).1 hw1.2.2
    have v1 : v ∈ S' := by simpa using hmem ⟨false, v⟩ (Finset.mem_union_right _ (by unfold two; simp))
    have v2 : v ∈ T' := by simpa using hmem ⟨true, v⟩ (Finset.mem_union_right _ (by unfold two; simp))
    have hne : w.vtx ≠ v := by
      intro h
      refine Finset.disjoint_left.1 hw1.2.1 (Finset.mem_singleton_self w) ?_
      obtain ⟨b, x⟩ := w
      simp only at h; subst h
      unfold two
      cases b <;> simp
    have h1 := hmem w (Finset.mem_union_left _ (Finset.mem_singleton_self w))
    have h2 : ∃ F ∈ cpf cs χ, v ∈ F ∧ w.vtx ∈ F := by
      split_ifs at h1
      · exact ⟨T', hT', v2, h1⟩
      · exact ⟨S', hS', v1, h1⟩
    obtain ⟨F, hF, h3, h4⟩ := h2
    have h5 : w.vtx ∈ verts (link (cpf cs χ) {v}) := by
      rw [L90SPH.mem_verts_iff, F1.Sphere.mem_link]
      refine ⟨(cpf_isComplex cs χ).2 _ hF _ (Finset.singleton_subset_iff.2 h4), Finset.disjoint_singleton.2 hne, (cpf_isComplex cs χ).2 _ hF _ ?_⟩
      exact Finset.union_subset (Finset.singleton_subset_iff.2 h4) (Finset.singleton_subset_iff.2 h3)
    obtain ⟨y, hy, h6⟩ := H.bij.surjOn h5
    obtain ⟨j, p, rfl⟩ := lex_cases y
    refine ⟨toLex ⟨j, ⟨w.half, p⟩⟩, (DJ_verts hd j _).2 ?_, ?_⟩
    · exact (L90SPH.mem_verts_iff _ _).2 (single_mem (Q j).cs (Q j).chi (Q j).irr (hd j).1 (hd j).2 ((CJ_verts j p).1 hy) w.half)
    · rw [Psi_lex]; simp only; rw [h6]

end Link

end FANLINKD

namespace FANLINKD
set_option linter.unusedSectionVars false

open F1 F16 F74 F18 FANPLACE FANJOIN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- an injective map of the vertices that maps faces to faces is an automorphism -/
theorem self_iso {V : Type} [LinearOrder V] {X : Finset (Finset V)} (hX : IsComplex X) (Z : V → V) (hinj : Set.InjOn Z (verts X)) (hf : ∀ c ∈ X, c.image Z ∈ X) :
    IsIso X X Z := by
  classical
  have hsub : ∀ c ∈ X, c ⊆ verts X := F18.JoinApi.face_subset_verts X hX
  have himg : ∀ c c' : Finset V, c ⊆ verts X → c' ⊆ verts X → c.image Z = c'.image Z → c = c' := by
    intro c c' h h' e
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, e1⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem Z hx)
      rwa [← hinj (h' hy) (h hx) e1]
    · intro hx
      obtain ⟨y, hy, e1⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_image_of_mem Z hx)
      rwa [← hinj (h hy) (h' hx) e1]
  have hsurj : X.image (fun c => c.image Z) = X := by
    refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) (le_of_eq ?_)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc; exact hf d hd
    · exact (Finset.card_image_of_injOn fun c hc c' hc' e => himg c c' (hsub c hc) (hsub c' hc') e).symm
  have key : ∀ s ⊆ verts X, s ∈ X ↔ s.image Z ∈ X := by
    intro s hs
    refine ⟨hf s, fun h => ?_⟩
    rw [← hsurj] at h
    obtain ⟨d, hd, e⟩ := Finset.mem_image.1 h
    rwa [← himg d s (hsub d hd) hs e]
  have hm : ∀ x ∈ verts X, Z x ∈ verts X := by
    intro x hx
    have := hf _ ((L90SPH.mem_verts_iff _ _).1 hx)
    rw [Finset.image_singleton] at this
    exact (L90SPH.mem_verts_iff _ _).2 this
  refine ⟨⟨hm, hinj, ?_⟩, key⟩
  have hs : (verts X).image Z = verts X :=
    Finset.eq_of_subset_of_card_le (fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact hm x hx) (Finset.card_image_of_injOn hinj).ge
  intro y hy
  rw [← hs] at hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨x, hx, rfl⟩

theorem iso_comp {V V' V'' : Type} [LinearOrder V] [LinearOrder V'] [LinearOrder V''] {X : Finset (Finset V)} {Y : Finset (Finset V')} {Z : Finset (Finset V'')}
    {f : V → V'} {g : V' → V''} (hf : IsIso X Y f) (hg : IsIso Y Z g) : IsIso X Z (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun s hs => ?_⟩
  rw [hf.2 s hs, hg.2 (s.image f) (fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact hf.1.mapsTo (hs hx)), Finset.image_image]

section Gen
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable (hM : IsIrreducible M)

include hM in
theorem Rm_mem (m : ℕ) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : (Rx χ)^[m] v ∈ verts (cpf cs χ) := by
  induction m with
  | zero => exact hv
  | succ m ih => rw [Function.iterate_succ_apply']; exact F47.OptApi.rx_mem_verts cs χ ih

theorem act_mem (u : W) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : act cs u v ∈ verts (cpf cs χ) := by
  obtain ⟨h1, g, h2⟩ := (F44.Vert.mem_verts_cpf cs χ _).1 hv
  refine (F44.Vert.mem_verts_cpf cs χ _).2 ⟨h1, u * g, ?_⟩
  unfold act; simp only
  rw [h2, mulA]

include hM in
theorem Rm_act (m : ℕ) (u : W) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : (Rx χ)^[m] (act cs u v) = act cs u ((Rx χ)^[m] v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', ((FANRS.unitProof_FANRS B W M cs hM χ).2.2.1 u _ (Rm_mem cs χ hM m hv)).1]

include hM in
theorem Rm_inj (m : ℕ) {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ)) (h : (Rx χ)^[m] v = (Rx χ)^[m] w) : v = w := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    have h1 := (FANRS.unitProof_FANRS B W M cs hM χ).2.2.2
    have h2 : ∀ x ∈ verts (cpf cs χ), (Rx χ)^[χ.order + 1] (Rx χ x) = x := fun x hx => by
      rw [← Function.iterate_succ_apply]; exact (h1 x hx).2.2.2.2
    apply ih
    rw [← h2 _ (Rm_mem cs χ hM m hv), h, h2 _ (Rm_mem cs χ hM m hw)]

/-- the symmetry `R^m u` on the two copies -/
noncomputable def LL (m : ℕ) (u : W) (x : XiVtx B) : XiVtx B := ⟨x.half, (Rx χ)^[m] (act cs u x.vtx)⟩

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hω hk in
theorem LL_iso (m : ℕ) (u : W) : IsIso (Xi cs χ ω k) (Xi cs χ ω k) (LL cs χ m u) := by
  classical
  have hX := Xi_cx hM hω hk
  refine self_iso hX _ (fun x hx y hy h => ?_) fun c hc => ?_
  · have hx' := Xi_vtx hM hω hk hx
    have hy' := Xi_vtx hM hω hk hy
    have h1 : x.half = y.half := (XiVtx.mk.inj (show (⟨x.half, (Rx χ)^[m] (act cs u x.vtx)⟩ : XiVtx B) = ⟨y.half, (Rx χ)^[m] (act cs u y.vtx)⟩ from h)).1
    have h2 := Rm_inj cs χ hM m (act_mem cs χ u hx') (act_mem cs χ u hy') (XiVtx.mk.inj (show (⟨x.half, (Rx χ)^[m] (act cs u x.vtx)⟩ : XiVtx B) = ⟨y.half, (Rx χ)^[m] (act cs u y.vtx)⟩ from h)).2
    have h3 := congrArg (act cs u⁻¹) h2
    rw [HXP6KCONJAux.act_mul, HXP6KCONJAux.act_mul, inv_mul_cancel, F74.Def.act_one, F74.Def.act_one] at h3
    obtain ⟨b, x⟩ := x
    obtain ⟨b', y⟩ := y
    simp only at h1 h3
    rw [h1, h3]
  · induction m with
    | zero => exact L90SPH.Xi_act cs χ ω k u hc
    | succ m ih =>
      have h := FANZETA.Xi_zeta cs hM χ hω k hk (FANZETA.Xi_zeta cs hM χ hω k hk ih)
      rw [Finset.image_image, Finset.image_image] at h
      convert h using 2
      funext x
      obtain ⟨b, x⟩ := x
      unfold LL
      simp only [Function.comp_apply]
      rw [Function.iterate_succ_apply']
      cases b <;> rfl

theorem LL_two (m : ℕ) (u : W) (v : CPFVtx B) : (two v).image (LL cs χ m u) = two ((Rx χ)^[m] (act cs u v)) := by
  unfold two
  rw [Finset.image_insert, Finset.image_singleton]; rfl

variable {st : B → B} (hst : IsStar cs st)

include hst in
theorem cl_per (N : ℕ) (t : ℤ) (i : B) (y : B →₀ ℝ) : cl χ st (t + 2 * N * (χ.order + 2), i) y = cl χ st (t, i) y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← ih, ← cl_T cs χ hst (t + 2 * N * (χ.order + 2), i), ← cl_T cs χ hst (T cs χ st (t + 2 * N * (χ.order + 2), i)), neg_neg]
    unfold T
    simp only
    rw [stst cs hst]
    congr 2
    push_cast; ring

include hM hω hk hst in
theorem cl_iter (m : ℕ) (t : ℤ) (i : B) (hx : Pl χ (t, i)) (g : W) : (Rx χ)^[m] (cl χ st (t, i) (ρ g (ll χ ω (t, i)))) = cl χ st (t + 2 * m, i) (ρ g (ll χ ω (t, i))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    obtain ⟨g', hg'⟩ := orb_time cs χ (ω := ω) t (t + 2 * m) i g
    have hp : Pl χ (t + 2 * m, i) := by
      unfold Pl at hx ⊢
      rw [hx]; congr 1; exact propext (by simp only; omega)
    rw [hg', (sym_cl cs χ hM hω hst hk hp g').1]
    simp only
    congr 2
    push_cast; ring

include hM hω hk hst in
/-- each vertex over the node `i` comes from the standard vertex over `i` by a power of `R` and an element of `W` -/
theorem from_std (t : ℤ) (i : B) (g : W) (hx : Pl χ (t, i)) : ∃ (m : ℕ) (u : W), cl χ st (t, i) (ρ g (ll χ ω (t, i))) = (Rx χ)^[m] (act cs u (v0 cs χ i)) := by
  obtain ⟨t0, ht0, hp0, hr⟩ : ∃ t0 : ℤ, t0 % 2 = t % 2 ∧ Pl χ (t0, i) ∧ ∀ y, (cl χ st (t0, i) y).root = -simpleRoot i := by
    cases hc : χ.colour i
    · refine ⟨0, ?_, by unfold Pl; simp [hc], fun y => ?_⟩
      · unfold Pl at hx; rw [hc] at hx; simp only at hx
        have := of_decide_eq_false hx.symm; omega
      · rw [cl_window cs χ le_rfl (by simp only; omega)]; exact bt_zero cs χ hc
    · refine ⟨-1, ?_, by unfold Pl; simp [hc], fun y => ?_⟩
      · unfold Pl at hx; rw [hc] at hx; simp only at hx
        have := of_decide_eq_true hx.symm; omega
      · rw [← cl_T cs χ hst, show T cs χ st (-1, i) = ((χ.order : ℤ) + 1, st i) by unfold T; simp only; congr 1; ring,
          cl_window cs χ (by simp only; omega) (by simp only; omega)]
        simp only
        rw [bt_top cs χ hM hst, stst cs hst]
  obtain ⟨a, ha⟩ : ∃ a : ℤ, t = t0 + 2 * a := ⟨(t - t0) / 2, by omega⟩
  obtain ⟨m, N, hmN⟩ : ∃ m N : ℕ, (m : ℤ) = a + N * (χ.order + 2) := by
    refine ⟨(a + a.natAbs * (χ.order + 2)).toNat, a.natAbs, Int.toNat_of_nonneg ?_⟩
    have : (0 : ℤ) ≤ (a.natAbs : ℤ) * (χ.order + 1) := by positivity
    have h2 : -(a.natAbs : ℤ) ≤ a := by omega
    nlinarith
  obtain ⟨g', hg'⟩ := orb_time cs χ (ω := ω) t t0 i g
  have hv := cl_mem cs χ hM hω hst hp0 g'
  obtain ⟨-, u, hu⟩ := (F44.Vert.mem_verts_cpf cs χ _).1 hv
  refine ⟨m, u, ?_⟩
  have e1 : act cs u (v0 cs χ i) = cl χ st (t0, i) (ρ g' (ll χ ω (t0, i))) := by
    rw [hr] at hu
    unfold act v0
    simp only
    rw [← hu, ← hr (ρ g' (ll χ ω (t0, i)))]
  rw [e1, cl_iter cs χ hM hω hk hst m t0 i hp0 g', hg', ← cl_per cs χ hst N t i]
  congr 2
  rw [hmN, ha]; ring

theorem stab_one (v : CPFVtx B) (g : W) : g ∈ stabF cs {v} ↔ act cs g v = v := by
  change ({v} : Finset (CPFVtx B)).image (act cs g) = {v} ↔ _
  rw [Finset.image_singleton, Finset.singleton_inj]

include hM in
/-- the stabiliser of the moved vertex -/
theorem para_move (m : ℕ) (u : W) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) {r : ℕ} {Q : Fin r → CoxFactor} {y : W} {e : ∀ j, (Q j).B → B} {iota : ∀ j, (Q j).G →* W}
    (h : IsParaPres cs χ {v} ⟨r, Q, y, e, iota⟩) :
    IsParaPres cs χ {(Rx χ)^[m] (act cs u v)} ⟨r, Q, u * y, e, fun j => (MulAut.conj u).toMonoidHom.comp (iota j)⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun j i => ?_, h2, h3, h4, h5, fun j => (MulAut.conj u).injective.comp (h6 j), ?_⟩
  · show (MulAut.conj u) (iota j ((Q j).cs.simple i)) = u * y * cs.simple (e j i) * (u * y)⁻¹
    rw [show iota j ((Q j).cs.simple i) = y * cs.simple (e j i) * y⁻¹ from h1 j i, MulAut.conj_apply]; group
  · ext g
    have e1 : g ∈ stabF cs {(Rx χ)^[m] (act cs u v)} ↔ u⁻¹ * g * u ∈ stabF cs {v} := by
      rw [stab_one, stab_one, ← Rm_act cs χ hM m g (act_mem cs χ u hv)]
      constructor
      · intro h
        have h' := Rm_inj cs χ hM m (act_mem cs χ g (act_mem cs χ u hv)) (act_mem cs χ u hv) h
        have h3 := congrArg (act cs u⁻¹) h'
        rw [HXP6KCONJAux.act_mul, HXP6KCONJAux.act_mul, HXP6KCONJAux.act_mul, inv_mul_cancel, F74.Def.act_one] at h3
        exact h3
      · intro h
        congr 1
        have h3 := congrArg (act cs u) h
        rw [HXP6KCONJAux.act_mul] at h3
        rw [HXP6KCONJAux.act_mul, ← h3]; congr 1; group
    rw [e1, h7]
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      change (u * y) * x * (u * y)⁻¹ = g
      change y * x * y⁻¹ = u⁻¹ * g * u at h
      calc u * y * x * (u * y)⁻¹ = u * (y * x * y⁻¹) * u⁻¹ := by group
        _ = g := by rw [h]; group
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      change (u * y) * x * (u * y)⁻¹ = g at h
      change y * x * y⁻¹ = u⁻¹ * g * u
      rw [← h]; group

theorem pelt_move (u : W) {r : ℕ} {Q : Fin r → CoxFactor} {y : W} {e : ∀ j, (Q j).B → B} {iota : ∀ j, (Q j).G →* W} (g : ∀ j, (Q j).G) :
    pelt (⟨r, Q, u * y, e, fun j => (MulAut.conj u).toMonoidHom.comp (iota j)⟩ : ParaPres B W) g = u * pelt (⟨r, Q, y, e, iota⟩ : ParaPres B W) g * u⁻¹ := by
  have h := (map_list_prod (MulAut.conj u).toMonoidHom (List.ofFn fun j => iota j (g j))).symm
  rw [List.map_ofFn] at h
  exact h

theorem comps_card {l : B} {r : ℕ} {Q : Fin r → CoxFactor} {e : ∀ j, (Q j).B → B} (h : IsComps χ l Q e) : ∑ j, Fintype.card (Q j).B + 1 = Fintype.card B := by
  classical
  obtain ⟨-, -, h1, -, h2⟩ := h
  have h3 : (Finset.univ : Finset (Σ j, (Q j).B)).image (fun p => e p.1 p.2) = Finset.univ.erase l := by
    ext b
    rw [Finset.mem_erase, h2]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, and_true, Sigma.exists]
  have h4 := congrArg Finset.card h3
  rw [Finset.card_image_of_injective _ h1, Finset.card_univ, Fintype.card_sigma] at h4
  rw [h4, Finset.card_erase_add_one (Finset.mem_univ l), Finset.card_univ]

end Gen

theorem v0_mem {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (l : B) :
    v0 cs χ l ∈ verts (cpf cs χ) :=
  (F44.Vert.mem_verts_cpf cs χ _).2 ⟨(F16.mem_aPos cs _).2 (Or.inr ⟨l, rfl⟩), 1, (F16.Glue.geometricRepresentation_one_apply cs _).symm⟩

theorem link_thm : LINK := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω k hk st hst
  constructor
  · intro v hv
    obtain ⟨⟨t, i⟩, h1, h2, h3, h4, g, h5⟩ := vert_cl cs χ hM hω hst hv
    refine ⟨t, i, g, h1, ?_⟩
    rw [cl_window cs χ h2 h3, ← h5, ← h4]
  intro t i g hx v hv r Q e hcomp
  obtain ⟨m, u, hmu⟩ := from_std cs χ hM hω hk hst t i g hx
  rw [← hv] at hmu
  obtain ⟨y, iota, Φ, hP, hbij, hface, hact, hsame, hcross, hokv, hokvv⟩ := std cs χ i Q e hcomp
  have H : LM cs χ (v0 cs χ i) Φ := ⟨v0_mem cs χ i, hbij, hface, hsame, hcross, hokv, hokvv, comps_card cs χ hcomp⟩
  have hL := LL_iso cs χ hM hω hk m u
  have hX := Xi_cx hM hω hk
  have hd0 : ∃ ω' k', IsData Q ω' k' := by
    have h1 : ∀ j, ∃ ω', IsFundamentalWeights (Q j).M ω' := fun j => F9.Glue.exists_isFundamentalWeights (Q j).cs
    have h2 : ∀ j, ∃ k', IsDecoration (Q j).cs (Q j).chi k' := fun j => F78.decorationExists_glue _ _ _ (Q j).cs (Q j).irr (Q j).chi
    choose ω' h1 using h1
    choose k' h2 using h2
    exact ⟨ω', k', fun j => ⟨h1 j, h2 j⟩⟩
  have h2v : two (v0 cs χ i) ∈ Xi cs χ ω k := by
    obtain ⟨ω', k', hd⟩ := hd0
    exact (link_iso H hM hω hk hd).1
  have e2 : (two (v0 cs χ i)).image (LL cs χ m u) = two v := by rw [LL_two, hmu]
  refine ⟨by rw [hmu]; exact Rm_mem cs χ hM m (act_mem cs χ u (v0_mem cs χ i)), ?_, u * y, _, by rw [hmu]; exact para_move cs χ hM m u (v0_mem cs χ i) hP, ?_⟩
  · rw [← e2]
    exact (hL.2 _ (F18.JoinApi.face_subset_verts _ hX _ h2v)).1 h2v
  intro ω' k' hd
  have hI := (link_iso H hM hω hk hd).2
  have hT : IsIso (link (Xi cs χ ω k) (two (v0 cs χ i))) (link (Xi cs χ ω k) (two v)) (LL cs χ m u) := by
    have := F61.LinkTr.link_transport _ _ hX hX (LL cs χ m u) hL.1 hL.2 _ h2v
    rw [e2] at this
    exact this
  refine ⟨LL cs χ m u ∘ Psi Φ, iso_comp hI hT, fun x _ => rfl, fun a x hx => ?_⟩
  obtain ⟨j, x, rfl⟩ := lex_cases x
  have hxv := Xi_vtx (Q j).irr (hd j).1 (hd j).2 ((DJ_verts hd j x).1 hx)
  have hΦ := sub_verts (cpf_isComplex cs χ) ((F1.Sphere.mem_link _ _ _).1 ((L90SPH.mem_verts_iff _ _).1 (hbij.mapsTo ((CJ_verts j x.vtx).2 hxv)))).1 (Finset.mem_singleton_self _)
  rw [pelt_move u a]
  change LL cs χ m u ⟨x.half, Φ (toLex ⟨j, act (Q j).cs (a j) x.vtx⟩)⟩ = L90SPH.xiAct cs _ (LL cs χ m u ⟨x.half, Φ (toLex ⟨j, x.vtx⟩)⟩)
  rw [hact a j x.vtx hxv]
  unfold LL L90SPH.xiAct
  simp only
  rw [← Rm_act cs χ hM m _ (act_mem cs χ u hΦ), HXP6KCONJAux.act_mul, HXP6KCONJAux.act_mul, inv_mul_cancel_right]

theorem data_thm : DATA := by
  classical
  intro B W _ _ M _ _ cs hM χ
  refine ⟨ex_st cs, F9.Glue.exists_isFundamentalWeights cs, F78.decorationExists_glue B W M cs hM χ, fun i => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset B, C = Finset.univ.erase i := ⟨_, rfl⟩
  have hmemC : ∀ k, k ∈ C ↔ k ≠ i := by
    intro k
    rw [hC, Finset.mem_erase]
    exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ k⟩⟩
  obtain ⟨G, instG, MC, csC, ι, hMC, hιs, hιinj⟩ := F53.EmbApi.restrict_embed cs C
  have : Finite G := Finite.of_injective ι hιinj
  let χC : Bicolouring csC :=
    { colour := fun k => χ.colour k
      comm := fun i j h => by
        show csC.simple i * csC.simple j = csC.simple j * csC.simple i
        apply hιinj
        rw [map_mul, map_mul, hιs, hιs]
        exact (χ.comm i j h).eq }
  have hstab0 : stabF csC (∅ : Finset (CPFVtx C)) = (F16.parabolic csC ((Finset.univ : Finset C) : Set C)).map (MulAut.conj (1 : G)).toMonoidHom := by
    rw [F18.stabF_empty, Finset.coe_univ]
    have htop : F16.parabolic csC Set.univ = ⊤ := by
      unfold F16.parabolic
      rw [Set.image_univ]
      exact csC.subgroup_closure_range_simple
    rw [htop, Subgroup.map_top_of_surjective _ (MulAut.conj (1 : G)).surjective]
  obtain ⟨pres0, hP0, hrk0⟩ := F53.PresApi.pres_core csC χC ∅ 1 Finset.univ hstab0
  obtain ⟨-, hmat0, hcol0, hinj0, hcross0, -, -⟩ := hP0
  have hcardS : Fintype.card (Σ j, (pres0.Q j).B) = Fintype.card C := by
    rw [Fintype.card_sigma]
    have h := hrk0
    unfold rankP at h
    rw [h, Finset.card_univ]
  have hbij0 := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj0, hcardS⟩
  have h1 : ∀ j, ∃ ω', IsFundamentalWeights (pres0.Q j).M ω' := fun j => F9.Glue.exists_isFundamentalWeights (pres0.Q j).cs
  have h2 : ∀ j, ∃ k', IsDecoration (pres0.Q j).cs (pres0.Q j).chi k' := fun j => F78.decorationExists_glue _ _ _ (pres0.Q j).cs (pres0.Q j).irr (pres0.Q j).chi
  choose ω' h1 using h1
  choose k' h2 using h2
  refine ⟨pres0.r, pres0.Q, fun j a => ((pres0.e j a : C) : B), ⟨fun j a a' => ?_, fun j a => hcol0 j a, fun p p' h => hinj0 (Subtype.val_injective h), fun j j' a a' h => ?_, fun b => ?_⟩,
    ω', k', fun j => ⟨h1 j, h2 j⟩⟩
  · rw [hmat0, hMC]
  · rw [← hMC]; exact hcross0 j j' a a' h
  · constructor
    · intro hb
      obtain ⟨⟨j, a⟩, h⟩ := hbij0.2 ⟨b, (hmemC b).2 hb⟩
      exact ⟨j, a, congrArg Subtype.val h⟩
    · rintro ⟨j, a, rfl⟩
      exact (hmemC _).1 (pres0.e j a).2

end FANLINKD

namespace FANLINKD
set_option linter.unusedSectionVars false

open F1 F16 F74 F18

section Poly
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {ι : Type} [LinearOrder ι]

/-- a point outside the convex hull of finitely many points is separated from them by a linear function -/
theorem sep {S : Set X} (hS : S.Finite) {x : X} (hx : x ∉ convexHull ℝ S) : ∃ (l : X →ₗ[ℝ] ℝ) (a : ℝ), (∀ s ∈ S, l s < a) ∧ a < l x := by
  let e := (Module.finBasis ℝ X).equivFun
  have h1 : e x ∉ convexHull ℝ (e '' S) := by
    rw [← LinearEquiv.coe_coe, ← LinearMap.image_convexHull]
    rintro ⟨y, hy, h⟩
    exact hx (e.injective h ▸ hy)
  obtain ⟨f, a, h2, h3⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) ((hS.image e).isCompact_convexHull (𝕜 := ℝ)).isClosed h1
  exact ⟨f.toLinearMap.comp e.toLinearMap, a, fun s hs => h2 _ (subset_convexHull ℝ _ ⟨s, hs, rfl⟩), h3⟩

variable {Φ : Finset (Finset ι)} {φ : ι → X} {P : Set X}

theorem link_cx {V : Type} [LinearOrder V] {Φ : Finset (Finset V)} (hΦ : IsComplex Φ) {s : Finset V} (hs : s ∈ Φ) : IsComplex (link Φ s) :=
  F1.Sphere.isComplex_link _ _ hΦ hs

theorem mem_vlink {v u : ι} : u ∈ verts (link Φ {v}) ↔ u ≠ v ∧ {u} ∈ Φ ∧ {u, v} ∈ Φ := by
  rw [L90SPH.mem_verts_iff, F1.Sphere.mem_link, Finset.disjoint_singleton, ← Finset.insert_eq]
  tauto

/-- if a complex is the boundary complex of a polytope, so is the link of a vertex, when this link has a vertex -/
theorem vertex_figure (hΦ : IsComplex Φ) (h : SYMPOLY.IsBoundaryIso Φ φ P) {v : ι} (hv : v ∈ verts Φ) (hne : (verts (link Φ {v})).Nonempty) :
    IsPolytopal (link Φ {v}) := by
  classical
  have hvΦ : ({v} : Finset ι) ∈ Φ := (L90SPH.mem_verts_iff _ _).1 hv
  obtain ⟨l, a, hl1, -, hl2⟩ := SYMPOLY.face_functional hΦ h hvΦ
  have hva : l (φ v) = a := (hl2 v hv).1 (Finset.mem_singleton_self v)
  let V' := (verts Φ).erase v
  let d : ι → ℝ := fun u => a - l (φ u)
  have hd : ∀ u ∈ V', 0 < d u := fun u hu => by
    have h1 := Finset.mem_erase.1 hu
    have h2 := hl1 u h1.2
    have h3 : l (φ u) ≠ a := fun e => h1.1 (Finset.mem_singleton.1 ((hl2 u h1.2).2 e))
    exact sub_pos.2 (lt_of_le_of_ne h2 h3)
  have hLV : verts (link Φ {v}) ⊆ V' := fun u hu => by
    have := mem_vlink.1 hu
    exact Finset.mem_erase.2 ⟨this.1, (L90SPH.mem_verts_iff _ _).2 this.2.1⟩
  obtain ⟨u0, hu0⟩ := hne
  -- the points `(φ u - φ v) / d u` lie in the hyperplane `l = -1`
  obtain ⟨q, hqd⟩ : ∃ q : ι → X, ∀ u, q u = (d u)⁻¹ • (φ u - φ v) := ⟨_, fun _ => rfl⟩
  have hq : ∀ u ∈ V', l (q u) = -1 := fun u hu => by
    have := hd u hu
    rw [hqd, map_smul, map_sub, smul_eq_mul, hva]
    rw [show l (φ u) - a = -(d u) by simp only [d]; ring, mul_neg, inv_mul_cancel₀ this.ne']
  let E := LinearMap.ker l
  have hqE : ∀ u, q u + l (q u) • q u0 ∈ E := fun u => by
    rw [LinearMap.mem_ker, map_add, map_smul, hq u0 (hLV hu0), smul_eq_mul]; ring
  let ψ : ι → E := fun u => ⟨q u + l (q u) • q u0, hqE u⟩
  -- functions on the kernel and functions on `X` with the largest value at `φ v`
  have up : ∀ (F : E →ₗ[ℝ] ℝ) (b : ℝ), ∃ N : X →ₗ[ℝ] ℝ, (∀ u ∈ V', N (φ u) - N (φ v) = d u * (F (ψ u) - b)) ∧ ∀ x : E, N x = F x := by
    intro F b
    let pr : X →ₗ[ℝ] E := LinearMap.codRestrict E (LinearMap.id + l.smulRight (q u0)) fun x => by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, map_add, map_smul, hq u0 (hLV hu0), smul_eq_mul]; ring
    refine ⟨F.comp pr + b • l, fun u hu => ?_, fun x => ?_⟩
    · have h1 : φ u - φ v = d u • q u := by rw [hqd, smul_smul, mul_inv_cancel₀ (hd u hu).ne', one_smul]
      have h2 : pr (q u) = ψ u := Subtype.ext rfl
      rw [← map_sub, h1, map_smul, LinearMap.add_apply, LinearMap.comp_apply, h2, LinearMap.smul_apply, hq u hu, smul_eq_mul, smul_eq_mul]; ring
    · have h1 : l (x : X) = 0 := x.2
      have h2 : pr (x : X) = x := by
        apply Subtype.ext
        show (x : X) + l (x : X) • q u0 = x
        rw [h1, zero_smul, add_zero]
      rw [LinearMap.add_apply, LinearMap.comp_apply, h2, LinearMap.smul_apply, h1, smul_zero, add_zero]
  have down : ∀ N : X →ₗ[ℝ] ℝ, ∃ (F : E →ₗ[ℝ] ℝ) (b : ℝ), ∀ u ∈ V', N (φ u) - N (φ v) = d u * (F (ψ u) - b) := by
    intro N
    refine ⟨N.comp E.subtype, -N (q u0), fun u hu => ?_⟩
    have h1 : φ u - φ v = d u • q u := by rw [hqd, smul_smul, mul_inv_cancel₀ (hd u hu).ne', one_smul]
    have h2 : (N.comp E.subtype) (ψ u) = N (q u) - N (q u0) := by
      show N (q u + l (q u) • q u0) = _
      rw [map_add, map_smul, hq u hu, smul_eq_mul]; ring
    rw [← map_sub, h1, map_smul, h2, smul_eq_mul]; ring
  -- a function on the kernel gives a face of the link
  have face_of : ∀ (F : E →ₗ[ℝ] ℝ) (b : ℝ), (∀ u ∈ V', F (ψ u) ≤ b) → (∃ u ∈ V', F (ψ u) < b) → (V'.filter fun u => F (ψ u) = b) ∈ link Φ {v} := by
    intro F b h1 ⟨u1, hu1, h2⟩
    obtain ⟨N, hN, -⟩ := up F b
    have h3 : ∀ u ∈ verts Φ, N (φ u) ≤ N (φ v) := fun u hu => by
      by_cases e : u = v
      · rw [e]
      · have hu' : u ∈ V' := Finset.mem_erase.2 ⟨e, hu⟩
        have := mul_nonpos_of_nonneg_of_nonpos (hd u hu').le (sub_nonpos.2 (h1 u hu'))
        rw [← hN u hu'] at this; linarith
    have h4 : ∃ u ∈ verts Φ, N (φ u) < N (φ v) := ⟨u1, (Finset.mem_erase.1 hu1).2, by
      have := mul_neg_of_pos_of_neg (hd u1 hu1) (sub_neg.2 h2)
      rw [← hN u1 hu1] at this; linarith⟩
    have h5 := SYMPOLY.functional_face h h3 h4
    rw [F1.Sphere.mem_link]
    have h6 : (V'.filter fun u => F (ψ u) = b) ∪ {v} = (verts Φ).filter fun u => N (φ u) = N (φ v) := by
      ext u
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro (⟨hu, e⟩ | rfl)
        · refine ⟨(Finset.mem_erase.1 hu).2, ?_⟩
          have := hN u hu
          rw [e, sub_self, mul_zero] at this; linarith
        · exact ⟨hv, rfl⟩
      · rintro ⟨hu, e⟩
        by_cases e' : u = v
        · exact Or.inr e'
        · have hu' : u ∈ V' := Finset.mem_erase.2 ⟨e', hu⟩
          have := hN u hu'
          rw [e, sub_self] at this
          exact Or.inl ⟨hu', by have := (mul_eq_zero.1 this.symm).resolve_left (hd u hu').ne'; linarith⟩
    refine ⟨hΦ.2 _ h5 _ (h6 ▸ Finset.subset_union_left), ?_, h6 ▸ h5⟩
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    exact fun h => Finset.notMem_erase _ _ h.1
  -- a face of the link gives a function on the kernel
  have of_face : ∀ c ∈ link Φ {v}, ∃ (F : E →ₗ[ℝ] ℝ) (b : ℝ), (∀ u ∈ V', F (ψ u) ≤ b) ∧ (∃ u ∈ V', F (ψ u) < b) ∧ ∀ u ∈ V', (F (ψ u) = b ↔ u ∈ c) := by
    intro c hc
    have hc' := (F1.Sphere.mem_link _ _ _).1 hc
    obtain ⟨N, a', h1, ⟨u1, hu1, h2⟩, h3⟩ := SYMPOLY.face_functional hΦ h hc'.2.2
    have h4 : N (φ v) = a' := (h3 v hv).1 (Finset.mem_union_right _ (Finset.mem_singleton_self v))
    obtain ⟨F, b, hF⟩ := down N
    have h5 : ∀ u ∈ V', (F (ψ u) - b ≤ 0 ↔ N (φ u) ≤ a') ∧ (F (ψ u) - b < 0 ↔ N (φ u) < a') := fun u hu => by
      have h6 := hF u hu
      have h7 := hd u hu
      rw [h4] at h6
      constructor
      · constructor
        · intro h8; have := mul_nonpos_of_nonneg_of_nonpos h7.le h8; linarith
        · intro h8; by_contra h9; have := mul_pos h7 (not_le.1 h9); linarith
      · constructor
        · intro h8; have := mul_neg_of_pos_of_neg h7 h8; linarith
        · intro h8; by_contra h9; have := mul_nonneg h7.le (not_lt.1 h9); linarith
    have hne' : u1 ≠ v := fun e => by rw [e, h4] at h2; exact lt_irrefl _ h2
    refine ⟨F, b, fun u hu => ?_, ⟨u1, Finset.mem_erase.2 ⟨hne', hu1⟩, ?_⟩, fun u hu => ?_⟩
    · exact sub_nonpos.1 ((h5 u hu).1.2 (h1 u (Finset.mem_erase.1 hu).2))
    · exact sub_neg.1 ((h5 u1 (Finset.mem_erase.2 ⟨hne', hu1⟩)).2.2 h2)
    · have hu' := Finset.mem_erase.1 hu
      have h8 : u ∈ c ↔ N (φ u) = a' := by
        rw [← h3 u hu'.2, Finset.mem_union, Finset.mem_singleton]
        exact ⟨Or.inl, fun h => h.resolve_right hu'.1⟩
      have h6 := hF u hu
      rw [h8]
      constructor
      · intro e; rw [e, sub_self, mul_zero, h4] at h6; linarith
      · intro e; rw [e, h4, sub_self] at h6
        have := (mul_eq_zero.1 h6.symm).resolve_left (hd u hu).ne'; linarith
  -- all points lie in the hull of the points of the link
  have hall : ∀ u ∈ V', ψ u ∈ convexHull ℝ (ψ '' (verts (link Φ {v}) : Set ι)) := by
    intro u hu
    by_contra hcon
    obtain ⟨F, b', h1, h2⟩ := sep ((Finset.finite_toSet _).image ψ) hcon
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image V' (fun u => F (ψ u)) ⟨u, hu⟩
    have h3 : b' < F (ψ w) := lt_of_lt_of_le h2 (hmax u hu)
    have h4 : F (ψ u0) < b' := h1 _ ⟨u0, hu0, rfl⟩
    have h5 := face_of F (F (ψ w)) hmax ⟨u0, hLV hu0, h4.trans h3⟩
    have h6 : w ∈ verts (link Φ {v}) := F18.JoinApi.face_subset_verts _ (link_cx hΦ hvΦ) _ h5 (Finset.mem_filter.2 ⟨hw, rfl⟩)
    exact lt_irrefl _ (h3.trans (h1 _ ⟨w, h6, rfl⟩))
  have hhull : convexHull ℝ (ψ '' (V' : Set ι)) = convexHull ℝ (ψ '' (verts (link Φ {v}) : Set ι)) := by
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono (Set.image_mono (Finset.coe_subset.2 hLV)))
    rintro _ ⟨u, hu, rfl⟩; exact hall u hu
  have hlink := link_cx hΦ hvΦ
  have hsub : ∀ c ∈ link Φ {v}, c ⊆ verts (link Φ {v}) := F18.JoinApi.face_subset_verts _ hlink
  have hsing : ∀ u ∈ verts (link Φ {v}), ∃ (F : E →ₗ[ℝ] ℝ) (b : ℝ), (∀ w ∈ V', F (ψ w) ≤ b) ∧ ∀ w ∈ V', (F (ψ w) = b ↔ w = u) := fun u hu => by
    obtain ⟨F, b, h1, -, h2⟩ := of_face {u} ((L90SPH.mem_verts_iff _ _).1 hu)
    exact ⟨F, b, h1, fun w hw => (h2 w hw).trans Finset.mem_singleton⟩
  have hinj : Set.InjOn ψ (verts (link Φ {v}) : Set ι) := by
    intro u hu w hw e
    obtain ⟨F, b, -, h2⟩ := hsing u hu
    have h3 := (h2 u (hLV hu)).2 rfl
    rw [e] at h3
    exact ((h2 w (hLV hw)).1 h3).symm
  refine ⟨E, inferInstance, inferInstance, inferInstance, ψ, convexHull ℝ (ψ '' (verts (link Φ {v}) : Set ι)), rfl, ?_, hinj, ?_, fun c hc => ⟨fun hcl => ?_, ?_⟩⟩
  · -- the points span the kernel
    rw [affineSpan_convexHull]
    by_contra hcon
    have hu0' : ψ u0 ∈ affineSpan ℝ (ψ '' (verts (link Φ {v}) : Set ι)) := subset_affineSpan ℝ _ ⟨u0, hu0, rfl⟩
    have hdir : (affineSpan ℝ (ψ '' (verts (link Φ {v}) : Set ι))).direction ≠ ⊤ := fun e => hcon ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_, hu0'⟩).1 e)
    obtain ⟨F, hF0, hF⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hdir)
    have h1 : ∀ u ∈ verts (link Φ {v}), F (ψ u) = F (ψ u0) := fun u hu => by
      have := hF (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨u, hu, rfl⟩) hu0')
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub] at this; linarith
    have h2 : ∀ u ∈ V', F (ψ u) = F (ψ u0) := fun u hu => SYMPOLY.hull_eq (V := verts (link Φ {v})) h1 (hall u hu)
    obtain ⟨N, hN, hNE⟩ := up F (F (ψ u0))
    have h3 : ∀ u ∈ verts Φ, N (φ u) = N (φ v) := fun u hu => by
      by_cases e : u = v
      · rw [e]
      · have hu' : u ∈ V' := Finset.mem_erase.2 ⟨e, hu⟩
        have := hN u hu'
        rw [h2 u hu', sub_self, mul_zero] at this; linarith
    have h4 : N = 0 := by
      have hs := h.2.1
      rw [h.1, affineSpan_convexHull] at hs
      have h5 : vectorSpan ℝ (φ '' (verts Φ : Set ι)) = ⊤ := by rw [← direction_affineSpan, hs, AffineSubspace.direction_top]
      have h6 : vectorSpan ℝ (φ '' (verts Φ : Set ι)) ≤ LinearMap.ker N := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
        show N (φ u -ᵥ φ w) = 0
        rw [vsub_eq_sub, map_sub, h3 u hu, h3 w hw, sub_self]
      rw [h5] at h6
      exact LinearMap.ker_eq_top.1 (top_le_iff.1 h6)
    exact hF0 (LinearMap.ext fun x => by rw [← hNE x, h4]; rfl)
  · -- the extreme points
    refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨F, b, h1, h2⟩ := hsing u hu
    rw [← hhull]
    have hf := SYMPOLYEQ.hull_face (V := V') (c := {u}) (φ := ψ) (Finset.singleton_subset_iff.2 (hLV hu)) h1 fun w hw => (h2 w hw).trans Finset.mem_singleton.symm
    rw [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hf
    refine mem_extremePoints.2 ⟨subset_convexHull ℝ _ ⟨u, hLV hu, rfl⟩, fun x hx y hy hxy => ?_⟩
    obtain ⟨s, t, hs, ht, hst, e⟩ := hxy
    have hb : F (ψ u) = b := (h2 u (hLV hu)).2 rfl
    have hFx := SYMPOLY.hull_le h1 hx
    have hFy := SYMPOLY.hull_le h1 hy
    have hsum : s * F x + t * F y = b := by rw [← hb, ← e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hbb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
    have hs' : 0 ≤ s * (b - F x) := mul_nonneg hs.le (sub_nonneg.2 hFx)
    have ht' : 0 ≤ t * (b - F y) := mul_nonneg ht.le (sub_nonneg.2 hFy)
    have ex : s * (b - F x) = 0 := by nlinarith
    have ey : t * (b - F y) = 0 := by nlinarith
    have ex' : F x = b := by have := (mul_eq_zero.1 ex).resolve_left hs.ne'; linarith
    have ey' : F y = b := by have := (mul_eq_zero.1 ey).resolve_left ht.ne'; linarith
    have hx' : x ∈ ({ψ u} : Set E) := by rw [hf]; exact ⟨hx, ex'⟩
    have hy' : y ∈ ({ψ u} : Set E) := by rw [hf]; exact ⟨hy, ey'⟩
    exact ⟨hx', hy'⟩
  · -- a face of the link gives a proper face
    obtain ⟨F, b, h1, ⟨u1, hu1, h2⟩, h3⟩ := of_face c hcl
    have hcV : c ⊆ V' := hc.trans hLV
    have hf := SYMPOLYEQ.hull_face (V := V') (c := c) (φ := ψ) hcV h1 h3
    rw [← hhull]
    refine ⟨fun e => ?_, F, b, fun p hp => SYMPOLY.hull_le h1 hp, hf⟩
    have h4 : ψ u1 ∈ convexHull ℝ (ψ '' (c : Set ι)) := by rw [e]; exact subset_convexHull ℝ _ ⟨u1, hu1, rfl⟩
    rw [hf] at h4
    exact h2.ne h4.2
  · -- a proper face gives a face of the link
    rintro ⟨hne, F, b, h1, h2⟩
    rw [← hhull] at hne h1 h2
    have h3 : ∀ u ∈ V', F (ψ u) ≤ b := fun u hu => h1 _ (subset_convexHull ℝ _ ⟨u, hu, rfl⟩)
    have h4 : ∃ u ∈ V', F (ψ u) < b := by
      by_contra hcon
      push Not at hcon
      refine hne ?_
      rw [h2]
      refine Set.Subset.antisymm (fun p hp => hp.1) fun p hp => ⟨hp, SYMPOLY.hull_eq (fun u hu => le_antisymm (h3 u hu) (hcon u hu)) hp⟩
    refine hlink.2 _ (face_of F b h3 h4) _ fun u hu => Finset.mem_filter.2 ⟨hLV (hc hu), ?_⟩
    have h5 : ψ u ∈ convexHull ℝ (ψ '' (c : Set ι)) := subset_convexHull ℝ _ ⟨u, hu, rfl⟩
    rw [h2] at h5
    exact h5.2

end Poly

end FANLINKD

namespace FANLINKD
set_option linter.unusedSectionVars false

open F1 F16 F74 F18 FANPLACE FANJOIN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem poly_iso {V V' : Type} [LinearOrder V] [LinearOrder V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} {Ψ : V → V'} (h : IsIso X Y Ψ) (hY : IsPolytopal Y) :
    IsPolytopal X := by
  classical
  obtain ⟨E, i1, i2, i3, φ, P, h1, h2, h3, h4, h5⟩ := hY
  have e : (φ ∘ Ψ) '' (verts X : Set V) = φ '' (verts Y : Set V') := by rw [Set.image_comp, h.1.image_eq]
  refine ⟨E, i1, i2, i3, φ ∘ Ψ, P, by rw [e]; exact h1, h2, h3.comp h.1.injOn h.1.mapsTo, by rw [e]; exact h4, fun c hc => ?_⟩
  have hc' : c.image Ψ ⊆ verts Y := fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact h.1.mapsTo (hc hx)
  rw [h.2 c hc, h5 _ hc', Finset.coe_image, Set.image_comp]

theorem link_link {V : Type} [LinearOrder V] {Φ : Finset (Finset V)} (hΦ : IsComplex Φ) {s : Finset V} {v : V} (hv : v ∉ s) : link Φ (insert v s) = link (link Φ s) {v} := by
  ext t
  rw [F1.Sphere.mem_link, F1.Sphere.mem_link, F1.Sphere.mem_link, F1.Sphere.mem_link, Finset.disjoint_insert_right, Finset.disjoint_singleton_right,
    Finset.disjoint_union_left, Finset.disjoint_singleton_left]
  have e : t ∪ {v} ∪ s = t ∪ insert v s := by rw [Finset.union_assoc, ← Finset.insert_eq]
  rw [e]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨⟨h1, h3, hΦ.2 _ h4 _ (Finset.union_subset_union_right (Finset.subset_insert v s))⟩, h2,
      hΦ.2 _ h4 _ (e ▸ Finset.subset_union_left), ⟨h3, hv⟩, h4⟩
  · rintro ⟨⟨h1, h2, -⟩, h3, -, -, h4⟩
    exact ⟨h1, ⟨h3, h2⟩, h4⟩

theorem face_figure {V : Type} [LinearOrder V] {Φ : Finset (Finset V)} (hΦ : IsComplex Φ) (h : IsPolytopal Φ) (s : Finset V) (hs : s ∈ Φ) (hne : (verts (link Φ s)).Nonempty) :
    IsPolytopal (link Φ s) := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [F1.Sphere.link_empty]
  | insert v s hv ih =>
    have hsΦ : s ∈ Φ := hΦ.2 _ hs _ (Finset.subset_insert v s)
    have hvl : v ∈ verts (link Φ s) := by
      rw [L90SPH.mem_verts_iff, F1.Sphere.mem_link, Finset.disjoint_singleton_left, ← Finset.insert_eq]
      exact ⟨hΦ.2 _ hs _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_self v s)), hv, hs⟩
    obtain ⟨E, i1, i2, i3, φ, P, hP⟩ := ih hsΦ ⟨v, hvl⟩
    rw [link_link hΦ hv] at hne ⊢
    exact vertex_figure (link_cx hΦ hsΦ) hP hvl hne

section JoinComp
variable {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]

/-- each factor of a join is the link of a face of the join -/
theorem join_comp (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) (j : Fin r) :
    ∃ s ∈ joinF X, IsIso (X j) (link (joinF X) s) (fun v => toLex (⟨j, v⟩ : Σ j, V j)) := by
  classical
  have hmax : ∀ i, ∃ F ∈ X i, ∀ G ∈ X i, F ⊆ G → G = F := fun i => by
    obtain ⟨F, hF, h⟩ := Finset.exists_max_image (X i) Finset.card ⟨∅, (hX i).1⟩
    exact ⟨F, hF, fun G hG hs => (Finset.eq_of_subset_of_card_le hs (h G hG)).symm⟩
  choose F hF hFm using hmax
  let F' : ∀ i, Finset (V i) := fun i => if i = j then ∅ else F i
  have hF' : ∀ i, F' i ∈ X i := fun i => by
    simp only [F']; split_ifs
    · exact (hX i).1
    · exact hF i
  obtain ⟨s, hs, -⟩ := join_mk F'
  have hsX : s ∈ joinF X := (F18.mem_joinF_iff _ _).2 fun i => ⟨F' i, hF' i, fun v => hs i v⟩
  have hsj : ∀ v, toLex (⟨j, v⟩ : Σ j, V j) ∉ s := fun v h => by
    have := (hs j v).1 h
    simp only [F', ite_true] at this
    exact Finset.notMem_empty _ this
  have hinj : Function.Injective (fun v : V j => toLex (⟨j, v⟩ : Σ j, V j)) := fun a b h => F18.JoinApi.toLex_mk_inj_same.1 h
  have himg : ∀ (t : Finset (V j)) (i : Fin r) (v : V i), toLex (⟨i, v⟩ : Σ j, V j) ∈ t.image (fun v => toLex (⟨j, v⟩ : Σ j, V j)) → i = j := by
    intro t i v h
    obtain ⟨w, -, e⟩ := Finset.mem_image.1 h
    exact ((Sigma.mk.inj_iff.1 (toLex_inj.1 e)).1).symm
  have hJ := F18.joinF_isComplex X hX
  have key : ∀ t : Finset (V j), t ∈ X j ↔ t.image (fun v => toLex (⟨j, v⟩ : Σ j, V j)) ∈ link (joinF X) s := by
    intro t
    rw [F1.Sphere.mem_link]
    constructor
    · intro ht
      have h1 : t.image (fun v => toLex (⟨j, v⟩ : Σ j, V j)) ∪ s ∈ joinF X := by
        refine (F18.mem_joinF_iff _ _).2 fun i => ?_
        by_cases hi : i = j
        · subst hi
          refine ⟨t, ht, fun v => ?_⟩
          rw [Finset.mem_union, or_iff_left (hsj v)]
          exact hinj.mem_finset_image
        · refine ⟨F' i, hF' i, fun v => ?_⟩
          rw [Finset.mem_union, or_iff_right fun h => hi (himg t i v h), hs]
      refine ⟨hJ.2 _ h1 _ Finset.subset_union_left, Finset.disjoint_left.2 fun x hx hx' => ?_, h1⟩
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      exact hsj v hx'
    · rintro ⟨h, -, -⟩
      obtain ⟨t', ht', h2⟩ := (F18.mem_joinF_iff _ _).1 h j
      have : t = t' := by ext v; rw [← h2]; exact hinj.mem_finset_image.symm
      rwa [this]
  refine ⟨s, hsX, ⟨fun v hv => ?_, hinj.injOn, fun x hx => ?_⟩, fun t _ => key t⟩
  · have := (key {v}).1 ((L90SPH.mem_verts_iff _ _).1 hv)
    rw [Finset.image_singleton] at this
    exact (L90SPH.mem_verts_iff _ _).2 this
  · have hx' := (F1.Sphere.mem_link _ _ _).1 ((L90SPH.mem_verts_iff _ _).1 hx)
    obtain ⟨i, v, rfl⟩ := lex_cases x
    by_cases hi : i = j
    · subst hi
      refine ⟨v, (L90SPH.mem_verts_iff _ _).2 ((key {v}).2 ?_), rfl⟩
      rw [Finset.image_singleton]; exact (L90SPH.mem_verts_iff _ _).1 hx
    · exfalso
      obtain ⟨G, hG, h2⟩ := (F18.mem_joinF_iff _ _).1 hx'.2.2 i
      have hFi : F' i = F i := by simp only [F']; exact ite_eq_right hi
      have h3 : F i ⊆ G := fun w hw => (h2 w).1 (Finset.mem_union_right _ ((hs i w).2 (hFi ▸ hw)))
      have h4 : v ∈ G := (h2 v).1 (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      rw [hFm i G hG h3, ← hFi] at h4
      exact Finset.disjoint_left.1 hx'.2.1 (Finset.mem_singleton_self _) ((hs i v).2 h4)
end JoinComp

theorem poly_thm : POLY := by
  classical
  intro B W _ _ M _ _ cs hM hB χ ω hω k hk hpoly i r Q e hcomp ω' k' hd
  obtain ⟨st, hst⟩ := ex_st cs
  obtain ⟨t, ht⟩ : ∃ t : ℤ, Pl χ (t, i) := by
    cases hc : χ.colour i
    · exact ⟨0, by unfold Pl; simp [hc]⟩
    · exact ⟨1, by unfold Pl; simp [hc]⟩
  obtain ⟨-, h2, y, iota, -, hI⟩ := (link_thm B W M cs hM χ ω hω k hk st hst).2 t i 1 ht _ rfl r Q e hcomp
  obtain ⟨Ψ, hΨ, -, -⟩ := hI ω' k' hd
  have hX := Xi_cx hM hω hk
  have hXj : ∀ j, IsComplex (Xi (Q j).cs (Q j).chi (ω' j) (k' j)) := fun j => Xi_cx (Q j).irr (hd j).1 (hd j).2
  have hvj : ∀ j, (verts (Xi (Q j).cs (Q j).chi (ω' j) (k' j))).Nonempty := fun j => by
    obtain ⟨a⟩ : Nonempty (Q j).B := (Q j).irr.1
    exact ⟨⟨false, v0 (Q j).cs (Q j).chi a⟩, (L90SPH.mem_verts_iff _ _).2 (single_mem (Q j).cs (Q j).chi (Q j).irr (hd j).1 (hd j).2 (v0_mem _ _ a) false)⟩
  have hne : (verts (DJ Q ω' k')).Nonempty := by
    obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card B) i
    obtain ⟨j, -, -⟩ := (hcomp.2.2.2.2 b).1 hb
    obtain ⟨x, hx⟩ := hvj j
    exact ⟨toLex ⟨j, x⟩, (DJ_verts hd j x).2 hx⟩
  have h3 : IsPolytopal (DJ Q ω' k') := by
    refine poly_iso hΨ (face_figure hX hpoly _ h2 ?_)
    obtain ⟨x, hx⟩ := hne
    exact ⟨Ψ x, hΨ.1.mapsTo hx⟩
  refine ⟨h3, fun j => ?_⟩
  obtain ⟨s, hs, hI⟩ := join_comp (fun j => Xi (Q j).cs (Q j).chi (ω' j) (k' j)) hXj j
  refine poly_iso hI (face_figure (DJ_cx hd) h3 s hs ?_)
  obtain ⟨x, hx⟩ := hvj j
  exact ⟨_, hI.1.mapsTo hx⟩

end FANLINKD

namespace FANLINKD

theorem unitProof_FANLINKD : UNIT_FANLINKD := ⟨data_thm, link_thm, poly_thm⟩

end FANLINKD
