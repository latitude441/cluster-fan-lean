/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fangapc
public import Library.Steps.Fanend
public import Library.Steps.Fussnp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FCJOINF

section SF1x
section Fan
open F1 F16 F74 FUSS FUSSRAY FUSSRED
open FANATYPEA (IsPolytope0)
attribute [local instance] F16.CPFVtx.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

section Def
variable {U : Type} [AddCommGroup U] [Module ℝ U]

/-- `f` is linear on each cone of the fan `𝒞` -/
def LinC (𝒞 : Set (Set U)) (f : U → ℝ) : Prop := ∀ σ ∈ 𝒞, ∃ L : U →ₗ[ℝ] ℝ, ∀ z ∈ σ, f z = L z

/-- `f` is strictly convex on the fan `𝒞`: `f(z + z') ≤ f(z) + f(z')`, with equality only if `z` and `z'` are in one cone of `𝒞` -/
def StrC (𝒞 : Set (Set U)) (f : U → ℝ) : Prop := (∀ z z', f (z + z') ≤ f z + f z') ∧ ∀ z z', f (z + z') = f z + f z' → ∃ σ ∈ 𝒞, z ∈ σ ∧ z' ∈ σ

/-- `σ` is a maximal cone of `𝒞` -/
def MaxC (𝒞 : Set (Set U)) (σ : Set U) : Prop := σ ∈ 𝒞 ∧ ∀ σ' ∈ 𝒞, σ ⊆ σ' → σ = σ'

/-- `𝒞` is the fan of the faces of `P`: each maximal cone is the cone over the face `{p ∈ P : L(p) = 1}` for a linear function `L` with `L ≤ 1` on `P` -/
def FaceC (𝒞 : Set (Set U)) (P : Set U) : Prop := ∀ σ, MaxC 𝒞 σ → ∃ L : U →ₗ[ℝ] ℝ, (∀ p ∈ P, L p ≤ 1) ∧ σ = {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ P, L p = 1 ∧ z = t • p}

/-- `𝒞` is the normal fan of the set `P` of linear functions: each maximal cone is the set of the vectors at which one `p ∈ P` has the largest value of all elements of `P` -/
def NormC (𝒞 : Set (Set U)) (P : Set (U →ₗ[ℝ] ℝ)) : Prop := ∀ σ, MaxC 𝒞 σ → ∃ p ∈ P, σ = {z | ∀ q ∈ P, q z ≤ p z}
end Def

/-- `Σ` is a complete simplicial fan in `V ⊗ ℂ`, its rays are the rays of the vectors `ρ_1(v)` and `ρ_2(v)`, `v` a vertex of `CPF^(m)(W)`, and for each copy the vectors `ρ_ν(v)`, `v ∈ A`, span a cone of `Σ` if and only if `A` is a face:
the cones of `Σ` are the cones over the sets of an index set `Φ` with these properties. -/
def IsFanS {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (S : Set (Set ((B →₀ ℝ) × (B →₀ ℝ)))) : Prop :=
  ∃ Φ : Finset (Finset (Cop Bool (FussVtx B))), S = {σ | ∃ c ∈ Φ, σ = coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c} ∧
    IsCompleteFan ⊤ (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) Φ ∧ (∀ a, {a} ∈ Φ ↔ a.vx ∈ verts (P1OF.cpfL cs χ m)) ∧
    ∀ (ν : Bool) (A : Finset (FussVtx B)), A.image (Cop.mk ν) ∈ Φ ↔ A ∈ P1OF.cpfL cs χ m

/-- the same for `m = 1`, with the vertices `(a, y)` of `CPF(W)` and the vectors `ρ_ν(a, y) = ε(a) ζ^(p(a) + ν - 1) y` of Section 1.2 -/
def IsFanS1 {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (S : Set (Set ((B →₀ ℝ) × (B →₀ ℝ)))) : Prop :=
  ∃ Φ : Finset (Finset (XiVtx B)), S = {σ | ∃ c ∈ Φ, σ = coneOf (xiRay χ k) c} ∧
    IsCompleteFan ⊤ (xiRay χ k) Φ ∧ (∀ a, {a} ∈ Φ ↔ a.vtx ∈ verts (cpf cs χ)) ∧ ∀ (ν : Bool) (A : Finset (CPFVtx B)), A.image (XiVtx.mk ν) ∈ Φ ↔ A ∈ cpf cs χ

/-- Theorem 11.35: `n ≥ 3`, `h > 4`, `m ≥ 2`, either colouring. `st` is the map `i ↦ i*`.
Each convex function on `V ⊗ ℂ` that is linear on each cone of `Fan_m` is linear. There is no strictly convex function that is linear on each cone of `Fan_m`, and `Fan_m` is neither the fan of the faces of a convex polytope nor the normal fan of a convex polytope (in the words of `FaceC` and `NormC`, for each set `P`).

Source: geometry paper, Main Theorem B and Theorem 4.1, for the parameter m >= 2.

Hand proof: This theorem carries a result of another file of this library over to the set of cones Fan_m. That result is for the fan as a family Phi
of sets of vertices, with n >= 3, h > 4 and m >= 2: each convex function that is linear on the cones of Phi is linear, and none of the three convex
objects exists. Here Fan_m, defined by its cones, is equal to the set of the cones of Phi. So a function is linear on each cone of Fan_m if and only
if it is linear on each cone of Phi. The maximal cones of Fan_m are the cones of the facets of Phi, because cone(c) contained in cone(d) implies that
c is contained in d. So the four claims for Phi give the four claims for Fan_m. The map i -> i* exists and is unique by a lemma of this library
(star_ex), and that Fan_m is a complete simplicial fan with the listed rays and faces is another theorem (fanS_two).

Fidelity: The statement is for m >= 2 only; the case m = 1 is a separate theorem. The polytope P is not assumed to have further properties, so the
negative claims are at least as strong as the printed ones. Both colourings are allowed. The map i -> i* is taken with its defining property. The
statement has two more clauses: this map exists and is unique, and Fan_m is a complete simplicial fan with the listed rays and faces (IsFanS). -/
def NOPOLY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 3 ≤ Fintype.card B → ∀ χ : Bicolouring cs, 4 < χ.order → ∀ m : ℕ, 2 ≤ m →
    (∃! st, FUSSLEM.IsStar χ st) ∧ ∀ st, FUSSLEM.IsStar χ st →
      IsFanS cs χ m (VIII11M.Fanm χ st m) ∧
      (∀ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, ConvexOn ℝ Set.univ f → LinC (VIII11M.Fanm χ st m) f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
      (¬ ∃ f, LinC (VIII11M.Fanm χ st m) f ∧ StrC (VIII11M.Fanm χ st m) f) ∧
      (¬ ∃ P, FaceC (VIII11M.Fanm χ st m) P) ∧ ¬ ∃ P, NormC (VIII11M.Fanm χ st m) P

/-- the fan `Fan(W)` is the fan of the faces of a convex polytope `P` with `0` in its interior if and only if `n ≤ 2` or `W` is of type `A_3`, `A_4` or `B_3`. -/
def POLYONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
    ((∃ P, IsPolytope0 P ∧ FaceC (FANZETA.cones cs χ ω k) P) ↔ FANEND.SmallType M)

/-- there is exactly one complete simplicial fan with the rays of `Fan(W)` for which each copy induces `CPF(W)`, and it is `Fan(W)`; for `m ≥ 2` there is exactly one such fan for `CPF^(m)(W)`, and it is `Fan_m`. -/
def ONLYFAN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∃ ω k, IsFundamentalWeights M ω ∧ IsDecoration cs χ k) ∧
    (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ S, IsFanS1 cs χ k S ↔ S = FANZETA.cones cs χ ω k) ∧
    (∃ st, FUSSLEM.IsStar χ st) ∧ ∀ st, FUSSLEM.IsStar χ st → ∀ m : ℕ, 2 ≤ m → ∀ S, IsFanS cs χ m S ↔ S = VIII11M.Fanm χ st m

/-- Theorem 12.3 (5): `m ≥ 2`. `Fan_m` is the only fan that belongs to a labelled fan for `(W, m)`.
For each labelled fan `(Σ, r)` there is one sign `ε` with `r_ν(v) ∼ ε ρ_ν(v)` for all `v` and `ν`.

Source: fan paper, Theorem 11.3, the uniqueness for m >= 2.

Hand proof: There is a labelled fan: the fan of the vertices with the rays rho_nu(v), and its cones are the cones of Fan_m. Let (Sigma, r) be any
labelled fan for (W, m). By the uniqueness theorem of this library, two labelled fans have the same cones, so the set of cones of Sigma is Fan_m. By
the second part of the same theorem, there is one sign for all vertices and both copies such that r_nu(v) is a positive multiple of that sign times
rho_nu(v).

Fidelity: Theorem 11.3 for m >= 2. The existence of a labelled fan is included. The relation "~" is equality up to a positive factor. The case m = 1
is not in this statement. -/
def LABELLED : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ st, FUSSLEM.IsStar χ st →
    (∃ X, FANUNIQ.LabFan cs χ m (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) X ∧ {σ | ∃ c ∈ X, σ = coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c} = VIII11M.Fanm χ st m) ∧
    ∀ r X, FANUNIQ.LabFan cs χ m r X → {σ | ∃ c ∈ X, σ = coneOf r c} = VIII11M.Fanm χ st m ∧
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ ν : Bool, ∃ t : ℝ, 0 < t ∧ r ⟨ν, v⟩ = t • (e • ray χ m ν v)
end Fan

end SF1x

/-- all clauses. -/
def UNIT_FCJOINF : Prop :=
  NOPOLY ∧ POLYONE ∧ ONLYFAN ∧ LABELLED

end FCJOINF

namespace FCJOINF

section PF1x
section Fan
open F1 F16 F74 FUSS FUSSRAY FUSSRED
open FANATYPEA (IsPolytope0)
attribute [local instance] F16.CPFVtx.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

section Prf
variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)}

theorem sub_of (h : IsCompleteFan ⊤ r Φ) {c d : Finset ι} (hc : c ∈ Φ) (hd : d ∈ Φ) (hs : coneOf r c ⊆ coneOf r d) : c ⊆ d := by
  classical
  intro a ha
  by_contra had
  have h1 : r a ∈ coneOf r c := ⟨fun b => if b = a then 1 else 0, fun b _ => by dsimp only; split_ifs <;> norm_num, by simp [ha]⟩
  have h2 : r a ∈ coneOf r (c ∩ d) := by
    have := h.2.2.2.1 c hc d hd
    rw [← this]; exact ⟨h1, hs h1⟩
  obtain ⟨l, -, hl⟩ := h2
  have li := h.2.2.1 c hc
  rw [Fintype.linearIndependent_iff] at li
  have key := li (fun b => (if (b : ι) ∈ d then l b else 0) - if (b : ι) = a then 1 else 0) ?_ ⟨a, ha⟩
  · simp [had] at key
  · rw [Finset.sum_coe_sort c (fun b => ((if b ∈ d then l b else 0) - if b = a then 1 else 0) • r b)]
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, ← hl]
    simp [ha]

theorem max_of (h : IsCompleteFan ⊤ r Φ) {c : Finset ι} (hc : c ∈ facets Φ) : MaxC {σ | ∃ c ∈ Φ, σ = coneOf r c} (coneOf r c) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
  refine ⟨⟨c, h1, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩ hs
  rw [h2 d hd (sub_of h h1 hd hs)]

theorem max_facet {σ : Set U} (h : IsCompleteFan ⊤ r Φ) (hs : MaxC {σ | ∃ c ∈ Φ, σ = coneOf r c} σ) : ∃ c ∈ facets Φ, σ = coneOf r c := by
  classical
  obtain ⟨⟨c, hc, rfl⟩, h2⟩ := hs
  refine ⟨c, Finset.mem_filter.2 ⟨hc, fun d hd hcd => ?_⟩, rfl⟩
  have h3 : coneOf r c ⊆ coneOf r d := by
    have := h.2.2.2.1 c hc d hd
    rw [Finset.inter_eq_left.2 hcd] at this
    rw [← this]; exact Set.inter_subset_right
  exact Finset.Subset.antisymm hcd (sub_of h hd hc (h2 _ ⟨d, hd, rfl⟩ h3).symm.subset)
end Prf

section W
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ}
include hM

theorem star_ex : ∃! st, FUSSLEM.IsStar χ st := ⟨_, FUSSLEM.star_pp cs hM χ, fun _ h => FUSSLEM.star_unique cs hM χ h⟩

theorem isFanS_iff (hm : 1 ≤ m) (S : Set (Set ((B →₀ ℝ) × (B →₀ ℝ)))) : IsFanS cs χ m S ↔ ∃ Φ, FANONE.IsFan cs χ m Φ ∧ S = FANGAPC.conesOf χ m Φ := by
  constructor
  · rintro ⟨Φ, h1, h2, -, h3⟩; exact ⟨Φ, ⟨h2, h3⟩, h1⟩
  · rintro ⟨Φ, h, h1⟩; exact ⟨Φ, h1, h.1, (FANGAPC.p12_of hM χ hm h).2.1.1, h.2⟩

theorem fanS_two (hm : 2 ≤ m) {st : B → B} (hst : FUSSLEM.IsStar χ st) (S : Set (Set ((B →₀ ℝ) × (B →₀ ℝ)))) : IsFanS cs χ m S ↔ S = VIII11M.Fanm χ st m := by
  rw [isFanS_iff hM χ (by omega)]
  constructor
  · rintro ⟨Φ, h, rfl⟩; exact FANGAPC.fan_two hM χ hm hst h
  · rintro rfl
    obtain ⟨Φ, h, -⟩ := (FANONE.unitProof_FANONE.1 B W M cs hM χ m (by omega)).1
    exact ⟨Φ, h, (FANGAPC.fan_two hM χ hm hst h).symm⟩
end W

theorem nopoly_proof : NOPOLY := by
  intro B W _ _ M _ _ cs hM hn χ hh m hm
  refine ⟨star_ex hM χ, fun st hst => ⟨(fanS_two hM χ hm hst _).2 rfl, ?_⟩⟩
  obtain ⟨⟨Φ, hΦ, -⟩, hall⟩ := (FUSSNP.unitProof_FUSSNP B W M cs hM χ).2 m hm
  obtain ⟨⟨hF, -, -⟩, -, h4⟩ := hall Φ hΦ
  obtain ⟨n1, n2, n3, n4⟩ := h4 hn hh
  have hI : FANONE.IsFan cs χ m Φ := ⟨hF.1, hF.2.1⟩
  have e : VIII11M.Fanm χ st m = {σ | ∃ c ∈ Φ, σ = coneOf (FUSSNP.rays χ m) c} := (FANGAPC.fan_two hM χ hm hst hI).symm
  have hl : ∀ f, LinC (VIII11M.Fanm χ st m) f ↔ FUSSNP.LinearOnFan (FUSSNP.rays χ m) Φ f := fun f => by
    rw [e]; exact ⟨fun h c hc => h _ ⟨c, hc, rfl⟩, by rintro h _ ⟨c, hc, rfl⟩; exact h c hc⟩
  have hx : ∀ c ∈ facets Φ, MaxC (VIII11M.Fanm χ st m) (coneOf (FUSSNP.rays χ m) c) := fun c hc => by rw [e]; exact max_of hF.1 hc
  refine ⟨fun f h1 h2 => n1 f ((hl f).1 h2) h1, ?_, ?_, ?_⟩
  · rintro ⟨f, h1, h2, h3⟩
    refine n2 ⟨f, (hl f).1 h1, h2, fun z z' h => ?_⟩
    obtain ⟨σ, hσ, hz, hz'⟩ := h3 z z' h
    rw [e] at hσ
    obtain ⟨c, hc, rfl⟩ := hσ
    exact ⟨c, hc, hz, hz'⟩
  · rintro ⟨P, h⟩; exact n3 ⟨P, fun c hc => h _ (hx c hc)⟩
  · rintro ⟨P, h⟩; exact n4 ⟨P, fun c hc => h _ (hx c hc)⟩

theorem polyone_proof : POLYONE := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  obtain ⟨N, hN, -⟩ := (FANEND.unitProof_FANEND.1 B W M cs hM χ ω hω).2
  rw [← (FANEND.unitProof_FANEND.2.2.2.2.1 B W M cs hM χ ω hω k hk N hN).1]
  have hX := (((FANONE.unitProof_FANONE.2.1 B W M cs hM χ ω hω k hk).2.2.2 _).2 rfl).1
  refine exists_congr fun P => and_congr_right fun _ => ⟨fun h c hc => h _ (max_of hX hc), fun h σ hσ => ?_⟩
  obtain ⟨c, hc, rfl⟩ := max_facet hX hσ
  exact h c hc

theorem onlyfan_proof : ONLYFAN := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨?_, fun ω hω k hk S => ?_, (star_ex hM χ).exists, fun st hst m hm S => fanS_two hM χ hm hst S⟩
  · obtain ⟨Φ, h, -⟩ := (FANONE.unitProof_FANONE.1 B W M cs hM χ 1 le_rfl).1
    exact (((FANGAPC.unitProof_FANGAPC.1 B W M cs hM χ 1 le_rfl).2.2.2 Φ (FANGAPC.p12_of hM χ le_rfl h)).2 rfl).1
  · have h4 := (FANONE.unitProof_FANONE.2.1 B W M cs hM χ ω hω k hk).2.2.2
    constructor
    · rintro ⟨Φ, rfl, h1, -, h2⟩
      rw [(h4 Φ).1 ⟨h1, h2⟩]; rfl
    · rintro rfl
      obtain ⟨h1, h2⟩ := (h4 _).2 rfl
      refine ⟨_, rfl, h1, fun a => ?_, h2⟩
      have h3 := h2 a.half {a.vtx}
      rw [Finset.image_singleton] at h3
      rw [show ({a} : Finset (XiVtx B)) = {XiVtx.mk a.half a.vtx} from rfl, h3]
      exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, h, Finset.mem_singleton_self _⟩, h⟩, fun h => (Finset.mem_filter.1 h).2⟩

theorem labelled_proof : LABELLED := by
  intro B W _ _ M _ _ cs hM χ m hm st hst
  obtain ⟨⟨Φ, h, -⟩, h2, -⟩ := FANONE.unitProof_FANONE.1 B W M cs hM χ m (by omega)
  have hL := h2 Φ h
  have hC := FANGAPC.fan_two hM χ hm hst h
  obtain ⟨-, u2, u3, -⟩ := FANUNIQ.unitProof_FANUNIQ.2 B W M cs hM χ m (by omega)
  exact ⟨⟨Φ, hL, hC⟩, fun r X hX => ⟨((u3 _ _ _ _ hL hX).2.2.symm).trans hC, u2 r X hX⟩⟩
end Fan

end PF1x

theorem unitProof_FCJOINF : UNIT_FCJOINF :=
  ⟨nopoly_proof, polyone_proof, onlyfan_proof, labelled_proof⟩

end FCJOINF
