/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fcjoine

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FLJOINW

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the vertices of `CPF(W)` -/
abbrev Vtx (χ : Bicolouring cs) : Type := {v // v ∈ verts (cpf cs χ)}

/-- the pairs `(f, u W_f)`: the faces of the complex of the source -/
abbrev Pairs (χ : Bicolouring cs) : Type := {x // x ∈ P1B.cpfJV cs χ}

def IsIso (χ χ' : Bicolouring cs) (Ψ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B)) : Prop :=
  Set.BijOn Ψ (P1B.cpfJV cs χ) (↑(cpf cs χ') : Set (Finset (CPFVtx B))) ∧
  (∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, (Ψ x ⊆ Ψ y ↔ P1B.LeJV x y)) ∧
  ∀ u : W, ∀ x ∈ P1B.cpfJV cs χ, (x.1, PRINTBR.coset u x.2) ∈ P1B.cpfJV cs χ ∧ Ψ (x.1, PRINTBR.coset u x.2) = (Ψ x).image (act cs u)

/-- The identification `Φ` of the pairs `(f, u W_f)` with the faces of `CPF(W)`: `Φ(f, u W_f)` is the set of the vertices `(b, u c λ_b)`, `b ∈ f`, with `c` the product of the simple reflections of colour `false`. the labels of the vertices of `Φ(f, C)` are the elements of `f`, each at one vertex. It is an isomorphism of the face posets and commutes with `W`. -/
def IsIdent (χ : Bicolouring cs) (Φ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B)) : Prop :=
  (∀ f ∈ F48.gammaJV χ, ∀ u : W, Φ (f, PRINTBR.coset u (P3P214N.Wbar cs χ f)) = Printed.pointsFace χ f (u * χ.prod false)) ∧
  (∀ x ∈ P1B.cpfJV cs χ, (∀ b : B →₀ ℝ, (∃ v ∈ Φ x, v.root = b) ↔ b ∈ x.1) ∧ ∀ v ∈ Φ x, ∀ v' ∈ Φ x, v.root = v'.root → v = v') ∧
  IsIso χ χ Φ

/-- `S` and `SR` are the maps `S` and `SR` of the source on its pairs `(f, u W_f)`. -/
def IsSrc (χ : Bicolouring cs) (S SR : Equiv.Perm (Pairs χ)) : Prop :=
  (∀ x, (S x).1 = P1C.sJV χ x.1) ∧ ∀ x, (SR x).1 = P1C.srJV χ x.1

/-- `R`, `S₁`, `S₂` are the maps `R`, `S_1`, `S_2` of the print on the vertices of `CPF(W)`. -/
def IsPrt (χ : Bicolouring cs) (R S₁ S₂ : Equiv.Perm (Vtx χ)) : Prop :=
  (∀ v, (R v).1 = Rx χ v.1) ∧ (∀ v, (S₁ v).1 = Sx χ v.1) ∧ ∀ v, (S₂ v).1 = SRx χ v.1

/-- `Ψ` carries the map `g` of the pairs to the map `h` of the vertices: `Ψ(g x)` is the image of the face `Ψ(x)` under `h`. -/
def Carries {χ χ' : Bicolouring cs} (Ψ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B)) (g : Equiv.Perm (Pairs χ)) (h : Equiv.Perm (Vtx χ')) : Prop :=
  ∀ (x : Pairs χ) (v : Vtx χ'), v.1 ∈ Ψ x.1 ↔ (h v).1 ∈ Ψ (g x).1

/-- `Φ` followed by the map `(b, y) ↦ (b, -y)`, which relates the two colourings -/
noncomputable def negF (Φ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B)) (x : Finset (B →₀ ℝ) × Set W) : Finset (CPFVtx B) := (Φ x).image P1C.negV
end Defs

/-- the rotation of the source is the product of `S` and `SR`, and it is `R` or `R⁻¹`; this depends on the colouring. Let the black class of the source be the class of colour `true` of `χ`. The identification `Φ`, which keeps the labels, carries the product `S ∘ SR` to `R` for the colouring `χ`; with the map `(b, y) ↦ (b, -y)` it carries `S ∘ SR` to `R⁻¹` for the other colouring. The rank is any `n ≥ 1`. -/
def JVROT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∃ Φ, IsIdent χ Φ ∧ IsIso χ (P1C.swapC χ) (negF Φ) ∧
      ∃ S SR : Equiv.Perm (Pairs χ), IsSrc χ S SR ∧
        (∃ R S₁ S₂ : Equiv.Perm (Vtx χ), IsPrt χ R S₁ S₂ ∧ Carries Φ (S * SR) R) ∧
        ∃ R S₁ S₂ : Equiv.Perm (Vtx (P1C.swapC χ)), IsPrt (P1C.swapC χ) R S₁ S₂ ∧ Carries (negF Φ) (S * SR) R⁻¹

/-- Remark JV. One identification `Φ`, which keeps the labels, carries `S`, `SR` to `S_1`, `S_2` for the colouring `χ`, and with the map `(b, y) ↦ (b, -y)` it carries `S`, `SR` to `S_2`, `S_1` for the other colouring. `R` and `S_1` generate a dihedral group of order `2(h + 2)`, and the group that `S` and `SR` generate on the pairs is carried to the group `⟨R, S_1⟩` by an isomorphism `e` of groups. it fixes `(-α_j, y)` for `j` of colour `true` and sends every other `(b, y)` to `(c b, -y)`, `c` the product of the colour `false`. By that definition `SR` and `S` are the maps `F` of the two colourings, the second after the map `(b, y) ↦ (b, -y)`. They are `S_2` and `S_1` for `χ`, and `S_1` and `S_2` for the other colouring after the map `(b, y) ↦ (b, -y)`.

Source: the paper "Cluster parking functions and the doubled cluster fan", Remark 5.15.

Hand proof: The cited paper of Josuat-Verges describes a face as a pair of a set f of labels and a coset u W_f. The
identification sends this pair to the set of the vertices (b, u c l_b) for b in f, where c is the product of the
simple reflections of the class I_0 (colour false). On the images of the pairs one calculates that the map S of the
cited paper acts as S_1 and the map SR as S_2. The relation "the identification carries g to g'" is compatible with
products and inverses, and it determines each of g and g' from the other. So the group that S and SR generate is
isomorphic to the group that S_1 and S_2 generate. This is the group that R and S_1 generate, because S_2 = R^(-1)
S_1. It is dihedral of order 2(h+2).

For the other colouring compose the identification with (b, y) -> (b, -y). This map exchanges the roles of the two
classes of nodes, so S goes to S_2 and SR goes to S_1.

In rank 1 there are only the labels alpha and -alpha, and the claim is a direct check of the formulas.

Fidelity: The maps of the cited paper are formalized on its pairs, by its formulas, for a fixed choice of the colours.
The clause for the other colouring shows what changes with the other choice. The cited paper treats rank at least 2;
the clause for rank 1 uses the formulas for the vertices. -/
def JVREM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∃ Φ, IsIdent χ Φ ∧ IsIso χ (P1C.swapC χ) (negF Φ) ∧
      ∃ S SR : Equiv.Perm (Pairs χ), IsSrc χ S SR ∧
        (∃ R S₁ S₂ : Equiv.Perm (Vtx χ), IsPrt χ R S₁ S₂ ∧ REM8.IsDih (χ.order + 2) R S₁ S₂ ∧ Carries Φ S S₁ ∧ Carries Φ SR S₂ ∧
          ∃ e : Subgroup.closure ({S, SR} : Set (Equiv.Perm (Pairs χ))) ≃* Subgroup.closure ({R, S₁} : Set (Equiv.Perm (Vtx χ))), ∀ g, Carries Φ g.1 (e g).1) ∧
        ∃ R S₁ S₂ : Equiv.Perm (Vtx (P1C.swapC χ)), IsPrt (P1C.swapC χ) R S₁ S₂ ∧ REM8.IsDih (χ.order + 2) R S₁ S₂ ∧ Carries (negF Φ) S S₂ ∧ Carries (negF Φ) SR S₁ ∧
          ∃ e : Subgroup.closure ({S, SR} : Set (Equiv.Perm (Pairs χ))) ≃* Subgroup.closure ({R, S₁} : Set (Equiv.Perm (Vtx (P1C.swapC χ)))), ∀ g, Carries (negF Φ) g.1 (e g).1) ∧
    (Fintype.card B = 1 → ∀ S SR : CPFVtx B → CPFVtx B, (∀ v, SR v = P1C.Fpt χ v) → (∀ v, S v = P1C.negV (P1C.Fpt (P1C.swapC χ) (P1C.negV v))) →
      (∀ v ∈ verts (cpf cs χ), S v = Sx χ v ∧ SR v = SRx χ v) ∧
      ∀ v ∈ verts (cpf cs (P1C.swapC χ)), P1C.negV (S (P1C.negV v)) = SRx (P1C.swapC χ) v ∧ P1C.negV (SR (P1C.negV v)) = Sx (P1C.swapC χ) v)

def UNIT_FLJOINW : Prop := JVROT ∧ JVREM

section Grp
variable {X V F : Type}

/-- two group actions that a bijection carries into each other: the groups that the generators give are isomorphic, and the isomorphism is compatible with the bijection -/
theorem grp_iso (P : Equiv.Perm X → Equiv.Perm V → Prop) (h1 : P 1 1) (hm : ∀ g h g' h', P g h → P g' h' → P (g * g') (h * h')) (hi : ∀ g h, P g h → P g⁻¹ h⁻¹)
    (hl : ∀ g h h', P g h → P g h' → h = h') (hr : ∀ g g' h, P g h → P g' h → g = g')
    {a b : Equiv.Perm X} {c d : Equiv.Perm V} (hac : P a c) (hbd : P b d) :
    ∃ e : Subgroup.closure ({a, b} : Set (Equiv.Perm X)) ≃* Subgroup.closure ({c, d} : Set (Equiv.Perm V)), ∀ g, P g.1 (e g).1 := by
  classical
  let K : Subgroup (Equiv.Perm X × Equiv.Perm V) :=
    { carrier := {p | p.1 ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm X)) ∧ p.2 ∈ Subgroup.closure ({c, d} : Set (Equiv.Perm V)) ∧ P p.1 p.2}
      one_mem' := ⟨one_mem _, one_mem _, h1⟩
      mul_mem' := fun {p q} hp hq => ⟨mul_mem hp.1 hq.1, mul_mem hp.2.1 hq.2.1, hm _ _ _ _ hp.2.2 hq.2.2⟩
      inv_mem' := fun {p} hp => ⟨inv_mem hp.1, inv_mem hp.2.1, hi _ _ hp.2.2⟩ }
  have ex1 : ∀ g ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm X)), ∃ h, (g, h) ∈ K := by
    intro g hg
    have : Subgroup.closure ({a, b} : Set (Equiv.Perm X)) ≤ K.map (MonoidHom.fst _ _) := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨(_, c), ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp), hac⟩, rfl⟩
      · exact ⟨(_, d), ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp), hbd⟩, rfl⟩
    obtain ⟨⟨g', h⟩, hk, rfl⟩ := this hg
    exact ⟨h, hk⟩
  have ex2 : ∀ h ∈ Subgroup.closure ({c, d} : Set (Equiv.Perm V)), ∃ g, (g, h) ∈ K := by
    intro h hh
    have : Subgroup.closure ({c, d} : Set (Equiv.Perm V)) ≤ K.map (MonoidHom.snd _ _) := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨(a, _), ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp), hac⟩, rfl⟩
      · exact ⟨(b, _), ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp), hbd⟩, rfl⟩
    obtain ⟨⟨g, h'⟩, hk, rfl⟩ := this hh
    exact ⟨g, hk⟩
  choose f hf using fun g : Subgroup.closure ({a, b} : Set (Equiv.Perm X)) => ex1 g.1 g.2
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' (fun g => (⟨f g, (hf g).2.1⟩ : Subgroup.closure ({c, d} : Set (Equiv.Perm V)))) fun g g' => ?_) ⟨fun g g' h => ?_, fun h => ?_⟩, fun g => (hf g).2.2⟩
  · exact Subtype.ext (hl _ _ _ (hf (g * g')).2.2 (hm _ _ _ _ (hf g).2.2 (hf g').2.2))
  · have h' : f g = f g' := congrArg Subtype.val h
    exact Subtype.ext (hr _ _ _ (hf g).2.2 (h' ▸ (hf g').2.2))
  · obtain ⟨g, hg⟩ := ex2 h.1 h.2
    exact ⟨⟨g, hg.1⟩, Subtype.ext (hl _ _ _ (hf ⟨g, hg.1⟩).2.2 hg.2.2)⟩
end Grp

section Car
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ χ' : Bicolouring cs}
  {Ψ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B)}

theorem pinv {X : Type} (h : Equiv.Perm X) (v : X) : h (h⁻¹ v) = v := h.apply_symm_apply v

theorem face_vert {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ') {v : CPFVtx B} (hv : v ∈ s) : v ∈ verts (cpf cs χ') :=
  Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, hs, hv⟩, (F16.cpf_isComplex cs χ').2 s hs _ (Finset.singleton_subset_iff.2 hv)⟩

theorem car_mul {g g' : Equiv.Perm (Pairs χ)} {h h' : Equiv.Perm (Vtx χ')} (H : Carries Ψ g h) (H' : Carries Ψ g' h') : Carries Ψ (g * g') (h * h') := fun x v =>
  (H' x v).trans (H (g' x) (h' v))

theorem car_inv {g : Equiv.Perm (Pairs χ)} {h : Equiv.Perm (Vtx χ')} (H : Carries Ψ g h) : Carries Ψ g⁻¹ h⁻¹ := fun x v => by
  have := H (g⁻¹ x) (h⁻¹ v)
  rw [pinv, pinv] at this
  exact this.symm

variable (hB : Set.BijOn Ψ (P1B.cpfJV cs χ) (↑(cpf cs χ') : Set (Finset (CPFVtx B))))
include hB

theorem car_left {g : Equiv.Perm (Pairs χ)} {h h' : Equiv.Perm (Vtx χ')} (H : Carries Ψ g h) (H' : Carries Ψ g h') : h = h' := by
  refine Equiv.ext fun v => ?_
  obtain ⟨x, hx, e⟩ := hB.2.2 (show ({v.1} : Finset (CPFVtx B)) ∈ (↑(cpf cs χ') : Set _) from (Finset.mem_filter.1 v.2).2)
  have h1 : (h v).1 ∈ Ψ (g ⟨x, hx⟩).1 := (H ⟨x, hx⟩ v).1 (by change v.1 ∈ Ψ x; rw [e]; exact Finset.mem_singleton_self _)
  have h2 := (H' ⟨x, hx⟩ (h'⁻¹ (h v))).2 (by rwa [pinv])
  change _ ∈ Ψ x at h2
  rw [e, Finset.mem_singleton] at h2
  have h3 : h'⁻¹ (h v) = v := Subtype.ext h2
  rw [Equiv.Perm.inv_eq_iff_eq] at h3
  exact h3

theorem car_right {g g' : Equiv.Perm (Pairs χ)} {h : Equiv.Perm (Vtx χ')} (H : Carries Ψ g h) (H' : Carries Ψ g' h) : g = g' := by
  refine Equiv.ext fun x => Subtype.ext (hB.2.1 (g x).2 (g' x).2 (Finset.ext fun v => ?_))
  have key : ∀ hv : v ∈ verts (cpf cs χ'), v ∈ Ψ (g x).1 ↔ v ∈ Ψ (g' x).1 := fun hv => by
    have a := H x (h⁻¹ ⟨v, hv⟩)
    have b := H' x (h⁻¹ ⟨v, hv⟩)
    rw [pinv] at a b
    exact a.symm.trans b
  exact ⟨fun hv => (key (face_vert (hB.1 (g x).2) hv)).1 hv, fun hv => (key (face_vert (hB.1 (g' x).2) hv)).2 hv⟩

theorem car_img {g : Equiv.Perm (Pairs χ)} {h : Equiv.Perm (Vtx χ')} {T : CPFVtx B → CPFVtx B} (hT : ∀ v, (h v).1 = T v.1) (H : ∀ x, Ψ (g x).1 = (Ψ x.1).image T) : Carries Ψ g h := by
  intro x v
  rw [H, hT]
  refine ⟨fun hv => Finset.mem_image_of_mem _ hv, fun hv => ?_⟩
  obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hv
  have hu' := face_vert (hB.1 x.2) hu
  have : h ⟨u, hu'⟩ = h v := Subtype.ext (by rw [hT, hT]; exact e)
  rw [← h.injective this]; exact hu

theorem car_iso {a b : Equiv.Perm (Pairs χ)} {c d : Equiv.Perm (Vtx χ')} (hac : Carries Ψ a c) (hbd : Carries Ψ b d) :
    ∃ e : Subgroup.closure ({a, b} : Set (Equiv.Perm (Pairs χ))) ≃* Subgroup.closure ({c, d} : Set (Equiv.Perm (Vtx χ'))), ∀ g, Carries Ψ g.1 (e g).1 :=
  grp_iso (Carries Ψ) (fun _ _ => Iff.rfl) (fun _ _ _ _ => car_mul) (fun _ _ => car_inv) (fun _ _ _ => car_left hB) (fun _ _ _ => car_right hB) hac hbd
end Car

/-- all parts at once, with one map `Φ` -/
theorem core (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    ∃ Φ, IsIdent χ Φ ∧ IsIso χ (P1C.swapC χ) (negF Φ) ∧
      ∃ S SR : Equiv.Perm (Pairs χ), IsSrc χ S SR ∧
        (∃ R S₁ S₂ : Equiv.Perm (Vtx χ), IsPrt χ R S₁ S₂ ∧ REM8.IsDih (χ.order + 2) R S₁ S₂ ∧ S₁ * S₂ = R ∧ Subgroup.closure {S₁, S₂} = Subgroup.closure {R, S₁} ∧ Carries Φ S S₁ ∧ Carries Φ SR S₂) ∧
        ∃ R S₁ S₂ : Equiv.Perm (Vtx (P1C.swapC χ)), IsPrt (P1C.swapC χ) R S₁ S₂ ∧ REM8.IsDih (χ.order + 2) R S₁ S₂ ∧ S₂ * S₁ = R⁻¹ ∧ Subgroup.closure {S₁, S₂} = Subgroup.closure {R, S₁} ∧
          Carries (negF Φ) S S₂ ∧ Carries (negF Φ) SR S₁ := by
  classical
  obtain ⟨-, -, Φ, ⟨b1, b2, b3, b4⟩, c1, ⟨n1, n2, n3⟩, -⟩ := P3P214N.unitProof_P3P214N B W M cs hM χ
  have fv : ∀ x ∈ P1B.cpfJV cs χ, ∀ v ∈ Φ x, v ∈ verts (cpf cs χ) := fun x hx v hv => face_vert (b2.1 hx) hv
  have nn : ∀ s : Finset (CPFVtx B), (s.image P1C.negV).image P1C.negV = s := fun s => by
    rw [Finset.image_image]; conv_rhs => rw [← Finset.image_id (s := s)]
    exact Finset.image_congr fun v _ => FCJOINE.neg_neg' v
  have hN : Set.BijOn (negF Φ) (P1B.cpfJV cs χ) (↑(cpf cs (P1C.swapC χ)) : Set (Finset (CPFVtx B))) := n1.comp b2
  have hI : IsIso χ (P1C.swapC χ) (negF Φ) := by
    refine ⟨hN, fun x hx y hy => ⟨fun h => (b3 x hx y hy).1 ?_, fun h => Finset.image_subset_image ((b3 x hx y hy).2 h)⟩, fun u x hx => ⟨(b4 u x hx).1, ?_⟩⟩
    · rw [← nn (Φ x), ← nn (Φ y)]; exact Finset.image_subset_image h
    · unfold negF; rw [(b4 u x hx).2]; exact n2 u _
  -- the maps on the faces
  have hs : ∀ x ∈ P1B.cpfJV cs χ, Φ (P1C.sJV χ x) = (Φ x).image (Sx χ) := fun x hx => by
    rw [← nn (Φ (P1C.sJV χ x)), (n3 x hx).2, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v hv => (FCJOINE.sx_fpt cs hM χ (fv x hx v hv)).symm
  have hsr : ∀ x ∈ P1B.cpfJV cs χ, Φ (P1C.srJV χ x) = (Φ x).image (SRx χ) := fun x hx => by
    rw [(c1 x hx).2]; exact Finset.image_congr fun v hv => (FCJOINE.srx_fpt cs hM χ (fv x hx v hv)).symm
  have ks : ∀ x ∈ P1B.cpfJV cs χ, negF Φ (P1C.sJV χ x) = (negF Φ x).image (SRx (P1C.swapC χ)) := fun x hx =>
    (n3 x hx).2.trans (Finset.image_congr fun v hv => (FCJOINE.srx_fpt cs hM _ (face_vert (hN.1 hx) hv)).symm)
  have ksr : ∀ x ∈ P1B.cpfJV cs χ, negF Φ (P1C.srJV χ x) = (negF Φ x).image (Sx (P1C.swapC χ)) := fun x hx => by
    unfold negF
    rw [(c1 x hx).2, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun v hv => ?_
    simp only [Function.comp]
    rw [FCJOINE.sx_fpt cs hM _ (face_vert (hN.1 hx) (Finset.mem_image_of_mem _ hv)), FCJOINE.neg_neg', FCJOINE.swap2]
  -- the printed maps, for both colourings
  obtain ⟨R, S₁, S₂, r1, r2, r3, r4, r5, -, r7⟩ := (FCJOINE.srcmaps_proof B W M cs hM χ).2 χ
  obtain ⟨R', S₁', S₂', q1, q2, q3, q4, -, q6, q7⟩ := (FCJOINE.srcmaps_proof B W M cs hM χ).2 (P1C.swapC χ)
  have ord : (P1C.swapC χ).order = χ.order := by
    unfold F16.Bicolouring.order
    rw [HXP1CAux.swap_prod, HXP1CAux.swap_prod]
    have e : χ.prod false * χ.prod true = MulAut.conj (χ.prod true)⁻¹ (χ.prod true * χ.prod false) := by rw [MulAut.conj_apply]; group
    have := orderOf_injective (MulAut.conj (χ.prod true)⁻¹).toMonoidHom (MulEquiv.injective _) (χ.prod true * χ.prod false)
    exact (congrArg orderOf e).trans this
  rw [ord] at q4
  -- the maps of the source are involutions
  have i1 : ∀ v ∈ verts (cpf cs χ), Sx χ (Sx χ v) = v := fun v hv => by
    rw [← r2 ⟨v, hv⟩, ← r2, ← Equiv.Perm.mul_apply, r4.2.1]; rfl
  have i2 : ∀ v ∈ verts (cpf cs χ), SRx χ (SRx χ v) = v := fun v hv => by
    have := (P7REFL.unitProof_P7REFL ⟨B, M, W, cs, χ, hM⟩).2.2.1 Refl.SR
    exact this.2.1 v hv
  have iS : Function.Involutive (fun x : Pairs χ => (⟨P1C.sJV χ x.1, (n3 x.1 x.2).1⟩ : Pairs χ)) := fun x => Subtype.ext (b2.2.1 (n3 _ (n3 _ x.2).1).1 x.2 (by
    change Φ (P1C.sJV χ (P1C.sJV χ x.1)) = _
    rw [hs _ (n3 _ x.2).1, hs _ x.2, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := Φ x.1)]
    exact Finset.image_congr fun v hv => i1 v (fv _ x.2 v hv)))
  have iSR : Function.Involutive (fun x : Pairs χ => (⟨P1C.srJV χ x.1, (c1 x.1 x.2).1⟩ : Pairs χ)) := fun x => Subtype.ext (b2.2.1 (c1 _ (c1 _ x.2).1).1 x.2 (by
    change Φ (P1C.srJV χ (P1C.srJV χ x.1)) = _
    rw [hsr _ (c1 _ x.2).1, hsr _ x.2, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := Φ x.1)]
    exact Finset.image_congr fun v hv => i2 v (fv _ x.2 v hv)))
  refine ⟨Φ, ⟨b1, ?_, b2, b3, b4⟩, hI, iS.toPerm, iSR.toPerm, ⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨R, S₁, S₂, ⟨r1, r2, r3⟩, r4, r5, r7, car_img b2 r2 fun x => hs _ x.2, car_img b2 r3 fun x => hsr _ x.2⟩,
    ⟨R', S₁', S₂', ⟨q1, q2, q3⟩, q4, q6, q7, car_img hN q3 fun x => ks _ x.2, car_img hN q2 fun x => ksr _ x.2⟩⟩
  rintro x ⟨f, hf, u, rfl⟩
  have e := b1 f hf u
  unfold P3P214N.Wbar at e
  rw [e]
  have m : ∀ v, v ∈ Printed.pointsFace χ f (u * χ.prod false) ↔ ∃ b ∈ f, (⟨b, F16.CoxeterSystem.geometricRepresentation cs (u * χ.prod false) (Printed.labelPoint χ b)⟩ : CPFVtx B) = v := fun v => by
    unfold Printed.pointsFace; exact @Finset.mem_image _ _ (_) _ _ _
  refine ⟨fun b => ⟨?_, fun hb => ⟨_, (m _).2 ⟨b, hb, rfl⟩, rfl⟩⟩, fun v hv v' hv' h => ?_⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (m _).1 hv
    exact hb
  · obtain ⟨b, hb, rfl⟩ := (m _).1 hv
    obtain ⟨b', hb', rfl⟩ := (m _).1 hv'
    obtain rfl : b = b' := h
    rfl

theorem jvrot : JVROT := by
  intro B W _ _ M _ _ cs hM χ
  obtain ⟨Φ, h1, h2, S, SR, h3, ⟨R, S₁, S₂, a1, a2, a3, a4, a5, a6⟩, R', S₁', S₂', b1, b2, b3, b4, b5, b6⟩ := core B W M cs hM χ
  exact ⟨Φ, h1, h2, S, SR, h3, ⟨R, S₁, S₂, a1, a3 ▸ car_mul a5 a6⟩, R', S₁', S₂', b1, b3 ▸ car_mul b5 b6⟩

theorem jvrem : JVREM := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨?_, fun _ S SR hSR hS => ⟨fun v hv => ⟨?_, ?_⟩, fun v hv => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨Φ, h1, h2, S, SR, h3, ⟨R, S₁, S₂, a1, a2, a3, a4, a5, a6⟩, R', S₁', S₂', b1, b2, b3, b4, b5, b6⟩ := core B W M cs hM χ
    refine ⟨Φ, h1, h2, S, SR, h3, ⟨R, S₁, S₂, a1, a2, a5, a6, ?_⟩, R', S₁', S₂', b1, b2, b5, b6, ?_⟩
    · rw [← a4]; exact car_iso h1.2.2.1 a5 a6
    · rw [← b4, Set.pair_comm S₁' S₂']; exact car_iso h2.1 b5 b6
  · rw [hS, FCJOINE.sx_fpt cs hM χ hv]
  · rw [hSR, FCJOINE.srx_fpt cs hM χ hv]
  · rw [hS, FCJOINE.neg_neg', FCJOINE.neg_neg', FCJOINE.srx_fpt cs hM _ hv]
  · rw [hSR, FCJOINE.sx_fpt cs hM _ hv, FCJOINE.swap2]

theorem unitProof_FLJOINW : UNIT_FLJOINW := ⟨jvrot, jvrem⟩

end FLJOINW
