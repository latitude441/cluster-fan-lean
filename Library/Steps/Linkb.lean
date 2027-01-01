/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Linkform
public import Library.Steps.Linkg
public import Library.Steps.Fandet
public import Library.Steps.Fancount
public import Library.Steps.Fanzeta
public import Library.Steps.P6s3
public import Library.Base080.Opt77
public import Library.Base080.Opt79

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LINKB

open F1 F16 F74 P6V Classical
open LINKFORM (top IsOri form om jj IsCyc IsCob push pull iota PhiT)

attribute [local instance] F16.CPFVtx.linearOrder

section Defs

/-- The order of the vertices of the doubled fan: first the first copy, then the second copy, each in the order of `CPF(W)`. -/
@[instance_reducible]
noncomputable def xiOrd (B : Type) : LinearOrder (XiVtx B) :=
  LinearOrder.lift' (fun v : XiVtx B => toLex (v.half, v.vtx)) (fun a b h => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    have h' := Prod.mk.inj (toLex.injective h)
    simp only at h'
    rw [h'.1, h'.2])

attribute [local instance] xiOrd

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The rays of the copy `b` of `X`: `b = false` is `ρ₁(X)`, `b = true` is `ρ₂(X)`. -/
noncomputable def cls (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) : Finset (XiVtx B) := (verts (cpf cs χ)).image (XiVtx.mk b)

/-- The chain or cochain `x` of `X`, on a copy of `X`: the value at a set of rays is the value of `x` at the set of the vertices. -/
noncomputable def lft {B : Type} (x : Finset (CPFVtx B) → ℤ) (s : Finset (XiVtx B)) : ℤ := x (s.image XiVtx.vtx)

/-- The basis `(e_1, ..., e_n, i e_1, ..., i e_n)` of `V ⊕ iV`, `e` the basis of the simple roots. -/
noncomputable def std (B : Type) [Fintype B] : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
  ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).prod Finsupp.basisSingleOne).reindex
    (((Fintype.equivFin B).sumCongr (Fintype.equivFin B)).trans finSumFinEquiv)

end Defs

attribute [local instance] xiOrd

section Defs2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The linking form of the two copies: `V(x, z) = lk(ρ₁ x, ρ₂ z)`. -/
noncomputable def V (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (x z : Finset (CPFVtx B) → ℤ) : ℤ :=
  LINKG.lk (std B) (xiRay χ k) (Xi cs χ ω k) (cls cs χ false) (cls cs χ true) (lft x) (lft z)

/-- The joining map of the doubled fan, from the cochains of the second copy to the chains of the first copy, read on `X`. -/
noncomputable def FX (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (φ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) : ℤ :=
  LINKG.FF (std B) (xiRay χ k) (Xi cs χ ω k) (cls cs χ true) (lft φ) (s.image (XiVtx.mk false))

end Defs2

section Statement

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- (Lemma 7) The doubled cluster fan with its two copies of `X` is in the setting (H) of Theorem G; each copy is a copy of the complex `X`; two facets of `X` are
joined exactly if the first copy of the one and the second copy of the other span a cone; the sign of this cone in the orientation `(e, i e)` is the product of the
coefficients of the two oriented facets; and the joining map of the fan is the link map `Φ`. -/
def DoubledFan (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  LINKG.TwoClass (Fintype.card B) (xiRay χ k) (Xi cs χ ω k) (cls cs χ false) (cls cs χ true) ∧
  (∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Xi cs χ ω k ↔ s ∈ cpf cs χ) ∧
  (∀ s ∈ top cs χ, ∀ t ∈ top cs χ, s.image (XiVtx.mk false) ∪ t.image (XiVtx.mk true) ∈ Xi cs χ ω k ↔ QGFlats.Joined χ s t) ∧
  (∀ C ∈ clusters χ, ∀ z : W, om χ o (cfacet χ C z) = o C * osign χ C z) ∧
  (∀ s ∈ top cs χ, ∀ t ∈ top cs χ, QGFlats.Joined χ s t →
    LINKG.sgJ (std B) (xiRay χ k) (s.image (XiVtx.mk false)) (t.image (XiVtx.mk true)) = om χ o s * om χ o t) ∧
  ∀ φ, ∀ s ∈ top cs χ, FX cs χ ω k φ s = P6THAW.Phi χ o φ s

/-- and `lk(ρ₁ ·, ρ₂ ·)` is a perfect form on the group of the top cycles of `X`.
Matrices: for a basis `x` of the top cycles and dual cochains `φ`, `(matrix of B)^T · (matrix of lk) = (-1)^n`; so the matrix of `lk` is `(-1)^n` times the transposed inverse of the matrix of `B`. -/
def LinkForm (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (∀ (b : Bool) z, LINKG.IsTop (Xi cs χ ω k) (cls cs χ b) (Fintype.card B) (lft z) ↔ IsCyc χ z) ∧
  (∀ φ z, IsCyc χ z → V cs χ ω k (P6THAW.Phi χ o φ) z = (-1) ^ Fintype.card B * ∑ s ∈ top cs χ, φ s * z s) ∧
  (∀ φ ψ, V cs χ ω k (P6THAW.Phi χ o φ) (P6THAW.Phi χ o ψ) = (-1) ^ Fintype.card B * form χ o φ ψ) ∧
  (∀ l : LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)) →ₗ[ℤ] ℤ,
    ∃ x, IsCyc χ x ∧ (∀ (z : Finset (CPFVtx B) → ℤ) (hz : IsCyc χ z), V cs χ ω k x z = l ⟨fun s => z s.1, hz⟩) ∧
      ∀ y, IsCyc χ y → (∀ (z : Finset (CPFVtx B) → ℤ) (hz : IsCyc χ z), V cs χ ω k y z = l ⟨fun s => z s.1, hz⟩) → ∀ s ∈ top cs χ, y s = x s) ∧
  ∀ (r : ℕ) (x φ : Fin r → Finset (CPFVtx B) → ℤ), (∀ i, IsCyc χ (x i)) → (∀ c, IsCyc χ c → ∃ a : Fin r → ℤ, ∀ s ∈ top cs χ, c s = ∑ i, a i * x i s) →
    (∀ i j, ∑ s ∈ top cs χ, φ i s * x j s = if i = j then 1 else 0) →
      (Matrix.of fun i j => form χ o (φ i) (φ j)).transpose * (Matrix.of fun i j => V cs χ ω k (x i) (x j)) = ((-1 : ℤ) ^ Fintype.card B) • (1 : Matrix (Fin r) (Fin r) ℤ)

/-- The duality `H^(n-1)(X; ℤ) ≅ H_(n-1)(X; ℤ)`, given by the map `Phi`: its values are cycles, each cycle is a value, and its kernel consists of the coboundaries. -/
def DualityA (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) : Prop :=
  (∀ φ, IsCyc χ (P6THAW.Phi χ o φ)) ∧ (∀ c, IsCyc χ c → ∃ φ, ∀ s ∈ top cs χ, c s = P6THAW.Phi χ o φ s) ∧
  (∀ φ, (∀ s ∈ top cs χ, P6THAW.Phi χ o φ s = 0) ↔ IsCob χ φ) ∧ P6LKGEN.TheoremA χ o

/-- `V(x, z) = lk(ρ₁ x, ρ₂ z)` has the law
`V(x, z) = (-1)^n V(R z, x)`, and it is invariant under `R`. -/
def LinkRotation (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (∀ v ∈ verts (cpf cs χ), FANZETA.zmul χ (xiRay χ k ⟨false, v⟩) = xiRay χ k ⟨true, v⟩ ∧ FANZETA.zmul χ (xiRay χ k ⟨true, v⟩) = xiRay χ k ⟨false, Rx χ v⟩) ∧
  ∀ x z, IsCyc χ x → IsCyc χ z → V cs χ ω k x z = (-1) ^ Fintype.card B * V cs χ ω k (push χ (Rx χ) z) x ∧
    V cs χ ω k (push χ (Rx χ) x) (push χ (Rx χ) z) = V cs χ ω k x z

/-- `ρ'₁(ι v) = conj ρ₂(v)`, `ρ'₂(ι v) = conj ρ₁(v)`; the fan is the same set of cones, and it is invariant under the
conjugation; and `V'(ι x, ι z) = V(z, x)`. -/
def OneFan (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (k' : (B →₀ ℝ) → ZMod (2 * ((QGFan.op χ).order + 2))) : Prop :=
  (∀ v ∈ verts (cpf cs χ), xiRay (QGFan.op χ) k' ⟨false, iota v⟩ = FANZETA.conj (xiRay χ k ⟨true, v⟩) ∧
    xiRay (QGFan.op χ) k' ⟨true, iota v⟩ = FANZETA.conj (xiRay χ k ⟨false, v⟩)) ∧
  FANZETA.cones cs (QGFan.op χ) ω k' = FANZETA.cones cs χ ω k ∧
  (fun K => FANZETA.conj '' K) '' FANZETA.cones cs χ ω k = FANZETA.cones cs χ ω k ∧
  ∀ x z, IsCyc χ x → IsCyc χ z → V cs (QGFan.op χ) ω k' (push χ iota x) (push χ iota z) = V cs χ ω k z x

end Statement

def UNIT_LINKB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
      ((∃ ω k, IsFundamentalWeights M ω ∧ IsDecoration cs χ k) ∧ ∃ o, IsOri χ o) ∧
      ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ o, IsOri χ o →
        DoubledFan χ o ω k ∧ LinkForm χ o ω k ∧ DualityA χ o ∧ LinkRotation χ ω k ∧ ∀ k', IsDecoration cs (QGFan.op χ) k' → OneFan χ ω k k'

section Parts

open HXT41 (levIdx)

section Core

open P6DIHLINK QGFan
open private invSign clusterOrientation dsign listedMatrix from Library.Steps.P6dihgen

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs} {o : Finset (B →₀ ℝ) → ℤ} {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "n" => Fintype.card B

theorem mk_mono (b : Bool) : StrictMono (XiVtx.mk b : CPFVtx B → XiVtx B) := by
  intro v w h
  change toLex (b, v) < toLex (b, w)
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem mk_inj (b : Bool) : Function.Injective (XiVtx.mk b : CPFVtx B → XiVtx B) := (mk_mono b).injective

theorem vtx_mk (b : Bool) (s : Finset (CPFVtx B)) : (s.image (XiVtx.mk b)).image XiVtx.vtx = s := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun _ _ => rfl).trans Finset.image_id

theorem lft_mk (x : Finset (CPFVtx B) → ℤ) (b : Bool) (s : Finset (CPFVtx B)) : lft x (s.image (XiVtx.mk b)) = x s := by
  unfold lft; rw [vtx_mk]

theorem facets_ord {V : Type} (I J : LinearOrder V) (Δ : Finset (Finset V)) : @F1.facets V I Δ = @F1.facets V J Δ := by
  ext s; simp only [F1.facets, Finset.mem_filter]

/-- The transition element of a sheet gives the partner element. -/
theorem sheet_partner (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {C D : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {r : W} (hr : SheetAdj cs χ ω k C D r) :
    Partner χ C D (χ.prod false * r * (χ.prod false)⁻¹) := by
  have hc := HXP6S3Aux.mem_clusters_iff.mp hC
  have hd := HXP6S3Aux.mem_clusters_iff.mp hD
  intro b hb x hx
  obtain ⟨hp, hap⟩ := HXT41.levIdx_spec cs hM χ (HXT80.mem_aPos_of_isCluster hd hx)
  obtain ⟨hq, hbq⟩ := HXT41.levIdx_spec cs hM χ (HXT80.mem_aPos_of_isCluster hc hb)
  have hw := HXT80.sheet_label cs χ ω k (F79.Base.spec cs hM χ) (F79.Base.levEq cs hM χ)
      (F79.Base.mixIff cs hM χ ω hω k hk) (F79.Base.chainFixLow cs hM χ) (F79.Base.chainFixHigh cs hM χ)
      (F79.Base.clusterSpans cs hM χ) C D hc hd r hr x hx (levIdx χ x) hp hap
  simp only [P6V.lpt, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
    F16.Glue.geometricForm_geometricRepresentation, hw]
  exact HXP6S3Aux.label_pairing_eq_beta hM hC hb hp hq hap hbq

theorem part_unique (hM : IsIrreducible M) (hn : 2 ≤ n) {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {ρ ρ' : W}
    (h : Partner χ C D ρ) (h' : Partner χ C D ρ') : ρ = ρ' :=
  ((P6LKGEN.unitProof_P6LKGEN B W M cs hM hn χ).1 C hC D hD).unique h h'

theorem cfacet_eq (C : Finset (B →₀ ℝ)) (z : W) :
    cfacet χ C z = C.image (fun a => (⟨a, σ (z * χ.prod false) (xv χ a)⟩ : CPFVtx B)) := by
  unfold cfacet
  refine Finset.image_congr fun a _ => ?_
  change (⟨a, σ z (σ (χ.prod false) (xv χ a))⟩ : CPFVtx B) = _
  rw [F16.Glue.geometricRepresentation_mul_apply]

/-- The union of the two copies of facets `s`, `t`. -/
noncomputable def uu (s t : Finset (CPFVtx B)) : Finset (XiVtx B) := s.image (XiVtx.mk false) ∪ t.image (XiVtx.mk true)

theorem uu_eq (C D : Finset (B →₀ ℝ)) (u r : W) :
    (C.image (fun a => (⟨false, ⟨a, σ u (xv χ a)⟩⟩ : XiVtx B)) ∪ D.image (fun b => (⟨true, ⟨b, σ (u * r) (xv χ b)⟩⟩ : XiVtx B))) =
      uu (cfacet χ C (u * (χ.prod false)⁻¹)) (cfacet χ D (u * (χ.prod false)⁻¹ * (χ.prod false * r * (χ.prod false)⁻¹))) := by
  unfold uu
  rw [cfacet_eq, cfacet_eq, Finset.image_image, Finset.image_image, inv_mul_cancel_right]
  have : u * (χ.prod false)⁻¹ * (χ.prod false * r * (χ.prod false)⁻¹) * χ.prod false = u * r := by group
  rw [this]
  rfl

/-- (Lemma 7) The maximal cones of the doubled fan are the pairs of joined facets of `X`. -/
theorem facet_xi (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (c : Finset (XiVtx B)) :
    c ∈ facets (Xi cs χ ω k) ↔ ∃ s ∈ top cs χ, ∃ t ∈ top cs χ, QGFlats.Joined χ s t ∧ c = uu s t := by
  have hF : c ∈ facets (Xi cs χ ω k) ↔ _ :=
    Iff.trans (by rw [facets_ord (xiOrd B) (XiVtx.linearOrder B)]) (F79.mem_facets_xi_iff cs χ ω k c)
  have key : c ∈ facets (Xi cs χ ω k) ↔ ∃ C D : Finset (B →₀ ℝ), IsCluster χ C ∧ IsCluster χ D ∧ ∃ u r : W, SheetAdj cs χ ω k C D r ∧
      c = uu (cfacet χ C (u * (χ.prod false)⁻¹)) (cfacet χ D (u * (χ.prod false)⁻¹ * (χ.prod false * r * (χ.prod false)⁻¹))) := by
    simp only [← uu_eq]
    convert hF
  rw [key]
  constructor
  · rintro ⟨C, D, hC, hD, u, r, hr, rfl⟩
    have hC' := HXP6S3Aux.mem_clusters_iff.mpr hC
    have hD' := HXP6S3Aux.mem_clusters_iff.mpr hD
    exact ⟨_, cfacet_mem_top hC' _, _, cfacet_mem_top hD' _, (LINKFORM.partner_iff_joined _ _).2 (sheet_partner hM hω hk hC' hD' hr), rfl⟩
  · rintro ⟨s, hs, t, ht, hj, rfl⟩
    obtain ⟨C, hC, z, rfl⟩ := top_cfacet hs
    obtain ⟨D, hD, z', rfl⟩ := top_cfacet ht
    have hC' := HXP6S3Aux.mem_clusters_iff.mp hC
    have hD' := HXP6S3Aux.mem_clusters_iff.mp hD
    obtain ⟨r, hr⟩ := ROTCM.u1e B W M cs hM χ ω hω k hk C D hC' hD'
    have h1 : Partner χ C D (z⁻¹ * z') := (LINKFORM.partner_iff_joined z _).1 (by rwa [mul_inv_cancel_left])
    have h2 := part_unique hM hn hC hD h1 (sheet_partner hM hω hk hC hD hr)
    refine ⟨C, D, hC', hD', z * χ.prod false, r, hr, ?_⟩
    rw [mul_inv_cancel_right, ← h2, mul_inv_cancel_left]

theorem top_card {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) : s.card = n := by
  have := (Finset.mem_filter.1 hs).2; omega

theorem uu_card {s t : Finset (CPFVtx B)} (hs : s ∈ top cs χ) (ht : t ∈ top cs χ) : (uu s t).card = n + n := by
  unfold uu
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (mk_inj _), Finset.card_image_of_injective _ (mk_inj _), top_card hs, top_card ht]
  refine Finset.disjoint_left.2 fun v hv hv' => ?_
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨b, _, h⟩ := Finset.mem_image.1 hv'
  exact absurd (XiVtx.mk.inj h).1 (by decide)

theorem mem_uu {s t : Finset (CPFVtx B)} {b : Bool} {v : CPFVtx B} : (⟨b, v⟩ : XiVtx B) ∈ uu s t ↔ (b = false ∧ v ∈ s) ∨ (b = true ∧ v ∈ t) := by
  unfold uu
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · obtain ⟨h1, h2⟩ := XiVtx.mk.inj h; subst h1; subst h2; exact Or.inl ⟨rfl, ha⟩
    · obtain ⟨h1, h2⟩ := XiVtx.mk.inj h; subst h1; subst h2; exact Or.inr ⟨rfl, ha⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨v, h, rfl⟩
    · exact Or.inr ⟨v, h, rfl⟩

theorem uu_inj {s t s' t' : Finset (CPFVtx B)} (h : uu s t = uu s' t') : s = s' ∧ t = t' := by
  constructor <;> ext v
  · have h1 : (⟨false, v⟩ : XiVtx B) ∈ uu s t ↔ (⟨false, v⟩ : XiVtx B) ∈ uu s' t' := by rw [h]
    simpa [mem_uu] using h1
  · have h1 : (⟨true, v⟩ : XiVtx B) ∈ uu s t ↔ (⟨true, v⟩ : XiVtx B) ∈ uu s' t' := by rw [h]
    simpa [mem_uu] using h1

theorem facet_above (c : Finset (XiVtx B)) (hc : c ∈ Xi cs χ ω k) : ∃ d ∈ facets (Xi cs χ ω k), c ⊆ d := by
  obtain ⟨d, h1, h2⟩ := Finset.exists_le_maximal _ hc
  refine ⟨d, Finset.mem_filter.2 ⟨h2.prop, fun t ht hdt => Finset.Subset.antisymm hdt (h2.le_of_ge ht hdt)⟩, h1⟩

/-- (Lemma 7) Two facets of `X` are joined exactly if the rays of the first copy of the one and of the second copy of the other span a cone. -/
theorem uu_mem (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {s t : Finset (CPFVtx B)}
    (hs : s ∈ top cs χ) (ht : t ∈ top cs χ) : uu s t ∈ Xi cs χ ω k ↔ QGFlats.Joined χ s t := by
  constructor
  · intro h
    obtain ⟨d, hd, hsd⟩ := facet_above _ h
    obtain ⟨s', hs', t', ht', hj, rfl⟩ := (facet_xi hM hn hω hk d).1 hd
    obtain ⟨rfl, rfl⟩ := uu_inj (Finset.eq_of_subset_of_card_le hsd (by rw [uu_card hs ht, uu_card hs' ht']))
    exact hj
  · intro h
    exact (Finset.mem_filter.1 ((facet_xi hM hn hω hk _).2 ⟨s, hs, t, ht, h, rfl⟩)).1

/-- (Lemma 7 (ii)) The doubled cluster fan with its two copies of `X` is in the setting (H). -/
theorem twoClass (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) :
    LINKG.TwoClass n (xiRay χ k) (Xi cs χ ω k) (cls cs χ false) (cls cs χ true) := by
  have hfan := ((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).1
  have hcl : ∀ {b b' : Bool} {v : CPFVtx B}, (⟨b, v⟩ : XiVtx B) ∈ cls cs χ b' ↔ b = b' ∧ v ∈ verts (cpf cs χ) := by
    intro b b' v
    unfold cls
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, h⟩; obtain ⟨h1, h2⟩ := XiVtx.mk.inj h; exact ⟨h1.symm, h2 ▸ hw⟩
    · rintro ⟨rfl, h⟩; exact ⟨v, h, rfl⟩
  have hint : ∀ s ∈ top cs χ, ∀ t ∈ top cs χ, uu s t ∩ cls cs χ false = s.image (XiVtx.mk false) ∧ uu s t ∩ cls cs χ true = t.image (XiVtx.mk true) := by
    intro s hs t ht
    have h1 := LINKFORM.face_verts hs
    have h2 := LINKFORM.face_verts ht
    constructor <;> ext ⟨b, v⟩ <;> rw [Finset.mem_inter, mem_uu, hcl, Finset.mem_image]
    · constructor
      · rintro ⟨h | h, h3⟩
        · exact ⟨v, h.2, by rw [h.1]⟩
        · exact absurd (h.1.symm.trans h3.1) (by decide)
      · rintro ⟨w, hw, h⟩; obtain ⟨rfl, rfl⟩ := XiVtx.mk.inj h; exact ⟨Or.inl ⟨rfl, hw⟩, rfl, h1 hw⟩
    · constructor
      · rintro ⟨h | h, h3⟩
        · exact absurd (h.1.symm.trans h3.1) (by decide)
        · exact ⟨v, h.2, by rw [h.1]⟩
      · rintro ⟨w, hw, h⟩; obtain ⟨rfl, rfl⟩ := XiVtx.mk.inj h; exact ⟨Or.inr ⟨rfl, hw⟩, rfl, h2 hw⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hfan
    exact ⟨h1, h2, h3, fun c hc c' hc' => (h4 c hc c' hc').trans (congrArg (F75.coneOf (xiRay χ k)) (by ext v; simp only [Finset.mem_inter])), h5⟩
  · refine Finset.disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨b, v⟩ := v
    exact absurd ((hcl.1 hv).1.symm.trans (hcl.1 hv').1) (by decide)
  · intro c hc v hv
    obtain ⟨d, hd, hcd⟩ := facet_above _ hc
    obtain ⟨s, hs, t, ht, -, rfl⟩ := (facet_xi hM hn hω hk d).1 hd
    obtain ⟨b, v⟩ := v
    rcases mem_uu.1 (hcd hv) with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Finset.mem_union_left _ (hcl.2 ⟨rfl, LINKFORM.face_verts hs h⟩)
    · exact Finset.mem_union_right _ (hcl.2 ⟨rfl, LINKFORM.face_verts ht h⟩)
  · intro c hc
    obtain ⟨s, hs, t, ht, -, rfl⟩ := (facet_xi hM hn hω hk c).1 hc
    rw [(hint s hs t ht).1, Finset.card_image_of_injective _ (mk_inj _), top_card hs]
  · intro c hc
    obtain ⟨s, hs, t, ht, -, rfl⟩ := (facet_xi hM hn hω hk c).1 hc
    rw [(hint s hs t ht).2, Finset.card_image_of_injective _ (mk_inj _), top_card ht]

/-- The facets of the class complexes are the copies of the facets of `X`. -/
theorem tp_eq (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (b : Bool) :
    LINKG.tp (Xi cs χ ω k) (cls cs χ b) n = (top cs χ).image (fun s => s.image (XiVtx.mk b)) := by
  have hH := F74.xi_half_faces cs χ ω k (ROTCM.u1e B W M cs hM χ ω hω k hk)
  ext c
  rw [LINKG.mem_tp, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : (c.image XiVtx.vtx).image (XiVtx.mk b) = c := by
      rw [Finset.image_image]
      refine (Finset.image_congr fun v hv => ?_).trans Finset.image_id
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 (h2 hv)
      rfl
    refine ⟨c.image XiVtx.vtx, ?_, h4⟩
    have h5 : c.image XiVtx.vtx ∈ cpf cs χ := (hH b _).1 (by have h6 := h1; rw [← h4] at h6; convert h6)
    refine Finset.mem_filter.2 ⟨h5, ?_⟩
    have h6 : (c.image XiVtx.vtx).card = n := by rw [← h3, ← h4, vtx_mk, Finset.card_image_of_injective _ (mk_inj _)]
    omega
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, Finset.image_subset_image (LINKFORM.face_verts hs), by rw [Finset.card_image_of_injective _ (mk_inj _), top_card hs]⟩
    have := (hH b s).2 (Finset.mem_filter.1 hs).1
    convert this

end Core

section Sign

open P6DIHLINK QGFan
open private invSign clusterOrientation dsign listedMatrix from Library.Steps.P6dihgen

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs} {o : Finset (B →₀ ℝ) → ℤ} {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "n" => Fintype.card B
local notation "S" => (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ))

theorem det_sign (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {a a' : B → B →₀ ℝ}
    (ha : FANDET.Lists χ a) (ha' : FANDET.Lists χ a') {r : W} (hr : SheetAdj cs χ ω k (Finset.univ.image a) (Finset.univ.image a') r) (g : W) :
    SignType.sign (((S).prod (S)).det (Sum.elim (fun i => xiRay χ k ⟨false, ⟨a i, σ g (xv χ (a i))⟩⟩)
      fun j => xiRay χ k ⟨true, ⟨a' j, σ (g * r) (xv χ (a' j))⟩⟩)) = FANDET.ori a * FANDET.ori a' := by
  obtain ⟨G, hG, -⟩ := (FANDET.unitProof_FANDET B W M cs hM χ).2.1 a a' ha ha'
  have hcl := (F76.OneSheet.isCluster_iff cs χ _).mp ha.2
  have hsp := F76.OneSheet.span_xv_eq_top cs χ _ hcl.1 hcl.2
  have hsp' : ⊤ ≤ Submodule.span ℝ (Set.range fun i => xv χ (a i)) := by
    rw [← hsp]
    refine Submodule.span_mono ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, _, h⟩ := Finset.mem_image.1 x.2
    exact ⟨i, congrArg (xv χ) h⟩
  let b : Module.Basis B ℝ (B →₀ ℝ) := basisOfTopLeSpanOfCardEqFinrank (fun i => xv χ (a i)) hsp' (by simp)
  have hb : ∀ i, b i = xv χ (a i) := fun i => by simp [b]
  have hdet := F79.facet_det F80.Opt77.hx77 F80.Opt79.hx79 cs hM χ ω hω k hk a a' ha.1 ha'.1 ha.2 ha'.2 r hr b hb G hG
  have h3 := (FANDET.unitProof_FANDET B W M cs hM χ).2.2.1 a a' ha ha' G hG
  have hs := h3.2.2.1 (Real.pi / ((χ.order : ℝ) + 2)) (by positivity) (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))
  have hsame : Matrix.det (Matrix.of fun i j => Real.sin (Real.pi * (F79.elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j) =
      (FANDET.sinM χ a a' G (Real.pi / ((χ.order : ℝ) + 2))).det := by
    congr 1; ext i j; simp only [Matrix.of_apply, FANDET.sinM, FANDET.E]; congr 2; ring
  rw [hsame] at hdet
  set F := Sum.elim (fun i => xiRay χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩) (fun j => xiRay χ k ⟨true, ⟨a' j, σ r (xv χ (a' j))⟩⟩) with hF
  have hmove : (Sum.elim (fun i => xiRay χ k ⟨false, ⟨a i, σ g (xv χ (a i))⟩⟩) fun j => xiRay χ k ⟨true, ⟨a' j, σ (g * r) (xv χ (a' j))⟩⟩) =
      (LinearMap.prodMap (σ g) (σ g)) ∘ F := by
    funext x
    rcases x with i | j
    · exact F79.Rays.xiRay_act cs χ k g false ⟨a i, xv χ (a i)⟩
    · have := F79.Rays.xiRay_act cs χ k g true ⟨a' j, σ r (xv χ (a' j))⟩
      rw [Function.comp_apply, hF, Sum.elim_inr, Sum.elim_inr, F16.Glue.geometricRepresentation_mul_apply]; exact this
  have e1 : ∀ f : B ⊕ B → (B →₀ ℝ) × (B →₀ ℝ), ((S).prod (S)).det f = ((S).det b) ^ 2 * (b.prod b).det f := fun f => by
    have t2 := congrArg (fun q => q f) (((S).prod (S)).det.eq_smul_basis_det (b.prod b))
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at t2
    rw [t2, HXT79.prod_det_basis]
  have hgdet : LinearMap.det (σ g) ≠ 0 := by
    intro h0
    have : LinearMap.det (σ (g * g⁻¹)) = 0 := by rw [map_mul, map_mul, h0, zero_mul]
    rw [mul_inv_cancel, map_one, map_one] at this
    exact one_ne_zero this
  have hSb : (S).det b ≠ 0 := ((S).isUnit_det b).ne_zero
  rw [hmove, e1, HXT79.prod_det_map, hF, hdet, sign_mul, sign_mul, sign_pos (by positivity : (0 : ℝ) < (S).det b ^ 2),
    sign_pos (by positivity : (0 : ℝ) < LinearMap.det (σ g) ^ 2), one_mul, one_mul, hs.2, h3.2.2.2.1]

/-- The label map of the earlier paper on twisted integral duality is linear. -/
noncomputable def Lm (χ : Bicolouring cs) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.linearCombination ℝ (fun i => TWU.epsCol χ i • TWM.fundW M i)

theorem Lm_eq (x : B →₀ ℝ) : Lm χ x = TWU.lamV χ x := by
  unfold Lm TWU.lamV
  rw [Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun i _ => by rw [smul_smul]

theorem listed_eq (f : Fin n → B →₀ ℝ) : (listedMatrix χ f).det = LinearMap.det (Lm χ) * (S).det (fun j : B => f (Fintype.equivFin B j)) := by
  rw [← Module.Basis.det_comp, Module.Basis.det_apply]
  congr 1
  ext i j
  rw [Module.Basis.toMatrix_apply, Function.comp_apply, Lm_eq]
  rfl

/-- The labels of the vertices of a facet, in the order of the vertices. -/
noncomputable def lab (s : Finset (CPFVtx B)) (hs : s.card = n) (i : Fin n) : B →₀ ℝ := (s.orderEmbOfFin hs i).root

theorem mem_cf {C : Finset (B →₀ ℝ)} {z : W} {v : CPFVtx B} (hv : v ∈ cfacet χ C z) :
    v.root ∈ C ∧ v = vtx χ z v.root := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨ha, rfl⟩

theorem lab_inj {C : Finset (B →₀ ℝ)} {z : W} (hs : (cfacet χ C z).card = n) : Function.Injective (lab (cfacet χ C z) hs) := by
  intro i j h
  have h1 := (mem_cf (Finset.orderEmbOfFin_mem _ hs i)).2
  have h2 := (mem_cf (Finset.orderEmbOfFin_mem _ hs j)).2
  refine ((cfacet χ C z).orderEmbOfFin hs).injective ?_
  rw [h1, h2]
  exact congrArg _ h

theorem lab_image {C : Finset (B →₀ ℝ)} {z : W} (hC : C.card = n) (hs : (cfacet χ C z).card = n) : Finset.univ.image (lab (cfacet χ C z) hs) = C := by
  refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    exact (mem_cf (Finset.orderEmbOfFin_mem _ hs i)).1
  · rw [Finset.card_image_of_injective _ (lab_inj hs), Finset.card_univ, Fintype.card_fin, hC]

section
attribute [local instance] P6V.rootOrder

theorem inv_mono {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictMono f) (s : Finset α) : invSign f s = 1 := by
  unfold invSign
  rw [Finset.filter_false_of_mem, Finset.card_empty, pow_zero]
  rintro ⟨x, y⟩ _ ⟨h1, h2⟩
  exact absurd (hf h1) (not_lt.2 h2.le)

theorem osign_lab {C : Finset (B →₀ ℝ)} {z : W} (hC : C.card = n) (hs : (cfacet χ C z).card = n) :
    invSign (lab (cfacet χ C z) hs) Finset.univ * osign χ C z = 1 := by
  have h1 : vtx χ z ∘ lab (cfacet χ C z) hs = (cfacet χ C z).orderEmbOfFin hs := by
    funext i
    exact (mem_cf (Finset.orderEmbOfFin_mem _ hs i)).2.symm
  have h2 := invSign_comp (s := Finset.univ) (f := lab (cfacet χ C z) hs) (g := vtx χ z) (lab_inj hs).injOn (vtx_inj z).injOn
  rw [h1, inv_mono ((cfacet χ C z).orderEmbOfFin hs).strictMono, lab_image hC hs] at h2
  exact h2.symm

theorem dsign_split {x y : ℝ} (h : x * y ≠ 0) : dsign (x * y) = dsign x * (SignType.sign y : ℤ) := by
  have hx := left_ne_zero_of_mul h
  have hy := right_ne_zero_of_mul h
  unfold dsign
  rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2
  · rw [if_pos (mul_pos_of_neg_of_neg h1 h2), if_neg h1.not_gt, sign_neg h2]; rfl
  · rw [if_neg (mul_neg_of_neg_of_pos h1 h2).not_gt, if_neg h1.not_gt, sign_pos h2]; rfl
  · rw [if_neg (mul_neg_of_pos_of_neg h1 h2).not_gt, if_pos h1, sign_neg h2]; rfl
  · rw [if_pos (mul_pos h1 h2), if_pos h1, sign_pos h2]; rfl

/-- The coefficient of the oriented facet is the orientation of the labels in the order of the vertices, up to one sign for all facets. -/
theorem om_ori (hM : IsIrreducible M) (hn : 2 ≤ n) (ho : IsOri χ o) : ∃ c : ℤ, c * c = 1 ∧ ∀ s (hs : s ∈ top cs χ),
    om χ o s = c * (FANDET.ori (fun i : B => lab s (top_card hs) (Fintype.equivFin B i)) : ℤ) := by
  rcases (top cs χ).eq_empty_or_nonempty with h | ⟨s0, h0⟩
  · exact ⟨1, one_mul 1, fun s hs => by rw [h] at hs; exact absurd hs (Finset.notMem_empty s)⟩
  obtain ⟨C0, hC0, z0, rfl⟩ := top_cfacet h0
  have hc2 : ∀ C (hC : C ∈ clusters χ) z, clusterOrientation χ o C * clusterOrientation χ o C = 1 ∧
      om χ o (cfacet χ C z) = clusterOrientation χ o C * dsign (listedMatrix χ (lab (cfacet χ C z) (top_card (cfacet_mem_top hC z)))).det := by
    intro C hC z
    have hs := top_card (cfacet_mem_top (χ := χ) hC z)
    have hCn := (cluster_iff.mp hC).2
    have h1 := orientation_listing (χ := χ) o hC (lab_inj hs) (lab_image hCn hs)
    have h2 := osign_lab (χ := χ) hCn hs
    have h3 := invSign_sq (lab (cfacet χ C z) hs) Finset.univ
    have h4 := dsign_sq (listedMatrix χ (lab (cfacet χ C z) hs)).det
    have h5 : o C * o C = 1 := by rcases ho.2 C hC with h | h <;> rw [h] <;> norm_num
    rw [LINKFORM.om_at hM o hC, h1]
    generalize invSign (lab (cfacet χ C z) hs) Finset.univ = i at *
    generalize dsign (listedMatrix χ (lab (cfacet χ C z) hs)).det = d at *
    generalize osign χ C z = q at *
    constructor
    · linear_combination i * i * d * d * h5 + d * d * h3 + h4
    · linear_combination o C * i * h2 - o C * q * h3 - o C * i * h4
  refine ⟨clusterOrientation χ o C0 * dsign (LinearMap.det (Lm χ)), ?_, fun s hs => ?_⟩
  · linear_combination dsign (LinearMap.det (Lm χ)) * dsign (LinearMap.det (Lm χ)) * (hc2 C0 hC0 z0).1 + dsign_sq (LinearMap.det (Lm χ))
  · obtain ⟨C, hC, z, rfl⟩ := top_cfacet hs
    have hne := listed_det_ne hC (lab_inj (top_card (cfacet_mem_top hC z))) (lab_image (cluster_iff.mp hC).2 (top_card (cfacet_mem_top hC z)))
    rw [listed_eq] at hne
    rw [(hc2 C hC z).2, orientation_connected hM hn ho.1 hC hC0, listed_eq, dsign_split hne]
    unfold FANDET.ori
    ring

end

theorem srt_mk (s : Finset (CPFVtx B)) (hs : s.card = n) (b : Bool) :
    LINKG.srt n (xiRay χ k) (s.image (XiVtx.mk b)) = fun i => xiRay χ k ⟨b, s.orderEmbOfFin hs i⟩ := by
  have hc : (s.image (XiVtx.mk b)).card = n := (Finset.card_image_of_injective _ (mk_inj b)).trans hs
  rw [LINKG.srt_of _ hc]
  have h1 := Finset.orderEmbOfFin_unique hc (f := fun i => XiVtx.mk b (s.orderEmbOfFin hs i))
    (fun i => Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ hs i)) ((mk_mono b).comp (s.orderEmbOfFin hs).strictMono)
  funext i
  rw [Function.comp_apply, ← h1]

/-- (Lemma 7 (iii)) The sign of a pair of joined facets is the product of the coefficients of the oriented facets. -/
theorem sg_eq (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (ho : IsOri χ o)
    {s t : Finset (CPFVtx B)} (hs : s ∈ top cs χ) (ht : t ∈ top cs χ) (hj : QGFlats.Joined χ s t) :
    LINKG.sgJ (std B) (xiRay χ k) (s.image (XiVtx.mk false)) (t.image (XiVtx.mk true)) = om χ o s * om χ o t := by
  obtain ⟨c, hc, hom⟩ := om_ori hM hn ho
  rw [hom s hs, hom t ht]
  obtain ⟨C, hC, z, rfl⟩ := top_cfacet hs
  obtain ⟨D, hD, z', rfl⟩ := top_cfacet ht
  have hC' := HXP6S3Aux.mem_clusters_iff.mp hC
  have hD' := HXP6S3Aux.mem_clusters_iff.mp hD
  obtain ⟨r, hr⟩ := ROTCM.u1e B W M cs hM χ ω hω k hk C D hC' hD'
  have h1 : Partner χ C D (z⁻¹ * z') := (LINKFORM.partner_iff_joined z _).1 (by rwa [mul_inv_cancel_left])
  have h2 := part_unique hM hn hC hD h1 (sheet_partner hM hω hk hC hD hr)
  have h3 : z' * χ.prod false = z * χ.prod false * r := by
    rw [inv_mul_eq_iff_eq_mul] at h2
    rw [h2]; group
  let e := Fintype.equivFin B
  have him : ∀ {C : Finset (B →₀ ℝ)} {z : W} (hC : C ∈ clusters χ) (hs : (cfacet χ C z).card = n), Finset.univ.image (fun i : B => lab (cfacet χ C z) hs (e i)) = C := by
    intro C z hC hs
    conv_rhs => rw [← lab_image (cluster_iff.mp hC).2 hs]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨i, h⟩ => ⟨e.symm i, by rw [Equiv.apply_symm_apply]; exact h⟩⟩
  have hl := det_sign hM hω hk (a := fun i => lab (cfacet χ C z) (top_card hs) (e i)) (a' := fun i => lab (cfacet χ D z') (top_card ht) (e i))
    ⟨(lab_inj _).comp e.injective, by rw [him hC]; exact hC'⟩ ⟨(lab_inj _).comp e.injective, by rw [him hD]; exact hD'⟩
    (by rw [him hC, him hD]; exact hr) (z * χ.prod false)
  have hpt : ∀ {C : Finset (B →₀ ℝ)} {z : W} (hs : (cfacet χ C z).card = n) (i : Fin n),
      (⟨lab (cfacet χ C z) hs i, σ (z * χ.prod false) (xv χ (lab (cfacet χ C z) hs i))⟩ : CPFVtx B) = (cfacet χ C z).orderEmbOfFin hs i := by
    intro C z hs i
    rw [(mem_cf (Finset.orderEmbOfFin_mem _ hs i)).2, F16.Glue.geometricRepresentation_mul_apply]
    rfl
  have hv : LINKG.sgJ (std B) (xiRay χ k) ((cfacet χ C z).image (XiVtx.mk false)) ((cfacet χ D z').image (XiVtx.mk true)) =
      ((FANDET.ori (fun i : B => lab (cfacet χ C z) (top_card hs) (e i)) * FANDET.ori (fun i : B => lab (cfacet χ D z') (top_card ht) (e i)) : SignType) : ℤ) := by
    rw [← hl]
    unfold LINKG.sgJ std
    rw [Module.Basis.det_reindex, srt_mk _ (top_card hs), srt_mk _ (top_card ht)]
    congr 3
    funext x
    rcases x with i | j
    · rw [Function.comp_apply, Sum.elim_inl, hpt]
      exact Fin.append_left _ _ (e i)
    · rw [Function.comp_apply, Sum.elim_inr, ← h3, hpt]
      exact Fin.append_right _ _ (e j)
  rw [hv, SignType.coe_mul]
  linear_combination (-((FANDET.ori (fun i : B => lab (cfacet χ C z) (top_card hs) (e i)) : ℤ) * (FANDET.ori (fun i : B => lab (cfacet χ D z') (top_card ht) (e i)) : ℤ))) * hc

end Sign

section Form

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs} {o : Finset (B →₀ ℝ) → ℤ} {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

local notation "n" => Fintype.card B

theorem img_inj (b : Bool) : Function.Injective (fun s : Finset (CPFVtx B) => s.image (XiVtx.mk b)) := Finset.image_injective (mk_inj b)

/-- (Lemma 7 (iii)) `F = Φ`. -/
theorem FX_eq (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (ho : IsOri χ o)
    (φ : Finset (CPFVtx B) → ℤ) {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) : FX cs χ ω k φ s = P6THAW.Phi χ o φ s := by
  unfold FX LINKG.FF
  rw [tp_eq hM hω hk true, Finset.sum_image (img_inj true).injOn, LINKFORM.phi_ker hM o φ hs]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h1 := uu_mem hM hn hω hk hs ht
  unfold uu at h1
  unfold jj
  by_cases h : QGFlats.Joined χ s t
  · rw [if_pos (h1.2 h), if_pos ((LINKFORM.joined_iff χ s t).2 h), sg_eq hM hn hω hk ho hs ht h, lft_mk]; ring
  · rw [if_neg (fun h' => h (h1.1 h')), if_neg (fun h' => h ((LINKFORM.joined_iff χ s t).1 h'))]; ring

theorem sign_mk (b : Bool) (s : Finset (CPFVtx B)) (v : CPFVtx B) : F1.sign (s.image (XiVtx.mk b)) (XiVtx.mk b v) = F1.sign s v := by
  unfold F1.sign
  congr 1
  rw [← Finset.card_image_of_injective _ (mk_inj b)]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h⟩; exact ⟨w, ⟨hw, (mk_mono b).lt_iff_lt.1 h⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, mk_mono b h⟩

theorem pc_image (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (b : Bool) (z : Finset (CPFVtx B) → ℤ)
    (g : Finset (XiVtx B) → ℤ) : ∑ c ∈ LINKG.tp (Xi cs χ ω k) (cls cs χ b) n, lft z c * ∑ v ∈ c, F1.sign c v * g (c.erase v) =
      ∑ s ∈ top cs χ, z s * ∑ v ∈ s, F1.sign s v * g ((s.erase v).image (XiVtx.mk b)) := by
  rw [tp_eq hM hω hk b, Finset.sum_image (img_inj b).injOn]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lft_mk, Finset.sum_image (mk_inj b).injOn]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sign_mk, Finset.image_erase (mk_inj b)]

/-- The top cycles of a copy are the top cycles of `X`. -/
theorem cyc_iff (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (b : Bool) (z : Finset (CPFVtx B) → ℤ) :
    LINKG.IsTop (Xi cs χ ω k) (cls cs χ b) n (lft z) ↔ IsCyc χ z := by
  have hcpf : F1.IsComplex (cpf cs χ) := F16.cpf_isComplex cs χ
  rw [LINKG.isTop_iff (twoClass hM hn hω hk)]
  refine Iff.trans ?_ (LINKG.bd_iff hcpf _ _ (by ring) z).symm
  constructor
  · intro h g
    have h1 := h (lft g)
    rw [pc_image hM hω hk] at h1
    simp only [lft_mk] at h1
    exact h1
  · intro h g
    rw [pc_image hM hω hk]
    exact h fun r => g (r.image (XiVtx.mk b))

theorem lk_congr {m : ℕ} (β : Module.Basis (Fin (m + m)) ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (ρ : XiVtx B → (B →₀ ℝ) × (B →₀ ℝ)) (Φ : Finset (Finset (XiVtx B)))
    (A1 A2 : Finset (XiVtx B)) {x x' z z' : Finset (XiVtx B) → ℤ} (h1 : ∀ s ∈ LINKG.tp Φ A1 m, x s = x' s) (h2 : ∀ t ∈ LINKG.tp Φ A2 m, z t = z' t) :
    LINKG.lk β ρ Φ A1 A2 x z = LINKG.lk β ρ Φ A1 A2 x' z' := by
  unfold LINKG.lk LINKG.lkAt
  split_ifs
  · exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => by rw [h1 s hs, h2 t ht]
  · rfl

theorem V_congr (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {x x' z z' : Finset (CPFVtx B) → ℤ}
    (h1 : ∀ s ∈ top cs χ, x s = x' s) (h2 : ∀ s ∈ top cs χ, z s = z' s) : V cs χ ω k x z = V cs χ ω k x' z' := by
  unfold V
  refine lk_congr _ _ _ _ _ (fun s hs => ?_) fun s hs => ?_
  · rw [tp_eq hM hω hk] at hs
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
    rw [lft_mk, lft_mk, h1 s hs']
  · rw [tp_eq hM hω hk] at hs
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
    rw [lft_mk, lft_mk, h2 s hs']

theorem V_phi (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (ho : IsOri χ o)
    (φ : Finset (CPFVtx B) → ℤ) {z : Finset (CPFVtx B) → ℤ} (hz : IsCyc χ z) :
    V cs χ ω k (P6THAW.Phi χ o φ) z = (-1) ^ n * ∑ s ∈ top cs χ, φ s * z s := by
  have H := twoClass hM hn hω hk
  have h1 := LINKG.lk_F (by omega) (std B) H (lft φ) ((LINKG.isTop_iff H _ _).1 ((cyc_iff hM hn hω hk true z).2 hz))
  rw [tp_eq hM hω hk true, Finset.sum_image (img_inj true).injOn] at h1
  simp only [lft_mk] at h1
  rw [← h1]
  unfold V
  refine lk_congr _ _ _ _ _ (fun s hs => ?_) fun s hs => rfl
  rw [tp_eq hM hω hk] at hs
  obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
  rw [lft_mk]
  exact (FX_eq hM hn hω hk ho φ hs').symm

theorem thmA (hM : IsIrreducible M) (hn : 2 ≤ n) (ho : IsOri χ o) : P6LKGEN.TheoremA χ o :=
  ((P6LKGEN.unitProof_P6LKGEN B W M cs hM hn χ).2.2.2 o ho.1 ho.2).2.2

theorem V_form (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (ho : IsOri χ o)
    (φ ψ : Finset (CPFVtx B) → ℤ) : V cs χ ω k (P6THAW.Phi χ o φ) (P6THAW.Phi χ o ψ) = (-1) ^ n * form χ o φ ψ :=
  V_phi hM hn hω hk ho φ ((thmA hM hn ho).1 ψ)

theorem neg_sq (m : ℕ) : ((-1 : ℤ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num

theorem V_rot (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (ho : IsOri χ o)
    {x z : Finset (CPFVtx B) → ℤ} (hx : IsCyc χ x) (hz : IsCyc χ z) :
    V cs χ ω k x z = (-1) ^ n * V cs χ ω k (push χ (Rx χ) z) x ∧ V cs χ ω k (push χ (Rx χ) x) (push χ (Rx χ) z) = V cs χ ω k x z := by
  have hA := LINKFORM.formRotation hM hn ho
  have hR := LINKFORM.iso_rx (χ := χ) hM hn ho.1
  obtain ⟨φ, hφ⟩ := (thmA hM hn ho).2.2.1 x hx
  obtain ⟨ψ, hψ⟩ := (thmA hM hn ho).2.2.1 z hz
  have hp : ∀ {y : Finset (CPFVtx B) → ℤ} {η : Finset (CPFVtx B) → ℤ}, (∀ s ∈ top cs χ, y s = P6THAW.Phi χ o η s) →
      ∀ s ∈ top cs χ, push χ (Rx χ) y s = P6THAW.Phi χ o (push χ (Rx χ) η) s := by
    intro y η h s hs
    rw [hA.2.2.1 η s hs]
    obtain ⟨t, ht, rfl⟩ := hR.sur s hs
    rw [hR.push_at _ ht, hR.push_at _ ht, h t ht]
  rw [V_congr hM hω hk hφ hψ, V_congr hM hω hk (hp hψ) hφ, V_congr hM hω hk (hp hφ) (hp hψ), V_form hM hn hω hk ho, V_form hM hn hω hk ho, V_form hM hn hω hk ho,
    hA.2.1, hA.1 φ ψ]
  refine ⟨by ring, rfl⟩

end Form

section Two

open P6DIHLINK QGFan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs} {o : Finset (B →₀ ℝ) → ℤ} {ω : B → B →₀ ℝ} {k k' : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

local notation "n" => Fintype.card B

/-- (Corollary 11) The rays for the other colouring: `ρ'₁(ι v) = conj ρ₂(v)`, `ρ'₂(ι v) = conj ρ₁(v)`. -/
theorem ray_op (hM : IsIrreducible M) (hk : IsDecoration cs χ k) {k1 : (B →₀ ℝ) → ZMod (2 * ((op χ).order + 2))} (hk1 : IsDecoration cs (op χ) k1)
    (b : Bool) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    xiRay (op χ) k1 ⟨b, iota v⟩ = FANZETA.conj (xiRay χ k ⟨!b, v⟩) := by
  have ha : v.root ∈ aPos cs := ((F44.Vert.mem_verts_cpf cs χ v).mp hv).1
  have hcol := (LINKFORM.otherColouring hM χ).2.1 v.root ha
  obtain ⟨hp, hap⟩ := HXT41.levIdx_spec cs hM χ ha
  obtain ⟨hq, hbq⟩ := HXT41.levIdx_spec cs hM (op χ) ha
  have e1 := HXP6S3Aux.col_eq_at_level hM hp hap
  have e2 := HXP6S3Aux.col_eq_at_level hM hq hbq
  have e3 : HXT41.levIdx (op χ) v.root + HXT41.levIdx χ v.root = χ.order + 1 := by
    rw [← e1, ← e2]; have := hcol.1; have := hcol.2.1; omega
  have e4 : ((HXT41.levIdx (op χ) v.root : ℝ)) + HXT41.levIdx χ v.root = χ.order + 1 := by exact_mod_cast e3
  have hne : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
  have hang : xiAngle (op χ) k1 ⟨b, iota v⟩ = Real.pi - xiAngle χ k ⟨!b, v⟩ := by
    rw [F79.Rays.xiAngle_of_isDecoration cs hM (op χ) k1 hk1 b (iota v) ha, F79.Rays.xiAngle_of_isDecoration cs hM χ k hk (!b) v ha, op_order]
    change Real.pi * ((HXT41.levIdx (op χ) v.root : ℝ) + _) / _ = _
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hne, ← mul_add]
    congr 1
    cases b
    · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]; linarith
    · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]; linarith
  unfold xiRay FANZETA.conj
  rw [hang, Real.cos_pi_sub, Real.sin_pi_sub]
  change (_ • -v.pt, _ • -v.pt) = _
  rw [neg_smul_neg, smul_neg]

/-- The exchange of the two copies, with `ι` on `X`. -/
noncomputable def jx {B : Type} (w : XiVtx B) : XiVtx B := ⟨!w.half, iota w.vtx⟩

theorem jx_jx (w : XiVtx B) : jx (jx w) = w := by
  obtain ⟨b, v⟩ := w
  unfold jx
  rw [Bool.not_not, LINKFORM.iota_iota]

theorem jx_inj : Function.Injective (jx : XiVtx B → XiVtx B) := fun a b h => by rw [← jx_jx a, ← jx_jx b, h]

theorem jx_uu (s t : Finset (CPFVtx B)) : (uu s t).image jx = uu (t.image iota) (s.image iota) := by
  unfold uu
  rw [Finset.image_union, Finset.union_comm, Finset.image_image, Finset.image_image, Finset.image_image, Finset.image_image]
  rfl

theorem image_cone' {U : Type} [AddCommGroup U] [Module ℝ U] {α : Type} [LinearOrder α] {ρ ρ' : α → U} (L : U →ₗ[ℝ] U) {Z : α → α}
    (hZi : Function.Injective Z) {c : Finset α} (hZ : ∀ a ∈ c, ρ' (Z a) = L (ρ a)) : L '' coneOf ρ c = coneOf ρ' (c.image Z) := by
  ext x
  constructor
  · rintro ⟨y, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨fun b => ∑ a ∈ c, if Z a = b then l a else 0, fun b _ => Finset.sum_nonneg fun a ha => by split_ifs; exacts [hl a ha, le_rfl], ?_⟩
    rw [Finset.sum_image hZi.injOn, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, hZ a ha]
    congr 1
    change l a = ∑ x ∈ c, if Z x = Z a then l x else 0
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro b hb hne; rw [if_neg fun h => hne (hZi h)]
    · intro h; exact absurd ha h
  · rintro ⟨l, hl, rfl⟩
    refine ⟨∑ a ∈ c, l (Z a) • ρ a, ⟨fun a => l (Z a), fun a ha => hl _ (Finset.mem_image_of_mem _ ha), rfl⟩, ?_⟩
    rw [Finset.sum_image hZi.injOn, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hZ a ha]

theorem down {c d : Finset (XiVtx B)} (hd : d ∈ Xi cs χ ω k) (h : c ⊆ d) : c ∈ Xi cs χ ω k := by
  simp only [Xi, Finset.mem_biUnion, Finset.mem_powerset] at hd ⊢
  obtain ⟨f, hf, hdf⟩ := hd
  exact ⟨f, hf, h.trans hdf⟩

theorem top_op (hM : IsIrreducible M) (s : Finset (CPFVtx B)) : s.image iota ∈ top cs (op χ) ↔ s ∈ top cs χ := by
  unfold top F1.faces
  rw [Finset.mem_filter, Finset.mem_filter, ← LINKFORM.face_iota, Finset.card_image_of_injective _ LINKFORM.iota_inj]

/-- (Corollary 11) The cones of the fan for the other colouring are the conjugates of the cones, with the copies exchanged. -/
theorem xi_op (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)
    {k1 : (B →₀ ℝ) → ZMod (2 * ((op χ).order + 2))} (hk1 : IsDecoration cs (op χ) k1) (c : Finset (XiVtx B)) :
    c.image jx ∈ Xi cs (op χ) ω k1 ↔ c ∈ Xi cs χ ω k := by
  constructor
  · intro hc
    obtain ⟨d, hd, hcd⟩ := facet_above _ hc
    obtain ⟨s, hs, t, ht, hj, rfl⟩ := (facet_xi hM hn hω hk1 d).1 hd
    have ei : ∀ r : Finset (CPFVtx B), (r.image iota).image iota = r := fun r => by
      rw [Finset.image_image]
      exact (Finset.image_congr fun v _ => LINKFORM.iota_iota v).trans Finset.image_id
    have hs' : s.image iota ∈ top cs χ := (top_op hM _).1 (by rw [ei]; exact hs)
    have ht' : t.image iota ∈ top cs χ := (top_op hM _).1 (by rw [ei]; exact ht)
    have hj' : QGFlats.Joined χ (t.image iota) (s.image iota) :=
      ((LINKFORM.otherColouring hM χ).2.2.2.2.2.2.2.2.2.1 _ ht' _ hs').2 (by rw [ei, ei]; exact hj)
    refine down ((uu_mem hM hn hω hk ht' hs').2 hj') ?_
    rw [← jx_uu]
    intro w hw
    have := hcd (Finset.mem_image_of_mem jx hw)
    exact Finset.mem_image.2 ⟨jx w, this, jx_jx w⟩
  · intro hc
    obtain ⟨d, hd, hcd⟩ := facet_above _ hc
    obtain ⟨s, hs, t, ht, hj, rfl⟩ := (facet_xi hM hn hω hk d).1 hd
    refine down ((uu_mem hM hn hω hk1 ((top_op hM _).2 ht) ((top_op hM _).2 hs)).2
      (((LINKFORM.otherColouring hM χ).2.2.2.2.2.2.2.2.2.1 _ hs _ ht).1 hj)) ?_
    rw [← jx_uu]
    exact Finset.image_subset_image hcd

theorem xi_verts (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {c : Finset (XiVtx B)}
    (hc : c ∈ Xi cs χ ω k) {w : XiVtx B} (hw : w ∈ c) : w.vtx ∈ verts (cpf cs χ) := by
  rcases Finset.mem_union.1 ((twoClass hM hn hω hk).cov c hc hw) with h | h <;>
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
    exact hv

/-- complex conjugation as a linear map -/
noncomputable def conjL (B : Type) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

theorem conjL_eq (z : (B →₀ ℝ) × (B →₀ ℝ)) : conjL B z = FANZETA.conj z := rfl

/-- (Corollary 11) The two colourings give the same fan: the set of the cones is the same. -/
theorem fan_op (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)
    {k1 : (B →₀ ℝ) → ZMod (2 * ((op χ).order + 2))} (hk1 : IsDecoration cs (op χ) k1) :
    FANZETA.cones cs (op χ) ω k1 = FANZETA.cones cs χ ω k := by
  have hconj := (FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).1.2.2
  rw [← hconj]
  have hcone : ∀ c ∈ Xi cs χ ω k, FANZETA.conj '' coneOf (xiRay χ k) c = coneOf (xiRay (op χ) k1) (c.image jx) := by
    intro c hc
    refine image_cone' (conjL B) jx_inj fun w hw => ?_
    obtain ⟨b, v⟩ := w
    have := ray_op hM hk hk1 (!b) (xi_verts hM hn hω hk hc hw)
    rw [Bool.not_not] at this
    exact this
  ext K
  constructor
  · rintro ⟨c, hc, rfl⟩
    have e : (c.image jx).image jx = c := by
      rw [Finset.image_image]
      exact (Finset.image_congr fun v _ => jx_jx v).trans Finset.image_id
    have h1 : c.image jx ∈ Xi cs χ ω k := (xi_op hM hn hω hk hk1 _).1 (by rw [e]; exact hc)
    refine ⟨_, ⟨_, h1, rfl⟩, ?_⟩
    change FANZETA.conj '' coneOf (xiRay χ k) (c.image jx) = _
    rw [hcone _ h1, e]
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, (xi_op hM hn hω hk hk1 c).2 hc, hcone c hc⟩

theorem phi_smul (hM : IsIrreducible M) (e : ℤ) (φ : Finset (CPFVtx B) → ℤ) {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) :
    P6THAW.Phi χ o (fun t => e * φ t) s = e * P6THAW.Phi χ o φ s := by
  rw [LINKFORM.phi_ker hM o _ hs, LINKFORM.phi_ker hM o _ hs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem form_congr (hM : IsIrreducible M) {φ φ' ψ ψ' : Finset (CPFVtx B) → ℤ} (h1 : ∀ s ∈ top cs χ, φ s = φ' s) (h2 : ∀ s ∈ top cs χ, ψ s = ψ' s) :
    form χ o φ ψ = form χ o φ' ψ' := by
  rw [LINKFORM.form_ker hM, LINKFORM.form_ker hM]
  exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => by rw [h1 s hs, h2 t ht]

/-- (Corollary 11) The linking form of the other colouring is the transposed form. -/
theorem V_op (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)
    {k1 : (B →₀ ℝ) → ZMod (2 * ((op χ).order + 2))} (hk1 : IsDecoration cs (op χ) k1) (ho : IsOri χ o)
    {x z : Finset (CPFVtx B) → ℤ} (hx : IsCyc χ x) (hz : IsCyc χ z) :
    V cs (op χ) ω k1 (push χ iota x) (push χ iota z) = V cs χ ω k z x := by
  have ho' : IsOri (op χ) o := (LINKFORM.ori_op hM).2 ho
  have hA := LINKFORM.formRotation hM hn ho
  have hL := LINKFORM.linkMaps hM hn ho ho'
  have hR := LINKFORM.iso_rx (χ := χ) hM hn ho.1
  obtain ⟨e, hi⟩ := LINKFORM.iso_iota hM hn ho ho'
  obtain ⟨a, ha⟩ := hA.2.2.2.2.2.2.2.2.2 x hx
  obtain ⟨b, hb⟩ := hA.2.2.2.2.2.2.2.2.2 z hz
  have key : ∀ {y c : Finset (CPFVtx B) → ℤ}, (∀ s ∈ top cs χ, y s = PhiT χ o c s) →
      (∀ s ∈ top cs (op χ), push χ iota y s = P6THAW.Phi (op χ) o (push χ iota c) s) ∧
      ∀ s ∈ top cs χ, push χ (Rx χ) y s = P6THAW.Phi χ o (fun t => (-1) ^ n * c t) s := by
    intro y c h
    constructor
    · intro s hs
      rw [hL.2.1 _ s hs]
      obtain ⟨t, ht, rfl⟩ := hi.sur s hs
      rw [hi.push_at _ ht, hi.push_at _ ht, h t ht]
      congr 1
      exact form_congr hM (fun r hr => (hi.pull_push c hr).symm) fun _ _ => rfl
    · intro s hs
      rw [phi_smul hM _ _ hs, ← hA.2.2.2.2.2.2.1 c s hs]
      obtain ⟨t, ht, rfl⟩ := hR.sur s hs
      rw [hR.push_at _ ht, hR.push_at _ ht, h t ht]
  rw [V_congr hM hω hk1 (key ha).1 (key hb).1, V_form hM hn hω hk1 ho', hL.1,
    form_congr hM (fun r hr => hi.pull_push b hr) (fun r hr => hi.pull_push a hr),
    ← (V_rot hM hn hω hk ho hz hx).2, V_congr hM hω hk (key hb).2 (key ha).2, V_form hM hn hω hk ho]
  congr 1
  rw [LINKFORM.form_ker hM, LINKFORM.form_ker hM]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by linear_combination (-(b s * om χ o s * (om χ o t * a t) * jj χ s t)) * neg_sq n

end Two

end Parts

section Final

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs} {o : Finset (B →₀ ℝ) → ℤ} {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

local notation "n" => Fintype.card B

theorem V_perfect (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (ho : IsOri χ o)
    (l : LinearMap.ker (F1.bd (cpf cs χ) ((n : ℤ) - 1) ((n : ℤ) - 2)) →ₗ[ℤ] ℤ) :
    ∃ x, IsCyc χ x ∧ (∀ (z : Finset (CPFVtx B) → ℤ) (hz : IsCyc χ z), V cs χ ω k x z = l ⟨fun s => z s.1, hz⟩) ∧
      ∀ y, IsCyc χ y → (∀ (z : Finset (CPFVtx B) → ℤ) (hz : IsCyc χ z), V cs χ ω k y z = l ⟨fun s => z s.1, hz⟩) → ∀ s ∈ top cs χ, y s = x s := by
  obtain ⟨L, hL⟩ := LINKG.extend_fun _ l
  let φ : Finset (CPFVtx B) → ℤ := fun s => if h : s ∈ top cs χ then
    (-1) ^ n * L (fun j => if (⟨s, h⟩ : F1.faces (cpf cs χ) ((n : ℤ) - 1)) = j then 1 else 0) else 0
  have h1 : ∀ z : Finset (CPFVtx B) → ℤ, L (fun s => z s.1) = (-1) ^ n * ∑ t ∈ top cs χ, φ t * z t := by
    intro z
    rw [LinearMap.pi_apply_eq_sum_univ L, Finset.mul_sum]
    refine Eq.trans ?_ (Finset.sum_coe_sort (top cs χ) (fun t => (-1) ^ n * (φ t * z t)))
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : φ s.1 = (-1) ^ n * L (fun j => if s = j then 1 else 0) := dif_pos s.2
    rw [h2, smul_eq_mul]
    linear_combination (-(z s.1 * L (fun j => if s = j then 1 else 0))) * neg_sq n
  have h4 : ∀ (z : Finset (CPFVtx B) → ℤ) (hz : IsCyc χ z), V cs χ ω k (P6THAW.Phi χ o φ) z = l ⟨fun s => z s.1, hz⟩ := fun z hz => by
    rw [V_phi hM hn hω hk ho φ hz, ← hL, ← h1]
  refine ⟨P6THAW.Phi χ o φ, (thmA hM hn ho).1 φ, h4, fun y hy hyl s hs => ?_⟩
  have H := twoClass hM hn hω hk
  have ht : s.image (XiVtx.mk false) ∈ LINKG.tp (Xi cs χ ω k) (cls cs χ false) n := by
    rw [tp_eq hM hω hk]; exact Finset.mem_image_of_mem _ hs
  have hpc := fun (b : Bool) (z : Finset (CPFVtx B) → ℤ) (hz : IsCyc χ z) => (LINKG.isTop_iff H _ _).1 ((cyc_iff hM hn hω hk b z).2 hz)
  have h5 := LINKG.lk_ext (by omega) (std B) H (hpc false y hy) (hpc false _ ((thmA hM hn ho).1 φ)) 1 (fun z hz => by
    have h6 : ∀ x : Finset (CPFVtx B) → ℤ, LINKG.lk (std B) (xiRay χ k) (Xi cs χ ω k) (cls cs χ false) (cls cs χ true) (lft x) z =
        V cs χ ω k x (fun t => z (t.image (XiVtx.mk true))) := fun x => by
      unfold V
      refine lk_congr _ _ _ _ _ (fun _ _ => rfl) fun t ht => ?_
      rw [tp_eq hM hω hk] at ht
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 ht
      rw [lft_mk]
    have h7 : IsCyc χ (fun t => z (t.image (XiVtx.mk true))) := by
      rw [← cyc_iff hM hn hω hk true, LINKG.isTop_iff H]
      intro g
      rw [← hz g]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [tp_eq hM hω hk] at ht
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 ht
      rw [lft_mk]
    rw [h6, h6, hyl _ h7, h4 _ h7, one_mul]) _ ht
  rw [lft_mk, lft_mk, one_mul] at h5
  exact h5

/-- (Corollary 9) The isomorphism part of Theorem A of the earlier paper on twisted integral duality, from Theorem G (Alexander duality in the sphere of the fan). -/
theorem iso_dual (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (ho : IsOri χ o) :
    (∀ φ, IsCyc χ (P6THAW.Phi χ o φ)) ∧ (∀ c, IsCyc χ c → ∃ φ, ∀ s ∈ top cs χ, c s = P6THAW.Phi χ o φ s) ∧
      ∀ φ, (∀ s ∈ top cs χ, P6THAW.Phi χ o φ s = 0) ↔ IsCob χ φ := by
  have H := twoClass hM hn hω hk
  have h1n : 1 ≤ n := by omega
  have hmem : ∀ (b : Bool) {s : Finset (CPFVtx B)}, s ∈ top cs χ → s.image (XiVtx.mk b) ∈ LINKG.tp (Xi cs χ ω k) (cls cs χ b) n := fun b s hs => by
    rw [tp_eq hM hω hk]; exact Finset.mem_image_of_mem _ hs
  have hFF : ∀ (φ : Finset (XiVtx B) → ℤ), ∀ s ∈ top cs χ, LINKG.FF (std B) (xiRay χ k) (Xi cs χ ω k) (cls cs χ true) φ (s.image (XiVtx.mk false)) =
      P6THAW.Phi χ o (fun t => φ (t.image (XiVtx.mk true))) s := fun φ s hs => by
    rw [← FX_eq hM hn hω hk ho _ hs]
    unfold FX LINKG.FF
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [tp_eq hM hω hk] at ht
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 ht
    rw [lft_mk]
  refine ⟨fun φ => ?_, fun c hc => ?_, fun φ => ?_⟩
  · rw [← cyc_iff hM hn hω hk false, LINKG.isTop_iff H]
    intro g
    rw [← LINKG.FF_cycle h1n (std B) H (lft φ) g]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [tp_eq hM hω hk] at ht
    obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 ht
    rw [lft_mk, hFF _ t ht']
    simp only [lft_mk]
  · obtain ⟨φ, hφ⟩ := LINKG.FF_onto h1n (std B) H ((LINKG.isTop_iff H _ _).1 ((cyc_iff hM hn hω hk false c).2 hc))
    refine ⟨fun t => φ (t.image (XiVtx.mk true)), fun s hs => ?_⟩
    rw [← hFF φ s hs, ← hφ _ (hmem false hs), lft_mk]
  · have h1 := LINKG.FF_cob' h1n (std B) H (lft φ)
    have h2 : (∀ s ∈ LINKG.tp (Xi cs χ ω k) (cls cs χ false) n, LINKG.FF (std B) (xiRay χ k) (Xi cs χ ω k) (cls cs χ true) (lft φ) s = 0) ↔
        ∀ s ∈ top cs χ, P6THAW.Phi χ o φ s = 0 := by
      rw [tp_eq hM hω hk, Finset.forall_mem_image]
      refine forall₂_congr fun s hs => ?_
      rw [hFF _ s hs]
      simp only [lft_mk]
    rw [← h2, h1, tp_eq hM hω hk]
    constructor
    · rintro ⟨η, hη⟩
      refine ⟨fun r => η (r.image (XiVtx.mk true)), fun s hs => ?_⟩
      have h3 := hη _ (Finset.mem_image_of_mem _ hs)
      rw [lft_mk, Finset.sum_image (mk_inj true).injOn] at h3
      rw [h3]
      exact Finset.sum_congr rfl fun v _ => by beta_reduce; rw [sign_mk, Finset.image_erase (mk_inj true)]
    · rintro ⟨η, hη⟩
      refine ⟨lft η, Finset.forall_mem_image.2 fun s hs => ?_⟩
      rw [lft_mk, Finset.sum_image (mk_inj true).injOn, hη s hs]
      exact Finset.sum_congr rfl fun v _ => by rw [sign_mk, ← Finset.image_erase (mk_inj true), lft_mk]

/-! ### Theorem A of the earlier paper on twisted integral duality from Theorem G (4) and the conjugation -/

theorem vs_copy (γ : XiVtx B → XiVtx B) (b : Bool) (T : CPFVtx B → CPFVtx B) (h : ∀ v, γ (XiVtx.mk b v) = XiVtx.mk b (T v)) (s : Finset (CPFVtx B)) :
    LINKG.vs γ (s.image (XiVtx.mk b)) = P6THAW.vsign T s := by
  unfold LINKG.vs P6THAW.vsign
  congr 1
  have h1 : ((s.image (XiVtx.mk b)) ×ˢ (s.image (XiVtx.mk b))).filter (fun p => p.1 < p.2 ∧ γ p.2 < γ p.1) =
      ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ T p.2 < T p.1)).image (fun p => (XiVtx.mk b p.1, XiVtx.mk b p.2)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨⟨v, hv, rfl⟩, w, hw, rfl⟩, h2, h3⟩
      rw [h v, h w] at h3
      exact ⟨v, w, ⟨⟨hv, hw⟩, (mk_mono b).lt_iff_lt.1 h2, (mk_mono b).lt_iff_lt.1 h3⟩, rfl, rfl⟩
    · rintro ⟨v, w, ⟨⟨hv, hw⟩, h2, h3⟩, rfl, rfl⟩
      exact ⟨⟨⟨v, hv, rfl⟩, w, hw, rfl⟩, mk_mono b h2, by rw [h v, h w]; exact mk_mono b h3⟩
  rw [h1, Finset.card_image_of_injective]
  rintro ⟨a, b1⟩ ⟨c, d⟩ h2
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  exact Prod.ext (mk_inj b h3) (mk_inj b h4)

/-- `u ∘ conj` on `V ⊕ iV` -/
noncomputable def ucj (cs : CoxeterSystem M W) (u : W) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs u) (CoxeterSystem.geometricRepresentation cs u) ∘ₗ conjL B

theorem det_ucj (u : W) : LinearMap.det (ucj cs u) = LinearMap.det (CoxeterSystem.geometricRepresentation cs u) * LinearMap.det (CoxeterSystem.geometricRepresentation cs u) * (-1) ^ n := by
  unfold ucj conjL
  rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← neg_one_smul ℝ (LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)), LinearMap.det_smul,
    LinearMap.det_id, mul_one, Module.finrank_finsupp_self]

theorem sgn_ucj (u : W) : LinearMap.det (ucj cs u) ≠ 0 ∧ (SignType.sign (LinearMap.det (ucj cs u)) : ℤ) = (-1) ^ n := by
  have h2 : CoxeterSystem.geometricRepresentation cs u * CoxeterSystem.geometricRepresentation cs u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h3 : LinearMap.det (CoxeterSystem.geometricRepresentation cs u) ≠ 0 := fun h => by
    have h4 := congrArg LinearMap.det h2
    rw [map_mul, h, zero_mul, map_one] at h4
    exact zero_ne_one h4
  have h5 := mul_self_pos.2 h3
  rw [det_ucj]
  refine ⟨mul_ne_zero h5.ne' (pow_ne_zero _ (by norm_num)), ?_⟩
  rw [sign_mul, sign_pos h5, one_mul]
  rcases Nat.even_or_odd n with h' | h'
  · rw [h'.neg_one_pow, h'.neg_one_pow, sign_one]; rfl
  · rw [h'.neg_one_pow, h'.neg_one_pow]; simp [Left.sign_neg]

/-- the vertex map of `u ∘ conj`: `u S` on the first copy, `u SR` on the second copy -/
noncomputable def gaS (χ : Bicolouring cs) (u : W) (v : XiVtx B) : XiVtx B := ⟨v.half, act cs u (Fx χ (if v.half then Refl.SR else Refl.S) v.vtx)⟩

theorem law_dual (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (ho : IsOri χ o) (u : W) (φ φ' : Finset (CPFVtx B) → ℤ)
    (hφ : ∀ s ∈ top cs χ, φ' (s.image (act cs u ∘ Fx χ Refl.SR)) = P6THAW.vsign (act cs u ∘ Fx χ Refl.SR) s * φ s) :
    ∀ s ∈ top cs χ, P6THAW.Phi χ o φ' (s.image (act cs u ∘ Fx χ Refl.S)) = (-1) ^ n * (P6THAW.vsign (act cs u ∘ Fx χ Refl.S) s * P6THAW.Phi χ o φ s) := by
  intro s hs
  have H := twoClass hM hn hω hk
  have Z := FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk
  have hmem : ∀ a ∈ cls cs χ false ∪ cls cs χ true, ∃ b, ∃ v ∈ verts (cpf cs χ), a = XiVtx.mk b v := fun a ha => by
    rcases Finset.mem_union.1 ha with h | h <;> (obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h; exact ⟨_, v, hv, rfl⟩)
  have hray : ∀ a ∈ cls cs χ false ∪ cls cs χ true, xiRay χ k (gaS χ u a) = ucj cs u (xiRay χ k a) := fun a ha => by
    obtain ⟨b, v, hv, rfl⟩ := hmem a ha
    obtain ⟨-, -, h1, h2, h3, h4⟩ := Z.2 v hv
    cases b
    · exact ((((Z.2 _ h1).1 u).2 false).symm).trans (by rw [← h3]; rfl)
    · exact ((((Z.2 _ h2).1 u).2 true).symm).trans (by rw [← h4]; rfl)
  have hvert : ∀ b, ∀ v ∈ verts (cpf cs χ), (gaS χ u (XiVtx.mk b v)).vtx ∈ verts (cpf cs χ) := fun b v hv => by
    obtain ⟨-, -, h1, h2, -, -⟩ := Z.2 v hv
    cases b
    · exact ((Z.2 _ h1).1 u).1
    · exact ((Z.2 _ h2).1 u).1
  have hmap : ∀ b, (cls cs χ b).image (gaS χ u) ⊆ cls cs χ b := fun b => Finset.image_subset_iff.2 fun a ha => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    exact Finset.mem_image.2 ⟨_, hvert b v hv, rfl⟩
  have hsing : ∀ a ∈ cls cs χ false ∪ cls cs χ true, ({a} : Finset (XiVtx B)) ∈ Xi cs χ ω k := fun a ha => by
    obtain ⟨b, v, hv, rfl⟩ := hmem a ha
    have h1 := (F74.xi_half_faces cs χ ω k (ROTCM.u1e B W M cs hM χ ω hω k hk) b {v}).2 (Finset.mem_filter.1 hv).2
    convert h1 using 1
    ext x
    simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left]
    exact eq_comm
  have hrinj : Set.InjOn (xiRay χ k) (cls cs χ false ∪ cls cs χ true : Finset (XiVtx B)) := by
    intro a ha b hb h
    by_contra hne
    have h2 : ∀ a, xiRay χ k a ∈ F75.coneOf (xiRay χ k) {a} := fun a => ⟨fun _ => 1, fun _ _ => zero_le_one, by rw [Finset.sum_singleton, one_smul]⟩
    have h3 : xiRay χ k a ∈ F75.coneOf (xiRay χ k) ({a} ∩ {b}) := by
      rw [← H.fan.2.2.2.1 _ (hsing a ha) _ (hsing b hb)]
      exact ⟨h2 a, h ▸ h2 b⟩
    rw [Finset.singleton_inter_of_notMem (by simpa using hne)] at h3
    obtain ⟨l, -, h4⟩ := h3
    rw [Finset.sum_empty] at h4
    exact (H.fan.2.2.1 _ (hsing a ha)).ne_zero (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset (XiVtx B))) h4
  have hginj : Function.Injective (ucj cs u) := (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (sgn_ucj u).1)) |>.1
  have hfan : ∀ c ∈ Xi cs χ ω k, c.image (gaS χ u) ∈ Xi cs χ ω k := fun c hc => by
    have h1 := F78.xiSym_glue B W M cs hM χ ω hω k hk 1
    unfold XiSymAt at h1
    obtain ⟨d, hd, hdm⟩ : ∃ d ∈ Xi cs χ ω k, ∀ x, x ∈ d ↔ ∃ y ∈ c, xiT χ (1 : W) y = x := by
      rw [← h1]
      refine ⟨_, by simp only [Finset.mem_image]; exact ⟨c, hc, rfl⟩, fun x => by simp only [Finset.mem_image]⟩
    have h2 := ROTCM.Xi_act cs χ ω k u hd
    convert h2 using 1
    have h3 : ∀ x : XiVtx B, gaS χ u x = ROTCM.liftXi (act cs u) (xiT χ (1 : W) x) := fun x => by
      have h4 := F74.Def.act_one cs x.vtx
      simp only [xiT, Tmap, h4]; rfl
    ext a
    simp only [Finset.mem_image, hdm]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, (h3 x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, h3 x⟩
  have himg : ∀ (b : Bool) (s : Finset (CPFVtx B)), (s.image (XiVtx.mk b)).image (gaS χ u) = (s.image (act cs u ∘ Fx χ (if b then Refl.SR else Refl.S))).image (XiVtx.mk b) := fun b s => by
    rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun v _ => rfl
  have hFF : ∀ (φ : Finset (CPFVtx B) → ℤ), ∀ s ∈ top cs χ, LINKG.FF (std B) (xiRay χ k) (Xi cs χ ω k) (cls cs χ true) (lft φ) (s.image (XiVtx.mk false)) = P6THAW.Phi χ o φ s :=
    fun φ s hs => FX_eq hM hn hω hk ho φ hs
  have h1 := LINKG.FF_aut (std B) H (ucj cs u) (gaS χ u) (fun a ha b hb h => hrinj ha hb (hginj (by rw [← hray a ha, ← hray b hb, h]))) hray (hmap false) (hmap true) hfan (lft φ) (lft φ')
    (by
      rw [tp_eq hM hω hk, Finset.forall_mem_image]
      intro t ht
      rw [himg, lft_mk, lft_mk, vs_copy (gaS χ u) true (act cs u ∘ Fx χ Refl.SR) (fun _ => rfl)]
      exact hφ t ht)
    (s.image (XiVtx.mk false)) (by rw [tp_eq hM hω hk]; exact Finset.mem_image_of_mem _ hs)
  have hs' : s.image (act cs u ∘ Fx χ Refl.S) ∈ top cs χ := by
    have h0 : s.image (XiVtx.mk false) ∈ Xi cs χ ω k := by
      have h5 := (F74.xi_half_faces cs χ ω k (ROTCM.u1e B W M cs hM χ ω hω k hk) false s).2 (Finset.mem_filter.1 hs).1
      convert h5
    have h2 := hfan _ h0
    rw [himg] at h2
    simp only [Bool.false_eq_true, if_false] at h2
    have h3 := (F74.xi_half_faces cs χ ω k (ROTCM.u1e B W M cs hM χ ω hω k hk) false (s.image (act cs u ∘ Fx χ Refl.S))).1 (by convert h2)
    refine Finset.mem_filter.2 ⟨h3, ?_⟩
    rw [Finset.card_image_of_injOn]
    · exact (Finset.mem_filter.1 hs).2
    · intro v hv w hw h
      have hv' : XiVtx.mk false v ∈ cls cs χ false ∪ cls cs χ true := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (LINKFORM.face_verts hs hv))
      have hw' : XiVtx.mk false w ∈ cls cs χ false ∪ cls cs χ true := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (LINKFORM.face_verts hs hw))
      refine mk_inj false (hrinj hv' hw' (hginj ?_))
      rw [← hray _ hv', ← hray _ hw']
      exact congrArg (fun x => xiRay χ k (XiVtx.mk false x)) h
  rw [himg, vs_copy (gaS χ u) false (act cs u ∘ Fx χ Refl.S) (fun _ => rfl), (sgn_ucj u).2, hFF φ s hs] at h1
  rw [← hFF φ' _ hs']
  exact h1.trans (mul_assoc _ _ _)

/-- (Corollary 9) Theorem A of the earlier paper on twisted integral duality, from Theorem G. -/
theorem thmA_dual (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (ho : IsOri χ o) : P6LKGEN.TheoremA χ o :=
  ⟨(iso_dual hM hn hω hk ho).1, (iso_dual hM hn hω hk ho).2.2, (iso_dual hM hn hω hk ho).2.1, fun u φ φ' h => law_dual hM hn hω hk ho u φ φ' h⟩

theorem V_sum {r : ℕ} (a : Fin r → ℤ) (x : Fin r → Finset (CPFVtx B) → ℤ) (z : Finset (CPFVtx B) → ℤ) :
    V cs χ ω k (fun s => ∑ i, a i * x i s) z = ∑ i, a i * V cs χ ω k (x i) z := by
  unfold V LINKG.lk
  split_ifs with h
  · unfold LINKG.lkAt
    simp only [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) Finset.sum_comm
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) Finset.sum_comm
    split_ifs
    · unfold lft
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp
  · simp

theorem V_matrix (hM : IsIrreducible M) (hn : 2 ≤ n) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (ho : IsOri χ o) (r : ℕ)
    (x φ : Fin r → Finset (CPFVtx B) → ℤ) (hx : ∀ i, IsCyc χ (x i)) (hs : ∀ c, IsCyc χ c → ∃ a : Fin r → ℤ, ∀ s ∈ top cs χ, c s = ∑ i, a i * x i s)
    (hd : ∀ i j, ∑ s ∈ top cs χ, φ i s * x j s = if i = j then 1 else 0) :
    (Matrix.of fun i j => form χ o (φ i) (φ j)).transpose * (Matrix.of fun i j => V cs χ ω k (x i) (x j)) = ((-1 : ℤ) ^ n) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
  ext j l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  obtain ⟨a, ha⟩ := hs _ ((iso_dual hM hn hω hk ho).1 (φ j))
  have h1 : ∀ i, form χ o (φ i) (φ j) = a i := fun i => by
    unfold form
    have h0 : ∑ s ∈ top cs χ, φ i s * P6THAW.Phi χ o (φ j) s = ∑ s ∈ top cs χ, ∑ i', φ i s * (a i' * x i' s) := Finset.sum_congr rfl fun s hs' => by rw [ha s hs', Finset.mul_sum]
    rw [h0, Finset.sum_comm]
    have h2 : ∀ i', ∑ s ∈ top cs χ, φ i s * (a i' * x i' s) = a i' * (if i = i' then 1 else 0) := fun i' => by
      rw [← hd i i', Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [h1]
  rw [← V_sum, ← V_congr hM hω hk ha (fun _ _ => rfl), V_phi hM hn hω hk ho (φ j) (hx l), hd]

end Final

theorem unitProof_LINKB : UNIT_LINKB := by
  intro B W _ _ M _ _ cs hM hn χ
  refine ⟨⟨(FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).1, (LINKFORM.unitProof_LINKFORM B W M cs hM hn χ).2.2.1⟩, fun ω hω k hk o ho => ⟨⟨twoClass hM hn hω hk, fun b s => ?_,
    fun s hs t ht => uu_mem hM hn hω hk hs ht, fun C hC z => LINKFORM.om_at hM o hC z, fun s hs t ht hj => sg_eq hM hn hω hk ho hs ht hj,
    fun φ s hs => FX_eq hM hn hω hk ho φ hs⟩, ⟨cyc_iff hM hn hω hk, fun φ z hz => V_phi hM hn hω hk ho φ hz, V_form hM hn hω hk ho, V_perfect hM hn hω hk ho, V_matrix hM hn hω hk ho⟩,
    ⟨(iso_dual hM hn hω hk ho).1, (iso_dual hM hn hω hk ho).2.1, (iso_dual hM hn hω hk ho).2.2, thmA_dual hM hn hω hk ho⟩,
    ⟨fun v hv => ((FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).2 v hv).2.1.2, fun x z hx hz => V_rot hM hn hω hk ho hx hz⟩,
    fun k' hk' => ⟨fun v hv => ⟨ray_op hM hk hk' false hv, ray_op hM hk hk' true hv⟩, fan_op hM hn hω hk hk', (FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).1.2.2,
      fun x z hx hz => V_op hM hn hω hk hk' ho hx hz⟩⟩⟩
  have h := F74.xi_half_faces cs χ ω k (ROTCM.u1e B W M cs hM χ ω hω k hk) b s
  rw [← h]
  constructor <;> intro h' <;> convert h'

end LINKB
