/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fcjoinb
public import Library.Steps.Viii1step
public import Library.Steps.Fanreal
public import Library.Steps.C153
public import Library.Steps.Fanexb
public import Library.Steps.Fcjoina

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FCJOIND

section Lk
open F1 Classical LINKG LINKC

variable {U V : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V]

/-- the cycles `x = ∑_σ x_σ σ` of dimension `s - 1`, `σ` in the facets of `K` -/
abbrev Zc (K : Finset (Finset V)) (s : ℕ) : Type := LinearMap.ker (F1.bd K ((s : ℤ) - 1) ((s : ℤ) - 2))

/-- the printed signed count, for a point `q` -/
noncomputable def cnt {s : ℕ} (β : Module.Basis (Fin (s + s)) ℝ U) (ρ : Bool ×ₗ V → U) (K : Finset (Finset V)) (q : U) (x z : Zc K s) : ℤ :=
  (-1) ^ s * ∑ σ ∈ topX K s, ∑ τ ∈ topX K s,
    if Hit s ρ q (σ.image (mkL false)) (τ.image (mkL true)) then sgJ β ρ (σ.image (mkL false)) (τ.image (mkL true)) * ex x.1 σ * ex z.1 τ else 0

/-- `q` is in general position: it is in no space spanned by fewer than `2 s` of the vectors `ρ_ν(O)` -/
def GenPos (s : ℕ) (ρ : Bool ×ₗ V → U) (K : Finset (Finset V)) (q : U) : Prop := Gen s ρ (AX mkL K false ∪ AX mkL K true) q

/-- `Λ` is the linking number: the signed count for each point in general position -/
def IsLk {s : ℕ} (β : Module.Basis (Fin (s + s)) ℝ U) (ρ : Bool ×ₗ V → U) (K : Finset (Finset V)) (Λ : Zc K s → Zc K s → ℤ) : Prop :=
  ∀ x z q, GenPos s ρ K q → Λ x z = cnt β ρ K q x z

end Lk

section Rows
open F1 F16 F74 ROTCM VIII1STEP Classical LINKG LINKC
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `K = Orb_{Θ_H}(CPF(W)_Y)` -/
noncomputable def KP (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) : Finset (Finset (AtomOf (CPFVtx B))) := OrbG (cpfOn cs χ Y) (ThetaH χ Y H)

/-- `E` as a real space: the pairs `(x, y)` with `x + i y ∈ E` -/
noncomputable def ER (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) := ((eigE χ Y H).restrictScalars ℝ).comap (cx (B →₀ ℝ))

/-- the vectors `ρ_ν(O)`, `ν = false, true`, in a real subspace `E` -/
noncomputable def rhoP (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) : Bool ×ₗ AtomOf (CPFVtx B) → E :=
  rhoE E (orbitSum (xiRay χ k)) F74.RowIso.atomEmb

/-- the map of `R` on the sets of vertices: `O ↦ R(O)` -/
noncomputable def RO (χ : Bicolouring cs) (O : AtomOf (CPFVtx B)) : AtomOf (CPFVtx B) := ⟨O.val.image (Rx χ)⟩

/-- the setting of the form, for a complex `K` and a real space `E` of dimension `2 s` -/
def Setting (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (K : Finset (Finset (AtomOf (CPFVtx B)))) (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (s : ℕ) : Prop :=
  Module.finrank ℝ E = s + s ∧ (∀ O ∈ verts K, ∀ ν, ((rhoP χ k E (mkL ν O) : E) : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ v ∈ O.val, xiRay χ k ⟨ν, v⟩) ∧ (∃ q, GenPos s (rhoP χ k E) K q) ∧
  ∀ β : Module.Basis (Fin (s + s)) ℝ E, ∃! Λ, IsLk β (rhoP χ k E) K Λ

/-- the form is perfect over `ℤ`, in both variables -/
def Perfect2 {V : Type} [LinearOrder V] {K : Finset (Finset V)} {s : ℕ} (Λ : Zc K s → Zc K s → ℤ) : Prop :=
  ∀ l : Zc K s →ₗ[ℤ] ℤ, (∃! x, ∀ z, l z = Λ x z) ∧ ∃! x', ∀ z, l z = Λ z x'

/-- `R` induces an automorphism `r` of `K`, and `Λ(x, z) = (-1)^s Λ(R z, x)` -/
def RotSym (χ : Bicolouring cs) {K : Finset (Finset (AtomOf (CPFVtx B)))} {s : ℕ} (Λ : Zc K s → Zc K s → ℤ) : Prop :=
  (∃ r : Equiv.Perm (VS K), IsAutP K r ∧ ∀ O, (r O).1 = RO χ O.1) ∧
  ∃ T : Zc K s →ₗ[ℤ] Zc K s, (∀ z σ, (T z).1 σ = pushX K s (RO χ) (ex z.1) σ.1) ∧ ∀ x z, Λ x z = (-1) ^ s * Λ (T z) x

end Defs

/-- Proposition 7.13 (1) and (2) for the complex `K` and the space `E` of Theorem 7.1, `s ≥ 1`: there is exactly one linking number `Λ` with the printed signed count; it is perfect over `ℤ` in both variables; `R` induces an automorphism of `K`, and `Λ(x, z) = (-1)^s Λ(R z, x)`.

Source. The fan paper, Proposition 9.9, parts (1) and (2).

Hand proof. Let E be the space of Theorem 8.1 with m = 1, a real space of dimension 2s. The fixed fan in E is a complete simplicial fan, each of its two copies is the complex K, and each maximal cone has s rays in each copy; K is pure of dimension s - 1. For cycles x on the first copy and z on the second one, Lambda(x, z) is the signed
number of the pairs of simplices such that the cone from a point q over the simplex of x meets the simplex of z. It does not depend on the point q in general position, so there is exactly one such form.
(1) For a facet tau of the second copy, the facets of the link of tau form a sphere whose rays are all in the first copy. Its cycle x^tau has the property Lambda(x^tau, z) = (-1)^s z_tau. A homomorphism on the cycles extends to all chains, because the cycles are a direct summand; so it is Lambda(x, -) for a combination x of the x^tau. If
Lambda(x, z) = 0 for all z, then x = 0; this gives the uniqueness. The same argument holds for the second variable.
(2) Multiplication by zeta maps E to E and permutes the cones of the fixed fan, with zeta rho_1(O) = rho_2(O) and zeta rho_2(O) = rho_1(R O). It is a complex linear map, so its real determinant is positive, and it keeps the signs. So Lambda(x, z) for (copy 1, copy 2) equals the number for x on copy 2 and R z on copy 1. The exchange of the two
arguments of a linking number in dimension 2s gives the sign (-1)^s. Hence Lambda(x, z) = (-1)^s Lambda(R z, x).

Fidelity. Part (3), the action of W and of the reflections for K = CPF(W), is not in this statement. The basis beta fixes an orientation of E, and the result holds for each basis. The existence of the weights and of the data on the rays, and purity and dimension of K, are extra clauses. -/
def LINKROT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∃ ω k, IsFundamentalWeights M ω ∧ IsDecoration cs χ k) ∧
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
    ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)), (∀ t ∈ D, cs.IsReflection t) → Y = fixSet cs D →
    ∀ H : Set (ℤ × W), (∀ p ∈ H, Y.map (F16.CoxeterSystem.geometricRepresentation cs p.2) = Y) →
    ∀ s : ℕ, s = Module.finrank ℂ (eigE χ Y H) → 1 ≤ s →
      IsPure (KP χ Y H) ∧ dim (KP χ Y H) = (s : ℤ) - 1 ∧ Setting χ k (KP χ Y H) (ER χ Y H) s ∧
      ∀ (β : Module.Basis (Fin (s + s)) ℝ (ER χ Y H)) (Λ : Zc (KP χ Y H) s → Zc (KP χ Y H) s → ℤ), IsLk β (rhoP χ k (ER χ Y H)) (KP χ Y H) Λ →
        Perfect2 Λ ∧ RotSym χ Λ

end Rows

section Rays
open F1 F16 F74 FANZETA FANREAL
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- The fan contains `h + 2` copies of the Coxeter fan, one in each of the spaces `V, ζV, …, ζ^(h+1) V`, and all rays of the fan are rays of these copies. -/
def RAYS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      (∀ m : ℤ, 0 ≤ m → m ≤ χ.order + 1 → ∀ (w : W) (J : Finset B), zpw χ m '' chamberFace cs ω w J ∈ cones cs χ ω k) ∧
      ∀ v, {v} ∈ Xi cs χ ω k → ∃ m : ℤ, 0 ≤ m ∧ m ≤ χ.order + 1 ∧ ∃ (w : W) (i : B), coneOf (xiRay χ k) {v} = zpw χ m '' chamberFace cs ω w {i}

end Rays

section A2
open F1 F16 VIII1STEP
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- `θ` is the map `T` on the vertices of `K` -/
def OnV {V : Type} [LinearOrder V] (K : Finset (Finset V)) (T : V → V) (θ : Equiv.Perm (VS K)) : Prop := ∀ v, (θ v).1 = T v.1

/-- A system of type `A_2` with a colouring exists. For each such system, `m = 1`, `w = 1`, `Y = V`: the orbit complexes of `S₁` and of `S₂` have the dimension `0`; the numbers `dim ker(w - 1) - 1` and `dim ker(w + 1) - 1` are `1` and `-1`. -/
def A2EX : Prop :=
  (∃ cs : CoxeterSystem (CoxeterMatrix.A 2) (Equiv.Perm (Fin 3)), Nonempty (Bicolouring cs)) ∧
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W) (χ : Bicolouring cs),
    (∃! θ, OnV (cpf cs χ) (fun v => Sx χ (act cs 1 v)) θ) ∧ (∃! θ, OnV (cpf cs χ) (fun v => SRx χ (act cs 1 v)) θ) ∧
    ∀ θ₁ θ₂, OnV (cpf cs χ) (fun v => Sx χ (act cs 1 v)) θ₁ → OnV (cpf cs χ) (fun v => SRx χ (act cs 1 v)) θ₂ →
      dim (OrbG (cpf cs χ) (Subgroup.zpowers θ₁)) = 0 ∧ dim (OrbG (cpf cs χ) (Subgroup.zpowers θ₂)) = 0 ∧
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs 1 - 1)) : ℤ) - 1 = 1 ∧
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs 1 + 1)) : ℤ) - 1 = -1

end A2

section BW
open F1 F16 F74 FANPLACE

/-- For each place `z`: `√2 l_z` is the only vector `μ` with `μ - γ μ = 2 (d_z/√2)`;
`z ↦ d_z` is a bijection from the places at the times `0, …, h - 1` onto the positive roots, and from the places at the times `-1` and `h` onto the negatives of the simple roots, which are `n` vectors. -/
def BWARITH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω →
      (∀ z, Pl χ z → ip M ((√2)⁻¹ • dd χ z) ((√2)⁻¹ • dd χ z) = 1 ∧
        ∀ μ, μ - F16.CoxeterSystem.geometricRepresentation cs (gam χ) μ = (2 : ℝ) • ((√2)⁻¹ • dd χ z) ↔ μ = √2 • ll χ ω z) ∧
      Set.BijOn (dd χ) {z | Pl χ z ∧ 0 ≤ z.1 ∧ z.1 ≤ (χ.order : ℤ) - 1} (positiveRoots cs) ∧
      Set.BijOn (dd χ) {z | Pl χ z ∧ (z.1 = -1 ∨ z.1 = χ.order)} (Set.range fun i => -simpleRoot i) ∧
      (Set.range fun i : B => (-simpleRoot i : B →₀ ℝ)).ncard = Fintype.card B

end BW

/-- all clauses. -/
def UNIT_FCJOIND : Prop := LINKROT ∧ RAYS ∧ A2EX ∧ BWARITH

end FCJOIND

namespace FCJOIND

section Rows
open F1 F16 F74 ROTCM VIII1STEP Classical LINKG LINKC
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Proof
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {H : Set (ℕ × W)} {s : ℕ}

theorem ex_add {V : Type} [LinearOrder V] {K : Finset (Finset V)} (x y : Zc K s) (t : Finset V) : ex (n := s) (x + y).1 t = ex (n := s) x.1 t + ex (n := s) y.1 t := by
  unfold ex; split_ifs
  · rfl
  · rfl
theorem ex_smul {V : Type} [LinearOrder V] {K : Finset (Finset V)} (c : ℤ) (y : Zc K s) (t : Finset V) : ex (n := s) (c • y).1 t = c * ex (n := s) y.1 t := by
  unfold ex; split_ifs
  · rfl
  · rw [mul_zero]

theorem ex_ex {V : Type} [LinearOrder V] {K : Finset (Finset V)} (z : Finset V → ℤ) (hz : CycX K s z) : ∀ t ∈ topX K s, ex (n := s) (⟨fun t => z t.1, hz⟩ : Zc K s).1 t = z t := fun t ht => dif_pos ht

theorem ext_top {V : Type} [LinearOrder V] {K : Finset (Finset V)} {x y : Zc K s} (h : ∀ t ∈ topX K s, ex (n := s) x.1 t = ex (n := s) y.1 t) : x = y :=
  Subtype.ext (funext fun t => by have := h t.1 t.2; rwa [ex_at, ex_at] at this)

theorem ex_cy {V : Type} [LinearOrder V] {K : Finset (Finset V)} (x : Zc K s) : CycX K s (ex (n := s) x.1) := (ex_cyc _).2 x.2

theorem ra_inj (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) : Set.InjOn (RA χ) (verts (KH cs χ H) : Set (AtomOf (CPFVtx B))) := by
  intro a ha b hb h
  have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
  have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1
  have h1 : a.val.image (Rx χ) = b.val.image (Rx χ) := congrArg AtomOf.val h
  have key : ∀ {a b : AtomOf (CPFVtx B)}, a ∈ (KH cs χ H).biUnion id → b ∈ (KH cs χ H).biUnion id → a.val.image (Rx χ) = b.val.image (Rx χ) → a.val ⊆ b.val := by
    intro a b ha hb h v hv
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem (Rx χ) hv)
    rwa [← rx_vinj hM hω hk (atom_verts hb hw) (atom_verts ha hv) e]
  have h2 : a.val = b.val := Finset.Subset.antisymm (key ha' hb' h1) (key hb' ha' h1.symm)
  cases a; cases b; exact congrArg AtomOf.mk h2

theorem ra_face (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {A : Finset (AtomOf (CPFVtx B))} (hA : A ∈ KH cs χ H) : A.image (RA χ) ∈ KH cs χ H := by
  have hcx := (orb_fan (H := H) hM hω hk).1
  have hf := orb_face (H := H) hM hω hk
  have hF : ∀ (b : Bool) (S : Finset (AtomOf (CPFVtx B))), S.image (mkL b) ∈ FH cs χ ω k H ↔ S ∈ KH cs χ H :=
    ((unitProof_LINKD B W M cs hM χ).2 ω hω k hk H).2.2.2 |> fun h => by
      intro b S
      unfold FH
      rw [mem_pullF hcx hf, Finset.image_image, ← hf b S]
      rfl
  have h1 := fh_ga hM hω hk _ ((hF true A).2 hA)
  refine (hF false _).1 ?_
  rw [Finset.image_image] at h1 ⊢
  exact h1

theorem ra_aut (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) : ∃ r : Equiv.Perm (VS (KH cs χ H)), IsAutP (KH cs χ H) r ∧ ∀ O, (r O).1 = RA χ O.1 := by
  have hm : Set.MapsTo (RA χ) (verts (KH cs χ H) : Set (AtomOf (CPFVtx B))) (verts (KH cs χ H)) := fun a ha => by
    have h1 := ra_vert hM hω hk (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h1, vert_face h1⟩)
  have hi := ra_inj (H := H) hM hω hk
  have hcx : IsComplex (KH cs χ H) := orbitS_isComplex (F16.cpf_isComplex cs χ)
  have hv : ∀ {A}, A ∈ KH cs χ H → ∀ a ∈ A, a ∈ (verts (KH cs χ H) : Set (AtomOf (CPFVtx B))) := fun hA a ha => by
    have h1 : a ∈ (KH cs χ H).biUnion id := Finset.mem_biUnion.2 ⟨_, hA, ha⟩
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h1, vert_face h1⟩)
  have hb : Set.BijOn (RA χ) (verts (KH cs χ H) : Set (AtomOf (CPFVtx B))) (verts (KH cs χ H)) := ⟨hm, hi, Finset.surjOn_of_injOn_of_card_le _ hm hi le_rfl⟩
  have hs : Set.SurjOn (Finset.image (RA χ)) (KH cs χ H : Set _) (KH cs χ H : Set _) := by
    refine Finset.surjOn_of_injOn_of_card_le _ (fun A hA => ra_face hM hω hk hA) (fun A hA A' hA' h => ?_) le_rfl
    have key : ∀ {A A' : Finset (AtomOf (CPFVtx B))}, A ∈ KH cs χ H → A' ∈ KH cs χ H → A.image (RA χ) = A'.image (RA χ) → A ⊆ A' := by
      intro A A' hA hA' h a ha
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem (RA χ) ha)
      rwa [← hi (hv hA' b hb) (hv hA a ha) e]
    exact Finset.Subset.antisymm (key hA hA' h) (key hA' hA h.symm)
  refine ⟨hb.equiv _, isAutP_of (f := RA χ) ⟨hb, fun A hA => ⟨fun h => ra_face hM hω hk h, fun h => ?_⟩⟩ fun v => rfl, fun O => rfl⟩
  obtain ⟨A', hA', e⟩ := hs h
  have : A' = A := by
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨b, hb, e'⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem (RA χ) ha)
      rwa [← hi (Finset.mem_coe.2 (hA hb)) (hv hA' a ha) e']
    · intro a ha
      obtain ⟨b, hb, e'⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_image_of_mem (RA χ) ha)
      rwa [← hi (hv hA' b hb) (Finset.mem_coe.2 (hA ha)) e']
  exact this ▸ hA'

set_option maxHeartbeats 2000000 in
/-- the whole claim for the complex and the fixed space of a set of maps `R^j w`, `j ≥ 0` -/
theorem core (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (hs : 1 ≤ s) (hf : Module.finrank ℝ (rowFix χ H) = s + s) :
    Setting χ k (KH cs χ H) (rowFix χ H) s ∧
    ∀ (β : Module.Basis (Fin (s + s)) ℝ (rowFix χ H)) (Λ : Zc (KH cs χ H) s → Zc (KH cs χ H) s → ℤ), IsLk β (rhoP χ k (rowFix χ H)) (KH cs χ H) Λ → Perfect2 Λ ∧ RotSym χ Λ := by
  have T := orb_copies (H := H) hM hω hk hf
  have hval : ∀ (β : Module.Basis (Fin (s + s)) ℝ (rowFix χ H)) (x z : Zc (KH cs χ H) s) (q), GenPos s (rhoP χ k (rowFix χ H)) (KH cs χ H) q →
      VX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) (ex x.1) (ex z.1) = cnt β (rhoP χ k (rowFix χ H)) (KH cs χ H) q x z := by
    intro β x z q hq
    rw [(FCJOINB.VX_count (β := β) hs T (ex_cy x) (ex_cy z)).2 q hq]
    unfold cnt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_ite, mul_zero]
    refine if_congr Iff.rfl ?_ rfl
    simp only [mul_assoc]; rfl
  haveI : Module.Free ℝ (rowFix χ H) := Module.Free.of_basis (R := ℝ) (M := ↥(rowFix χ H)) (Module.Basis.ofVectorSpace ℝ ↥(rowFix χ H))
  have hq : ∃ q, GenPos s (rhoP χ k (rowFix χ H)) (KH cs χ H) q := (FCJOINB.VX_count (β := Module.finBasisOfFinrankEq ℝ _ hf) hs T (ex_cy 0) (ex_cy 0)).1
  refine ⟨⟨hf, fun O hO ν => rH_val hM hω hk (Finset.mem_filter.1 hO).1 ν, hq, fun β => ⟨_, hval β, fun Λ hΛ => ?_⟩⟩, fun β Λ hΛ => ?_⟩
  · obtain ⟨q, hq⟩ := hq
    funext x z
    rw [hΛ x z q hq, hval β x z q hq]
  obtain ⟨q, hq⟩ := hq
  have e : ∀ x z, Λ x z = VX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) (ex x.1) (ex z.1) := fun x z => by rw [hΛ x z q hq, hval β x z q hq]
  have cg : ∀ {x x' z z' : Finset (AtomOf (CPFVtx B)) → ℤ}, (∀ t ∈ topX (KH cs χ H) s, x t = x' t) → (∀ t ∈ topX (KH cs χ H) s, z t = z' t) →
      VX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) x z = VX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) x' z' := fun h1 h2 => VX_congr T h1 h2
  refine ⟨fun l => ⟨?_, ?_⟩, ra_aut hM hω hk, ?_⟩
  · obtain ⟨x, hx, h1, h2⟩ := VX_perfect (β := β) hs T l
    refine ⟨⟨fun t => x t.1, hx⟩, fun z => ?_, fun y hy => ext_top fun t ht => ?_⟩
    · rw [e, cg (ex_ex x hx) fun _ _ => rfl, h1 _ (ex_cy z)]
      exact congrArg l (Subtype.ext (funext fun t => (ex_at _ _).symm))
    · rw [ex_ex x hx t ht]
      refine h2 _ (ex_cy y) (fun z hz => ?_) t ht
      rw [hy, e]
      exact cg (fun _ _ => rfl) fun t ht => (ex_ex z hz t ht).symm
  · obtain ⟨x, hx, h1, h2⟩ := FCJOINB.VX_perfect2 (β := β) hs T l
    refine ⟨⟨fun t => x t.1, hx⟩, fun z => ?_, fun y hy => ext_top fun t ht => ?_⟩
    · rw [e, cg (fun _ _ => rfl) (ex_ex x hx), h1 _ (ex_cy z)]
      exact congrArg l (Subtype.ext (funext fun t => (ex_at _ _).symm))
    · rw [ex_ex x hx t ht]
      refine h2 _ (ex_cy y) (fun z hz => ?_) t ht
      rw [hy, e]
      exact cg (fun t ht => (ex_ex z hz t ht).symm) fun _ _ => rfl
  have hd1 := rotE_half (χ := χ) (H := H) hM (Real.pi / ((χ.order : ℝ) + 2))
  have hd2 := rotE_neg (χ := χ) (H := H) hM (Real.pi / ((χ.order : ℝ) + 2) / 2)
  have hd := det_pos_half (U := ↥(rowFix χ H)) _ _ _ hd1 hd2
  have hi := rotE_inj (χ := χ) (H := H) hM (Real.pi / ((χ.order : ℝ) + 2))
  have cy : ∀ z : Zc (KH cs χ H) s, CycX (KH cs χ H) s (pushX (KH cs χ H) s (RA χ) (ex z.1)) := fun z =>
    (FCJOINB.VX_equi (β := β) hs T (ray_injC T) (rotE hM χ H (Real.pi / ((χ.order : ℝ) + 2)) ∘ₗ rotE hM χ H (Real.pi / ((χ.order : ℝ) + 2))) (by rw [LinearMap.coe_comp]; exact hi.comp hi)
      (gaH χ ∘ gaH χ) (fun _ => RA χ) (fun b v => by cases b <;> rfl)
      (fun b v hv => by
        cases b
        · rw [LinearMap.comp_apply, ← turn0 hM hω hk hv, turn1 hM hω hk hv]
        · rw [LinearMap.comp_apply, ← turn1 hM hω hk hv, turn0 hM hω hk (ra_vert hM hω hk hv)])
      (fun c hc => by rw [← Finset.image_image]; exact fh_ga hM hω hk _ (fh_ga hM hω hk _ hc)) 1 (by rw [LinearMap.det_comp, sign_pos (mul_pos hd hd)]; rfl) (by norm_num) (ex_cy z) (ex_cy z)).1
  refine ⟨{ toFun := fun z => ⟨fun t => pushX (KH cs χ H) s (RA χ) (ex z.1) t.1, cy z⟩, map_add' := fun x y => ?_, map_smul' := fun c y => ?_ }, fun z σ => rfl, fun x z => ?_⟩
  · refine Subtype.ext (funext fun t => ?_)
    show pushX _ _ _ _ _ = pushX _ _ _ _ _ + pushX _ _ _ _ _
    unfold pushX
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [ex_add, mul_add]
  · refine Subtype.ext (funext fun t => ?_)
    show pushX _ _ _ _ _ = c * pushX _ _ _ _ _
    unfold pushX
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [ex_smul, mul_left_comm]
  · rw [e, e, VX_rot (β := β) hs T (ray_injC T) (rotE hM χ H (Real.pi / ((χ.order : ℝ) + 2))) hd hi (gaH χ) (RA χ) (fun _ => rfl) (fun _ => rfl)
      (fun v hv => ra_vert hM hω hk hv) (fun v hv => turn0 hM hω hk hv) (fun v hv => turn1 hM hω hk hv) (fh_ga hM hω hk) (ex_cy x) (ex_cy z)]
    exact congrArg _ (cg (fun t ht => (ex_ex _ (cy z) t ht).symm) fun _ _ => rfl)

theorem linkrot : LINKROT := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨?_, fun ω hω k hk D Y hD hY H hH s hs hs1 => ?_⟩
  · obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
    obtain ⟨k, hk⟩ := F78.decorationExists_glue _ _ _ cs hM χ
    exact ⟨ω, k, hω, hk⟩
  let Q : F18.CoxFactor := @F18.CoxFactor.mk B _ _ M W _ _ cs χ hM
  let H' : Set (ℕ × W) := (fun p : ℤ × W => (nj cs χ p.1, p.2)) '' H
  let H2 : Set (ℕ × W) := ((fun g => ((0 : ℕ), g)) '' D) ∪ H'
  obtain ⟨-, -, l1, l2, -⟩ := l71 cs χ hM D Y hD hY H hH
  have hK : KP χ Y H = KH cs χ H2 := by
    have h1 : OrbG (cpfOn cs χ Y) (ThetaH χ Y H) = orbitS (cpfOn cs χ Y) (rowT χ '' H') := by
      refine OrbG_eq (cpfOn_complex cs χ Y) _ _ (inv_gen (cpfOn_complex cs χ Y) ?_ ?_)
      · rintro θ ⟨p, hp, hθ⟩
        exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, (isRes_iff cs χ hM).1 hθ⟩
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        obtain ⟨θ, hθ, -⟩ := res_exists cs χ hM (hH p hp)
        exact ⟨θ, ⟨p, hp, hθ⟩, (isRes_iff cs χ hM).1 hθ⟩
    exact h1.trans (by rw [hY]; exact (LINKC.flat_eq Q D H').1)
  have hz : ∀ z, z ∈ rowFix χ H2 ↔ cx (B →₀ ℝ) z ∈ eigE χ Y H := fun z => by
    rw [← (LINKC.flat_eq Q D H').2, Submodule.mem_inf, Submodule.mem_prod]
    unfold eigE
    rw [Submodule.mem_inf, cx_mem, hY]
    refine and_congr_right fun _ => ?_
    rw [ROTCM.mem_rowFix Q H' z]
    simp only [Submodule.mem_iInf]
    constructor
    · intro h p hp; exact (eig_iff cs χ hM p z).1 (h _ ⟨p, hp, rfl⟩)
    · rintro h _ ⟨p, hp, rfl⟩; exact (eig_iff cs χ hM p z).2 (h p hp)
  have hE : ER χ Y H = rowFix χ H2 := Submodule.ext fun z => (hz z).symm
  have hf : Module.finrank ℝ (rowFix χ H2) = s + s := by rw [cx_dim (eigE χ Y H) _ hz, ← hs, two_mul]
  have hc := core (cs := cs) (χ := χ) (H := H2) hM hω hk hs1 hf
  refine ⟨l1, l2.trans (by rw [hs]), ?_⟩
  rw [hK, hE]
  exact hc

end Proof
end Rows

section Rays
open F1 F16 F74 FANZETA FANREAL
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem rays : RAYS := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  obtain ⟨-, h2, h3, -⟩ := unitProof_FANREAL B W M cs hM χ ω hω k hk
  refine ⟨fun m _ _ w J => ?_, fun v hv => ?_⟩
  · have : zpw χ m '' chamberFace cs ω w J ∈ {K | K ∈ cones cs χ ω k ∧ K ⊆ zpw χ m '' realPart B} := by rw [h2 m]; exact ⟨w, J, rfl⟩
    exact this.1
  obtain ⟨m, hm0, hm1, hm⟩ := h3 v hv
  have : coneOf (xiRay χ k) {v} ∈ {K | K ∈ cones cs χ ω k ∧ K ⊆ zpw χ m '' realPart B} := ⟨⟨_, hv, rfl⟩, hm⟩
  rw [h2 m] at this
  obtain ⟨w, J, e⟩ := this
  refine ⟨m, hm0, hm1, w, ?_⟩
  have hr : xiRay χ k v ≠ 0 := by
    have hli := ((SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk).2.2.1 {v} hv).ne_zero (⟨v, Finset.mem_singleton_self v⟩ : ({v} : Finset (XiVtx B)))
    exact hli
  have hc : ∀ z, z ∈ coneOf (xiRay χ k) {v} ↔ ∃ t : ℝ, 0 ≤ t ∧ z = t • xiRay χ k v := fun z => by
    constructor
    · rintro ⟨l, h, rfl⟩; exact ⟨l v, h v (Finset.mem_singleton_self v), Finset.sum_singleton _ _⟩
    · rintro ⟨t, h, rfl⟩; exact ⟨fun _ => t, fun _ _ => h, (Finset.sum_singleton _ _).symm⟩
  have hf : ∀ i z, z ∈ chamberFace cs ω w {i} ↔ ∃ t : ℝ, 0 ≤ t ∧ z = t • ((F16.CoxeterSystem.geometricRepresentation cs w (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) := fun i z => by
    constructor
    · rintro ⟨a, h, rfl⟩; exact ⟨a i, h i (Finset.mem_singleton_self i), by rw [Finset.sum_singleton, Prod.smul_mk, smul_zero]⟩
    · rintro ⟨t, h, rfl⟩; exact ⟨fun _ => t, fun _ _ => h, by rw [Finset.sum_singleton, Prod.smul_mk, smul_zero]⟩
  have hz : ∀ (t : ℝ) (x : (B →₀ ℝ) × (B →₀ ℝ)), zpw χ m (t • x) = t • zpw χ m x := fun t x => by rw [zpw_eq, zpw_eq, map_smul]
  have hz0 : ∀ x : (B →₀ ℝ) × (B →₀ ℝ), zpw χ m x = 0 → x = 0 := fun x h => by
    have h1 := zpw_add cs χ (-m) m x
    rw [neg_add_cancel, zpw_zero, h] at h1
    rw [h1, zpw_eq, map_zero]
  have hω0 : ∀ i, ω i ≠ 0 := fun i h => by
    have h1 := hω i i
    rw [h, map_zero, if_pos rfl] at h1
    exact zero_ne_one h1
  obtain ⟨i, hi⟩ : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have h1 : xiRay χ k v ∈ coneOf (xiRay χ k) {v} := (hc _).2 ⟨1, zero_le_one, (one_smul _ _).symm⟩
    rw [e] at h1
    obtain ⟨x, ⟨a, -, rfl⟩, h4⟩ := h1
    rw [Finset.sum_empty] at h4
    exact hr (h4.symm.trans (by rw [zpw_eq]; exact map_zero _))
  set u : (B →₀ ℝ) × (B →₀ ℝ) := (F16.CoxeterSystem.geometricRepresentation cs w (ω i), 0) with hu
  have hu0 : u ≠ 0 := fun h => hω0 i (by
    have h1 : F16.CoxeterSystem.geometricRepresentation cs w (ω i) = 0 := congrArg Prod.fst h
    have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs w⁻¹) h1
    rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h2)
  have h5 : zpw χ m u ∈ coneOf (xiRay χ k) {v} := by
    rw [e]
    refine ⟨u, ⟨fun j => if j = i then 1 else 0, fun j _ => by dsimp only; split_ifs <;> norm_num, ?_⟩, rfl⟩
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', if_pos hi, hu]
  obtain ⟨t, ht, h6⟩ := (hc _).1 h5
  have ht' : 0 < t := lt_of_le_of_ne ht fun h => hu0 (hz0 _ (by rw [h6, ← h, zero_smul]))
  refine ⟨i, Set.ext fun z => ?_⟩
  rw [hc, Set.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(a / t) • u, (hf i _).2 ⟨_, div_nonneg ha ht, rfl⟩, ?_⟩
    rw [hz, h6, smul_smul, div_mul_cancel₀ _ ht'.ne']
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (hf i x).1 hx
    exact ⟨a * t, mul_nonneg ha ht, by rw [hz, ← hu, h6, smul_smul]⟩

end Rays

section A2
open F1 F16 VIII1STEP
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem a2ex : A2EX := by
  refine ⟨⟨B3Address.standardSystem 2, ⟨⟨fun i => decide (i = 1), fun i j h => ?_⟩⟩⟩, ?_⟩
  · have e : i = j := by revert i j; decide
    rw [e]; exact Commute.refl _
  intro W _ _ cs χ
  have hAI : CoxeterMatrix.A 2 = CoxeterMatrix.I 1 := by
    apply CoxeterMatrix.ext
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hM : IsIrreducible (CoxeterMatrix.A 2) := by
    have : ∀ (M : CoxeterMatrix (Fin 2)), M = CoxeterMatrix.I 1 → ∀ cs : CoxeterSystem M W, Bicolouring cs → IsIrreducible M := by
      rintro _ rfl cs χ; exact FANEXB.irr2 cs χ
    exact this _ hAI cs χ
  let Q : F18.CoxFactor := @F18.CoxFactor.mk (Fin 2) _ _ (CoxeterMatrix.A 2) W _ _ cs χ hM
  obtain ⟨-, ⟨-, aS, aR⟩, -, -⟩ := FANRS.unitProof_FANRS (Fin 2) W _ cs hM χ
  have hc := F16.CpfApi.cpf_isComplex cs χ
  have h1 : ∀ v : CPFVtx (Fin 2), act cs 1 v = v := fun v => by unfold act; simp
  have ex : ∀ T : CPFVtx (Fin 2) → CPFVtx (Fin 2), FANRS.IsAut (cpf cs χ) T → ∃! θ, OnV (cpf cs χ) (fun v => T (act cs 1 v)) θ := fun T hT => by
    simp only [h1]
    exact ⟨permOf (cpf cs χ) T, permOf_apply hT.1, fun θ hθ => Equiv.ext fun v => Subtype.ext (by rw [hθ v, permOf_apply hT.1])⟩
  have key : ∀ (F : Refl) θ, OnV (cpf cs χ) (Tmap χ F 1) θ → OrbG (cpf cs χ) (Subgroup.zpowers θ) = Kfw cs χ F 1 := fun F θ hθ => by
    unfold Kfw
    rw [← ROTCM.orbitS_singleton, Subgroup.zpowers_eq_closure]
    refine OrbG_eq hc _ _ (inv_gen hc ?_ ?_)
    · rintro θ' hθ'
      obtain rfl := Set.mem_singleton_iff.1 hθ'
      exact ⟨_, rfl, hθ⟩
    · rintro T hT
      obtain rfl := Set.mem_singleton_iff.1 hT
      exact ⟨_, rfl, hθ⟩
  obtain ⟨-, -, c1, c2⟩ := COR153.unitProof_C153.2.2 Q 1 (one_mul 1)
  have hne : χ.colour 0 ≠ χ.colour 1 := F16.Glue.colour_ne_of_adj χ (by
    unfold coxeterGraph
    rw [SimpleGraph.fromRel_adj]
    decide)
  have cd : ∀ b, (Finset.univ.filter fun j : Fin 2 => χ.colour j = b).card = 1 := fun b => by
    generalize χ.colour = f at hne ⊢
    revert b f
    decide
  refine ⟨ex _ aS, ex _ aR, fun θ₁ θ₂ e1 e2 => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [key Refl.S θ₁ e1]
    have h : dim (Kfw cs χ Refl.S 1) + 1 = _ := c1
    rw [show ((Finset.univ.filter fun j => Q.chi.colour j = false).card : ℤ) = 1 by exact_mod_cast cd false] at h
    linarith
  · rw [key Refl.SR θ₂ e2]
    have h : dim (Kfw cs χ Refl.SR 1) + 1 = _ := c2
    rw [show ((Finset.univ.filter fun j => Q.chi.colour j = true).card : ℤ) = 1 by exact_mod_cast cd true] at h
    linarith
  · rw [map_one, LinearMap.ker_eq_top.2 (LinearMap.ext fun x => by simp), finrank_top, Module.finrank_finsupp_self, Fintype.card_fin]; norm_num
  · rw [map_one, show LinearMap.ker ((1 : (Fin 2 →₀ ℝ) →ₗ[ℝ] (Fin 2 →₀ ℝ)) + 1) = ⊥ from ?_, finrank_bot]; · norm_num
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    rw [LinearMap.add_apply, Module.End.one_apply, ← two_smul ℝ] at hx
    exact (smul_eq_zero.1 hx).resolve_left two_ne_zero

end A2

section BW
open F1 F16 F74 FANPLACE

theorem bwarith : BWARITH := by
  intro B W _ _ M _ _ cs hM χ ω hω
  obtain ⟨nota, lemn, frame, -⟩ := FANPLACE.unitProof_FANPLACE
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ (0 : ℝ) := by positivity
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  obtain ⟨n0, -, -, -, n4, -, n5⟩ := nota B W M cs hM χ ω hω _ hst
  have hinj : Function.Injective (fun i : B => (-simpleRoot i : B →₀ ℝ)) := fun i j h => FANPLACE.sinj (neg_injective h)
  obtain ⟨f1, -, f3, f4⟩ := frame B W M cs hM χ ω hω 0
  refine ⟨fun z hz => ⟨?_, fun μ => ?_⟩, ⟨fun z hz => ?_, fun x hx y hy h => ?_, fun b hb => ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold FANPLACE.ip dd
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [F16.Glue.geometricForm_root_self]
    field_simp
    linarith [h2]
  · have hd := FANPLACE.n4a cs χ hM hω hz
    have e : (2 : ℝ) • ((√2)⁻¹ • dd χ z) = √2 • ll χ ω z - F16.CoxeterSystem.geometricRepresentation cs (gam χ) (√2 • ll χ ω z) := by
      rw [smul_smul, map_smul, ← smul_sub, ← hd]
      congr 1
      field_simp
      linarith [h2]
    rw [e]
    exact ⟨fun h => (FCJOINA.gam_bij cs χ hM hω).1 h, fun h => by rw [h]⟩
  · obtain ⟨b, hb, e⟩ := (f3 (dd χ z)).2 ⟨z, hz.1, hz.2.1, by linarith [hz.2.2], rfl⟩
    rw [n0, map_one, Module.End.one_apply] at e
    rw [e]; exact hb
  · exact f4 x y hx.1 hy.1 hx.2.1 (by linarith [hx.2.2]) hy.2.1 (by linarith [hy.2.2]) h
  · obtain ⟨x, hx, h1, h3, h4⟩ := (f3 b).1 ⟨b, hb, by rw [n0, map_one, Module.End.one_apply]⟩
    exact ⟨x, ⟨hx, h1, by linarith⟩, h4.symm⟩
  all_goals
    have tm : ∀ j, Pl χ (-1, j) → dd χ (-1, j) = -simpleRoot j := fun j hj => by
      have := f1 j (by unfold Pl at hj; rw [hj]; norm_num)
      rw [n0, map_one, Module.End.one_apply] at this
      rw [this.1, neg_neg]; rfl
    have t0 : ∀ i, dd χ (0, i) = simpleRoot i := fun i => by unfold dd; rw [n0, map_one, Module.End.one_apply]
    have pp : ∀ i, Pl χ (0, i) ↔ Pl χ (χ.order, (st i)) := fun i => by
      constructor
      · intro h; have := (n5 0 i h).2.1; rwa [zero_add] at this
      · intro h
        have := (n5 _ _ h).2.1
        rw [n4 i] at this
        unfold Pl at this ⊢
        rw [this]
        congr 1
        dsimp only
        rw [← two_mul, Int.mul_emod_right]; rfl
    have th : ∀ i, Pl χ (χ.order, i) → dd χ (χ.order, i) = -simpleRoot (st i) := fun i hi => by
      have hi' : Pl χ (0, (st i)) := (pp _).2 (by rwa [n4 i])
      have := (lemn B W M cs hM χ ω hω _ hst _ _ hi' hi').2.1.1.1
      rw [n4 i, zero_add, t0] at this
      exact this
  · rintro ⟨t, j⟩ ⟨hj, rfl | rfl⟩
    · exact ⟨j, (tm j hj).symm⟩
    · exact ⟨_, (th j hj).symm⟩
  · rintro ⟨t, j⟩ ⟨hj, ht⟩ ⟨t', j'⟩ ⟨hj', ht'⟩ h
    have cf : ∀ i, Pl χ (-1, i) → Pl χ (0, i) → False := fun i h1 h2 => by unfold Pl at h1 h2; rw [h1] at h2; norm_num at h2
    have back : ∀ i, Pl χ (χ.order, i) → Pl χ (0, (st i)) := fun i hi => (pp _).2 (by rwa [n4 i])
    dsimp only at ht ht'
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · rw [tm j hj, tm j' hj'] at h; rw [hinj h]
    · rw [tm j hj, th j' hj'] at h; rw [hinj h] at hj; exact (cf _ hj (back _ hj')).elim
    · rw [th j hj, tm j' hj'] at h; rw [← hinj h] at hj'; exact (cf _ hj' (back _ hj)).elim
    · rw [th j hj, th j' hj'] at h; rw [n4.injective (hinj h)]
  · rintro _ ⟨i, rfl⟩
    cases hc : χ.colour i
    · have hp : Pl χ (0, i) := by unfold Pl; rw [hc]; norm_num
      exact ⟨(χ.order, (st i)), ⟨(pp i).1 hp, Or.inr rfl⟩, by rw [th _ ((pp i).1 hp), n4 i]⟩
    · have hp : Pl χ (-1, i) := by unfold Pl; rw [hc]; norm_num
      exact ⟨(-1, i), ⟨hp, Or.inl rfl⟩, tm i hp⟩
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card]

end BW

theorem unitProof_FCJOIND : UNIT_FCJOIND := ⟨linkrot, rays, a2ex, bwarith⟩

end FCJOIND
