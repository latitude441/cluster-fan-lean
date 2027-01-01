/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Linktwo
public import Library.Steps.Rotcm
public import Library.Steps.Fanzeta

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LINKC

open F1 F16 F74 ROTCM FANZETA Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section FixDefs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `K = Orb(CPF(W))`: the orbit complex of the maps `R^j u`, `(j, u) ∈ H`. -/
noncomputable def KH (cs : CoxeterSystem M W) (χ : Bicolouring cs) (H : Set (ℕ × W)) : Finset (Finset (AtomOf (CPFVtx B))) := orbitS (cpf cs χ) (rowT χ '' H)

/-- The fixed fan in `U_H = rowFix χ H`: the cones are the orbit complex of the doubled cluster fan, the rays are the orbit sums; the vertices of the two copies of `K` are the names. -/
noncomputable def FH (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : Set (ℕ × W)) :
    Finset (Finset (Bool ×ₗ AtomOf (CPFVtx B))) :=
  pullF (orbitS (Xi cs χ ω k) (liftXi '' (rowT χ '' H))) F74.RowIso.atomEmb (KH cs χ H)

/-- The rays of the fixed fan: `ρ_b(A)` is the sum of `ρ_b(v)` over the vertices `v` of the atom `A`, a vector of `U_H`. -/
noncomputable def rH {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : Set (ℕ × W)) : Bool ×ₗ AtomOf (CPFVtx B) → rowFix χ H :=
  rhoE (rowFix χ H) (orbitSum (xiRay χ k)) F74.RowIso.atomEmb

/-- The rotation `R` on the atoms. -/
noncomputable def RA {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : AtomOf (CPFVtx B)) : AtomOf (CPFVtx B) := ⟨A.val.image (Rx χ)⟩

end FixDefs

section FixStatement

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

def FixedForm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : Set (ℕ × W)) (s : ℕ)
    (β : Module.Basis (Fin (s + s)) ℝ (rowFix χ H)) : Prop :=
  LINKG.TwoClass s (rH χ k H) (FH cs χ ω k H) (AX mkL (KH cs χ H) false) (AX mkL (KH cs χ H) true) ∧
  (∀ (b : Bool) (S : Finset (AtomOf (CPFVtx B))), S.image (mkL b) ∈ FH cs χ ω k H ↔ S ∈ KH cs χ H) ∧
  ((∀ φ, CycX (KH cs χ H) s (PhiX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) φ)) ∧
    (∀ c, CycX (KH cs χ H) s c → ∃ φ, ∀ S ∈ topX (KH cs χ H) s, c S = PhiX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) φ S) ∧
    ∀ φ, (∀ S ∈ topX (KH cs χ H) s, PhiX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) φ S = 0) ↔ CobX (KH cs χ H) s φ) ∧
  (∀ φ z, CycX (KH cs χ H) s z → VX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) (PhiX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) φ) z =
    (-1) ^ s * ∑ S ∈ topX (KH cs χ H) s, φ S * z S) ∧
  (∀ l : LinearMap.ker (F1.bd (KH cs χ H) ((s : ℤ) - 1) ((s : ℤ) - 2)) →ₗ[ℤ] ℤ, ∃ x, CycX (KH cs χ H) s x ∧
    (∀ (z : Finset (AtomOf (CPFVtx B)) → ℤ) (hz : CycX (KH cs χ H) s z), VX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) x z = l ⟨fun S => z S.1, hz⟩) ∧
    ∀ y, CycX (KH cs χ H) s y → (∀ (z : Finset (AtomOf (CPFVtx B)) → ℤ) (hz : CycX (KH cs χ H) s z),
      VX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) y z = l ⟨fun S => z S.1, hz⟩) → ∀ S ∈ topX (KH cs χ H) s, y S = x S) ∧
  ∀ x z, CycX (KH cs χ H) s x → CycX (KH cs χ H) s z → VX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) x z =
    (-1) ^ s * VX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) (pushX (KH cs χ H) s (RA χ) z) x

end FixStatement

/-- Source. Proposition 9.9(1) and (2) of the paper on the doubled cluster fan, for all orbit complexes K.

Hand proof. Let H be the set of maps, and let E be their common fixed space, of real dimension 2s; over a flat add the
pairs (0, g) for the reflections g that define the flat. For an atom A put rho_nu(A) = the sum of rho_nu(v) over v in
A. The invariant vectors of the cones of the doubled cluster fan form a complete simplicial fan in E with the rays
rho_1(A) and rho_2(A), and each of the two copies induces K. Multiplication by zeta keeps E and gives zeta rho_1(A) =
rho_2(A) and zeta rho_2(A) = rho_1(R A). It is the square of another rotation, so its determinant on E is positive.
For two complementary copies in a complete fan the duality map from cocycles of one copy to cycles of the other is an
isomorphism; evaluation then gives a form Lambda that is perfect in the first variable. The rotation by zeta exchanges
the copies, and the exchange of two blocks of s vectors gives the sign (-1)^s, so Lambda(x, z) = (-1)^s Lambda(R z,
x). Since R is a bijection of the cycles, the form is perfect in the second variable too.

Fidelity. Parts (1) and (2) for each K. The second half of part (1) is not written as a clause; it follows from part
(2) as in the last sentence of the proof. Part (3) is stated for K = CPF(W) in LINKCPF. The form is given by a count
of determinant signs with respect to a chosen basis of E.
-/
def UNIT_LINKD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs),
    (∀ (D : Set W) (H : Set (ℕ × W)), orbitS (cpfOn cs χ (fixSet cs D)) (rowT χ '' H) = KH cs χ (((fun g => ((0 : ℕ), g)) '' D) ∪ H) ∧
      (fixSet cs D).prod (fixSet cs D) ⊓ rowFix χ H = rowFix χ (((fun g => ((0 : ℕ), g)) '' D) ∪ H)) ∧
    ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ H : Set (ℕ × W),
      (∃ s, Module.finrank ℝ (rowFix χ H) = s + s) ∧
      (∀ A ∈ verts (KH cs χ H), ∀ b, ((rH χ k H (mkL b A) : rowFix χ H) : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ v ∈ A.val, xiRay χ k ⟨b, v⟩) ∧
      (∀ A ∈ verts (KH cs χ H), RA χ A ∈ verts (KH cs χ H) ∧
        zmul χ (rH χ k H (mkL false A) : rowFix χ H) = (rH χ k H (mkL true A) : rowFix χ H) ∧ zmul χ (rH χ k H (mkL true A) : rowFix χ H) = (rH χ k H (mkL false (RA χ A)) : rowFix χ H)) ∧
      ∀ s : ℕ, 1 ≤ s → ∀ β : Module.Basis (Fin (s + s)) ℝ (rowFix χ H), FixedForm cs χ ω k H s β

theorem fan_inj {U C : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder C] {E : Submodule ℝ U} {ρ : C → U} {Φ : Finset (Finset C)} (hF : F75.IsCompleteFan E ρ Φ)
    {a b : C} (ha : {a} ∈ Φ) (hb : {b} ∈ Φ) (h : ρ a = ρ b) : a = b := by
  have h2 : ∀ a, ρ a ∈ F75.coneOf ρ {a} := fun a => ⟨fun _ => 1, fun _ _ => zero_le_one, by rw [Finset.sum_singleton, one_smul]⟩
  by_contra hne
  have h3 : ρ a ∈ F75.coneOf ρ ({a} ∩ {b}) := by
    rw [← hF.2.2.2.1 _ ha _ hb]
    exact ⟨h2 a, h ▸ h2 b⟩
  rw [Finset.singleton_inter_of_notMem (by simpa using hne)] at h3
  obtain ⟨l, -, h4⟩ := h3
  rw [Finset.sum_empty] at h4
  exact (hF.2.2.1 _ ha).ne_zero (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset C)) h4

section Orb

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {H : Set (ℕ × W)} {n : ℕ}

theorem xi_fan (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) : F75.IsCompleteFan ⊤ (xiRay χ k) (Xi cs χ ω k) :=
  SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk

theorem xi_half (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (b : Bool) (s : Finset (CPFVtx B)) :
    s.image (XiVtx.mk b) ∈ Xi cs χ ω k ↔ s ∈ cpf cs χ := F74.xi_half_faces cs χ ω k (u1e B W M cs hM χ ω hω k hk) b s

/-- the fixed fan, before the change of the names -/
theorem orb_fan (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) :
    F75.IsCompleteFan (rowFix χ H) (orbitSum (xiRay χ k)) (orbitS (Xi cs χ ω k) (liftXi '' (rowT χ '' H))) := by
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hM }
  let ℋ : Set ((XiVtx B → XiVtx B) × (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)))) := (fun p => (liftXi (rowT χ p), rowL χ p)) '' H
  have hT := traceS (xi_fan hM hω hk) ℋ
    (by
      rintro _ ⟨p, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact (ray_row cs χ k hk b p (F74.Def.mem_verts_of_mem_Xi cs χ ω k hc ha)).1)
    (by
      rintro _ ⟨p, _, rfl⟩ c hc
      exact Xi_row Q hω k hk p hc)
  have e1 : Prod.fst '' ℋ = liftXi '' (rowT χ '' H) := by simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) = rowFix χ H := by
    ext z
    rw [fix_iff, mem_rowFix Q H]
    constructor
    · exact fun h p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · rintro h
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact h p hp
  rw [e1, e2] at hT
  exact hT

/-- each copy in the fixed fan is a copy of `K` -/
theorem orb_face (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (b : Bool) (s : Finset (AtomOf (CPFVtx B))) :
    s.image (F74.RowIso.atomEmb b) ∈ orbitS (Xi cs χ ω k) (liftXi '' (rowT χ '' H)) ↔ s ∈ KH cs χ H := by
  have hX := xi_half hM hω hk
  have hcx := (xi_fan hM hω hk).1
  have hu : (s.image (F74.RowIso.atomEmb b)).biUnion AtomOf.val = (s.biUnion AtomOf.val).image (XiVtx.mk b) := by
    rw [← F74.RowIso.biUnion_map_atomEmb, Finset.map_eq_image]
  unfold KH
  rw [mem_orbitS, mem_orbitS, hu, hX b]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h a ha
    obtain ⟨b', t, ht, h1⟩ := (atom_half hcx hX).1 (atom_val (h (Finset.mem_image_of_mem _ ha)))
    rw [atomEmb_val] at h1
    obtain ⟨v, hv⟩ := (mem_atomsS.1 ht).2.1
    have h2 : (⟨b', v⟩ : XiVtx B) ∈ a.val.image (XiVtx.mk b) := by rw [← h1]; exact Finset.mem_image_of_mem _ hv
    obtain ⟨w, _, h3⟩ := Finset.mem_image.1 h2
    obtain ⟨rfl, -⟩ := XiVtx.mk.inj h3
    have h4 : t = a.val := Finset.image_injective (F74.RowFaces.mk_injective b) h1
    exact Finset.mem_map.2 ⟨t, ht, by rw [h4]; rfl⟩
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_map.2 ⟨_, (atom_half hcx hX).2 ⟨b, a.val, atom_val (h ha), rfl⟩, rfl⟩

theorem orb_copies (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (hn : Module.finrank ℝ (rowFix χ H) = n + n) :
    TwoCopies n mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) := by
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hM }
  have hX := xi_half hM hω hk
  have hcx := (xi_fan hM hω hk).1
  refine pull_copies (orb_fan hM hω hk) (orb_face hM hω hk) (fun s hs => ?_) (fun v w d hd hv h => ?_) fun a ha => ?_
  · have h1 : 2 * s.card ≤ Module.finrank ℝ (rowFix χ H) := card_bound Q k hk H hs
    omega
  · obtain ⟨x, hx⟩ := (mem_atomsS.1 (atom_val ((mem_orbitS.1 hd).1 hv))).2.1
    have h1 := hx
    rw [h, atomEmb_val] at h1
    rw [atomEmb_val] at hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, _, h2⟩ := Finset.mem_image.1 h1
    exact absurd (XiVtx.mk.inj h2).1 (by decide)
  · obtain ⟨b, s, -, h1⟩ := (atom_half hcx hX).1 (atom_val ((mem_orbitS.1 ha).1 (Finset.mem_singleton_self a)))
    exact ⟨b, ⟨s⟩, by cases a; exact congrArg AtomOf.mk h1⟩

theorem ray_vinj (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ))
    (h : xiRay χ k ⟨false, v⟩ = xiRay χ k ⟨false, w⟩) : v = w := by
  have h1 : ∀ v ∈ verts (cpf cs χ), ({⟨false, v⟩} : Finset (XiVtx B)) ∈ Xi cs χ ω k := fun v hv => by
    have := (xi_half hM hω hk false {v}).2 (Finset.mem_filter.1 hv).2
    rwa [Finset.image_singleton] at this
  exact (XiVtx.mk.inj (fan_inj (xi_fan hM hω hk) (h1 v hv) (h1 w hw) h)).2

theorem rx_vert {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : Rx χ v ∈ verts (cpf cs χ) := F47.OptApi.rx_mem_verts cs χ hv

theorem ray_Rx (hk : IsDecoration cs χ k) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    xiRay χ k ⟨false, Rx χ v⟩ = rotL B (Real.pi / ((χ.order : ℝ) + 2)) (xiRay χ k ⟨true, v⟩) := by
  rw [ray_R cs χ k hk false hv, ray_true, zmul_eq, ← rotL_add]
  congr 2
  ring

theorem rot_injective (θ : ℝ) : Function.Injective (rotL B θ) := fun x y h => by
  have h1 := congrArg (rotL B (-θ)) h
  rw [← rotL_add, ← rotL_add, neg_add_cancel, rotL_apply, rotL_apply] at h1
  simpa using h1

theorem rx_vinj (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ))
    (h : Rx χ v = Rx χ w) : v = w := by
  have h1 : xiRay χ k ⟨false, Rx χ v⟩ = xiRay χ k ⟨false, Rx χ w⟩ := by rw [h]
  rw [ray_Rx hk hv, ray_Rx hk hw] at h1
  have h2 := rot_injective _ h1
  rw [ray_true, ray_true, zmul_eq, zmul_eq] at h2
  exact ray_vinj hM hω hk hv hw (rot_injective _ h2)

theorem rx_row (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (p : ℕ × W) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    Rx χ (rowT χ p v) = rowT χ p (Rx χ v) := by
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hM }
  have h1 := (ray_row cs χ k hk false p hv).2
  refine ray_vinj hM hω hk (rx_vert h1) (ray_row cs χ k hk false p (rx_vert hv)).2 ?_
  rw [ray_Rx hk h1, (ray_row cs χ k hk true p hv).1, (ray_row cs χ k hk false p (rx_vert hv)).1, ray_Rx hk hv]
  exact (rowL_rotL Q p _ _).symm

/-- the turn by `ζ` maps the cones of the fixed fan to cones -/
theorem orb_zeta (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {d : Finset (AtomOf (XiVtx B))}
    (hd : d ∈ orbitS (Xi cs χ ω k) (liftXi '' (rowT χ '' H))) : d.image (fun a => (⟨a.val.image (Zv χ)⟩ : AtomOf (XiVtx B))) ∈ orbitS (Xi cs χ ω k) (liftXi '' (rowT χ '' H)) := by
  have hcx := (xi_fan hM hω hk).1
  have hcomm : ∀ c ∈ Xi cs χ ω k, ∀ x ∈ c, ∀ p : ℕ × W, Zv χ (liftXi (rowT χ p) x) = liftXi (rowT χ p) (Zv χ x) := by
    rintro c hc ⟨b, v⟩ hx p
    have hv : v ∈ verts (cpf cs χ) := F74.Def.mem_verts_of_mem_Xi cs χ ω k hc hx
    cases b
    · rfl
    · change (⟨false, Rx χ (rowT χ p v)⟩ : XiVtx B) = ⟨false, rowT χ p (Rx χ v)⟩
      rw [rx_row hM hω hk p hv]
  obtain ⟨h1, h2⟩ := mem_orbitS.1 hd
  refine mem_orbitS.2 ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨g1, g2, g3, g4⟩ := mem_atomsS.1 (atom_val (h1 ha))
    refine Finset.mem_map.2 ⟨a.val.image (Zv χ), mem_atomsS.2 ⟨Xi_zeta cs hM χ hω k hk g1, g2.image _, ?_, ?_⟩, rfl⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have h3 := g3 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      conv_rhs => rw [← h3]
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x hx => (hcomm _ g1 x hx p).symm
    · intro t ht hta htn htT
      have h5 : (a.val.filter fun x => Zv χ x ∈ t).image (Zv χ) = t := by
        ext y
        rw [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.1 hx).2
        · intro hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hta hy)
          exact ⟨x, Finset.mem_filter.2 ⟨hx, hy⟩, rfl⟩
      have h6 := g4 (a.val.filter fun x => Zv χ x ∈ t) (hcx.2 _ g1 _ (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
        (by rw [← h5] at htn; exact Finset.image_nonempty.1 htn)
        (inv_sub g3 (Finset.filter_subset _ _) (by
          rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ x hx
          obtain ⟨h7, h8⟩ := Finset.mem_filter.1 hx
          refine Finset.mem_filter.2 ⟨inv_mem g3 ⟨_, ⟨p, hp, rfl⟩, rfl⟩ h7, ?_⟩
          rw [hcomm _ g1 x h7 p]
          exact inv_mem htT ⟨_, ⟨p, hp, rfl⟩, rfl⟩ h8))
      rw [← h5, h6]
  · have h3 : (d.image (fun a => (⟨a.val.image (Zv χ)⟩ : AtomOf (XiVtx B)))).biUnion AtomOf.val = (d.biUnion AtomOf.val).image (Zv χ) := by
      rw [Finset.image_biUnion, Finset.biUnion_image]
    rw [h3]
    exact Xi_zeta cs hM χ hω k hk h2

end Orb

section Flat

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The orbit complex over a flat, and its fixed space, are those of the enlarged set of pairs. -/
theorem flat_eq (Q : F18.CoxFactor) (D : Set Q.G) (H : Set (ℕ × Q.G)) :
    orbitS (cpfOn Q.cs Q.chi (fixSet Q.cs D)) (rowT Q.chi '' H) = orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' (((fun g => ((0 : ℕ), g)) '' D) ∪ H)) ∧
      (fixSet Q.cs D).prod (fixSet Q.cs D) ⊓ rowFix Q.chi H = rowFix Q.chi (((fun g => ((0 : ℕ), g)) '' D) ∪ H) := by
  have hcx := F16.cpf_isComplex Q.cs Q.chi
  have hm : ∀ s, s ∈ cpfOn Q.cs Q.chi (fixSet Q.cs D) ↔ s ∈ cpf Q.cs Q.chi ∧ Inv (rowT Q.chi '' ((fun g => ((0 : ℕ), g)) '' D)) s := by
    intro s
    classical
    unfold cpfOn
    simp only [Finset.mem_filter]
    exact and_congr_right fun hs => (inv_iff_pts Q D hs).symm
  set H' : Set (ℕ × Q.G) := ((fun g => ((0 : ℕ), g)) '' D) ∪ H with hH'
  have hI : rowT Q.chi '' H' = (rowT Q.chi '' ((fun g => ((0 : ℕ), g)) '' D)) ∪ rowT Q.chi '' H := Set.image_union _ _ _
  have hat : atomsS (cpfOn Q.cs Q.chi (fixSet Q.cs D)) (rowT Q.chi '' H) = atomsS (cpf Q.cs Q.chi) (rowT Q.chi '' H') := by
    ext s
    rw [mem_atomsS, mem_atomsS, hI, inv_union, hm]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨h1, h3, ⟨h2, h4⟩, fun t ht hts htn htT => h5 t ((hm t).2 ⟨ht, (inv_union.1 htT).1⟩) hts htn (inv_union.1 htT).2⟩
    · rintro ⟨h1, h3, ⟨h2, h4⟩, h5⟩
      exact ⟨⟨h1, h2⟩, h3, h4, fun t ht hts htn htT => h5 t ((hm t).1 ht).1 hts htn (inv_union.2 ⟨((hm t).1 ht).2, htT⟩)⟩
  have hor : orbitS (cpfOn Q.cs Q.chi (fixSet Q.cs D)) (rowT Q.chi '' H) = orbitS (cpf Q.cs Q.chi) (rowT Q.chi '' H') := by
    ext A
    rw [mem_orbitS, mem_orbitS, hat]
    refine and_congr_right fun hA => ?_
    rw [hm]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := union_inv hA
    rw [hI, inv_union] at this
    exact this.1
  have hfix : (fixSet Q.cs D).prod (fixSet Q.cs D) ⊓ rowFix Q.chi H = rowFix Q.chi H' := by
    ext z
    rw [Submodule.mem_inf, Submodule.mem_prod, mem_fixSet, mem_fixSet, mem_rowFix, mem_rowFix]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ p (⟨g, hg, rfl⟩ | hp)
      · rw [rowL_zero, h1 g hg, h2 g hg]
      · exact h3 p hp
    · intro h
      have h' : ∀ g ∈ D, (F16.CoxeterSystem.geometricRepresentation Q.cs g z.1, F16.CoxeterSystem.geometricRepresentation Q.cs g z.2) = z := fun g hg =>
        (rowL_zero Q g z).symm.trans (h (0, g) (Or.inl ⟨g, hg, rfl⟩))
      exact ⟨⟨fun g hg => congrArg Prod.fst (h' g hg), fun g hg => congrArg Prod.snd (h' g hg)⟩, fun p hp => h p (Or.inr hp)⟩
  exact ⟨hor, hfix⟩

end Flat

section FixProof

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {H : Set (ℕ × W)} {s : ℕ}

theorem rot_mem (hM : IsIrreducible M) (θ : ℝ) (x : (B →₀ ℝ) × (B →₀ ℝ)) (hx : x ∈ rowFix χ H) : rotL B θ x ∈ rowFix χ H := by
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hM }
  rw [mem_rowFix Q H] at hx ⊢
  intro p hp
  exact (rowL_rotL Q p θ x).trans (by rw [hx p hp])

/-- the turn by the angle `θ` on `U_H` -/
noncomputable def rotE (hM : IsIrreducible M) (χ : Bicolouring cs) (H : Set (ℕ × W)) (θ : ℝ) : rowFix χ H →ₗ[ℝ] rowFix χ H := (rotL B θ).restrict (rot_mem hM θ)

theorem rotE_val (hM : IsIrreducible M) (θ : ℝ) (x : rowFix χ H) : ((rotE hM χ H θ x : rowFix χ H) : (B →₀ ℝ) × (B →₀ ℝ)) = rotL B θ x := rfl

theorem det_pos_half {U : Type} [AddCommGroup U] [Module ℝ U] (a b c : U →ₗ[ℝ] U) (h1 : a = b * b) (h2 : b * c = 1) : 0 < LinearMap.det a := by
  have h3 : LinearMap.det b ≠ 0 := fun h => by
    have h4 := congrArg LinearMap.det h2
    rw [map_mul, h, zero_mul, map_one] at h4
    exact zero_ne_one h4
  rw [h1, map_mul]
  exact mul_self_pos.2 h3

theorem rotE_half (hM : IsIrreducible M) (θ : ℝ) : rotE hM χ H θ = rotE hM χ H (θ / 2) * rotE hM χ H (θ / 2) := LinearMap.ext fun z => Subtype.ext (by
  rw [Module.End.mul_apply, rotE_val, rotE_val, rotE_val, ← rotL_add, add_halves])

theorem rotE_neg (hM : IsIrreducible M) (θ : ℝ) : rotE hM χ H θ * rotE hM χ H (-θ) = 1 := LinearMap.ext fun z => Subtype.ext (by
  rw [Module.End.mul_apply, rotE_val, rotE_val, ← rotL_add, add_neg_cancel, rotL_apply]; simp)

theorem rotE_inj (hM : IsIrreducible M) (θ : ℝ) : Function.Injective (rotE hM χ H θ) := fun x y h =>
  Subtype.ext (rot_injective θ (congrArg Subtype.val h))

/-- the turn by `ζ` on the names -/
noncomputable def gaH (χ : Bicolouring cs) (c : Bool ×ₗ AtomOf (CPFVtx B)) : Bool ×ₗ AtomOf (CPFVtx B) :=
  if (ofLex c).1 then mkL false (RA χ (ofLex c).2) else mkL true (ofLex c).2

theorem ee_ga (c : Bool ×ₗ AtomOf (CPFVtx B)) : ee F74.RowIso.atomEmb (gaH χ c) = (⟨(ee F74.RowIso.atomEmb c).val.image (Zv χ)⟩ : AtomOf (XiVtx B)) := by
  obtain ⟨⟨b, A⟩, rfl⟩ := toLex.surjective c
  cases b
  · change (⟨A.val.image (XiVtx.mk true)⟩ : AtomOf (XiVtx B)) = ⟨(A.val.image (XiVtx.mk false)).image (Zv χ)⟩
    rw [Finset.image_image]; rfl
  · change (⟨(A.val.image (Rx χ)).image (XiVtx.mk false)⟩ : AtomOf (XiVtx B)) = ⟨(A.val.image (XiVtx.mk true)).image (Zv χ)⟩
    rw [Finset.image_image, Finset.image_image]; rfl

theorem fh_ga (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) : ∀ c ∈ FH cs χ ω k H, c.image (gaH χ) ∈ FH cs χ ω k H := by
  intro c hc
  have hcx := (orb_fan (H := H) hM hω hk).1
  have hf := orb_face (H := H) hM hω hk
  unfold FH at hc ⊢
  rw [mem_pullF hcx hf] at hc ⊢
  have h1 := orb_zeta hM hω hk hc
  rw [Finset.image_image] at h1 ⊢
  convert h1 using 2
  funext x
  exact ee_ga x

theorem vert_face {A : AtomOf (CPFVtx B)} (hA : A ∈ (KH cs χ H).biUnion id) : ({A} : Finset (AtomOf (CPFVtx B))) ∈ KH cs χ H := by
  obtain ⟨S, hS, h⟩ := Finset.mem_biUnion.1 hA
  exact (orbitS_isComplex (F16.cpf_isComplex cs χ)).2 S hS _ (Finset.singleton_subset_iff.2 h)

theorem rH_val (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {A : AtomOf (CPFVtx B)} (hA : A ∈ (KH cs χ H).biUnion id) (b : Bool) :
    ((rH χ k H (mkL b A) : rowFix χ H) : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ v ∈ A.val, xiRay χ k ⟨b, v⟩ := by
  have h1 : (({mkL b A} : Finset (Bool ×ₗ AtomOf (CPFVtx B))).image (ee F74.RowIso.atomEmb)) ∈ orbitS (Xi cs χ ω k) (liftXi '' (rowT χ '' H)) := by
    rw [Finset.image_singleton]
    have h2 := (orb_face (H := H) hM hω hk b {A}).2 (vert_face hA)
    rw [Finset.image_singleton] at h2
    exact h2
  refine (rhoE_val (orb_fan hM hω hk) h1 (Finset.mem_singleton_self _)).trans ?_
  change ∑ x ∈ A.val.image (XiVtx.mk b), xiRay χ k x = _
  rw [Finset.sum_image (F74.RowFaces.mk_injective b).injOn]

theorem atom_verts {A : AtomOf (CPFVtx B)} (hA : A ∈ (KH cs χ H).biUnion id) {v : CPFVtx B} (hv : v ∈ A.val) : v ∈ verts (cpf cs χ) := by
  have h1 := (mem_atomsS.1 (atom_val ((mem_orbitS.1 (vert_face hA)).1 (Finset.mem_singleton_self A)))).1
  exact cpf_face_subset_verts cs χ _ h1 hv

theorem turn0 (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {A : AtomOf (CPFVtx B)} (hA : A ∈ (KH cs χ H).biUnion id) :
    rH χ k H (mkL true A) = rotE hM χ H (Real.pi / ((χ.order : ℝ) + 2)) (rH χ k H (mkL false A)) := Subtype.ext (by
  rw [rotE_val, rH_val hM hω hk hA, rH_val hM hω hk hA, map_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [ray_true, zmul_eq])

theorem ra_vert (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {A : AtomOf (CPFVtx B)} (hA : A ∈ (KH cs χ H).biUnion id) :
    RA χ A ∈ (KH cs χ H).biUnion id := by
  have hcx := (orb_fan (H := H) hM hω hk).1
  have hf := orb_face (H := H) hM hω hk
  have h1 : ({mkL true A} : Finset (Bool ×ₗ AtomOf (CPFVtx B))) ∈ FH cs χ ω k H := by
    unfold FH
    rw [mem_pullF hcx hf, Finset.image_singleton]
    have h2 := (hf true {A}).2 (vert_face hA)
    rw [Finset.image_singleton] at h2
    exact h2
  have h3 := fh_ga hM hω hk _ h1
  rw [Finset.image_singleton] at h3
  have h4 : ({RA χ A} : Finset (AtomOf (CPFVtx B))) ∈ KH cs χ H := by
    rw [← hf false, Finset.image_singleton]
    unfold FH at h3
    rw [mem_pullF hcx hf, Finset.image_singleton] at h3
    exact h3
  exact Finset.mem_biUnion.2 ⟨_, h4, Finset.mem_singleton_self _⟩

theorem turn1 (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) {A : AtomOf (CPFVtx B)} (hA : A ∈ (KH cs χ H).biUnion id) :
    rH χ k H (mkL false (RA χ A)) = rotE hM χ H (Real.pi / ((χ.order : ℝ) + 2)) (rH χ k H (mkL true A)) := Subtype.ext (by
  rw [rotE_val, rH_val hM hω hk (ra_vert hM hω hk hA), rH_val hM hω hk hA, map_sum]
  change ∑ v ∈ A.val.image (Rx χ), xiRay χ k ⟨false, v⟩ = _
  rw [Finset.sum_image fun v hv w hw h => rx_vinj hM hω hk (atom_verts hA hv) (atom_verts hA hw) h]
  exact Finset.sum_congr rfl fun v hv => ray_Rx hk (atom_verts hA hv))

end FixProof

theorem unitProof_LINKD : UNIT_LINKD := by
  intro B W _ _ M _ _ cs hM χ
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hM }
  refine ⟨fun D H => flat_eq Q D H, fun ω hω k hk H => ⟨?_, fun A hA b => rH_val hM hω hk (Finset.mem_filter.1 hA).1 b, fun A hA => ?_, fun s hs β => ?_⟩⟩
  · have h1 := (rows_cm Q H).2.2
    unfold dim at h1
    refine ⟨(orbitS (cpf cs χ) (rowT χ '' H)).sup Finset.card, ?_⟩
    have h2 : 2 * ((((orbitS (cpf cs χ) (rowT χ '' H)).sup Finset.card : ℕ) : ℤ) - 1 + 1) = (Module.finrank ℝ (rowFix χ H) : ℤ) := h1
    omega
  · have hA' := (Finset.mem_filter.1 hA).1
    have h1 := ra_vert hM hω hk hA'
    exact ⟨Finset.mem_filter.2 ⟨h1, vert_face h1⟩, (congrArg Subtype.val (turn0 hM hω hk hA')).symm, (congrArg Subtype.val (turn1 hM hω hk hA')).symm⟩
  · have hf : Module.finrank ℝ (rowFix χ H) = s + s := by rw [Module.finrank_eq_card_basis β, Fintype.card_fin]
    have T := orb_copies (H := H) hM hω hk hf
    refine ⟨twoClass (β := β) T, T.face, iso hs T, fun φ z hz => VX_phi hs T φ hz, VX_perfect hs T, fun x z hx hz => ?_⟩
    exact VX_rot (β := β) hs T (ray_injC T) (rotE hM χ H (Real.pi / ((χ.order : ℝ) + 2))) (det_pos_half _ _ _ (rotE_half hM _) (rotE_neg hM _)) (rotE_inj hM _) (gaH χ) (RA χ) (fun _ => rfl) (fun _ => rfl)
      (fun v hv => ra_vert hM hω hk hv) (fun v hv => turn0 hM hω hk hv) (fun v hv => turn1 hM hω hk hv) (fh_ga hM hω hk) hx hz

end LINKC
