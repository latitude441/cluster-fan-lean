/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.K5r
public import Library.Steps.K6c
public import Library.Steps.K6bn
public import Library.Steps.K8n
public import Library.Steps.P1c
public import Library.Steps.P6i3
public import Library.Steps.Lfold
public import Library.Steps.P3fo
public import Library.Steps.L95thmb
public import Library.Steps.P4r21
public import Library.Base013.MainOpt
public import Library.Steps.P3rl
public import Library.Steps.P3ht

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace JOIN3B

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

/-- The action of `g ∈ W` on `V`. -/
noncomputable abbrev ac (cs : CoxeterSystem M W) (g : W) (x : B →₀ ℝ) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs g x

/-- The inner product `(x, y)`, with `(α, α) = 2` for a root `α`. -/
noncomputable abbrev ip (M : CoxeterMatrix B) (x y : B →₀ ℝ) : ℝ := 2 * F16.CoxeterMatrix.geometricForm M x y

/-- `λ_b = Σ_J b_j ω_j - Σ_J' b_i ω_i` (Definition 1.4); `J` is the class of the colour `true`. -/
noncomputable abbrev lam (χ : Bicolouring cs) (b : B →₀ ℝ) : B →₀ ℝ := E1.lamP χ true b

open Classical in
/-- `[S, g] = {(b, g λ_b) : b ∈ S}`. -/
noncomputable def face (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) (g : W) : Finset (CPFVtx B) :=
  S.image fun b => ⟨b, ac cs g (lam χ b)⟩

open Classical in
/-- `CPF(W)` (Definition 1.5): the faces are the `[S, g]`, `S` a cluster face, `g ∈ W`. -/
noncomputable def CPF [Finite W] (χ : Bicolouring cs) : Finset (Finset (CPFVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  ((gammaC χ) ×ˢ (Finset.univ : Finset W)).image fun p => face χ p.1 p.2

open Classical in
/-- `F` on the labels: `F b = b` for `b = -α_j` with `j ∈ J`, and `F b = c_J' b` for the other labels. -/
noncomputable def Fl (χ : Bicolouring cs) (b : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ j, χ.colour j = true ∧ b = -simpleRoot j then b else ac cs (χ.prod false) b

open Classical in
/-- `F` on the vertices: `F(-α_j, y) = (-α_j, y)` for `j ∈ J`, and `F(b, y) = (F b, -y)` for the other labels. -/
noncomputable def Fv (χ : Bicolouring cs) (v : CPFVtx B) : CPFVtx B :=
  if ∃ j, χ.colour j = true ∧ v.root = -simpleRoot j then v else ⟨Fl χ v.root, -v.pt⟩

/-- `K(F, w)`: the orbit complex of `F ∘ w` on `CPF(W)`. -/
noncomputable def K [Finite W] (χ : Bicolouring cs) (w : W) : Finset (Finset (AtomOf (CPFVtx B))) :=
  orbitC (CPF χ) fun v => Fv χ (act cs w v)

/-- `F'` on the vertices: the rule of `F` with the two classes exchanged. -/
noncomputable def Fv' (χ : Bicolouring cs) (v : CPFVtx B) : CPFVtx B := Fv (P1C.swapC χ) v

/-- `R_0 = F' ∘ F`. -/
noncomputable def R0v (χ : Bicolouring cs) (v : CPFVtx B) : CPFVtx B := Fv' χ (Fv χ v)

end Defs

/-- `r_J(w) = (dim Fix(w) + dim Fix(-w) + |J| - |J'| - corr_J(w)) / 2`. -/
noncomputable def rJ (Q : CoxFactor) (w : Q.G) : ℚ :=
  ((RHOP.fixP Q w + RHOP.fixN Q w + RHOP.sizeJ Q Refl.SR - RHOP.sizeJ' Q Refl.SR - RHOP.corrJ Q Refl.SR w : ℤ) : ℚ) / 2

/-- A facet of a complex: a face that lies in no other face. -/
def IsFacet {V : Type} (X : Finset (Finset V)) (A : Finset V) : Prop := A ∈ X ∧ ∀ A' ∈ X, A ⊆ A' → A' = A

/-- Theorem 7.12. -/
def T712 : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    SHL.Shellable (K Q.chi w) ∧ (∀ A, IsFacet (K Q.chi w) A → (A.card : ℚ) = rJ Q w) ∧ IsCM (K Q.chi w)

section Bridges

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

theorem cpf_eq [DecidableEq B] [Finite W] (χ : Bicolouring cs) : CPF χ = cpf cs χ := by
  classical
  have hsq : χ.prod false * χ.prod false = 1 := F39.SxSign.prod_mul_self cs χ false
  have hl : ∀ (g : W) (b : B →₀ ℝ), ac cs g (lam χ b) = ac cs (g * χ.prod false) (xv χ b) := fun g b => by
    unfold ac lam
    rw [F16.Glue.geometricRepresentation_mul_apply, P6I3.unitProof_P6I3]
  ext s
  rw [F16.CpfApi.mem_cpf_iff]
  unfold CPF
  constructor
  · intro hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
    refine ⟨p.1, (Finset.mem_product.1 hp).1, p.2 * χ.prod false, fun v => ?_⟩
    unfold face
    rw [Finset.mem_image]
    simp only [hl]
  · rintro ⟨f, hf, u, h⟩
    let : Fintype W := Fintype.ofFinite W
    refine Finset.mem_image.2 ⟨(f, u * χ.prod false), Finset.mem_product.2 ⟨hf, Finset.mem_univ _⟩, ?_⟩
    ext v
    unfold face
    rw [Finset.mem_image, h v]
    simp only [hl, mul_assoc, hsq, mul_one]

theorem Fv_eq (χ : Bicolouring cs) (v : CPFVtx B) : Fv χ v = P1C.Fpt χ v := by
  classical
  unfold Fv P1C.Fpt
  by_cases h : ∃ j, χ.colour j = true ∧ v.root = -simpleRoot j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; unfold Fl; rw [ite_eq_right h]

theorem Fl_eq (χ : Bicolouring cs) (b : B →₀ ℝ) : Fl χ b = E3A.Flab χ true b := rfl

end Bridges

section BridgesQ

variable (Q : CoxFactor)

local notation "Vx" => verts (cpf Q.cs Q.chi)

theorem F_srx {v : CPFVtx Q.B} (hv : v ∈ Vx) : Fv Q.chi v = SRx Q.chi v := by
  rw [Fv_eq]
  exact (P1C.unitProof_P1C.2 Q.B Q.G Q.M Q.cs Q.irr Q.chi).1 v hv

theorem F'_sx {v : CPFVtx Q.B} (hv : v ∈ Vx) : Fv' Q.chi v = Sx Q.chi v := by
  classical
  have h := (P1C.unitProof_P1C.2 Q.B Q.G Q.M Q.cs Q.irr Q.chi).2 v hv
  have hn : ∀ z : CPFVtx Q.B, P1C.negV (P1C.negV z) = z := fun z => by unfold P1C.negV; simp
  have h2 : P1C.Fpt (P1C.swapC Q.chi) (P1C.negV v) = P1C.negV (P1C.Fpt (P1C.swapC Q.chi) v) := by
    unfold P1C.Fpt P1C.negV
    split_ifs <;> rfl
  unfold Fv'
  rw [Fv_eq, ← hn (P1C.Fpt _ v), ← h2, h, hn]

theorem K_eq (w : Q.G) : K Q.chi w = Kfw Q.cs Q.chi Refl.SR w := by
  unfold K Kfw
  rw [cpf_eq]
  exact F56.Base.orbitC_congr _ (F16.cpf_isComplex Q.cs Q.chi) _ _ fun v hv =>
    F_srx Q (F56.Base.act_mem_verts Q w hv)

end BridgesQ

theorem t712 : T712 := by
  intro Q w
  obtain ⟨h1, h2, h3⟩ := K8N.unitProof_K8N Q Refl.SR w
  rw [K_eq]
  refine ⟨h1, fun A hA => ?_, h3⟩
  have h := h2 A hA.1 hA.2
  unfold RHOP.twoR at h
  unfold rJ
  rw [← h]
  push_cast
  ring

section Blocks

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

/-- `[S, g]` is a face of `K(F, w)`: the union of the orbits of a face of the orbit complex. -/
def InK [Finite W] (χ : Bicolouring cs) (w : W) (S : Finset (B →₀ ℝ)) (g : W) : Prop :=
  S ∈ gammaC χ ∧ ∃ A ∈ K χ w, A.biUnion AtomOf.val = face χ S g

/-- `p` is a generic point fixed by `w`: `(γ, p) ≠ 0` for every root `γ` that is not orthogonal to `Fix(w)`. -/
def Generic (cs : CoxeterSystem M W) (w : W) (p : B →₀ ℝ) : Prop :=
  ac cs w p = p ∧ ∀ γ ∈ roots cs, (∃ y, ac cs w y = y ∧ ip M γ y ≠ 0) → ip M γ p ≠ 0

/-- `[S, g]` is a face of `U_q`: a face of `K(F, w)` written with `g⁻¹ p = q`. -/
def InU [Finite W] (χ : Bicolouring cs) (w : W) (p q : B →₀ ℝ) (S : Finset (B →₀ ℝ)) (g : W) : Prop :=
  InK χ w S g ∧ ac cs g⁻¹ p = q

/-- `N(q) = {γ > 0 : (γ, q) < 0}`. -/
def Nset (cs : CoxeterSystem M W) (q : B →₀ ℝ) : Set (B →₀ ℝ) := {γ | γ ∈ positiveRoots cs ∧ ip M γ q < 0}

/-- `S` is new at `q`: no root of `N(q)` is orthogonal to all the vectors `λ_b`, `b ∈ S`. -/
def New (χ : Bicolouring cs) (q : B →₀ ℝ) (S : Finset (B →₀ ℝ)) : Prop :=
  ∀ γ ∈ Nset cs q, ¬ ∀ b ∈ S, ip M γ (lam χ b) = 0

/-- `k ∈ A_q`: `k ∈ J` and `u_q = g_q⁻¹ w g_q` fixes `ω_k`. -/
def InA (χ : Bicolouring cs) (w gq : W) (k : B) : Prop :=
  χ.colour k = true ∧ ac cs (gq⁻¹ * w * gq) (TWM.fundW M k) = TWM.fundW M k

open Classical in
/-- The labels `-α_k`, `k ∈ A_q`. -/
noncomputable def ALab (χ : Bicolouring cs) (w gq : W) : Finset (B →₀ ℝ) :=
  (Finset.univ.filter fun k => InA χ w gq k).image fun k => -simpleRoot k

open Classical in
/-- The free part of `S`: the labels of `S` that are not fixed negative simple labels. -/
noncomputable def freePart (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  S.filter fun b => ∀ j, χ.colour j = true → b ≠ -simpleRoot j

open Classical in
/-- A free face: a cluster face `S` with `F S = S` that holds no fixed negative simple label. -/
def Free [Finite W] (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) : Prop :=
  S ∈ gammaC χ ∧ S.image (Fl χ) = S ∧ ∀ j, χ.colour j = true → -simpleRoot j ∉ S

/-- The data `(q, u)` of a block: `q` is orthogonal to `α_j` for `j ∈ J`, and `u` is an elliptic element of the
stabiliser of `q`: `Fix(u)` is the orthogonal space of the roots orthogonal to `q`. -/
def BlockData (χ : Bicolouring cs) (q : B →₀ ℝ) (u : W) : Prop :=
  (∀ j, χ.colour j = true → ip M (simpleRoot j) q = 0) ∧ ac cs u q = q ∧
    ∀ y, ac cs u y = y ↔ ∀ γ ∈ roots cs, ip M γ q = 0 → ip M γ y = 0

/-- `[S, g]` is a face of the block of `(q, u)`: `S` is free, `g` is in the stabiliser of `q`, and `S` is realised at `g`:
`u^g λ_b = -λ_(F b)` for `b ∈ S`, `u^g = g⁻¹ u g`. -/
def BlockFace [Finite W] (χ : Bicolouring cs) (q : B →₀ ℝ) (u : W) (S : Finset (B →₀ ℝ)) (g : W) : Prop :=
  Free χ S ∧ ac cs g q = q ∧ ∀ b ∈ S, ac cs (g⁻¹ * u * g) (lam χ b) = -lam χ (Fl χ b)

/-- The nodes `I' = I \ A_q`. -/
def Ip (χ : Bicolouring cs) (w gq : W) : Set B := {i | ¬ InA χ w gq i}

/-- A vector of `V' = span(α_i : i ∈ I')`, read as a vector of `V`. -/
noncomputable def ext {I' : Set B} (x : I' →₀ ℝ) : B →₀ ℝ := Finsupp.mapDomain Subtype.val x

end Blocks

open Classical in
/-- Lemma 7.9. -/
def T79 : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (p : Q.B →₀ ℝ), Generic Q.cs w p →
  ∀ (q : Q.B →₀ ℝ) (gq : Q.G), ac Q.cs gq q = p →
  ∀ (S : Finset (Q.B →₀ ℝ)) (g : Q.G), InU Q.chi w p q S g →
    InU Q.chi w p q (ALab Q.chi w gq ∪ freePart Q.chi S) g ∧
    (New Q.chi q S ↔
      (∀ k, InA Q.chi w gq k → ip Q.M (simpleRoot k) q < 0 → -simpleRoot k ∈ S) ∧
      New Q.chi q (ALab Q.chi w gq ∪ freePart Q.chi S))

open Classical in
/-- Lemma 7.10. -/
def T710 : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (p : Q.B →₀ ℝ), Generic Q.cs w p →
  ∀ (q : Q.B →₀ ℝ) (gq : Q.G), ac Q.cs gq q = p →
  (∃ S g, InU Q.chi w p q S g ∧ New Q.chi q S) →
  ∃ (cs' : CoxeterSystem (F13.restrictMatrix Q.M (Ip Q.chi w gq)) (F13.parabolic Q.cs (Ip Q.chi w gq)))
    (χ' : Bicolouring cs') (q' : Ip Q.chi w gq →₀ ℝ) (u' : F13.parabolic Q.cs (Ip Q.chi w gq))
    (φ : CPFVtx (Ip Q.chi w gq) → CPFVtx Q.B),
    (∀ i, (cs'.simple i : Q.G) = Q.cs.simple i) ∧ (∀ i, χ'.colour i = Q.chi.colour i) ∧
    (∀ i : Ip Q.chi w gq, ip Q.M (simpleRoot i.1) (q - ext q') = 0) ∧ (u' : Q.G) = gq⁻¹ * w * gq ∧
    (∀ h : Q.G, ac Q.cs h q = q ↔ ∃ h' : F13.parabolic Q.cs (Ip Q.chi w gq), (h' : Q.G) = h ∧ ac cs' h' q' = q') ∧
    BlockData χ' q' u' ∧
    Function.Injective φ ∧ (∀ v, (φ v).root = ext v.root) ∧
    Set.BijOn (fun s : Finset (CPFVtx (Ip Q.chi w gq)) => s.image φ)
      {s | ∃ T h', BlockFace χ' q' u' T h' ∧ s = face χ' T h'}
      {s | ∃ S g, InU Q.chi w p q S g ∧ Free Q.chi S ∧ s = face Q.chi S g} ∧
    (∀ b, Fl Q.chi (ext b) = ext (Fl χ' b)) ∧
    ∀ (T : Finset (Ip Q.chi w gq →₀ ℝ)) (h' : F13.parabolic Q.cs (Ip Q.chi w gq)), BlockFace χ' q' u' T h' →
      (face χ' T h').image φ = face Q.chi (T.image ext) (gq * h') ∧
      InU Q.chi w p q (ALab Q.chi w gq ∪ T.image ext) (gq * h') ∧
      (New Q.chi q (ALab Q.chi w gq ∪ T.image ext) ↔ New χ' q' T)

section BlockBridges

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

def c26 (χ : Bicolouring cs) : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem lam_neg (χ : Bicolouring cs) {j : B} (hj : χ.colour j = true) : lam χ (-simpleRoot j) = -TWM.fundW M j := by
  classical
  unfold lam E1.lamP
  rw [Finset.sum_eq_single j]
  · unfold simpleRoot; simp [hj]
  · intro i _ hi
    unfold simpleRoot
    simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- The condition "(stable)": `[S, g]` is stable under `F ∘ w`. -/
theorem stable_iff [Finite W] (χ : Bicolouring cs) (w g : W) (S : Finset (B →₀ ℝ)) :
    (face χ S g).image (fun v => Fv χ (act cs w v)) = face χ S g ↔ K3.IsStable (c26 χ) true w g S := by
  classical
  have hv1 : ∀ b, (∃ j, χ.colour j = true ∧ b = -simpleRoot j) →
      Fv χ (act cs w ⟨b, ac cs g (lam χ b)⟩) = ⟨Fl χ b, ac cs w (ac cs g (lam χ b))⟩ := fun b hb => by
    unfold Fv Fl act; rw [ite_eq_left hb, ite_eq_left hb]
  have hv2 : ∀ b, (¬ ∃ j, χ.colour j = true ∧ b = -simpleRoot j) →
      Fv χ (act cs w ⟨b, ac cs g (lam χ b)⟩) = ⟨Fl χ b, -ac cs w (ac cs g (lam χ b))⟩ := fun b hb => by
    unfold Fv act; rw [ite_eq_right hb]
  have hr : ∀ b, (Fv χ (act cs w ⟨b, ac cs g (lam χ b)⟩)).root = Fl χ b := fun b => by
    by_cases hb : ∃ j, χ.colour j = true ∧ b = -simpleRoot j
    · rw [hv1 b hb]
    · rw [hv2 b hb]
  have hfix : ∀ b, (∃ j, χ.colour j = true ∧ b = -simpleRoot j) → Fl χ b = b := fun b hb => by
    unfold Fl; rw [ite_eq_left hb]
  have hmem : ∀ v, v ∈ face χ S g ↔ ∃ b ∈ S, (⟨b, ac cs g (lam χ b)⟩ : CPFVtx B) = v := fun v => by
    unfold face; exact Finset.mem_image
  constructor
  · intro h
    have h1 : ∀ b ∈ S, Fl χ b ∈ S ∧ (Fv χ (act cs w ⟨b, ac cs g (lam χ b)⟩)).pt = ac cs g (lam χ (Fl χ b)) := by
      intro b hb
      have h2 : Fv χ (act cs w ⟨b, ac cs g (lam χ b)⟩) ∈ face χ S g := by
        rw [← h]; exact Finset.mem_image_of_mem _ ((hmem _).2 ⟨b, hb, rfl⟩)
      obtain ⟨b', hb', he⟩ := (hmem _).1 h2
      have h3 : b' = Fl χ b := by rw [← hr b, ← he]
      rw [← he, ← h3]; exact ⟨hb', rfl⟩
    refine ⟨?_, fun b hb hn => ?_, fun j hj hm => ?_⟩
    · ext b; constructor
      · rintro ⟨a, ha, rfl⟩; exact (h1 a ha).1
      · intro hb
        have h2 : (⟨b, ac cs g (lam χ b)⟩ : CPFVtx B) ∈ (face χ S g).image (fun v => Fv χ (act cs w v)) := by
          rw [h]; exact (hmem _).2 ⟨b, hb, rfl⟩
        obtain ⟨v, hv, he⟩ := Finset.mem_image.1 h2
        obtain ⟨a, ha, rfl⟩ := (hmem _).1 hv
        exact ⟨a, ha, by have := congrArg CPFVtx.root he; rwa [hr] at this⟩
    · have hn' : ¬ ∃ j, χ.colour j = true ∧ b = -simpleRoot j := fun ⟨j, hj, he⟩ => hn j hj he
      have h2 := (h1 b hb).2
      rw [hv2 b hn'] at h2
      exact neg_eq_iff_eq_neg.1 h2
    · have h2 : (Fv χ (act cs w ⟨-simpleRoot j, ac cs g (lam χ (-simpleRoot j))⟩)).pt =
          ac cs g (lam χ (Fl χ (-simpleRoot j))) := (h1 _ hm).2
      rw [hv1 _ ⟨j, hj, rfl⟩, hfix _ ⟨j, hj, rfl⟩, lam_neg χ hj] at h2
      simp only [ac, map_neg, neg_inj] at h2
      exact h2
  · rintro ⟨hS, h1, h2⟩
    have hT : ∀ b ∈ S, Fv χ (act cs w ⟨b, ac cs g (lam χ b)⟩) = ⟨Fl χ b, ac cs g (lam χ (Fl χ b))⟩ := by
      intro b hb
      by_cases hc : ∃ j, χ.colour j = true ∧ b = -simpleRoot j
      · rw [hv1 b hc, hfix b hc]
        obtain ⟨j, hj, rfl⟩ := hc
        rw [lam_neg χ hj]
        simp only [ac, map_neg]
        exact congrArg _ (congrArg _ (h2 j hj hb))
      · rw [hv2 b hc]
        exact congrArg _ (neg_eq_iff_eq_neg.2 (h1 b hb fun j hj he => hc ⟨j, hj, he⟩))
    ext v
    rw [Finset.mem_image, hmem]
    constructor
    · rintro ⟨v', hv', rfl⟩
      obtain ⟨b, hb, rfl⟩ := (hmem _).1 hv'
      refine ⟨Fl χ b, ?_, (hT b hb).symm⟩
      have : Fl χ b ∈ E3A.Flab χ true '' (S : Set (B →₀ ℝ)) := ⟨b, hb, rfl⟩
      exact Finset.mem_coe.1 (hS ▸ this)
    · rintro ⟨b, hb, rfl⟩
      have : b ∈ E3A.Flab χ true '' (S : Set (B →₀ ℝ)) := by
        have h3 := Finset.mem_coe.2 hb
        exact hS.symm ▸ h3
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨_, (hmem _).2 ⟨a, ha, rfl⟩, hT a ha⟩

theorem face_mem [Finite W] (χ : Bicolouring cs) {S : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) (g : W) :
    face χ S g ∈ CPF χ := by
  classical
  let : Fintype W := Fintype.ofFinite W
  unfold CPF
  exact Finset.mem_image.2 ⟨(S, g), Finset.mem_product.2 ⟨hS, Finset.mem_univ _⟩, rfl⟩

theorem inK_iff [DecidableEq B] [Finite W] (χ : Bicolouring cs) (w g : W) (S : Finset (B →₀ ℝ)) :
    InK χ w S g ↔ S ∈ gammaC χ ∧ K3.IsStable (c26 χ) true w g S := by
  classical
  unfold InK
  refine and_congr_right fun hS => ?_
  rw [← stable_iff]
  have hC : IsComplex (CPF χ) := by rw [cpf_eq]; exact F16.cpf_isComplex cs χ
  have h := (F16.orbitC_faces (CPF χ) (fun v => Fv χ (act cs w v)) hC).1
  constructor
  · rintro ⟨A, hA, he⟩
    have h1 : face χ S g ∈ (K χ w).image (fun A => A.biUnion AtomOf.val) := Finset.mem_image.2 ⟨A, hA, he⟩
    unfold K at h1
    rw [h] at h1
    exact (Finset.mem_filter.1 h1).2
  · intro h1
    have h2 : face χ S g ∈ (CPF χ).filter (fun s => s.image (fun v => Fv χ (act cs w v)) = s) :=
      Finset.mem_filter.2 ⟨face_mem χ hS g, h1⟩
    rw [← h] at h2
    obtain ⟨A, hA, he⟩ := Finset.mem_image.1 h2
    exact ⟨A, hA, he⟩

theorem new_iff (χ : Bicolouring cs) (q : B →₀ ℝ) (S : Finset (B →₀ ℝ)) :
    New χ q S ↔ ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS (c26 χ) true S := by
  refine forall₂_congr fun γ hγ => not_congr ⟨fun h => ⟨hγ.1.1, h⟩, fun h => h.2⟩

theorem k3w [Finite W] (hirr : IsIrreducible M) (χ : Bicolouring cs) {w : W} {p q : B →₀ ℝ} (hp : Generic cs w p) {gq h : W}
    (hgq : ac cs gq q = p) (hh : ac cs h q = q) (S : Finset (B →₀ ℝ)) :
    (S ∈ gammaC χ ∧ K3.IsStable (c26 χ) true w (gq * h) S) ↔
      ∃ A' T : Finset (B →₀ ℝ), (∀ a ∈ A', ∃ k, InA χ w gq k ∧ a = -simpleRoot k) ∧ T ∈ gammaC χ ∧
        K3.IsStable (c26 χ) true w (gq * h) T ∧ (∀ j, χ.colour j = true → -simpleRoot j ∉ T) ∧ ∀ b, b ∈ S ↔ b ∈ A' ∨ b ∈ T := by
  have hx : ∃ x : W, F26.CoxeterSystem.geometricRepresentation cs x p = q := ⟨gq⁻¹, by
    rw [← hgq]; change ac cs gq⁻¹ (ac cs gq q) = q
    unfold ac; rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]⟩
  have h3 := (K3.unitProof_K3 B W M cs hirr (Fintype.card_pos_iff.2 hirr.1) (c26 χ) true w p hp.1 hp.2 q hx gq hgq h hh).2.1 S
  refine h3.trans (exists₂_congr fun A' T => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h b => by rw [h, Finset.mem_union], fun h => ?_⟩)
  ext b; rw [Finset.mem_union]; exact h b

theorem k5w [Finite W] (hirr : IsIrreducible M) (χ : Bicolouring cs) {w : W} {p q : B →₀ ℝ} (hp : Generic cs w p) {gq h : W}
    (hgq : ac cs gq q = p) (hh : ac cs h q = q) {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ)
    (hs : K3.IsStable (c26 χ) true w (gq * h) T) (hf : ∀ j, χ.colour j = true → -simpleRoot j ∉ T) (A' : Finset B)
    (hA : ∀ k ∈ A', InA χ w gq k) (X Y : Finset (B →₀ ℝ)) (hX : ∀ b, b ∈ X ↔ (∃ k ∈ A', -simpleRoot k = b) ∨ b ∈ T)
    (hY : ∀ b, b ∈ Y ↔ (∃ k, InA χ w gq k ∧ -simpleRoot k = b) ∨ b ∈ T) :
    New χ q X ↔ (∀ k, InA χ w gq k → ip M (simpleRoot k) q < 0 → k ∈ A') ∧ New χ q Y := by
  classical
  have hx : ∃ x : W, F26.CoxeterSystem.geometricRepresentation cs x p = q := ⟨gq⁻¹, by
    rw [← hgq]; change ac cs gq⁻¹ (ac cs gq q) = q
    unfold ac; rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]⟩
  have hAq : ∀ k, k ∈ Finset.univ.filter (fun k => InA χ w gq k) ↔ K5.InAq cs (c26 χ) true w gq k := fun k => by
    rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ k)
  have h5 := K5P.unit_of_K3 K3.unitProof_K3 B W M cs hirr (Fintype.card_pos_iff.2 hirr.1) (c26 χ) true w p hp.1 hp.2 q hx gq
    hgq h hh T hT hs hf A' _ hA hAq
  rw [new_iff, new_iff]
  have e1 : X = K5.negLab A' ∪ T := by
    ext b; rw [Finset.mem_union, K5PAux.mem_negLab]; exact hX b
  have e2 : Y = K5.negLab (Finset.univ.filter (fun k => InA χ w gq k)) ∪ T := by
    ext b; rw [Finset.mem_union, K5PAux.mem_negLab, hY]
    exact or_congr_left ⟨fun ⟨k, hk, he⟩ => ⟨k, (hAq k).2 hk, he⟩, fun ⟨k, hk, he⟩ => ⟨k, (hAq k).1 hk, he⟩⟩
  rw [e1, e2]
  convert h5 <;> first | exact Iff.rfl | rfl

end BlockBridges

theorem mem_ALab {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (w gq : W) (b : B →₀ ℝ) : b ∈ ALab χ w gq ↔ ∃ k, InA χ w gq k ∧ -simpleRoot k = b := by
  classical
  unfold ALab
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_freePart {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (S : Finset (B →₀ ℝ)) (b : B →₀ ℝ) :
    b ∈ freePart χ S ↔ b ∈ S ∧ ∀ j, χ.colour j = true → b ≠ -simpleRoot j := by
  classical
  unfold freePart
  rw [Finset.mem_filter]

theorem gq_h {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {p q : B →₀ ℝ} {gq g : W}
    (hgq : F16.CoxeterSystem.geometricRepresentation cs gq q = p) :
    F16.CoxeterSystem.geometricRepresentation cs g⁻¹ p = q ↔
      F16.CoxeterSystem.geometricRepresentation cs (gq⁻¹ * g) q = q := by
  have hmul := fun (a b : W) x => F16.Glue.geometricRepresentation_mul_apply cs a b x
  have hone := fun x => F16.Glue.geometricRepresentation_one_apply cs x
  constructor
  · intro h
    have h1 : F16.CoxeterSystem.geometricRepresentation cs g q = p := by rw [← h, ← hmul, mul_inv_cancel, hone]
    rw [hmul, h1, ← hgq, ← hmul, inv_mul_cancel, hone]
  · intro h
    have h1 : F16.CoxeterSystem.geometricRepresentation cs g q = p := by
      rw [← hgq]; conv_rhs => rw [← h, ← hmul, mul_inv_cancel_left]
    rw [← h1, ← hmul, inv_mul_cancel, hone]

theorem t79 : T79 := by
  classical
  intro Q w p hp q gq hgq S g hS
  obtain ⟨hS1, hg⟩ := hS
  have hSs := (inK_iff _ _ _ _).1 hS1
  -- `g = g_q h` with `h` in the stabiliser of `q`
  have hhq := (gq_h hgq).1 hg
  have hgh : gq * (gq⁻¹ * g) = g := mul_inv_cancel_left _ _
  rw [← hgh] at hSs
  obtain ⟨A', T, hA', hTg, hTs, hTf, hSm⟩ := (k3w Q.irr Q.chi hp hgq hhq S).1 hSs
  have hfT : ∀ b, b ∈ freePart Q.chi S ↔ b ∈ T := fun b => by
    rw [mem_freePart, hSm]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · obtain ⟨k, hk, rfl⟩ := hA' b h1
        exact absurd rfl (h2 k hk.1)
      · exact h1
    · intro h1
      exact ⟨Or.inr h1, fun j hj he => hTf j hj (he ▸ h1)⟩
  have hYm : ∀ b, b ∈ ALab Q.chi w gq ∪ freePart Q.chi S ↔ (∃ k, InA Q.chi w gq k ∧ -simpleRoot k = b) ∨ b ∈ T := fun b => by
    rw [Finset.mem_union, mem_ALab, hfT]
  refine ⟨⟨(inK_iff _ _ _ _).2 ?_, hg⟩, ?_⟩
  · rw [← hgh]
    refine (k3w Q.irr Q.chi hp hgq hhq _).2 ⟨ALab Q.chi w gq, T, fun a ha => ?_, hTg, hTs, hTf, fun b => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := (mem_ALab _ _ _ _).1 ha; exact ⟨k, hk, rfl⟩
    · rw [hYm, mem_ALab]
  · rw [k5w Q.irr Q.chi hp hgq hhq hTg hTs hTf (Finset.univ.filter fun k => -simpleRoot k ∈ A') (fun k hk => ?_) S _ (fun b => ?_) hYm]
    · refine and_congr_left fun _ => forall₂_congr fun k hk => forall_congr' fun _ => ?_
      rw [Finset.mem_filter, hSm]
      exact ⟨fun h => Or.inl h.2, fun h => ⟨Finset.mem_univ _, h.resolve_right (hTf k hk.1)⟩⟩
    · obtain ⟨k', hk', he⟩ := hA' _ (Finset.mem_filter.1 hk).2
      rw [show k = k' from Finsupp.single_left_injective one_ne_zero (neg_inj.1 he)]; exact hk'
    · rw [hSm]
      refine or_congr_left ⟨fun h => ?_, fun ⟨k, hk, he⟩ => he ▸ (Finset.mem_filter.1 hk).2⟩
      obtain ⟨k, _, rfl⟩ := hA' b h
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

section Ten

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

theorem free_iff [Finite W] (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) : Free χ S ↔ R0.IsFree (c26 χ) true S := by
  classical
  have h : S.image (Fl χ) = S ↔ E3A.Flab χ true '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) := by
    rw [← Finset.coe_inj, Finset.coe_image]; exact Iff.rfl
  unfold Free R0.IsFree
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h.1 (by convert h2), h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by convert h.2 h2, h3⟩

theorem block_iff [Finite W] (χ : Bicolouring cs) (q : B →₀ ℝ) (u : W) (S : Finset (B →₀ ℝ)) (g : W) :
    BlockFace χ q u S g ↔ K6B.IsBlockFace (c26 χ) true q u (S, g) := by
  unfold BlockFace K6B.IsBlockFace
  rw [free_iff]
  exact Iff.rfl

variable (χ : Bicolouring cs) (w gq : W)

omit [Fintype B] in
/-- The projection of `q` to `V'` exists. -/
theorem proj_ex [Finite W] [iF : Fintype (Ip χ w gq)] (cs' : CoxeterSystem (F13.restrictMatrix M (Ip χ w gq)) (F13.parabolic cs (Ip χ w gq)))
    (q : B →₀ ℝ) : ∃ q' : Ip χ w gq →₀ ℝ, ∀ i : Ip χ w gq, ip M (simpleRoot i.1) (q - ext q') = 0 := by
  classical
  refine ⟨∑ k, (E1.formP M (simpleRoot k.1) q) • TWM.fundW (F13.restrictMatrix M (Ip χ w gq)) k, fun i => ?_⟩
  have h1 := K6BPAux.form_emb16 (P := fun x => x ∈ Ip χ w gq) (M := M) (M2 := F13.restrictMatrix M (Ip χ w gq)) (fun _ _ => rfl) i
    (∑ k, (E1.formP M (simpleRoot k.1) q) • TWM.fundW (F13.restrictMatrix M (Ip χ w gq)) k)
  change E1.formP M _ (q - K6B.emb _) = 0
  rw [K6BPAux.fsub, h1, K6BPAux.fsum, Finset.sum_eq_single i]
  · rw [K6BPAux.fsmul, HXE1Aux.fsymm (M := F13.restrictMatrix M (Ip χ w gq)), HXE1Aux.weight_pair cs']
    unfold simpleRoot
    rw [Finsupp.single_eq_same, mul_one, sub_self]
  · intro k _ hk
    rw [K6BPAux.fsmul, HXE1Aux.fsymm (M := F13.restrictMatrix M (Ip χ w gq)), HXE1Aux.weight_pair cs']
    unfold simpleRoot
    rw [Finsupp.single_eq_of_ne hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

set_option maxHeartbeats 400000 in

theorem k6w [Finite W] (hirr : IsIrreducible M) [iF : Fintype (Ip χ w gq)] {p q : B →₀ ℝ} (hp : Generic cs w p) (hgq : ac cs gq q = p)
    (hnew : ∃ h : W, ac cs h q = q ∧ ∃ S ∈ gammaC χ, K3.IsStable (c26 χ) true w (gq * h) S ∧ New χ q S)
    (cs' : CoxeterSystem (F13.restrictMatrix M (Ip χ w gq)) (F13.parabolic cs (Ip χ w gq)))
    (hs : ∀ i, (cs'.simple i : W) = cs.simple i) (χ' : Bicolouring cs') (hχ : ∀ i, χ'.colour i = χ.colour i)
    (q' : Ip χ w gq →₀ ℝ) (hq' : ∀ i : Ip χ w gq, ip M (simpleRoot i.1) (q - ext q') = 0)
    (u' : F13.parabolic cs (Ip χ w gq)) (hu : (u' : W) = gq⁻¹ * w * gq) :
    (∀ h : W, ac cs h q = q → ∀ S ∈ gammaC χ, K3.IsStable (c26 χ) true w (gq * h) S → (∀ j, χ.colour j = true → -simpleRoot j ∉ S) →
      ∃ T : Finset (Ip χ w gq →₀ ℝ), (∀ b, b ∈ S ↔ ∃ a ∈ T, ext a = b) ∧
        ∃ h' : F13.parabolic cs (Ip χ w gq), (h' : W) = h ∧ BlockFace χ' q' u' T h') ∧
    (∀ (T : Finset (Ip χ w gq →₀ ℝ)) (h' : F13.parabolic cs (Ip χ w gq)), BlockFace χ' q' u' T h' →
      ac cs (h' : W) q = q ∧ ∀ S : Finset (B →₀ ℝ), (∀ b, b ∈ S ↔ ∃ a ∈ T, ext a = b) → S ∈ gammaC χ ∧
        K3.IsStable (c26 χ) true w (gq * h') S ∧ ∀ j, χ.colour j = true → -simpleRoot j ∉ S) ∧
    (∀ (T : Finset (Ip χ w gq →₀ ℝ)) (h' : F13.parabolic cs (Ip χ w gq)), BlockFace χ' q' u' T h' →
      ∀ Y : Finset (B →₀ ℝ), (∀ b, b ∈ Y ↔ (∃ k, InA χ w gq k ∧ -simpleRoot k = b) ∨ ∃ a ∈ T, ext a = b) →
        (New χ q Y ↔ New χ' q' T)) := by
  classical
  have hx : ∃ x : W, F26.CoxeterSystem.geometricRepresentation cs x p = q := ⟨gq⁻¹, by
    rw [← hgq]; change ac cs gq⁻¹ (ac cs gq q) = q
    unfold ac; rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]⟩
  have hn : ∃ h : W, F26.CoxeterSystem.geometricRepresentation cs h q = q ∧ ∃ S ∈ F16.gammaC (F26.Glue.toF16 (c26 χ)),
      K6B.IsStable (c26 χ) true w (gq * h) S ∧ ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS (c26 χ) true S := by
    obtain ⟨h, h1, S, h2, h3, h4⟩ := hnew
    exact ⟨h, h1, S, h2, h3, (new_iff χ q S).1 h4⟩
  have h6 := K6B.unitProof_K6B B W M cs hirr (Fintype.card_pos_iff.2 hirr.1) (c26 χ) true w p hp.1 hp.2 q hx gq hgq hn (ext q')
    (fun k hk => K6BPAux.emb_apply_not (P := fun x => x ∈ Ip χ w gq) q' k (fun h => h hk)) (fun i hi => hq' ⟨i, hi⟩)
    (F13.parabolic cs (Ip χ w gq)) (F13.restrictMatrix M (Ip χ w gq)) cs' (fun _ _ => rfl) (F13.parabolic cs (Ip χ w gq)).subtype
    Subtype.val_injective hs (c26 χ') hχ q' rfl u' hu
  have hblk := fun T h' => block_iff χ' q' u' T h'
  have hnw := fun T => new_iff χ' q' T
  obtain rfl : iF = Subtype.fintype (fun i : B => ¬ K6B.InAq cs (c26 χ) true w gq i) := Subsingleton.elim _ _
  obtain ⟨h1, h2, _, _, h5⟩ := h6
  refine ⟨fun h hh S hS hst hf => ?_, fun T h' hB => ?_, fun T h' hB Y hY => ?_⟩
  · obtain ⟨T, hT, h', hh', hb⟩ := h1 h hh S hS hst hf
    refine ⟨T, fun b => ?_, h', hh', (hblk _ _).2 hb⟩
    rw [hT]; exact Finset.mem_image
  · obtain ⟨h3, h4⟩ := h2 T h' ((hblk _ _).1 hB)
    refine ⟨h3, fun S hS => ?_⟩
    have : S = T.image K6B.emb := by ext b; rw [hS]; exact Finset.mem_image.symm
    rw [this]; exact h4
  · have h3 := h5 T h' ((hblk _ _).1 hB)
    rw [new_iff χ, hnw]
    have : Y = K6B.AqLabels cs (c26 χ) true w gq ∪ T.image K6B.emb := by
      ext b; rw [hY, Finset.mem_union]
      refine or_congr ?_ Finset.mem_image.symm
      unfold K6B.AqLabels
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    rw [this]; exact h3

/-- Lemma 7.10, its data: -/
theorem k6a [Finite W] (hirr : IsIrreducible M) [Fintype (Ip χ w gq)] {p q : B →₀ ℝ} (hp : Generic cs w p) (hgq : ac cs gq q = p)
    (hnew : ∃ h : W, ac cs h q = q ∧ ∃ S ∈ gammaC χ, K3.IsStable (c26 χ) true w (gq * h) S ∧ New χ q S)
    (cs' : CoxeterSystem (F13.restrictMatrix M (Ip χ w gq)) (F13.parabolic cs (Ip χ w gq)))
    (hs : ∀ i, (cs'.simple i : W) = cs.simple i) (χ' : Bicolouring cs') (hχ : ∀ i, χ'.colour i = χ.colour i)
    (q' : Ip χ w gq →₀ ℝ) (hq' : ∀ i : Ip χ w gq, ip M (simpleRoot i.1) (q - ext q') = 0) :
    ∃ u' : F13.parabolic cs (Ip χ w gq), (u' : W) = gq⁻¹ * w * gq ∧
      (∀ h : W, ac cs h q = q ↔ ∃ h' : F13.parabolic cs (Ip χ w gq), (h' : W) = h ∧ ac cs' h' q' = q') ∧ BlockData χ' q' u' := by
  classical
  have hx : ∃ x : W, F26.CoxeterSystem.geometricRepresentation cs x p = q := ⟨gq⁻¹, by
    rw [← hgq]; change ac cs gq⁻¹ (ac cs gq q) = q
    unfold ac; rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]⟩
  have hn : ∃ h : W, F26.CoxeterSystem.geometricRepresentation cs h q = q ∧ ∃ S ∈ F16.gammaC (F26.Glue.toF16 (c26 χ)),
      K6A.IsStable (c26 χ) true w (gq * h) S ∧ ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS (c26 χ) true S := by
    obtain ⟨h, h1, S, h2, h3, h4⟩ := hnew
    exact ⟨h, h1, S, h2, h3, (new_iff χ q S).1 h4⟩
  obtain ⟨_, h2, h3, h4⟩ := K6C.unitProof_K6C B W M cs hirr (Fintype.card_pos_iff.2 hirr.1) (c26 χ) true w p hp.1 hp.2 q hx gq hgq hn
    (ext q') (fun k hk => K6BPAux.emb_apply_not (P := fun x => x ∈ Ip χ w gq) q' k (fun h => h hk)) (fun i hi => hq' ⟨i, hi⟩)
  have hpar : K6A.Wpar cs (c26 χ) true w gq = F13.parabolic cs (Ip χ w gq) := by
    unfold K6A.Wpar F13.parabolic
    congr 1
    rw [Set.image_eq_range]
    rfl
  have hrep : ∀ (h' : F13.parabolic cs (Ip χ w gq)) (x : Ip χ w gq →₀ ℝ), ac cs (h' : W) (ext x) = ext (ac cs' h' x) := fun h' x =>
    K6BPAux.rep_emb (P := fun x => x ∈ Ip χ w gq) cs cs' (fun _ _ => rfl) (F13.parabolic cs (Ip χ w gq)).subtype hs h' x
  have hinj : ∀ x y : Ip χ w gq →₀ ℝ, ext x = ext y → x = y := fun x y h => K6BPAux.emb_injective (P := fun x => x ∈ Ip χ w gq) h
  have hfe : ∀ (x y : Ip χ w gq →₀ ℝ), E1.formP M (ext x) (ext y) = E1.formP (F13.restrictMatrix M (Ip χ w gq)) x y := fun x y =>
    K6BPAux.form_emb_left (P := fun x => x ∈ Ip χ w gq) (M := M) (M2 := F13.restrictMatrix M (Ip χ w gq)) (fun _ _ => rfl) (ext y) y
      (fun i => K6BPAux.form_emb (P := fun x => x ∈ Ip χ w gq) (M := M) (M2 := F13.restrictMatrix M (Ip χ w gq)) (fun _ _ => rfl) i y) x
  have hsimp : ∀ i : Ip χ w gq, (simpleRoot i.1 : B →₀ ℝ) = ext (simpleRoot i) := fun i =>
    (K6BPAux.emb_simple16 (P := fun x => x ∈ Ip χ w gq) i).symm
  rw [hpar] at h3
  refine ⟨⟨gq⁻¹ * w * gq, h3.1⟩, rfl, fun h => ?_, fun j hj => ?_, ?_, fun y => ?_⟩
  · rw [show ac cs h q = q ↔ _ from h2 h, hpar]
    constructor
    · rintro ⟨h5, h6⟩
      exact ⟨⟨h, h5⟩, rfl, hinj _ _ ((hrep ⟨h, h5⟩ q').symm.trans h6)⟩
    · rintro ⟨h', rfl, h6⟩
      exact ⟨h'.2, (hrep h' q').trans (congrArg ext h6)⟩
  · have h5 := h4 j.1 ((hχ j).symm.trans hj) j.2
    change E1.formP _ _ _ = 0
    rw [← hfe, ← hsimp]; exact h5
  · exact hinj _ _ ((hrep ⟨_, h3.1⟩ q').symm.trans h3.2.1)
  · have h5 := h3.2.2 (ext y) (fun k hk => K6BPAux.emb_apply_not (P := fun x => x ∈ Ip χ w gq) y k (fun h => h hk))
    have h6 : ac cs' ⟨gq⁻¹ * w * gq, h3.1⟩ y = y ↔ ac cs (gq⁻¹ * w * gq) (ext y) = ext y := by
      rw [show ac cs (gq⁻¹ * w * gq) (ext y) = ext (ac cs' ⟨gq⁻¹ * w * gq, h3.1⟩ y) from hrep ⟨_, h3.1⟩ y]
      exact ⟨fun h => congrArg ext h, fun h => hinj _ _ h⟩
    rw [h6]
    refine Iff.trans h5 ⟨fun h γ hγ h7 => ?_, fun h γ hγ h7 h8 => ?_⟩
    · have h9 := h (ext γ) (K6BPAux.emb_root (P := fun x => x ∈ Ip χ w gq) cs cs' (fun _ _ => rfl)
        (F13.parabolic cs (Ip χ w gq)).subtype hs hγ) (fun k hk => K6BPAux.emb_apply_not (P := fun x => x ∈ Ip χ w gq) γ k (fun h => h hk))
      rw [hfe, hfe] at h9
      exact h9 h7
    · obtain ⟨γ2, hγ2, rfl⟩ := K6BP.sfroots B W _ M (fun x => x ∈ Ip χ w gq) (F13.restrictMatrix M (Ip χ w gq)) cs cs' (fun _ _ => rfl)
        (F13.parabolic cs (Ip χ w gq)).subtype hs (c26 χ) (c26 χ') hχ γ hγ (fun k hk => h7 k (not_not.1 hk))
      have h9 := h γ2 hγ2
      rw [show K6B.emb γ2 = ext γ2 from rfl, hfe] at h8 ⊢
      exact h9 h8

end Ten

theorem t710 : T710 := by
  classical
  intro Q w p hp q gq hgq ⟨S0, g0, ⟨hS0, hg0⟩, hN0⟩
  have hS0' := (inK_iff _ _ _ _).1 hS0
  have hnew : ∃ h : Q.G, ac Q.cs h q = q ∧ ∃ S ∈ gammaC Q.chi, K3.IsStable (c26 Q.chi) true w (gq * h) S ∧ New Q.chi q S :=
    ⟨gq⁻¹ * g0, (gq_h hgq).1 hg0, S0, hS0'.1, by rw [mul_inv_cancel_left]; exact hS0'.2, hN0⟩
  obtain ⟨cs', hs, _⟩ := F13.parabolicCoxeter_fact Q.cs (Ip Q.chi w gq)
  obtain ⟨χ', hχ⟩ : ∃ χ' : Bicolouring cs', ∀ i, χ'.colour i = Q.chi.colour i := ⟨⟨fun i => Q.chi.colour i, fun i j hij => by
    have h1 := Q.chi.comm i.1 j.1 hij
    apply Subtype.ext
    have h2 := h1.eq
    rw [← hs, ← hs] at h2
    exact h2⟩, fun _ => rfl⟩
  obtain ⟨q', hq'⟩ := proj_ex Q.chi w gq cs' q
  obtain ⟨u', hu, hst, hBD⟩ := k6a Q.chi w gq Q.irr hp hgq hnew cs' hs χ' hχ q' hq'
  obtain ⟨h1, h2, h3⟩ := k6w Q.chi w gq Q.irr hp hgq hnew cs' hs χ' hχ q' hq' u' hu
  have hinj : ∀ x y : Ip Q.chi w gq →₀ ℝ, ext x = ext y → x = y := fun x y h => K6BPAux.emb_injective (P := fun x => x ∈ Ip Q.chi w gq) h
  have hmul : ∀ (a b : Q.G) x, ac Q.cs (a * b) x = ac Q.cs a (ac Q.cs b x) := fun a b x =>
    F16.Glue.geometricRepresentation_mul_apply Q.cs a b x
  have hone : ∀ x, ac Q.cs 1 x = x := fun x => F16.Glue.geometricRepresentation_one_apply Q.cs x
  have hacinj : ∀ (a : Q.G) x y, ac Q.cs a x = ac Q.cs a y → x = y := fun a x y h => by
    rw [← hone x, ← inv_mul_cancel a, hmul, h, ← hmul, inv_mul_cancel, hone]
  obtain ⟨φ, hφ⟩ : ∃ φ : CPFVtx (Ip Q.chi w gq) → CPFVtx Q.B, ∀ v, φ v = ⟨ext v.root, ac Q.cs gq (ext v.pt +
    (lam Q.chi (ext v.root) - ext (lam χ' v.root)))⟩ := ⟨_, fun _ => rfl⟩
  have hφface : ∀ (T : Finset (Ip Q.chi w gq →₀ ℝ)) (h' : F13.parabolic Q.cs (Ip Q.chi w gq)) (S : Finset (Q.B →₀ ℝ)),
      (∀ b, b ∈ S ↔ ∃ a ∈ T, ext a = b) → (face χ' T h').image φ = face Q.chi S (gq * h') := fun T h' S hS => by
    have hpt : ∀ b, φ ⟨b, ac cs' h' (lam χ' b)⟩ = ⟨ext b, ac Q.cs (gq * h') (lam Q.chi (ext b))⟩ := fun b => by
      rw [hφ, hmul]
      refine congrArg _ (congrArg _ ?_)
      exact (K6BPAux.rep_lam (P := fun x => x ∈ Ip Q.chi w gq) (fun _ _ => rfl) (F13.parabolic Q.cs (Ip Q.chi w gq)).subtype hs
        (c26 Q.chi) (c26 χ') true hχ h' b).symm
    ext v
    unfold face
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨ext b, (hS _).2 ⟨b, hb, rfl⟩, (hpt b).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (hS _).1 hb
      exact ⟨_, ⟨a, ha, rfl⟩, hpt a⟩
  have hφinj : Function.Injective φ := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    rw [hφ, hφ] at h
    have h4 : a = b := hinj _ _ (congrArg CPFVtx.root h)
    subst h4
    have h5 := hacinj _ _ _ (congrArg CPFVtx.pt h)
    have h6 : x = y := hinj _ _ (add_right_cancel h5)
    rw [h6]
  have himg : ∀ (T : Finset (Ip Q.chi w gq →₀ ℝ)) (b : Q.B →₀ ℝ), b ∈ T.image ext ↔ ∃ a ∈ T, ext a = b := fun T b => Finset.mem_image
  -- a face of the block gives a face of `U_q`
  have hstq : ∀ h : Q.G, ac Q.cs h q = q → ac Q.cs (gq * h)⁻¹ p = q := fun h hh => by
    rw [gq_h hgq, inv_mul_cancel_left]; exact hh
  refine ⟨cs', χ', q', u', φ, hs, hχ, hq', hu, hst, hBD, hφinj, fun v => by rw [hφ], ⟨?_, ?_, ?_⟩, fun b => ?_, fun T h' hB => ⟨?_, ⟨?_, ?_⟩, ?_⟩⟩
  · rintro s ⟨T, h', hB, rfl⟩
    obtain ⟨h4, h5⟩ := h2 T h' hB
    obtain ⟨h6, h7, h8⟩ := h5 (T.image ext) (himg T)
    refine ⟨T.image ext, gq * h', ⟨(inK_iff _ _ _ _).2 ⟨h6, h7⟩, hstq _ h4⟩, ?_, hφface T h' _ (himg T)⟩
    exact (free_iff _ _).2 ⟨h6, h7.1, h8⟩
  · intro s _ t _ h
    exact Finset.image_injective hφinj h
  · rintro s ⟨S, g, ⟨hS, hg⟩, hf, rfl⟩
    have h4 := (inK_iff _ _ _ _).1 hS
    obtain ⟨T, hT, h', hh', hB⟩ := h1 (gq⁻¹ * g) ((gq_h hgq).1 hg) S h4.1 (by rw [mul_inv_cancel_left]; exact h4.2) hf.2.2
    refine ⟨face χ' T h', ⟨T, h', hB, rfl⟩, ?_⟩
    change (face χ' T h').image φ = _
    rw [hφface T h' S hT, hh', mul_inv_cancel_left]
  · exact K6BPAux.Flab_emb (P := fun x => x ∈ Ip Q.chi w gq) (fun _ _ => rfl) (c26 Q.chi) (c26 χ') true hχ
      (fun k hk => (not_not.1 hk).1) b
  · exact hφface T h' _ (himg T)
  · obtain ⟨h4, h5⟩ := h2 T h' hB
    obtain ⟨h6, h7, h8⟩ := h5 (T.image ext) (himg T)
    refine (inK_iff _ _ _ _).2 ((k3w Q.irr Q.chi hp hgq h4 _).2 ⟨ALab Q.chi w gq, T.image ext, fun a ha => ?_, h6, h7, h8, fun b => Finset.mem_union⟩)
    obtain ⟨k, hk, rfl⟩ := (mem_ALab _ _ _ _).1 ha; exact ⟨k, hk, rfl⟩
  · exact hstq _ (h2 T h' hB).1
  · exact h3 T h' hB _ fun b => by rw [Finset.mem_union, mem_ALab, himg]

/-- The orbit complex of `R_0^k ∘ w` on `CPF(W)`. -/
noncomputable def Rrow (Q : CoxFactor) (k : ℕ) (w : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  orbitC (CPF Q.chi) fun v => (R0v Q.chi)^[k] (act Q.cs w v)

/-- `dim Fix(w)`. -/
noncomputable def dFix (Q : CoxFactor) (w : Q.G) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id))

/-- `dim Fix(-w)`. -/
noncomputable def dFixN (Q : CoxFactor) (w : Q.G) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w + LinearMap.id))

/-- `X` is pure: all its facets have `dim X + 1` vertices. -/
def Pure {V : Type} (X : Finset (Finset V)) : Prop := ∀ A, IsFacet X A → (A.card : ℤ) = dim X + 1

/-- Corollary 9.13; `h` is the order of a Coxeter element.

Source. A partial answer to the fan paper, Question 13.4: the orbit complexes of R^k o w for a real number exp(2 pi i k/(h+2)). It is not a numbered result of the print.

Hand proof. The composite F' o F of the two reflection maps is the rotation R on the vertices, and R^(h+2) = 1.
(a) The orbit complex of w is shellable, with facets of dim Fix(w) atoms (`unitProof_P3T95`). A shellable complex in the sense used here has all facets of the same size, so it is pure.
(b) Let h be even. The orbit complex of R^((h+2)/2) o w is shellable, with facets of dim Fix(-w) atoms (`unitProof_LFOLD`, first part), so it is pure. A shellable complex is Cohen-Macaulay over Z.
Now let exp(2 pi i k/(h+2)) be real. Then h + 2 divides 2k. Write 2k = c (h + 2). If c is even, then k is a multiple of h + 2 and R^k o w = w, which is case (a). If c is odd, then h is even and k is (h+2)/2 plus a multiple of h + 2, which is case (b).
For an integer k = m - n the map T with R^n T = R^m o w exists and is unique on the vertices, since R^(n(h+1)) is the inverse of R^n: T = R^(n(h+1)+m) o w. The exponent n(h+1) + m differs from m - n by a multiple of h + 2, so the case of a non-negative exponent applies.

Fidelity. Only real eigenvalues; the question asks for all j. The Cohen-Macaulay property is stated only in (b). The complex and the maps are written in a second form of the model, which is compared with the first one inside the proof. -/
def T913 : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    -- (a) the orbit complex of `w`
    (Pure (orbitC (CPF Q.chi) (act Q.cs w)) ∧ SHL.Shellable (orbitC (CPF Q.chi) (act Q.cs w)) ∧
      dim (orbitC (CPF Q.chi) (act Q.cs w)) = (dFix Q w : ℤ) - 1) ∧
    -- (b) the orbit complex of `R_0^((h + 2) / 2) ∘ w`
    (Even Q.chi.order →
      Pure (Rrow Q ((Q.chi.order + 2) / 2) w) ∧ SHL.Shellable (Rrow Q ((Q.chi.order + 2) / 2) w) ∧
      IsCM (Rrow Q ((Q.chi.order + 2) / 2) w) ∧ dim (Rrow Q ((Q.chi.order + 2) / 2) w) = (dFixN Q w : ℤ) - 1) ∧
    -- every `k ≥ 0`
    (∀ k : ℕ, (Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2))).im = 0 → SHL.Shellable (Rrow Q k w)) ∧
    -- every integer `k = m - n`: `T = R_0^(m - n) ∘ w` on the vertices
    (∀ m n : ℕ, (∃ T : CPFVtx Q.B → CPFVtx Q.B, ∀ v ∈ verts (CPF Q.chi),
        T v ∈ verts (CPF Q.chi) ∧ (R0v Q.chi)^[n] (T v) = (R0v Q.chi)^[m] (act Q.cs w v)) ∧
      ∀ T : CPFVtx Q.B → CPFVtx Q.B, (∀ v ∈ verts (CPF Q.chi),
        T v ∈ verts (CPF Q.chi) ∧ (R0v Q.chi)^[n] (T v) = (R0v Q.chi)^[m] (act Q.cs w v)) →
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) - n : ℤ) / (Q.chi.order + 2))).im = 0 → SHL.Shellable (orbitC (CPF Q.chi) T))

section Thirteen

variable (Q : CoxFactor)

local notation "Vx" => verts (cpf Q.cs Q.chi)

theorem pure_of_shell {V : Type} [LinearOrder V] {X : Finset (Finset V)} (h : SHL.Shellable X) : Pure X := by
  obtain ⟨N, Fc, _, h2, h3, _⟩ := h
  intro A hA
  obtain ⟨i, hi, hs⟩ := (h2 A).1 hA.1
  rw [← hA.2 (Fc i) ((h2 _).2 ⟨i, hi, Finset.Subset.refl _⟩) hs]
  exact h3 i hi

theorem R0_rx {v : CPFVtx Q.B} (hv : v ∈ Vx) : R0v Q.chi v = Rx Q.chi v := by
  unfold R0v
  rw [F_srx Q hv, F'_sx Q (v := SRx Q.chi v) (F56.Base.fx_mem_verts Q Refl.SR hv)]
  exact F56.Base.fx_fx Q Refl.S (F56.Base.rx_mem_verts Q hv)

theorem R0_iter (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ Vx) : (R0v Q.chi)^[k] v = (Rx Q.chi)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, R0_rx Q (F56.Base.iterate_rx_mem_verts Q k hv)]

theorem Rrow_eq (k : ℕ) (w : Q.G) : Rrow Q k w = L85ROT.rotRow Q.cs Q.chi k w := by
  unfold Rrow L85ROT.rotRow
  rw [cpf_eq]
  exact F56.Base.orbitC_congr _ (F16.cpf_isComplex Q.cs Q.chi) _ _ fun v hv => R0_iter Q k (F56.Base.act_mem_verts Q w hv)

theorem rx_per (m : ℕ) {v : CPFVtx Q.B} (hv : v ∈ Vx) : (Rx Q.chi)^[m * (Q.chi.order + 2)] v = v := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, F52.Shared.rx_period Q hv, ih]

theorem row_mod (w : Q.G) (T : CPFVtx Q.B → CPFVtx Q.B) (k : ℕ) (hk : Q.chi.order + 2 ∣ 2 * k)
    (hT : ∀ v ∈ Vx, T v = (Rx Q.chi)^[k] (act Q.cs w v)) : SHL.Shellable (orbitC (cpf Q.cs Q.chi) T) := by
  have hC := F16.cpf_isComplex Q.cs Q.chi
  obtain ⟨c, hc⟩ := hk
  rcases Nat.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hk : k = m * (Q.chi.order + 2) := by
      have : 2 * k = 2 * (m * (Q.chi.order + 2)) := by rw [hc]; ring
      omega
    rw [F56.Base.orbitC_congr _ hC T (act Q.cs w) fun v hv => by rw [hT v hv, hk, rx_per Q m (F56.Base.act_mem_verts Q w hv)]]
    exact ((P3FLAT.unitProof_P3T95 Q).2 w).1
  · have he : Even Q.chi.order := by
      by_contra ho
      have h1 : Odd ((Q.chi.order + 2) * (2 * m + 1)) := ((Nat.not_even_iff_odd.1 ho).add_even even_two).mul ⟨m, rfl⟩
      rw [← hc] at h1
      exact Nat.not_even_iff_odd.2 h1 (even_two_mul k)
    have hk : k = m * (Q.chi.order + 2) + (Q.chi.order + 2) / 2 := by
      obtain ⟨r, hr⟩ := he
      have h2 : (Q.chi.order + 2) / 2 = r + 1 := by omega
      have : 2 * k = 2 * (m * (Q.chi.order + 2) + (r + 1)) := by rw [hc, hr]; ring
      rw [h2]; omega
    have h1 : orbitC (cpf Q.cs Q.chi) T = LFOLD.halfRot Q w :=
      F56.Base.orbitC_congr _ hC _ _ fun v hv => by
        rw [hT v hv, hk, Function.iterate_add_apply, rx_per Q m (F56.Base.iterate_rx_mem_verts Q _ (F56.Base.act_mem_verts Q w hv))]
    rw [h1]
    exact (LFOLD.unitProof_LFOLD.1 Q he w).1

/-- `e^(2 π i a / N)` is real exactly when `N` divides `2 a`. -/
theorem real_dvd (N : ℕ) (hN : 0 < N) (a : ℤ) (h : (Complex.exp (2 * Real.pi * Complex.I * a / N)).im = 0) : (N : ℤ) ∣ 2 * a := by
  have h1 : (2 * Real.pi * Complex.I * a / N : ℂ) = ((2 * Real.pi * a / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I_im, Real.sin_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp at hn
  have h2 : ((2 * a : ℤ) : ℝ) = ((N * n : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast h2

end Thirteen

theorem t913 : T913 := by
  intro Q w
  have hCP := cpf_eq (cs := Q.cs) Q.chi
  have hN : 0 < Q.chi.order + 2 := Nat.succ_pos _
  have hr : ∀ a : ℤ, (Complex.exp (2 * Real.pi * Complex.I * a / (Q.chi.order + 2))).im = 0 → ((Q.chi.order + 2 : ℕ) : ℤ) ∣ 2 * a := fun a h =>
    real_dvd (Q.chi.order + 2) hN a (by push_cast; exact h)
  refine ⟨?_, fun he => ?_, fun k hk => ?_, fun m n => ?_⟩
  · rw [hCP]
    obtain ⟨h1, _, h3⟩ := (P3FLAT.unitProof_P3T95 Q).2 w
    exact ⟨pure_of_shell h1, h1, eq_sub_of_add_eq h3⟩
  · have h1 : Rrow Q ((Q.chi.order + 2) / 2) w = LFOLD.halfRot Q w := Rrow_eq Q _ w
    obtain ⟨h2, h3⟩ := LFOLD.unitProof_LFOLD.1 Q he w
    rw [h1]
    exact ⟨pure_of_shell h2, h2, HXSHCMAux.shellable_cm _ _ h2, eq_sub_of_add_eq h3⟩
  · unfold Rrow
    rw [hCP]
    exact row_mod Q w _ k (by have := hr k (by exact_mod_cast hk); exact_mod_cast this) fun v hv => R0_iter Q k (F56.Base.act_mem_verts Q w hv)
  · rw [hCP]
    -- `R_0^n` has the inverse `R_0^(n (h + 1))`
    have hinv : ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[n * (Q.chi.order + 1) + n] v = v := fun v hv => by
      rw [show n * (Q.chi.order + 1) + n = n * (Q.chi.order + 2) by ring]; exact rx_per Q n hv
    have hinv' : ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[n + n * (Q.chi.order + 1)] v = v := fun v hv => by
      rw [Nat.add_comm]; exact hinv v hv
    refine ⟨⟨fun v => (Rx Q.chi)^[n * (Q.chi.order + 1) + m] (act Q.cs w v), fun v hv => ?_⟩, fun T hT hk => ?_⟩
    · have h1 := F56.Base.act_mem_verts Q w hv
      refine ⟨F56.Base.iterate_rx_mem_verts Q _ h1, ?_⟩
      rw [R0_iter Q n (F56.Base.iterate_rx_mem_verts Q _ h1), R0_iter Q m h1, Function.iterate_add_apply, ← Function.iterate_add_apply]
      exact hinv' _ (F56.Base.iterate_rx_mem_verts Q _ h1)
    · refine row_mod Q w T (n * (Q.chi.order + 1) + m) ?_ fun v hv => ?_
      · have h1 := hr _ hk
        have h2 : ((Q.chi.order + 2 : ℕ) : ℤ) ∣ ((2 * (n * (Q.chi.order + 1) + m) : ℕ) : ℤ) := by
          have h3 : ((2 * (n * (Q.chi.order + 1) + m) : ℕ) : ℤ) = 2 * ((m : ℤ) - n) + ((Q.chi.order + 2 : ℕ) : ℤ) * (2 * n) := by push_cast; ring
          rw [h3]; exact dvd_add h1 (dvd_mul_right _ _)
        exact_mod_cast h2
      · obtain ⟨h1, h2⟩ := hT v hv
        have h3 := F56.Base.act_mem_verts Q w hv
        rw [R0_iter Q n h1, R0_iter Q m h3] at h2
        rw [Function.iterate_add_apply, ← h2, ← Function.iterate_add_apply]
        exact (hinv _ h1).symm

/-- `w_0`, the longest element. -/
noncomputable def w0 (Q : CoxFactor) : Q.G := longest Q.cs Set.univ

def T914 : Prop :=
  ∀ Q : CoxFactor, Even Q.chi.order → (∃ x, ac Q.cs (w0 Q) x ≠ -x) →
    -- the opposition: `θ` permutes the simple roots in orbits of one colour
    (∀ i, ∃ j, P3FO.theta Q (simpleRoot i) = simpleRoot j ∧ P3FO.theta Q (simpleRoot j) = simpleRoot i ∧ Q.chi.colour j = Q.chi.colour i) ∧
    -- `W^θ` acts on `Fix(θ)`, and an element of `W^θ` is given by its restriction to `Fix(θ)`
    (∀ g ∈ P3FO.Wth Q, ∀ x ∈ P3FO.FixT Q, ac Q.cs g x ∈ P3FO.FixT Q) ∧
    (∀ g ∈ P3FO.Wth Q, (∀ x ∈ P3FO.FixT Q, ac Q.cs g x = x) → g = 1) ∧
    -- the `β_O` are a basis of `Fix(θ)`, with `(β_O, β_O) = 2`
    LinearIndependent ℝ (P3FO.beta Q) ∧ Submodule.span ℝ (Set.range (P3FO.beta Q)) = P3FO.FixT Q ∧
    (∀ O, ip Q.M (P3FO.beta Q O) (P3FO.beta Q O) = 2) ∧
    -- (a) `W^θ` is a finite irreducible reflection group on `Fix(θ)`
    Finite (P3FO.Wth Q) ∧
    ∃ (M' : CoxeterMatrix (P3FO.Orb Q)) (cs' : CoxeterSystem M' (P3FO.Wth Q)), IsIrreducible M' ∧
      -- its simple reflections are the reflections in the `β_O`
      (∀ O, ∀ x ∈ P3FO.FixT Q, ac Q.cs (cs'.simple O : Q.G) x = x - ip Q.M (P3FO.beta Q O) x • P3FO.beta Q O) ∧
      (∀ O P, ip Q.M (P3FO.beta Q O) (P3FO.beta Q P) = -2 * Real.cos (Real.pi / M' O P)) ∧
      -- every root `g β_O` has coordinates of one sign in the `β_P`: the `β_O` are the simple roots
      (∀ g ∈ P3FO.Wth Q, ∀ O, ∃ k : P3FO.Orb Q → ℝ, ac Q.cs g (P3FO.beta Q O) = ∑ P, k P • P3FO.beta Q P ∧
        ((∀ P, 0 ≤ k P) ∨ ∀ P, k P ≤ 0)) ∧
      -- the orbits in `J` and the orbits in `J'` are the classes of a colouring of `W^θ`
      ∃ χ' : Bicolouring cs', (∀ O, ∀ i ∈ O.1, χ'.colour O = Q.chi.colour i) ∧
        -- (b) the orbit complex of `R_0^((h + 2) / 2) ∘ w_0` is isomorphic to `CPF(W^θ)`
        SimpIso (Rrow Q ((Q.chi.order + 2) / 2) (w0 Q)) (CPF χ')

theorem t914 : T914 := by
  classical
  intro Q heven hx0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, M', cs', hirr, h8, h9, h10, χ', h11⟩ := P3FO.unitProof_P3FO Q heven hx0
  refine ⟨h1, h2, h3, h4, h5, h6, h7, M', cs', hirr, h8, h9, h10, χ', h11, ?_⟩
  -- the opposition
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = HXRF.U01Aux.oppPerm Q := ⟨_, rfl⟩
  have hneg : ∀ x, ac Q.cs (w0 Q) (Finsupp.mapDomain δ x) = -x := by rw [hδ]; exact LFOLD.opp_neg Q
  have hδδ : ∀ i, δ (δ i) = i := fun i => by
    rw [← Equiv.Perm.mul_apply, hδ, (HXRF.U01Aux.isColDiag_oppPerm Q heven).2]; rfl
  have hth : ∀ x, P3FO.theta Q x = HXTW25.dV δ x := fun x => by
    have e1 := congrArg (ac Q.cs (w0 Q)) (hneg x)
    have e2 : ∀ y, ac Q.cs (w0 Q) (ac Q.cs (w0 Q) y) = y := fun y => by
      unfold ac w0; rw [← F16.Glue.geometricRepresentation_mul_apply, HXRF.U01Aux.longest_mul_self16, F16.Glue.geometricRepresentation_one_apply]
    rw [e2, show ac Q.cs (w0 Q) (-x) = -ac Q.cs (w0 Q) x from map_neg _ _] at e1; exact e1.symm
  have hδ1 : δ ≠ 1 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hx0
    refine hx ?_
    have e1 := hneg x
    rwa [show Finsupp.mapDomain (1 : Equiv.Perm Q.B) x = x from Finsupp.mapDomain_id] at e1
  have hthi : ∀ i, P3FO.theta Q (simpleRoot i) = simpleRoot (δ i) := fun i => by rw [hth]; exact Finsupp.mapDomain_single
  have hsi : ∀ i j : Q.B, (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j ↔ i = j := fun i j => (Finsupp.single_left_injective one_ne_zero).eq_iff
  have horb : ∀ i j, j ∈ P3FO.orbN Q i ↔ j = i ∨ j = δ i := fun i j => by
    unfold P3FO.orbN; refine (@Finset.mem_filter _ _ (_) _ _).trans ?_; rw [hthi, hsi, hsi]; simp
  have hoe : ∀ (O : P3FO.Orb Q) i, i ∈ O.1 → ∀ j, j ∈ O.1 ↔ j = i ∨ j = δ i := by
    rintro ⟨O, i0, rfl⟩ i hi j
    rw [horb] at hi ⊢
    rcases hi with rfl | rfl
    · rfl
    · rw [hδδ]; exact or_comm
  have hfixT : ∀ x, x ∈ P3FO.FixT Q ↔ P3FO.theta Q x = x := fun x => LinearMap.mem_eqLocus
  -- the folded factor
  let Q' : CoxFactor := ⟨P3FO.Orb Q, M', P3FO.Wth Q, cs', χ', hirr⟩
  let Lm : (P3FO.Orb Q →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) := Finsupp.linearCombination ℝ (P3FO.beta Q)
  have hLs : ∀ O, Lm (simpleRoot O) = P3FO.beta Q O := fun O => by
    change Finsupp.linearCombination ℝ (P3FO.beta Q) (Finsupp.single O 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hLT : ∀ y, Lm y ∈ P3FO.FixT Q := fun y => by
    rw [← h5, ← Finsupp.range_linearCombination]; exact ⟨y, rfl⟩
  have hform : ∀ (O : P3FO.Orb Q) (y : P3FO.Orb Q →₀ ℝ), ip Q.M (P3FO.beta Q O) (Lm y) = ip M' (simpleRoot O) y := fun O y => by
    induction y using Finsupp.induction_linear with
    | zero => simp [ip]
    | add x y hx hy => simp only [ip, map_add, mul_add] at hx hy ⊢; rw [hx, hy]
    | single P c =>
      have e1 : (Finsupp.single P c : P3FO.Orb Q →₀ ℝ) = c • simpleRoot P := by unfold simpleRoot; rw [Finsupp.smul_single_one]
      have e2 := h9 O P
      have e3 := F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M') O P
      rw [e1, map_smul, hLs]
      change 2 * F16.CoxeterMatrix.geometricForm Q.M _ _ = _ at e2
      simp only [ip, map_smul, smul_eq_mul, e3]
      linear_combination c * e2
  have hF : HXTW25.IsFold Q (HXRF.U01Aux.oppPerm Q) Q' (fun O => O.1) Lm (P3FO.Wth Q).subtype := by
    rw [← hδ]
    refine
      { orb_cover := fun i => ⟨⟨P3FO.orbN Q i, i, rfl⟩, (horb i i).2 (Or.inl rfl)⟩
        orb_ne := ?_
        orb_eq := fun O i hi => ?_
        orb_inj := Subtype.val_injective
        lm_inj := h4
        lm_range := fun y => ?_
        lm_simple := fun O => hLs O
        psi_inj := Subtype.val_injective
        psi_range := fun g => ?_
        equivar := fun g y => ?_
        colour := h11 }
    · rintro ⟨O, i, rfl⟩; exact ⟨i, (horb i i).2 (Or.inl rfl)⟩
    · ext j; rw [hoe O i hi]; simp only [Finset.mem_insert, Finset.mem_singleton]
    · rw [Finsupp.range_linearCombination, h5, hfixT, hth]
    · rw [Subgroup.range_subtype]
      exact forall_congr' fun x => by rw [← hth, ← hth]; rfl
    · change Lm (ac cs' g y) = ac Q.cs (g : Q.G) (Lm y)
      refine cs'.simple_induction_left (p := fun g => ∀ y, Lm (ac cs' g y) = ac Q.cs (g : Q.G) (Lm y)) g ?_ ?_ y
      · intro y
        change Lm (F16.CoxeterSystem.geometricRepresentation cs' 1 y) = F16.CoxeterSystem.geometricRepresentation Q.cs 1 (Lm y)
        rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
      · intro g O ih y
        change Lm (F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple O * g) y) =
          F16.CoxeterSystem.geometricRepresentation Q.cs ((cs'.simple O : Q.G) * g) (Lm y)
        rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
        have e1 := ih y
        unfold ac at e1
        rw [← e1]
        have e2 := h8 O _ (hLT (F16.CoxeterSystem.geometricRepresentation cs' g y))
        change F16.CoxeterSystem.geometricRepresentation Q.cs (cs'.simple O : Q.G) _ = _ - ip Q.M _ _ • _ at e2
        rw [e2, hform, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, hLs]
  have h12 := (LFOLD.unitProof_LFOLD.2.1 Q heven (hδ ▸ hδ1)).2 Q' _ Lm _ hF
  rw [Rrow_eq, cpf_eq]
  exact h12

noncomputable def NF (Q : CoxFactor) (F : Refl) (w : Q.G) : ℚ :=
  LTJ.sg (P4R21.rJ Q F w - 1) * ((∑ A ∈ Kfw Q.cs Q.chi F w, -((-1 : ℤ) ^ A.card) : ℤ) : ℚ)

/-- `p(w)`: the number of pairs of complex conjugate non-real eigenvalues of `w`. -/
noncomputable def pw (Q : CoxFactor) (w : Q.G) : ℕ := RHOP.nonreal Q w / 2

/-- Proposition 4.9 of the earlier paper on fixed complexes and reflection traces. `g` is the permutation `F ∘ w` of the vertices of `CPF(W)`, `φ` the family of the maps that it
induces on the reduced rational homology, `Λ(F, w)` the trace of `φ` in the top degree and `Σ(F) = (-1)^|J'|`. -/
def T49 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    1 ≤ NF Q F w ∧
    (∃ (g : Equiv.Perm (LTJ.Vt Q)) (φ : (k : ℕ) → (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k)),
      (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) ∧ LTJ.Induced Q g φ) ∧
    ∀ (g : Equiv.Perm (LTJ.Vt Q)) (φ : (k : ℕ) → (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k)),
      (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) → LTJ.Induced Q g φ →
      LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * (-1) ^ LTJ.nJ' Q F ≠ 0 ∧
      0 < (-1) ^ (pw Q w + P4L32U.bP Q w) * (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * (-1) ^ LTJ.nJ' Q F)

theorem sg_nat (k : ℕ) : LTJ.sg (k : ℤ) = (-1) ^ k := by
  unfold LTJ.sg
  rw [zpow_natCast]
  push_cast
  rfl

theorem NF_eq (Q : CoxFactor) (F : Refl) (w : Q.G) : NF Q F w = SG3N.NF Q F w := by
  have h1 := (P4DIMB.unitProof_P4DIMB Q F w).2.2
  have hb : RHOP.bw Q w = P4L32U.bP Q w := by
    obtain ⟨e1, e2⟩ := P4L32U.unitProof_P4L32U Q w
    have e3 : P4L32U.bP Q w = 0 ∨ P4L32U.bP Q w = 1 := by
      unfold P4L32U.bP
      split_ifs <;> simp
    omega
  have h2 : P4R21.rJ Q F w = SG3N.rJ Q F w := by
    unfold P4R21.rJ SG3N.rJ
    rw [hb] at h1
    have h3 : RHOP.twoR Q F w = (RHOP.sizeJ Q F - ((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + P4DIMB.epsJ Q F * (P4L32U.bP Q w : ℤ)) * 2 := by linarith
    rw [h3, Int.mul_ediv_cancel _ two_ne_zero]
  unfold NF SG3N.NF
  rw [h2]
  rfl

theorem t49 : T49 := by
  intro Q F w
  obtain ⟨⟨g, hg⟩, hall⟩ := L95THMB.unitProof_L95THMB.2 Q F w
  obtain ⟨⟨φ, hφ⟩, hφ'⟩ := hall g hg
  have hs : LTJ.sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (P4L32U.bP Q w : ℤ)) = (-1) ^ (pw Q w + P4L32U.bP Q w) := by
    rw [← sg_nat]; push_cast; rfl
  refine ⟨?_, ⟨g, φ, hg, hφ⟩, fun g φ hg hφ => ?_⟩
  · rw [NF_eq]; exact (hφ' φ hφ).2.2.1
  · obtain ⟨_, _, _, _, h1, h2⟩ := (hall g hg).2 φ hφ
    rw [hs, sg_nat] at h2
    rw [sg_nat] at h1
    exact ⟨h1, h2⟩

/-- The earlier paper on the shellability of reflection-fixed complexes, Lemma 7.9, Lemma 7.10, Theorem 7.12, Corollary 9.13 and Proposition 9.14, and the earlier paper on fixed complexes and reflection traces, Proposition 4.9. -/
def UNIT_JOIN3B : Prop := T79 ∧ T710 ∧ T712 ∧ T913 ∧ T914 ∧ T49

theorem unitProof_JOIN3B : UNIT_JOIN3B := ⟨t79, t710, t712, t913, t914, t49⟩

theorem ip_bridge {B : Type} (M : CoxeterMatrix B) (x y : B →₀ ℝ) : JOIN3B.ip M x y = P3RL.ip M x y := rfl

theorem w0_bridge (Q : CoxFactor) : JOIN3B.w0 Q = P3HT.w0 Q := rfl

end JOIN3B
