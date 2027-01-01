/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L85rotcm
public import Library.Steps.R3even

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false

namespace SXFLAT

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

open Classical in
/-- `CPF(W)_Y`: the faces of `CPF(W)` with all points in the subspace `Y`. -/
noncomputable def cpfOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) : Finset (Finset (CPFVtx B)) :=
  (cpf cs χ).filter fun s => ∀ v ∈ s, v.pt ∈ Y

/-- The orbit complex of `F w`, `F ∈ {S, SR}`, on `CPF(W)_Y`; -/
noncomputable def KOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (w : W) (Y : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (AtomOf (CPFVtx B))) := orbitC (cpfOn cs χ Y) (Tmap χ F w)

open Classical in
/-- The cones of the doubled fan `Ξ(W)` with all rays in `Y + iY`. -/
noncomputable def XiOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (Y : Submodule ℝ (B →₀ ℝ)) : Finset (Finset (XiVtx B)) :=
  (Xi cs χ ω k).filter fun c => ∀ v ∈ c, (xiRay χ k v).1 ∈ Y ∧ (xiRay χ k v).2 ∈ Y

/-- The fixed fan of `z ↦ w conj(z)` in `Y + iY`: the orbit complex of the vertex map `xiT χ w` (`S w` on the first copy, `SR w` on the second) on `XiOn`. -/
noncomputable def fanOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (w : W) (Y : Submodule ℝ (B →₀ ℝ)) : Finset (Finset (AtomOf (XiVtx B))) := orbitC (XiOn cs χ ω k Y) (xiT χ w)

omit [Fintype B] in
/-- The number of rays of a cone of the fixed fan that lie in the first copy. -/
def firstCount (c : Finset (AtomOf (XiVtx B))) : ℕ := (c.filter fun a => ∀ v ∈ a.val, v.half = false).card

end Defs

/-- on every flat `Y` (the common zeros of a set `A` of roots) with `w Y ⊆ Y`, the orbit complex of `F w` on `CPF(W)_Y` is Cohen-Macaulay over `ℤ`. -/
def CMFlat (F : Refl) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)), A ⊆ roots cs → ∀ w : W,
      (∀ v ∈ R3EVEN.flat M A, F16.CoxeterSystem.geometricRepresentation cs w v ∈ R3EVEN.flat M A) → IsCM (KOn cs χ F w (R3EVEN.flat M A))

/-- for the same data all maximal cones of the fixed fan of `z ↦ w conj(z)` in `Y + iY` have the same number of rays in the first copy. -/
def CountFlat : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)), A ⊆ roots cs → ∀ w : W,
      (∀ v ∈ R3EVEN.flat M A, F16.CoxeterSystem.geometricRepresentation cs w v ∈ R3EVEN.flat M A) →
      ∀ ω, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∃ r : ℕ, ∀ c ∈ facets (fanOn cs χ ω k w (R3EVEN.flat M A)), firstCount c = r

/--
`b` is the colour of the middle node; `F₁ = S` if the middle node is black (`b = true`), `F₁ = SR` if it is white; `F₂` is the other reflection.
(1) The complex of `F₁` is two disjoint edges. (2) It is not Cohen-Macaulay. (3) The complex of `F₂` is two points. (4) If the middle node is black, the fixed fan has a maximal cone
with two rays in the first copy and a maximal cone with at most one. -/
def WITNESS : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs),
    let Y := R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}
    let F₁ := if χ.colour 1 then Refl.S else Refl.SR
    let F₂ := if χ.colour 1 then Refl.SR else Refl.S
    (∃ a b c d, [a, b, c, d].Nodup ∧ KOn cs χ F₁ 1 Y = {∅, {a}, {b}, {c}, {d}, {a, b}, {c, d}}) ∧
    ¬ IsCM (KOn cs χ F₁ 1 Y) ∧
    (∃ a b, a ≠ b ∧ KOn cs χ F₂ 1 Y = {∅, {a}, {b}}) ∧
    (χ.colour 1 = true → ∀ ω, IsFundamentalWeights (CoxeterMatrix.A 3) ω → ∀ k, IsDecoration cs χ k →
      (∃ c ∈ facets (fanOn cs χ ω k 1 Y), firstCount c = 2) ∧ ∃ c ∈ facets (fanOn cs χ ω k 1 Y), firstCount c ≤ 1)

/-- The least witness of part 2: `A₂`, `w = 1`, `Y` the line orthogonal to a simple root, both colourings: one maximal cone has one ray in the first copy, another has none. -/
def WITNESS2 : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W) (χ : Bicolouring cs),
    ∀ ω, IsFundamentalWeights (CoxeterMatrix.A 2) ω → ∀ k, IsDecoration cs χ k →
      (∃ c ∈ facets (fanOn cs χ ω k 1 (R3EVEN.flat (CoxeterMatrix.A 2) {simpleRoot 0})), firstCount c = 1) ∧
        ∃ c ∈ facets (fanOn cs χ ω k 1 (R3EVEN.flat (CoxeterMatrix.A 2) {simpleRoot 0})), firstCount c = 0

/-- the witness in `A₃`; both reflections and the count: the three sentences are false; the least witness of the count.

Source. Example 7.11 of "Cluster parking functions and the doubled cluster fan" (a flat); the last member is an additional, smaller example.

Hand proof. In type `A_3` take `w = 1` and the plane `Y` orthogonal to the first simple root. For `w = 1` a face that the reflection `F` keeps has only vertices that `F` fixes, and these are the vertices over the negative simple roots of one
colour, with the points `g omega_i` up to one common sign. So the kept vertices of one reflection belong to the two end nodes, those of the other one to the middle node.
(1) End nodes. In the coordinates of `R^4` the point `g omega_i` or its negative is the projection of a sum of one or of three unit vectors. It lies in `Y` if and only if the first two coordinates agree. This gives four points. Two of them are in
one face if and only if the two sets of coordinates form a chain, and this gives two disjoint edges.
(2) This complex has dimension 1 and is not connected, so its reduced homology in degree 0 is not zero, and it is not Cohen-Macaulay.
(3) Middle node. The points in `Y` belong to the sets `{1,2}` and `{3,4}`. They are two points without an edge.
(4) In the fan, a maximal cone that contains one of the edges of (1) has two rays in the first copy. A maximal cone that contains a point of (3) has at most one ray there, because it has two rays and one of them is in the second copy.
Hence the general statement for all flats is false for both reflections, and so is the statement that the number of the rays in the first copy is constant.
(5) In type `A_2` take the line orthogonal to a simple root. It contains one ray of the fan in each copy, so one maximal cone has one ray in the first copy and another one has none.

Fidelity. The printed example has the end nodes in the first class of the colouring, and it says that the other colouring exchanges the roles of the two reflections; the formal statement has both colourings at once, through the colour of the middle
node. The printed list of the six rays and the six maximal cones of the plane is not in the statement. Parts (3) and (5) are not printed in this form. -/
def UNIT_SXFLAT : Prop := WITNESS ∧ ¬ CMFlat Refl.S ∧ ¬ CMFlat Refl.SR ∧ ¬ CountFlat ∧ WITNESS2

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-! ## 1. Two disjoint edges are not Cohen-Macaulay -/

section Top
variable {V : Type} [LinearOrder V]

theorem two_edges {K : Finset (Finset V)} {a b c d : V} (hn : [a, b, c, d].Nodup)
    (hK : K = {∅, {a}, {b}, {c}, {d}, {a, b}, {c, d}}) : ¬ IsCM K := by
  intro h
  have hm : ∀ s, s ∈ K ↔ s = ∅ ∨ s = {a} ∨ s = {b} ∨ s = {c} ∨ s = {d} ∨ s = {a, b} ∨ s = {c, d} := fun s => by rw [hK]; simp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hn
  have hl : link K ∅ = K := by
    ext t; simp only [link, Finset.mem_filter, Finset.disjoint_empty_right, Finset.union_empty, true_and, and_self]
  have hE : ({a, b} : Finset V) ∈ K := (hm _).2 (by simp)
  have hd : (0 : ℤ) < dim (link K ∅) := by
    rw [hl]
    have := F10.PureConn.card_le_dim hE
    rw [Finset.card_pair hab] at this
    push_cast at this; omega
  have h0 := h.2 ∅ h.1.1 0 hd
  rw [hl] at h0
  have hc := F10.PureConn.mem_compVerts_of_H0 h.1 h0 (c := a) (v := c) ((hm _).2 (by simp)) ((hm _).2 (by simp))
  have hc := (F10.PureConn.mem_compVerts'.1 hc).2
  have key : ∀ x, Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ K) a x → x = a ∨ x = b := by
    intro x hx
    induction hx with
    | refl => exact Or.inl rfl
    | @tail y z _ hyz ih =>
      have hy : y ∈ ({y, z} : Finset V) := by simp
      have hz : z ∈ ({y, z} : Finset V) := by simp
      rcases (hm _).1 hyz with e | e | e | e | e | e | e <;> rw [e] at hy hz <;> simp at hy hz <;> grind
  rcases key c hc with e | e
  · exact hac e.symm
  · exact hbc e.symm

end Top

/-! ## 2. For `w = 1` the atoms are the vertices with a negative simple label of the colour of `F` -/

section Atoms

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the colour of the labels that `F` fixes: `false` for `S`, `true` for `SR` -/
def colF : Refl → Bool
  | Refl.S => false
  | Refl.SR => true

/-- the special vertices of `F` -/
def Spec {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (v : CPFVtx B) : Prop := ∃ i, χ.colour i = colF F ∧ v.root = -simpleRoot i

omit [DecidableEq B] in
theorem face_form (cs : CoxeterSystem M W) (χ : Bicolouring cs) {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) :
    ∃ g : W, ∀ v ∈ s, v.root ∈ aPos cs ∧ v.pt = CoxeterSystem.geometricRepresentation cs g (xv χ v.root) := by
  obtain ⟨f, hf, g, h⟩ := (F44.Bridge.mem_cpf_iff cs χ s).1 hs
  refine ⟨g, fun v hv => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (h v).1 hv
  exact ⟨((F44.Bridge.mem_gammaC_iff χ f).1 hf).1 ha, rfl⟩

theorem spec_of_face (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ)
    {v : CPFVtx B} (hv : v ∈ s) (hF : Fx χ F v ∈ s) : Spec χ F v := by
  by_contra hn
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hM
  obtain ⟨g, hg⟩ := face_form cs χ hs
  obtain ⟨ha, hp⟩ := hg v hv
  have hv' : v = HXRF.U09pAux.liftV Q g v.root := by cases v; simp only at hp; subst hp; rfl
  have hneg : (Fx χ F v).pt = -v.pt := by
    cases F with
    | S =>
      have := HXRF.U09pAux.Sx_lift_point Q g v.root (fun k hk e => hn ⟨k, hk, e⟩)
      rw [← hv'] at this
      exact this.trans (by rw [hp]; rfl)
    | SR =>
      have := HXRF.U09pAux.SRx_lift_point Q ((HXRF.U09pAux.rotationFactors_iff_parity Q).2 (HXRF.U09pAux.rotationParity Q)) g ha
        (fun k hk e => hn ⟨k, hk, e⟩)
      rw [← hv'] at this
      exact this.trans (by rw [hp]; rfl)
  have hli := L85ROT.cpf_pts_indep cs χ (L85ROT.fzliAt cs hM χ) hs
  rw [Fintype.linearIndependent_iff] at hli
  have h1 := hli (fun i => (if i = ⟨v, hv⟩ then 1 else 0) + if i = ⟨_, hF⟩ then 1 else 0) (by
    simp only [add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hneg, add_neg_cancel]) ⟨v, hv⟩
  simp only [ite_true] at h1
  split_ifs at h1 <;> norm_num at h1

end Atoms

section Atoms2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem spec_fixed (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) {v : CPFVtx B} (hv : {v} ∈ cpf cs χ)
    (hs : Spec χ F v) : Fx χ F v = v := by
  obtain ⟨i, hi, hr⟩ := hs
  obtain ⟨g, hg⟩ := face_form cs χ hv
  obtain ⟨ha, hp⟩ := hg v (Finset.mem_singleton_self v)
  have hb : ({(⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B)} : Finset (CPFVtx B)) ∈ cpf cs χ :=
    (F44.Bridge.singleton_mem_cpf cs χ _).2 ⟨hr ▸ ha, 1, by simp⟩
  have hbv : (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B) ∈ verts (cpf cs χ) := by
    unfold verts
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_biUnion.2 ⟨_, hb, Finset.mem_singleton_self _⟩, hb⟩
  have hv' : v = act cs g ⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ := by
    cases v; simp only at hp hr; subst hr; subst hp; rfl
  have hfix : Fx χ F (⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ : CPFVtx B) = ⟨-simpleRoot i, xv χ (-simpleRoot i)⟩ := by
    have := (F58.delta_sigma cs χ {i} (colF F) (by simpa using hi)).1 hM i (Finset.mem_singleton_self i)
    cases F <;> simpa [colF] using this
  rw [hv']
  cases F with
  | S => rw [(F44.JvS.jvS_amb cs hM χ).2.1 g _ hbv, hfix]
  | SR => rw [(F44.JvSR.jvSR_amb cs hM χ (F44.OptApi.levelsL1_at cs hM χ)).2.1 g _ hbv, hfix]

theorem tmap_one (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (v : CPFVtx B) : Tmap χ F 1 v = Fx χ F v := by
  unfold Tmap act; simp

theorem cpf_sub (cs : CoxeterSystem M W) (χ : Bicolouring cs) {s t : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) (h : t ⊆ s) : t ∈ cpf cs χ :=
  (F16.cpf_isComplex cs χ).2 s hs t h

theorem mem_cpfOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (s : Finset (CPFVtx B)) :
    s ∈ cpfOn cs χ Y ↔ s ∈ cpf cs χ ∧ ∀ v ∈ s, v.pt ∈ Y := by
  classical
  unfold cpfOn; exact Finset.mem_filter

theorem cpfOn_top (cs : CoxeterSystem M W) (χ : Bicolouring cs) : cpfOn cs χ ⊤ = cpf cs χ := by
  ext s; rw [mem_cpfOn]; simp

/-- control: -/
theorem KOn_top (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (w : W) : KOn cs χ F w ⊤ = Kfw cs χ F w := by
  unfold KOn Kfw; rw [cpfOn_top]

theorem atoms_one (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (Y : Submodule ℝ (B →₀ ℝ)) (t : Finset (CPFVtx B)) :
    t ∈ atoms (cpfOn cs χ Y) (Tmap χ F 1) ↔ ∃ v, t = {v} ∧ {v} ∈ cpfOn cs χ Y ∧ Spec χ F v := by
  rw [F39.Shared.mem_atoms]
  constructor
  · rintro ⟨h1, ⟨v, hv⟩, h3, h4⟩
    have hF : Fx χ F v ∈ t := by rw [← tmap_one, ← h3]; exact Finset.mem_image_of_mem _ hv
    have h1' := (mem_cpfOn cs χ Y t).1 h1
    have hs := spec_of_face cs hM χ F h1'.1 hv hF
    have hsub : ({v} : Finset (CPFVtx B)) ⊆ t := Finset.singleton_subset_iff.2 hv
    have hv1 := cpf_sub cs χ h1'.1 hsub
    have hv2 : {v} ∈ cpfOn cs χ Y := (mem_cpfOn cs χ Y _).2 ⟨hv1, fun x hx => h1'.2 x (hsub hx)⟩
    exact ⟨v, (h4 {v} hv2 hsub ⟨v, Finset.mem_singleton_self v⟩ (by rw [Finset.image_singleton, tmap_one, spec_fixed cs hM χ F hv1 hs])).symm, hv2, hs⟩
  · rintro ⟨v, rfl, h2, h3⟩
    refine ⟨h2, ⟨v, Finset.mem_singleton_self v⟩, ?_, fun t _ hts hne _ => ?_⟩
    · rw [Finset.image_singleton, tmap_one, spec_fixed cs hM χ F ((mem_cpfOn cs χ Y _).1 h2).1 h3]
    · exact (Finset.subset_singleton_iff.1 hts).resolve_left hne.ne_empty

/-- a vertex as an atom -/
def at1 {V : Type} (v : V) : AtomOf V := ⟨{v}⟩

theorem at1_inj {V : Type} : Function.Injective (at1 : V → AtomOf V) := fun a b h => by
  have := congrArg AtomOf.val h; simpa [at1] using this

theorem bi_at1 {V : Type} [LinearOrder V] (s : Finset V) : (s.image at1).biUnion AtomOf.val = s := by
  ext x; simp [at1]

/-- the faces that the reflection fixes vertex by vertex -/
theorem mem_KOn (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (Y : Submodule ℝ (B →₀ ℝ)) (A : Finset (AtomOf (CPFVtx B))) :
    A ∈ KOn cs χ F 1 Y ↔ ∃ s ∈ cpfOn cs χ Y, (∀ v ∈ s, Spec χ F v) ∧ A = s.image at1 := by
  unfold KOn
  rw [F39.Shared.mem_orbitC]
  constructor
  · rintro ⟨h1, h2⟩
    have h : ∀ a ∈ A, ∃ v, a = at1 v ∧ Spec χ F v := fun a ha => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
      obtain ⟨v, rfl, -, hs⟩ := (atoms_one cs hM χ F Y t).1 ht
      exact ⟨v, rfl, hs⟩
    refine ⟨_, h2, fun v hv => ?_, ?_⟩
    · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨w, rfl, hs⟩ := h a ha
      rw [Finset.mem_singleton.1 hva]; exact hs
    · ext a
      constructor
      · intro ha
        obtain ⟨v, rfl, -⟩ := h a ha
        exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨_, ha, Finset.mem_singleton_self v⟩)
      · intro ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
        obtain ⟨w, rfl, -⟩ := h a ha
        rwa [Finset.mem_singleton.1 hva]
  · rintro ⟨s, hs, hsp, rfl⟩
    refine ⟨fun a ha => ?_, by rwa [bi_at1]⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    have hsub : ({v} : Finset (CPFVtx B)) ⊆ s := Finset.singleton_subset_iff.2 hv
    have hs' := (mem_cpfOn cs χ Y s).1 hs
    exact Finset.mem_map.2 ⟨{v}, (atoms_one cs hM χ F Y _).2 ⟨v, rfl, (mem_cpfOn cs χ Y _).2 ⟨cpf_sub cs χ hs'.1 hsub, fun x hx => hs'.2 x (hsub hx)⟩, hsp v hv⟩, rfl⟩

/-! ## 3. The points of the special vertices -/

/-- the sign of the points: `+` for `S`, `-` for `SR` -/
def sg : Refl → ℝ
  | Refl.S => 1
  | Refl.SR => -1

theorem spec_pts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (ω : B → B →₀ ℝ)
    (hω : ∀ i j, M.geometricForm (simpleRoot j) (ω i) = if j = i then 1 / 2 else 0) :
    ∃ g0 : W, ∀ i, χ.colour i = colF F → xv χ (-simpleRoot i) = sg F • CoxeterSystem.geometricRepresentation cs g0 (ω i) := by
  have hp : ∀ (b : Bool) i, CoxeterSystem.geometricRepresentation cs (χ.prod b) (ω i) = ω i - if χ.colour i = b then simpleRoot i else 0 := fun b i => by
    rw [F44.Bridge.prod_apply]
    congr 1
    simp only [hω, mul_ite, mul_zero, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq']
    simp
  cases F with
  | S =>
    refine ⟨χ.prod false, fun i hi => (F39.SxSign.xv_unique cs χ ?_).symm⟩
    have hi : χ.colour i = false := hi
    have h2 : CoxeterSystem.geometricRepresentation cs (χ.prod false) (CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i)) = ω i := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]
    change _ - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) _ = _
    rw [sg, one_smul, F16.Glue.geometricRepresentation_mul_apply, h2, hp, hp]
    simp [hi]
  | SR =>
    refine ⟨1, fun i hi => (F39.SxSign.xv_unique cs χ ?_).symm⟩
    have hi : χ.colour i = true := hi
    change _ - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) _ = _
    rw [sg, F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_mul_apply, map_smul, map_smul, hp false, ite_eq_right (by simp [hi]), sub_zero, hp true, ite_eq_left hi]
    simp only [neg_smul, one_smul]
    abel

/-- the special vertex with the label `-α_i` and the point `± g ω_i` -/
noncomputable def vx (cs : CoxeterSystem M W) (F : Refl) (ω : B → B →₀ ℝ) (g : W) (i : B) : CPFVtx B :=
  ⟨-simpleRoot i, sg F • CoxeterSystem.geometricRepresentation cs g (ω i)⟩

theorem spec_face (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (ω : B → B →₀ ℝ)
    (hω : ∀ i j, M.geometricForm (simpleRoot j) (ω i) = if j = i then 1 / 2 else 0) {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) (hsp : ∀ v ∈ s, Spec χ F v) :
    ∃ g : W, ∀ v ∈ s, ∃ i, χ.colour i = colF F ∧ v = vx cs F ω g i := by
  obtain ⟨g, hg⟩ := face_form cs χ hs
  obtain ⟨g0, h0⟩ := spec_pts cs χ F ω hω
  refine ⟨g * g0, fun v hv => ?_⟩
  obtain ⟨i, hi, hr⟩ := hsp v hv
  refine ⟨i, hi, ?_⟩
  have := (hg v hv).2
  rw [hr, h0 i hi, map_smul, ← F16.Glue.geometricRepresentation_mul_apply] at this
  cases v; simp only at hr this; subst hr; subst this; rfl

theorem vx_face (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (ω : B → B →₀ ℝ)
    (hω : ∀ i j, M.geometricForm (simpleRoot j) (ω i) = if j = i then 1 / 2 else 0) (g : W) (I : Finset B) (hI : ∀ i ∈ I, χ.colour i = colF F) :
    I.image (vx cs F ω g) ∈ cpf cs χ := by
  obtain ⟨g0, h0⟩ := spec_pts cs χ F ω hω
  refine (F44.Bridge.mem_cpf_iff cs χ _).2 ⟨I.image fun i => -simpleRoot i, (F44.Bridge.mem_gammaC_iff χ _).2 ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩, g * g0⁻¹, fun v => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact (F44.Bridge.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact F44.Bridge.compat_neg_neg cs hM χ (fun e => hab (by rw [e]))
  · have e : ∀ i ∈ I, (⟨-simpleRoot i, CoxeterSystem.geometricRepresentation cs (g * g0⁻¹) (xv χ (-simpleRoot i))⟩ : CPFVtx B) = vx cs F ω g i := fun i hi => by
      rw [h0 i (hI i hi), map_smul, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]; rfl
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, e i hi⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, (e i hi).symm⟩

theorem vx_spec (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (ω : B → B →₀ ℝ) (g : W) (i : B) (hi : χ.colour i = colF F) :
    Spec χ F (vx cs F ω g i) := ⟨i, hi, rfl⟩

end Atoms2

section Count

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-! ## 4. The fixed fan of `z ↦ conj(z)` in `Y + iY` -/

theorem mem_XiOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (Y : Submodule ℝ (B →₀ ℝ))
    (c : Finset (XiVtx B)) : c ∈ XiOn cs χ ω k Y ↔ c ∈ Xi cs χ ω k ∧ ∀ v ∈ c, (xiRay χ k v).1 ∈ Y ∧ (xiRay χ k v).2 ∈ Y := by
  classical
  unfold XiOn; exact Finset.mem_filter

theorem xi_fixed (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) {v : XiVtx B} (hv : v ∈ c)
    (hT : xiT χ 1 v ∈ c) : xiT χ 1 v = v := by
  classical
  obtain ⟨b, p⟩ := v
  have e : xiT χ 1 (⟨b, p⟩ : XiVtx B) = ⟨b, Fx χ (if b then Refl.SR else Refl.S) p⟩ := by unfold xiT; rw [tmap_one]
  rw [e] at hT ⊢
  have hU := ROTCM.u1e B W M cs hM χ ω hω k hk
  have hs : ({p, Fx χ (if b then Refl.SR else Refl.S) p} : Finset (CPFVtx B)) ∈ cpf cs χ := by
    rw [← F74.xi_half_faces cs χ ω k hU b]
    refine F74.SphPerm.mem_Xi_of_subset cs χ ω k hc ?_
    intro x hx
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv
    · exact hT
  have h1 := spec_of_face cs hM χ (if b then Refl.SR else Refl.S) hs (v := p) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [spec_fixed cs hM χ _ (cpf_sub cs χ hs (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))) h1]

theorem ray_real (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) {v : XiVtx B} (hv : v ∈ c) (hT : xiT χ 1 v = v) : (xiRay χ k v).2 = 0 := by
  have h := F74.xiRay_xiT cs χ ω k hk 1 c hc v hv
  rw [hT] at h
  have h2 := congrArg Prod.snd h
  simp only [sigmaW, map_one, LinearMap.prodMap_apply, LinearMap.neg_apply, Module.End.one_apply] at h2
  exact self_eq_neg.1 h2

theorem mem_fan (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (Y : Submodule ℝ (B →₀ ℝ)) (A : Finset (AtomOf (XiVtx B))) :
    A ∈ fanOn cs χ ω k 1 Y ↔ ∃ s ∈ XiOn cs χ ω k Y, (∀ v ∈ s, xiT χ 1 v = v) ∧ A = s.image at1 := by
  have sub : ∀ s ∈ XiOn cs χ ω k Y, ∀ t ⊆ s, t ∈ XiOn cs χ ω k Y := fun s hs t hts =>
    (mem_XiOn cs χ ω k Y t).2 ⟨F74.SphPerm.mem_Xi_of_subset cs χ ω k ((mem_XiOn cs χ ω k Y s).1 hs).1 hts, fun v hv => ((mem_XiOn cs χ ω k Y s).1 hs).2 v (hts hv)⟩
  have hat : ∀ t, t ∈ atoms (XiOn cs χ ω k Y) (xiT χ 1) ↔ ∃ v, t = {v} ∧ {v} ∈ XiOn cs χ ω k Y ∧ xiT χ 1 v = v := fun t => by
    rw [F39.Shared.mem_atoms]
    constructor
    · rintro ⟨h1, ⟨v, hv⟩, h3, h4⟩
      have hF : xiT χ 1 v ∈ t := by rw [← h3]; exact Finset.mem_image_of_mem _ hv
      have hf := xi_fixed cs hM χ ω hω k hk ((mem_XiOn cs χ ω k Y t).1 h1).1 hv hF
      have hsub : ({v} : Finset (XiVtx B)) ⊆ t := Finset.singleton_subset_iff.2 hv
      exact ⟨v, (h4 {v} (sub t h1 _ hsub) hsub ⟨v, Finset.mem_singleton_self v⟩ (by rw [Finset.image_singleton, hf])).symm, sub t h1 _ hsub, hf⟩
    · rintro ⟨v, rfl, h2, h3⟩
      exact ⟨h2, ⟨v, Finset.mem_singleton_self v⟩, by rw [Finset.image_singleton, h3], fun t _ hts hne _ => (Finset.subset_singleton_iff.1 hts).resolve_left hne.ne_empty⟩
  unfold fanOn
  rw [F39.Shared.mem_orbitC]
  constructor
  · rintro ⟨h1, h2⟩
    have h : ∀ a ∈ A, ∃ v, a = at1 v ∧ xiT χ 1 v = v := fun a ha => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
      obtain ⟨v, rfl, -, hs⟩ := (hat t).1 ht
      exact ⟨v, rfl, hs⟩
    refine ⟨_, h2, fun v hv => ?_, ?_⟩
    · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨w, rfl, hs⟩ := h a ha
      rw [Finset.mem_singleton.1 hva]; exact hs
    · ext a
      constructor
      · intro ha
        obtain ⟨v, rfl, -⟩ := h a ha
        exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨_, ha, Finset.mem_singleton_self v⟩)
      · intro ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
        obtain ⟨w, rfl, -⟩ := h a ha
        rwa [Finset.mem_singleton.1 hva]
  · rintro ⟨s, hs, hsp, rfl⟩
    refine ⟨fun a ha => ?_, by rwa [bi_at1]⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    exact Finset.mem_map.2 ⟨{v}, (hat _).2 ⟨v, rfl, sub s hs _ (Finset.singleton_subset_iff.2 hv), hsp v hv⟩, rfl⟩

/-- a cone of the fixed fan in `Y + iY` has at most `dim Y` rays (`w = 1`) -/
theorem fan_card (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (Y : Submodule ℝ (B →₀ ℝ)) {A : Finset (AtomOf (XiVtx B))}
    (hA : A ∈ fanOn cs χ ω k 1 Y) : A.card ≤ Module.finrank ℝ Y := by
  obtain ⟨s, hs, hf, rfl⟩ := (mem_fan cs hM χ ω hω k hk Y A).1 hA
  obtain ⟨h1, h2⟩ := (mem_XiOn cs χ ω k Y s).1 hs
  refine Finset.card_image_le.trans ?_
  have hXI : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hli := hXI.2.2.1 s h1
  let f : s → Y := fun v => ⟨(xiRay χ k v).1, (h2 v v.2).1⟩
  have hfi : LinearIndependent ℝ f := by
    refine LinearIndependent.of_comp ((LinearMap.inl ℝ (B →₀ ℝ) (B →₀ ℝ)).comp Y.subtype) ?_
    convert hli using 1
    funext v
    exact Prod.ext rfl (ray_real cs χ ω k hk h1 v.2 (hf v v.2)).symm
  simpa using hfi.fintype_card_le_finrank

/-- a face of `dim Y` special vertices of `S` and one special vertex of `SR`, all with points in `Y`: the counts are not equal -/
theorem count_of_faces (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (Y : Submodule ℝ (B →₀ ℝ)) {s : Finset (CPFVtx B)} (hs : s ∈ cpfOn cs χ Y)
    (hsp : ∀ v ∈ s, Spec χ Refl.S v) (hc : s.card = Module.finrank ℝ Y) {u : CPFVtx B} (hu : {u} ∈ cpfOn cs χ Y) (hup : Spec χ Refl.SR u) :
    (∃ c ∈ facets (fanOn cs χ ω k 1 Y), firstCount c = Module.finrank ℝ Y) ∧ ∃ c ∈ facets (fanOn cs χ ω k 1 Y), firstCount c + 1 ≤ Module.finrank ℝ Y := by
  have hU := ROTCM.u1e B W M cs hM χ ω hω k hk
  have put : ∀ (b : Bool) (t : Finset (CPFVtx B)), t ∈ cpfOn cs χ Y → (∀ v ∈ t, Spec χ (if b then Refl.SR else Refl.S) v) →
      (t.image (XiVtx.mk b)).image at1 ∈ fanOn cs χ ω k 1 Y := fun b t ht hts => by
    obtain ⟨h1, h2⟩ := (mem_cpfOn cs χ Y t).1 ht
    refine (mem_fan cs hM χ ω hω k hk Y _).2 ⟨_, (mem_XiOn cs χ ω k Y _).2 ⟨(F74.xi_half_faces cs χ ω k hU b t).2 h1, fun v hv => ?_⟩, fun v hv => ?_, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨Y.smul_mem _ (h2 p hp), Y.smul_mem _ (h2 p hp)⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      unfold xiT
      rw [tmap_one]
      change (⟨b, Fx χ (if b then Refl.SR else Refl.S) p⟩ : XiVtx B) = _
      rw [spec_fixed cs hM χ _ (cpf_sub cs χ h1 (Finset.singleton_subset_iff.2 hp)) (hts p hp)]
  constructor
  · obtain ⟨c, hcf, hsub⟩ := F10.PureConn.facet_above (put false s hs hsp)
    refine ⟨c, hcf, le_antisymm ((Finset.card_le_card (Finset.filter_subset _ _)).trans (fan_card cs hM χ ω hω k hk Y (F10.PureConn.mem_facets'.1 hcf).1)) ?_⟩
    have hi : ((s.image (XiVtx.mk false)).image at1).card = s.card := by
      rw [Finset.card_image_of_injective _ at1_inj, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    rw [← hc, ← hi]
    refine Finset.card_le_card fun a ha => Finset.mem_filter.2 ⟨hsub ha, fun v hv => ?_⟩
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv'
    rw [Finset.mem_singleton.1 hv]
  · obtain ⟨c, hcf, hsub⟩ := F10.PureConn.facet_above (put true {u} hu (by simpa using hup))
    have hm : at1 (⟨true, u⟩ : XiVtx B) ∈ c := hsub (by simp)
    refine ⟨c, hcf, le_trans ?_ (fan_card cs hM χ ω hω k hk Y (F10.PureConn.mem_facets'.1 hcf).1)⟩
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := (Finset.mem_filter.1 (h hm)).2 ⟨true, u⟩ (Finset.mem_singleton_self _)
    simp at this

end Count

/-! ## 5. The groups of type `A_n` act on `n + 1` vectors by permutations -/

section Model

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)}

/-- `u j` are the vectors `e_j - (1/(n+1)) Σ e_i`, in the coordinates of the simple roots -/
structure Vecs (M : CoxeterMatrix (Fin n)) (u : Fin (n + 1) → (Fin n →₀ ℝ)) : Prop where
  root : ∀ i : Fin n, simpleRoot i = u i.castSucc - u i.succ
  frm : ∀ (i : Fin n) j, M.geometricForm (simpleRoot i) (u j) = ((if j = i.castSucc then 1 else 0) - if j = i.succ then 1 else 0) / 2

variable {u : Fin (n + 1) → (Fin n →₀ ℝ)}

theorem Vecs.act (h : Vecs M u) (cs : CoxeterSystem M W) (i : Fin n) (j : Fin (n + 1)) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (u j) = u (Equiv.swap i.castSucc i.succ j) := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  rw [F16.Glue.geometricRepresentation_simple_apply, h.frm]
  by_cases h1 : j = i.castSucc
  · subst h1
    rw [Equiv.swap_apply_left, h.root]; simp [hne]
  · by_cases h2 : j = i.succ
    · subst h2
      rw [Equiv.swap_apply_right, h.root]; simp only [hne.symm, ite_true, ite_false]; module
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]

theorem Vecs.perm (h : Vecs M u) (cs : CoxeterSystem M W) (g : W) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, CoxeterSystem.geometricRepresentation cs g (u j) = u (σ j) := by
  induction g using cs.simple_induction_left with
  | one => exact ⟨1, fun j => by simp⟩
  | mul_simple_left g i ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨Equiv.swap i.castSucc i.succ * σ, fun j => by rw [F16.Glue.geometricRepresentation_mul_apply, hσ, h.act]; rfl⟩

theorem Vecs.fin (h : Vecs M u) (cs : CoxeterSystem M W) : Finite W := by
  choose σ hσ using h.perm cs
  refine Finite.of_injective σ fun g g' e => F16.Glue.geometricRepresentation_injective cs ?_
  refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
  change CoxeterSystem.geometricRepresentation cs g (simpleRoot i) = CoxeterSystem.geometricRepresentation cs g' (simpleRoot i)
  rw [h.root, map_sub, map_sub, hσ, hσ, hσ, hσ, e]

theorem Vecs.inj (h : Vecs M u) : Function.Injective u := by
  intro j k e
  by_contra hne
  have hf : ∀ i : Fin n, ((if j = i.castSucc then (1:ℝ) else 0) - if j = i.succ then 1 else 0) = (if k = i.castSucc then 1 else 0) - if k = i.succ then 1 else 0 := fun i => by
    have h1 := h.frm i j
    rw [e, h.frm i k] at h1
    linarith
  -- the smaller of the two indices is a `castSucc`
  wlog hlt : j < k generalizing j k
  · exact this e.symm (Ne.symm hne) (fun i => (hf i).symm) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hj : (j : ℕ) < n := by have := k.isLt; have : (j : ℕ) < k := hlt; omega
  have := hf ⟨j, hj⟩
  have e1 : j = (⟨j, hj⟩ : Fin n).castSucc := by ext; rfl
  have n1 : ¬ j = (⟨j, hj⟩ : Fin n).succ := fun h => by have := congrArg Fin.val h; simp at this
  have n2 : ¬ k = (⟨j, hj⟩ : Fin n).castSucc := fun h => hne (e1.trans h.symm)
  rw [ite_eq_left e1, ite_eq_right n1, ite_eq_right n2] at this
  split_ifs at this <;> norm_num at this

end Model

theorem mem_flat1 {B : Type} (M : CoxeterMatrix B) (r v : B →₀ ℝ) : v ∈ R3EVEN.flat M {r} ↔ M.geometricForm r v = 0 := by
  change (∀ s ∈ ({r} : Set (B →₀ ℝ)), M.geometricForm s v = 0) ↔ _
  simp

theorem simpleRoot_root {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) : ({simpleRoot i} : Set (B →₀ ℝ)) ⊆ roots cs := by
  rintro _ rfl; exact ⟨1, i, by simp⟩

/-! ### `A₃` -/

noncomputable def u3 (j : Fin 4) : Fin 3 →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (![![3/4, 1/2, 1/4], ![-1/4, 1/2, 1/4], ![-1/4, -1/2, 1/4], ![-1/4, -1/2, -3/4]] j)

theorem formA3 (i : Fin 3) (v : Fin 3 →₀ ℝ) : (CoxeterMatrix.A 3).geometricForm (simpleRoot i) v =
    ![v 0 - v 1 / 2, v 1 - v 0 / 2 - v 2 / 2, v 2 - v 1 / 2] i := by
  have hv : v = v 0 • simpleRoot 0 + v 1 • simpleRoot 1 + v 2 • simpleRoot 2 := by
    ext j; fin_cases j <;> simp [simpleRoot]
  have hg : ∀ i j : Fin 3, (CoxeterMatrix.A 3).geometricForm (simpleRoot i) (simpleRoot j) = if i = j then 1 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1/2 else 0 := by
    intro i j
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    fin_cases i <;> fin_cases j <;> norm_num [CoxeterMatrix.A, Real.cos_pi_div_three, Real.cos_pi_div_two]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, hg, smul_eq_mul]
  fin_cases i <;> simp <;> ring

theorem vecs3 : Vecs (CoxeterMatrix.A 3) u3 := by
  constructor
  · intro i; ext j; fin_cases i <;> fin_cases j <;> norm_num [u3, simpleRoot, Fin.castSucc, Fin.succ, Finsupp.single_apply]
  · intro i j; rw [formA3]; fin_cases i <;> fin_cases j <;> norm_num [u3, Fin.castSucc, Fin.succ, Fin.ext_iff]

theorem irrA3 : IsIrreducible (CoxeterMatrix.A 3) := by
  refine ⟨⟨0⟩, ?_⟩
  have h01 : (coxeterGraph (CoxeterMatrix.A 3)).Adj 0 1 := by simp [coxeterGraph, CoxeterMatrix.A]
  have h12 : (coxeterGraph (CoxeterMatrix.A 3)).Adj 1 2 := by simp [coxeterGraph, CoxeterMatrix.A]
  have : Nonempty (Fin 3) := ⟨0⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have key : ∀ a : Fin 3, (coxeterGraph (CoxeterMatrix.A 3)).Reachable 0 a := by
    intro a; fin_cases a
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (key a).symm.trans (key b)

/-- the fundamental weights (halved) -/
noncomputable def om3 : Fin 3 → (Fin 3 →₀ ℝ) := ![u3 0, u3 0 + u3 1, -u3 3]

theorem om3_frm (i j : Fin 3) : (CoxeterMatrix.A 3).geometricForm (simpleRoot j) (om3 i) = if j = i then 1 / 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [om3, vecs3.frm, Fin.castSucc, Fin.succ, Fin.ext_iff] <;> norm_num

theorem flat3 (j : Fin 4) (e : ℝ) (he : e ≠ 0) : e • u3 j ∈ R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0} ↔ j = 2 ∨ j = 3 := by
  rw [mem_flat1, map_smul, vecs3.frm, smul_eq_mul, mul_eq_zero, or_iff_right he]
  fin_cases j <;> norm_num [Fin.castSucc, Fin.succ, Fin.ext_iff]

/-! ### `A₂` -/

noncomputable def u2 (j : Fin 3) : Fin 2 →₀ ℝ := Finsupp.equivFunOnFinite.symm (![![2/3, 1/3], ![-1/3, 1/3], ![-1/3, -2/3]] j)

theorem formA2 (i : Fin 2) (v : Fin 2 →₀ ℝ) : (CoxeterMatrix.A 2).geometricForm (simpleRoot i) v = ![v 0 - v 1 / 2, v 1 - v 0 / 2] i := by
  have hv : v = v 0 • simpleRoot 0 + v 1 • simpleRoot 1 := by
    ext j; fin_cases j <;> simp [simpleRoot]
  have hg : ∀ i j : Fin 2, (CoxeterMatrix.A 2).geometricForm (simpleRoot i) (simpleRoot j) = if i = j then 1 else -1/2 := by
    intro i j
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    fin_cases i <;> fin_cases j <;> norm_num [CoxeterMatrix.A, Real.cos_pi_div_three]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, hg, smul_eq_mul]
  fin_cases i <;> simp <;> ring

theorem vecs2 : Vecs (CoxeterMatrix.A 2) u2 := by
  constructor
  · intro i; ext j; fin_cases i <;> fin_cases j <;> norm_num [u2, simpleRoot, Fin.castSucc, Fin.succ, Finsupp.single_apply]
  · intro i j; rw [formA2]; fin_cases i <;> fin_cases j <;> norm_num [u2, Fin.castSucc, Fin.succ, Fin.ext_iff]

theorem irrA2 : IsIrreducible (CoxeterMatrix.A 2) := by
  refine ⟨⟨0⟩, ?_⟩
  have h01 : (coxeterGraph (CoxeterMatrix.A 2)).Adj 0 1 := by simp [coxeterGraph, CoxeterMatrix.A]
  have : Nonempty (Fin 2) := ⟨0⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have key : ∀ a : Fin 2, (coxeterGraph (CoxeterMatrix.A 2)).Reachable 0 a := by
    intro a; fin_cases a
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
  exact (key a).symm.trans (key b)

noncomputable def om2 : Fin 2 → (Fin 2 →₀ ℝ) := ![u2 0, -u2 2]

theorem om2_frm (i j : Fin 2) : (CoxeterMatrix.A 2).geometricForm (simpleRoot j) (om2 i) = if j = i then 1 / 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [om2, vecs2.frm, Fin.castSucc, Fin.succ, Fin.ext_iff] <;> norm_num

theorem flat_rank {n : ℕ} (M : CoxeterMatrix (Fin (n + 1))) (hM : M.geometricForm (simpleRoot 0) (simpleRoot 0) = 1) :
    Module.finrank ℝ (R3EVEN.flat M {simpleRoot 0}) = n := by
  have he : R3EVEN.flat M {simpleRoot 0} = LinearMap.ker (M.geometricForm (simpleRoot 0)) := by
    ext v; rw [mem_flat1, LinearMap.mem_ker]
  have hr : LinearMap.range (M.geometricForm (simpleRoot 0)) = ⊤ := LinearMap.range_eq_top.2 fun r => ⟨r • simpleRoot 0, by simp [hM]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (M.geometricForm (simpleRoot 0))
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_finsupp_self, Fintype.card_fin] at h
  rw [he]; omega

theorem colour_ne {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i j : B} (h : M i j = 3) :
    χ.colour i ≠ χ.colour j := by
  intro e
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by rw [(χ.comm i j e).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
  have := (F2.CoxGeom.CoxeterSystem.simple_mul_simple_pow_eq_one_iff cs i j 2).1 h2
  rw [h] at this; norm_num at this

theorem sg_ne (F : Refl) : sg F ≠ 0 := by cases F <;> norm_num [sg]

theorem sub_pair {V : Type} [DecidableEq V] {s : Finset V} {a b : V} (h : s ⊆ {a, b}) : s = ∅ ∨ s = {a} ∨ s = {b} ∨ s = {a, b} := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · exact Or.inr (Or.inr (Or.inr (h.antisymm (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)))))
  · exact Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx => by
      rcases Finset.mem_insert.1 (h hx) with e | e
      · exact Finset.mem_singleton.2 e
      · exact absurd (Finset.mem_singleton.1 e ▸ hx) hb) (Finset.singleton_subset_iff.2 ha)))
  · exact Or.inr (Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx => by
      rcases Finset.mem_insert.1 (h hx) with e | e
      · exact absurd (e ▸ hx) ha
      · exact e) (Finset.singleton_subset_iff.2 hb))))
  · refine Or.inl (Finset.eq_empty_of_forall_notMem fun x hx => ?_)
    rcases Finset.mem_insert.1 (h hx) with e | e
    · exact ha (e ▸ hx)
    · exact hb (Finset.mem_singleton.1 e ▸ hx)

section A3

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs)

/-- the special vertices with the labels `-α₀` and `-α₂` -/
noncomputable def vP (F : Refl) (j : Fin 4) : CPFVtx (Fin 3) := ⟨-simpleRoot 0, sg F • u3 j⟩
noncomputable def vR (F : Refl) (j : Fin 4) : CPFVtx (Fin 3) := ⟨-simpleRoot 2, sg F • -u3 j⟩
/-- the special vertices with the label `-α₁` -/
noncomputable def vT (F : Refl) (i j : Fin 4) : CPFVtx (Fin 3) := ⟨-simpleRoot 1, sg F • (u3 i + u3 j)⟩

theorem act3 (i : Fin 3) (j : Fin 4) : CoxeterSystem.geometricRepresentation cs (cs.simple i) (u3 j) = u3 (Equiv.swap i.castSucc i.succ j) := vecs3.act cs i j

theorem R_flat (F : Refl) (j : Fin 4) : (vR F j).pt ∈ R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0} ↔ j = 2 ∨ j = 3 := by
  change sg F • -u3 j ∈ _ ↔ _
  rw [smul_neg, ← neg_smul]; exact flat3 j _ (neg_ne_zero.2 (sg_ne F))

theorem P_flat (F : Refl) (j : Fin 4) : (vP F j).pt ∈ R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0} ↔ j = 2 ∨ j = 3 := flat3 j _ (sg_ne F)

theorem ends_faces (F : Refl) (h0 : χ.colour 0 = colF F) (h2 : χ.colour 2 = colF F) :
    {vP F 2, vR F 3} ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}) ∧ {vP F 3, vR F 2} ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}) := by
  have hI : ∀ i ∈ ({0, 2} : Finset (Fin 3)), χ.colour i = colF F := by simp [h0, h2]
  constructor
  · refine (mem_cpfOn cs χ _ _).2 ⟨?_, ?_⟩
    · have := vx_face cs irrA3 χ F om3 om3_frm (cs.simple 1 * cs.simple 0) {0, 2} hI
      rw [Finset.image_insert, Finset.image_singleton] at this
      convert this using 2
      · simp only [vP, vx, om3, F16.Glue.geometricRepresentation_mul_apply, Matrix.cons_val_zero, act3]; rfl
      · simp only [vR, vx, om3, F16.Glue.geometricRepresentation_mul_apply, Matrix.cons_val, map_neg, act3]; rfl
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact (P_flat F 2).2 (Or.inl rfl)
      · rw [Finset.mem_singleton.1 hv]; exact (R_flat F 3).2 (Or.inr rfl)
  · refine (mem_cpfOn cs χ _ _).2 ⟨?_, ?_⟩
    · have := vx_face cs irrA3 χ F om3 om3_frm (cs.simple 2 * (cs.simple 1 * cs.simple 0)) {0, 2} hI
      rw [Finset.image_insert, Finset.image_singleton] at this
      convert this using 2
      · simp only [vP, vx, om3, F16.Glue.geometricRepresentation_mul_apply, Matrix.cons_val_zero, act3]; rfl
      · simp only [vR, vx, om3, F16.Glue.geometricRepresentation_mul_apply, Matrix.cons_val, map_neg, act3]; rfl
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact (P_flat F 3).2 (Or.inr rfl)
      · rw [Finset.mem_singleton.1 hv]; exact (R_flat F 2).2 (Or.inl rfl)

theorem ends_sub (F : Refl) (h1 : χ.colour 1 ≠ colF F) {s : Finset (CPFVtx (Fin 3))} (hs : s ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}))
    (hsp : ∀ v ∈ s, Spec χ F v) : s ⊆ {vP F 2, vR F 3} ∨ s ⊆ {vP F 3, vR F 2} := by
  obtain ⟨hs1, hs2⟩ := (mem_cpfOn cs χ _ s).1 hs
  obtain ⟨g, hg⟩ := spec_face cs χ F om3 om3_frm hs1 hsp
  obtain ⟨σ, hσ⟩ := vecs3.perm cs g
  have hne : σ 0 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
  have hv : ∀ v ∈ s, (v = vP F (σ 0) ∧ (σ 0 = 2 ∨ σ 0 = 3)) ∨ (v = vR F (σ 3) ∧ (σ 3 = 2 ∨ σ 3 = 3)) := fun v hv => by
    obtain ⟨i, hi, he⟩ := hg v hv
    have hY := hs2 v hv
    fin_cases i
    · have e : v = vP F (σ 0) := by rw [he, vP, ← hσ]; rfl
      exact Or.inl ⟨e, (P_flat F _).1 (e ▸ hY)⟩
    · exact absurd hi h1
    · have e : v = vR F (σ 3) := by rw [he, vR, ← hσ, ← map_neg]; rfl
      exact Or.inr ⟨e, (R_flat F _).1 (e ▸ hY)⟩
  by_cases hc : σ 0 = 2 ∨ σ 3 = 3
  · refine Or.inl fun v h => ?_
    rcases hv v h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · have : σ 0 = 2 := by rcases hc with h | h; exact h; rcases h' with h'' | h''; exact h''; exact absurd (h''.trans h.symm) hne
      rw [this]; simp
    · have : σ 3 = 3 := by rcases hc with h | h; swap; exact h; rcases h' with h'' | h''; exact absurd (h.trans h''.symm) hne; exact h''
      rw [this]; simp
  · obtain ⟨n1, n2⟩ := not_or.1 hc
    refine Or.inr fun v h => ?_
    rcases hv v h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · rw [h'.resolve_left n1]; simp
    · rw [h'.resolve_right n2]; simp

theorem neg_simple_inj {i j : Fin 3} (h : (-simpleRoot i : Fin 3 →₀ ℝ) = -simpleRoot j) : i = j := by
  have := neg_injective h
  exact (Finsupp.single_left_injective one_ne_zero) this

theorem ends_K (F : Refl) (h0 : χ.colour 0 = colF F) (h1 : χ.colour 1 ≠ colF F) (h2 : χ.colour 2 = colF F) :
    ∃ a b c d, [a, b, c, d].Nodup ∧ KOn cs χ F 1 (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}) = {∅, {a}, {b}, {c}, {d}, {a, b}, {c, d}} := by
  obtain ⟨f1, f2⟩ := ends_faces cs χ F h0 h2
  have hP : ∀ i j, vP F i = vP F j → i = j := fun i j h => vecs3.inj (smul_right_injective _ (sg_ne F) (congrArg CPFVtx.pt h))
  have hR : ∀ i j, vR F i = vR F j → i = j := fun i j h => vecs3.inj (neg_injective (smul_right_injective _ (sg_ne F) (congrArg CPFVtx.pt h)))
  have hPR : ∀ i j, vP F i ≠ vR F j := fun i j h => absurd (neg_simple_inj (congrArg CPFVtx.root h)) (by decide)
  refine ⟨at1 (vP F 2), at1 (vR F 3), at1 (vP F 3), at1 (vR F 2), ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h => hPR _ _ (at1_inj h), fun h => absurd (hP _ _ (at1_inj h)) (by decide), fun h => hPR _ _ (at1_inj h)⟩,
      ⟨fun h => hPR _ _ (at1_inj h).symm, fun h => absurd (hR _ _ (at1_inj h)) (by decide)⟩, fun h => hPR _ _ (at1_inj h)⟩
  · have sp : ∀ v, (v = vP F 2 ∨ v = vR F 3 ∨ v = vP F 3 ∨ v = vR F 2) → Spec χ F v := by
      rintro v (rfl | rfl | rfl | rfl)
      · exact ⟨0, h0, rfl⟩
      · exact ⟨2, h2, rfl⟩
      · exact ⟨0, h0, rfl⟩
      · exact ⟨2, h2, rfl⟩
    have down : ∀ s t, s ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}) → t ⊆ s → t ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}) := fun s t hs hts => by
      obtain ⟨a, b⟩ := (mem_cpfOn cs χ _ s).1 hs
      exact (mem_cpfOn cs χ _ t).2 ⟨cpf_sub cs χ a hts, fun v hv => b v (hts hv)⟩
    ext A
    rw [mem_KOn cs irrA3 χ F]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨s, hs, hsp, rfl⟩
      rcases ends_sub cs χ F h1 hs hsp with h | h <;> rcases sub_pair h with rfl | rfl | rfl | rfl <;> simp
    · have mk : ∀ s : Finset (CPFVtx (Fin 3)), s ⊆ {vP F 2, vR F 3} ∨ s ⊆ {vP F 3, vR F 2} → ∃ s' ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}), (∀ v ∈ s', Spec χ F v) ∧ s.image at1 = s'.image at1 := by
        rintro s (h | h)
        · exact ⟨s, down _ _ f1 h, fun v hv => sp v (by have := h hv; simp at this; tauto), rfl⟩
        · exact ⟨s, down _ _ f2 h, fun v hv => sp v (by have := h hv; simp at this; tauto), rfl⟩
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simpa using mk ∅ (by simp)
      · simpa using mk {vP F 2} (by simp)
      · simpa using mk {vR F 3} (by simp)
      · simpa using mk {vP F 3} (by simp)
      · simpa using mk {vR F 2} (by simp)
      · simpa using mk {vP F 2, vR F 3} (by simp)
      · simpa using mk {vP F 3, vR F 2} (by simp)

theorem mid_faces (F : Refl) (h1 : χ.colour 1 = colF F) :
    {vT F 0 1} ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}) ∧ {vT F 2 3} ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}) := by
  have hI : ∀ i ∈ ({1} : Finset (Fin 3)), χ.colour i = colF F := by simp [h1]
  have hY : ∀ i j : Fin 4, (CoxeterMatrix.A 3).geometricForm (simpleRoot 0) (u3 i + u3 j) = 0 → (vT F i j).pt ∈ R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0} := fun i j h => by
    rw [mem_flat1]; change (CoxeterMatrix.A 3).geometricForm (simpleRoot 0) (sg F • (u3 i + u3 j)) = 0; rw [map_smul, h, smul_zero]
  constructor
  · refine (mem_cpfOn cs χ _ _).2 ⟨?_, ?_⟩
    · have := vx_face cs irrA3 χ F om3 om3_frm 1 {1} hI
      rw [Finset.image_singleton] at this
      convert this using 2
      simp [vT, vx, om3]
    · intro v hv
      rw [Finset.mem_singleton.1 hv]; exact hY 0 1 (by rw [map_add, vecs3.frm, vecs3.frm]; norm_num [Fin.castSucc, Fin.succ, Fin.ext_iff])
  · refine (mem_cpfOn cs χ _ _).2 ⟨?_, ?_⟩
    · have := vx_face cs irrA3 χ F om3 om3_frm (cs.simple 1 * (cs.simple 0 * (cs.simple 2 * cs.simple 1))) {1} hI
      rw [Finset.image_singleton] at this
      convert this using 2
      simp only [vT, vx, om3, F16.Glue.geometricRepresentation_mul_apply, Matrix.cons_val, map_add, act3]; rfl
    · intro v hv
      rw [Finset.mem_singleton.1 hv]; exact hY 2 3 (by rw [map_add, vecs3.frm, vecs3.frm]; norm_num [Fin.castSucc, Fin.succ, Fin.ext_iff])

theorem mid_sub (F : Refl) (h0 : χ.colour 0 ≠ colF F) (h2 : χ.colour 2 ≠ colF F) {s : Finset (CPFVtx (Fin 3))}
    (hs : s ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0})) (hsp : ∀ v ∈ s, Spec χ F v) : s ⊆ {vT F 0 1} ∨ s ⊆ {vT F 2 3} := by
  obtain ⟨hs1, hs2⟩ := (mem_cpfOn cs χ _ s).1 hs
  obtain ⟨g, hg⟩ := spec_face cs χ F om3 om3_frm hs1 hsp
  obtain ⟨σ, hσ⟩ := vecs3.perm cs g
  have hne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have hv : ∀ v ∈ s, v = vT F (σ 0) (σ 1) := fun v hv => by
    obtain ⟨i, hi, he⟩ := hg v hv
    fin_cases i
    · exact absurd hi h0
    · rw [he, vT, ← hσ, ← hσ, ← map_add]; rfl
    · exact absurd hi h2
  have hsw : ∀ i j, vT F i j = vT F j i := fun i j => by unfold vT; rw [add_comm]
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hvs⟩
  · simp
  · have hY := hs2 v hvs
    rw [hv v hvs, mem_flat1] at hY
    change (CoxeterMatrix.A 3).geometricForm (simpleRoot 0) (sg F • (u3 (σ 0) + u3 (σ 1))) = 0 at hY
    rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (sg_ne F), map_add, vecs3.frm, vecs3.frm] at hY
    have hx : vT F (σ 0) (σ 1) = vT F 0 1 ∨ vT F (σ 0) (σ 1) = vT F 2 3 := by
      have hc : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) := by
        generalize σ 0 = i at hY hne
        generalize σ 1 = j at hY hne
        clear hv hσ hg hs2 hs1 hs hsp hvs
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hne
          | decide
          | (exfalso; norm_num [Fin.castSucc, Fin.succ, Fin.ext_iff] at hY)
      rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact Or.inl rfl
      · exact Or.inl (hsw _ _)
      · exact Or.inr rfl
      · exact Or.inr (hsw _ _)
    rcases hx with e | e
    · exact Or.inl fun w hw => by rw [hv w hw, e]; simp
    · exact Or.inr fun w hw => by rw [hv w hw, e]; simp

theorem mid_K (F : Refl) (h0 : χ.colour 0 ≠ colF F) (h1 : χ.colour 1 = colF F) (h2 : χ.colour 2 ≠ colF F) :
    ∃ a b, a ≠ b ∧ KOn cs χ F 1 (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}) = {∅, {a}, {b}} := by
  obtain ⟨f1, f2⟩ := mid_faces cs χ F h1
  refine ⟨at1 (vT F 0 1), at1 (vT F 2 3), fun h => ?_, ?_⟩
  · have h := smul_right_injective _ (sg_ne F) (congrArg CPFVtx.pt (at1_inj h))
    have := congrArg (fun v : Fin 3 →₀ ℝ => v 1) h
    norm_num [u3] at this
  · have he : (∅ : Finset (CPFVtx (Fin 3))) ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 3) {simpleRoot 0}) :=
      (mem_cpfOn cs χ _ _).2 ⟨cpf_sub cs χ ((mem_cpfOn cs χ _ _).1 f1).1 (by simp), by simp⟩
    ext A
    rw [mem_KOn cs irrA3 χ F]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨s, hs, hsp, rfl⟩
      rcases mid_sub cs χ F h0 h2 hs hsp with h | h <;> rw [Finset.subset_singleton_iff] at h <;> rcases h with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨∅, he, by simp, by simp⟩
      · exact ⟨_, f1, fun v hv => ⟨1, h1, by rw [Finset.mem_singleton.1 hv]; rfl⟩, by simp⟩
      · exact ⟨_, f2, fun v hv => ⟨1, h1, by rw [Finset.mem_singleton.1 hv]; rfl⟩, by simp⟩

theorem cols3 : χ.colour 0 = !χ.colour 1 ∧ χ.colour 2 = !χ.colour 1 := by
  have h1 := colour_ne cs χ (i := 0) (j := 1) (by simp [CoxeterMatrix.A])
  have h2 := colour_ne cs χ (i := 2) (j := 1) (by simp [CoxeterMatrix.A])
  revert h1 h2
  cases χ.colour 0 <;> cases χ.colour 1 <;> cases χ.colour 2 <;> simp

end A3

theorem p_witness : WITNESS := by
  intro W _ _ cs χ Y F₁ F₂
  obtain ⟨c0, c2⟩ := cols3 cs χ
  have hr : Module.finrank ℝ Y = 2 := flat_rank _ (by rw [formA3]; simp [simpleRoot])
  have k1 : ∃ a b c d, [a, b, c, d].Nodup ∧ KOn cs χ F₁ 1 Y = {∅, {a}, {b}, {c}, {d}, {a, b}, {c, d}} := by
    cases h : χ.colour 1 <;> simp only [F₁, h] <;> rw [h] at c0 c2
    · exact ends_K cs χ Refl.SR c0 (by simp [h, colF]) c2
    · exact ends_K cs χ Refl.S c0 (by simp [h, colF]) c2
  have k2 : ∃ a b, a ≠ b ∧ KOn cs χ F₂ 1 Y = {∅, {a}, {b}} := by
    cases h : χ.colour 1 <;> simp only [F₂, h] <;> rw [h] at c0 c2
    · exact mid_K cs χ Refl.S (by simp [c0, colF]) h (by simp [c2, colF])
    · exact mid_K cs χ Refl.SR (by simp [c0, colF]) h (by simp [c2, colF])
  refine ⟨k1, ?_, k2, fun h ω hω k hk => ?_⟩
  · obtain ⟨a, b, c, d, hn, hK⟩ := k1
    exact two_edges hn hK
  · rw [h] at c0 c2
    have f := (ends_faces cs χ Refl.S c0 c2).1
    have := count_of_faces cs irrA3 χ ω hω k hk Y f (fun v hv => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ⟨0, c0, rfl⟩
      · rw [Finset.mem_singleton.1 hv]; exact ⟨2, c2, rfl⟩)
      (by rw [hr, Finset.card_pair fun h => absurd (neg_simple_inj (congrArg CPFVtx.root h)) (by decide)]) (mid_faces cs χ Refl.SR h).1 ⟨1, h, rfl⟩
    rw [hr] at this
    exact ⟨this.1, this.2.imp fun c hc => ⟨hc.1, by have := hc.2; omega⟩⟩

theorem p_witness2 : WITNESS2 := by
  intro W _ _ cs χ ω hω k hk
  have hr : Module.finrank ℝ (R3EVEN.flat (CoxeterMatrix.A 2) {simpleRoot 0}) = 1 := flat_rank _ (by rw [formA2]; simp [simpleRoot])
  have hc := colour_ne cs χ (i := 0) (j := 1) (by simp [CoxeterMatrix.A])
  have hf : ∀ (F : Refl) (i : Fin 2), χ.colour i = colF F → ∃ v, {v} ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 2) {simpleRoot 0}) ∧ Spec χ F v := fun F i hi => by
    have hY : ∀ e : ℝ, e • u2 2 ∈ R3EVEN.flat (CoxeterMatrix.A 2) {simpleRoot 0} := fun e => by
      rw [mem_flat1, map_smul, vecs2.frm]; norm_num [Fin.castSucc, Fin.succ, Fin.ext_iff]
    fin_cases i
    · refine ⟨vx cs F om2 (cs.simple 1 * cs.simple 0) 0, (mem_cpfOn cs χ _ _).2 ⟨by simpa using vx_face cs irrA2 χ F om2 om2_frm (cs.simple 1 * cs.simple 0) {0} (by simpa using hi), fun v hv => ?_⟩, vx_spec cs χ F om2 _ 0 hi⟩
      rw [Finset.mem_singleton.1 hv]
      have e : (vx cs F om2 (cs.simple 1 * cs.simple 0) 0).pt = sg F • u2 2 := by
        simp only [vx, om2, F16.Glue.geometricRepresentation_mul_apply, Matrix.cons_val_zero, vecs2.act]; rfl
      rw [e]; exact hY _
    · refine ⟨vx cs F om2 1 1, (mem_cpfOn cs χ _ _).2 ⟨by simpa using vx_face cs irrA2 χ F om2 om2_frm 1 {1} (by simpa using hi), fun v hv => ?_⟩, vx_spec cs χ F om2 _ 1 hi⟩
      rw [Finset.mem_singleton.1 hv]
      have e : (vx cs F om2 1 1).pt = (-sg F) • u2 2 := by simp [vx, om2]
      rw [e]; exact hY _
  have hS : ∃ v, {v} ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 2) {simpleRoot 0}) ∧ Spec χ Refl.S v := by
    cases h : χ.colour 0
    · exact hf Refl.S 0 h
    · exact hf Refl.S 1 (by rw [h] at hc; simpa [colF] using hc)
  have hSR : ∃ v, {v} ∈ cpfOn cs χ (R3EVEN.flat (CoxeterMatrix.A 2) {simpleRoot 0}) ∧ Spec χ Refl.SR v := by
    cases h : χ.colour 0
    · exact hf Refl.SR 1 (by rw [h] at hc; simpa [colF] using hc)
    · exact hf Refl.SR 0 h
  obtain ⟨v, hv, hvs⟩ := hS
  obtain ⟨u, hu, hus⟩ := hSR
  have := count_of_faces cs irrA2 χ ω hω k hk _ hv (fun x hx => by rwa [Finset.mem_singleton.1 hx]) (by rw [hr, Finset.card_singleton]) hu hus
  rw [hr] at this
  exact ⟨this.1, this.2.imp fun c hc => ⟨hc.1, by have := hc.2; omega⟩⟩

/-- the two colourings of the standard system of type `A₃` -/
def chi3 (b : Bool) : Bicolouring (CoxeterMatrix.A 3).toCoxeterSystem where
  colour i := if i = 1 then b else !b
  comm i j h := by
    have hc : i = j ∨ (CoxeterMatrix.A 3) i j = 2 := by
      cases b <;> fin_cases i <;> fin_cases j <;> simp [CoxeterMatrix.A] at h ⊢
    rcases hc with rfl | hc
    · exact Commute.refl _
    · let D := (CoxeterMatrix.A 3).toCoxeterSystem
      have h2 := (F2.CoxGeom.CoxeterSystem.simple_mul_simple_pow_eq_one_iff D i j 2).2 (by rw [hc])
      rw [pow_two] at h2
      have h3 := inv_eq_of_mul_eq_one_right h2
      rw [mul_inv_rev, D.inv_simple, D.inv_simple] at h3
      exact h3.symm

theorem p_cm (F : Refl) : ¬ CMFlat F := by
  intro h
  have : Finite (CoxeterMatrix.A 3).Group := vecs3.fin (CoxeterMatrix.A 3).toCoxeterSystem
  have hw := p_witness _ (CoxeterMatrix.A 3).toCoxeterSystem (chi3 (!colF F))
  have hF : (if (chi3 (!colF F)).colour 1 then Refl.S else Refl.SR) = F := by cases F <;> simp [chi3, colF]
  have h2 := hw.2.1
  rw [hF] at h2
  exact h2 (h _ _ _ _ irrA3 _ _ (simpleRoot_root _ 0) 1 (fun v hv => by simpa using hv))

theorem p_count : ¬ CountFlat := by
  intro h
  have : Finite (CoxeterMatrix.A 3).Group := vecs3.fin (CoxeterMatrix.A 3).toCoxeterSystem
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights (CoxeterMatrix.A 3).toCoxeterSystem
  obtain ⟨k, hk⟩ := F78.decorationExists_glue _ _ _ (CoxeterMatrix.A 3).toCoxeterSystem irrA3 (chi3 true)
  obtain ⟨⟨c, hc, h1⟩, c', hc', h2⟩ := (p_witness _ (CoxeterMatrix.A 3).toCoxeterSystem (chi3 true)).2.2.2 rfl ω hω k hk
  obtain ⟨r, hr⟩ := h _ _ _ _ irrA3 (chi3 true) _ (simpleRoot_root _ 0) 1 (fun v hv => by simpa using hv) ω hω k hk
  have e1 := hr c hc
  have e2 := hr c' hc'
  omega

theorem unitProof_SXFLAT : UNIT_SXFLAT := ⟨p_witness, p_cm Refl.S, p_cm Refl.SR, p_count, p_witness2⟩

end SXFLAT
