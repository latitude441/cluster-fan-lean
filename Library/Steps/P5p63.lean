/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n
public import Library.Base002.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5P63

open F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The colour of `J(F)`: white (`false`) for `F = S`, black (`true`) for `F = SR`. -/
def jcol : Refl → Bool
  | Refl.S => false
  | Refl.SR => true

/-- The colour slice of the Coxeter complex: the faces all of whose vertices have colour `b`. -/
noncomputable def sliceP63 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    Finset (Finset (F2.CoxVertex cs)) :=
  (F2.coxeterComplex cs).filter fun σ => ∀ v ∈ σ, χ.colour v.1 = b

/-- `Σ_w` on the vertices of type in `J(F)`: the faces of the slice all of whose vertices are fixed by `w`. -/
noncomputable def fixedSlice [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (w : W) :
    Finset (Finset (F2.CoxVertex cs)) :=
  (sliceP63 cs χ (jcol F)).filter fun σ => ∀ v ∈ σ, w • v.2 = v.2

/-- `w` has no eigenvalue `-1` on the reflection representation. -/
def NoMinusOne (cs : CoxeterSystem M W) (w : W) : Prop :=
  ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w v = -v → v = 0

/-- Proposition 6.3 (night), the atoms. -/
def P63A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (F : Refl) (w : W), NoMinusOne cs w →
      ∀ A ∈ atoms (cpf cs χ) (Tmap χ F w), ∃ (j : B) (y : B →₀ ℝ), χ.colour j = jcol F ∧
        A = {(⟨-simpleRoot j, y⟩ : CPFVtx B)} ∧ CoxeterSystem.geometricRepresentation cs w y = y

/-- Proposition 6.3 (night), the isomorphism. -/
def P63B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (F : Refl) (w : W), NoMinusOne cs w →
      ∀ [LinearOrder (F2.CoxVertex cs)], SimpIso (Kfw cs χ F w) (fixedSlice cs χ F w)

/-- Proposition 6.3 (night), "in particular": dependence on `Fix(w)` up to `W` only. -/
def P63C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (F : Refl) (w w' g : W), NoMinusOne cs w → NoMinusOne cs w' →
      (∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w' v = v ↔ CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g⁻¹ v) = CoxeterSystem.geometricRepresentation cs g⁻¹ v) →
      SimpIso (Kfw cs χ F w) (Kfw cs χ F w')

def UNIT_P5P63 : Prop := P63A ∧ P63B ∧ P63C

end P5P63

namespace HXP5P63Aux

open F16 P5P63 Classical

attribute [local instance] CPFVtx.linearOrder AtomOf.linearOrder

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Vtx(" c ", " g ", " ch ", " a ")" => CPFVtx.mk a (ρ c g (xv ch a))

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
variable (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)

include hirr in
private theorem step_point (F : Refl) (w : W) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    (Tmap χ F w v).pt =
      if ∃ j, χ.colour j = jcol F ∧ v.root = -simpleRoot j then ρ cs w v.pt else -ρ cs w v.pt := by
  have ha := F44.Vert.act_mem_verts cs χ w hv
  cases F with
  | S =>
    change (Sx χ (act cs w v)).pt = _
    rw [F44.sx_eq cs χ _ ha]
    rfl
  | SR =>
    change (SRx χ (act cs w v)).pt = _
    rw [(F44.rx_eq cs χ (F44.OptApi.levelsL1_at cs hirr χ) _ ha).2]
    rfl

omit [Finite W] in
private theorem step_root (F : Refl) (w : W) (v : CPFVtx B) {j : B}
    (hj : χ.colour j = jcol F) (hr : v.root = -simpleRoot j) :
    (Tmap χ F w v).root = v.root := by
  cases F with
  | S =>
    change Sphi χ v.root = v.root
    rw [hr, F44.Vert.sphi_white χ hj]
  | SR =>
    change Sphi χ (Rphi χ v.root) = v.root
    rw [hr, F44.Vert.srphi_neg_black χ hj]

include hirr in
/-- On a stable face the square fixes each vertex since it preserves its label.
    Its point is therefore fixed by the square of the linear action. -/
private theorem stable_point (F : Refl) (w : W) (hw : NoMinusOne cs w)
    {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) (hi : s.image (Tmap χ F w) = s)
    {v : CPFVtx B} (hv : v ∈ s) : ρ cs w v.pt = v.pt := by
  let T := Tmap χ F w
  have hTv : T v ∈ s := OrbitApi.mem_of_image_eq hi hv
  have hvV := F44.Vert.mem_verts_of_mem_face cs χ hs hv
  have htV := F44.Vert.mem_verts_of_mem_face cs χ hs hTv
  have ha := (F44.Vert.mem_verts_cpf cs χ v).mp hvV |>.1
  have hroot : (T (T v)).root = v.root := by
    cases F with
    | S => exact F44.Bridge.sphi_sphi cs χ ha
    | SR => exact F44.Bridge.srphi_srphi cs χ ha
  have hreturn : T (T v) = v := cpf_root_injOn cs χ s hs _
    (OrbitApi.mem_of_image_eq hi hTv) _ hv hroot
  have hdouble : Fx χ F (act cs w (T v)) = act cs w (act cs w v) := by
    have hav := F44.Vert.act_mem_verts cs χ w hvV
    cases F with
    | S =>
      have h := F44.JvS.jvS_amb cs hirr χ
      rw [h.2.1 w _ htV]
      exact congrArg (act cs w) (h.2.2 _ hav)
    | SR =>
      have h := F44.JvSR.jvSR_amb cs hirr χ (F44.OptApi.levelsL1_at cs hirr χ)
      rw [h.2.1 w _ htV]
      exact congrArg (act cs w) (h.2.2 _ hav)
  have h2 : ρ cs w (ρ cs w v.pt) = v.pt :=
    congrArg CPFVtx.pt (hdouble.symm.trans hreturn)
  apply sub_eq_zero.mp
  apply hw
  rw [map_sub, h2, neg_sub]

/-- A single parking face contains no pair of opposite points, including at one label. -/
private theorem face_points_not_opposite {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ)
    {v z : CPFVtx B} (hv : v ∈ s) (hz : z ∈ s) : z.pt ≠ -v.pt := by
  obtain ⟨f, hf, u, h⟩ := (CpfApi.mem_cpf_iff cs χ s).mp hs
  obtain ⟨a, ha, rfl⟩ := (h v).mp hv
  obtain ⟨b, hb, rfl⟩ := (h z).mp hz
  intro hop
  have hx : xv χ b = -xv χ a := by
    apply Glue.geometricRepresentation_apply_injective cs u
    rw [map_neg]
    exact hop
  have he : b = -a := by
    have h1 := F44.Bridge.xv_sub cs χ b
    have h2 := F44.Bridge.xv_sub cs χ a
    rw [hx, map_neg] at h1
    rw [← h1]
    conv_rhs => rw [← h2]
    abel
  subst b
  have hf' := (CpfApi.mem_gammaC_iff χ f).mp hf
  have ha' := hf'.1 ha
  have hb' := hf'.1 hb
  have h0 := Glue.root_ne_zero cs (F44.Vert.mem_roots_of_mem_aPos cs ha')
  have hne : a ≠ -a := by
    intro e
    apply h0
    ext i
    have h1 := DFunLike.congr_fun e i
    rw [Finsupp.neg_apply] at h1
    change a i = 0
    linarith
  have hab := hf'.2 a ha (-a) hb hne
  have hba := hf'.2 (-a) hb a ha hne.symm
  rcases (F16.mem_aPos cs a).mp ha' with hp | ⟨i, hi⟩
  · rcases (F16.mem_aPos cs (-a)).mp hb' with hq | ⟨i, hi⟩
    · apply h0
      ext k
      have hp' := hp.2 k
      have hq' := hq.2 k
      rw [Finsupp.neg_apply] at hq'
      change a k = 0
      linarith
    · rw [hi] at hba
      have hc := (F49.C1Api.compat_neg_simple cs χ i a ha').mp hba
      rw [neg_inj.mp hi, Glue.simpleRoot_apply_self] at hc
      exact one_ne_zero hc
  · rw [hi] at hab
    have hc := (F49.C1Api.compat_neg_simple cs χ i _ (hi ▸ hb')).mp hab
    simp [Glue.simpleRoot_apply_self] at hc

include hirr in
private theorem atom_description (F : Refl) (w : W) (hw : NoMinusOne cs w)
    (A : Finset (CPFVtx B)) :
    A ∈ atoms (cpf cs χ) (Tmap χ F w) ↔
      ∃ (j : B) (u : W), χ.colour j = jcol F ∧
        ρ cs w (ρ cs u (xv χ (-simpleRoot j))) = ρ cs u (xv χ (-simpleRoot j)) ∧
        A = {Vtx(cs, u, χ, -simpleRoot j)} := by
  classical
  rw [OrbitApi.mem_atoms_iff]
  constructor
  · rintro ⟨hs, ⟨v, hv⟩, hi, hm⟩
    have ht := OrbitApi.mem_of_image_eq hi hv
    have hvV := F44.Vert.mem_verts_of_mem_face cs χ hs hv
    have hfix := stable_point cs hirr χ F w hw hs hi hv
    have hp := step_point cs hirr χ F w hvV
    by_cases hJ : ∃ j, χ.colour j = jcol F ∧ v.root = -simpleRoot j
    · obtain ⟨j, hj, hr⟩ := hJ
      have he := cpf_root_injOn cs χ A hs _ ht _ hv (step_root cs χ F w v hj hr)
      have hsingle : {v} = A := hm _ ((cpf_isComplex cs χ).2 _ hs _ (Finset.singleton_subset_iff.mpr hv))
        (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _) (by rw [Finset.image_singleton, he])
      obtain ⟨_, u, hu⟩ := (F44.Vert.mem_verts_cpf cs χ v).mp hvV
      rw [hr] at hu
      refine ⟨j, u, hj, hu ▸ hfix, hsingle.symm.trans ?_⟩
      exact congrArg (fun x : CPFVtx B => ({x} : Finset _)) (F49.ProdApi.cpfVtx_ext hr hu)
    · exfalso
      exact face_points_not_opposite cs χ hs hv ht (by rwa [ite_eq_right hJ, hfix] at hp)
  · rintro ⟨j, u, hj, hwv, rfl⟩
    let v := Vtx(cs, u, χ, -simpleRoot j)
    have hva := F44.Vert.neg_simpleRoot_mem_aPos cs j
    have hv := F44.Vert.mk_mem_verts cs χ hva u
    have hstep : Tmap χ F w v = v := by
      apply F49.ProdApi.cpfVtx_ext (step_root cs χ F w v hj rfl)
      rw [step_point cs hirr χ F w hv, ite_eq_left ⟨j, hj, rfl⟩]
      exact hwv
    refine ⟨(F16.singleton_mem_cpf cs χ v).mpr ⟨hva, u, rfl⟩, Finset.singleton_nonempty _,
      ?_, fun t _ hsub hne _ => ?_⟩
    · exact (Finset.image_singleton _ _).trans (congrArg _ hstep)
    · exact (Finset.subset_singleton_iff.mp hsub).resolve_left hne.ne_empty

theorem atoms_fixed : P63A := by
  intro B W _ _ M _ _ cs hirr χ F w hw A hA
  obtain ⟨j, u, hj, hu, rfl⟩ := (atom_description cs hirr χ F w hw A).mp hA
  exact ⟨j, _, hj, rfl, hu⟩

private noncomputable def parkingAtom (u : W) (j : B) : AtomOf (CPFVtx B) :=
  ⟨{Vtx(cs, u, χ, -simpleRoot j)}⟩

local notation "cosV(" c ", " r ", " j ")" => (Sigma.mk j (QuotientGroup.mk r) : F2.CoxVertex c)

private theorem coset_point [DecidableEq B] (j : B) (a b : W) :
    ρ cs (a * χ.prod false) (xv χ (-simpleRoot j)) = ρ cs (b * χ.prod false) (xv χ (-simpleRoot j)) ↔
      (QuotientGroup.mk a : W ⧸ F2.maxParabolic cs j) = QuotientGroup.mk b := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  let t : ℝ := if χ.colour j = false then 1 / 2 else -1 / 2
  have ht : t ≠ 0 := by dsimp [t]; split <;> norm_num
  have hcc (v : B →₀ ℝ) : ρ cs (χ.prod false) (ρ cs (χ.prod false) v) = v := by
    rw [← Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
      Glue.geometricRepresentation_one_apply]
  have hx : xv χ (-simpleRoot j) = ρ cs (χ.prod false) (t • ω j) := by
    rw [F44.Bridge.xv_eq_iff, Glue.geometricRepresentation_mul_apply, hcc, map_smul, map_smul]
    cases hj : χ.colour j with
    | false =>
      rw [F44.Orth.prod_weight_eq cs χ hω hj,
        F44.Orth.prod_weight_ne cs χ hω (b := true) (by rw [hj]; decide)]
      simp only [t, hj, ite_true]
      module
    | true =>
      rw [F44.Orth.prod_weight_eq cs χ hω hj,
        F44.Orth.prod_weight_ne cs χ hω (b := false) (by rw [hj]; decide)]
      simp only [t, hj, Bool.true_eq_false, ite_false]
      module
  have hp (g : W) : ρ cs (g * χ.prod false) (xv χ (-simpleRoot j)) = t • ρ cs g (ω j) := by
    rw [Glue.geometricRepresentation_mul_apply, hx, hcc, map_smul]
  have hc : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω j) := by
    intro i
    rw [hω j i]
    split <;> norm_num
  have hset : {i | F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω j) = 0} = ({j}ᶜ : Set B) := by
    ext i
    simp [hω]
  have hstab : ρ cs (a⁻¹ * b) (ω j) = ω j ↔
      a⁻¹ * b ∈ F16.parabolic cs {i | F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω j) = 0} :=
    F9.Glue.fix_iff_mem_parabolic cs hc _
  rw [hset] at hstab
  rw [hp, hp, (smul_right_injective (B →₀ ℝ) ht).eq_iff, QuotientGroup.eq]
  change _ ↔ a⁻¹ * b ∈ F16.parabolic cs ({j}ᶜ : Set B)
  rw [← hstab, Glue.geometricRepresentation_mul_apply]
  constructor
  · intro he
    rw [← he, Glue.geometricRepresentation_inv_apply_apply]
  · intro he
    calc ρ cs a (ω j) = ρ cs a (ρ cs a⁻¹ (ρ cs b (ω j))) := congrArg _ he.symm
      _ = ρ cs b (ω j) := Glue.geometricRepresentation_apply_inv_apply cs a _

private theorem coset_embedding [DecidableEq B] (k : W) :
    ∃ e : F2.CoxVertex cs ↪ AtomOf (CPFVtx B), ∀ (r : W) (j : B),
      e cosV(cs, r, j) = parkingAtom cs χ (k * (r * χ.prod false)) j := by
  classical
  have same (j : B) (a b : W) :
      parkingAtom cs χ (k * (a * χ.prod false)) j = parkingAtom cs χ (k * (b * χ.prod false)) j ↔
        (QuotientGroup.mk a : W ⧸ F2.maxParabolic cs j) = QuotientGroup.mk b := by
    rw [← coset_point cs χ]
    simp only [parkingAtom, AtomOf.mk.injEq, Finset.singleton_inj, CPFVtx.mk.injEq, true_and,
      Glue.geometricRepresentation_mul_apply cs k, (Glue.geometricRepresentation_apply_injective cs k).eq_iff]
  let f (v : F2.CoxVertex cs) := parkingAtom cs χ (k * (v.2.out * χ.prod false)) v.1
  have hinj : Function.Injective f := by
    rintro ⟨j, q⟩ ⟨j', q'⟩ h
    have hv := Finset.singleton_inj.mp (congrArg AtomOf.val h)
    have hr : (-simpleRoot j : B →₀ ℝ) = -simpleRoot j' := congrArg CPFVtx.root hv
    have hj : j = j' := Finsupp.single_left_injective one_ne_zero (neg_inj.mp hr)
    subst j'
    have hq := (same j q.out q'.out).mp h
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hq
    rw [hq]
  refine ⟨⟨f, hinj⟩, fun r j => ?_⟩
  apply (same j _ r).mpr
  exact QuotientGroup.out_eq' _

/-- A common representative presents a finite face by its set of types. -/
private theorem image_of_types {I V : Type} [Fintype I] [DecidableEq V]
    (s : Finset V) (f : I → V) (P : I → Prop) :
    (∃ D : Finset I, (∀ j ∈ D, P j) ∧ s = D.image f) ↔
      ∀ v ∈ s, ∃ j, P j ∧ f j = v := by
  classical
  constructor
  · rintro ⟨D, hD, rfl⟩ v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨j, hD j hj, rfl⟩
  · intro h
    let D := Finset.univ.filter fun j => P j ∧ f j ∈ s
    refine ⟨D, fun j hj => (Finset.mem_filter.mp hj).2.1, ?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨j, hj, rfl⟩ := h v hv
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hv⟩, rfl⟩
    · intro hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hj).2.2

include hirr in
private theorem parking_faces (F : Refl) (w : W) (hw : NoMinusOne cs w) (A : Finset (AtomOf (CPFVtx B))) :
    A ∈ Kfw cs χ F w ↔ ∃ (u : W) (D : Finset B),
      (∀ j ∈ D, χ.colour j = jcol F ∧
        ρ cs w (ρ cs u (xv χ (-simpleRoot j))) = ρ cs u (xv χ (-simpleRoot j))) ∧
      A = D.image (parkingAtom cs χ u) := by
  classical
  constructor
  · intro hA
    obtain ⟨hsub, hU⟩ := OrbitApi.mem_orbitC_iff.mp hA
    obtain ⟨f, _, u, hf⟩ := (CpfApi.mem_cpf_iff cs χ _).mp hU
    refine ⟨u, (image_of_types A _ _).mpr ?_⟩
    intro X hX
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hsub hX)
    obtain ⟨j, t, hj, ht, rfl⟩ := (atom_description cs hirr χ F w hw a).mp ha
    have hv : Vtx(cs, t, χ, -simpleRoot j) ∈ A.biUnion AtomOf.val :=
      Finset.mem_biUnion.mpr ⟨_, hX, Finset.mem_singleton_self _⟩
    obtain ⟨b, _, he⟩ := (hf _).mp hv
    have hr : b = -simpleRoot j := congrArg CPFVtx.root he
    subst b
    have hp : ρ cs u (xv χ (-simpleRoot j)) = ρ cs t (xv χ (-simpleRoot j)) := congrArg CPFVtx.pt he
    exact ⟨j, ⟨hj, by rwa [hp]⟩, congrArg (fun v : CPFVtx B => AtomOf.mk {v}) he⟩
  · rintro ⟨u, D, hD, rfl⟩
    apply OrbitApi.mem_orbitC_iff.mpr
    constructor
    · intro X hX
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hX
      apply Finset.mem_map_of_mem (AtomOf.emb _)
      exact (atom_description cs hirr χ F w hw _).mpr ⟨j, u, (hD j hj).1, (hD j hj).2, rfl⟩
    · rw [CpfApi.mem_cpf_iff]
      refine ⟨D.image (fun j => (-simpleRoot j : B →₀ ℝ)), ?_, u, ?_⟩
      · apply (CpfApi.mem_gammaC_iff χ _).mpr
        constructor
        · intro a ha
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
          exact F44.Vert.neg_simpleRoot_mem_aPos cs j
        · intro a ha b hb hab
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
          exact F44.Bridge.compat_neg_neg cs hirr χ (fun he => hab (he ▸ rfl))
      · intro v
        constructor
        · intro hv
          obtain ⟨X, hX, hv⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hX
          exact ⟨_, Finset.mem_image_of_mem _ hj, (Finset.mem_singleton.mp hv).symm⟩
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
          exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hj, Finset.mem_singleton_self _⟩

private theorem fixed_mem (F : Refl) (w : W) (s : Finset (F2.CoxVertex cs)) :
    s ∈ fixedSlice cs χ F w ↔ F2.IsCosetFace (F2.maxParabolic cs) s ∧
      ∀ v ∈ s, χ.colour v.1 = jcol F ∧ w • v.2 = v.2 := by
  unfold fixedSlice sliceP63 F2.coxeterComplex F2.cosetComplex
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨hs, hc⟩, hf⟩ => ⟨hs, fun v hv => ⟨hc v hv, hf v hv⟩⟩,
    fun ⟨hs, h⟩ => ⟨⟨hs, fun v hv => (h v hv).1⟩, fun v hv => (h v hv).2⟩⟩

private theorem fixed_complex [LinearOrder (F2.CoxVertex cs)] (F : Refl) (w : W) :
    F1.IsComplex (fixedSlice cs χ F w) := by
  constructor
  · exact (fixed_mem cs χ F w _).mpr ⟨⟨by simp, 1, by simp⟩, by simp⟩
  · intro s hs t hts
    obtain ⟨⟨hu, r, hr⟩, h⟩ := (fixed_mem cs χ F w _).mp hs
    exact (fixed_mem cs χ F w _).mpr
      ⟨⟨fun a ha b hb => hu a (hts ha) b (hts hb), r, fun v hv => hr v (hts hv)⟩, fun v hv => h v (hts hv)⟩

private theorem slice_faces [LinearOrder (F2.CoxVertex cs)] (F : Refl) (w : W) (s : Finset (F2.CoxVertex cs)) :
    s ∈ fixedSlice cs χ F w ↔ ∃ (r : W) (D : Finset B),
      (∀ j ∈ D, χ.colour j = jcol F ∧ w • (QuotientGroup.mk r : W ⧸ F2.maxParabolic cs j) = QuotientGroup.mk r) ∧
      s = D.image (fun j => cosV(cs, r, j)) := by
  rw [fixed_mem]
  constructor
  · rintro ⟨⟨_, r, hr⟩, h⟩
    refine ⟨r, (image_of_types s _ _).mpr ?_⟩
    rintro ⟨j, q⟩ hq
    have he : (QuotientGroup.mk r : W ⧸ F2.maxParabolic cs j) = q := hr ⟨j, q⟩ hq
    subst q
    exact ⟨j, h _ hq, rfl⟩
  · rintro ⟨r, D, hD, rfl⟩
    refine ⟨⟨?_, r, ?_⟩, ?_⟩
    · intro v hv z hz h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact congrArg (fun l => cosV(cs, r, l)) h
    · intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      rfl
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact hD j hj

private theorem fixed_at_rep [DecidableEq B] (z r : W) (j : B) :
    z • (QuotientGroup.mk r : W ⧸ F2.maxParabolic cs j) = QuotientGroup.mk r ↔
      ρ cs z (ρ cs (r * χ.prod false) (xv χ (-simpleRoot j))) =
        ρ cs (r * χ.prod false) (xv χ (-simpleRoot j)) := by
  change (QuotientGroup.mk (z * r) : W ⧸ F2.maxParabolic cs j) = QuotientGroup.mk r ↔ _
  rw [← coset_point cs χ j (z * r) r, mul_assoc, Glue.geometricRepresentation_mul_apply cs z]

include hirr in
/-- Transport the fixed slice by a group element on its points before taking singleton atoms. -/
private theorem transported_iso [DecidableEq B] [LinearOrder (F2.CoxVertex cs)] (F : Refl)
    (w z k : W) (hw : NoMinusOne cs w)
    (hspace : ∀ y : B →₀ ℝ, ρ cs w (ρ cs k y) = ρ cs k y ↔ ρ cs z y = y) :
    SimpIso (fixedSlice cs χ F z) (Kfw cs χ F w) := by
  classical
  obtain ⟨e, he⟩ := coset_embedding cs χ k
  have hfix (r : W) (j : B) :
      ρ cs w (ρ cs (k * (r * χ.prod false)) (xv χ (-simpleRoot j))) =
          ρ cs (k * (r * χ.prod false)) (xv χ (-simpleRoot j)) ↔
        z • (QuotientGroup.mk r : W ⧸ F2.maxParabolic cs j) = QuotientGroup.mk r := by
    rw [Glue.geometricRepresentation_mul_apply cs k, hspace, fixed_at_rep cs χ]
  have hfaces : (fixedSlice cs χ F z).image (Finset.map e) = Kfw cs χ F w := by
    ext A
    rw [Finset.mem_image, parking_faces cs hirr χ F w hw]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨r, D, hD, rfl⟩ := (slice_faces cs χ F z s).mp hs
      refine ⟨_, D, fun j hj => ⟨(hD j hj).1, (hfix r j).mpr (hD j hj).2⟩, ?_⟩
      simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def, he]
    · rintro ⟨u, D, hD, rfl⟩
      let r := k⁻¹ * u * χ.prod false
      have hr : k * (r * χ.prod false) = u := by
        simp [r, mul_assoc, F44.Bridge.prod_mul_self]
      refine ⟨_, (slice_faces cs χ F z _).mpr ⟨r, D, ?_, rfl⟩, ?_⟩
      · intro j hj
        exact ⟨(hD j hj).1, (hfix r j).mp (by rw [hr]; exact (hD j hj).2)⟩
      · simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def, he, hr]
  rw [← hfaces]
  exact F11.Iso.simpIso_image e _ (fixed_complex cs χ F z)

theorem fixed_slice_iso : P63B := by
  intro B W _ _ M _ _ cs hirr χ F w hw _
  apply Glue.simpIso_symm
  apply transported_iso cs hirr χ F w w 1 hw
  intro y
  rw [Glue.geometricRepresentation_one_apply]

theorem fixed_space_iso : P63C := by
  intro B W _ _ M _ _ cs hirr χ F w w' g hw hw' h
  let _ := F2.coxVertexOrder cs
  apply Glue.simpIso_trans _ (fixedSlice cs χ F w) _
  · exact fixed_slice_iso B W M cs hirr χ F w hw
  · apply transported_iso cs hirr χ F w' w g hw'
    intro y
    simpa only [Glue.geometricRepresentation_inv_apply_apply] using h (ρ cs g y)

end HXP5P63Aux

theorem P5P63.unitProof_P5P63 : P5P63.UNIT_P5P63 := by
  exact ⟨HXP5P63Aux.atoms_fixed, HXP5P63Aux.fixed_slice_iso, HXP5P63Aux.fixed_space_iso⟩
