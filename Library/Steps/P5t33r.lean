/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n
public import Library.Steps.Bt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5T33R

open F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `SR` on labels: -/
noncomputable def SRphi [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  Sphi χ (Rphi χ a)

/-- The twisting element for `F = SR`: `c⁻¹ u''_T c`, `u''_T` the product of the `s_j` with `j` black (colour `true`)
and `-α_j ∉ T` (they commute). -/
noncomputable def uTR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) : W :=
  (LFNBT.cox χ)⁻¹ * (((Finset.univ : Finset B).filter fun j => χ.colour j = true ∧ -simpleRoot j ∉ T).toList.map cs.simple).prod *
    LFNBT.cox χ

/-- The face `[T, g] = {(a, g x_a) : a ∈ T}` of `CPF(W)`. -/
noncomputable def faceTg [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) (g : W) :
    Finset (CPFVtx B) :=
  T.image fun a => (⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩ : CPFVtx B)

/-- `P_T`: the elements of `W` fixing `x_a` for every `a ∈ T`. -/
def PT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) : Set W :=
  {g | ∀ a ∈ T, CoxeterSystem.geometricRepresentation cs g (xv χ a) = xv χ a}

/-- The set `v_T P_T` for `F = SR`. -/
def uPTR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) : Set W :=
  {x | ∃ p ∈ PT χ T, x = uTR χ T * p}

/-- `N_T(w)` for `F = SR`: the number of cosets `g P_T` with `g⁻¹ w g ∈ v_T P_T`. -/
noncomputable def NTR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (T : Finset (B →₀ ℝ)) (w : W) : ℕ :=
  Set.ncard ((fun g : W => {x : W | ∃ p ∈ PT χ T, x = g * p}) '' {g : W | g⁻¹ * w * g ∈ uPTR χ T})

/-- (a) the criterion for a fixed face, `F = SR`. -/
def T33AR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (w : W), ∀ T ∈ gammaC χ, ∀ g : W,
      ((faceTg χ T g).image (Tmap χ Refl.SR w) = faceTg χ T g ↔ (T.image (SRphi χ) = T ∧ g⁻¹ * w * g ∈ uPTR χ T))

/-- (b) the atoms of a face of `K(SR, w)`. -/
def T33BR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (w : W), ∀ s ∈ Kfw cs χ Refl.SR w, ∀ A ∈ s,
      (A.val.image CPFVtx.root).image (SRphi χ) = A.val.image CPFVtx.root ∧
      (A.val.card = 1 ∨ A.val.card = 2) ∧ (A.val.card = 1 ↔ ∀ v ∈ A.val, SRphi χ v.root = v.root)

/-- (c) the count of faces by atoms of one and of two vertices, and the formula for `N_T(w)`, `F = SR`. -/
def T33CR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (w : W),
      (∀ p q : ℕ,
        ((Kfw cs χ Refl.SR w).filter fun s =>
            (s.filter fun A => A.val.card = 1).card = p ∧ (s.filter fun A => A.val.card = 2).card = q).card =
          ∑ T ∈ (gammaC χ).filter (fun T => T.image (SRphi χ) = T ∧ (T.filter fun a => SRphi χ a = a).card = p ∧
              (T.filter fun a => SRphi χ a ≠ a).card = 2 * q), NTR χ T w) ∧
      ∀ T ∈ gammaC χ, T.image (SRphi χ) = T →
        NTR χ T w * Set.ncard (PT χ T) =
          Nat.card (Subgroup.centralizer ({w} : Set W)) * Set.ncard {x : W | IsConj w x ∧ x ∈ uPTR χ T}

def UNIT_P5T33R : Prop := T33AR ∧ T33BR ∧ T33CR

end P5T33R

namespace HXP5T33RAux

open F16 P5T33R Classical

attribute [local instance] CPFVtx.linearOrder AtomOf.linearOrder

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "vertex(" c ", " col ", " g ", " a ")" =>
  (CPFVtx.mk a (ρ c g (xv col a)))

attribute [local simp] Glue.geometricRepresentation_mul_apply Glue.geometricRepresentation_one_apply
  Glue.geometricRepresentation_inv_apply_apply Glue.geometricRepresentation_apply_inv_apply

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
variable (χ : Bicolouring cs)

theorem mem_faceTg (T : Finset (B →₀ ℝ)) (g : W) (v : CPFVtx B) :
    v ∈ faceTg χ T g ↔ v.root ∈ T ∧ v.pt = ρ cs g (xv χ v.root) := by
  classical
  constructor
  · rintro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨ha, rfl⟩
  · rintro ⟨ha, hy⟩
    exact Finset.mem_image.mpr ⟨v.root, ha, by cases v; simp_all⟩

theorem roots_faceTg [DecidableEq B] (T : Finset (B →₀ ℝ)) (g : W) :
    (faceTg χ T g).image CPFVtx.root = T := by
  classical
  simp [faceTg, Finset.image_image, Function.comp_def]

theorem mem_translate (T : Finset (B →₀ ℝ)) (u x : W) :
    (∃ p ∈ PT χ T, x = u * p) ↔ ∀ a ∈ T, ρ cs x (xv χ a) = ρ cs u (xv χ a) := by
  constructor
  · rintro ⟨p, hp, rfl⟩ a ha
    simp [hp a ha]
  · intro h
    refine ⟨u⁻¹ * x, ?_, by simp⟩
    intro a ha
    simp [h a ha]

/-- In the conjugation defining the twist, the full black product commutes with
the subproduct of the omitted black reflections. -/
theorem twist_white_conj (T : Finset (B →₀ ℝ)) :
    uTR χ T = χ.prod false *
      (((Finset.univ : Finset B).filter fun j => χ.colour j = true ∧ -simpleRoot j ∉ T).toList.map cs.simple).prod *
      χ.prod false := by
  classical
  let D := (Finset.univ : Finset B).filter fun j => χ.colour j = true ∧ -simpleRoot j ∉ T
  let d := (D.toList.map cs.simple).prod
  have hc : Commute (χ.prod true) d := by
    apply Commute.list_prod_right
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    have hblack := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2.1
    symm
    unfold Bicolouring.prod
    apply Finset.noncommProd_commute
    intro i hi
    exact χ.comm j i (hblack.trans (Finset.mem_filter.mp hi).2.symm)
  have hw : (χ.prod false)⁻¹ = χ.prod false :=
    inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ false)
  change (χ.prod true * χ.prod false)⁻¹ * d * (χ.prod true * χ.prod false) =
    χ.prod false * d * χ.prod false
  calc
    _ = (χ.prod false)⁻¹ * ((χ.prod true)⁻¹ * (d * χ.prod true)) * χ.prod false := by group
    _ = _ := by rw [← hc.eq]; simp [hw]

variable [Finite W]

/-- A black subproduct fixes the white translate of the label point if the
label vanishes at each of its indices. -/
theorem black_product_fix (D : Finset B) (a : B →₀ ℝ)
    (hD : ∀ j ∈ D, χ.colour j = true ∧ a j = 0) :
    ρ cs (D.toList.map cs.simple).prod (ρ cs (χ.prod false) (xv χ a)) =
      ρ cs (χ.prod false) (xv χ a) := by
  apply F44.JvSR.list_prod_fix
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hblack, hzero⟩ := hD j (Finset.mem_toList.mp hj)
  apply Glue.geometricRepresentation_apply_injective cs (χ.prod false)
  calc
    _ = ρ cs (χ.prod false * cs.simple j * χ.prod false) (xv χ a) := by simp
    _ = xv χ a := F44.Orth.conj_fix_black cs χ a hblack hzero
    _ = _ := by rw [← Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
      Glue.geometricRepresentation_one_apply]

/-- The twist takes each label point to the signed point of its image under SR. -/
theorem twist_point (T : Finset (B →₀ ℝ)) (hT : T ∈ gammaC χ) {a : B →₀ ℝ} (ha : a ∈ T) :
    ρ cs (uTR χ T) (xv χ a) =
      if ∃ j, χ.colour j = true ∧ a = -simpleRoot j then xv χ (SRphi χ a)
      else -xv χ (SRphi χ a) := by
  classical
  let D := (Finset.univ : Finset B).filter fun j => χ.colour j = true ∧ -simpleRoot j ∉ T
  have hD {j : B} (hj : j ∈ D) := (Finset.mem_filter.mp hj).2
  have hface := (CpfApi.mem_gammaC_iff χ T).mp hT
  rw [show uTR χ T = χ.prod false * (D.toList.map cs.simple).prod * χ.prod false
    from twist_white_conj χ T]
  split_ifs with h
  · obtain ⟨i, hi, rfl⟩ := h
    rw [SRphi, F44.Vert.srphi_neg_black χ hi]
    have fix := black_product_fix χ D (-simpleRoot i) (fun j hj =>
      ⟨(hD hj).1, F44.JvSR.neg_simpleRoot_apply_ne (fun e => (hD hj).2 (e ▸ ha))⟩)
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, fix,
      ← Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
      Glue.geometricRepresentation_one_apply]
  · rw [SRphi, F44.Vert.srphi_other cs χ (hface.1 ha) h, (F44.Bridge.x_comm cs χ a).2, neg_neg]
    let E := (Finset.univ : Finset B).filter fun j => χ.colour j = true ∧ -simpleRoot j ∈ T
    let l := D.toList ++ E.toList
    have cover : l.toFinset = Finset.univ.filter (fun j => χ.colour j = true) := by
      ext j
      by_cases hj : -simpleRoot j ∈ T <;> simp [l, D, E, hj]
    have nodup : l.Nodup := by
      apply D.nodup_toList.append E.nodup_toList
      intro j hj hj'
      exact (hD (Finset.mem_toList.mp hj)).2 ((Finset.mem_filter.mp (Finset.mem_toList.mp hj')).2.2)
    have product : χ.prod true = (l.map cs.simple).prod := by
      unfold Bicolouring.prod
      exact (Finset.noncommProd_congr cover.symm (fun _ _ => rfl) _).trans
        (Finset.noncommProd_toFinset l cs.simple _ nodup)
    have fix := black_product_fix χ E a (by
      intro j hj
      obtain ⟨hblack, hjT⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨hblack, (F49.C1Api.compat_neg_simple cs χ j a (hface.1 ha)).mp
        (hface.2 _ hjT a ha (fun e => h ⟨j, hblack, e.symm⟩))⟩)
    simp only [product, l, List.map_append, List.prod_append, Glue.geometricRepresentation_mul_apply, fix]

theorem mapped_point_iff (hirr : IsIrreducible M) (w g : W) (T : Finset (B →₀ ℝ)) (hT : T ∈ gammaC χ)
    {a : B →₀ ℝ} (ha : a ∈ T) :
    (Tmap χ Refl.SR w (vertex(cs, χ, g, a))).pt = ρ cs g (xv χ (SRphi χ a)) ↔
      ρ cs (g⁻¹ * w * g) (xv χ a) = ρ cs (uTR χ T) (xv χ a) := by
  classical
  have hv := F44.Vert.mk_mem_verts cs χ ((CpfApi.mem_gammaC_iff χ T).mp hT |>.1 ha) (w * g)
  have hs := (F44.rx_eq cs χ (F44.OptApi.levelsL1_at cs hirr χ) _ hv).2
  have ht : Tmap χ Refl.SR w (vertex(cs, χ, g, a)) = SRx χ (vertex(cs, χ, w * g, a)) := by
    simp [Tmap, Fx, act]
  rw [ht, hs, twist_point χ T hT ha]
  simp only
  rw [← (Glue.geometricRepresentation_apply_injective cs g).eq_iff
    (a := ρ cs (g⁻¹ * w * g) (xv χ a))]
  by_cases h : ∃ j, χ.colour j = true ∧ a = -simpleRoot j <;> simp [h, SRphi, neg_eq_iff_eq_neg]

theorem criterion : T33AR := by
  classical
  intro B W _ _ M _ _ cs hirr χ w T hT g
  rw [show (g⁻¹ * w * g ∈ uPTR χ T) ↔ _ from mem_translate χ T (uTR χ T) (g⁻¹ * w * g)]
  let f := Tmap χ Refl.SR w
  constructor
  · intro he
    have hr := congrArg (Finset.image CPFVtx.root) he
    have hl : T.image (SRphi χ) = T := by
      change T.image (fun a => Sphi χ (Rphi χ a)) = T
      simpa [faceTg, Finset.image_image, Function.comp_def, f, Tmap, Fx, SRx, Sx, Rx, act] using hr
    refine ⟨hl, ?_⟩
    intro a ha
    apply (mapped_point_iff χ hirr w g T hT ha).mp
    have hv : vertex(cs, χ, g, a) ∈ faceTg χ T g :=
      Finset.mem_image_of_mem _ ha
    have hfv := Finset.mem_image_of_mem (Tmap χ Refl.SR w) hv
    rw [he] at hfv
    exact ((mem_faceTg χ T g _).mp hfv).2
  · rintro ⟨hl, hp⟩
    have hv : ∀ a ∈ T, f (vertex(cs, χ, g, a)) = vertex(cs, χ, g, SRphi χ a) := by
      intro a ha
      exact congrArg (CPFVtx.mk (SRphi χ a)) ((mapped_point_iff χ hirr w g T hT ha).mpr (hp a ha))
    calc
      _ = T.image (fun a => f (vertex(cs, χ, g, a))) := by
        simp [faceTg, Finset.image_image, Function.comp_def, f]
      _ = T.image (fun a => vertex(cs, χ, g, SRphi χ a)) := Finset.image_congr hv
      _ = faceTg χ T g := by
        calc
          _ = faceTg χ (T.image (SRphi χ)) g := by
            simp [faceTg, Finset.image_image, Function.comp_def]
          _ = _ := by rw [hl]

theorem is_atom_of_mem {w : W} {s : Finset (AtomOf (CPFVtx B))}
    (hs : s ∈ Kfw cs χ Refl.SR w) {A : AtomOf (CPFVtx B)} (hA : A ∈ s) :
    A.val ∈ F16.atoms (cpf cs χ) (Tmap χ Refl.SR w) := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ((OrbitApi.mem_orbitC_iff.mp hs).1 hA)
  exact ha

theorem atom_at (w : W) {A : Finset (CPFVtx B)}
    (hA : A ∈ F16.atoms (cpf cs χ) (Tmap χ Refl.SR w)) {v : CPFVtx B} (hv : v ∈ A) :
    (A.card = 1 ↔ SRphi χ v.root = v.root) ∧ (A.card = 1 ∨ A.card = 2) := by
  classical
  let f := Tmap χ Refl.SR w
  obtain ⟨hface, _, (hinv : A.image f = A), hmin⟩ := OrbitApi.mem_atoms_iff.mp hA
  have hfv : f v ∈ A := OrbitApi.mem_of_image_eq hinv hv
  have hinj := cpf_root_injOn cs χ A hface
  have hvroot := ((F44.Vert.mem_verts_cpf cs χ v).mp
    (F44.Vert.mem_verts_of_mem_face cs χ hface hv)).1
  have hff : f (f v) = v := hinj _ (OrbitApi.mem_of_image_eq hinv hfv) _ hv
    (F44.Bridge.srphi_srphi cs χ hvroot)
  have hsub : ({v, f v} : Finset _) ⊆ A := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hv
    · simpa [Finset.mem_singleton.mp hz] using hfv
  have hstable : ({v, f v} : Finset _).image f = {v, f v} := by simp [hff, Finset.pair_comm]
  have hpair : {v, f v} = A := hmin _ ((cpf_isComplex cs χ).2 _ hface _ hsub) hsub
    (by simp) hstable
  have he : f v = v ↔ SRphi χ v.root = v.root :=
    ⟨congrArg CPFVtx.root, hinj _ hfv _ hv⟩
  rw [← he, ← hpair]
  by_cases h : f v = v
  · simp [h]
  · simp [h, Ne.symm h]

theorem atom_profile : T33BR := by
  classical
  intro B W _ _ M _ _ cs _ χ w s hs A hA
  have hat := is_atom_of_mem χ hs hA
  obtain ⟨_, ⟨v, hv⟩, hinv, _⟩ := OrbitApi.mem_atoms_iff.mp hat
  refine ⟨?_, (atom_at χ w hat hv).2, ?_⟩
  · calc
      _ = (A.val.image (Tmap χ Refl.SR w)).image CPFVtx.root := by
        rw [Finset.image_image, Finset.image_image]; rfl
      _ = _ := by rw [hinv]
  · exact ⟨fun hc z hz => (atom_at χ w hat hz).1.mp hc,
      fun h => (atom_at χ w hat hv).1.mpr (h v hv)⟩

theorem label_count [DecidableEq B] (w : W) {s : Finset (AtomOf (CPFVtx B))} (hs : s ∈ Kfw cs χ Refl.SR w)
    (k : ℕ) (P : (B →₀ ℝ) → Prop) [DecidablePred P]
    (hP : ∀ A ∈ s, ∀ v ∈ A.val, P v.root ↔ A.val.card = k) :
    (((s.biUnion AtomOf.val).image CPFVtx.root).filter P).card =
      k * (s.filter fun A => A.val.card = k).card := by
  classical
  let t := s.filter fun A => A.val.card = k
  have sub : t ⊆ s := Finset.filter_subset _ _
  have hset : ((s.biUnion AtomOf.val).image CPFVtx.root).filter P =
      (t.biUnion AtomOf.val).image CPFVtx.root := by
    ext a
    constructor
    · intro ha
      obtain ⟨himg, hp⟩ := Finset.mem_filter.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp himg
      obtain ⟨A, hA, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr
        ⟨A, Finset.mem_filter.mpr ⟨hA, (hP A hA v hv).mp hp⟩, hv⟩, rfl⟩
    · intro ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨A, hA, hv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨has, hcard⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v,
        Finset.mem_biUnion.mpr ⟨A, has, hv⟩, rfl⟩, (hP A has v hv).mpr hcard⟩
  have hface := (OrbitApi.mem_orbitC_iff.mp hs).2
  have hsub := Finset.biUnion_subset_biUnion_of_subset_left AtomOf.val sub
  have inj : Set.InjOn CPFVtx.root (↑(t.biUnion AtomOf.val) : Set (CPFVtx B)) :=
    fun x hx y hy => cpf_root_injOn cs χ _ hface x (hsub hx) y (hsub hy)
  have hd : (↑t : Set (AtomOf (CPFVtx B))).PairwiseDisjoint AtomOf.val := by
    intro A hA D hD hne
    apply Finset.disjoint_left.mpr
    intro v hAv hDv
    have hv := OrbitApi.atom_eq_of_mem (cpf_isComplex cs χ)
      (is_atom_of_mem χ hs (sub hA)) (is_atom_of_mem χ hs (sub hD)) hAv hDv
    exact hne (by cases A; cases D; congr)
  rw [hset, Finset.card_image_of_injOn inj, Finset.card_biUnion hd]
  exact (Finset.sum_const_nat (fun A hA => (Finset.mem_filter.mp (show A ∈ t from hA)).2)).trans
    (Nat.mul_comm _ _)

theorem profile_counts [DecidableEq B] (w : W) {s : Finset (AtomOf (CPFVtx B))} (hs : s ∈ Kfw cs χ Refl.SR w) :
    (let T := (s.biUnion AtomOf.val).image CPFVtx.root
     (T.filter fun a => SRphi χ a = a).card = (s.filter fun A => A.val.card = 1).card ∧
     (T.filter fun a => SRphi χ a ≠ a).card = 2 * (s.filter fun A => A.val.card = 2).card) := by
  classical
  constructor
  · simpa using label_count χ w hs 1 (fun a => SRphi χ a = a)
      (fun A hA v hv => (atom_at χ w (is_atom_of_mem χ hs hA) hv).1.symm)
  · apply label_count χ w hs 2 (fun a => SRphi χ a ≠ a)
    intro A hA v hv
    obtain ⟨he, hsizes⟩ := atom_at χ w (is_atom_of_mem χ hs hA) hv
    exact ⟨fun h => hsizes.resolve_left (fun e => h (he.mp e)),
      fun h hf => by have := he.mpr hf; omega⟩

omit [Finite W] in
theorem same_face_iff (T : Finset (B →₀ ℝ)) (x g : W) :
    faceTg χ T x = faceTg χ T g ↔ ∃ p ∈ PT χ T, x = g * p := by
  rw [mem_translate]
  constructor
  · intro h a ha
    have hv : vertex(cs, χ, x, a) ∈ faceTg χ T x := Finset.mem_image_of_mem _ ha
    rw [h] at hv
    exact ((mem_faceTg χ T g _).mp hv).2
  · intro h
    apply Finset.image_congr
    exact fun a ha => congrArg (CPFVtx.mk a) (h a ha)

omit [Finite W] in
theorem face_image_card (T : Finset (B →₀ ℝ)) (w : W) [Fintype W] :
    ((Finset.univ.filter (fun g : W => g⁻¹ * w * g ∈ uPTR χ T)).image (faceTg χ T)).card =
      NTR χ T w := by
  classical
  let G := Finset.univ.filter (fun g : W => g⁻¹ * w * g ∈ uPTR χ T)
  let C (s : Finset (CPFVtx B)) := {x : W | faceTg χ T x = s}
  have inj : Set.InjOn C (↑(G.image (faceTg χ T)) : Set _) := by
    intro s hs t ht he
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hs
    exact (show g ∈ C t from he ▸ (show g ∈ C (faceTg χ T g) from rfl))
  have hc (g : W) : C (faceTg χ T g) = {x | ∃ p ∈ PT χ T, x = g * p} :=
    Set.ext fun x => same_face_iff χ T x g
  change (G.image (faceTg χ T)).card = _
  rw [← Finset.card_image_of_injOn inj, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_image,
    Set.image_image]
  simp only [hc]
  unfold NTR
  congr 2
  ext g
  simp [G]

theorem cpf_face_iff (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ ∃ T ∈ gammaC χ, ∃ g : W, s = faceTg χ T g := by
  classical
  rw [CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨T, hT, g, h⟩
    exact ⟨T, hT, g, Finset.ext fun v => (h v).trans Finset.mem_image.symm⟩
  · rintro ⟨T, hT, g, rfl⟩
    exact ⟨T, hT, g, fun _ => Finset.mem_image⟩

set_option maxHeartbeats 1200000 in
theorem count_faces [DecidableEq B] (hirr : IsIrreducible M) (w : W) (p q : ℕ) :
    ((Kfw cs χ Refl.SR w).filter fun s =>
      (s.filter fun A => A.val.card = 1).card = p ∧ (s.filter fun A => A.val.card = 2).card = q).card =
    ∑ T ∈ (gammaC χ).filter (fun T => T.image (SRphi χ) = T ∧
      (T.filter fun a => SRphi χ a = a).card = p ∧
      (T.filter fun a => SRphi χ a ≠ a).card = 2 * q), NTR χ T w := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let K := Kfw cs χ Refl.SR w
  let U (s : Finset (AtomOf (CPFVtx B))) := s.biUnion AtomOf.val
  let L (s : Finset (AtomOf (CPFVtx B))) := (U s).image CPFVtx.root
  let F := K.filter fun s =>
    (s.filter fun A => A.val.card = 1).card = p ∧ (s.filter fun A => A.val.card = 2).card = q
  let D := (gammaC χ).filter fun T => T.image (SRphi χ) = T ∧
    (T.filter fun a => SRphi χ a = a).card = p ∧ (T.filter fun a => SRphi χ a ≠ a).card = 2 * q
  obtain ⟨himage, hinj⟩ := orbitC_faces (cpf cs χ) (Tmap χ Refl.SR w) (cpf_isComplex cs χ)
  change K.image U = _ at himage
  change Set.InjOn U ↑K at hinj
  have data (s) (hs : s ∈ K) :
      L s ∈ gammaC χ ∧ ∃ g : W, U s = faceTg χ (L s) g ∧
        (L s).image (SRphi χ) = L s ∧ g⁻¹ * w * g ∈ uPTR χ (L s) := by
    have hu := Finset.mem_image_of_mem U hs
    rw [himage] at hu
    obtain ⟨hcpf, hfixed⟩ := Finset.mem_filter.mp hu
    obtain ⟨T, hT, g, he⟩ := (cpf_face_iff χ _).mp hcpf
    have hL : L s = T := by
      change (U s).image CPFVtx.root = T
      rw [he]; exact roots_faceTg χ T g
    rw [hL]
    rw [he] at hfixed
    exact ⟨hT, g, he, (criterion B W M cs hirr χ w T hT g).mp hfixed⟩
  have prof (s) (hs : s ∈ K) :
      ((L s).filter fun a => SRphi χ a = a).card = (s.filter fun A => A.val.card = 1).card ∧
      ((L s).filter fun a => SRphi χ a ≠ a).card = 2 * (s.filter fun A => A.val.card = 2).card :=
    profile_counts χ w hs
  have hmaps : (↑F : Set _).MapsTo L ↑D := by
    intro s hs
    obtain ⟨hK, hp, hq⟩ := Finset.mem_filter.mp (show s ∈ F from hs)
    obtain ⟨hT, g, _, hstable, _⟩ := data s hK
    obtain ⟨ho, ht⟩ := prof s hK
    exact Finset.mem_filter.mpr ⟨hT, hstable, ho.trans hp, by rw [ht, hq]⟩
  change F.card = ∑ T ∈ D, NTR χ T w
  calc
    _ = ∑ T ∈ D, (F.filter fun s => L s = T).card := Finset.card_eq_sum_card_fiberwise hmaps
    _ = _ := by
      apply Finset.sum_congr rfl
      intro T hTD
      obtain ⟨hT, hstable, h1, h2⟩ := Finset.mem_filter.mp (show T ∈ D from hTD)
      let G := Finset.univ.filter fun g : W => g⁻¹ * w * g ∈ uPTR χ T
      let fiber := F.filter fun s => L s = T
      have hfK : fiber ⊆ K := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hf : fiber.image U = G.image (faceTg χ T) := by
        ext u
        constructor
        · intro hu
          obtain ⟨s, hsf, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨_, g, he, _, hg⟩ := data s (hfK hsf)
          have hL := (Finset.mem_filter.mp (show s ∈ fiber from hsf)).2
          rw [hL] at he hg
          exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, he.symm⟩
        · intro hu
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
          have hin : faceTg χ T g ∈ K.image U := by
            rw [himage]
            exact Finset.mem_filter.mpr ⟨(cpf_face_iff χ _).mpr ⟨T, hT, g, rfl⟩,
              (criterion B W M cs hirr χ w T hT g).mpr ⟨hstable, (Finset.mem_filter.mp hg).2⟩⟩
          obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hin
          have hL : L s = T := by
            change (U s).image CPFVtx.root = T
            rw [he]; exact roots_faceTg χ T g
          obtain ⟨ho, ht⟩ := prof s hs
          rw [hL] at ho ht
          have hp : (s.filter fun A => A.val.card = 1).card = p := ho.symm.trans h1
          have hq : (s.filter fun A => A.val.card = 2).card = q := by omega
          exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hs, hp, hq⟩, hL⟩, he⟩
      calc
        _ = (fiber.image U).card := (Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hfK))).symm
        _ = (G.image (faceTg χ T)).card := by rw [hf]
        _ = _ := face_image_card χ T w

/-- Count the same group elements first by their parking face, then by their conjugate of `w`. -/
theorem count_twist [DecidableEq B] (hirr : IsIrreducible M) (w : W)
    (T : Finset (B →₀ ℝ)) (hT : T ∈ gammaC χ) (hstable : T.image (SRphi χ) = T) :
    NTR χ T w * Set.ncard (PT χ T) =
      Nat.card (Subgroup.centralizer ({w} : Set W)) * Set.ncard {x : W | IsConj w x ∧ x ∈ uPTR χ T} := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let conj (g : W) := g⁻¹ * w * g
  let G := Finset.univ.filter fun g : W => conj g ∈ uPTR χ T
  let P := (PT χ T).toFinset
  let C := Subgroup.centralizer ({w} : Set W)
  let X := ({x : W | IsConj w x ∧ x ∈ uPTR χ T} : Set W).toFinset
  have hgmem (g : W) : g ∈ G ↔ conj g ∈ uPTR χ T := by simp [G]
  have hfix (g : W) : g ∈ G ↔
      (faceTg χ T g).image (Tmap χ Refl.SR w) = faceTg χ T g := by
    rw [hgmem, criterion B W M cs hirr χ w T hT g]
    simp [hstable, conj]
  have hfP (s) (hs : s ∈ G.image (faceTg χ T)) :
      (G.filter fun g => faceTg χ T g = s).card = Set.ncard (PT χ T) := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
    have hset : (G.filter fun k => faceTg χ T k = faceTg χ T g) = P.image (g * ·) := by
      ext k
      constructor
      · intro hk
        obtain ⟨p, hp, he⟩ := (same_face_iff χ T k g).mp (Finset.mem_filter.mp hk).2
        exact Finset.mem_image.mpr ⟨p, Set.mem_toFinset.mpr hp, he.symm⟩
      · intro hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        have he := (same_face_iff χ T (g * p) g).mpr ⟨p, Set.mem_toFinset.mp hp, rfl⟩
        exact Finset.mem_filter.mpr ⟨(hfix _).mpr (by rw [he]; exact (hfix g).mp hg), he⟩
    rw [hset, Finset.card_image_of_injective _ (mul_right_injective g)]
    exact (Set.ncard_eq_toFinset_card' _).symm
  have hmap : (↑G : Set W).MapsTo conj ↑X := by
    intro g hg
    exact Set.mem_toFinset.mpr ⟨isConj_iff.mpr ⟨g⁻¹, by simp [conj]⟩, (hgmem g).mp hg⟩
  have hfC (x) (hx : x ∈ X) : (G.filter fun k => conj k = x).card = Nat.card C := by
    obtain ⟨hconj, hux⟩ : IsConj w x ∧ x ∈ uPTR χ T := Set.mem_toFinset.mp hx
    obtain ⟨d, hd⟩ := isConj_iff.mp hconj
    let g := d⁻¹
    have hg : conj g = x := by simpa [conj, g] using hd
    have hC (k : W) : k * g⁻¹ ∈ C ↔ conj k = x := by
      rw [Subgroup.mem_centralizer_singleton_iff, ← hg]
      change k * g⁻¹ * w = w * (k * g⁻¹) ↔ k⁻¹ * w * k = g⁻¹ * w * g
      constructor
      · intro he
        calc
          _ = k⁻¹ * (w * (k * g⁻¹)) * g := by group
          _ = k⁻¹ * (k * g⁻¹ * w) * g := by rw [he]
          _ = _ := by group
      · intro he
        calc
          _ = k * (g⁻¹ * w * g) * g⁻¹ := by group
          _ = k * (k⁻¹ * w * k) * g⁻¹ := by rw [he]
          _ = _ := by group
    have hset : (G.filter fun k => conj k = x) = (C : Set W).toFinset.image (· * g) := by
      ext k
      constructor
      · intro hk
        exact Finset.mem_image.mpr ⟨k * g⁻¹,
          Set.mem_toFinset.mpr ((hC k).mpr (Finset.mem_filter.mp hk).2), by group⟩
      · intro hk
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
        have hc' : c ∈ C := Set.mem_toFinset.mp hc
        have he := (hC (c * g)).mp (by simpa using hc')
        exact Finset.mem_filter.mpr ⟨(hgmem _).mpr (he ▸ hux), he⟩
    rw [hset, Finset.card_image_of_injective _ (mul_left_injective g)]
    exact (Set.ncard_eq_toFinset_card' (C : Set W)).symm
  calc
    _ = (G.image (faceTg χ T)).card * (PT χ T).ncard :=
      congrArg (· * (PT χ T).ncard) (face_image_card χ T w).symm
    _ = ∑ s ∈ G.image (faceTg χ T), (G.filter fun g => faceTg χ T g = s).card :=
      (Finset.sum_const_nat hfP).symm
    _ = G.card := (Finset.card_eq_sum_card_image _ _).symm
    _ = ∑ x ∈ X, (G.filter fun k => conj k = x).card := Finset.card_eq_sum_card_fiberwise hmap
    _ = X.card * Nat.card C := Finset.sum_const_nat hfC
    _ = _ := by rw [Nat.mul_comm, Set.ncard_eq_toFinset_card']

theorem enumeration : T33CR := by
  intro B W _ _ M _ _ cs hirr χ w
  exact ⟨count_faces χ hirr w, count_twist χ hirr w⟩

end HXP5T33RAux

theorem P5T33R.unitProof_P5T33R : P5T33R.UNIT_P5T33R := by
  exact ⟨HXP5T33RAux.criterion, HXP5T33RAux.atom_profile, HXP5T33RAux.enumeration⟩
