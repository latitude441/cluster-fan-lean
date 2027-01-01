/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base044.Main
public import Library.Base052.Shared
public import Library.Base072.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT30

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `AF χ S = -Π_w`, the negative white simple roots;
`AF χ SR = -Π_b`, the negative black simple roots (`true` = black). -/
def AF {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Refl → Set (B →₀ ℝ)
  | Refl.S => {a | ∃ i, χ.colour i = false ∧ a = -simpleRoot i}
  | Refl.SR => {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i}

end Defs

section Core

private lemma mapDomain_simpleRoot {B B' : Type} (f : B → B') (i : B) :
    Finsupp.mapDomain f (simpleRoot i : B →₀ ℝ) = simpleRoot (f i) := by
  unfold simpleRoot
  exact Finsupp.mapDomain_single

private lemma mapDomain_neg_simpleRoot {B B' : Type} (f : B → B') (i : B) :
    Finsupp.mapDomain f (-simpleRoot i : B →₀ ℝ) = -simpleRoot (f i) := by
  have h := (Finsupp.lmapDomain ℝ ℝ f).map_neg (simpleRoot i)
  simp only [Finsupp.lmapDomain_apply] at h
  rw [h, mapDomain_simpleRoot]

private lemma mapDomain_mem_negSimple_iff (Q : CoxFactor) (d : Equiv.Perm Q.B)
    (hd : IsColDiag Q d) (c : Bool) (a : Q.B →₀ ℝ) :
    (∃ i, Q.chi.colour i = c ∧ Finsupp.mapDomain d a = -simpleRoot i) ↔
      ∃ i, Q.chi.colour i = c ∧ a = -simpleRoot i := by
  constructor
  · rintro ⟨j, hj, hda⟩
    refine ⟨d.symm j, ?_, ?_⟩
    · rw [← hd.2 (d.symm j), d.apply_symm_apply]
      exact hj
    · apply Finsupp.mapDomain_injective d.injective
      rw [hda, mapDomain_neg_simpleRoot, d.apply_symm_apply]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨d i, (hd.2 i).trans hi, mapDomain_neg_simpleRoot d i⟩

private lemma mapDomain_mem_AF_iff (Q : CoxFactor) (F : Refl) (d : Equiv.Perm Q.B)
    (hd : IsColDiag Q d) (a : Q.B →₀ ℝ) :
    Finsupp.mapDomain d a ∈ AF Q.chi F ↔ a ∈ AF Q.chi F := by
  cases F <;> exact mapDomain_mem_negSimple_iff Q d hd _ a

private lemma simpleRoot_ne_neg_simpleRoot {B : Type} [DecidableEq B] (k i : B) :
    (simpleRoot k : B →₀ ℝ) ≠ -simpleRoot i := by
  intro h
  have hk : (simpleRoot k : B →₀ ℝ) k = (-simpleRoot i : B →₀ ℝ) k :=
    congrArg (fun x => x k) h
  rw [simpleRoot, simpleRoot, Finsupp.single_eq_same, Finsupp.neg_apply, Finsupp.single_apply] at hk
  split_ifs at hk <;> norm_num at hk

private lemma sphi_of_AF_S (Q : CoxFactor) {a : Q.B →₀ ℝ}
    (ha : ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i) :
    Sphi Q.chi a = a := by
  unfold Sphi
  rw [ite_eq_left ha]

private lemma sphi_rphi_of_AF_SR (Q : CoxFactor) {a : Q.B →₀ ℝ}
    (ha : ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i) :
    Sphi Q.chi (Rphi Q.chi a) = a := by
  rcases ha with ⟨k, hk, rfl⟩
  have hrphi : Rphi Q.chi (-simpleRoot k) = simpleRoot k := by
    unfold Rphi
    have h1 : ¬ ∃ i, Q.chi.colour i = false ∧ (-simpleRoot k : Q.B →₀ ℝ) = simpleRoot i := by
      rintro ⟨i, _, hi⟩
      exact simpleRoot_ne_neg_simpleRoot i k hi.symm
    have h2 : ∃ i, Q.chi.colour i = true ∧ (-simpleRoot k : Q.B →₀ ℝ) = -simpleRoot i :=
      ⟨k, hk, rfl⟩
    rw [ite_eq_right h1, ite_eq_left h2, neg_neg]
  rw [hrphi]
  unfold Sphi
  have hs1 : ¬ ∃ i, Q.chi.colour i = false ∧ (simpleRoot k : Q.B →₀ ℝ) = -simpleRoot i := by
    rintro ⟨i, _, hi⟩
    exact simpleRoot_ne_neg_simpleRoot k i hi
  have hs2 : ∃ i, Q.chi.colour i = true ∧
      ((simpleRoot k : Q.B →₀ ℝ) = simpleRoot i ∨ (simpleRoot k : Q.B →₀ ℝ) = -simpleRoot i) :=
    ⟨k, hk, Or.inl rfl⟩
  rw [ite_eq_right hs1, ite_eq_left hs2]

/-- the piece map moves a vertex `(a, y)` of CPF with `a ∈ A_F` to `(d a, σ(u) (d y))`. -/
theorem pieceT_of_AF (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d)
    (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) (ha : v.root ∈ AF Q.chi F) :
    pieceT Q (some F) u d v =
      ⟨Finsupp.mapDomain d v.root,
        F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt)⟩ := by
  set w : CPFVtx Q.B := act Q.cs u (dact d v)
  have hw : w ∈ verts (cpf Q.cs Q.chi) :=
    F52.Shared.act_mem_verts Q u (F52.Shared.dact_mem_verts Q hd hv)
  have hw_af : w.root ∈ AF Q.chi F := (mapDomain_mem_AF_iff Q F d hd v.root).2 ha
  change Fx Q.chi F w = ⟨w.root, w.pt⟩
  cases F with
  | S =>
    change Sx Q.chi w = ⟨w.root, w.pt⟩
    have hw_ex : ∃ i, Q.chi.colour i = false ∧ w.root = -simpleRoot i := hw_af
    rw [F44.sx_eq Q.cs Q.chi w hw, ite_eq_left hw_ex, sphi_of_AF_S Q hw_ex]
  | SR =>
    change SRx Q.chi w = ⟨w.root, w.pt⟩
    have hw_ex : ∃ i, Q.chi.colour i = true ∧ w.root = -simpleRoot i := hw_af
    rw [(F44.rx_eq Q.cs Q.chi (F52.Shared.l1_44 Q) w hw).2, ite_eq_left hw_ex, sphi_rphi_of_AF_SR Q hw_ex]

/-- for a vertex `(a, y)` of CPF with `a ∉ A_F` the point of its image is
`-(σ(u) (d y))`. -/
theorem pieceT_pt_of_not_AF (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d)
    (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) (ha : v.root ∉ AF Q.chi F) :
    (pieceT Q (some F) u d v).pt =
      -F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) := by
  set w : CPFVtx Q.B := act Q.cs u (dact d v)
  have hw : w ∈ verts (cpf Q.cs Q.chi) :=
    F52.Shared.act_mem_verts Q u (F52.Shared.dact_mem_verts Q hd hv)
  have hw_naf : w.root ∉ AF Q.chi F :=
    fun h => ha ((mapDomain_mem_AF_iff Q F d hd v.root).1 h)
  change (Fx Q.chi F w).pt = -w.pt
  cases F with
  | S =>
    change (Sx Q.chi w).pt = -w.pt
    have hw_nex : ¬ ∃ i, Q.chi.colour i = false ∧ w.root = -simpleRoot i := hw_naf
    rw [F44.sx_eq Q.cs Q.chi w hw]
    dsimp only
    rw [ite_eq_right hw_nex]
  | SR =>
    change (SRx Q.chi w).pt = -w.pt
    have hw_nex : ¬ ∃ i, Q.chi.colour i = true ∧ w.root = -simpleRoot i := hw_naf
    rw [(F44.rx_eq Q.cs Q.chi (F52.Shared.l1_44 Q) w hw).2]
    dsimp only
    rw [ite_eq_right hw_nex]

private lemma face_pt_linearIndependent (Q : CoxFactor) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) :
    LinearIndependent ℝ (fun v : s => v.1.pt) := by
  obtain ⟨f, hf, U, hs_iff⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi s).1 hs
  have hli_f : LinearIndependent ℝ (fun a : f => xv Q.chi (a : Q.B →₀ ℝ)) :=
    (F72.full_face_fix Q.cs Q.irr Q.chi f hf).1
  let L : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
    F16.CoxeterSystem.geometricRepresentation Q.cs U
  have hv_mem : ∀ v : s, v.1.root ∈ f ∧ v.1.pt = L (xv Q.chi v.1.root) := by
    intro v
    obtain ⟨a, ha, hav⟩ := (hs_iff v.1).1 v.2
    have hroot : a = v.1.root := congrArg CPFVtx.root hav
    have hpt : L (xv Q.chi a) = v.1.pt := congrArg CPFVtx.pt hav
    subst hroot
    exact ⟨ha, hpt.symm⟩
  let e : s ≃ f :=
    { toFun := fun v => ⟨v.1.root, (hv_mem v).1⟩
      invFun := fun a => ⟨⟨a.1, L (xv Q.chi a.1)⟩, (hs_iff _).2 ⟨a.1, a.2, rfl⟩⟩
      left_inv := fun v => by
        apply Subtype.ext
        change (⟨v.1.root, L (xv Q.chi v.1.root)⟩ : CPFVtx Q.B) = v.1
        rw [← (hv_mem v).2]
      right_inv := fun _ => Subtype.ext rfl }
  rw [Fintype.linearIndependent_iff]
  intro g hg v0
  have hsumL : L (∑ v : s, g v • xv Q.chi (e v).1) = 0 := by
    rw [map_sum]
    have hcongr : (∑ v : s, L (g v • xv Q.chi (e v).1)) = ∑ v : s, g v • v.1.pt := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_smul]
      exact congrArg (fun x => g v • x) (hv_mem v).2.symm
    rw [hcongr]
    exact hg
  have hsum0 : (∑ v : s, g v • xv Q.chi (e v).1) = 0 := by
    have hinv := congrArg (F16.CoxeterSystem.geometricRepresentation Q.cs U⁻¹) hsumL
    rw [map_zero] at hinv
    change (F16.CoxeterSystem.geometricRepresentation Q.cs U⁻¹)
      ((F16.CoxeterSystem.geometricRepresentation Q.cs U)
        (∑ v : s, g v • xv Q.chi (e v).1)) = 0 at hinv
    rwa [Representation.inv_self_apply] at hinv
  have hsum_f : (∑ a : f, g (e.symm a) • xv Q.chi (a : Q.B →₀ ℝ)) = 0 := by
    have hcomp :
        (∑ a : f, g (e.symm a) • xv Q.chi (a : Q.B →₀ ℝ)) =
          ∑ v : s, g v • xv Q.chi (e v).1 := by
      refine Fintype.sum_equiv e.symm
        (fun a : f => g (e.symm a) • xv Q.chi (a : Q.B →₀ ℝ))
        (fun v : s => g v • xv Q.chi (e v).1) fun a => ?_
      have heq : (e (e.symm a)).1 = (a : Q.B →₀ ℝ) := congrArg Subtype.val (e.apply_symm_apply a)
      rw [heq]
    exact hcomp.trans hsum0
  have hg0 := Fintype.linearIndependent_iff.1 hli_f (fun a => g (e.symm a)) hsum_f (e v0)
  simpa only [Equiv.symm_apply_apply] using hg0

private lemma face_sum_pt_ne_zero (Q : CoxFactor) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) (hs_ne : s.Nonempty) :
    (∑ v ∈ s, v.pt) ≠ 0 := by
  intro hsum
  obtain ⟨v0, hv0⟩ := hs_ne
  have hli := face_pt_linearIndependent Q hs
  have h0 : (∑ v : s, (1 : ℝ) • v.1.pt) = 0 := by
    simp only [one_smul]
    rw [Finset.sum_coe_sort s (fun v => v.pt)]
    exact hsum
  have h1 := Fintype.linearIndependent_iff.1 hli (fun _ => (1 : ℝ)) h0 ⟨v0, hv0⟩
  exact one_ne_zero h1

private lemma mapDomain_invol {B : Type} (d : Equiv.Perm B) (hdd : d * d = 1) (x : B →₀ ℝ) :
    Finsupp.mapDomain d (Finsupp.mapDomain d x) = x := by
  rw [← Finsupp.mapDomain_comp]
  change Finsupp.mapDomain (⇑(d * d)) x = x
  rw [hdd]
  exact Finsupp.mapDomain_id

/-- if `d` is an involution and `h = σ(u) ∘ d` has no eigenvalue `-1`, every atom of the piece map
is one vertex, with root in `A_F` and point fixed by `h`. -/
theorem atoms_of_noNeg (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d)
    (hdd : d * d = 1)
    (hneg : ∀ x : Q.B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d x) = -x → x = 0) :
    ∀ s ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u d),
      ∃ v : CPFVtx Q.B, s = {v} ∧ v.root ∈ AF Q.chi F ∧
        F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) = v.pt := by
  classical
  intro s hs_atom
  set T : CPFVtx Q.B → CPFVtx Q.B := pieceT Q (some F) u d
  obtain ⟨hs, hs_ne, hs_img, hs_min⟩ := (F16.OrbitApi.mem_atoms_iff (Y := cpf Q.cs Q.chi) (T := T) (s := s)).1 hs_atom
  have hs_verts : s ⊆ verts (cpf Q.cs Q.chi) := F16.cpf_face_subset_verts Q.cs Q.chi s hs
  let hMap : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
    (F16.CoxeterSystem.geometricRepresentation Q.cs u).comp (Finsupp.lmapDomain ℝ ℝ d)
  have hhMap : ∀ x : Q.B →₀ ℝ,
      hMap x = F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d x) := by
    intro x
    simp only [hMap, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  -- (1) Filter vertices of `s` with root in `AF`
  let P : Finset (CPFVtx Q.B) := s.filter (fun v => v.root ∈ AF Q.chi F)
  have hP_sub : P ⊆ s := Finset.filter_subset _ s
  have hP_face : P ∈ cpf Q.cs Q.chi := (F16.cpf_isComplex Q.cs Q.chi).2 s hs P hP_sub
  have hP_maps : ∀ v ∈ P, T v ∈ P := by
    intro v hvP
    obtain ⟨hvs, hv_af⟩ := Finset.mem_filter.1 hvP
    refine Finset.mem_filter.2 ⟨F16.OrbitApi.mem_of_image_eq hs_img hvs, ?_⟩
    have hTv := pieceT_of_AF Q F u d hd v (hs_verts hvs) hv_af
    change (pieceT Q (some F) u d v).root ∈ AF Q.chi F
    rw [hTv]
    exact (mapDomain_mem_AF_iff Q F d hd v.root).2 hv_af
  have hP_img : P.image T = P := F16.OrbitApi.image_eq_of_subset hs_img hP_sub hP_maps
  -- (2) `P` cannot be empty, otherwise the sum of points in `s` is a `-1` eigenvector of `hMap`
  have hP_ne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hP_empty
    have hnot : ∀ v ∈ s, v.root ∉ AF Q.chi F := by
      intro v hvs hv_af
      have hvP : v ∈ P := Finset.mem_filter.2 ⟨hvs, hv_af⟩
      rw [hP_empty] at hvP
      exact Finset.notMem_empty v hvP
    set z : Q.B →₀ ℝ := ∑ v ∈ s, v.pt
    have hz_neg : hMap z = -z := by
      calc
        hMap z = ∑ v ∈ s, hMap v.pt := map_sum hMap (fun v : CPFVtx Q.B => v.pt) s
        _ = ∑ v ∈ s, -(T v).pt := by
          refine Finset.sum_congr rfl fun v hvs => ?_
          have hpt := pieceT_pt_of_not_AF Q F u d hd v (hs_verts hvs) (hnot v hvs)
          rw [hhMap v.pt, ← neg_neg (F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt))]
          exact congrArg Neg.neg hpt.symm
        _ = -∑ v ∈ s, (T v).pt := by rw [Finset.sum_neg_distrib]
        _ = -∑ w ∈ s.image T, w.pt := by
          have hinj : Set.InjOn T (s : Set (CPFVtx Q.B)) := F16.OrbitApi.injOn_of_image_eq hs_img
          rw [Finset.sum_image hinj]
        _ = -z := by rw [hs_img]
    have hz0 : z = 0 := hneg z (by rwa [← hhMap z])
    exact face_sum_pt_ne_zero Q hs hs_ne hz0
  have hP_eq : P = s := hs_min P hP_face hP_sub hP_ne hP_img
  have hall : ∀ v ∈ s, v.root ∈ AF Q.chi F := by
    intro v hvs
    rw [← hP_eq] at hvs
    exact (Finset.mem_filter.1 hvs).2
  -- (3) On `s`, `T` is an involution since `d * d = 1` and roots on a face are distinct
  have hTT : ∀ v ∈ s, T (T v) = v := by
    intro v hvs
    have hTv_mem : T v ∈ s := F16.OrbitApi.mem_of_image_eq hs_img hvs
    have hTTv_mem : T (T v) ∈ s := F16.OrbitApi.mem_of_image_eq hs_img hTv_mem
    have hTv := pieceT_of_AF Q F u d hd v (hs_verts hvs) (hall v hvs)
    have hTTv := pieceT_of_AF Q F u d hd (T v) (hs_verts hTv_mem) (hall (T v) hTv_mem)
    have hroot : (T (T v)).root = v.root := by
      change (pieceT Q (some F) u d (T v)).root = v.root
      rw [hTTv]
      dsimp only
      change Finsupp.mapDomain d (pieceT Q (some F) u d v).root = v.root
      rw [hTv]
      dsimp only
      exact mapDomain_invol d hdd v.root
    exact F16.cpf_root_injOn Q.cs Q.chi s hs (T (T v)) hTTv_mem v hvs hroot
  obtain ⟨v, hvs⟩ := hs_ne
  have hTv_mem : T v ∈ s := F16.OrbitApi.mem_of_image_eq hs_img hvs
  let t : Finset (CPFVtx Q.B) := {v, T v}
  have ht_sub : t ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hvs
    · rw [Finset.mem_singleton.1 hx]
      exact hTv_mem
  have ht_face : t ∈ cpf Q.cs Q.chi := (F16.cpf_isComplex Q.cs Q.chi).2 s hs t ht_sub
  have ht_ne : t.Nonempty := ⟨v, Finset.mem_insert_self v {T v}⟩
  have ht_maps : ∀ x ∈ t, T x ∈ t := by
    intro x hx
    rcases Finset.mem_insert.1 hx with hxv | hx
    · rw [hxv]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (T v))
    · rw [Finset.mem_singleton.1 hx, hTT v hvs]
      exact Finset.mem_insert_self v {T v}
  have ht_img : t.image T = t := F16.OrbitApi.image_eq_of_subset hs_img ht_sub ht_maps
  have ht_eq : t = s := hs_min t ht_face ht_sub ht_ne ht_img
  -- (4) `T v = v`, otherwise `v.pt - (T v).pt` is a nonzero `-1` eigenvector of `hMap`
  have hTv_eq : T v = v := by
    by_contra hne
    have hTv_pt : (T v).pt = hMap v.pt := by
      have hTv := congrArg CPFVtx.pt (pieceT_of_AF Q F u d hd v (hs_verts hvs) (hall v hvs))
      simpa only [T, hhMap v.pt] using hTv
    have hTTv_pt : hMap (T v).pt = v.pt := by
      have hTTv := congrArg CPFVtx.pt (pieceT_of_AF Q F u d hd (T v) (hs_verts hTv_mem) (hall (T v) hTv_mem))
      have h1 : (T (T v)).pt = hMap (T v).pt := by
        simpa only [T, hhMap (T v).pt] using hTTv
      rw [← h1, hTT v hvs]
    set diff : Q.B →₀ ℝ := v.pt - (T v).pt
    have hdiff_neg : hMap diff = -diff := by
      calc
        hMap diff = hMap v.pt - hMap (T v).pt := map_sub hMap v.pt (T v).pt
        _ = (T v).pt - v.pt := by rw [← hTv_pt, hTTv_pt]
        _ = -diff := (neg_sub v.pt (T v).pt).symm
    have hdiff0 : diff = 0 := hneg diff (by rwa [← hhMap diff])
    have hpt_eq : v.pt = (T v).pt := sub_eq_zero.1 hdiff0
    have hli := face_pt_linearIndependent Q hs
    have hv_sub : (⟨v, hvs⟩ : s) = ⟨T v, hTv_mem⟩ := hli.injective hpt_eq
    exact hne (congrArg Subtype.val hv_sub).symm
  refine ⟨v, ?_, hall v hvs, ?_⟩
  · rw [← ht_eq]
    change {v, T v} = {v}
    rw [hTv_eq]
    exact Finset.insert_eq_of_mem (Finset.mem_singleton_self v)
  · have hTv := congrArg CPFVtx.pt (pieceT_of_AF Q F u d hd v (hs_verts hvs) (hall v hvs))
    change F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) = v.pt
    have h1 : (T v).pt = F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) := hTv
    rw [← h1, hTv_eq]

end Core

end HXT30
