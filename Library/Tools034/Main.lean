/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base009.Main
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base039.Main
public import Library.Base044.Main
public import Library.Base044.MainOpt
public import Library.Base052.Shared
public import Library.Base056.Main
public import Library.Base056.Base
public import Library.Base071.Basic
public import Library.Base072.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT34

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Split

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- off `BothEig`, `e+(w) = 0` or `e-(w) = 0`. -/
theorem eplus_or_eminus (cs : CoxeterSystem M W) (w : W) (h : ¬ F71.BothEig cs w) :
    F71.ePlus cs w = 0 ∨ F71.eMinus cs w = 0 := by
  by_cases hp : F71.ePlus cs w = 0
  · exact Or.inl hp
  by_cases hm : F71.eMinus cs w = 0
  · exact Or.inr hm
  exfalso
  have hkp : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1) ≠ ⊥ := by
    intro hbot
    unfold F71.ePlus at hp
    rw [hbot, finrank_bot] at hp
    exact hp rfl
  have hkm : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1) ≠ ⊥ := by
    intro hbot
    unfold F71.eMinus at hm
    rw [hbot, finrank_bot] at hm
    exact hm rfl
  obtain ⟨vp, hvp_mem, hvp0⟩ := (Submodule.ne_bot_iff _).mp hkp
  obtain ⟨vm, hvm_mem, hvm0⟩ := (Submodule.ne_bot_iff _).mp hkm
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hvp_mem
  rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply] at hvm_mem
  exact h ⟨⟨vp, hvp0, hvp_mem⟩, ⟨vm, hvm0, eq_neg_of_add_eq_zero_left hvm_mem⟩⟩

/-- for `h` odd, `e+(w) = 0` forces `e-(w) = 0`. -/
theorem eminus_zero_of_odd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hodd : Odd χ.order) (w : W) (h : F71.ePlus cs w = 0) :
    F71.eMinus cs w = 0 := by
  have hbot_p : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1) = ⊥ :=
    Submodule.finrank_eq_zero.mp h
  have hfix : ∀ v : B →₀ ℝ, F9.CoxeterSystem.geometricRepresentation cs w v = v → v = 0 := by
    intro v hv
    have hv_ker : v ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply]
      change F9.CoxeterSystem.geometricRepresentation cs w v - v = 0
      rw [hv, sub_self]
    rw [hbot_p] at hv_ker
    simpa only [Submodule.mem_bot] using hv_ker
  have heo := F9.lemmaEO cs hirr (F16.Glue.toF9 χ) hodd w hfix
  have hbot_m : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv_ker
    rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply] at hv_ker
    have hv_neg : F9.CoxeterSystem.geometricRepresentation cs w v = -v :=
      eq_neg_of_add_eq_zero_left hv_ker
    have hv0 : v = 0 := heo v hv_neg
    simpa only [Submodule.mem_bot] using hv0
  unfold F71.eMinus
  rw [hbot_m, finrank_bot]

end Split

section Mirror

/-- if `e-(w) = 0`, `σ(w) ∘ 1` has no eigenvalue `-1`. -/
theorem noNeg_of_eMinus (Q : CoxFactor) (w : Q.G) (h : F71.eMinus Q.cs w = 0) :
    ∀ x : Q.B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation Q.cs w (Finsupp.mapDomain (1 : Equiv.Perm Q.B) x) = -x →
        x = 0 := by
  have hbot : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w + 1) = ⊥ :=
    Submodule.finrank_eq_zero.mp h
  intro x hx
  rw [Equiv.Perm.coe_one, Finsupp.mapDomain_id] at hx
  have hx_ker : x ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w + 1) := by
    rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, hx, neg_add_cancel]
  rw [hbot] at hx_ker
  simpa only [Submodule.mem_bot] using hx_ker

/-- for an opposition permutation `θ`, if `e+(w) = 0`
then `σ(w w₀) ∘ θ = -σ(w)` has no eigenvalue `-1`. -/
theorem noNeg_mirror (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : F56.IsOpp Q θ) (w : Q.G)
    (h : F71.ePlus Q.cs w = 0) :
    ∀ x : Q.B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation Q.cs (w * F16.longest Q.cs Set.univ)
          (Finsupp.mapDomain θ x) = -x → x = 0 := by
  have hbot : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - 1) = ⊥ :=
    Submodule.finrank_eq_zero.mp h
  have hcomp : (⇑θ ∘ ⇑θ : Q.B → Q.B) = id := funext (F56.Base.isOpp_invol Q θ hθ)
  intro x hx
  rw [map_mul, Module.End.mul_apply, F56.Base.sig_w0_eq Q θ hθ (Finsupp.mapDomain θ x),
    ← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id, map_neg] at hx
  have hwx : F16.CoxeterSystem.geometricRepresentation Q.cs w x = x := neg_inj.mp hx
  have hx_ker : x ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - 1) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, hwx, sub_self]
  rw [hbot] at hx_ker
  simpa only [Submodule.mem_bot] using hx_ker

end Mirror

section Kind

private lemma fx_root_eq_flab (Q : CoxFactor) (F : Refl) (x : CPFVtx Q.B) :
    (Fx Q.chi F x).root = F39.flab Q.chi F x.root := by
  cases F with
  | S => exact F52.Shared.sx_root Q x
  | SR =>
    change (Sx Q.chi (Rx Q.chi x)).root = Sphi Q.chi (Rphi Q.chi x.root)
    rw [F52.Shared.sx_root Q (Rx Q.chi x), F52.Shared.rx_root Q x]

private lemma pieceT_root_eq (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B)
    (x : CPFVtx Q.B) :
    (pieceT Q (some F) u d x).root = F39.flab Q.chi F (Finsupp.mapDomain d x.root) := by
  change (Fx Q.chi F (act Q.cs u (dact d x))).root = F39.flab Q.chi F (Finsupp.mapDomain d x.root)
  rw [fx_root_eq_flab Q F (act Q.cs u (dact d x)), F52.Shared.act_root, F52.Shared.dact_root]

private lemma pieceT_pieceT_root (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B)
    (hd : IsColDiag Q d) (hdd : d * d = 1) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (pieceT Q (some F) u d (pieceT Q (some F) u d v)).root = v.root := by
  set v1 : CPFVtx Q.B := Fx Q.chi F (dact d v)
  have hdv : dact d v ∈ verts (cpf Q.cs Q.chi) := F52.Shared.dact_mem_verts Q hd hv
  have hv1_root : (pieceT Q (some F) u d v).root = v1.root := by
    rw [pieceT_root_eq]
    exact (fx_root_eq_flab Q F (dact d v)).symm
  have hd_v1 : dact d v1 = Fx Q.chi F v := by
    change dact d (FxO Q (some F) (dact d v)) = FxO Q (some F) v
    rw [F52.Shared.dact_fxo Q hd (some F) hdv, ← F52.Shared.dact_mul d d v, hdd,
      F52.Shared.dact_one v]
  have hfx_v1 : Fx Q.chi F (dact d v1) = v := by
    rw [hd_v1]
    exact F56.Base.fx_fx Q F hv
  calc
    (pieceT Q (some F) u d (pieceT Q (some F) u d v)).root
        = F39.flab Q.chi F (Finsupp.mapDomain d (pieceT Q (some F) u d v).root) :=
          pieceT_root_eq Q F u d _
    _ = F39.flab Q.chi F (Finsupp.mapDomain d v1.root) := by rw [hv1_root]
    _ = (Fx Q.chi F (dact d v1)).root := (fx_root_eq_flab Q F (dact d v1)).symm
    _ = v.root := congrArg CPFVtx.root hfx_v1

private lemma atom_pair_of_piece (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B)
    (hd : IsColDiag Q d) (hdd : d * d = 1) {s : Finset (CPFVtx Q.B)}
    (hs_atom : s ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u d)) :
    ∃ v ∈ verts (cpf Q.cs Q.chi),
      s = {v, pieceT Q (some F) u d v} ∧
        pieceT Q (some F) u d (pieceT Q (some F) u d v) = v := by
  set T : CPFVtx Q.B → CPFVtx Q.B := pieceT Q (some F) u d
  obtain ⟨hs, hs_ne, hs_img, hs_min⟩ :=
    (F16.OrbitApi.mem_atoms_iff (Y := cpf Q.cs Q.chi) (T := T) (s := s)).1 hs_atom
  have hs_verts : s ⊆ verts (cpf Q.cs Q.chi) := F16.cpf_face_subset_verts Q.cs Q.chi s hs
  obtain ⟨v, hvs⟩ := hs_ne
  have hv_vert : v ∈ verts (cpf Q.cs Q.chi) := hs_verts hvs
  have hTv_mem : T v ∈ s := F16.OrbitApi.mem_of_image_eq hs_img hvs
  have hTTv_mem : T (T v) ∈ s := F16.OrbitApi.mem_of_image_eq hs_img hTv_mem
  have hTTv : T (T v) = v :=
    F16.cpf_root_injOn Q.cs Q.chi s hs (T (T v)) hTTv_mem v hvs
      (pieceT_pieceT_root Q F u d hd hdd hv_vert)
  let t : Finset (CPFVtx Q.B) := {v, T v}
  have ht_sub : t ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.1 hx with hxv | hx
    · rw [hxv]
      exact hvs
    · rw [Finset.mem_singleton.1 hx]
      exact hTv_mem
  have ht_face : t ∈ cpf Q.cs Q.chi := (F16.cpf_isComplex Q.cs Q.chi).2 s hs t ht_sub
  have ht_ne : t.Nonempty := ⟨v, Finset.mem_insert_self v {T v}⟩
  have ht_maps : ∀ x ∈ t, T x ∈ t := by
    intro x hx
    rcases Finset.mem_insert.1 hx with hxv | hx
    · rw [hxv]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (T v))
    · rw [Finset.mem_singleton.1 hx, hTTv]
      exact Finset.mem_insert_self v {T v}
  have ht_img : t.image T = t := F16.OrbitApi.image_eq_of_subset hs_img ht_sub ht_maps
  have ht_eq : t = s := hs_min t ht_face ht_sub ht_ne ht_img
  exact ⟨v, hv_vert, ht_eq.symm, hTTv⟩

/-- for a colour-preserving involutive `d`, every atom of the piece map has one or two
vertices. -/
theorem atom_card_piece (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d)
    (hdd : d * d = 1) :
    ∀ s ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u d), s.card = 1 ∨ s.card = 2 := by
  intro s hs_atom
  obtain ⟨v, _, hs_eq, _⟩ := atom_pair_of_piece Q F u d hd hdd hs_atom
  rw [hs_eq]
  by_cases hTv : v = pieceT Q (some F) u d v
  · left
    rw [← hTv, Finset.insert_eq_of_mem (Finset.mem_singleton_self v)]
    exact Finset.card_singleton v
  · right
    exact Finset.card_pair hTv

private lemma pieceT_pt_eq_or_neg (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B)
    (hd : IsColDiag Q d) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (pieceT Q (some F) u d v).pt =
        F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) ∨
      (pieceT Q (some F) u d v).pt =
        -F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) := by
  set w : CPFVtx Q.B := act Q.cs u (dact d v)
  have hw : w ∈ verts (cpf Q.cs Q.chi) :=
    F52.Shared.act_mem_verts Q u (F52.Shared.dact_mem_verts Q hd hv)
  change (Fx Q.chi F w).pt = w.pt ∨ (Fx Q.chi F w).pt = -w.pt
  cases F with
  | S =>
    change (Sx Q.chi w).pt = w.pt ∨ (Sx Q.chi w).pt = -w.pt
    rw [F44.sx_eq Q.cs Q.chi w hw]
    dsimp only
    by_cases hw_ex : ∃ i, Q.chi.colour i = false ∧ w.root = -simpleRoot i
    · rw [ite_eq_left hw_ex]
      exact Or.inl rfl
    · rw [ite_eq_right hw_ex]
      exact Or.inr rfl
  | SR =>
    change (SRx Q.chi w).pt = w.pt ∨ (SRx Q.chi w).pt = -w.pt
    rw [(F44.rx_eq Q.cs Q.chi (F52.Shared.l1_44 Q) w hw).2]
    dsimp only
    by_cases hw_ex : ∃ i, Q.chi.colour i = true ∧ w.root = -simpleRoot i
    · rw [ite_eq_left hw_ex]
      exact Or.inl rfl
    · rw [ite_eq_right hw_ex]
      exact Or.inr rfl

private lemma vert_pt_ne_zero (Q : CoxFactor) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : v.pt ≠ 0 := by
  classical
  have hsing : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := by
    unfold verts at hv
    exact (Finset.mem_filter.1 hv).2
  obtain ⟨f, hf, U, hs_iff⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi {v}).1 hsing
  obtain ⟨a, haf, hav⟩ := (hs_iff v).1 (Finset.mem_singleton_self v)
  have hpt : F16.CoxeterSystem.geometricRepresentation Q.cs U (xv Q.chi a) = v.pt :=
    congrArg CPFVtx.pt hav
  have hli := (F72.full_face_fix Q.cs Q.irr Q.chi f hf).1
  intro hv0
  have hxv0 : xv Q.chi a = 0 := by
    have hU0 : F16.CoxeterSystem.geometricRepresentation Q.cs U (xv Q.chi a) = 0 :=
      hpt.trans hv0
    have hinv := congrArg (F16.CoxeterSystem.geometricRepresentation Q.cs U⁻¹) hU0
    rw [map_zero] at hinv
    rwa [Representation.inv_self_apply] at hinv
  let a0 : f := ⟨a, haf⟩
  have hsum : (∑ x : f, (if x = a0 then (1 : ℝ) else 0) • xv Q.chi (x : Q.B →₀ ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = a0
    · rw [ite_eq_left hx, one_smul, hx]
      exact hxv0
    · rw [ite_eq_right hx, zero_smul]
  have h1 := Fintype.linearIndependent_iff.1 hli (fun x => if x = a0 then (1 : ℝ) else 0) hsum a0
  have ha0 : a0 = a0 := rfl
  rw [ite_eq_left ha0] at h1
  exact one_ne_zero h1

private lemma eq_zero_of_eq_neg {B : Type} {x : B →₀ ℝ} (h : x = -x) : x = 0 := by
  ext i
  have hi : x i = (-x) i := congrArg (fun f : B →₀ ℝ => f i) h
  rw [Finsupp.neg_apply] at hi
  rw [Finsupp.zero_apply]
  linarith

theorem atom_kind_piece (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d)
    (hdd : d * d = 1) :
    ∀ s ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u d),
      ∃! k : F39.Kind, F39.HasKind (pieceT Q (some F) u d) (F39.eigH Q u d) s k := by
  intro s hs_atom
  set T : CPFVtx Q.B → CPFVtx Q.B := pieceT Q (some F) u d
  set E : CPFVtx Q.B → ℝ → Prop := F39.eigH Q u d
  obtain ⟨v, hv_vert, hs_eq, hTTv⟩ := atom_pair_of_piece Q F u d hd hdd hs_atom
  by_cases hTv : T v = v
  · have hs_sing : s = {v} := by
      rw [hs_eq]
      change {v, T v} = {v}
      rw [hTv]
      exact Finset.insert_eq_of_mem (Finset.mem_singleton_self v)
    have hs_card : s.card = 1 := by
      rw [hs_sing]
      exact Finset.card_singleton v
    have hnotC : ¬ F39.HasKind T E s F39.Kind.C := by
      rintro ⟨x, hx_ne, _, hsx⟩
      have hcard2 : s.card = 2 := by
        rw [hsx]
        exact Finset.card_pair hx_ne.symm
      omega
    have hv_pt_ne : v.pt ≠ 0 := vert_pt_ne_zero Q hv_vert
    have hTpt : (T v).pt = v.pt := congrArg CPFVtx.pt hTv
    rcases pieceT_pt_eq_or_neg Q F u d hd hv_vert with hpos | hneg_pt
    · have hy_pos : F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) = v.pt :=
        hpos.symm.trans hTpt
      have hkA : F39.HasKind T E s F39.Kind.A := by
        refine ⟨v, hs_sing, ?_⟩
        show F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) = (1 : ℝ) • v.pt
        rw [one_smul]
        exact hy_pos
      refine ⟨F39.Kind.A, hkA, fun k' hk' => ?_⟩
      cases k' with
      | A => rfl
      | B =>
        rcases hk' with ⟨x, hsx, hxB⟩
        have hxv : v = x := Finset.singleton_injective (hs_sing.symm.trans hsx)
        subst hxv
        change F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) =
          (-1 : ℝ) • v.pt at hxB
        rw [hy_pos, neg_one_smul] at hxB
        exact False.elim (hv_pt_ne (eq_zero_of_eq_neg hxB))
      | C => exact False.elim (hnotC hk')
    · have hy_neg : F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) = -v.pt := by
        have h1 : v.pt = -F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) :=
          hTpt.symm.trans hneg_pt
        calc
          F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt)
              = -(-F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt)) :=
                (neg_neg _).symm
          _ = -v.pt := congrArg Neg.neg h1.symm
      have hkB : F39.HasKind T E s F39.Kind.B := by
        refine ⟨v, hs_sing, ?_⟩
        show F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) = (-1 : ℝ) • v.pt
        rw [neg_one_smul]
        exact hy_neg
      refine ⟨F39.Kind.B, hkB, fun k' hk' => ?_⟩
      cases k' with
      | A =>
        rcases hk' with ⟨x, hsx, hxA⟩
        have hxv : v = x := Finset.singleton_injective (hs_sing.symm.trans hsx)
        subst hxv
        change F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt) =
          (1 : ℝ) • v.pt at hxA
        rw [hy_neg, one_smul] at hxA
        exact False.elim (hv_pt_ne (eq_zero_of_eq_neg hxA.symm))
      | B => rfl
      | C => exact False.elim (hnotC hk')
  · have hs_card : s.card = 2 := by
      rw [hs_eq]
      exact Finset.card_pair (Ne.symm hTv)
    have hkC : F39.HasKind T E s F39.Kind.C := ⟨v, hTv, hTTv, hs_eq⟩
    refine ⟨F39.Kind.C, hkC, fun k' hk' => ?_⟩
    cases k' with
    | A =>
      rcases hk' with ⟨x, hsx, _⟩
      have hcard1 : s.card = 1 := by
        rw [hsx]
        exact Finset.card_singleton x
      omega
    | B =>
      rcases hk' with ⟨x, hsx, _⟩
      have hcard1 : s.card = 1 := by
        rw [hsx]
        exact Finset.card_singleton x
      omega
    | C => rfl

/-- the selection of ALL kinds is the whole piece. -/
theorem kindSel_univ_piece (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d)
    (hdd : d * d = 1) :
    F39.kindSel (piece Q (some F) u d) (pieceT Q (some F) u d) (F39.eigH Q u d) Set.univ =
      piece Q (some F) u d := by
  have hK : IsComplex (piece Q (some F) u d) :=
    F16.orbitC_isComplex (cpf Q.cs Q.chi) (pieceT Q (some F) u d) (F16.cpf_isComplex Q.cs Q.chi)
  ext A
  rw [F39.mem_kindSel (piece Q (some F) u d) hK (pieceT Q (some F) u d) (F39.eigH Q u d) Set.univ A]
  refine ⟨fun h => h.1, fun hA => ⟨hA, fun a ha => ?_⟩⟩
  have hA' : A ∈ orbitC (cpf Q.cs Q.chi) (pieceT Q (some F) u d) := hA
  have hsub := (F16.OrbitApi.mem_orbitC_iff.1 hA').1 ha
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hsub
  obtain ⟨k, hk, _⟩ := atom_kind_piece Q F u d hd hdd s hs
  exact ⟨k, Set.mem_univ k, hk⟩

private lemma isColDiag_one (Q : CoxFactor) : IsColDiag Q (1 : Equiv.Perm Q.B) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

private lemma eigH_one_eq_eigW (Q : CoxFactor) (w : Q.G) :
    F39.eigH Q w (1 : Equiv.Perm Q.B) = F39.eigW Q.cs w := by
  funext v ε
  simp only [F39.eigH, F39.eigW, Equiv.Perm.coe_one, Finsupp.mapDomain_id, id]

theorem atom_kind_Kfw (Q : CoxFactor) (F : Refl) (w : Q.G) :
    ∀ s ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w),
      (s.card = 1 ∨ s.card = 2) ∧
        ∃! k : F39.Kind, F39.HasKind (Tmap Q.chi F w) (F39.eigW Q.cs w) s k := by
  rw [← F18.RkPiece.pieceT_some_one Q F w, ← eigH_one_eq_eigW Q w]
  have hd1 : IsColDiag Q (1 : Equiv.Perm Q.B) := isColDiag_one Q
  have hdd1 : (1 : Equiv.Perm Q.B) * 1 = 1 := mul_one 1
  intro s hs
  exact ⟨atom_card_piece Q F w 1 hd1 hdd1 s hs, atom_kind_piece Q F w 1 hd1 hdd1 s hs⟩

/-- the selection of ALL kinds is the whole complex. -/
theorem kindSel_univ_Kfw (Q : CoxFactor) (F : Refl) (w : Q.G) :
    F39.kindSel (Kfw Q.cs Q.chi F w) (Tmap Q.chi F w) (F39.eigW Q.cs w) Set.univ = Kfw Q.cs Q.chi F w := by
  rw [← F18.RkPiece.piece_some_one Q F w, ← F18.RkPiece.pieceT_some_one Q F w, ← eigH_one_eq_eigW Q w]
  exact kindSel_univ_piece Q F w 1 (isColDiag_one Q) (mul_one 1)

end Kind

end HXT34
