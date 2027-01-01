/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base061.LinkTr
public import Library.Base061.VStd
public import Library.Base061.RankApi
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base044.Main
public import Library.Base044.MainOpt
public import Library.Base049.Main
public import Library.Base053.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace VLink

/-- ROT-NEG on vertices: a twisted-equivariant simplicial automorphism of `CPF(Q)` moving `v`
to a standard vertex. -/
theorem vlink_rot (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    ∃ (l : Q.B) (u : Q.G) (φ : CPFVtx Q.B → CPFVtx Q.B),
      IsSimpAut (cpf Q.cs Q.chi) φ ∧ φ v = ⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ ∧
      ∀ (w : Q.G), ∀ x ∈ verts (cpf Q.cs Q.chi), φ (act Q.cs w x) = act Q.cs (u⁻¹ * w * u) (φ x) := by
  obtain ⟨hS, hSeq, hSinv⟩ := F44.jvtgt Q F16.Refl.S
  obtain ⟨hR, hReq, -⟩ := F44.jvtgt Q F16.Refl.SR
  -- `φ0 = S ∘ SR`: a simplicial automorphism commuting with the `W` action, `R` on roots
  let φ0 : CPFVtx Q.B → CPFVtx Q.B := Fx Q.chi F16.Refl.S ∘ Fx Q.chi F16.Refl.SR
  have hφ0 : IsSimpAut (cpf Q.cs Q.chi) φ0 := F18.OptApi.isSimpAut_comp _ _ _ hS hR
  have hφ0eq : ∀ w : Q.G, ∀ x ∈ verts (cpf Q.cs Q.chi), φ0 (act Q.cs w x) = act Q.cs w (φ0 x) := by
    intro w x hx
    show Fx Q.chi F16.Refl.S (Fx Q.chi F16.Refl.SR (act Q.cs w x)) =
      act Q.cs w (Fx Q.chi F16.Refl.S (Fx Q.chi F16.Refl.SR x))
    rw [hReq w x hx, hSeq w _ (hR.1.mapsTo hx)]
  have hSS : ∀ a ∈ aPos Q.cs, Sphi Q.chi (Sphi Q.chi a) = a := by
    intro a ha
    have hva : (⟨a, xv Q.chi a⟩ : CPFVtx Q.B) ∈ verts (cpf Q.cs Q.chi) := by
      rw [F18.JoinApi.mem_verts_iff, F16.singleton_mem_cpf]
      exact ⟨ha, 1, by rw [map_one]; rfl⟩
    have h := congrArg CPFVtx.root (hSinv _ hva)
    change (Sx Q.chi (Sx Q.chi ⟨a, xv Q.chi a⟩)).root = a at h
    rwa [(F16.root_Rx_Sx Q.chi _).2.1, (F16.root_Rx_Sx Q.chi _).2.1] at h
  have hroot : ∀ x ∈ verts (cpf Q.cs Q.chi), (φ0 x).root = Rphi Q.chi x.root := by
    intro x hx
    have hxa : x.root ∈ aPos Q.cs :=
      ((F16.singleton_mem_cpf _ _ x).mp ((F18.JoinApi.mem_verts_iff _ x).mp hx)).1
    show (Sx Q.chi (SRx Q.chi x)).root = _
    rw [(F16.root_Rx_Sx Q.chi _).2.1, (F16.root_Rx_Sx Q.chi _).2.2]
    exact hSS _ (RankApi.IndepAux.Rphi_mem_aPos Q.cs Q.chi hxa)
  have hit : ∀ k : ℕ, IsSimpAut (cpf Q.cs Q.chi) φ0^[k] ∧
      (∀ x ∈ verts (cpf Q.cs Q.chi), (φ0^[k] x).root = (Rphi Q.chi)^[k] x.root) ∧
      ∀ w : Q.G, ∀ x ∈ verts (cpf Q.cs Q.chi), φ0^[k] (act Q.cs w x) = act Q.cs w (φ0^[k] x) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨?_, fun s _ => ?_⟩, fun x _ => rfl, fun w x _ => rfl⟩
      · rw [Function.iterate_zero]
        exact Set.bijOn_id _
      · rw [Function.iterate_zero, Finset.image_id]
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ]
        exact F18.OptApi.isSimpAut_comp _ _ _ h1 hφ0
      · intro x hx
        rw [Function.iterate_succ_apply, h2 _ (hφ0.1.mapsTo hx), hroot x hx, ← Function.iterate_succ_apply]
      · intro w x hx
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hφ0eq w x hx, h3 w _ (hφ0.1.mapsTo hx)]
  have hva : v.root ∈ aPos Q.cs :=
    ((F16.singleton_mem_cpf _ _ v).mp ((F18.JoinApi.mem_verts_iff _ v).mp hv)).1
  obtain ⟨k, l, hkl⟩ := (F49.rot_neg Q.cs Q.chi).1 v.root hva
  have hyv : φ0^[k] v ∈ verts (cpf Q.cs Q.chi) := (hit k).1.1.mapsTo hv
  have hyr : (φ0^[k] v).root = -simpleRoot l := by rw [(hit k).2.1 v hv, hkl]
  obtain ⟨-, u, hu⟩ := (F16.singleton_mem_cpf _ _ _).mp ((F18.JoinApi.mem_verts_iff _ _).mp hyv)
  have hyform : φ0^[k] v = act Q.cs u ⟨-simpleRoot l, xv Q.chi (-simpleRoot l)⟩ := by
    rw [hyr] at hu
    generalize φ0^[k] v = y at hyr hu ⊢
    obtain ⟨r, p⟩ := y
    dsimp only at hyr hu
    subst hyr
    subst hu
    rfl
  refine ⟨l, u, act Q.cs u⁻¹ ∘ φ0^[k],
    F18.OptApi.isSimpAut_comp _ _ _ (F18.OptApi.isSimpAut_act Q.cs Q.chi u⁻¹) (hit k).1, ?_, ?_⟩
  · show act Q.cs u⁻¹ (φ0^[k] v) = _
    rw [hyform, F18.OptApi.act_inv_act]
  · intro w x hx
    show act Q.cs u⁻¹ (φ0^[k] (act Q.cs w x)) = act Q.cs (u⁻¹ * w * u) (act Q.cs u⁻¹ (φ0^[k] x))
    rw [(hit k).2.2 w x hx, F18.OptApi.act_act, F18.OptApi.act_act, mul_inv_cancel_right]

/-- `vertex_link`'s conclusion is carried along a twisted-equivariant simplicial automorphism
`φ` from the vertex `v0 = φ v` back to `v`. -/
theorem vlink_conj (Q : CoxFactor) (v v0 : CPFVtx Q.B) (u : Q.G) (φ : CPFVtx Q.B → CPFVtx Q.B)
    (hφ : IsSimpAut (cpf Q.cs Q.chi) φ) (hφv : φ v = v0)
    (hφeq : ∀ (w : Q.G), ∀ x ∈ verts (cpf Q.cs Q.chi), φ (act Q.cs w x) = act Q.cs (u⁻¹ * w * u) (φ x))
    (hv : v ∈ verts (cpf Q.cs Q.chi))
    (h0 : ∃ (pres : ParaPres Q.B Q.G) (Ψ : CPFVtx Q.B → PVtx pres),
      IsParaPres Q.cs Q.chi {v0} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      Set.BijOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v0})) ↑(verts (cpfP pres)) ∧
      (∀ t ⊆ verts (link (cpf Q.cs Q.chi) {v0}), t ∈ link (cpf Q.cs Q.chi) {v0} ↔ t.image Ψ ∈ cpfP pres) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v0}),
        Ψ (act Q.cs (pelt pres g) x) = pact pres g (Ψ x)) :
    ∃ (pres : ParaPres Q.B Q.G) (Ψ : CPFVtx Q.B → PVtx pres),
      IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      Set.BijOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) ↑(verts (cpfP pres)) ∧
      (∀ t ⊆ verts (link (cpf Q.cs Q.chi) {v}), t ∈ link (cpf Q.cs Q.chi) {v} ↔ t.image Ψ ∈ cpfP pres) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v}),
        Ψ (act Q.cs (pelt pres g) x) = pact pres g (Ψ x) := by
  obtain ⟨pres0, Ψ0, hP, hrank, hbij0, hface0, heq0⟩ := h0
  obtain ⟨hgen, hmat, hcol, hinj, hcross, hiota, hst⟩ := hP
  have hcx := F16.cpf_isComplex Q.cs Q.chi
  have hvX : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (F18.JoinApi.mem_verts_iff _ v).mp hv
  obtain ⟨hbijL, hfaceL⟩ :=
    LinkTr.link_transport (cpf Q.cs Q.chi) (cpf Q.cs Q.chi) hcx hcx φ hφ.1 hφ.2 {v} hvX
  have himg : ({v} : Finset (CPFVtx Q.B)).image φ = {v0} := by rw [Finset.image_singleton, hφv]
  rw [himg] at hbijL hfaceL
  have hlv : ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v}), x ∈ verts (cpf Q.cs Q.chi) := by
    intro x hx
    rw [F18.JoinApi.mem_verts_iff] at hx ⊢
    exact ((F1.Sphere.mem_link _ _ {x}).mp hx).1
  -- the stabiliser of `{v}` is the `u`-conjugate of the stabiliser of `{v0}`
  have hstab : ∀ w : Q.G, w ∈ stabF Q.cs {v} ↔ u⁻¹ * w * u ∈ stabF Q.cs {v0} := by
    intro w
    show ({v} : Finset (CPFVtx Q.B)).image (act Q.cs w) = {v} ↔
      ({v0} : Finset (CPFVtx Q.B)).image (act Q.cs (u⁻¹ * w * u)) = {v0}
    rw [Finset.image_singleton, Finset.image_singleton, Finset.singleton_inj, Finset.singleton_inj, ← hφv,
      ← hφeq w v hv]
    exact ⟨fun h => by rw [h], fun h => hφ.1.injOn (F18.OptApi.act_mem_verts _ _ w v hv) hv h⟩
  let pres : ParaPres Q.B Q.G :=
    { pres0 with
      y := u * pres0.y
      iota := fun k => (MulAut.conj u).toMonoidHom.comp (pres0.iota k) }
  have hpelt : ∀ g : ∀ k, (pres.Q k).G, pelt pres g = u * pelt pres0 g * u⁻¹ := by
    intro g
    show (List.ofFn fun j => (MulAut.conj u).toMonoidHom (pres0.iota j (g j))).prod =
      u * (List.ofFn fun j => pres0.iota j (g j)).prod * u⁻¹
    have hl : (List.ofFn fun j => (MulAut.conj u).toMonoidHom (pres0.iota j (g j))) =
        (List.ofFn fun j => pres0.iota j (g j)).map (MulAut.conj u).toMonoidHom := by
      rw [List.map_ofFn]
      rfl
    rw [hl, ← map_list_prod]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨pres, Ψ0 ∘ φ, ⟨?_, hmat, hcol, hinj, hcross, ?_, ?_⟩, hrank, hbij0.comp hbijL, ?_, ?_⟩
  · intro j i
    show (MulAut.conj u) (pres0.iota j ((pres0.Q j).cs.simple i)) =
      (u * pres0.y) * Q.cs.simple (pres0.e j i) * (u * pres0.y)⁻¹
    rw [hgen, MulAut.conj_apply]
    group
  · intro j a b hab
    exact hiota j ((MulAut.conj u).injective hab)
  · ext w
    rw [hstab, hst]
    show (∃ x ∈ F16.parabolic Q.cs (⋃ j, Set.range (pres0.e j)), (MulAut.conj pres0.y) x = u⁻¹ * w * u) ↔
      ∃ x ∈ F16.parabolic Q.cs (⋃ j, Set.range (pres0.e j)), (MulAut.conj (u * pres0.y)) x = w
    simp only [MulAut.conj_apply]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      calc u * pres0.y * x * (u * pres0.y)⁻¹ = u * (pres0.y * x * pres0.y⁻¹) * u⁻¹ := by group
        _ = u * (u⁻¹ * w * u) * u⁻¹ := by rw [h]
        _ = w := by group
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      rw [← h]
      group
  · intro t ht
    rw [hfaceL t ht, ← Finset.image_image]
    refine hface0 _ ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hbijL.mapsTo (ht hx)
  · intro g x hx
    show Ψ0 (φ (act Q.cs (pelt pres g) x)) = pact pres0 g (Ψ0 (φ x))
    rw [hpelt g, hφeq _ x (hlv x hx),
      show u⁻¹ * (u * pelt pres0 g * u⁻¹) * u = pelt pres0 g by group]
    exact heq0 g (φ x) (hbijL.mapsTo hx)

/-- the hypothesis `h2` is
new; -/
theorem vertex_link (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) (h2 : 2 ≤ Fintype.card Q.B) :
    ∃ (pres : ParaPres Q.B Q.G) (Ψ : CPFVtx Q.B → PVtx pres),
      IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      Set.BijOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) ↑(verts (cpfP pres)) ∧
      (∀ t ⊆ verts (link (cpf Q.cs Q.chi) {v}), t ∈ link (cpf Q.cs Q.chi) {v} ↔ t.image Ψ ∈ cpfP pres) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v}),
        Ψ (act Q.cs (pelt pres g) x) = pact pres g (Ψ x) := by
  obtain ⟨l, u, φ, hφ, hφv, hφeq⟩ := vlink_rot Q v hv
  exact vlink_conj Q v _ u φ hφ hφv hφeq hv (VStd.vlink_std Q l _ rfl h2)

end VLink

end F61
